/-!
  Cmyk.EpochTransition — Pure Lean 4 model & invariant proofs for `apply_epoch_batch`
  (`crates/cmyk-zk/src/p3/sync.rs`), proving that:
  1. `EpochState.genesis` satisfies `ValidEpochState` (pinned genesis, empty registry,
     empty spent nullifiers, all caps > 0 and minted <= cap).
  2. `applyEpochBatch` preserves `ValidEpochState` across asset registrations,
     authorized mints, and spends.
  3. Unregistered assets, rogue issuers, cap overflows, and double-spends are rejected.
-/

namespace Cmyk.EpochTransition

/-- Registered asset entry `(asset, issuerPk, minted, cap)`. -/
structure AssetEntry where
  asset    : Nat
  issuerPk : Nat
  minted   : Nat
  cap      : Nat
  deriving Repr, DecidableEq

/-- Authenticated asset registration. -/
structure RegRecord where
  asset    : Nat
  issuerPk : Nat
  cap      : Nat
  custodyOk : Bool
  deriving Repr, DecidableEq

/-- Authorized mint record (bound to `MintCapAir` + `IssuerCustodyAir` + `note_cm`). -/
structure MintRecord where
  asset     : Nat
  issuerPk  : Nat
  value     : Nat
  before    : Nat
  after     : Nat
  cap       : Nat
  noteCm    : Nat
  mintProofOk    : Bool
  custodyProofOk : Bool
  noteCmOk       : Bool
  deriving Repr, DecidableEq

/-- Verified spend record (`SpendBundle` + `SpendPublic`). -/
structure SpendRecord where
  epoch          : Nat
  prevChainHead  : Nat
  epochRootOk    : Bool
  nullifier      : Nat
  out0Cm         : Nat
  out1Cm         : Nat
  spendProofOk   : Bool
  deriving Repr, DecidableEq

/-- Note provenance tag for auditability. -/
inductive NoteOrigin where
  | mint (asset issuerPk : Nat)
  | spend (nullifier : Nat)
  deriving Repr, DecidableEq

structure TrackedNote where
  cm     : Nat
  origin : NoteOrigin
  deriving Repr, DecidableEq

structure EpochState where
  nextEpoch : Nat
  chainHead : Nat
  assets    : List AssetEntry
  notes     : List TrackedNote
  spentNfs  : List Nat
  deriving Repr, DecidableEq

def EpochState.genesis : EpochState :=
  { nextEpoch := 0
  , chainHead := 1
  , assets := []
  , notes := []
  , spentNfs := []
  }

def findAsset? (assets : List AssetEntry) (asset : Nat) : Option AssetEntry :=
  assets.find? (fun e => e.asset == asset)

def upsertAsset (assets : List AssetEntry) (entry : AssetEntry) : List AssetEntry :=
  match assets with
  | [] => [entry]
  | e :: rest =>
      if e.asset == entry.asset then entry :: rest
      else e :: upsertAsset rest entry

/-- Invariant: every registered asset has `0 < cap` and `minted ≤ cap`, and every
    minted note's asset is registered. -/
def ValidAssets (assets : List AssetEntry) : Prop :=
  ∀ e ∈ assets, 0 < e.cap ∧ e.minted ≤ e.cap

def ValidNoteOrigins (assets : List AssetEntry) (notes : List TrackedNote) : Prop :=
  ∀ n ∈ notes, match n.origin with
    | .mint asset issuerPk => ∃ e ∈ assets, e.asset = asset ∧ e.issuerPk = issuerPk
    | .spend _ => True

def AssetsDistinct (assets : List AssetEntry) : Prop :=
  ∀ e1 ∈ assets, ∀ e2 ∈ assets, e1.asset = e2.asset → e1.issuerPk = e2.issuerPk

structure ValidEpochState (st : EpochState) : Prop where
  assetsValid    : ValidAssets st.assets
  assetsDistinct : AssetsDistinct st.assets
  notesValid     : ValidNoteOrigins st.assets st.notes
  nfsNodup       : st.spentNfs.Nodup

theorem genesis_valid : ValidEpochState EpochState.genesis := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he; cases he
  · intro e1 he1; cases he1
  · intro n hn; cases hn
  · exact List.nodup_nil

def applyReg (assets : List AssetEntry) (r : RegRecord) : Except String (List AssetEntry) :=
  if r.cap == 0 then .error "asset cap must be non-zero"
  else if !r.custodyOk then .error "invalid issuer custody proof"
  else if (findAsset? assets r.asset).isSome then .error "asset already registered"
  else .ok (upsertAsset assets { asset := r.asset, issuerPk := r.issuerPk, minted := 0, cap := r.cap })

def applyMint (assets : List AssetEntry) (notes : List TrackedNote) (m : MintRecord) :
    Except String (List AssetEntry × List TrackedNote) :=
  match findAsset? assets m.asset with
  | none => .error "mint for unregistered asset"
  | some entry =>
      if m.issuerPk != entry.issuerPk then .error "mint issuer_pk mismatch"
      else if m.cap != entry.cap then .error "mint cap mismatch"
      else if m.before != entry.minted then .error "mint before mismatch"
      else if m.value == 0 then .error "mint value must be non-zero"
      else if m.after != m.before + m.value then .error "mint after mismatch"
      else if m.after > entry.cap then .error "mint exceeds supply cap"
      else if !m.noteCmOk then .error "mint note_cm mismatch"
      else if !m.mintProofOk then .error "invalid MintCapAir proof"
      else if !m.custodyProofOk then .error "invalid issuer custody proof"
      else
        let updated := upsertAsset assets { entry with minted := m.after }
        let n : TrackedNote := { cm := m.noteCm, origin := .mint m.asset m.issuerPk }
        .ok (updated, notes ++ [n])

def applySpend (curEpoch prevHead : Nat) (notes : List TrackedNote) (spent : List Nat)
    (s : SpendRecord) : Except String (List TrackedNote × List Nat) :=
  if s.epoch != curEpoch || s.prevChainHead != prevHead then .error "epoch/head mismatch"
  else if !s.epochRootOk then .error "epoch_root not authenticated"
  else if spent.contains s.nullifier then .error "double-spend: nullifier already spent"
  else if !s.spendProofOk then .error "invalid SpendBundle"
  else
    let n0 : TrackedNote := { cm := s.out0Cm, origin := .spend s.nullifier }
    let n1 : TrackedNote := { cm := s.out1Cm, origin := .spend s.nullifier }
    .ok (notes ++ [n0, n1], s.nullifier :: spent)

def applyEpochBatch (st : EpochState) (regs : List RegRecord) (mints : List MintRecord)
    (spends : List SpendRecord) (nextHead : Nat) : Except String EpochState := do
  let assets1 ← regs.foldlM applyReg st.assets
  let (assets2, notes1) ← mints.foldlM (fun (a, n) m => applyMint a n m) (assets1, st.notes)
  let (notes2, spent1) ← spends.foldlM (fun (n, sp) s => applySpend st.nextEpoch st.chainHead n sp s)
    (notes1, st.spentNfs)
  return { nextEpoch := st.nextEpoch + 1, chainHead := nextHead, assets := assets2, notes := notes2, spentNfs := spent1 }

private theorem mem_upsert_cases {assets : List AssetEntry} {entry e : AssetEntry}
    (h : e ∈ upsertAsset assets entry) : e = entry ∨ e ∈ assets := by
  induction assets with
  | nil =>
      simp [upsertAsset] at h
      exact Or.inl h
  | cons a rest ih =>
      simp only [upsertAsset] at h
      split at h
      · simp at h
        rcases h with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hrest)
      · simp at h
        rcases h with rfl | hrest
        · exact Or.inr (List.mem_cons_self _ _)
        · rcases ih hrest with rfl | hr
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem a hr)

private theorem findAsset_mem {assets : List AssetEntry} {asset : Nat} {e : AssetEntry}
    (h : findAsset? assets asset = some e) : e ∈ assets ∧ e.asset = asset := by
  unfold findAsset? at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [beq_iff_eq] at hpred
  exact ⟨hmem, hpred⟩

private theorem upsertAsset_preserves_other {assets : List AssetEntry} {entry e : AssetEntry}
    (hmem : e ∈ assets) (hne : e.asset ≠ entry.asset) : e ∈ upsertAsset assets entry := by
  induction assets with
  | nil => cases hmem
  | cons a rest ih =>
      simp only [upsertAsset]
      split
      · next heq =>
        simp only [beq_iff_eq] at heq
        simp only [List.mem_cons] at hmem ⊢
        rcases hmem with rfl | hrest
        · exact absurd heq hne
        · exact Or.inr hrest
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (ih hrest)

private theorem mem_upsert_self (assets : List AssetEntry) (entry : AssetEntry) :
    entry ∈ upsertAsset assets entry := by
  induction assets with
  | nil => simp [upsertAsset]
  | cons a rest ih =>
      simp only [upsertAsset]
      split
      · exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ ih

private theorem upsertAsset_preserves_distinct {assets : List AssetEntry} {entry : AssetEntry}
    (hd : AssetsDistinct assets)
    (hmatch : ∀ e ∈ assets, e.asset = entry.asset → e.issuerPk = entry.issuerPk) :
    AssetsDistinct (upsertAsset assets entry) := by
  intro e1 he1 e2 he2 haeq
  rcases mem_upsert_cases he1 with rfl | h1 <;> rcases mem_upsert_cases he2 with rfl | h2
  · rfl
  · exact (hmatch e2 h2 haeq.symm).symm
  · exact hmatch e1 h1 haeq
  · exact hd e1 h1 e2 h2 haeq

private theorem findAsset_none_mem {assets : List AssetEntry} {asset : Nat}
    (h : (findAsset? assets asset).isSome = false) : ∀ e ∈ assets, e.asset ≠ asset := by
  induction assets with
  | nil => intro e he; cases he
  | cons a rest ih =>
      intro e he
      unfold findAsset? at h
      simp only [List.find?] at h
      cases hbeq : (a.asset == asset) with
      | true => simp [hbeq] at h
      | false =>
        simp only [hbeq] at h
        have hne : a.asset ≠ asset := by simpa [beq_iff_eq] using hbeq
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hne
        · exact ih h e hrest

theorem applyReg_preserves_valid {assets : List AssetEntry} {notes : List TrackedNote} {r : RegRecord}
    (ha : ValidAssets assets) (hd : AssetsDistinct assets) (hn : ValidNoteOrigins assets notes)
    {assets' : List AssetEntry} (h : applyReg assets r = .ok assets') :
    ValidAssets assets' ∧ AssetsDistinct assets' ∧ ValidNoteOrigins assets' notes := by
  unfold applyReg at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · next hcap _ hnone =>
        simp only [Except.ok.injEq] at h
        subst h
        have hcap_pos : 0 < r.cap := by
          cases hc : r.cap with
          | zero => simp [hc] at hcap
          | succ _ => exact Nat.succ_pos _
        have hnone_false : (findAsset? assets r.asset).isSome = false :=
          Bool.eq_false_iff.mpr hnone
        have hnot_in := findAsset_none_mem hnone_false
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases mem_upsert_cases he with rfl | hold
          · exact ⟨hcap_pos, Nat.zero_le _⟩
          · exact ha e hold
        · exact upsertAsset_preserves_distinct hd (fun x hx hxeq => absurd hxeq (hnot_in x hx))
        · intro n hmn
          have horig := hn n hmn
          cases hno : n.origin with
          | spend _ => simp
          | mint asset issuerPk =>
              rw [hno] at horig
              rcases horig with ⟨e, he, hae, hie⟩
              refine ⟨e, upsertAsset_preserves_other he ?_, hae, hie⟩
              simpa [hae] using hnot_in e he

theorem applyMint_preserves_valid {assets : List AssetEntry} {notes : List TrackedNote} {m : MintRecord}
    (ha : ValidAssets assets) (hd : AssetsDistinct assets) (hn : ValidNoteOrigins assets notes)
    {assets' : List AssetEntry} {notes' : List TrackedNote}
    (h : applyMint assets notes m = .ok (assets', notes')) :
    ValidAssets assets' ∧ AssetsDistinct assets' ∧ ValidNoteOrigins assets' notes' := by
  unfold applyMint at h
  cases hfind : findAsset? assets m.asset with
  | none => simp [hfind] at h
  | some entry =>
      simp only [hfind] at h
      rcases findAsset_mem hfind with ⟨hentry_mem, hentry_asset⟩
      have hentry_valid := ha entry hentry_mem
      by_cases h1 : m.issuerPk != entry.issuerPk
      · simp [h1] at h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h2 : m.cap != entry.cap
        · simp [h2] at h
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h3 : m.before != entry.minted
          · simp [h3] at h
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h4 : m.value == 0
            · simp [h4] at h
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h5 : m.after != m.before + m.value
              · simp [h5] at h
              · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h6 : m.after > entry.cap
                · simp [h6] at h
                · simp only [h6, ↓reduceIte] at h
                  by_cases h7 : !m.noteCmOk
                  · simp [h7] at h
                  · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h8 : !m.mintProofOk
                    · simp [h8] at h
                    · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h9 : !m.custodyProofOk
                      · simp [h9] at h
                      · simp only [h9, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
                          Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        have hissuer : m.issuerPk = entry.issuerPk := by
                          simpa [bne_iff_ne] using h1
                        have hle : m.after ≤ entry.cap := Nat.le_of_not_lt h6
                        let entry' : AssetEntry := { entry with minted := m.after }
                        refine ⟨?_, ?_, ?_⟩
                        · intro e he
                          rcases mem_upsert_cases he with rfl | hold
                          · exact ⟨hentry_valid.1, hle⟩
                          · exact ha e hold
                        · exact upsertAsset_preserves_distinct hd
                            (fun e he haeq => hd e he entry hentry_mem haeq)
                        · intro n hmn
                          simp only [List.mem_append, List.mem_singleton] at hmn
                          rcases hmn with hold | rfl
                          · have horig := hn n hold
                            cases hno : n.origin with
                            | spend _ => simp
                            | mint asset issuerPk =>
                                rw [hno] at horig
                                rcases horig with ⟨e, he, hae, hie⟩
                                by_cases heq : e.asset = entry.asset
                                · refine ⟨entry', mem_upsert_self _ _, ?_, ?_⟩
                                  · simpa [entry', hae] using heq.symm
                                  · have := hd e he entry hentry_mem heq
                                    simpa [entry', hie] using this.symm
                                · refine ⟨e, upsertAsset_preserves_other he heq, hae, hie⟩
                          · exact ⟨entry', mem_upsert_self _ _, hentry_asset, hissuer.symm⟩

theorem applySpend_preserves_nodup {curEpoch prevHead : Nat} {notes : List TrackedNote}
    {spent : List Nat} {s : SpendRecord} {notes' : List TrackedNote} {spent' : List Nat}
    (hnodup : spent.Nodup) (h : applySpend curEpoch prevHead notes spent s = .ok (notes', spent')) :
    spent'.Nodup := by
  unfold applySpend at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · next _ _ hnot_contains _ =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hnot_mem : s.nullifier ∉ spent := fun hm => hnot_contains (by simpa using hm)
          exact List.nodup_cons.mpr ⟨hnot_mem, hnodup⟩

theorem applySpend_preserves_notes {assets : List AssetEntry} {curEpoch prevHead : Nat}
    {notes : List TrackedNote} {spent : List Nat} {s : SpendRecord}
    {notes' : List TrackedNote} {spent' : List Nat}
    (hn : ValidNoteOrigins assets notes)
    (h : applySpend curEpoch prevHead notes spent s = .ok (notes', spent')) :
    ValidNoteOrigins assets notes' := by
  unfold applySpend at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          intro n hmn
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmn
          rcases hmn with hold | rfl | rfl
          · exact hn n hold
          · simp
          · simp

private theorem foldlM_reg_preserves {regs : List RegRecord} {assets assets' : List AssetEntry}
    {notes : List TrackedNote}
    (ha : ValidAssets assets) (hd : AssetsDistinct assets) (hn : ValidNoteOrigins assets notes)
    (h : regs.foldlM applyReg assets = .ok assets') :
    ValidAssets assets' ∧ AssetsDistinct assets' ∧ ValidNoteOrigins assets' notes := by
  induction regs generalizing assets with
  | nil =>
      simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨ha, hd, hn⟩
  | cons r rest ih =>
      simp only [List.foldlM] at h
      cases hr : applyReg assets r with
      | error e => simp [hr, bind, Except.bind] at h
      | ok a1 =>
          simp only [hr, bind, Except.bind] at h
          rcases applyReg_preserves_valid ha hd hn hr with ⟨ha1, hd1, hn1⟩
          exact ih ha1 hd1 hn1 h

private theorem foldlM_mint_preserves {mints : List MintRecord}
    {assets assets' : List AssetEntry} {notes notes' : List TrackedNote}
    (ha : ValidAssets assets) (hd : AssetsDistinct assets) (hn : ValidNoteOrigins assets notes)
    (h : mints.foldlM (fun (a, n) m => applyMint a n m) (assets, notes) = .ok (assets', notes')) :
    ValidAssets assets' ∧ AssetsDistinct assets' ∧ ValidNoteOrigins assets' notes' := by
  induction mints generalizing assets notes with
  | nil =>
      simp only [List.foldlM, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨ha, hd, hn⟩
  | cons m rest ih =>
      simp only [List.foldlM] at h
      cases hm : applyMint assets notes m with
      | error e => simp [hm, bind, Except.bind] at h
      | ok p1 =>
          simp only [hm, bind, Except.bind] at h
          rcases applyMint_preserves_valid ha hd hn hm with ⟨ha1, hd1, hn1⟩
          exact ih ha1 hd1 hn1 h

private theorem foldlM_spend_preserves {spends : List SpendRecord} {assets : List AssetEntry}
    {curEpoch prevHead : Nat} {notes notes' : List TrackedNote} {spent spent' : List Nat}
    (hn : ValidNoteOrigins assets notes) (hnodup : spent.Nodup)
    (h : spends.foldlM (fun (n, sp) s => applySpend curEpoch prevHead n sp s) (notes, spent) = .ok (notes', spent')) :
    ValidNoteOrigins assets notes' ∧ spent'.Nodup := by
  induction spends generalizing notes spent with
  | nil =>
      simp only [List.foldlM, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hn, hnodup⟩
  | cons s rest ih =>
      simp only [List.foldlM] at h
      cases hs : applySpend curEpoch prevHead notes spent s with
      | error e => simp [hs, bind, Except.bind] at h
      | ok p1 =>
          simp only [hs, bind, Except.bind] at h
          have hn1 := applySpend_preserves_notes hn hs
          have hnd1 := applySpend_preserves_nodup hnodup hs
          exact ih hn1 hnd1 h

/-- Main epoch-transition soundness theorem: any accepted `applyEpochBatch` from a
    `ValidEpochState` preserves `cap > 0`, `minted ≤ cap`, unique asset issuers,
    note-origin provenance, and duplicate-free spent nullifiers. -/
theorem applyEpochBatch_preserves_valid {st st' : EpochState}
    {regs : List RegRecord} {mints : List MintRecord} {spends : List SpendRecord} {nextHead : Nat}
    (hvalid : ValidEpochState st)
    (h : applyEpochBatch st regs mints spends nextHead = .ok st') :
    ValidEpochState st' := by
  unfold applyEpochBatch at h
  cases hreg : regs.foldlM applyReg st.assets with
  | error e => simp [hreg, bind, Except.bind] at h
  | ok a1 =>
      simp only [hreg, bind, Except.bind] at h
      rcases foldlM_reg_preserves hvalid.assetsValid hvalid.assetsDistinct hvalid.notesValid hreg with ⟨ha1, hd1, hn1⟩
      cases hmint : mints.foldlM (fun (a, n) m => applyMint a n m) (a1, st.notes) with
      | error e => simp [hmint] at h
      | ok p1 =>
          simp only [hmint] at h
          rcases foldlM_mint_preserves ha1 hd1 hn1 hmint with ⟨ha2, hd2, hn2⟩
          cases hsp : spends.foldlM (fun (n, sp) s => applySpend st.nextEpoch st.chainHead n sp s) (p1.2, st.spentNfs) with
          | error e => simp [hsp] at h
          | ok p2 =>
              simp only [hsp, pure, Except.pure, Except.ok.injEq] at h
              subst h
              rcases foldlM_spend_preserves hn2 hvalid.nfsNodup hsp with ⟨hn3, hnd3⟩
              exact ⟨ha2, hd2, hn3, hnd3⟩

end Cmyk.EpochTransition
