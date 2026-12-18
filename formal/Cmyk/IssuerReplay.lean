import Cmyk.MintHistory

namespace Cmyk.IssuerReplay

open Cmyk.MintHistory Cmyk.TxSteps

/-- Public fields committed by the registration and mint folds. For an asset,
    the counter identifies the issuer generation that the mint consumes.
    The commitment of that private input note is absent from the transcript. -/
inductive Record where
  | register (asset issuer cap stateCm : Nat)
  | mint (asset issuer before after cap nextStateCm : Nat)

def Record.asset : Record → Nat
  | .register asset .. | .mint asset .. => asset

def Record.event : Record → Event
  | .register asset _ cap _ => .register asset cap 0
  | .mint asset _ before after _ _ => .mint asset before after (after - before)

/-- The domain and ordered field inputs used by an issuer fold. -/
def issuerStep (tagged : Nat → List Nat → Fp) (acc : Fp) : Record → Fp
  | .register asset issuer cap cm => tagged 0x434d594b4952 [acc.val, asset, issuer, cap, cm]
  | .mint asset issuer before after cap cm =>
      tagged 0x434d594b494d [acc.val, asset, issuer, before, after, cap, cm]

/-- The ordered issuer-sidecar hash schedule used by both epoch folds. -/
def issuerAccumulator (tagged : Nat → List Nat → Fp) (records : List Record) : Fp :=
  records.foldl (issuerStep tagged) (⟨0, pasta_p_pos⟩ : Fp)

theorem issuerAccumulator_append_record (tagged : Nat → List Nat → Fp)
    (prior : List Record) (record : Record) :
    issuerAccumulator tagged (prior ++ [record]) =
      issuerStep tagged (issuerAccumulator tagged prior) record := by
  simp [issuerAccumulator, List.foldl_append]

private def issuerStateContract : Nat := 0x434d594b4953

private def issuerStateCommitment (tagged : Nat → List Nat → Fp)
    (asset address counter rho : Nat) : Nat :=
  (tagged 0x434d594b434d [0, asset, address, counter, issuerStateContract, 0, rho]).val % TWO_252

/-- The public projection of the transaction constraints checked by the folds.
    Each fold publishes the commitment to a zero-valued issuer state note for
    the same asset, with counter zero at genesis or the updated mint counter. -/
inductive FromIssuerFold (tagged : Nat → List Nat → Fp)
    (hashAsset : Fp → Fp → Fp → Fp → Fp) : Fp → Record → Prop where
  | register (r : Registration hashAsset) (stateNkc stateRho : Fp) :
      FromIssuerFold tagged hashAsset r.foldEpoch (.register r.asset.val r.issuer.val r.cap.val
        (issuerStateCommitment tagged r.asset.val
          (tagged 0x434d594b4144 [r.issuer.val, stateNkc.val]).val 0 stateRho.val))
  | mint {HAddr HPk HRho HAsset} (epoch : Fp)
      (m : TxMintAccepts HAddr HPk HRho HAsset issuerStateContract) :
      FromIssuerFold tagged hashAsset epoch
        (.mint m.sp_asset (HPk m.issuer_secret 0 % PASTA_P) m.minted_before m.minted_after m.supply_cap
          (issuerStateCommitment tagged m.sp_asset m.sp_addr m.minted_after m.next_state_rho))

structure Live where
  issuer : Nat
  cap : Nat
  counter : Nat
  cm : Nat

/-- One asset's projection of the checks in Rust's IssuerHistory. -/
def advance : Option Live → Record → Option Live
  | none, .register _ issuer cap cm => some ⟨issuer, cap, 0, cm⟩
  | some current, .mint _ issuer before after cap cm =>
      if current.issuer = issuer ∧ current.cap = cap ∧ current.counter = before ∧
          before < after ∧ after ≤ cap
      then some ⟨issuer, cap, after, cm⟩
      else none
  | _, _ => none

def replay : Option Live → List Record → Option (Option Live)
  | live, [] => some live
  | live, r :: rs => (advance live r).bind fun next => replay (some next) rs

def Related : Option Live → Option State → Prop
  | none, none => True
  | some live, some state =>
      live.cap = state.cap ∧ live.counter = state.counter ∧ state.live = state.counter ∧
      ∀ id ∈ state.created, id ≤ state.counter
  | _, _ => False

private theorem advance_sound {tagged hashAsset epoch asset events live state record next}
    (history : Accepted asset events state) (related : Related live state)
    (fromFold : FromIssuerFold tagged hashAsset epoch record) (sameAsset : record.asset = asset)
    (check : advance live record = some next) :
    ∃ nextState, Accepted asset (record.event :: events) (some nextState) ∧
      Related (some next) (some nextState) := by
  cases fromFold with
  | register r stateNkc stateRho =>
      cases live with
      | some current => simp [advance] at check
      | none =>
          cases state with
          | some state => simp [Related] at related
          | none =>
              simp [advance] at check
              subst next
              simp only [Record.asset] at sameAsset
              refine ⟨⟨r.cap.val, 0, 0, [0]⟩, ?_, ?_⟩
              · simpa [Record.event, sameAsset] using
                  (Accepted.register (cap := r.cap.val) (initial := 0) history)
              · simp [Related]
  | mint epoch m =>
      cases live with
      | none => simp [advance] at check
      | some current =>
          cases state with
          | none => simp [Related] at related
          | some state =>
              simp only [advance] at check
              split at check
              next valid =>
                obtain ⟨_, cap, before, increasing, _⟩ := valid
                obtain ⟨capEq, counterEq, liveEq, bound⟩ := related
                have source : m.minted_before = state.live := before.symm.trans (counterEq.trans liveEq.symm)
                have hbefore : m.minted_before = state.counter := before.symm.trans counterEq
                have hcap : m.supply_cap = state.cap := cap.symm.trans capEq
                have fresh : m.minted_after ∉ state.created := by
                  intro old
                  have := bound _ old
                  omega
                obtain ⟨_, exactMint, _, _⟩ := tx_mint_turnstile_sound m
                simp only [Option.some.injEq] at check
                subst next
                refine ⟨⟨state.cap, m.minted_after, m.minted_after, m.minted_after :: state.created⟩, ?_, ?_⟩
                · change m.sp_asset = asset at sameAsset
                  have accepted := Accepted.mint m history source fresh sameAsset hbefore hcap
                  have amount : m.minted_after - m.minted_before = m.amount := by omega
                  simpa [Record.event, amount, sameAsset] using accepted
                · refine ⟨hcap, rfl, rfl, ?_⟩
                  intro id created
                  rcases List.mem_cons.mp created with rfl | old
                  · exact Nat.le_refl _
                  · rw [hbefore] at increasing
                    exact Nat.le_trans (bound _ old) (Nat.le_of_lt increasing)
              next => contradiction

private theorem replay_sound_from {tagged hashAsset asset records live state events result}
    (history : Accepted asset events state) (related : Related live state)
    (all : ∀ r ∈ records, r.asset = asset ∧ ∃ epoch, FromIssuerFold tagged hashAsset epoch r)
    (checked : replay live records = some result) :
    ∃ final, Accepted asset (records.reverse.map Record.event ++ events) final ∧ Related result final := by
  induction records generalizing live state events with
  | nil =>
      simp [replay] at checked
      subst result
      exact ⟨state, by simpa using history, related⟩
  | cons r rs ih =>
      cases h : advance live r with
      | none => simp [replay, h] at checked
      | some next =>
          obtain ⟨sameAsset, epoch, folded⟩ := all r (List.mem_cons_self ..)
          obtain ⟨nextState, nextHistory, nextRelated⟩ := advance_sound history related folded sameAsset h
          obtain ⟨final, accepted, finalRelated⟩ := ih nextHistory nextRelated
            (fun r mem => all r (List.mem_cons_of_mem _ mem)) (by simpa [replay, h] using checked)
          exact ⟨final, by simpa [List.reverse_cons, List.append_assoc] using accepted, finalRelated⟩

/-- Statement supplied by sound verification of a sealed epoch. The folded
    list denotes the ordered outputs of the actual issuer folds. The published
    list is the wallet's decoded sidecar. The header commits to the folded list. -/
structure Epoch (tagged : Nat → List Nat → Fp) (hashAsset : Fp → Fp → Fp → Fp → Fp) where
  number : Fp
  nextNumber : Nat
  previous : Fp
  endHead : Fp
  digest : Fp
  folded : List Record
  published : List Record
  proofDigest : issuerAccumulator tagged folded = digest
  checkedDigest : issuerAccumulator tagged published = digest
  foldSound : ∀ r ∈ folded, FromIssuerFold tagged hashAsset number r

/-- The native anchor verifier checks these boundaries before a wallet
    advances its issuer history. Bitcoin supplies the canonical sequence. -/
def checkedChain {tagged hashAsset} (number : Nat) (head : Fp) :
    List (Epoch tagged hashAsset) → Bool
  | [] => true
  | epoch :: rest =>
      (epoch.number.val == number) && (epoch.previous.val == head.val) &&
        decide (number < epoch.nextNumber) && checkedChain epoch.nextNumber epoch.endHead rest

/-- Per-asset projection of a wallet replay from genesis, after proof and
    sidecar digest verification by the anchor verifier. -/
def validate {tagged hashAsset} (genesis : Fp) (asset : Nat)
    (epochs : List (Epoch tagged hashAsset)) : Option (Option Live) :=
  if checkedChain 0 genesis epochs then
    replay none ((epochs.flatMap Epoch.published).filter (fun r => r.asset == asset))
  else none

/-- An authenticated sidecar and a successful public replay imply the
    existing history relation. The binding premise applies to these opened
    digests. Epoch soundness supplies the projection of the Ragu proof. -/
theorem accepted_from_epoch_replay {tagged hashAsset asset result}
    (epochs : List (Epoch tagged hashAsset))
    (binding : ∀ e ∈ epochs, issuerAccumulator tagged e.published = issuerAccumulator tagged e.folded → e.published = e.folded)
    (checked : replay none ((epochs.flatMap Epoch.published).filter (fun r => r.asset == asset)) = some result) :
    ∃ final,
      Accepted asset (((epochs.flatMap Epoch.published).filter (fun r => r.asset == asset)).reverse.map Record.event)
        final ∧ Related result final := by
  have all : ∀ r ∈ (epochs.flatMap Epoch.published).filter (fun r => r.asset == asset),
      r.asset = asset ∧ ∃ epoch, FromIssuerFold tagged hashAsset epoch r := by
    intro r member
    obtain ⟨inPublished, sameAsset⟩ := List.mem_filter.mp member
    obtain ⟨epoch, inEpochs, inEpoch⟩ := List.mem_flatMap.mp inPublished
    have bound := binding epoch inEpochs (epoch.checkedDigest.trans epoch.proofDigest.symm)
    exact ⟨beq_iff_eq.mp sameAsset, epoch.number, epoch.foldSound r (bound ▸ inEpoch)⟩
  obtain ⟨final, accepted, related⟩ :=
    replay_sound_from (Accepted.empty (asset := asset)) (by trivial) all checked
  exact ⟨final, by simpa using accepted, related⟩

/-- Combining verification, boundary checks from the genesis cursor, and
    the replay checks gives the issuance invariant for the public state.
    The live commitment is carried by the records. The theorem tracks unique
    consumption by asset and generation, the counter of its issuer state. -/
theorem registered_epoch_replay_sound {tagged hashAsset asset genesis live}
    (epochs : List (Epoch tagged hashAsset))
    (binding : ∀ e ∈ epochs, issuerAccumulator tagged e.published = issuerAccumulator tagged e.folded → e.published = e.folded)
    (checked : validate genesis asset epochs = some (some live)) :
    let events := ((epochs.flatMap Epoch.published).filter (fun r => r.asset == asset)).reverse.map Record.event
    registrations events = 1 ∧ (consumed events).Nodup ∧
      issuance events = live.counter ∧ issuance events ≤ live.cap := by
  by_cases chain : checkedChain 0 genesis epochs = true
  · simp only [validate, chain, if_true] at checked
    obtain ⟨final, history, related⟩ := accepted_from_epoch_replay epochs binding checked
    cases final with
    | none => exact False.elim related
    | some state =>
        obtain ⟨genesis, unique, minted, capped⟩ := accepted_issuance history
        obtain ⟨cap, counter, _⟩ := related
        exact ⟨genesis, unique, minted.trans counter.symm, Nat.le_trans capped (Nat.le_of_eq cap.symm)⟩
  · simp [validate, chain] at checked

end Cmyk.IssuerReplay
