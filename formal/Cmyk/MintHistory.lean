import Cmyk.TxSteps
import Cmyk.EpochPermutation

namespace Cmyk.MintHistory

open Cmyk.TxSteps
open Cmyk.EpochPermutation

/-- The registration identity computed by TxRegisterAsset and bound to the
    containing epoch by EpochFoldRegister. The canonical registration key
    is the low 252 bits of the full asset ID. -/
structure Registration (hashAsset : Fp → Fp → Fp → Fp → Fp) where
  issuer : Fp
  cap : Fp
  salt : Fp
  genesisEpoch : Fp
  foldEpoch : Fp
  asset : Fp
  key : Nat
  atGenesis : foldEpoch = genesisEpoch
  assetBinding : asset = hashAsset issuer cap salt genesisEpoch
  keyBinding : key = asset.val % TWO_252
  nonzeroKey : key ≠ 0

/-- Two distinct folds of one asset's registration either give the exact
    asset-hash collision shown here, or would repeat a registration key in
    one epoch. The multiplicity premise links the two folds to the key list
    checked by the epoch permutation proof. -/
theorem duplicate_genesis_requires_collision
    {hashAsset : Fp → Fp → Fp → Fp → Fp}
    (first second : Registration hashAsset) (sameAsset : first.asset = second.asset)
    {folded sorted : Fp → List Nat}
    (permutation : SameNonzeroMultiset (folded first.foldEpoch) (sorted first.foldEpoch))
    (ordered : StrictlySorted (sorted first.foldEpoch))
    (bothFolds : first.foldEpoch = second.foldEpoch → first.key = second.key →
      2 ≤ (folded first.foldEpoch).count first.key) :
    first.genesisEpoch ≠ second.genesisEpoch ∧
      hashAsset first.issuer first.cap first.salt first.genesisEpoch =
        hashAsset second.issuer second.cap second.salt second.genesisEpoch := by
  refine ⟨?_, first.assetBinding.symm.trans (sameAsset.trans second.assetBinding)⟩
  intro sameEpoch
  have sameFold := first.atGenesis.trans (sameEpoch.trans second.atGenesis.symm)
  have sameKey : first.key = second.key := by
    rw [first.keyBinding, second.keyBinding, sameAsset]
  have unique := (epoch_perm_no_drop_no_dup_nonzero permutation ordered).2
    first.key first.nonzeroKey
  have repeated := bothFolds sameFold sameKey
  omega

/-- Issuer events exposed by an authenticated epoch history, newest first.
    The mint source and successor identify issuer states within one asset. -/
inductive Event where
  | register (asset cap initialState : Nat)
  | mint (asset source successor amount : Nat)

def Event.asset : Event → Nat
  | .register asset _ _ | .mint asset _ _ _ => asset

def registrations : List Event → Nat
  | [] => 0
  | .register _ _ _ :: rest => 1 + registrations rest
  | .mint _ _ _ _ :: rest => registrations rest

def consumed : List Event → List Nat
  | [] => []
  | .register _ _ _ :: rest => consumed rest
  | .mint _ source _ _ :: rest => source :: consumed rest

def issuance : List Event → Nat
  | [] => 0
  | .register _ _ _ :: rest => issuance rest
  | .mint _ _ _ amount :: rest => amount + issuance rest

structure State where
  cap : Nat
  counter : Nat
  live : Nat
  created : List Nat

/-- Validation of one asset's projection of the canonical history.
    Registration starts at zero and requires the asset to be absent. A mint
    consumes the current issuer state and creates a fresh successor. -/
inductive Accepted (asset : Nat) : List Event → Option State → Prop where
  | empty : Accepted asset [] none
  | register {events cap initial} :
      Accepted asset events none →
      Accepted asset (.register asset cap initial :: events)
        (some ⟨cap, 0, initial, [initial]⟩)
  | mint {events state source next HAddr HPk HRho HAsset issuerContract}
      (m : TxMintAccepts HAddr HPk HRho HAsset issuerContract) :
      Accepted asset events (some state) →
      source = state.live →
      next ∉ state.created →
      m.sp_asset = asset →
      m.minted_before = state.counter →
      m.supply_cap = state.cap →
      Accepted asset (.mint asset source next m.amount :: events)
        (some ⟨state.cap, m.minted_after, next, next :: state.created⟩)

def CanonicalHistory (events : List Event) (state : Nat → Option State) : Prop :=
  ∀ asset, Accepted asset (events.filter (fun event => event.asset == asset)) (state asset)

private def Invariant (events : List Event) : Option State → Prop
  | none => events = []
  | some state =>
      registrations events = 1 ∧
      (consumed events).Nodup ∧
      issuance events = state.counter ∧
      state.counter ≤ state.cap ∧
      state.live ∈ state.created ∧
      state.live ∉ consumed events ∧
      (∀ source ∈ consumed events, source ∈ state.created)

private theorem accepted_invariant {asset events state}
    (history : Accepted asset events state) : Invariant events state := by
  induction history with
  | empty => rfl
  | register _ ih =>
      have emptyEvents : _ = ([] : List Event) := ih
      subst emptyEvents
      simp [Invariant, registrations, consumed, issuance]
  | @mint events state source next HAddr HPk HRho HAsset issuerContract
      m _ hsource fresh _ hbefore hcap ih =>
      obtain ⟨genesis, unique, minted, withinCap, liveCreated, liveUnspent, allCreated⟩ := ih
      obtain ⟨_, exactMint, turnstile, _⟩ := tx_mint_turnstile_sound m
      subst source
      refine ⟨genesis, List.nodup_cons.mpr ⟨liveUnspent, unique⟩, ?_, ?_,
        List.mem_cons_self .., ?_, ?_⟩
      · change m.amount + issuance events = m.minted_after
        omega
      · rwa [hcap] at turnstile
      · intro used
        cases used with
        | head => exact fresh liveCreated
        | tail _ used => exact fresh (allCreated next used)
      · intro old used
        apply List.mem_cons_of_mem
        cases used with
        | head => exact liveCreated
        | tail _ used => exact allCreated old used

/-- A registered asset has one genesis, distinct consumed issuer identities,
    and cumulative issuance equal to the live counter and within the cap. -/
theorem accepted_issuance {asset events state}
    (history : Accepted asset events (some state)) :
    registrations events = 1 ∧ (consumed events).Nodup ∧
      issuance events = state.counter ∧ issuance events ≤ state.cap := by
  obtain ⟨genesis, unique, minted, withinCap, _⟩ := accepted_invariant history
  exact ⟨genesis, unique, minted, minted ▸ withinCap⟩

/-- The issuance invariant for each registered asset in a canonical history. -/
theorem unique_genesis_single_successor_and_capped {events : List Event}
    {states : Nat → Option State} (history : CanonicalHistory events states)
    {asset : Nat} {state : State} (registered : states asset = some state) :
    let assetEvents := events.filter (fun event => event.asset == asset)
    registrations assetEvents = 1 ∧
    (consumed assetEvents).Nodup ∧
    issuance assetEvents = state.counter ∧ issuance assetEvents ≤ state.cap := by
  have accepted := history asset
  rw [registered] at accepted
  exact accepted_issuance accepted

end Cmyk.MintHistory
