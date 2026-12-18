/-!
  Cmyk.IssuerExec — Executable transactional `IssuerHistory` replay engine
  enforcing asset registration uniqueness, issuer authority, monotonic minting,
  and supply-cap turnstile invariants.
-/

namespace Cmyk.IssuerExec

/-- Executable issuer history event. -/
inductive IssuerEvent where
  | register (asset issuer cap : Nat)
  | mint (asset issuer before after cap : Nat)
  deriving Repr, DecidableEq

/-- Per-asset tracked issuer state `(asset, issuer, minted, cap)`. -/
structure AssetEntry where
  asset  : Nat
  issuer : Nat
  minted : Nat
  cap    : Nat
  deriving Repr, DecidableEq

abbrev IssuerState := List AssetEntry

private def findAsset? (st : IssuerState) (asset : Nat) : Option AssetEntry :=
  st.find? (fun e => e.asset == asset)

private def upsertAsset (st : IssuerState) (entry : AssetEntry) : IssuerState :=
  match st with
  | [] => [entry]
  | e :: rest =>
      if e.asset == entry.asset then entry :: rest
      else e :: upsertAsset rest entry

/-- Applies a single `IssuerEvent` transactionally, failing on any invariant violation. -/
def applyIssuerEvent (st : IssuerState) : IssuerEvent → Except String IssuerState
  | .register asset issuer cap => do
      if (findAsset? st asset).isSome then
        throw s!"asset {asset} already registered"
      if cap == 0 then
        throw s!"asset {asset} cap must be non-zero"
      return upsertAsset st { asset, issuer, minted := 0, cap }
  | .mint asset issuer before after cap => do
      let some entry := findAsset? st asset
        | throw s!"asset {asset} is not registered"
      if entry.issuer != issuer then
        throw s!"issuer mismatch for asset {asset}"
      if entry.cap != cap then
        throw s!"cap mismatch for asset {asset}"
      if entry.minted != before then
        throw s!"mint before={before} does not match current minted={entry.minted}"
      if after < before then
        throw s!"mint underflow: after={after} < before={before}"
      if after > entry.cap then
        throw s!"mint cap exceeded: after={after} > cap={entry.cap}"
      return upsertAsset st { entry with minted := after }

/-- Replays an ordered `IssuerHistory` from genesis empty state. -/
def replayIssuerHistory (events : List IssuerEvent) : Except String IssuerState :=
  events.foldlM applyIssuerEvent []

end Cmyk.IssuerExec
