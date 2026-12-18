/-
  Cmyk.WalletCore — Canonical 209-byte `CoinRecord` binary codec matching
  `crates/cmyk-wallet/src/lib.rs` byte-for-byte.

  Wire layout:
  `creationEpoch[8] || value[8] || asset[32] || owner[32] || state[32] || rho[32] || contractId[32] || paramsHash[32] || hasParams[1] [|| params[6 * 32]]`
-/

import Cmyk.Digest

namespace Cmyk.WalletCore

open Cmyk.Digest

structure Note where
  value      : UInt64
  asset      : Digest32
  owner      : Digest32
  state      : Digest32
  rho        : Digest32
  contractId : Digest32
  paramsHash : Digest32

structure CoinRecord where
  creationEpoch : UInt64
  note          : Note
  params        : Option (Array Digest32)

private def pushU64LE (out : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut b := out
  for i in [0:8] do
    let byte := ((v >>> (i * 8).toUInt64) &&& 0xff).toUInt8
    b := b.push byte
  return b

private def readU64LE (ba : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 > ba.size then none
  else Id.run do
    let mut v : UInt64 := 0
    for i in [0:8] do
      let byte := (ba.get! (off + i)).toUInt64
      v := v ||| (byte <<< (i * 8).toUInt64)
    return some v

private def readDigest32 (ba : ByteArray) (off : Nat) : Option Digest32 :=
  if off + 32 > ba.size then none
  else Digest32.ofByteArray? (ba.extract off (off + 32))

/-- Serializes a `CoinRecord` (209 bytes without params, 401 bytes with 6 params). -/
def CoinRecord.toBytes (rec : CoinRecord) : ByteArray :=
  let b := ByteArray.empty
  let b := pushU64LE b rec.creationEpoch
  let b := pushU64LE b rec.note.value
  let b := b ++ rec.note.asset.bytes
  let b := b ++ rec.note.owner.bytes
  let b := b ++ rec.note.state.bytes
  let b := b ++ rec.note.rho.bytes
  let b := b ++ rec.note.contractId.bytes
  let b := b ++ rec.note.paramsHash.bytes
  match rec.params with
  | none => b.push 0
  | some ps =>
      let b := b.push 1
      ps.foldl (fun acc d => acc ++ d.bytes) b

private def optToExcept {α : Type} (msg : String) : Option α → Except String α
  | some a => .ok a
  | none => .error msg

/-- Deserializes a `CoinRecord` from bytes (209 bytes plain, 401 bytes stateful). -/
def CoinRecord.fromBytes (ba : ByteArray) : Except String CoinRecord := do
  let epoch ← optToExcept "truncated creationEpoch" (readU64LE ba 0)
  let value ← optToExcept "truncated value" (readU64LE ba 8)
  let asset ← optToExcept "truncated asset" (readDigest32 ba 16)
  let owner ← optToExcept "truncated owner" (readDigest32 ba 48)
  let state ← optToExcept "truncated state" (readDigest32 ba 80)
  let rho ← optToExcept "truncated rho" (readDigest32 ba 112)
  let contractId ← optToExcept "truncated contractId" (readDigest32 ba 144)
  let paramsHash ← optToExcept "truncated paramsHash" (readDigest32 ba 176)
  if 208 >= ba.size then throw "missing params tag"
  let tag := ba.get! 208
  match tag with
  | 0 =>
      if ba.size != 209 then throw s!"unexpected plain record length {ba.size}"
      return {
        creationEpoch := epoch
        note := { value, asset, owner, state, rho, contractId, paramsHash }
        params := none
      }
  | 1 =>
      if ba.size != 401 then throw s!"unexpected stateful record length {ba.size}"
      let mut ps := #[]
      for i in [0:6] do
        let d ← optToExcept "truncated param" (readDigest32 ba (209 + i * 32))
        ps := ps.push d
      return {
        creationEpoch := epoch
        note := { value, asset, owner, state, rho, contractId, paramsHash }
        params := some ps
      }
  | _ => throw s!"invalid params tag {tag}"

end Cmyk.WalletCore
