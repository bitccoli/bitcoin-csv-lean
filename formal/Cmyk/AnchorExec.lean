import Cmyk.Anchor

/-!
  Cmyk.AnchorExec — Executable Mode A (`OP_RETURN`) anchor codec matching
  `crates/cmyk-zk/src/anchor.rs` byte-for-byte (`81 + 64 * count` bytes):
  `b"CMYK"[4] || version[1] || epoch[8] || chain_end[32] || imt_root[32] || count[4] || entries[64 * count]`.
-/

namespace Cmyk.AnchorExec

open Cmyk.Anchor

def opReturnMagic : ByteArray := ByteArray.mk #[0x43, 0x4d, 0x59, 0x4b] -- "CMYK"
def opReturnVersion : UInt8 := 1
def opReturnHeaderBytes : Nat := 81
def opReturnEntryBytes : Nat := 64

structure NullifierEntry where
  nfE : ByteArray
  tag : ByteArray
  deriving Inhabited

structure OpReturnPayload where
  epoch    : UInt64
  chainEnd : ByteArray
  imtRoot  : ByteArray
  entries  : Array NullifierEntry

private def pushU32LE (out : ByteArray) (v : UInt32) : ByteArray := Id.run do
  let mut b := out
  for i in [0:4] do
    b := b.push (((v >>> (i * 8).toUInt32) &&& 0xff).toUInt8)
  return b

private def pushU64LE (out : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut b := out
  for i in [0:8] do
    b := b.push (((v >>> (i * 8).toUInt64) &&& 0xff).toUInt8)
  return b

private def readU32LE (ba : ByteArray) (off : Nat) : Option UInt32 :=
  if off + 4 > ba.size then none
  else Id.run do
    let mut v : UInt32 := 0
    for i in [0:4] do
      v := v ||| ((ba.get! (off + i)).toUInt32 <<< (i * 8).toUInt32)
    return some v

private def readU64LE (ba : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 > ba.size then none
  else Id.run do
    let mut v : UInt64 := 0
    for i in [0:8] do
      v := v ||| ((ba.get! (off + i)).toUInt64 <<< (i * 8).toUInt64)
    return some v

/-- Encodes a batched Mode A `OP_RETURN` payload (`81 + 64 * entries.size` bytes). -/
def encodeOpReturn (p : OpReturnPayload) : Except String ByteArray := do
  if p.chainEnd.size != 32 then
    throw s!"expected 32-byte chain_end, got {p.chainEnd.size}"
  if p.imtRoot.size != 32 then
    throw s!"expected 32-byte imt_root, got {p.imtRoot.size}"
  let mut out := opReturnMagic
  out := out.push opReturnVersion
  out := pushU64LE out p.epoch
  out := out ++ p.chainEnd
  out := out ++ p.imtRoot
  out := pushU32LE out p.entries.size.toUInt32
  for e in p.entries do
    if e.nfE.size != 32 || e.tag.size != 32 then
      throw "each NullifierEntry must have 32-byte nf_e and 32-byte tag"
    out := out ++ e.nfE ++ e.tag
  return out

/-- Decodes a batched Mode A `OP_RETURN` payload. -/
def decodeOpReturn (payload : ByteArray) : Except String OpReturnPayload := do
  if payload.size < opReturnHeaderBytes then
    throw s!"OP_RETURN payload too short: {payload.size}"
  if (payload.extract 0 4).data != opReturnMagic.data then
    throw "OP_RETURN magic mismatch"
  if payload.get! 4 != opReturnVersion then
    throw s!"unsupported OP_RETURN version {payload.get! 4}"
  let some epoch := readU64LE payload 5 | throw "truncated epoch"
  let chainEnd := payload.extract 13 45
  let imtRoot := payload.extract 45 77
  let some count := readU32LE payload 77 | throw "truncated count"
  let expectedLen := opReturnHeaderBytes + count.toNat * opReturnEntryBytes
  if payload.size != expectedLen then
    throw s!"OP_RETURN length mismatch: got {payload.size}, expected {expectedLen}"
  let mut entries := #[]
  for i in [0:count.toNat] do
    let base := opReturnHeaderBytes + i * opReturnEntryBytes
    entries := entries.push {
      nfE := payload.extract base (base + 32)
      tag := payload.extract (base + 32) (base + 64)
    }
  return { epoch, chainEnd, imtRoot, entries }

/-- Executable canonical epoch selector mirroring `select_canonical_epoch`. -/
def selectCanonical (expEpoch expPrev minConf : Nat) (candidates : List Candidate) :
    Option Candidate :=
  selectAux expEpoch expPrev minConf candidates none

end Cmyk.AnchorExec
