/-
  Cmyk.Digest — Field-agnostic 32-byte digests for the Lean 4 host stack.
  Keeps Lean 4 wallet, anchor, and FFI layers independent of Pasta vs. Plonky3.
-/

namespace Cmyk.Digest

structure Digest32 where
  bytes : ByteArray
  size_eq : bytes.size = 32

def Digest32.zero : Digest32 :=
  ⟨ByteArray.mk (Array.mkArray 32 0), by simp [ByteArray.size]⟩

def Digest32.ofByteArray? (ba : ByteArray) : Option Digest32 :=
  if h : ba.size = 32 then some ⟨ba, h⟩ else none

def Digest32.toHex (d : Digest32) : String :=
  Id.run do
    let mut s := ""
    for i in [0:32] do
      let b := d.bytes.get! (31 - i)
      let hi := b.toNat / 16
      let lo := b.toNat % 16
      let hexChar (n : Nat) : Char :=
        if n < 10 then Char.ofNat ('0'.toNat + n)
        else Char.ofNat ('a'.toNat + (n - 10))
      s := s.push (hexChar hi) |>.push (hexChar lo)
    return s

instance : BEq Digest32 where
  beq a b := a.bytes.data == b.bytes.data

end Cmyk.Digest
