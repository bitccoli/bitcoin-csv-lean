# Experimental Lean kernel exports

These gzip files contain self-contained `lean4export` NDJSON dependency closures
for the two generic `Cmyk.CovenantCert` template theorems. They are checked by
`nanoda_lib` in the wallet process. Recipients need neither `lean` nor `lake`.
The wallet pins the compressed BLAKE2b-256 digests and checks the exact Rust
opcode template, policy parameters, and `contract_id` before using a proof.

| Theorem | Raw export | gzip -9 | Compressed BLAKE2b-256 |
| --- | ---: | ---: | --- |
| `payout64OwnerLimb0Prog_satisfies` | 4,759,625 B | 759,853 B | `e42d022d8336878591977b9974669da3fadda272ade376e103c8f2e824a41f8a` |
| `stateLimb0GuardProg_satisfies` | 772,647 B | 122,420 B | `f384e52d524b4a799dcd552ac03ade745fd45cd6e630d4edecd146dc5b080b3a` |

On the development Apple Silicon machine, a fresh process running the
`pcc_exported` test binary with `PATH=/nonexistent` verified the payout export
in 196 ms and the state export in 22 ms. Wire sizes were 759,871 B and
122,430 B respectively. These are observations, not verification-time bounds.

The canonical wire codec also supports a compact reference to these pinned
template digests: 46 B for a payout certificate or 38 B for a state guard.
Version 3 encrypted backups now store each gzip artifact once by digest and
then store compact references per contract ID. Older version 3 backups with
inline certificates remain readable. A source-only certificate without an
export is omitted from the backup's trust cache; its coin record is retained
and restores as uncertified until the wallet checks a certificate again.

The exports were generated using Lean 4.14.0, `lean4export` tag v4.15.0
adapted to the 4.14.0 toolchain, and `nanoda_lib` commit
`7aa17cf6d5aca6a298db935f5a317076db2d1e25`. The payout theorem was
exported with:

```sh
cd formal
lake env lean4export Cmyk.CovenantCert -- Cmyk.CovenantCert.payout64OwnerLimb0Prog_satisfies > payout.ndjson
gzip -9 -n payout.ndjson
```

Use `stateLimb0GuardProg_satisfies` for the other theorem. The export tool is
not a runtime dependency. The wallet's Rust kernel checker allows only
`propext`, `Classical.choice`, and `Quot.sound` axioms.

This is a template proof, not a full proof of STARK soundness or Poseidon2
collision resistance. `VmPccBridge.lean` states the row and code-binding
premises for the current templates. A proof deriving its row schedule premises
from the final hash-bound AIR trace remains open. The source-elaboration
checker remains available for experimental compatibility and has a larger
trusted computing base.
