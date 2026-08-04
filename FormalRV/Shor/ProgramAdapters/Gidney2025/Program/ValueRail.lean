import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityStepChannels
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ THE VALUE RAIL — bit-value semantics that can SEE the measurement

## Why this module exists

`DensityStepChannels` §13 PROVES that the repo's existing value vocabulary cannot state a
Gidney-2025 correctness theorem: `Represents` is defined on `Circ.applyNat`, and `applyNat`
(`GateLang.lean:238-249`) sends `.H`, `.measure`, `.cif`, `.prim`, `.call` and `.inv` to the
IDENTITY.  On a measured circuit it is the action of the measurement-free skeleton, so a
`Represents` about any gadget in this development would be a theorem about `skip`.

`Circ.runAt` (`GateLang.lean:871`) is the rail that can:

* `St` carries TWO registers — `q` (wires) and `c` (classical slots);
* `.measure q c` WRITES `s.c` at slot `c.eval` with the value read from wire `off + q.eval`;
* `.cif c b` BRANCHES on `rd s.c`, so feed-forward is real;
* `.embed o b` shifts the wire offset but NOT the classical slot — the asymmetry the whole
  deferred-guard analysis turns on.

## ⚠ STATUS — read this before building on the file

This is the FIRST BRICK of the value column, and it is deliberately small.  What is machine-checked
here is the JUSTIFICATION for the column and the SEPARATION between the two rails (§1), plus the
measured primitive's behaviour at a concrete state (§2).

**What is NOT here yet, and exactly what it needs.**  The ∀-state form of §2 —
"`mz` records the bit and clears the wire, for every `St`" — requires an `rd`/`wr` algebra
(`rd_wr_self`, `rd_wr_of_ne`, `rd_growTo`) that **does not exist anywhere in the repo**: `rd` is
`Array.getD` and `wr` is `(growTo s (i+1)).set! i b`, and no lemma about either pair was ever
proved.  That algebra is the immediate next increment; it is ordinary `Array` reasoning, but it must
be written against the toolchain's actual `Array.getD`/`set!` API rather than guessed.

⚠ AND ONE HONEST LIMIT OF THE RAIL ITSELF, pinned in §3: `runAt`'s `.H` arm is the identity, so an
X-BASIS release (`mx_rz = H ; measure ; cif`) is modelled here as a DETERMINISTIC clear-to-zero.
That is faithful for `mz` (`del_by_equal_to`, where the register is asserted zero) and NOT faithful
for `mx_rz` (whose outcome is genuinely random).  The rail must not be used to claim anything about
the X-basis releases until it carries a distribution.
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. ★★★★★ THE TWO RAILS ARE GENUINELY DIFFERENT — the justification, machine-checked -/

/-- ⚠★★★★★ **ON `applyNat`, `mz` IS THE IDENTITY.**  This is why `Represents` cannot state a
correctness theorem for any gadget in this development: the measurement and the feed-forward are
both erased, so the claim collapses to one about the measurement-free skeleton. -/
theorem applyNat_cannot_see_mz (env : VarEnv) (q : GExpr) (f : Nat → Bool) :
    Circ.applyNat env (Circ.mz q) f = f := rfl

/-- ★★★★★ **ON `runAt`, IT IS NOT.**  At a state whose wire is set, the measured primitive changes
the state — so the two rails disagree, and the disagreement is exactly the measurement. -/
theorem runAt_can_see_mz :
    rd (Circ.runAt [] [] 0 (Circ.mz (GExpr.lit 0)) { q := #[true], c := #[] }).q 0 = false
    ∧ rd (#[true] : Array Bool) 0 = true := ⟨rfl, rfl⟩

/-! ## §2. ★★★★★ THE MEASURED PRIMITIVE, AT A CONCRETE STATE

`Circ.mz q = .seq (.measure q q) (.cif q (.X q))` (`GateLang.lean:209`).  On `runAt`:
1. `.measure q q` copies wire `off + q` into classical slot `q`;
2. `.cif q (.X q)` reads that slot and, if set, flips wire `off + q`.

So the wire ends at `false` whatever it held, and the slot holds what the wire held — the
`del_by_equal_to(0)` / measured-uncompute primitive, exactly.

⚠ THE INDEX ASYMMETRY IS VISIBLE HERE and is the whole deferred-guard story: the WIRE is
`off + q.eval` but the classical SLOT is `q.eval`, unshifted.  `runAt` does not shift classical
slots through `embed`. -/

/-- ★★★★★ **THE BIT IS RECORDED AND THE WIRE IS CLEARED** — wire set. -/
theorem mz_records_and_clears_one :
    (Circ.runAt [] [] 0 (Circ.mz (GExpr.lit 0)) { q := #[true], c := #[] }).q = #[false]
    ∧ (Circ.runAt [] [] 0 (Circ.mz (GExpr.lit 0)) { q := #[true], c := #[] }).c = #[true] :=
  ⟨rfl, rfl⟩

/-- ★★★★★ …and wire clear: the slot records `false` and the wire is left alone. -/
theorem mz_records_and_clears_zero :
    (Circ.runAt [] [] 0 (Circ.mz (GExpr.lit 0)) { q := #[false], c := #[] }).q = #[false]
    ∧ (Circ.runAt [] [] 0 (Circ.mz (GExpr.lit 0)) { q := #[false], c := #[] }).c = #[false] :=
  ⟨rfl, rfl⟩

/-- ★★★★★ **THE FEED-FORWARD IS REAL**: a later `cif` on the recorded slot fires exactly when the
measured wire was set.  This is the behaviour `applyNat` erases entirely. -/
theorem cif_sees_the_record :
    (Circ.runAt [] [] 0
      (Circ.seq (Circ.mz (GExpr.lit 0)) (Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1))))
      { q := #[true], c := #[] }).q = #[false, true]
    ∧ (Circ.runAt [] [] 0
        (Circ.seq (Circ.mz (GExpr.lit 0)) (Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1))))
        { q := #[false], c := #[] }).q = #[false] :=
  ⟨rfl, rfl⟩

/-- ⚠★★★★★ **THE `embed` ASYMMETRY, AT A CONCRETE STATE.**  Under `embed 3`, the WIRE moves to
`3 + 0` but the classical SLOT stays at `0`.  This is exactly the divergence
`DensityStepChannels` §7 records for `gLoop4Step`'s guard, now visible on the value rail. -/
theorem embed_shifts_wires_not_slots :
    (Circ.runAt [] [] 0 (Circ.embed (GExpr.lit 3) (Circ.mz (GExpr.lit 0)))
      { q := #[false, false, false, true], c := #[] }).q = #[false, false, false, false]
    ∧ (Circ.runAt [] [] 0 (Circ.embed (GExpr.lit 3) (Circ.mz (GExpr.lit 0)))
        { q := #[false, false, false, true], c := #[] }).c = #[true] :=
  ⟨rfl, rfl⟩

/-! ## §3. ⚠ THE RAIL'S OWN LIMIT — pinned, so nobody quotes past it -/

/-- ⚠★★★★ `runAt`'s `.H` arm is the IDENTITY. -/
theorem runAt_cannot_see_hadamard
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) (s : St) :
    Circ.runAt env aenv off (Circ.H q) s = s := rfl

/-- ⚠★★★★★ …so the X-basis release and the Z-basis release are INDISTINGUISHABLE on this rail.
Faithful for `mz`; NOT faithful for `mx_rz`, whose outcome is genuinely random.  Any `mx_rz` claim
needs a distribution-carrying semantics, which this rail does not have. -/
theorem runAt_conflates_mx_and_mz
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) (s : St) :
    Circ.runAt env aenv off (Circ.seq (Circ.H q) (Circ.mz q)) s
      = Circ.runAt env aenv off (Circ.mz q) s := rfl

end FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.applyNat_cannot_see_mz
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.runAt_can_see_mz
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.mz_records_and_clears_one
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.mz_records_and_clears_zero
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.cif_sees_the_record
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.embed_shifts_wires_not_slots
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.runAt_cannot_see_hadamard
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.ValueRail.runAt_conflates_mx_and_mz
