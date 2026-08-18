/-
  FormalRV.Descent.MeasuredPPMGap — **WHY THE EXISTING `Circ → PPM` ARROW CANNOT TAKE THE
  GIDNEY-2025 MEASURED FRAGMENT.**

  The repo already has a proved `Circ → PPM` compiler: `Circ.toPPM?` (`Descent/PPMCompile.lean:190`),
  with a per-branch semantic theorem (`toPPM?_denote`, :419) and an anti-erasure anchor
  (`toPPM?_magicT`, :452).  It is what emits the shipped `.sysprog` listings for vanilla Shor's
  arithmetic core.  So the Gidney-2025 → PPM story is NOT "an arrow is missing"; it is a
  **fragment mismatch**, and this file MEASURES that mismatch instead of asserting it.

  Two fragments are in play:

      dFrag  (CircMzFragment.lean:731)  — the density-safe MEASURED fragment the G25 pair rail
                                          and `gidney25_succeeds` are proved over;
      rots?  (PPMCompile.lean:151)      — the domain of the existing PPM lowering.

  Their intersection is exactly the reversible `X`/`CX`/`CCX` arithmetic core:

      dFrag  accepts : skip X CX CCX Rz ctrl(Rz) cif ite forRange forRangeDown embed
                       seq{mz-cell, mx-cell, mx_rz-cell, split}
      rots?  accepts : skip X CX CCX          ite forRange forRangeDown forRangeH embed seq

      IN dFrag, OUT of rots? = { Rz, ctrl(Rz), cif, mz-cell, mx-cell, mx_rz-cell }

  §2 pins each exclusion as a `rfl` theorem on the bare constructor, so the refusal is
  attributable to that constructor and to nothing else.  §3 lifts the cell exclusions to
  arbitrary circuits through the recognisers.  §4 records an ANTI-VACUITY hazard that any future
  emitter must respect.  §5 states what is measured but not kernel-checked, and why.

  ⚠ NOTHING HERE IS A REPAIR.  This file states a gap.  It deliberately does NOT widen `rots?`:
  `rots?`'s `none`-on-`H` is load-bearing for the eighteen `SoundAt` rules in `PPMCompile.lean`
  (:272-364), whose reference `Gate` IR has no `H` constructor at all.  A widening must be a NEW
  arrow carrying an agreement theorem against this one; the repo's own precedent for that shape
  is `Prims.rotsH?_eq_toGate?` (`Descent/Prims.lean:307`).
-/
import FormalRV.Descent.PPMCompile
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityParametric
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Descent.MeasuredPPMGap

open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD arrsD)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
  (dFrag dRev isMz isMx isMxRz mxRzCell isMz_eq_some isMx_eq_some isMxRz_eq_some)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric

/-! ## §1. The fact that makes the gap real, on the shipped syntax.

    ⚠⚠ **RETRACTED, 2026-08-12 — the first guard used to read `dFrag (gOnePrimeOn 0)` and it is
    now FALSE.**  The frozen per-prime body reaches `gidneyModAddBackRec`, whose X-basis release
    records to a CLASSICAL slot different from its own wire; `dFrag` refuses that, so
    `gLoop3Step`/`gUnloop3Step` — and hence `gLoop3`, `gUnloop3`, `gOnePrime` — left the certified
    measured fragment.  `DensityParametric` §21 records the matching upstream retraction
    (`gOnePrimeOn_dFrag` / `_dSafe` / `_channel` are GONE, not renamed).

    The guard below is the TRUE replacement, and it is not a weakening of this file's thesis: this
    module's subject is what the existing `Circ → PPM` arrow REFUSES.  A body outside `dFrag` is a
    fortiori outside the arrow's reach, so §2-§3's exclusions still bite on the object the capstone
    certifies — they now bite for two independent reasons rather than one.

    `dRev` is unchanged and still says the body is NOT reversible, i.e. it really does contain at
    least one release cell. -/

-- ⚠ The shipped per-prime body is OUT of the certified diagonal fragment (was: in it).
#guard ! dFrag (gOnePrimeOn (GExpr.lit 0))
-- ⚠ …and is NOT reversible: it contains measured release cells.
#guard ! dRev (gOnePrimeOn (GExpr.lit 0))

/-! ## §2. THE FRAGMENT BOUNDARY, one `rfl` per excluded constructor.

    Each constructor below is ACCEPTED by `dFrag` (directly, or as part of a release cell) and
    REFUSED by `rots?`, at EVERY environment, array environment and offset. -/

/-- `Rz` — the phase gate.  In `dFrag` (`CircMzFragment.lean:735`), out of `rots?`. -/
theorem rots?_refuses_Rz (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q k : GExpr) :
    Circ.rots? env aenv off (Circ.Rz q k) = none := rfl

/-- `ctrl _ (Rz _ _)` — the controlled phase.  In `dFrag` (`:736`), out of `rots?`. -/
theorem rots?_refuses_ctrl_Rz (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c q k : GExpr) :
    Circ.rots? env aenv off (Circ.ctrl c (Circ.Rz q k)) = none := rfl

/-- `cif` — the classical feed-forward.  In `dFrag` whenever its body is (`:744`), out of
`rots?`.  This is the arm that carries Gidney's measured uncompute. -/
theorem rots?_refuses_cif (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c : GExpr) (b : Circ) :
    Circ.rots? env aenv off (Circ.cif c b) = none := rfl

/-- `measure` — the primitive all three release cells are built from. -/
theorem rots?_refuses_measure (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q c : GExpr) :
    Circ.rots? env aenv off (Circ.measure q c) = none := rfl

/-- `H` — accepted by `dFrag` only INSIDE the `mx` / `mx_rz` release cells, never bare. -/
theorem rots?_refuses_H (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) :
    Circ.rots? env aenv off (Circ.H q) = none := rfl

/-! ## §3. THE THREE RELEASE CELLS, THROUGH THEIR RECOGNISERS.

    §2 is about bare constructors.  What `dFrag` actually accepts are the three *cells*, matched
    by `isMz` / `isMx` / `isMxRz`.  These theorems say the existing arrow refuses **any** circuit
    those recognisers fire on — not merely the literal cell terms — so the exclusion cannot be
    dodged by presenting a cell in a different but recognised form. -/

/-- The Z-basis release cell, wherever it is recognised. -/
theorem rots?_none_of_isMz (env : VarEnv) (aenv : ArrEnv) (off : Nat) {c : Circ} {q : GExpr}
    (h : isMz c = some q) : Circ.rots? env aenv off c = none := by
  rw [isMz_eq_some h]; rfl

/-- The X-basis release cell, wherever it is recognised. -/
theorem rots?_none_of_isMx (env : VarEnv) (aenv : ArrEnv) (off : Nat) {c : Circ} {q : GExpr}
    (h : isMx c = some q) : Circ.rots? env aenv off c = none := by
  rw [isMx_eq_some h]; rfl

/-- The paper's `mx_rz` cell (X-basis release with a diagonal phase fixup), wherever it is
recognised.  This is the cell `Circ.denote` cannot see at all. -/
theorem rots?_none_of_isMxRz (env : VarEnv) (aenv : ArrEnv) (off : Nat) {c : Circ}
    {q : GExpr} {P : Circ} (h : isMxRz c = some (q, P)) :
    Circ.rots? env aenv off c = none := by
  rw [isMxRz_eq_some h]; rfl

/-! ### Propagation — a refusal anywhere in a transparent position refuses the whole program.

    `rots?` is a homomorphism on `seq`/`embed`, so a single refused sub-term is fatal.  These are
    the lemmas that carry §3 from a cell to a whole gadget. -/

theorem rots?_seq_none_left (env : VarEnv) (aenv : ArrEnv) (off : Nat) {a : Circ} (b : Circ)
    (h : Circ.rots? env aenv off a = none) :
    Circ.rots? env aenv off (Circ.seq a b) = none := by
  simp [Circ.rots?, h]

theorem rots?_seq_none_right (env : VarEnv) (aenv : ArrEnv) (off : Nat) (a : Circ) {b : Circ}
    (h : Circ.rots? env aenv off b = none) :
    Circ.rots? env aenv off (Circ.seq a b) = none := by
  cases ha : Circ.rots? env aenv off a <;> simp [Circ.rots?, ha, h]

theorem rots?_embed_none (env : VarEnv) (aenv : ArrEnv) (off : Nat) (o : GExpr) {b : Circ}
    (h : Circ.rots? env aenv (off + o.eval env aenv) b = none) :
    Circ.rots? env aenv off (Circ.embed o b) = none := by
  simp [Circ.rots?, h]

/-! ## §4. ⚠ THE ANTI-VACUITY HAZARD ANY FUTURE EMITTER MUST RESPECT.

    A `some` from `rots?` is NOT by itself evidence that a gadget lowered.  `rots?` evaluates
    loop bounds against the ambient environment, and a loop with zero trips contributes the
    EMPTY rotation list whatever its body is — including a body full of constructs `rots?` would
    otherwise refuse.

    This is not hypothetical.  MEASURED at `env := []`, `aenv := arrsD` (`#eval`, §5): four of
    the six shipped per-prime loops report `isSome = true`, and `gLoop1On`'s rotation list has
    **length 0**.  Its unbound loop bounds (`GExpr.var "W1"`, `"w1"`, …) evaluate to `0` in the
    empty environment, so the "successful" lowering compiled nothing at all.

    ⇒ Any `isSome`-style success theorem about a new emitter MUST be paired with a positive
    trip-count witness, or it certifies the empty program. -/

/-- ★★★★★ **A ZERO-TRIP LOOP LOWERS TO NOTHING, WHATEVER ITS BODY.**  The body is universally
quantified: it may contain `H`, `measure`, `cif`, `call` — every construct `rots?` refuses — and
the loop still reports success.  This is the exact shape a vacuous success theorem takes. -/
theorem rots?_forRange_vacuous_at_zero_trips (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (v : String) (e : GExpr) (b : Circ) :
    Circ.rots? env aenv off (Circ.forRange v e e b) = some [] := by
  simp [Circ.rots?]

/-- The same hazard on the descending loop. -/
theorem rots?_forRangeDown_vacuous_at_zero_trips (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (v : String) (b : Circ) :
    Circ.rots? env aenv off (Circ.forRangeDown v (GExpr.lit 0) b) = some [] := rfl

/-- The companion positive control: an unbound variable really does evaluate to `0`, which is
why the `env := []` measurements in §5 are zero-trip. -/
theorem gexpr_unbound_var_is_zero (aenv : ArrEnv) (s : String) :
    (GExpr.var s).eval [] aenv = 0 := rfl

/-! ## §5. WHAT IS MEASURED BUT NOT KERNEL-CHECKED, AND WHY.

    The natural headline — `Circ.rots? [] arrsD off (gOnePrimeOn iE) = none` — is TRUE and
    reproducible by `#eval`, but is **not** provable by `rfl` here.  Two independent obstructions,
    both measured:

    * with `iE` symbolic, `GExpr.idx "Pmod" iE` sits in a loop bound, so kernel reduction gets
      STUCK rather than reaching `none`;
    * with `iE := GExpr.lit 0` fully concrete, the kernel must unfold `Circ.expand envD 7`, and
      whnf exceeds 2 000 000 heartbeats without finishing (compiled `#eval` returns instantly).

    This is the repo's recorded `#eval`-succeeds / `rfl`-times-out boundary.  The `#eval`s below
    are therefore **EVIDENCE, not kernel-checked facts**, and are labelled as such.  §2-§4 are
    the kernel-checked content of this file; they are stated at full generality precisely so that
    the gap does not rest on evaluating one giant term.

    ⇒ The attributable source of the whole-body refusal is `gLoop3On`, which reports `none` even
    in the zero-trip environment — i.e. it contains a refused construct OUTSIDE any loop. -/

-- EVIDENCE (`#eval`, compiled — NOT kernel-checked):
--   the shipped per-prime body is refused by the existing arrow …
#eval (Circ.rots? [] arrsD 0 (gOnePrimeOn (GExpr.lit 0))).isSome          -- false
--   … and `gLoop3On` is the attributable source (refused even at zero trips) …
-- ⚠ `gLoop3On` GAINED A PARAMETER (`recBase`, the classical record band `gidneyModAddBackRec`
--   writes into); the call below is the current 13-argument form.
#eval (Circ.rots? [] arrsD 0 (gLoop3On (GExpr.var "w3") (GExpr.var "W3a") (GExpr.var "W3b")
        (GExpr.var "ell") (GExpr.idx "Pmod" (GExpr.lit 0)) (GExpr.var "dlogBase")
        (GExpr.var "resBase") (GExpr.var "addrBase") (GExpr.var "ppBase")
        (GExpr.var "helpBase") (GExpr.lit 0) (GExpr.var "recBase")
        (GExpr.var "cb"))).isSome                                          -- false
--   … while `gLoop1On`'s "success" is the §4 vacuity: length 0.
#eval ((Circ.rots? [] arrsD 0 (gLoop1On (GExpr.var "W1") (GExpr.var "w1") (GExpr.var "m") (GExpr.var "D")
        (GExpr.var "expBase") (GExpr.var "dlogBase") (GExpr.var "addrBase")
        (GExpr.var "ppBase") (GExpr.lit 0) (GExpr.var "cb"))).getD []).length   -- 0

/-! ## §6. What is NOT excluded — the reversible leaves do lower.

    A gap theorem that refused everything would be uninformative.  These two shipped G25 leaves
    are reversible (`ShippedGadgetSuperposition.lean:34-36`) and the existing arrow accepts them
    with a NON-EMPTY rotation list — so §2-§3's refusals are attributable to the measured cells
    specifically, and are not an artefact of §4's zero-trip vacuity. -/

/-- The copy fan-out is CX-only: accepted, and non-vacuously so. -/
theorem cxCascadeOn_rots?_isSome :
    (Circ.rots? [] arrsD 0
      (cxCascadeOn (GExpr.lit 4) (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 8) (GExpr.lit 1))).isSome
      = true := rfl

-- EVIDENCE (`#eval`): the two reversible leaves emit real work — 12 and 62 rotations — which is
-- what distinguishes them from §4's zero-trip `some []`.
#eval ((Circ.rots? [] arrsD 0
  (cxCascadeOn (GExpr.lit 4) (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 8)
    (GExpr.lit 1))).getD []).length                                       -- 12
#eval ((Circ.rots? [] arrsD 0 (ppBuildOn (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 8))).getD []).length
                                                                          -- 62

/-- ★ ANTI-VACUITY for the line above: the emitted list is non-empty, so this really is a
lowering and not a zero-trip `some []`. -/
theorem cxCascadeOn_rots?_nonempty :
    0 < ((Circ.rots? [] arrsD 0
      (cxCascadeOn (GExpr.lit 4) (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 8)
        (GExpr.lit 1))).getD []).length := Nat.zero_lt_succ _

/-- The power-product table build is CCX/CX-only: accepted. -/
theorem ppBuildOn_rots?_isSome :
    (Circ.rots? [] arrsD 0 (ppBuildOn (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 8))).isSome
      = true := rfl

#verify_clean rots?_refuses_Rz
#verify_clean rots?_refuses_ctrl_Rz
#verify_clean rots?_refuses_cif
#verify_clean rots?_refuses_measure
#verify_clean rots?_refuses_H
#verify_clean rots?_none_of_isMz
#verify_clean rots?_none_of_isMx
#verify_clean rots?_none_of_isMxRz
#verify_clean rots?_seq_none_left
#verify_clean rots?_seq_none_right
#verify_clean rots?_embed_none
#verify_clean rots?_forRange_vacuous_at_zero_trips
#verify_clean rots?_forRangeDown_vacuous_at_zero_trips
#verify_clean gexpr_unbound_var_is_zero
#verify_clean cxCascadeOn_rots?_isSome
#verify_clean cxCascadeOn_rots?_nonempty
#verify_clean ppBuildOn_rots?_isSome

end FormalRV.Descent.MeasuredPPMGap
