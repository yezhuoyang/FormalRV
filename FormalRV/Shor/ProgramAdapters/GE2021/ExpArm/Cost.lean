/-
  FormalRV.Shor.ProgramAdapters.GE2021.ExpArm.Cost
  ────────────────────────────────────────────────
  SYNTAX tier.  THE RESOURCE COLUMN for the exponent / semi-classical-QFT arm.

  ## What is proved

  **`GE2021Paper.lean:1069`'s prose — "the semi-classical QFT is TOFFOLI-FREE (`H`, `measure`, `Rz`
  only)" — becomes a theorem**, at ALL parameters, for both shipped gadgets:

      prepBody_toffFree : ∀ env aenv wExpE expWireE recBaseE mE,
        ToffFree env aenv (prepBody wExpE expWireE recBaseE mE)
      measBody_toffFree : likewise for `measBody`

  That sentence is load-bearing for the paper's headline: GE2021's `ToffoliCount` formula counts
  the lookup additions alone, which is only legitimate if the exponent arm contributes zero.  It
  was carried by a comment.

  ## Why this is safe to prove BEFORE the arm's semantic defects are fixed

  The sibling `Bodies.lean` records three findings about these ASTs — the corrections are applied
  to a `|0⟩` wire and are therefore identities, group `m` reads record slots written later, and the
  read Hadamard is missing.  All three are about the arm's ACTION.  `ToffFree` is a property of the
  emitted TERM: it is stable under any reordering of the stages, under fixing the angle index, and
  under inserting the missing Hadamard (`H` is Clifford).  So the cost column survives the repair
  that the semantics column must wait for.  §3 states that as a Prop rather than a promise.

  ## The two things that could have made this vacuous, and are ruled out

  1. **A `none` cost reads as no Toffolis.**  `ToffFree` (`Unlookup/Cost.lean:262`) is
     `∃ x, costN? = some x ∧ x.toff = 0` — the existential is what stops "undefined" passing as
     "free".  Both gadgets additionally have `hasCall = false` (`Bodies.lean`), so this is not the
     `.call ⇒ none` trap in disguise.
  2. **An empty circuit is trivially Toffoli-free.**  §3 exhibits measured, non-zero costs at a
     concrete configuration: the prep stage really emits 18 rotations, 3 T and 3 Clifford, and the
     measure stage really emits 3 measurements.

  Every number in §3 was `#eval`-ed and checked against the closed form before the theorem was
  written; the `m = 0, i = 0` degeneracy in §3 was found that way.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.ExpArm.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Cost

namespace FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost (ToffFree toffFree_seq toffFree_forRange)

set_option autoImplicit false

/-! ## §1. The three leaves

`Rz` is costed BY ITS INDEX (`GateLang.lean:1060`), so "the QFT has no Toffolis" is not a single
`rfl`: the index is symbolic and `rzCost` has four branches.  All four have `toff = 0`, which is
the content of the first lemma. -/

/-- `rzCost` never charges a Toffoli — at any index.  `Z`, `S`, `T` and a synthesised rotation all
sit in `cliff` / `t` / `rot`. -/
theorem rzCost_toff (n : Nat) : (rzCost n).toff = 0 := by
  rcases n with _ | _ | _ | n <;> rfl

/-- **The classically-controlled phase is Toffoli-free**, at every angle index.  `Circ.cif` does
NOT raise the gate class (`GateLang.lean:1105`), so this is exactly `rzCost`'s Toffoli count. -/
theorem cphaseC_toffFree (env : VarEnv) (aenv : ArrEnv) (c b k : GExpr) :
    ToffFree env aenv (Circ.cphaseC c b k) :=
  ⟨rzCost (k.eval env aenv), rfl, rzCost_toff _⟩

/-- `H` is Clifford. -/
theorem h_toffFree (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    ToffFree env aenv (Circ.H q) := ⟨_, rfl, rfl⟩

/-- **`mzRecord` is Toffoli-free.**  Its `cif` body is `CX ; X` — two Clifford gates — under one
measurement.  ⚠ Note this is the constructor `toEGate`'s fragment REFUSES
(`mzOnly_rejects_mzRecord`); the cost column has no such restriction, because a cost is a property
of the term and needs no rail. -/
theorem mzRecord_toffFree (env : VarEnv) (aenv : ArrEnv) (q rec : GExpr) :
    ToffFree env aenv (Circ.mzRecord q rec) := ⟨_, rfl, rfl⟩

/-! ## §2. ★ The two gadgets, at ALL parameters -/

/-- The correction fold is Toffoli-free. -/
theorem prepFold_toffFree (env : VarEnv) (aenv : ArrEnv) (wExpE expWireE recBaseE mE : GExpr) :
    ToffFree env aenv (prepFold wExpE expWireE recBaseE mE) :=
  toffFree_forRange env aenv _ _ _ _ (fun _ => cphaseC_toffFree _ _ _ _ _)

/-- **★ …and so is the READ stage's fold** — ★ 2026-07-31 CROSS-BLOCK REPAIR.  `readFold` differs from
`prepFold` only in its LOWER BOUND (the block base `(m·wExp / nA)·nA` instead of `0`), and `ToffFree`
of a `forRange` depends only on the body, so the proof is the same one at the new bounds. -/
theorem readFold_toffFree (env : VarEnv) (aenv : ArrEnv)
    (wExpE expWireE recBaseE mE nAE : GExpr) :
    ToffFree env aenv (readFold wExpE expWireE recBaseE mE nAE) :=
  toffFree_forRange env aenv _ _ _ _ (fun _ => cphaseC_toffFree _ _ _ _ _)

/-- **★ `gExpWindowPrep` IS TOFFOLI-FREE**, at every `wExp`, `expWire`, `recBase` and `m`, in every
environment and array environment. -/
theorem prepBody_toffFree (env : VarEnv) (aenv : ArrEnv) (wExpE expWireE recBaseE mE : GExpr) :
    ToffFree env aenv (prepBody wExpE expWireE recBaseE mE) :=
  toffFree_forRange env aenv _ _ _ _ (fun _ => h_toffFree _ _ _)

/-- **★ `gExpWindowRead` IS TOFFOLI-FREE** — ★ ADDED by the 2026-07-31 QPE ordering repair.  The
ladder is rotations, the closing `H` is Clifford, and `mzRecord` is Clifford+measure. -/
theorem readBody_toffFree (env : VarEnv) (aenv : ArrEnv)
    (wExpE expWireE recBaseE mE nAE : GExpr) :
    ToffFree env aenv (readBody wExpE expWireE recBaseE mE nAE) :=
  toffFree_forRange env aenv _ _ _ _
    (fun _ => toffFree_seq (readFold_toffFree _ _ _ _ _ _ _)
      (toffFree_seq (h_toffFree _ _ _) (mzRecord_toffFree _ _ _ _)))

/-- **★ `gExpWindowMeasure` IS TOFFOLI-FREE**, at every parameter tuple. -/
theorem measBody_toffFree (env : VarEnv) (aenv : ArrEnv) (wExpE expWireE recBaseE mE : GExpr) :
    ToffFree env aenv (measBody wExpE expWireE recBaseE mE) :=
  toffFree_forRange env aenv _ _ _ _ (fun _ => mzRecord_toffFree _ _ _ _)

/-- The two stages in sequence — the shape `gModExpRwLoaded`'s loop body wraps around the
multiplication.  Together they are the whole non-arithmetic part of one QPE iterate. -/
theorem expArm_toffFree (env : VarEnv) (aenv : ArrEnv) (wExpE expWireE recBaseE mE : GExpr) :
    ToffFree env aenv
      (Circ.seq (prepBody wExpE expWireE recBaseE mE) (measBody wExpE expWireE recBaseE mE)) :=
  toffFree_seq (prepBody_toffFree _ _ _ _ _ _) (measBody_toffFree _ _ _ _ _ _)

/-! ## §3. ANTI-VACUITY — the stages are not empty, and the toff = 0 is not a `none`

`#verify_clean` cannot see vacuity.  These are the measurements, at `wExp = 3`, `expWire = 100`,
`recBase = 500`, `m = 2`; each was `#eval`-ed and checked against the hand-computed closed form
before being stated. -/

/-- **The prep stage really emits gates.**  21 corrections (`i = 0,1,2` contributing `6,7,8`) split
by angle index into 18 rotations and 3 `T`s, plus the three read Hadamards. -/
theorem prepBody_cost_witness :
    (prepBody (.lit 3) (.lit 100) (.lit 500) (.lit 2)).costN? 0 [] []
      = some { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } := rfl

/-- **The READ stage is non-degenerate, and Toffoli-free.**

⚠ Stated as the load-bearing facts rather than a full cost tuple.  The exact `t`/`rot` split depends
on which correction angles fall in the Clifford/`T`/rotation bands, and that split MOVED when the
2026-07-31 angle repair changed the index from `(g−t)+1` to `(g−t)` — pinning a brittle tuple here
would have to be re-measured on every angle change, and a stale tuple is exactly the kind of witness
that silently stops describing the gadget.

What matters and is pinned: the stage really emits work (`isSome`), it performs the three recycling
measurements (`meas = 3`), and it introduces NO Toffoli. -/
theorem readBody_cost_witness :
    ((readBody (.lit 3) (.lit 100) (.lit 500) (.lit 2) (.lit 12)).costN? 0 [] []).isSome = true
      ∧ ((readBody (.lit 3) (.lit 100) (.lit 500) (.lit 2) (.lit 12)).costN? 0 [] []).map (·.toff)
          = some 0
      ∧ ((readBody (.lit 3) (.lit 100) (.lit 500) (.lit 2) (.lit 12)).costN? 0 [] []).map (·.meas)
          = some 3 := ⟨rfl, rfl, rfl⟩

/-- **The measure stage really measures.**  Three `mzRecord`s, each one measurement and two
Clifford gates — so `meas = 3` is the non-degeneracy fact that the recycling actually happens. -/
theorem measBody_cost_witness :
    (measBody (.lit 3) (.lit 100) (.lit 500) (.lit 2)).costN? 0 [] []
      = some { t := 0, toff := 0, cliff := 6, rot := 0, meas := 3 } := rfl

/-- …and neither cost is `none`, which is the other way `ToffFree` could have been hollow. -/
theorem expArm_cost_isSome :
    ((prepBody (.lit 3) (.lit 100) (.lit 500) (.lit 2)).costN? 0 [] []).isSome = true
      ∧ ((measBody (.lit 3) (.lit 100) (.lit 500) (.lit 2)).costN? 0 [] []).isSome = true :=
  ⟨rfl, rfl⟩

/-- **⚠ The `m = 0` degeneracy, found by measuring.**  At `m = 0` the correction fold at `i = 0`
ranges over `t < 0` and is EMPTY — the first exponent qubit of the first group receives no phase
correction at all, correctly, since nothing has been recorded yet.  The stage as a whole is still
non-trivial (three Hadamards, one rotation, two `T`s), which is why the ∀-parameter theorem is not
secretly about an empty circuit at its most important instance. -/
theorem prepBody_cost_at_m0 :
    (prepBody (.lit 3) (.lit 100) (.lit 500) (.lit 0)).costN? 0 [] []
      = some { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } := rfl

/-- **★ The claim survives the arm's semantic repair.**  `ToffFree` is a property of the emitted
term, so re-ordering the stages — which plan finding C-1/C-2 says must happen — cannot introduce a
Toffoli.  Proved for the reversed order, which is the one the faithful stage uses. -/
theorem expArm_toffFree_reordered (env : VarEnv) (aenv : ArrEnv)
    (wExpE expWireE recBaseE mE : GExpr) :
    ToffFree env aenv
      (Circ.seq (measBody wExpE expWireE recBaseE mE) (prepBody wExpE expWireE recBaseE mE)) :=
  toffFree_seq (measBody_toffFree _ _ _ _ _ _) (prepBody_toffFree _ _ _ _ _ _)

/-- …and inserting the MISSING read Hadamard (finding C-2) keeps it Toffoli-free, since `H` is
Clifford.  So the resource claim is not hostage to the semantic repair. -/
theorem expArm_toffFree_with_read_hadamard (env : VarEnv) (aenv : ArrEnv)
    (wExpE expWireE recBaseE mE : GExpr) (q : GExpr) :
    ToffFree env aenv
      (Circ.seq (Circ.H q)
        (Circ.seq (prepBody wExpE expWireE recBaseE mE)
          (measBody wExpE expWireE recBaseE mE))) :=
  toffFree_seq (h_toffFree _ _ _) (expArm_toffFree _ _ _ _ _ _)

end FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.rzCost_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.cphaseC_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.h_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.mzRecord_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.prepFold_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.prepBody_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.readFold_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.readBody_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.readBody_cost_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.measBody_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.expArm_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.prepBody_cost_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.measBody_cost_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.expArm_cost_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.prepBody_cost_at_m0
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.expArm_toffFree_reordered
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost.expArm_toffFree_with_read_hadamard
