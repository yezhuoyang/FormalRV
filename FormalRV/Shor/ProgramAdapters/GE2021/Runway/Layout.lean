/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Layout
  ──────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **`Contract.LayoutSafe`** (via `CircIR.confinedTo`) for GE2021's
  carry-runway adder, at ALL parameters and with no `decide`.  Nothing else.

  ## What this module DELIBERATELY does not import

  * `GE2021/Runway/Anchor.lean` — the layout column needs no lowering, no `Represents`, no
    `Equiv`, and no `CircGateBridge`.  Its whole dependency is the AST in `Runway/Base.lean`.
  * `GE2021/Runway/Cost.lean`, `Functional.lean`, `ValueGate.lean`, `Value.lean`, `Witness.lean`.
  * `FormalRV.Arithmetic.AdderContract` / `AdderContractBackends` — the family is indexed by
    `Unit`, so no contract call-site record is needed.
  * `FormalRV.Shor.RunwayWindowed.RunwayLayout`'s value theory.

  * `FormalRV.Contract.Instances.CircIR` — the `Circ` SEMANTICS.  A footprint claim is a property
    of the emitted term, so it imports the SYNTAX tier (`CircSyntax`) and stops there.  The
    predicate is still spelled `CircIR.confinedTo`: both files share one namespace.

  Verified in isolation: this exact import list compiles all five theorems.

  Moved verbatim from `GE2021RunwayCertificate` §4.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## THE LAYOUT COLUMN — at ALL parameters, with no `decide`

Measured before proving: at eight `(bits, gSep, pieceLen, q)` tuples the piece blocks are pairwise
disjoint and EXACTLY tile `[q, q + pieceCount·(2·pieceLen+1))` — `|wires| = pieceCount·(2·pieceLen+1)`
on the nose, i.e. stride equals span and consecutive pieces are flush.  The theorem below is the
containment half, proved by descending through the three loops on the PARAMETRIC circuit. -/

theorem lit0_eval (env : VarEnv) (aenv : ArrEnv) : (GExpr.lit 0).eval env aenv = 0 := rfl

/-- The MAJ body's wire list at the two loop binders, computed symbolically. -/
theorem majBody_wires (bits gSep pieceLen q k j : Nat) (aenv : ArrEnv) :
    (cMajBodyB rwBaseE).wires (("k", j) :: ("p", k) :: rwEnvOf bits gSep pieceLen q) aenv
      = [ q + k * (2 * pieceLen + 1) + 2 * j + 2, q + k * (2 * pieceLen + 1) + 2 * j + 1
        , q + k * (2 * pieceLen + 1) + 2 * j + 2, q + k * (2 * pieceLen + 1) + 2 * j
        , q + k * (2 * pieceLen + 1) + 2 * j,     q + k * (2 * pieceLen + 1) + 2 * j + 1
        , q + k * (2 * pieceLen + 1) + 2 * j + 2 ] := rfl

/-- The UMA body's wire list at the two loop binders, computed symbolically. -/
theorem umaBody_wires (bits gSep pieceLen q k j : Nat) (aenv : ArrEnv) :
    (cUmaBodyB rwBaseE).wires (("k", j) :: ("p", k) :: rwEnvOf bits gSep pieceLen q) aenv
      = [ q + k * (2 * pieceLen + 1) + 2 * j,     q + k * (2 * pieceLen + 1) + 2 * j + 1
        , q + k * (2 * pieceLen + 1) + 2 * j + 2, q + k * (2 * pieceLen + 1) + 2 * j + 2
        , q + k * (2 * pieceLen + 1) + 2 * j,     q + k * (2 * pieceLen + 1) + 2 * j
        , q + k * (2 * pieceLen + 1) + 2 * j + 1 ] := rfl

/-- **★ THE FOOTPRINT, AT EVERY PARAMETER.**  The whole carry-runway adder touches only
`[q, q + pieceCount·(2·pieceLen+1))`.  Since piece `p` occupies `[q + p·(2L+1), q + (p+1)·(2L+1))`
and stride equals span, this interval is exactly the disjoint union of the piece blocks — which is
what lets each piece's `AdderContract.restoresBorrowed` leave the other pieces' results alone. -/
theorem gRunwayAdd_confined (bits gSep pieceLen q : Nat) (aenv : ArrEnv) :
    CircIR.confinedTo (rwEnvOf bits gSep pieceLen q) aenv
      (fun _ : Unit => q) (fun _ => q + pieceCount bits gSep * (2 * pieceLen + 1)) () rwAdder := by
  rw [rwAdder_eq]
  apply CircIR.confinedTo_forRange
  intro k hk
  have hk' : k < pieceCount bits gSep := hk
  have hmul : k * (2 * pieceLen + 1) + (2 * pieceLen + 1)
      ≤ pieceCount bits gSep * (2 * pieceLen + 1) := by
    calc k * (2 * pieceLen + 1) + (2 * pieceLen + 1)
        = (k + 1) * (2 * pieceLen + 1) := by ring
      _ ≤ pieceCount bits gSep * (2 * pieceLen + 1) := Nat.mul_le_mul_right _ (by omega)
  apply CircIR.confinedTo_seq
  · apply CircIR.confinedTo_forRangeH
    intro j hj w hw
    have hj' : j < pieceLen := hj
    simp only [lit0_eval, Nat.zero_add] at hw
    rw [majBody_wires] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    dsimp only
    refine ⟨?_, ?_⟩ <;> omega
  · apply CircIR.confinedTo_forRangeDown
    intro j hj w hw
    have hj' : j < pieceLen := hj
    simp only [lit0_eval, Nat.zero_add] at hw
    rw [umaBody_wires] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    dsimp only
    refine ⟨?_, ?_⟩ <;> omega

/-- `LayoutSafe` for the footprint predicate: it holds unconditionally, so `Pre` is `True`. -/
theorem gRunwayAdd_layoutSafe (bits gSep pieceLen q : Nat) (aenv : ArrEnv) :
    LayoutSafe
      (CircIR.confinedTo (rwEnvOf bits gSep pieceLen q) aenv
        (fun _ : Unit => q) (fun _ => q + pieceCount bits gSep * (2 * pieceLen + 1)))
      (fun _ => True) (fun _ => rwAdder) :=
  fun _ _ => gRunwayAdd_confined bits gSep pieceLen q aenv

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.lit0_eval
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.majBody_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.umaBody_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_confined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_layoutSafe
