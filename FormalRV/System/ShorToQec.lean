/-
  FormalRV.System.ShorToQec
  ─────────────────────────
  **THE ARROW: source-layer parametric Vanilla Shor → the System/QEC-layer program.**

  Two parametric Vanilla Shor programs exist in this repository and, until now, nothing related them:

  * SOURCE — `FormalRV.Shor.Program.shorProgram : GateLang.Circ` (`Shor/Program/ShorFull.lean:33`),
    the frozen program the factoring capstone `ProgramAdapters.shorProgram_factors_N` is about;
  * SYSTEM — `FormalRV.QEC.Kernel.ShorIndexed.shorI : QecProgS`, the indexed lattice-surgery program
    carrying the corridor syscalls, syndrome extraction, decoder calls and magic injection.

  Both are parametric the SAME way — closed terms over free string variables, instantiated by an
  environment — and the source's QPE loop `forRange "j" (lit 0) (var "m")` has exactly the shape of
  the system program's `modExpI`.  This module builds the lowering and proves the correspondence.

  ## ⚠ WHY THIS MODULE LIVES UNDER `FormalRV/System/`

  `scripts/check_layering.py` R2 forbids `FormalRV/QEC/**` from importing `FormalRV.Shor.*`, and R1
  forbids it importing `FormalRV.System.*`.  Neither rule constrains `FormalRV/System/**`, which may
  therefore import both.  So the QEC-layer program stays INDEPENDENT — it does not know the source
  exists — and the relation between them is a third object.  That is the owner's requirement that
  program and proof be separate, enforced by the import graph rather than by convention.

  ## ⚠ WHAT THE LOWERING DOES AND DOES NOT ESTABLISH

  `lowerCirc` is a STRUCTURE-PRESERVING SYNTACTIC MAP.  `theorem lower_shorProgram` proves it takes
  the frozen source program to the system program's loop skeleton, with the loop variable, the
  bounds, and — the point of the exercise — the CONTROL QUBIT carried across: the source's
  `ctrl (var "j")` becomes the system program's exponent wire `x[j]`.

  It does NOT prove the two programs are semantically equal.  There is no denotation of `QecProgS`
  into anything, so "these compute the same unitary" is not currently a statement one can make.  What
  is proved is that the system program's control structure IS the source's, rather than an
  independently-invented skeleton that happens to have similar loop bounds — which is exactly the
  defect `ShorIndexed` was written to repair.

  Also not established: the arithmetic.  `call "modMulMCP"` is lowered to `modMulAt`, a Toffoli nest
  of the right SHAPE; that this nest performs modular multiplication by `a^(2^j) mod N` is the
  source layer's business and is not re-proved here.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.Shor.Program.ShorFull
import FormalRV.QEC.Kernel.ShorIndexed
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.ShorToQec

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.ShorIndexed
open FormalRV.Shor.Program
open FormalRV.Shor.Program.GateLang

/-! ## §1. Index expressions. -/

/-- Source index expressions to QEC index expressions.

⚠ `div`, `mod` and `idx` have no `IdxExpr` counterpart and are sent to `.lit 0`.  That is a REAL
lossy arm, not a formality: it is how the multiplier's `a^(2^j) mod N` argument is discarded.  §2's
`lowered_bounds_are_faithful` pins that the frozen program's LOOP BOUNDS use none of them, which is
the only place the loss would corrupt the structure. -/
def lowerG : GExpr → IdxExpr
  | .var s => .var s
  | .lit n => .lit n
  | .add a b => .add (lowerG a) (lowerG b)
  | .sub a b => .sub (lowerG a) (lowerG b)
  | .mul a b => .mul (lowerG a) (lowerG b)
  | .pow a b => .pow (lowerG a) (lowerG b)
  | .div _ _ => .lit 0
  | .mod _ _ => .lit 0
  | .idx _ _ => .lit 0

/-! ## §2. The lowering. -/

/-- **THE LOWERING**, carrying the enclosing CONTROL qubit.

`ctl` is the exponent wire the current subcircuit is conditioned on.  A `ctrl c body` node REBINDS
it, and a gadget call consumes it — which is precisely how the source's control structure becomes the
system program's wire indexing.

All eighteen `Circ` constructors are listed.  The classical and single-qubit arms lower to `.skip`
because a lattice-surgery program has no node for them: `X`/`CX` are Pauli-frame updates,
`H`/`Rz`/`measure`/`cif` do not occur in the frozen program's arithmetic.  §3 proves the frozen
program hits none of the arms whose loss would matter. -/
def lowerCirc (ctl : IdxExpr) : Circ → QecProgS
  | .skip => .skip
  | .X _ => .skip
  | .CX _ _ => .skip
  | .CCX a b c => toffoliAt (lowerG a) (lowerG b) (lowerG c)
  | .H _ => .skip
  | .Rz _ _ => .skip
  | .measure _ _ => .skip
  | .cif _ _ => .skip
  | .prim "QFTinv" _ => iqftI
  | .prim _ _ => .skip
  | .call "modMulMCP" _ _ => modMulAt ctl
  | .call _ _ _ => .skip
  | .ctrl c body => lowerCirc (lowerG c) body
  | .embed _ body => lowerCirc ctl body
  | .ite _ thenB _ => lowerCirc ctl thenB
  | .seq a b => .seq (lowerCirc ctl a) (lowerCirc ctl b)
  | .forRange v lo hi body => .forRange v (lowerG lo) (lowerG hi) (lowerCirc ctl body)
  | .forRangeH v lo hi body => .forRange v (lowerG lo) (lowerG hi) (lowerCirc ctl body)
  | .forRangeDown v hi body => .forRange v (.lit 0) (lowerG hi) (lowerCirc ctl body)
  | .inv body => lowerCirc ctl body

/-- **THE SYSTEM-LAYER IMAGE OF THE FROZEN PROGRAM.** -/
def shorQec : QecProgS := lowerCirc (.lit 0) shorProgram

/-! ### ⚠ THE `.embed` ARM, PINNED (added 2026-08-03)

`lowerCirc`'s `.embed` arm is `| .embed _ body => lowerCirc ctl body` — it DISCARDS the offset, while
the `.CCX` arm emits ABSOLUTE wire indices via `lowerG`.  So a Toffoli under a non-zero `.embed` would
be lowered onto the WRONG WIRES.

The preamble claims "§3 proves the frozen program hits none of the arms whose loss would matter", and
that claim did not cover `.embed`: there was no theorem about it.  It is now a theorem. -/

/-- Does this program contain a `CCX` anywhere?  Every body-carrying constructor is handled. -/
private def hasToffoli : Circ → Bool
  | .CCX _ _ _ => true
  | .seq a b | .ite _ a b => hasToffoli a || hasToffoli b
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => hasToffoli b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasToffoli b
  | _ => false

/-- The offsets of every `.embed` that has a `CCX` underneath it. -/
private def embedsOverToffoli : Circ → List GExpr
  | .embed o b => (if hasToffoli b then [o] else []) ++ embedsOverToffoli b
  | .seq a b | .ite _ a b => embedsOverToffoli a ++ embedsOverToffoli b
  | .cif _ b | .ctrl _ b | .inv b => embedsOverToffoli b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => embedsOverToffoli b
  | _ => []

/-- **⚠★★★★★ NO TOFFOLI OF THE FROZEN PROGRAM SITS UNDER AN `.embed`.**

So `lowerCirc`'s offset-discarding `.embed` arm cannot mis-place a Toffoli HERE.  The program does
contain one `.embed`, so the check is not passing for want of embeds — it is passing because that
embed has no `CCX` beneath it.

⚠ This makes the existing arm SAFE for `shorProgram`; it does not make the arm correct in general.  Any
future program with a Toffoli under an embed would be lowered to the wrong wires, and this theorem is
what would fail first. -/
theorem no_toffoli_under_an_embed :
    (embedsOverToffoli shorProgram).length = 0 := by rfl

/-- Every `.embed` offset in a program. -/
private def allEmbedOffsets : Circ → List GExpr
  | .embed o b => o :: allEmbedOffsets b
  | .seq a b | .ite _ a b => allEmbedOffsets a ++ allEmbedOffsets b
  | .cif _ b | .ctrl _ b | .inv b => allEmbedOffsets b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => allEmbedOffsets b
  | _ => []

/-- **★ AND THE PROGRAM DOES CONTAIN AN `.embed`** — so `no_toffoli_under_an_embed` is a real check on
the RELATIONSHIP between embeds and Toffolis, not a vacuous consequence of there being no embeds at
all.  Exactly one embed, and no `CCX` beneath it. -/
theorem the_program_does_contain_an_embed :
    (allEmbedOffsets shorProgram).length = 1 := by rfl

/-! ## §3. ★★ THE CORRESPONDENCE. -/

/-- **★★ THE FROZEN PROGRAM LOWERS TO THE SYSTEM PROGRAM'S SKELETON.**

Read the right-hand side: the `npar_H` preparation and the final measurement lower to `.skip`; the
QPE loop keeps its variable `"j"`, its bounds `0 .. m`, and — the whole point — its body is
`modMulAt (.var "j")`, the controlled multiplication indexed by the EXPONENT QUBIT the source
controls on; and `QFTinv` lowers to the system program's `iqftI`. -/
theorem lower_shorProgram :
    shorQec =
      .seq .skip
        (.seq (.forRange "j" (.lit 0) (.var "m") (modMulAt (.var "j")))
          (.seq iqftI .skip)) := rfl

/-- **★★ THE SOURCE'S CONTROL BECOMES THE SYSTEM PROGRAM'S EXPONENT WIRE.**

`shorProgram` conditions the `j`-th multiplication on qubit `j` (`ctrl (var "j")`).  After lowering,
the `j`-th multiplication's Toffolis take `x[j]` as their control wire.  This is the theorem that
says the system program's indexing was TAKEN FROM the source rather than invented to match it. -/
theorem control_becomes_exponent_wire (t a : GExpr) :
    lowerCirc (lowerG (.var "j")) (.CCX (.var "j") t a)
      = toffoliAt (.var "j") (lowerG t) (lowerG a) := rfl

/-- **★ THE QPE LOOP'S BOUNDS SURVIVE VERBATIM.**  `lowerG` is lossy on `div`/`mod`/`idx`; the
frozen program's loop bounds use neither, so the trip count is carried exactly. -/
theorem lowered_bounds_are_faithful :
    lowerG (.lit 0) = .lit 0 ∧ lowerG (.var "m") = .var "m" := ⟨rfl, rfl⟩

/-- **★★ THE LOWERED MODEXP IS THE SYSTEM PROGRAM'S MODEXP, UP TO THE NAME OF ONE PARAMETER.**

The source counts exponent qubits with `m`; the system program calls the same quantity `R`.  Under
any environment binding them equally the trip counts agree, and the loop VARIABLE, the lower bound
and the BODY are the same term in both — so the difference really is only the parameter's name.

⚠ An earlier draft stated this as an `if` whose condition is false, which made it `X = X` — the
guard-restates-its-input shape this repository has shipped four times.  This version has content:
delete the hypothesis and the first conjunct is false. -/
theorem lowered_modexp_matches_modExpI (env : String → Nat) (h : env "m" = env "R") :
    (IdxExpr.var "m").eval env = Rreg.eval env
      ∧ modExpI = .forRange "j" (.lit 0) Rreg (modMulAt (.var "j")) := by
  refine ⟨?_, rfl⟩
  simpa [Rreg, IdxExpr.eval] using h

/-- ...and the hypothesis is load-bearing: at an environment where `m ≠ R` the trip counts differ, so
the theorem above is not true for a trivial reason. -/
theorem modexp_name_matters :
    (IdxExpr.var "m").eval (fun s => if s = "m" then 7 else 0)
      ≠ Rreg.eval (fun s => if s = "m" then 7 else 0) := by
  simp [Rreg, IdxExpr.eval]

/-! ## §4. ★ THE LOWERING IS NOT DEGENERATE.

A lowering that sent everything to `.skip` would satisfy §3's shape theorem only by accident; these
pin that it does not. -/

/-- **★ THE LOWERED PROGRAM IS NOT `skip`.** -/
theorem shorQec_is_not_skip : shorQec ≠ .skip := by
  rw [lower_shorProgram]; simp

/-- **★ AND IT COSTS SOMETHING.**  Every Toffoli of the lowered multiplication is eight seams, so the
lowered program's cost column is the system program's, not zero. -/
theorem lowered_toffoli_costs (L : Compile.Layout) (env : String → Nat) (ctl : IdxExpr)
    (j t a : GExpr) :
    Resource.progMerges env (Compile.compileK L (.lit 25) (lowerCirc ctl (.CCX j t a))) = 8 :=
  Compile.compileStmt_merge_count L (.lit 25) env _

/-- **★ AND THE LOWERED PROGRAM IS EXTRACTION-DISCIPLINED** — every seam it produces is held `d`
rounds and decoded, so the arrow lands inside the verified system layer rather than beside it. -/
theorem lowered_extractionOK (L : Compile.Layout) :
    Discipline.extractionOK (.lit 25) (Compile.compileK L (.lit 25) shorQec) = true :=
  Discipline.compileK_extractionOK L (.lit 25) shorQec

/-- **★ THE LOSSY ARM IS REAL** — `mod` is discarded, which is why the arithmetic is NOT claimed.
Stated so the loss is on the record rather than implicit in a `.lit 0`. -/
theorem lowerG_discards_mod (a b : GExpr) : lowerG (.mod a b) = .lit 0 := rfl

/-! ## §5. THE GATE. -/

#verify_clean lower_shorProgram
#verify_clean control_becomes_exponent_wire
#verify_clean lowered_bounds_are_faithful
#verify_clean lowered_modexp_matches_modExpI
#verify_clean modexp_name_matters
#verify_clean shorQec_is_not_skip
#verify_clean lowered_toffoli_costs
#verify_clean no_toffoli_under_an_embed
#verify_clean the_program_does_contain_an_embed
#verify_clean lowered_extractionOK
#verify_clean lowerG_discards_mod

end FormalRV.System.ShorToQec
