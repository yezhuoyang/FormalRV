/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
  ─────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **FUNCTIONAL** identification of GE2021's carry-runway adder with the
  `k`-piece CONTIGUOUS relocated adder `relocRunwayAddAt` — as an ACTION
  (`gRunwayAdd_represents`), at every parameter.  Nothing else.

  ## ⚠ WHY THE COLUMN IS AN ACTION AND NOT A TERM — and what was DROPPED

  Before the contiguous repair this module carried a `Gate` TERM equality,
  `gRunwayAdd_toGate : Circ.toGate … rwAdder = runwayAddKAt (pieceLen-1) q (pieceCount bits gSep)`,
  plus its fold form.  **Both are DELETED, and the first one is FALSE under the repair rather than
  merely unproved**: its right-hand side `runwayAddKAt` is the INTERLEAVED chain, whose piece `j`
  sits at `q + j·(2·pieceLen+1)` with augend/addend interleaved at stride 2, and `GE2021Paper.lean`
  §2b's own `#guard` now asserts ours ≠ interleaved at the same parameter point.

  There is no relocated TERM-level replacement, and the obstruction is structural, not effort:
  `Coset/Anchor.lean:52-57` records that the shipped `relocMajChain` / `relocUmaChainRev` use plain
  `forRange` for BOTH sweeps while the repo's `cuccaro_maj_chain` recurses head-first and
  `cuccaro_uma_chain_reverse` tail-first, so neither `Equiv.toGate_forRangeH` nor
  `toGate_forRangeDown` applies and the emitted `Gate.seq` ASSOCIATION differs.  MEASURED:
  `Circ.toGate [] (cRelocAdderB (.lit 4) (.lit 0) (.lit 8)) = relocatedAdderCircuit 0 8 4` is FALSE.
  Stating a term equality against the program's own expansion would make the right-hand side
  self-referential, which is worse than not stating it.

  What survives is what every consumer actually used.  `gRunwayAdd_toGate` had exactly ONE consumer
  (`Runway/Witness.lean`'s `gRunwayAdd_nonidentity`, which is restated SEMANTICALLY and is
  strictly better for it) and `gRunwayAdd_toGate_fold` had ZERO; `gRunwayAdd_represents` is
  consumed by `Value`, `ValueFold` (×3) and `Workspace` (×4) and cited from `IdealQFT`.

  ## What this module DELIBERATELY does not import

  * `GE2021/Runway/Cost.lean` — the value column must not be able to lean on a resource count.
  * `GE2021/Runway/Layout.lean` — nor on a footprint claim.
  * `FormalRV.Contract.Instances.CircIR` — `Represents` is `CircGateBridge` vocabulary, not
    obligation vocabulary; no `Contract` obligation is stated here.
  * `FormalRV.Shor.RunwayWindowed.RunwayLayout` — the interleaved `runwayAddKAt` and the whole
    `KSegment` `segBase`/`segStride` vocabulary are DEAD in this module after the repair.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.CircGateBridge

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §0. THE ACTION-LEVEL LOOP RULE

`CircGateBridge.toGate_forRange_fixed` is the TERM-level rule and it is unusable here (see the
header).  This is its ACTION twin.  It is generic — no GE2021 content — and it is stated here
rather than in `CircGateBridge` only to keep the repair's blast radius inside the GE2021 column;
if a second consumer appears it should move.

`Circ.applyNat`'s `forRange` arm is `(List.range (hi - lo)).foldl (fun acc k => body @ (v,lo+k))`
(`GateLang.lean:256-258`), i.e. a LEFT fold — which is exactly the accumulate shape
`relocRunwayAddAt`'s `k+1 => seq (rec k) (cell k)` recursion has. -/

theorem applyNat_forRange_fold (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (rec : Nat → Gate) (cell : Nat → Gate)
    (h0 : rec 0 = Gate.I)
    (hS : ∀ n, rec (n + 1) = Gate.seq (rec n) (cell n))
    (hcell : ∀ (k : Nat) (g : Nat → Bool),
      Circ.applyNat ((v, lo.eval env + k) :: env) b g = Gate.applyNat (cell k) g)
    (f : Nat → Bool) :
    Circ.applyNat env (.forRange v lo hi b) f
      = Gate.applyNat (rec (hi.eval env - lo.eval env)) f := by
  show (List.range (hi.eval env - lo.eval env)).foldl
      (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b acc) f = _
  generalize (hi.eval env - lo.eval env) = N
  induction N with
  | zero => rw [h0]; rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, hS n]
      show Circ.applyNat ((v, lo.eval env + n) :: env) b _ = _
      rw [hcell n]
      rfl

/-! ## §1. ★★ THE CARRY-RUNWAY ADDER IS THE `k`-PIECE CONTIGUOUS ADDER, AT EVERY PARAMETER -/

/-- **★★ THE ACTION AGREEMENT, AT ALL PARAMETERS.**

The frozen GE2021 `gRunwayAdd` acts exactly as `pieceCount` relocated Cuccaro adders whose
accumulator bands tile `[q, q + pieceCount·pieceLen)` FLUSH and whose addend+carry bands tile the
interval immediately above it — on every basis state.

★ THE HYPOTHESIS `0 < pieceLen` IS GONE, and that is a strengthening rather than an oversight.  It
existed only to license the truncated-subtraction re-parameterisation `gSep_KSegment := pieceLen-1`
(the interleaved `segStride (L-1) = 2L+1` needs `L ≥ 1`).  `relocRunwayAddAt` is parameterised by
`pieceLen` DIRECTLY, so the degenerate corner is covered rather than excluded.  Every call site
therefore drops one argument.

★ THE ADDEND BASE IS SPELLED OUT, `q + pieceCount bits gSep * pieceLen`, and deliberately not
folded into an abbreviation: it is exactly `anc/estimate_costs.py:166`'s `reg_len` offset, so a
reader can check it against the paper without chasing a definition, and the downstream `hclean` /
`hready` hypotheses unify syntactically at the fold call sites. -/
theorem gRunwayAdd_represents (bits gSep pieceLen q : Nat) :
    Represents (rwEnvOf bits gSep pieceLen q) rwAdder
      (relocRunwayAddAt pieceLen q (q + pieceCount bits gSep * pieceLen)
        (pieceCount bits gSep)) := by
  intro f
  rw [rwAdder_eq]
  have h := applyNat_forRange_fold (rwEnvOf bits gSep pieceLen q) "p" (.lit 0) rwHiE
    (cRelocAdderB (.var "pieceLen") rwAccBaseE rwAddBaseE)
    (relocRunwayAddAt pieceLen q (q + pieceCount bits gSep * pieceLen))
    (fun p => relocSegAddAt pieceLen q (q + pieceCount bits gSep * pieceLen) p)
    rfl
    (fun n => rfl)
    (by
      intro k g
      have hp := piece_represents bits gSep pieceLen q k g
      show Circ.applyNat (("p", (0 : Nat) + k) :: rwEnvOf bits gSep pieceLen q) _ g = _
      simp only [Nat.zero_add]
      rw [hp]
      rfl)
    f
  simpa [rwHiE_eval] using h

/-- The per-piece VALIDITY side condition every `relocated_*` obligation is gated on
(`accBase + n ≤ addBase`) is FREE at the shipped instantiation — no hypothesis anywhere in the
column has to carry it. -/
theorem gRunwayAdd_piece_valid (bits gSep pieceLen q p : Nat) (hp : p < pieceCount bits gSep) :
    (q + p * pieceLen) + pieceLen
      ≤ q + pieceCount bits gSep * pieceLen + p * (pieceLen + 1) := by
  have h1 : (p + 1) * pieceLen ≤ pieceCount bits gSep * pieceLen :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (p + 1) * pieceLen = p * pieceLen + pieceLen := by ring
  have h3 : p * (pieceLen + 1) = p * pieceLen + p := by ring
  omega

/-- The addend band starts exactly where the accumulator band ends — the hypothesis
`q + k·L ≤ A` that every `ValueGate` theorem carries, at the shipped instantiation, with
EQUALITY. -/
theorem gRunwayAdd_bands_flush (bits gSep pieceLen q : Nat) :
    -- (1) every ACCUMULATOR slot lies strictly below the band boundary `A = q + PC·L` …
    (∀ p i, p < pieceCount bits gSep → i < pieceLen →
        rwAccBase pieceLen q p + i < q + pieceCount bits gSep * pieceLen)
    -- (2) … the FIRST addend wire is exactly `A`: no gap, no overlap …
    ∧ rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) 0
        = q + pieceCount bits gSep * pieceLen
    -- (3) … and consequently NO accumulator wire is ever an addend wire.
    ∧ (∀ p i m j, p < pieceCount bits gSep → i < pieceLen → j < pieceLen →
        rwAccBase pieceLen q p + i
          ≠ rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + j) := by
  have key : ∀ p, p < pieceCount bits gSep →
      p * pieceLen + pieceLen ≤ pieceCount bits gSep * pieceLen := by
    intro p hp
    have h1 : (p + 1) * pieceLen ≤ pieceCount bits gSep * pieceLen :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (p + 1) * pieceLen = p * pieceLen + pieceLen := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro p i hp hi
    have := key p hp
    simp only [rwAccBase]
    omega
  · simp [rwAddBase]
  · intro p i m j hp hi hj
    have := key p hp
    simp only [rwAccBase, rwAddBase]
    omega

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.applyNat_forRange_fold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_represents
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_piece_valid
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_bands_flush
