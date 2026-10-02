import FormalRV.QParamSpecPPM.PendingCompiler
import FormalRV.Audit.Vanilla.Semantic.Readout.Outcomes.ChainOutcomes
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorClauseTransfer

/-! Shor's source premise, in the exact shape a compiler endpoint consumes.

Every whole-program endpoint on the compilation lane is stated as

    (∀ S, PendingCompiler.SourceAt … src S → <the parsed source row holds of S>) → <the target row>

and `PauliLadderSources.lean` supplies that antecedent for the four Pauli programs out of their
`Examples/…/Proof.lean` rows. This file does the same for `Shor.prog`.

★ The observation that makes it cheap: `PendingCompiler.SourceAt gs f ae dim env off c S` unfolds
to `(elabAt gs ae f env c).toBaseCom ae dim env off = some S`, which is **character for character**
the `hC` hypothesis both chained Shor rows already take. So the premise needs no bridge; it needs
a name. What this file adds is the discharge of everything *else* those rows ask for — the
grounding, the six `SExpr.evalF` readings and the `rev` define's value — at the block's own
context, leaving only the block's own `requires` as ℕ inequalities.

⚠ What this does NOT establish. This is the SOURCE half only. It says the parsed `Shor.prog`
spec holds of the program's own elaboration; it says nothing about the compiled `.qppm`, whose
quantum and outcome rows still need the production route. That route is blocked on one
constructor — see `EmbedProducerWitness.lean` — and this file does not unblock it. Nor does it
make Shor's compiled spec follow: `ShorClauseTransfer.lean` transports the clause TEXT, and the
two halves are still unjoined. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSourceRow

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (valN_add valN_mul valN_lit)
open FormalRV.QParamSpec.CorpusShor (shGadgets shDefs shShorReq revN)
open FormalRV.QParamSpec.CorpusShorRow
  (shProgC shorEnv sh_rowC_at_the_smallest_legal_setting)
open FormalRV.QParamSpec.CorpusShorRow.Chain (shor_correct_via_chain)
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes
  (vanillaShor_outcomes_via_chain_at_blockCtx evalF_var_fuel_blind)
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode (shorGrounding_at_blockCtx)
open FormalRV.QParamSpec.CorpusShorRow.Modexp (shor_R_is_revN)
open FormalRV.QParam (elabAt)

/-! ## §1 The compiler's parse and the corpus row are one object

⚠ Not decoration. `ShorClauseTransfer` binds `Shor.prog` independently of
`Audit/Vanilla/Proof.lean`, so without these two pins the columns proved below would be about a
second parse of the same bytes, and a divergence between them would go unnoticed. -/

theorem source_is_the_corpus_row : ShorClauseTransfer.source = shShorReq := rfl

theorem defs_are_the_corpus_defs : ShorClauseTransfer.source_defs = shDefs := rfl

/-! ## §2 The observation -/

/-- ★★ **`SourceAt` IS the lowering hypothesis the chained Shor rows already take.** Both sides
are the same proposition, so the compiler lane's source premise and the semantic lane's `hC` are
interchangeable without a transport. -/
theorem sourceAt_is_the_rows_lowering (dim m bits N aa ainv rec F : Nat) (S : BaseCom dim) :
    PendingCompiler.SourceAt shGadgets (F + 20 + 12) [] dim
        (shorEnv m bits N aa ainv rec) 0 shProgC S
      ↔ (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
          [] dim (shorEnv m bits N aa ainv rec) 0 = some S :=
  Iff.rfl

/-- The block's own context, at the program's own parameter environment. Stating the rows here
rather than at an arbitrary `Ctx` is what lets the grounding be a theorem instead of a hypothesis
(`shorGrounding_at_blockCtx`). -/
noncomputable abbrev ctx (Fs dim m bits N aa ainv rec : Nat) : Ctx :=
  blockCtx shShorReq shDefs Fs dim (shorEnv m bits N aa ainv rec)

/-! ## §3 The one reading that is not a grounding field

`rev` is a `define`, not a variable, so no `ShorGrounding` field gives its value; the corpus
proves it by induction in `ModexpInduction`. The fuel shuffle is the same one
`ChainOutcomes.shor_hterm_via_chain` performs, hoisted here so both rows can use it. -/

/-- The `rev(bits, 1)` define evaluates to `revN bits 1` at the block's own context. -/
theorem rev_reading (Fs dim m bits N aa ainv rec : Nat) (hFb : bits + 2 ≤ Fs) (z : ℂ) :
    toN (SExpr.evalF shDefs Fs ((ctx Fs dim m bits N aa ainv rec).withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = revN bits 1 := by
  have h0 := shor_R_is_revN (Fs - (bits + 2))
    ((ctx Fs dim m bits N aa ainv rec).withVar "r" z) bits
    (by rw [evalF_var_fuel_blind shDefs _ Fs]
        exact (shorGrounding_at_blockCtx shDefs Fs dim m bits N aa ainv rec).gbits z)
  rw [show Fs - (bits + 2) + (bits + 2) = Fs by omega] at h0
  exact h0

/-! ## §4 The two parsed columns, from the source premise -/

/-- ★★★ **THE QUANTUM ROW OF `Shor.prog`, FROM THE SOURCE PREMISE ALONE.** Every hypothesis
other than the premise is a ℕ inequality the block's own `requires` states, plus the fuel floor
`rev` needs. The six `SExpr.evalF` readings `shor_correct_via_chain` asks for are discharged, not
assumed. -/
theorem shor_source_spec (Fs dim m bits N aa ainv rec F : Nat) (S : BaseCom dim)
    (hFb : bits + 2 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (h : PendingCompiler.SourceAt shGadgets (F + 20 + 12) [] dim
      (shorEnv m bits N aa ainv rec) 0 shProgC S) :
    specTriple ShorClauseTransfer.source shDefs Fs (ctx Fs dim m bits N aa ainv rec) dim S := by
  have G := shorGrounding_at_blockCtx shDefs Fs dim m bits N aa ainv rec
  exact shor_correct_via_chain shDefs Fs _ dim m bits N aa ainv rec (revN bits 1) F S
    hbits hrec hdim hN h2N hinv hnp rfl
    (fun z => G.gm z)
    (fun z => valN_add shDefs Fs _ _ _ m bits (G.gm z) (G.gbits z))
    (fun z => G.gdim z)
    (fun z => valN_add shDefs Fs _ _ _ (m + 4 * bits) 3
      (valN_add shDefs Fs _ _ _ m (4 * bits) (G.gm z)
        (valN_mul shDefs Fs _ _ _ 4 bits (valN_lit _ _ _ _) (G.gbits z)))
      (valN_lit _ _ _ _))
    (fun z => valN_add shDefs Fs _ _ _ rec m (G.grec z) (G.gm z))
    (fun z => rev_reading Fs dim m bits N aa ainv rec hFb z)
    h

/-- ★★★ **THE OUTCOME ROW OF `Shor.prog`, FROM THE SAME PREMISE.** The Born bound on the
record band, at the block's own context, with the state correspondence carried by the chained
`modMulMCP` row. -/
theorem shor_source_outcomes (Fs dim m bits N aa ainv rec F : Nat) (S : BaseCom dim)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (h : PendingCompiler.SourceAt shGadgets (F + 20 + 12) [] dim
      (shorEnv m bits N aa ainv rec) 0 shProgC S) :
    specOutcomesOf ShorClauseTransfer.source shDefs Fs
      (ctx Fs dim m bits N aa ainv rec) dim S :=
  vanillaShor_outcomes_via_chain_at_blockCtx Fs dim m bits N aa ainv rec
    hFb hFm hbits hrec hdim hN h2N hinv hnp F S h

/-- ★★★★ **BOTH PARSED COLUMNS, FROM THE ONE PREMISE A COMPILER ENDPOINT SUPPLIES.** This is the
Shor analogue of `PauliLadderSources`'s `*_source_spec` theorems, and it is the whole source half
of the compilation obligation. -/
theorem shor_source_columns (Fs dim m bits N aa ainv rec F : Nat) (S : BaseCom dim)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (h : PendingCompiler.SourceAt shGadgets (F + 20 + 12) [] dim
      (shorEnv m bits N aa ainv rec) 0 shProgC S) :
    specTriple ShorClauseTransfer.source shDefs Fs (ctx Fs dim m bits N aa ainv rec) dim S ∧
      specOutcomesOf ShorClauseTransfer.source shDefs Fs
        (ctx Fs dim m bits N aa ainv rec) dim S :=
  ⟨shor_source_spec Fs dim m bits N aa ainv rec F S hFb hbits hrec hdim hN h2N hinv hnp h,
   shor_source_outcomes Fs dim m bits N aa ainv rec F S hFb hFm hbits hrec hdim hN h2N hinv
     hnp h⟩

/-! ## §5 ⚠⚠ Anti-vacuity

Three ways the above could be green and empty, each with a witness. -/

/-- (a) ⚠ **THE PREMISE IS INHABITED** — at the smallest setting the block's own `requires`
admits, the source really does elaborate and lower, to a command with operations in it. Without
this every theorem in §4 could be a statement about no `S` at all. -/
theorem source_premise_inhabited :
    ∃ S : BaseCom 27,
      PendingCompiler.SourceAt shGadgets (8 + 20 + 12) [] 27
        (shorEnv 4 3 3 2 2 19) 0 shProgC S
      ∧ 0 < FormalRV.QParamSpec.comOps S :=
  sh_rowC_at_the_smallest_legal_setting

/-- ⚠ `N = 3` is not a power of two — the `hnp` side condition of §4, at the witness setting. -/
theorem three_is_not_a_power_of_two : ∀ j : Nat, (3 : Nat) ≠ 2 ^ j := by
  intro j
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j <;> norm_num
  · have h4 : (4 : Nat) ≤ 2 ^ j :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
    omega

/-- (b) ⚠⚠ **AND BOTH COLUMNS ACTUALLY FIRE THERE.** The numeric side conditions of §4 are
simultaneously satisfiable — `m=4, bits=3, N=3, a=2, ainv=2, rec=19, dim=27` meets all of
`1 ≤ bits`, `m+4·bits+3 ≤ rec`, `rec+2m ≤ dim`, `1 < N`, `2N ≤ 2^bits`, `(a·ainv) % N = 1` and
`∀ j, N ≠ 2^j` — so §4 is not an implication with an unsatisfiable hypothesis set. -/
theorem shor_columns_at_the_smallest_legal_setting (Fs : Nat) (hFb : 5 ≤ Fs) (hFm : 15 ≤ Fs) :
    ∃ S : BaseCom 27,
      PendingCompiler.SourceAt shGadgets (8 + 20 + 12) [] 27
        (shorEnv 4 3 3 2 2 19) 0 shProgC S
      ∧ 0 < FormalRV.QParamSpec.comOps S
      ∧ specTriple ShorClauseTransfer.source shDefs Fs (ctx Fs 27 4 3 3 2 2 19) 27 S
      ∧ specOutcomesOf ShorClauseTransfer.source shDefs Fs (ctx Fs 27 4 3 3 2 2 19) 27 S := by
  obtain ⟨S, hS, hops⟩ := source_premise_inhabited
  exact ⟨S, hS, hops,
    shor_source_spec Fs 27 4 3 3 2 2 19 8 S hFb (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) three_is_not_a_power_of_two hS,
    shor_source_outcomes Fs 27 4 3 3 2 2 19 8 S hFb hFm (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) three_is_not_a_power_of_two hS⟩

/-- (c) ⚠ **THE PREMISE IS LOAD-BEARING, NOT DECORATION.** The source elaboration pins `S`
uniquely, so §4's conclusions are about the program's own command and not about an arbitrary one
that happens to satisfy the spec. -/
theorem source_premise_pins_the_command (dim m bits N aa ainv rec F : Nat)
    (S T : BaseCom dim)
    (hS : PendingCompiler.SourceAt shGadgets (F + 20 + 12) [] dim
      (shorEnv m bits N aa ainv rec) 0 shProgC S)
    (hT : PendingCompiler.SourceAt shGadgets (F + 20 + 12) [] dim
      (shorEnv m bits N aa ainv rec) 0 shProgC T) :
    S = T :=
  Option.some.inj (hS.symm.trans hT)

#verify_clean source_is_the_corpus_row
#verify_clean defs_are_the_corpus_defs
#verify_clean sourceAt_is_the_rows_lowering
#verify_clean rev_reading
#verify_clean shor_source_spec
#verify_clean shor_source_outcomes
#verify_clean shor_source_columns
#verify_clean source_premise_inhabited
#verify_clean three_is_not_a_power_of_two
#verify_clean shor_columns_at_the_smallest_legal_setting
#verify_clean source_premise_pins_the_command

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSourceRow
