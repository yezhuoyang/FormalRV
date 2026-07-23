/-
  FormalRV.Arithmetic.PowerProductLookup  —  umbrella
  ==============================================================================
  Generic, paper-INDEPENDENT power-product (split) lookup machinery, extracted to the
  Arithmetic layer (imports NO Audit module):

    • `ANF`             — GF(2) ANF/Möbius involution + `anf_eval_decodeReg` (the evaluation
                          identity in the circuit's form, connected to the real `decodeReg`);
    • `MultiTargetWrite`— the reusable coherent multi-target Toffoli write `multiTargetANDWrite`
                          (gidneyAND ; reused `cx_gates_from_indices` fanout ; measured uncompute),
                          with off-diagonal channel, cleanup, well-typedness, `.t = 4` resource
                          projection, and non-vacuity;
    • `SplitLookup6Def` — the w=6 split power-product lookup `splitLookup6Padded : BaseCom` assembled
                          from named pieces (products / one-sided writes / 49 Cartesian cross writes /
                          reverse cleanup), its well-typedness, the 49-from-Cartesian-length lemma, and
                          the cross-write component channel.
    • `SplitLookup6Semantics` — COMPOSED-component channel semantics: the keystone `seqOf` fold-channel
                          lemma; bridges A (`addrPos`) & B (`coefficientWord_testBit`); Bridge C
                          (product control values + preservation); and the composed `c_eval` channels of
                          all EIGHT components (products / constant / one-sided / 49-cross / cleanup),
                          each a theorem about the whole named component (not a single leaf stage).
    • `SplitLookup6Supports` — support mathematics: the structural 64-support decomposition
                          (`allSupports` = `univ.powerset`), the control⇔support-inclusion bridge
                          (`monoVal_iff_subset`), and fold-level preservation of the write components.
    • `SplitLookup6Correctness` — the LITERAL full-object channel `splitLookup6Padded_channel`
                          (`c_eval (L.splitLookup6Padded T) |f₁⟩⟨f₂| = |splitLookup6Action f₁⟩⟨…⟩`,
                          all 8 components composed via `c_eval_useq`) + the preservation ledger points
                          (addresses / products cleared / scratch cleared / unrelated wires).
-/
import FormalRV.Arithmetic.PowerProductLookup.ANF
import FormalRV.Arithmetic.PowerProductLookup.MultiTargetWrite
import FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Def
import FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Semantics
import FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Supports
import FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Correctness
