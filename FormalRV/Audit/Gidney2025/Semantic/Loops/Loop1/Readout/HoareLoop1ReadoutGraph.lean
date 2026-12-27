import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSemantic

/-!
# First loop's readout on its coherent family

This module shows that the first loop's readout consumes the source row on its actual coherent family.
At the iteration's values `values`, `geometry` derives the readout's geometry, `retained_address` and
`measured_word` read the address and the measured word of each member, and `readout_of_rows` gives the
readout's action on the family from the source rows: a uniform sum over the readout records of the
families labelled by the measured words.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.Loop1ReadoutGraph

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop1Coherent
open HoareLoop1Lowering (mxBase mxCommand)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1CopyContract (width)
open HoareReadoutContracts (Geometry)
open HoareXReadoutInstrument (phase)
open HoareXReadoutBranches (familyState)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)
open ReadoutGraphCaller (canonical)
open ReadoutGraphSemantic (absoluteContext absoluteValues)

def values (v : String → Nat) (j : Nat) : String → Nat
  | "W" => v "D"
  | "base" => v "dlogBase"
  | "stride" => 3
  | "cb" => mxBase v j
  | "top" => 0
  | s => v s

theorem absolute_context_values (c : Ctx) (v : String → Nat) (j : Nat) :
    Values (absoluteContext c (values v j)) (values v j) := by
  have he : absoluteValues (values v j) = values v j := by
    funext s
    by_cases hs : s = "top" <;> simp [absoluteValues, hs, values]
  simpa only [he] using! ReadoutGraphSemantic.absolute_values c (values v j)

theorem source_rows (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat) :
    SourceRow row defs (F + 2) (absoluteContext c (values v j))
      (v "dim") (mxCommand v j) :=
  ReadoutGraphSemantic.state_rows F _ (values v j) (absolute_context_values c v j) rfl

theorem geometry (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1") :
    Geometry (values v j) := by
  have := G.dlog_addr
  have := G.addr_pp
  have := G.pp_cb
  have := G.w1_pow
  have := G.cb_dim
  have := G.stride
  have := G.D2
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  refine ⟨by change 0 < 3; decide, ?_, ?_, mx_sep v j G⟩
  · intro k hk
    change k < v "D" at hk
    change v "dlogBase" + 3 * k < v "dim"
    omega
  · change mxBase v j + v "D" ≤ v "dim"
    rw [mxBase_eq]
    omega

noncomputable def address (v : String → Nat) (z : Nat) : Nat :=
  bitWord (fun k ↦ z.testBit (v "addrBase" + k)) (v "w1")

noncomputable def beta (v : String → Nat) (tanf : Nat → Nat) (j z : Nat) : Nat :=
  AnfFold.anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1")
    (address v z) (2 ^ v "w1")

theorem retained_address (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1")
    (tanf : Nat → Nat) (sp : Nat → Bool) (x0 y : Nat) :
    address v (canonical (values v j) (g4 v tanf sp x0 y j)) = slice v j y := by
  have hs : slice v j y < 2 ^ v "w1" :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (width_le v j))
  apply (bitWord_eq_iff _ _ _ hs).mpr
  intro k hk
  have := G.addr_pp
  have := G.pp_cb
  have := G.cb_dim
  have := G.w1_pow
  change (bitWord (g5 v tanf sp x0 y j 0) (v "dim")).testBit (v "addrBase" + k) = _
  rw [testBit_bitWord _ _ _ (by omega)]
  exact g5_addr v tanf sp x0 y j 0 G hj k hk

theorem measured_word (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1")
    (tanf : Nat → Nat) (sp : Nat → Bool) (x0 y k : Nat) (hk : k < v "D") :
    g4 v tanf sp x0 y j (v "dlogBase" + 3 * k) =
      (beta v tanf j (canonical (values v j) (g4 v tanf sp x0 y j))).testBit k := by
  rw [g4_rail0 v tanf sp x0 y j G hj k hk]
  unfold beta
  rw [retained_address v G j hj tanf sp x0 y]
  rfl

theorem readout_of_rows (F : Nat) (c : Ctx) (v : String → Nat) (G : Geo v)
    (j : Nat) (hj : j < v "W1") (hc : Values c (values v j)) (hr : c.recBase = 0)
    (rows : SourceRow row defs (F + 2) c (v "dim") (mxCommand v j))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 y : ι → Nat)
    (tanf : Nat → Nat) :
    c_eval (mxCommand v j)
        (superOf (v "dim") S a (fun i ↦ g4 v tanf (sp i) (x0 i) (y i) j)) =
      (1 / 2 : ℂ) ^ v "D" • ∑ m ∈ Finset.range (2 ^ v "D"),
        superOf (v "dim") S
          (fun i ↦ a i * phase (v "dlogBase") 3 (v "D") m
            (g4 v tanf (sp i) (x0 i) (y i) j))
          (fun i ↦ g5 v tanf (sp i) (x0 i) (y i) j m) := by
  have hg := geometry v G j hj
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hstride := G.stride
  have he := ReadoutGraphCaller.row_on_graph F c (values v j) hc hr hg
    (Nat.zero_le _) (mxCommand v j) rows S a
    (fun i ↦ g4 v tanf (sp i) (x0 i) (y i) j) (beta v tanf j)
    (fun i _ k hk ↦ g4_rec v tanf (sp i) (x0 i) (y i) j G _
      ⟨by change v "cb" ≤ mxBase v j + k; rw [mxBase_eq]; omega,
       by change mxBase v j + k < _; rw [mxBase_eq]; change k < v "D" at hk; omega⟩)
    (fun i _ k hk ↦ measured_word v G j hj tanf (sp i) (x0 i) (y i) k hk)
  change c_eval (mxCommand v j)
      (superOf (v "dim") S a (fun i ↦ g4 v tanf (sp i) (x0 i) (y i) j)) =
    ∑ m : Fin (2 ^ v "D"), (1 / 2 : ℂ) ^ v "D" •
      familyState (v "dim") (v "dlogBase") 3 (mxBase v j) (v "D") S a
        (fun i ↦ g4 v tanf (sp i) (x0 i) (y i) j) m at he
  rw [he]
  simp only [familyState, g5, Finset.smul_sum]
  exact Fin.sum_univ_eq_sum_range (fun m : Nat ↦ (1 / 2 : ℂ) ^ v "D" •
    superOf (v "dim") S
      (fun i ↦ a i * phase (v "dlogBase") 3 (v "D") m
        (g4 v tanf (sp i) (x0 i) (y i) j))
      (fun i ↦ g5 v tanf (sp i) (x0 i) (y i) j m)) _

#verify_clean geometry
#verify_clean absolute_context_values
#verify_clean source_rows
#verify_clean retained_address
#verify_clean measured_word
#verify_clean readout_of_rows

end FormalRV.Audit.Gidney2025.Loop1ReadoutGraph
