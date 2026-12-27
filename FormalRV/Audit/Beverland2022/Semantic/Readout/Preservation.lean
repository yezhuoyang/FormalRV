import FormalRV.Audit.Beverland2022.Semantic.Readout.Geometry
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.SmallRows
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Bridge

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! # Arithmetic and recycled readout preservation

The actual loaded multiplication transports arbitrary coherent word families after its
fresh arithmetic records are forgotten, while retaining every readout record. The source
preparation admits the first multiplication; multiplication and each readout outcome preserve
the workspace admission needed for later windows. The reversed packed exponent's five-bit
window has exactly the data-bit order used by the adaptive readout kernel.

The actual parsed reload has the normalized uniform active-window channel on arbitrary
coherent families whose five recycled wires start clear. Its branch labels retain inactive
controls and readout records and preserve multiplication admission. These interfaces do not
establish the whole interleaved loop: deriving their state invariants at every iteration,
composing the history-dependent amplitudes, and the final distribution/error-bound bridge
remain separate.
-/

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open CxGenvCongr GEFullStatePilot GEWordContract GERunway
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShor.QftInv FormalRV.QParamSpec.QftInv
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets hadamards_lower)
open Matrix
open scoped BigOperators

/-- Every label of the source's proved two-coset preparation admits the first one-piece
multiplication, and all records start at zero. The empty exponent band is the actual
recycled-source preparation, before the first window's Hadamards. -/
theorem beverland_prepared_admission
    (L N pb wb ob az nZ ctrl cb nR e j j' : Nat)
    (hpw : pb + L + 1 ≤ wb) (hwo : wb + L + 1 ≤ ob)
    (hoz : ob + L + 1 ≤ az) (hzc : az + nZ ≤ ctrl) (hcb : ctrl < cb) :
    mrPreN 1 L pb wb ob az nZ ctrl cb nR (topU4 L N pb wb ctrl 0 ctrl e j j') =
      topU4 L N pb wb ctrl 0 ctrl e j j' ∧
      (∀ r, (topU4 L N pb wb ctrl 0 ctrl e j j').testBit (cb + r) = false) := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro q
    simp only [mrPreN, mrClrN, Nat.one_mul, testBit_setRegN, topU4_bit, Nat.zero_testBit]
    split_ifs <;> first | rfl | omega | simp_all
  · intro r
    simp (disch := omega) only [topU4_bit, ite_eq_right]

/-- At every visited cell index, the mathematical reference window has the required
reversed bit of the first or second exponent, including a straddled window. Relating
this reference to the live recycled wires remains a loop-invariant obligation. -/
theorem beverland_window_data_bit (nA ell a b m i : Nat)
    (hi : i < min 5 (nA + ell - m * 5)) :
    (eWin 5 (revN nA a + 2 ^ nA * revN ell b) m).testBit i =
      if m * 5 + i < nA then a.testBit (nA - 1 - (m * 5 + i))
      else b.testBit (nA + ell - 1 - (m * 5 + i)) := by
  have hi5 : i < 5 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hiall : m * 5 + i < nA + ell := by
    have := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    omega
  unfold eWin
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi5, Bool.true_and,
    Nat.testBit_shiftRight, Nat.add_comm (revN nA a),
    Nat.testBit_two_pow_mul_add _ (revN_lt nA a)]
  split_ifs with hfirst
  · exact testBit_revN nA a (m * 5 + i) hfirst
  · rw [testBit_revN ell b (m * 5 + i - nA) (by omega)]
    congr 1
    omega

/-- The first statement of the actual parsed recycled loop body. -/
def bvReload : Option Circ := do
  let d ← bvGadgets.find? (fun d => d.name == "bvRecycled")
  match d.body with
  | .seq _ (.seq _ (.seq _ (.forRange _ _ _ (.seq reload _)))) => some reload
  | _ => none

theorem beverland_reload_present :
    bvReload = some (.call "hadamards"
      [.var "expWire", .ifLt (.lit 5)
        (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.lit 5)))
        (.lit 5) (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.lit 5)))]
      MapExpr.idM) := rfl

/-- The parsed reload lowers to the existing contiguous Hadamard band. -/
theorem beverland_reload_lower (dim G : Nat) (aenv : ArrEnv) (env venv : VarEnv)
    (eb nA ell m : Nat)
    (he : (GExpr.var "expWire").eval env aenv = eb)
    (ha : (GExpr.var "nA").eval env aenv = nA)
    (hl : (GExpr.var "ehL").eval env aenv = ell)
    (hm : (GExpr.var "m").eval env aenv = m) :
    bvReload.bind (fun body ↦ (elabAt bvGadgets aenv (G + 3) env body).toBaseCom
      aenv dim venv 0) =
        some (FormalRV.QParam.Ex1.hBandCom dim eb (min 5 (nA + ell - m * 5))) := by
  rw [beverland_reload_present]
  dsimp only [Option.bind]
  rw [beverland_arithmetic_elab aenv (G + 3) env _ (by
    simp [callNames, resolved, isRev, revMark, importedArithmeticNames])]
  rw [show G + 3 = (G + 2) + 1 by omega,
    call_args_any geGadgets "hadamards" ⟨_, rfl⟩ rfl _ aenv env _ MapExpr.idM rfl
      [eb, min 5 (nA + ell - m * 5)] (by
        have hmin : (if 5 < nA + ell - m * 5 then 5 else nA + ell - m * 5) =
            min 5 (nA + ell - m * 5) := by split_ifs <;> omega
        simp only [List.map, nexpr_eval, he, ha, hl, hm, hmin])]
  exact hadamards_lower dim eb (min 5 (nA + ell - m * 5)) G env venv

/-- On an arbitrary coherent spectator family with the five recycled wires clear, the
actual source reload produces the uniform amplitudes of the newly active window. -/
theorem beverland_reload_channel (dim G : Nat) (aenv : ArrEnv) (env venv : VarEnv)
    (eb nA ell m : Nat)
    (he : (GExpr.var "expWire").eval env aenv = eb)
    (ha : (GExpr.var "nA").eval env aenv = nA)
    (hl : (GExpr.var "ehL").eval env aenv = ell)
    (hm : (GExpr.var "m").eval env aenv = m)
    (hfit : eb + 5 ≤ dim) {ι : Type} (S : Finset ι) (β : ι → ℂ) (u : ι → Nat)
    (hu : ∀ i ∈ S, u i < 2 ^ dim)
    (hz : ∀ i ∈ S, ∀ j < 5, (u i).testBit (eb + j) = false) :
    let n := min 5 (nA + ell - m * 5)
    ∃ C : BaseCom dim,
      bvReload.bind (fun body ↦ (elabAt bvGadgets aenv (G + 3) env body).toBaseCom
        aenv dim venv 0) = some C ∧
      c_eval C ((∑ i ∈ S, β i • word dim (u i)) *
        (∑ i ∈ S, β i • word dim (u i))ᴴ) =
        (∑ i ∈ S, β i • (hadS n • ∑ x ∈ Finset.range (2 ^ n),
          word dim (setRegN (u i) eb n x))) *
        (∑ i ∈ S, β i • (hadS n • ∑ x ∈ Finset.range (2 ^ n),
          word dim (setRegN (u i) eb n x)))ᴴ := by
  dsimp only
  refine ⟨_, beverland_reload_lower dim G aenv env venv eb nA ell m he ha hl hm, ?_⟩
  apply (had_pairAction dim eb (min 5 (nA + ell - m * 5)) (by omega)).on_sum
  intro i hi
  exact ⟨hu i hi, setRegN_zero_self (fun j hj ↦ hz i hi j (by omega))⟩

/-- Each generated label keeps prior/future records and inactive final-window controls.
The active-window value is the actual fresh branch label. -/
theorem beverland_reload_branch_bits (eb nA ell m z x : Nat)
    (hz : ∀ j < 5, z.testBit (eb + j) = false) :
    let n := min 5 (nA + ell - m * 5)
    (∀ j < n, (setRegN z eb n x).testBit (eb + j) = x.testBit j) ∧
    (∀ j, n ≤ j → j < 5 → (setRegN z eb n x).testBit (eb + j) = false) ∧
    (∀ r, eb + 5 ≤ r → (setRegN z eb n x).testBit r = z.testBit r) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simpa only [Nat.add_sub_cancel_left] using!
      testBit_setRegN_in (x := z) (b := eb) (n := min 5 (nA + ell - m * 5))
        (v := x) (q := eb + j) (by omega) (by omega)
  · intro j hj hj5
    rw [testBit_setRegN_out (by omega)]
    exact hz j hj5
  · intro r hr
    exact testBit_setRegN_out (by omega)

/-- Fresh Hadamard branch labels retain the reused multiplication's workspace admission. -/
theorem beverland_reload_admission
    {dim W bits g L pb wb ob az eb nW wM ctrl cb : Nat}
    (layout : RMGeom dim W bits g L pb wb ob az eb 0 nW 5 wM ctrl cb)
    (nA ell m z x : Nat)
    (hadm : mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb
      (2 * nW * laM (5 + wM) W) z = z) :
    let n := min 5 (nA + ell - m * 5)
    mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb
      (2 * nW * laM (5 + wM) W) (setRegN z eb n x) = setRegN z eb n x := by
  dsimp only
  let inp := mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb
    (2 * nW * laM (5 + wM) W)
  have hpw := layout.hpw
  have hwo := layout.hwo
  have hoz := layout.hoz
  have hze := layout.hze
  have hec : eb + 5 ≤ ctrl := by simpa using! layout.hec
  have hcc := layout.hcc
  have hwidth : (bits + g - 1) / g * (L + 1) =
      (bits + g - 1) / g * L + (bits + g - 1) / g := by ring
  have hf : BandFrame inp eb (eb + 5) :=
    bandFrame_mrPreN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  change inp _ = _
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : eb ≤ q ∧ q < eb + 5
  · exact hf.1 _ q hq.1 hq.2
  · have hout : q < eb ∨ eb + 5 ≤ q := by omega
    calc
      (inp (setRegN z eb (min 5 (nA + ell - m * 5)) x)).testBit q =
          (inp z).testBit q := hf.2 _ _ (fun r hr ↦ testBit_setRegN_out (by omega)) q hout
      _ = z.testBit q := congrArg (fun w : Nat ↦ w.testBit q) hadm
      _ = (setRegN z eb (min 5 (nA + ell - m * 5)) x).testBit q :=
        (testBit_setRegN_out (by omega)).symm

/-- Both labels of the coherent multiplication contract preserve every separate readout
record. This includes prior history and future zero records, irrespective of their values. -/
theorem beverland_multiplication_word_readout
    {dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb : Nat}
    (layout : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb)
    (T : Nat → Nat) (m tSize R z j : Nat)
    (hR : cb + 2 * nW * laM (wE + wM) W ≤ R) :
    (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
      (2 * nW * laM (wE + wM) W) z).testBit (R + j) = z.testBit (R + j) ∧
    (setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM)
      ctrl (eb + ew * wE) m nW tSize wE wM z) cb
        (cb + 2 * nW * laM (wE + wM) W - cb) 0).testBit (R + j) =
      z.testBit (R + j) := by
  have hpw := layout.hpw
  have hwo := layout.hwo
  have hoz := layout.hoz
  have hze := layout.hze
  have hec := layout.hec
  have hcc := layout.hcc
  have hwidth : (bits + g - 1) / g * (L + 1) =
      (bits + g - 1) / g * L + (bits + g - 1) / g := by ring
  constructor
  · exact mrPreN_testBit_out (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · rw [testBit_setRegN_out (by omega)]
    exact rmQN_testBit_out (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Each outcome label of the actual readout cell preserves next-window admission:
recording the outcome and resetting the recycled exponent wire alter neither the next
arithmetic workspace nor its fresh record band. -/
theorem beverland_readout_preserves_next_admission
    {dim W bits g L pb wb ob az eb nW wE wM ctrl cb : Nat}
    (layout : RMGeom dim W bits g L pb wb ob az eb 0 nW wE wM ctrl cb)
    (i r : Nat) (hi : i < wE) (hr : cb + 2 * nW * laM (wE + wM) W ≤ r)
    (f : Nat → Bool) (b : Bool)
    (hadm : mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
      (2 * nW * laM (wE + wM) W) (bitWord f dim) = bitWord f dim) :
    mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
      (2 * nW * laM (wE + wM) W) (bitWord (update (update f r b) (eb + i) false) dim) =
        bitWord (update (update f r b) (eb + i) false) dim := by
  let inp := mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
    (2 * nW * laM (wE + wM) W)
  have hpw := layout.hpw
  have hwo := layout.hwo
  have hoz := layout.hoz
  have hze := layout.hze
  have hec : eb + wE ≤ ctrl := by simpa using! layout.hec
  have hcc := layout.hcc
  have hwidth : (bits + g - 1) / g * (L + 1) =
      (bits + g - 1) / g * L + (bits + g - 1) / g := by ring
  have hq : BandFrame inp (eb + i) (eb + i + 1) :=
    bandFrame_mrPreN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hr' : BandFrame inp r (r + 1) :=
    bandFrame_mrPreN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have step (w : Nat) (hw : SetFrame (fun x ↦ inp x = x) w)
      (a : Nat → Bool) (v : Bool) (ha : inp (bitWord a dim) = bitWord a dim) :
      inp (bitWord (update a w v) dim) = bitWord (update a w v) dim := by
    apply (hw _ _ ?_).mpr ha
    intro q hqw
    by_cases hqd : q < dim
    · rw [testBit_bitWord _ dim q hqd, testBit_bitWord _ dim q hqd,
        update_neq _ _ _ _ hqw]
    · rw [testBit_bitWord_high _ dim q (by omega),
        testBit_bitWord_high _ dim q (by omega)]
  exact step (eb + i) (hq.setFrame le_rfl (by omega)) (update f r b) false
    (step r (hr'.setFrame le_rfl (by omega)) f b hadm)

/-- The actual parsed multiplication transports arbitrary coherent amplitudes after only its
fresh arithmetic records are forgotten. Every readout bit is retained on both word families. -/
theorem beverland_multiplication_readout_marginal
    (F G dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb R : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (layout : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb)
    (hTW : ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2)
        (((2 * m + p) * nW + k) * tSize) T tb)
    (hR : cb + 2 * nW * laM (wE + wM) W ≤ R)
    (eenv venv : List (String × Nat)) :
    let span := 2 * nW * laM (wE + wM) W
    let inp := mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb span
    let out := fun z ↦ setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az
      (lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM z) cb (cb + span - cb) 0
    ∃ C : BaseCom dim,
      (elabAt bvGadgets aenv (G + 6 * (wE + wM) + 40) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g,
            GExpr.lit L, GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az,
            GExpr.lit eb, GExpr.lit ew, GExpr.lit m, GExpr.lit nWin, GExpr.lit nW,
            GExpr.lit tSize, GExpr.lit ctrl, GExpr.lit cb] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C ∧
      (∀ α : Nat → ℂ,
        forgetRest dim (restWires dim (gapWires dim cb (cb + span)))
          (c_eval C (wordKet dim inp α * (wordKet dim inp α)ᴴ)) =
            wordKet dim out α * (wordKet dim out α)ᴴ) ∧
      (∀ z j, (inp z).testBit (R + j) = z.testBit (R + j) ∧
        (out z).testBit (R + j) = z.testBit (R + j)) := by
  dsimp only
  obtain ⟨C, hl, ha⟩ := beverland_multiplication_action F G dim wE wM W bits g L
    pb wb ob az eb ew m nWin nW tSize ctrl cb T tb c hc aenv hT htb harrT harr layout
    hTW hTab eenv venv
  refine ⟨C, hl, ?_, ?_⟩
  · intro α
    apply ha.on_input (gapRest_lt layout.hcbd) _ α
    intro z _ w hw
    have hw' := (mem_gapRest layout.hcbd w).mp hw
    rw [testBit_setRegN_in hw'.1 (by omega), Nat.zero_testBit]
  · intro z j
    exact beverland_multiplication_word_readout layout T m tSize R z j hR

#verify_clean beverland_prepared_admission
#verify_clean beverland_window_data_bit
#verify_clean beverland_multiplication_word_readout
#verify_clean beverland_readout_preserves_next_admission
#verify_clean beverland_multiplication_readout_marginal

#verify_clean beverland_reload_present
#verify_clean beverland_reload_lower
#verify_clean beverland_reload_channel
#verify_clean beverland_reload_branch_bits
#verify_clean beverland_reload_admission

end FormalRV.Audit.Beverland2022.Semantic
