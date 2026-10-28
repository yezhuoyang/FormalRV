import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulFromLow
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes

/-!
# Full-state row of the `hadamards` leaf

This module parses the `hadamards` gadget of `GE2021.prog` and proves its full-state row, a uniform
superposition output: `Σ z α(z)|setReg(z, base, n, 0)⟩ ↦ Σ z Σ e<2^n (α(z)/√2^n)|setReg(z, base, n, e)⟩`.
The output column is a double sum (`fullKet2Body`, read by `fullKet2_toVec`), and the leaf's action is
the band matrix on a clear band (`had_pairAction`). The results are `had_block`, `had_parsedCall` and
`had_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The `hadamards` leaf under its full-state row: a uniform superposition output

`Σ z α(z)|setReg(z, base, n, 0)⟩ ↦ Σ z Σ e<2^n (α(z)/√2^n)|setReg(z, base, n, e)⟩`. The output
column is a double sum, read by `fullKet2_toVec`; the leaf's action is the band matrix on a clear
band. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec.DefCongr (evalF_defEnv_congr)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geDefs hadamards_lower)
open FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows (amplitudeOver amplitudeOver_eval)
open GEWordContract
open Matrix

qparmspec_def newHad from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "hadamards"

/-! ### Double-sum columns -/

/-- the inner column `Σ v < 2^N . A * |E⟩_q[0, dim)` -/
def fullKet2Body (v : String) (N A E : SExpr) : Ket :=
  .sum v ((SExpr.lit 2).pow N) (.smul A (.w (.ketE E (.range .q (.lit 0) (.var "dim")))))

theorem fullKet2_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String) (N A E : SExpr)
    (m : Nat) (s : ℂ) (e : Nat → Nat → Nat) (hvd : v ≠ "dim")
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hN : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) N = (m : ℂ))
    (hA : ∀ z j : Nat, SExpr.evalF de fuel ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)) A =
      c.lookupAmp "α" z * s)
    (hE : ∀ z j : Nat, SExpr.evalF de fuel ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)) E =
      (e z j : ℂ)) :
    Ket.toVec de fuel c dim (.sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body v N A E)) =
      ∑ z ∈ Finset.range (2 ^ dim),
        c.lookupAmp "α" z • (s • ∑ j ∈ Finset.range (2 ^ m), word dim (e z j)) := by
  rw [FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ (2 ^ dim)
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd))]
  apply Finset.sum_congr rfl
  intro z _
  rw [fullKet2Body, FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ (2 ^ m)
      (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (hN z)),
    Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [toVec_smul, hA z j, smul_smul, toVec_of_isBasis de fuel _ dim _ rfl]
  congr 1
  apply f_to_vec_congr
  intro q hq
  have hd' : ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ hvd, lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  rw [FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _ E
    (.lit 0) (.var "dim") (e z j) 0 dim q _ (hE z j) (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd'), if_pos (by omega), Nat.sub_zero]

theorem fullKet2_wires (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String) (N A E : SExpr)
    (m : Nat) (hvd : v ≠ "dim") (hd : c.lookupVar "dim" = (dim : ℂ))
    (hN : SExpr.evalF de fuel (c.withVar "z" (0 : ℂ)) N = (m : ℂ)) :
    restWires dim
      (Ket.wires de fuel c (.sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body v N A E))) =
      [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  apply hq.2
  have hd' : ((c.withVar "z" (0 : ℂ)).withVar v (0 : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ hvd, lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hb := valN_pow de fuel c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd)
  have hb2 := valN_pow de fuel (c.withVar "z" (0 : ℂ)) (.lit 2) N 2 m (evalF_lit_any _ _ _ _) hN
  simp only [fullKet2Body, Ket.wires, List.mem_flatMap]
  refine ⟨(0 : ℂ), ?_, (0 : ℂ), ?_, ?_⟩
  · simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [valN_toN hb2, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [Writer.wires, wires_range_q de fuel _ _ _ 0 dim (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hd'), Nat.sub_zero, strideWires, List.mem_map, List.mem_range]
    exact ⟨q, hq.1, by simp⟩

/-- the amplitude `α(z) * (1/sqrt(2^v))`, in the proposed table: it calls no define, so its value
is the canonical table's -/
theorem amp_value (F : Nat) (cc : Ctx) (v : String) (m zv : Nat)
    (hm : cc.lookupVar v = (m : ℂ)) (hz : cc.lookupVar "z" = (zv : ℂ)) :
    SExpr.evalF newDefs F cc (amplitudeOver v) =
      cc.lookupAmp "α" zv * (Real.sqrt 2 / 2 : ℂ) ^ m := by
  rw [← evalF_defEnv_congr geDefs newDefs [] (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) F _
    (by intro nm hnm; simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
      amplitudeOver] at hnm) cc]
  exact amplitudeOver_eval F cc v m zv hm hz

/-! ### The band on a clear background -/

theorem bandOverW_setRegN (w base x : Nat) : ∀ n,
    FormalRV.QParam.Ex1W.bandOverW (Nat.testBit w) (fun i ↦ base + i) n x =
      Nat.testBit (setRegN w base n x) := by
  intro n
  induction n with
  | zero =>
    funext q
    rw [FormalRV.QParam.Ex1W.bandOverW_zero, testBit_setRegN,
      if_neg (show ¬(base ≤ q ∧ q < base + 0) by omega)]
  | succ n ih =>
    funext q
    rw [FormalRV.QParam.Ex1W.bandOverW_succ, ih]
    by_cases hq : q = base + n
    · subst hq
      rw [FormalRV.Framework.update_eq, testBit_setRegN,
        if_pos (show base ≤ base + n ∧ base + n < base + (n + 1) by omega),
        Nat.add_sub_cancel_left]
    · rw [FormalRV.Framework.update_neq _ _ _ _ hq, testBit_setRegN, testBit_setRegN]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- The leaf's own band: every clear-band word goes to the uniform superposition over the band. -/
theorem had_pairAction (dim base n : Nat) (hfit : base + n ≤ dim) :
    PairAction (FormalRV.QParam.Ex1.hBandCom dim base n) (fun z ↦ setRegN z base n 0)
      (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x)) := by
  have hvec : ∀ z, FormalRV.QParam.Ex1.bandMat dim base n * word dim (setRegN z base n 0) =
      hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x) := by
    intro z
    rw [word, FormalRV.QParam.Ex1.bandMat_on_band_zero dim base _ n hfit (fun i hi ↦ by
      rw [testBit_setRegN, if_pos (show base ≤ base + i ∧ base + i < base + n by omega)]
      exact Nat.zero_testBit _)]
    unfold hadS
    congr 1
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [bandOverW_setRegN, setRegN_setRegN_same]
    rfl
  intro z z' _ _
  rw [FormalRV.QParam.Ex1.c_eval_hBandCom, conj_pair, hvec, hvec]

/-! ### The row -/

def hadP : SExpr := .app "setReg" [.var "z", .var "base", .var "n", .lit 0]
def hadE : SExpr := .app "setReg" [.var "z", .var "base", .var "n", .var "e"]

theorem had_binders : newHad.binders = [("α", none)] := rfl
theorem had_assumes : newHad.assumes = some { ket := fullKet hadP } := rfl
def hadQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body "e" (.var "n") (amplitudeOver "n") hadE)

theorem had_ensures : newHad.ensures = some { ket := hadQk } := rfl
theorem had_requires : newHad.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "n")).and
      (SProp'.cmp CmpOp.le ((SExpr.var "base").add (SExpr.var "n")) (SExpr.var "dim")) := rfl

abbrev hadBinds (dim base n : Nat) : List (String × Nat) :=
  [("dim", dim), ("base", base), ("n", n)]

theorem had_P (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 1) ((ampCtx c g).withVar "z" (z : ℂ)) hadP =
      (setRegN z base n 0 : ℂ) := by
  have h := hc.word (by simp) g z
  exact setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z base n 0
    (valN_var _ _ _ _ _ (wordVar c g z)) (valN_var _ _ _ _ _ (h.get "base" base))
    (valN_var _ _ _ _ _ (h.get "n" n)) (evalF_lit_any _ _ _ _)

theorem had_Q (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (g : Nat → ℂ) :
    Ket.toVec newDefs (F + 1) (ampCtx c g) dim hadQk =
      outKet dim (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x))
        g := by
  have ha := hc.amp g
  rw [hadQk, fullKet2_toVec newDefs (F + 1) dim _ "e" (.var "n") (amplitudeOver "n") hadE n
    (hadS n) (fun z x ↦ setRegN z base n x)
    (by decide) (ha.get "dim" dim)
    (fun z ↦ valN_var _ _ _ _ _ ((ha.word (by simp) g z).get "n" n))
    (fun z j ↦ amp_value _ _ "n" n z
      (lk_ne _ (by decide) ((ha.word (by simp) g z).get "n" n))
      (lk_ne _ (by decide) (wordVar c g z)))
    (fun z j ↦ setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z base n j
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) (wordVar c g z)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((ha.word (by simp) g z).get "base" base)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((ha.word (by simp) g z).get "n" n)))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

theorem had_Qw (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (g : Nat → ℂ) :
    restWires dim (Ket.wires newDefs (F + 1) (ampCtx c g) hadQk) = [] :=
  fullKet2_wires newDefs (F + 1) dim _ "e" _ _ _ n (by decide) ((hc.amp g).get "dim" dim)
    (valN_var _ _ _ _ _ (((hc.amp g).word (by simp) g 0).get "n" n))

theorem had_geom (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (hr : SProp'.holds newDefs F c newHad.requires) : 0 < n ∧ base + n ≤ dim := by
  rw [had_requires] at hr
  obtain ⟨h1, h2⟩ := hr
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hc.get "n" n)) h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "base" base))
      (valN_var _ _ _ _ _ (hc.get "n" n))) (valN_var _ _ _ _ _ (hc.get "dim" dim)) h2⟩

theorem had_req (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (hn : 0 < n) (hfit : base + n ≤ dim) : SProp'.holds newDefs F c newHad.requires := by
  rw [had_requires]
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hc.get "n" n)) hn,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "base" base))
      (valN_var _ _ _ _ _ (hc.get "n" n))) (valN_var _ _ _ _ _ (hc.get "dim" dim)) hfit⟩

/-- The new full-state `hadamards` row, from the leaf's own band. -/
theorem had_block (F dim base n : Nat) (c : Ctx) (hc : Binds c (hadBinds dim base n)) :
    Block newHad newDefs (F + 1) c dim (FormalRV.QParam.Ex1.hBandCom dim base n) := by
  apply block_of_pairActionK newHad newDefs (F + 1) dim c _ hadP _ (fun z ↦ setRegN z base n 0)
    _ had_binders had_assumes had_ensures (hc.get "dim" dim) (had_P F c hc) (had_Q F c hc)
    (had_Qw F c hc)
  intro g hreq
  exact had_pairAction dim base n (had_geom _ _ (hc.amp g) hreq).2

/-- The parsed `hadamards` call meets its full-state row. -/
theorem had_parsedCall (F G dim base n : Nat) (c : Ctx) (hc : Binds c (hadBinds dim base n))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 3) env
        (Circ.call "hadamards" [GExpr.lit base, GExpr.lit n] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block newHad newDefs (F + 1) c dim C :=
  ⟨_, hadamards_lower dim base n G env venv, had_block F dim base n c hc⟩

/-- the `hadamards` row's action, read from the row alone -/
theorem had_rowAction (F dim base n : Nat) (c : Ctx) (hc : Binds c (hadBinds dim base n))
    (hn : 0 < n) (hfit : base + n ≤ dim) (C : BaseCom dim)
    (hrow : Block newHad newDefs (F + 1) c dim C) :
    PairAction C (fun z ↦ setRegN z base n 0)
      (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x)) :=
  pairAction_of_blockK newHad newDefs (F + 1) dim c C hadP _ _ _ had_binders had_assumes
    had_ensures (hc.get "dim" dim) (had_P F c hc) (had_Q F c hc) (had_Qw F c hc)
    (fun g ↦ had_req _ _ (hc.amp g) hn hfit) hrow

#verify_clean fullKet2_toVec
#verify_clean had_parsedCall
#verify_clean had_rowAction

end GEFullStatePilot
