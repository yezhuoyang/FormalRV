import FormalRV.Audit.Beverland2022.Semantic.Readout.Window

/-!
# One actual recycled-exponent window cycle

This module projects the reload, loaded multiplication, and complete adaptive
readout from the parsed Beverland source and composes their checked channels.
The result retains arbitrary coherent data pairs and every readout outcome,
while discarding only the explicitly bounded arithmetic record band.

Table, layout, workspace admission, and recorded-history conditions are explicit.
The outer-loop induction and the complete factoring distribution and error bound
remain separate obligations; this theorem establishes one actual source cycle.
-/
set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisAsc
open FormalRV.QParam.GateLang FormalRV.QParam
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.Audit.Shared.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract FormalRV.Audit.SharedGadgets.Runway Matrix
open scoped BigOperators

/-- The actual body of the authored recycled-window loop. -/
def bvCycle : Option Circ := do
  let d ← bvGadgets.find? (fun d => d.name == "bvRecycled")
  match d.body with
  | .seq _ (.seq _ (.seq _ (.forRange _ _ _ body))) => some body
  | _ => none

/-- The multiplication statement in that same source body. -/
def bvCycleMultiplication : Option Circ := do
  let .seq _ (.seq mul _) ← bvCycle | none
  some mul

/-- Actual source argument expressions, obtained from the projected call. -/
def bvCycleMulArgs : List GExpr :=
  match bvCycleMultiplication with
  | some (.call _ args _) => args
  | _ => []

theorem beverland_cycle_present :
    bvCycle = some (.seq (bvReload.getD .skip)
      (.seq (bvCycleMultiplication.getD .skip) (bvReadoutWindow.getD .skip))) := rfl

theorem beverland_cycle_multiplication_present :
    bvCycleMultiplication = some (.call "gMultiplicationRwLoaded"
      bvCycleMulArgs MapExpr.idM) := rfl

/-- Source argument order, including the recycled zero exponent-window offset and the
per-window arithmetic record origin, is pinned rather than supplied as a circuit premise. -/
theorem beverland_cycle_multiplication_args :
    bvCycleMulArgs = [.var "wExp", .var "wMul", .var "W", .var "bits", .var "bits",
      .add (.var "bits") (.var "cm"), .var "pBase", .var "wBase", .var "outBase",
      .var "addrZone", .var "expWire", .lit 0, .var "m", .var "numWin",
      .var "numWinMul", .var "tSize", .var "ctrl",
      .add (.var "cb") (.mul (.var "m") (.var "windowRecords"))] := rfl

/-- The actual multiplication call elaborates to its existing literal-argument proof
entry point when those source expressions have the stated scalar values. -/
theorem beverland_cycle_multiplication_literals (G : Nat) (aenv : ArrEnv)
    (env : VarEnv) (vals : List Nat)
    (hv : bvCycleMulArgs.map (fun e ↦ e.eval env aenv) = vals) :
    bvCycleMultiplication.map (elabAt bvGadgets aenv (G + 1) env) =
      some (elabAt bvGadgets aenv (G + 1) env
        (.call "gMultiplicationRwLoaded" (vals.map GExpr.lit) MapExpr.idM)) := by
  rw [beverland_cycle_multiplication_present]
  dsimp only [Option.map_some]
  congr 1
  exact call_args_any bvGadgets "gMultiplicationRwLoaded" ⟨_, rfl⟩ rfl G aenv env
    bvCycleMulArgs MapExpr.idM rfl vals hv

/-- Elaboration of the actual outer readout loop preserves its already-proved command.
Only existing source elaboration and ascending-loop lowering rules are used. -/
theorem beverland_readout_window_elab_lower (dim G : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (off : Nat) :
    let eb := off + (GExpr.var "expWire").eval env aenv
    let R := (GExpr.add (.var "cb") (.var "readBase")).eval env aenv
    let j := (GExpr.mul (.var "m") (.lit 5)).eval env aenv
    let nA := (GExpr.var "nA").eval env aenv
    let ell := (GExpr.var "ehL").eval env aenv
    bvReadoutWindow.bind (fun body ↦
      (elabAt bvGadgets aenv (G + 8) env body).toBaseCom aenv dim venv off) =
      some (bvWindowCom dim eb R j nA (min 5 (nA + ell - j))) := by
  dsimp only
  rw [beverland_readout_window_present]
  dsimp only [Option.bind_some]
  rw [show G + 8 = (G + 7) + 1 by omega, elab_forRange]
  have hl (k : Nat) := beverland_readout_cell_elab_lower dim G aenv
    (("i", 0 + k) :: env) venv off
  rw [toBaseCom_unrollAsc_asc aenv venv off _ _ (fun k ↦ by
    have h := hl k
    rw [beverland_readout_cell_present] at h
    simpa only [beverland_readout_cell_present, Option.getD_some, Option.bind_some,
      nexpr_eval, Nat.zero_add, Nat.add_assoc] using h)]
  congr 2
  · funext k
    simp [nexpr_eval, Nat.add_assoc]
  · simp only [nexpr_eval, Nat.sub_zero]
    exact (min_def_lt _ _).symm

/-- All three commands are bound to the authored body at the same source elaboration
fuel. The multiplication witness is supplied by its verified arithmetic contract below. -/
theorem beverland_cycle_lower (dim G wM : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (eb nA ell m R : Nat)
    (he : (GExpr.var "expWire").eval env aenv = eb)
    (ha : (GExpr.var "nA").eval env aenv = nA)
    (hl : (GExpr.var "ehL").eval env aenv = ell)
    (hm : (GExpr.var "m").eval env aenv = m)
    (hR : (GExpr.add (.var "cb") (.var "readBase")).eval env aenv = R)
    (vals : List Nat) (hv : bvCycleMulArgs.map (fun e ↦ e.eval env aenv) = vals)
    (CM : BaseCom dim)
    (hM : (elabAt bvGadgets aenv (G + 6 * (5 + wM) + 40) env
      (.call "gMultiplicationRwLoaded" (vals.map GExpr.lit) MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some CM) :
    let n := min 5 (nA + ell - m * 5)
    bvCycle.bind (fun body ↦
      (elabAt bvGadgets aenv (G + 6 * (5 + wM) + 42) env body).toBaseCom
        aenv dim venv 0) =
      some (Com.useq (FormalRV.QParam.Ex1.hBandCom dim eb n)
        (Com.useq CM (bvWindowCom dim eb R (m * 5) nA n))) := by
  dsimp only
  rw [beverland_cycle_present]
  dsimp only [Option.bind_some]
  rw [show G + 6 * (5 + wM) + 42 = ((G + 6 * (5 + wM) + 40) + 1) + 1 by omega,
    elab_seq, elab_seq]
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · have h := beverland_reload_lower dim (G + 6 * (5 + wM) + 38) aenv env venv
      eb nA ell m he ha hl hm
    rw [beverland_reload_present] at h ⊢
    simpa only [Option.getD_some, Option.bind_some, Nat.add_assoc] using h
  · apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
    · have h := beverland_cycle_multiplication_literals
        (G + 6 * (5 + wM) + 39) aenv env vals hv
      rw [beverland_cycle_multiplication_present] at h ⊢
      simp only [Option.map_some, Option.some.injEq, Nat.add_assoc] at h
      dsimp only [Option.getD_some]
      simpa only [Nat.add_assoc, h] using hM
    · have h := beverland_readout_window_elab_lower dim
        (G + 6 * (5 + wM) + 32) aenv env venv 0
      rw [beverland_readout_window_present] at h ⊢
      simpa only [Option.getD_some, Option.bind_some, Nat.zero_add, he, ha, hl, hm, hR,
        nexpr_eval, Nat.add_assoc] using h

/-- One complete actual recycled-source iteration, on arbitrary coherent input word
pairs. The only discarded wires are this multiplication's arithmetic records. Both live
data branches and all recorded readout outcomes remain in the explicit triple sum. -/
theorem beverland_cycle_channel
    (F G dim wM W bits g L pb wb ob az eb m nWin nW tSize ctrl cb R nA ell h : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim 5 wM W bits g L pb wb ob az eb 0 m nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ k, arrAt aenv "T" k = T k)
    (htb : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ k, c.lookupArr "T" k = ((T k : Nat) : ℂ))
    (harr : ∀ k, c.lookupArr "Tbar" k = ((tb k : Nat) : ℂ))
    (layout : RMGeom dim W bits g L pb wb ob az eb 0 nW 5 wM ctrl cb)
    (hTW : ∀ p < 2, ∀ k < nW, ∀ a < 2 ^ (5 + wM),
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ p < 2, ∀ k < nW,
      UNLTable W ((5 + wM) / 2) (5 + wM - (5 + wM) / 2)
        (((2 * m + p) * nW + k) * tSize) T tb)
    (hR : cb + 2 * nW * laM (5 + wM) W ≤ R)
    (env venv : VarEnv)
    (he : (GExpr.var "expWire").eval env aenv = eb)
    (ha : (GExpr.var "nA").eval env aenv = nA)
    (hl : (GExpr.var "ehL").eval env aenv = ell)
    (hm : (GExpr.var "m").eval env aenv = m)
    (hRv : (GExpr.add (.var "cb") (.var "readBase")).eval env aenv = R)
    (hvals : bvCycleMulArgs.map (fun e ↦ e.eval env aenv) =
      [5, wM, W, bits, g, L, pb, wb, ob, az, eb, 0, m, nWin, nW, tSize, ctrl, cb])
    (hfit : R + m * 5 + min 5 (nA + ell - m * 5) ≤ dim)
    (z z' : Nat) (hz : z < 2 ^ dim) (hz' : z' < 2 ^ dim)
    (hz0 : ∀ k < 5, z.testBit (eb + k) = false)
    (hz0' : ∀ k < 5, z'.testBit (eb + k) = false)
    (hadm : mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb
      (2 * nW * laM (5 + wM) W) z = z)
    (hadm' : mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb
      (2 * nW * laM (5 + wM) W) z' = z')
    (hh : h < 2 ^ (m * 5))
    (hf : ∀ t < m * 5, z.testBit (R + t) = h.testBit t)
    (hg : ∀ t < m * 5, z'.testBit (R + t) = h.testBit t)
    (hfr : ∀ k < min 5 (nA + ell - m * 5), z.testBit (R + m * 5 + k) = false)
    (hgr : ∀ k < min 5 (nA + ell - m * 5), z'.testBit (R + m * 5 + k) = false) :
    let n := min 5 (nA + ell - m * 5)
    let span := 2 * nW * laM (5 + wM) W
    let out := fun v ↦ setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az
      (lwS 5 wM) ctrl eb m nW tSize 5 wM v) cb (cb + span - cb) 0
    let f := fun x ↦ (out (setRegN z eb n x)).testBit
    let f' := fun y ↦ (out (setRegN z' eb n y)).testBit
    ∃ C : BaseCom dim,
      bvCycle.bind (fun body ↦
        (elabAt bvGadgets aenv (G + 6 * (5 + wM) + 42) env body).toBaseCom
          aenv dim venv 0) = some C ∧
      forgetRest dim (restWires dim (gapWires dim cb (cb + span)))
        (c_eval C (word dim z * (word dim z')ᴴ)) =
        ∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
          (hadS n * star (hadS n)) • ∑ p ∈ Finset.range (2 ^ n),
            bvWindowWeight eb (m * 5) nA h (f x) (f' y) n p •
              outerOf dim (bvWindowLabel eb R (m * 5) n p (f x))
                (bvWindowLabel eb R (m * 5) n p (f' y)) := by
  dsimp only
  let n := min 5 (nA + ell - m * 5)
  let span := 2 * nW * laM (5 + wM) W
  let rs := restWires dim (gapWires dim cb (cb + span))
  let inp := mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb span
  let out := fun v ↦ setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az
    (lwS 5 wM) ctrl eb m nW tSize 5 wM v) cb (cb + span - cb) 0
  have hn : n ≤ 5 := Nat.min_le_left _ _
  have hq : eb + 5 ≤ dim := by
    have hec := layout.hec
    have hcc := layout.hcc
    have hcbd := layout.hcbd
    omega
  have hsep : eb + 5 ≤ R := by
    have hec := layout.hec
    have hcc := layout.hcc
    omega
  have hrs : ∀ w ∈ rs, w < dim := gapRest_lt layout.hcbd
  have hgap : ∀ w ∈ rs, eb + n ≤ w ∧ w < R := by
    intro w hw
    have hb := (mem_gapRest layout.hcbd w).mp hw
    have := layout.hec
    have := layout.hcc
    omega
  have hout (v : Nat) : ∀ w ∈ rs, (out v).testBit w = false := by
    intro w hw
    have hb := (mem_gapRest layout.hcbd w).mp hw
    dsimp only [out]
    rw [testBit_setRegN_in hb.1 (by omega), Nat.zero_testBit]
  have hrec (v x r : Nat) :
      (out (setRegN v eb n x)).testBit (R + r) = v.testBit (R + r) := by
    have ht := (beverland_multiplication_word_readout layout T m tSize R
      (setRegN v eb n x) r hR).2
    simp only [Nat.zero_mul, Nat.add_zero] at ht
    change (out (setRegN v eb n x)).testBit (R + r) = _ at ht
    rw [ht, testBit_setRegN_out (by omega)]
  obtain ⟨CM, hML, hMA⟩ := beverland_multiplication_action F G dim 5 wM W bits g L
    pb wb ob az eb 0 m nWin nW tSize ctrl cb T tb c hc aenv hT htb harrT harr
    layout hTW hTab env venv
  simp only [Nat.zero_mul, Nat.add_zero] at hMA
  change MargAction CM inp rs out at hMA
  refine ⟨Com.useq (FormalRV.QParam.Ex1.hBandCom dim eb n)
    (Com.useq CM (bvWindowCom dim eb R (m * 5) nA n)), ?_, ?_⟩
  · exact beverland_cycle_lower dim G wM aenv env venv eb nA ell m R he ha hl hm hRv
      _ hvals CM hML
  · have hp := had_pairAction dim eb n (by omega) z z' hz hz'
    dsimp only at hp
    have hclear : setRegN z eb n 0 = z := setRegN_zero_self (fun k hk ↦ hz0 k (by omega))
    have hclear' : setRegN z' eb n 0 = z' :=
      setRegN_zero_self (fun k hk ↦ hz0' k (by omega))
    rw [hclear, hclear'] at hp
    have hmid :
        forgetRest dim rs (c_eval CM
          ((hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z eb n x)) *
            (hadS n • ∑ y ∈ Finset.range (2 ^ n), word dim (setRegN z' eb n y))ᴴ)) =
          (hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (out (setRegN z eb n x))) *
            (hadS n • ∑ y ∈ Finset.range (2 ^ n), word dim (out (setRegN z' eb n y)))ᴴ := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_smul,
        c_eval_finset_sum, c_eval_smul, forgetRest_sum', forgetRest_smul]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      have hadx := beverland_reload_admission layout nA ell m z x hadm
      have hady := beverland_reload_admission layout nA ell m z' y hadm'
      have ht := hMA (setRegN z eb n x) (setRegN z' eb n y)
        (setRegN_lt hz (by omega)) (setRegN_lt hz' (by omega))
      change inp (setRegN z eb n x) = setRegN z eb n x at hadx
      change inp (setRegN z' eb n y) = setRegN z' eb n y at hady
      rw [hadx, hady, forgetRest_word_pair_clean dim rs hrs (hout _) (hout _)] at ht
      exact ht
    rw [c_eval_useq, c_eval_useq,
      beverland_window_forget_arithmetic dim eb R (m * 5) nA n rs hgap, hp, hmid]
    conv_lhs =>
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_smul,
        c_eval_finset_sum, c_eval_smul, word_outer]
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [mul_comm (star (hadS n)) (hadS n)]
    congr 1
    exact beverland_window_channel dim eb R m nA h hsep hq hh _ _
      (fun t ht ↦ (hrec z x t).trans (hf t ht))
      (fun t ht ↦ (hrec z' y t).trans (hg t ht)) n hn hfit
      (fun k hk ↦ by simpa only [Nat.add_assoc] using
        (hrec z x (m * 5 + k)).trans (by simpa only [Nat.add_assoc] using hfr k hk))
      (fun k hk ↦ by simpa only [Nat.add_assoc] using
        (hrec z' y (m * 5 + k)).trans (by simpa only [Nat.add_assoc] using hgr k hk))

#verify_clean beverland_cycle_present
#verify_clean beverland_cycle_multiplication_present
#verify_clean beverland_cycle_multiplication_args
#verify_clean beverland_cycle_multiplication_literals
#verify_clean beverland_readout_window_elab_lower
#verify_clean beverland_cycle_lower
#verify_clean beverland_cycle_channel

end FormalRV.Audit.Beverland2022.Semantic
