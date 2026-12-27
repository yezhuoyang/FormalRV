import FormalRV.Descent.Passes.CczLeaf.AndAlloc
import FormalRV.Descent.Passes.CczLeaf.CcxChannel
import FormalRV.Descent.Passes.CczLeaf.Sound
import FormalRV.QParamPPM.CczTeleport.And.AndJunk

/-!
# The S-AND template at one parameter point: its channel

`andPlaced` is `CczTeleport.andCom` at the wires of a placement: the command the template's text
allocates to (`and_placed_allocated`).  An allocated `CNOT` block is `CNOT` then the junk `czJ`
of its three gadgets (`cnot_layout`), so the placed wires, blocks and frames meet the hypotheses
of the cell's channel theorems (`and_placed_hyps`).  On every input clean on the parity wire and
the template's 36 records:

* `and_lowering_clean`: on a target that is `|0⟩`, `CCX` on the operands, then junk;
* `and_lowering_observable`: against observables trivial from `D` on, the measured reset of the
  target, then `CCX`;
* `and_placed_supp`: a clean wire outside the template stays clean.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.FrameDictionary (frameCom)
open FormalRV.QParamPPM.CczTeleport
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool)
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

section

variable (cfg : Placement) (ae : ArrEnv) (dim : Nat) (env : VarEnv)

local notation "aB" => cfg.ancBase.eval env ae
local notation "mB" => cfg.mBase.eval env ae
local notation "MA" => cfg.measAnc.eval env ae
local notation "dO" => cfg.dataOff.eval env ae

/-- **An allocated `CNOT` block is `CNOT` from `u` into `v`, then its three gadgets' junk**, on
inputs clean on the parity wire and its nine records. -/
theorem cnot_layout (s : ACursor) (site m : Nat → GExpr) (u v : GExpr) (n S : Nat)
    (hn : s.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (hu : dO + u.eval env ae < aB) (hv : dO + v.eval env ae < aB)
    (huv : u.eval env ae ≠ v.eval env ae) (hA : aB + S + 3 ≤ mB) (hR : mB + n + 9 ≤ MA)
    (hM : MA < dim) (σ : DensityMat dim) (hσ : CleanOn dim (MA :: czRecs (mB + n)) σ) :
    c_eval (cnotCom cfg ae dim env s site m u v) σ =
      czJ dim (aB + S) (mB + n) (conjBy (cnotP (dO + u.eval env ae) (dO + v.eval env ae)) σ) := by
  have cH : ∀ w, w ≠ dO + v.eval env ae → CommutesAt (hP dim (dO + v.eval env ae)) w :=
    fun w h ↦ pad_commutesAt (Ne.symm h) _
  have hσ' : CleanOn dim (MA :: czRecs (mB + n)) (conjBy (hP dim (dO + v.eval env ae)) σ) :=
    fun w hw ↦ suppAt_conjBy _ ((cH w (by
      simp only [czRecs, List.mem_cons, List.not_mem_nil, or_false] at hw; omega)).proj false)
      (hσ w hw)
  have hJ : LocalJ (dim := dim) (czTouched (aB + S) (mB + n)) (czJ dim (aB + S) (mB + n)) :=
    localJ_czJ dim _ _
  rw [hrel_cnot cfg ae dim env s site m u v n S hn hs hu hv huv (by omega) hR hM σ,
    czBlock2_layout cfg ae dim env u v n S hu hv huv hA hR hM _ hσ',
    hJ.conj (fun w hw ↦ cH w (by
      simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      omega)), ← conjBy_mul, ← conjBy_mul, cnotP, Matrix.mul_assoc]

variable (st : ACursor) (m site : Nat → GExpr) (a b t : GExpr)

/-- The S-AND template's command at the wires of a placement: `andCom` with the six reset
records `mB + n …`, the twelve records `mB + n + 6 …`, the allocated `CNOT` blocks and frames. -/
noncomputable def andPlaced (n : Nat) (W : Fin 9 → Fin dim) : BaseCom dim :=
  andCom W (fun i ↦ mB + (n + i)) MA (fun j ↦ mB + (n + (6 + j)))
    (zFrame cfg ae dim env a) (zFrame cfg ae dim env b) (zFrame cfg ae dim env t)
    (xFrame cfg ae dim env t)
    (cnotCom cfg ae dim env (andCk cfg st m 12) (fun i ↦ site (6 + i)) (fun i ↦ m (12 + i)) b t)
    (cnotCom cfg ae dim env (andB1 cfg st m) (fun i ↦ site (9 + i)) (fun i ↦ m (18 + i)) a t)

theorem andCk12_base (n : Nat) (hn : st.base.eval env ae = n) :
    (andCk cfg st m 12).base.eval env ae = n + 18 := by
  simp [andCk, afterMeas, afterCcz, GenericRotationAllocation.afterPrep,
    FormalRV.Symbolic.NExpr.eval, hn, Nat.add_assoc]

theorem andB1_base (n : Nat) (hn : st.base.eval env ae = n) :
    (andB1 cfg st m).base.eval env ae = n + 27 := by
  have h := czAfter_base cfg ae env _ (fun i ↦ m (12 + i)) _ (andCk12_base cfg ae env st m n hn)
  rw [andB1]; omega

theorem andAfter_base (n : Nat) (hn : st.base.eval env ae = n) :
    (andAfter cfg st m).base.eval env ae = n + 36 := by
  have h := czAfter_base cfg ae env _ (fun i ↦ m (18 + i)) _ (andB1_base cfg ae env st m n hn)
  rw [andAfter]; omega

/-- The template's text allocates to `andPlaced`. -/
theorem and_placed_allocated (hm : Function.Injective m) (n S : Nat)
    (hn : st.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i) (W : Fin 9 → Fin dim)
    (h0 : dO + a.eval env ae = W 0) (h1 : dO + b.eval env ae = W 1)
    (h2 : dO + t.eval env ae = W 2)
    (h3 : aB + S = W 3) (h4 : aB + (S + 1) = W 4) (h5 : aB + (S + 2) = W 5)
    (h6 : aB + (S + 3) = W 6) (h7 : aB + (S + 4) = W 7) (h8 : aB + (S + 5) = W 8) :
    AllocatedAs cfg st (andAfter cfg st m) ae dim env
      (QParamPPMAST.seqAll (andList site m a b t))
      (andPlaced cfg ae dim env st m site a b t n W) :=
  and_allocated cfg st ae dim env m site a b t hm n S hn hs W h0 h1 h2 h3 h4 h5 h6 h7 h8

/-- The wires a placed template needs clean lie in its pool. -/
theorem andPool_sub_pool (n : Nat) :
    ∀ w ∈ andPool (fun i : Fin 6 ↦ mB + (n + i)) MA (fun j : Fin 12 ↦ mB + (n + (6 + j))) ++
        (czRecs (mB + (n + 18)) ++ czRecs (mB + (n + 27))),
      w ∈ pool MA (mB + n) (mB + n + 36) := by
  intro w hw
  rw [mem_pool]
  simp only [andPool, czRecs, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil,
    or_false] at hw
  rcases hw with (⟨i, rfl⟩ | rfl | ⟨j, rfl⟩) | hw | hw
  · have := i.isLt; omega
  · exact Or.inl rfl
  · have := j.isLt; omega
  · omega
  · omega

set_option maxHeartbeats 800000 in
/-- **The placed wires, blocks and frames meet the cell's hypotheses.** -/
theorem and_placed_hyps (n S : Nat) (hn : st.base.eval env ae = n)
    (hs : ∀ i, (site i).eval env ae = S + i) (W : Fin 9 → Fin dim)
    (h0 : dO + a.eval env ae = W 0) (h1 : dO + b.eval env ae = W 1)
    (h2 : dO + t.eval env ae = W 2)
    (h3 : aB + S = W 3) (h4 : aB + (S + 1) = W 4) (h5 : aB + (S + 2) = W 5)
    (h6 : aB + (S + 3) = W 6) (h7 : aB + (S + 4) = W 7) (h8 : aB + (S + 5) = W 8)
    (hda : (W 0 : Nat) < aB) (hdb : (W 1 : Nat) < aB) (hdt : (W 2 : Nat) < aB)
    (hab : (W 0 : Nat) ≠ W 1) (hat : (W 0 : Nat) ≠ W 2) (hbt : (W 1 : Nat) ≠ W 2)
    (hA : aB + S + 12 ≤ mB) (hR : mB + n + 36 ≤ MA) (hM : MA < dim) :
    AndWires dim W (fun i ↦ mB + (n + i)) MA (fun j ↦ mB + (n + (6 + j))) ∧
      AndBlocks W (fun i ↦ mB + (n + i)) MA (fun j ↦ mB + (n + (6 + j)))
        (cnotCom cfg ae dim env (andCk cfg st m 12) (fun i ↦ site (6 + i))
          (fun i ↦ m (12 + i)) b t)
        (cnotCom cfg ae dim env (andB1 cfg st m) (fun i ↦ site (9 + i))
          (fun i ↦ m (18 + i)) a t)
        (czJ dim (aB + (S + 6)) (mB + (n + 18))) (czJ dim (aB + (S + 9)) (mB + (n + 27)))
        (czRecs (mB + (n + 18))) (czRecs (mB + (n + 27)))
        (czTouched (aB + (S + 6)) (mB + (n + 18))) (czTouched (aB + (S + 9)) (mB + (n + 27))) ∧
      AndFrames W (zFrame cfg ae dim env a) (zFrame cfg ae dim env b) (zFrame cfg ae dim env t)
        (xFrame cfg ae dim env t) := by
  have key : ∀ k : Fin 9, (W k : Nat) = if k.val = 0 then (W 0 : Nat) else if k.val = 1 then
      (W 1 : Nat) else if k.val = 2 then (W 2 : Nat) else aB + (S + (k.val - 3)) := by
    intro k
    fin_cases k <;> simp <;> omega
  have Wlt : ∀ k : Fin 9, (W k : Nat) < aB + S + 6 := by
    intro k
    have h := key k
    have := k.isLt
    split_ifs at h <;> omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hM, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, localJ_czJ dim _ _,
    localJ_czJ dim _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j h
    have hi := key i
    have hj := key j
    have e := congrArg Fin.val h
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    split_ifs at hi hj <;> omega
  · intro i j h
    exact Fin.ext (by have h' : mB + (n + (i : Nat)) = mB + (n + (j : Nat)) := h; omega)
  · intro i j h
    exact Fin.ext (by have h' : mB + (n + (6 + (i : Nat))) = mB + (n + (6 + (j : Nat))) := h; omega)
  · intro i; have := i.isLt; omega
  · intro j; have := j.isLt; omega
  · intro i k; have := Wlt k; omega
  · intro j k; have := Wlt k; omega
  · intro k; have := Wlt k; omega
  · intro i j; have := i.isLt; omega
  · intro i; have := i.isLt; omega
  · intro j; have := j.isLt; omega
  · intro σ hσ
    have h := cnot_layout cfg ae dim env (andCk cfg st m 12) (fun i ↦ site (6 + i))
      (fun i ↦ m (12 + i)) b t (n + 18) (S + 6) (andCk12_base cfg ae env st m n hn)
      (fun i ↦ by rw [hs]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) hM σ
      (by simpa only [Nat.add_assoc] using! hσ)
    rw [h, h1, h2]
  · intro σ hσ
    have h := cnot_layout cfg ae dim env (andB1 cfg st m) (fun i ↦ site (9 + i))
      (fun i ↦ m (18 + i)) a t (n + 27) (S + 9) (andB1_base cfg ae env st m n hn)
      (fun i ↦ by rw [hs]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) hM σ
      (by simpa only [Nat.add_assoc] using! hσ)
    rw [h, h0, h2]
  · intro w hw
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro w hw k
    have := Wlt k
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro w hw i
    have := i.isLt
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro w hw j
    have := j.isLt
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro w hw k
    have := Wlt k
    simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro w hw j
    have := j.isLt
    simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro w hw
    simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro w hw h
    simp only [czRecs, czTouched, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw h
    omega
  · intro σ; rw [zFrame_pad, h0]
  · intro σ; rw [zFrame_pad, h1]
  · intro σ; rw [zFrame_pad, h2]
  · intro σ; rw [xFrame_pad, h2]

/-! ## The lowering on the template's pool -/

/-- **The placed S-AND template on a clean target is `CCX` on its operands, then junk**, on
every input clean on the parity wire and the template's 36 records whose target is `|0⟩`. -/
theorem and_lowering_clean (n S : Nat) (hn : st.base.eval env ae = n)
    (hs : ∀ i, (site i).eval env ae = S + i) (W : Fin 9 → Fin dim)
    (h0 : dO + a.eval env ae = W 0) (h1 : dO + b.eval env ae = W 1)
    (h2 : dO + t.eval env ae = W 2)
    (h3 : aB + S = W 3) (h4 : aB + (S + 1) = W 4) (h5 : aB + (S + 2) = W 5)
    (h6 : aB + (S + 3) = W 6) (h7 : aB + (S + 4) = W 7) (h8 : aB + (S + 5) = W 8)
    (hda : (W 0 : Nat) < aB) (hdb : (W 1 : Nat) < aB) (hdt : (W 2 : Nat) < aB)
    (hab : (W 0 : Nat) ≠ W 1) (hat : (W 0 : Nat) ≠ W 2) (hbt : (W 1 : Nat) ≠ W 2)
    (hA : aB + S + 12 ≤ mB) (hR : mB + n + 36 ≤ MA) (hM : MA < dim)
    (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool MA (mB + n) (mB + n + 36)) ρ) (hρt : SuppAt dim (W 2) false ρ) :
    c_eval (andPlaced cfg ae dim env st m site a b t n W) ρ =
      andJunkA W (fun i ↦ mB + (n + i)) (fun j ↦ mB + (n + (6 + j)))
        (czJ dim (aB + (S + 6)) (mB + (n + 18))) (czJ dim (aB + (S + 9)) (mB + (n + 27)))
        (conjBy (ccxP (W 0) (W 1) (W 2)) ρ) := by
  obtain ⟨hw, hb, hf⟩ := and_placed_hyps cfg ae dim env st m site a b t n S hn hs W h0 h1 h2 h3
    h4 h5 h6 h7 h8 hda hdb hdt hab hat hbt hA hR hM
  exact and_channel_clean W _ MA _ _ _ _ _ _ _ hw hb hf ρ
    (cleanOn_mono (andPool_sub_pool cfg ae env n) hρ) hρt

/-- **The placed S-AND template against data observables**: the measured reset of the target,
then `CCX`, for every input clean on the parity wire and the template's 36 records and every
observable trivial from `D ≤ aB` on. -/
theorem and_lowering_observable (n S : Nat) (hn : st.base.eval env ae = n)
    (hs : ∀ i, (site i).eval env ae = S + i) (W : Fin 9 → Fin dim)
    (h0 : dO + a.eval env ae = W 0) (h1 : dO + b.eval env ae = W 1)
    (h2 : dO + t.eval env ae = W 2)
    (h3 : aB + S = W 3) (h4 : aB + (S + 1) = W 4) (h5 : aB + (S + 2) = W 5)
    (h6 : aB + (S + 3) = W 6) (h7 : aB + (S + 4) = W 7) (h8 : aB + (S + 5) = W 8)
    (hda : (W 0 : Nat) < aB) (hdb : (W 1 : Nat) < aB) (hdt : (W 2 : Nat) < aB)
    (hab : (W 0 : Nat) ≠ W 1) (hat : (W 0 : Nat) ≠ W 2) (hbt : (W 1 : Nat) ≠ W 2)
    (hA : aB + S + 12 ≤ mB) (hR : mB + n + 36 ≤ MA) (hM : MA < dim)
    (D : Nat) (hD : D ≤ aB) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool MA (mB + n) (mB + n + 36)) ρ)
    (O : Square dim) (hO : ∀ w, D ≤ w → CommutesAt O w) :
    (O * c_eval (andPlaced cfg ae dim env st m site a b t n W) ρ).trace =
      (O * conjBy (ccxP (W 0) (W 1) (W 2)) (c_eval (resetAt dim (W 2)) ρ)).trace := by
  obtain ⟨hw, hb, hf⟩ := and_placed_hyps cfg ae dim env st m site a b t n S hn hs W h0 h1 h2 h3
    h4 h5 h6 h7 h8 hda hdb hdt hab hat hbt hA hR hM
  have ha : AndAbove D W (fun i ↦ mB + (n + i)) (fun j ↦ mB + (n + (6 + j))) := by
    refine ⟨fun k k0 k1 k2 ↦ ?_, fun i ↦ by omega, fun j ↦ by omega⟩
    fin_cases k <;> simp at k0 k1 k2 ⊢ <;> omega
  exact and_observable W _ MA _ _ _ _ _ _ _ hw hb hf ha
    (invis_czJ (by omega) (by omega) (by omega) (by omega))
    (invis_czJ (by omega) (by omega) (by omega) (by omega)) ρ
    (cleanOn_mono (andPool_sub_pool cfg ae env n) hρ) O hO

/-- **A clean wire outside the placed template stays clean**: the parity wire, and every wire
from the end of the template's records on. -/
theorem and_placed_supp (n S : Nat) (hn : st.base.eval env ae = n)
    (hs : ∀ i, (site i).eval env ae = S + i) (W : Fin 9 → Fin dim)
    (h0 : dO + a.eval env ae = W 0) (h1 : dO + b.eval env ae = W 1)
    (h2 : dO + t.eval env ae = W 2)
    (h3 : aB + S = W 3) (h4 : aB + (S + 1) = W 4) (h5 : aB + (S + 2) = W 5)
    (h6 : aB + (S + 3) = W 6) (h7 : aB + (S + 4) = W 7) (h8 : aB + (S + 5) = W 8)
    (hda : (W 0 : Nat) < aB) (hdb : (W 1 : Nat) < aB) (hdt : (W 2 : Nat) < aB)
    (hab : (W 0 : Nat) ≠ W 1) (hat : (W 0 : Nat) ≠ W 2) (hbt : (W 1 : Nat) ≠ W 2)
    (hA : aB + S + 12 ≤ mB) (hR : mB + n + 36 ≤ MA) (hM : MA < dim)
    (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool MA (mB + n) (mB + n + 36)) ρ) {w : Nat} (hwlt : w < dim)
    (hw : w = MA ∨ mB + n + 36 ≤ w) (hσ : SuppAt dim w false ρ) :
    SuppAt dim w false (c_eval (andPlaced cfg ae dim env st m site a b t n W) ρ) := by
  obtain ⟨hws, hb, hf⟩ := and_placed_hyps cfg ae dim env st m site a b t n S hn hs W h0 h1 h2 h3
    h4 h5 h6 h7 h8 hda hdb hdt hab hat hbt hA hR hM
  have Wlt : ∀ k : Fin 9, (W k : Nat) < mB := by
    intro k
    fin_cases k <;> simp <;> omega
  refine and_command_supp W _ MA _ _ _ _ _ _ _ hws hb hf ρ
    (cleanOn_mono (andPool_sub_pool cfg ae env n) hρ) hwlt (fun k ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
    (fun h ↦ ?_) (fun h ↦ ?_) hσ
  · have := Wlt k; omega
  · have := i.isLt; omega
  · have := j.isLt; omega
  · simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega

end

#verify_clean and_placed_allocated
#verify_clean and_placed_hyps
#verify_clean and_lowering_clean
#verify_clean and_lowering_observable
#verify_clean and_placed_supp

end FormalRV.Descent.Passes
