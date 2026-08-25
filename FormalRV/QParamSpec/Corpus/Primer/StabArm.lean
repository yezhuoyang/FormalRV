/-
  agentGEN — **`gadgetPaper` CLOSED AT GENERIC `n`**, and the corrected `| none =>` arm
  (`specTripleStabilises`) landed as the tree can take it.

  ## WHAT IS PROVED (100 `#print axioms` lines, §L, all ⊆ {propext, Classical.choice, Quot.sound})

  §A–§D  the CX cascade and the Rz cascade at generic `n`, as matrices and as `BaseCom`s,
         with their basis action (`cxU_basis`, `rzU_basis`) and the pure-state bridge.
  §F     SEVEN operator identities, each read off `matrix_eq_of_f_to_vec_action` — so no
         commutation lemma, no partial-trace theory, no n-fold conjugation bookkeeping.
  §H     `gp_runN` — ★ THE ROW'S CIRCUIT HALF, ∀ n d a cb dim:
             c_eval (gpChanN dim d a n cb) (v vᴴ) = ½•(v vᴴ) + X_cb·(½•(v vᴴ))·X_cb
         on every `v` whose ancilla and record wires read |0⟩.
  §I     `specTripleStabilises` — the corrected column, the bridge
         `specTripleStabilises_of_specTriple`, the general blindness rule `forgetRest_blind_mem`
         (the record wire ANYWHERE in the rest-set, not just at its head), the two-branch driver,
         and BOTH controls (it changes something; it still refuses something).
  §I-c   the MEASURED blast radius: the two `none`-arm Rail drivers, corrected, each by ONE
         post-composition with the bridge and NO re-proof.
  §J     `gadgetPaper_stab_correct` — ★ THE ROW, at generic `n`, `d`, `a`, `cb`, `dim`, through the
         PARSE (`gadgetPaperReq`, `qparmspec_def`) and against the channel `gp_lower_pin1`/`pin2`
         pin to the corpus lowering by `rfl`.
  §K     `gp_strict_arm_is_false` — ⚠⚠ THE NEGATIVE CONTROL, now a THEOREM and not a numerical
         measurement: `specTriple`'s CURRENT `| none =>` line is FALSE of this channel on every
         non-zero input, at every `n`.  So the corrected arm is the only arm the block can meet.

  ## THE TREE EDIT THIS AUTHORISES  (decision: CHANGE THE ARM — option (a))

  1. `FormalRV/QParamSpec/QParamMeaning.lean` — paste §I (`resetAt` … `satisfiesKetStab`,
     `satisfiesKetStab_eq_full`) into §1c beside `ketProj`, then change `specTriple`'s last arm to
         | none   => satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)
     and delete the dangling "`see specTripleStabilises below`" pointer at line 731 — it now
     points at a real declaration.  Keep the old definition as `specTripleStrict` plus the bridge
     `specTripleStabilises_of_specTriple` if a strict statement is ever wanted.
  2. `FormalRV/QParamSpec/Corpus/Rail.lean` — EXACTLY TWO proofs need a line:
     `specTriple_of_phase_eigen` (:2525) and `specTriple_of_conjugation` (:2562), each finishing
     with `exact congrArg _ …` instead of the bare equality (see §I-c for both, compiled).
     `specTriple_of_state_map` (:2582), `specTriple_of_phase_eigen_com` (:2598) and
     `specTriple_of_hband` (:2892) are corollaries of the second and need NOTHING.
  3. Nothing else.  Every other `specTriple` producer in the tree is on the WRITER arm
     (`specTriple_of_basis_relabel` :221, `specTriple_of_range_row` :1359,
     `specTriple_of_gate_transplant` :2048, MeasAdder's `_basis_support`/`_writer_support`/
     `_basis_mixture`, and the inline rows Primer probe/qubitSwap/MAJ/mz, DJ:323, Shor:383 shMAJ);
     `PPM/Proofs/TransportDriver.specTriple_of_agree_on_assumes` is arm-agnostic by construction.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Primer.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpec.StabArm

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix
open FormalRV.Shor.Program.GateLang (Circ)

/-! ## §A THE PARITY OF THE DATA BAND -/

/-- `⊕_{i<m} f (d+i)` — the parity the CX cascade computes into the ancilla. -/
def parAt (d : Nat) : Nat → (Nat → Bool) → Bool
  | 0,     _ => false
  | m + 1, f => xor (parAt d m f) (f (d + m))

/-- ★ the parity only reads `[d, d+m)`, so a flip anywhere else is invisible. -/
theorem parAt_update_of_ne (d w : Nat) :
    ∀ (m : Nat) (f : Nat → Bool) (b : Bool), (∀ i, i < m → d + i ≠ w) →
      parAt d m (update f w b) = parAt d m f
  | 0,     _, _, _ => rfl
  | m + 1, f, b, h => by
      have hne : d + m ≠ w := h m (by omega)
      show xor (parAt d m (update f w b)) ((update f w b) (d + m)) = _
      rw [parAt_update_of_ne d w m f b (fun i hi => h i (by omega))]
      rw [update_neq _ _ _ _ hne]
      rfl

/-! ## §B THE TWO CASCADES, AS MATRICES -/

noncomputable def cxU (dim d a : Nat) (n : Nat) : Square dim :=
  (List.range n).foldl (fun acc i => uc_eval (BaseUCom.CNOT (d + i) a) * acc) 1

noncomputable def rzU (dim d : Nat) (n : Nat) : Square dim :=
  (List.range n).foldl
    (fun acc i => uc_eval (BaseUCom.Rz (-(Real.pi / (2:ℝ) ^ (0:Nat))) (d + i)) * acc) 1

theorem cxU_zero (dim d a : Nat) : cxU dim d a 0 = 1 := rfl

theorem cxU_succ (dim d a n : Nat) :
    cxU dim d a (n + 1) = uc_eval (BaseUCom.CNOT (d + n) a) * cxU dim d a n := by
  simp only [cxU, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rzU_zero (dim d : Nat) : rzU dim d 0 = 1 := rfl

theorem rzU_succ (dim d n : Nat) :
    rzU dim d (n + 1)
      = uc_eval (BaseUCom.Rz (-(Real.pi / (2:ℝ) ^ (0:Nat))) (d + n)) * rzU dim d n := by
  simp only [rzU, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## §C THEIR BASIS ACTION -/

/-- ★★★★★ **THE CX CASCADE WRITES THE DATA BAND'S PARITY ONTO THE ANCILLA.** -/
theorem cxU_basis (dim d a : Nat) (ha : a < dim) :
    ∀ (n : Nat) (f : Nat → Bool), (∀ i, i < n → d + i ≠ a) → (∀ i, i < n → d + i < dim) →
      cxU dim d a n * f_to_vec dim f = f_to_vec dim (update f a (xor (f a) (parAt d n f)))
  | 0,     f, _, _ => by
      rw [cxU_zero, Matrix.one_mul]
      show _ = f_to_vec dim (update f a (xor (f a) false))
      rw [Bool.xor_false, update_self]
  | n + 1, f, hne, hlt => by
      rw [cxU_succ, Matrix.mul_assoc,
        cxU_basis dim d a ha n f (fun i hi => hne i (by omega)) (fun i hi => hlt i (by omega))]
      rw [f_to_vec_CNOT_proved dim (d + n) a _ (hlt n (by omega)) ha (hne n (by omega))]
      congr 1
      rw [update_eq, update_neq _ _ _ _ (hne n (by omega)), update_idem]
      show update f a (xor (xor (f a) (parAt d n f)) (f (d + n)))
          = update f a (xor (f a) (parAt d (n + 1) f))
      rw [show parAt d (n + 1) f = xor (parAt d n f) (f (d + n)) from rfl, Bool.xor_assoc]

/-- `exp(-π ι) = -1` — the value `Rz(q, 0)` puts on a `|1⟩` data wire. -/
theorem exp_neg_pi : Complex.exp (((-(Real.pi / (2:ℝ) ^ (0:Nat)) : ℝ) : ℂ) * Complex.I)
    = (-1 : ℂ) := by
  have h : ((-(Real.pi / (2:ℝ) ^ (0:Nat)) : ℝ) : ℂ) * Complex.I
      = -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- ★★★★★ **THE Rz CASCADE IS THE PARITY SIGN.**  ⚠ `Rz(d+i, 0)` is `Z`, NOT the identity. -/
theorem rzU_basis (dim d : Nat) :
    ∀ (n : Nat) (f : Nat → Bool), (∀ i, i < n → d + i < dim) →
      rzU dim d n * f_to_vec dim f = (if parAt d n f then (-1 : ℂ) else 1) • f_to_vec dim f
  | 0,     f, _ => by rw [rzU_zero, Matrix.one_mul]; simp [parAt]
  | n + 1, f, hlt => by
      rw [rzU_succ, Matrix.mul_assoc, rzU_basis dim d n f (fun i hi => hlt i (by omega)),
        Matrix.mul_smul, f_to_vec_Rz_uc_eval dim (d + n) (hlt n (by omega)), exp_neg_pi,
        smul_smul]
      show ((if parAt d n f then (-1 : ℂ) else 1) * _) • _
          = (if xor (parAt d n f) (f (d + n)) then (-1 : ℂ) else 1) • _
      cases hp : parAt d n f <;> cases hq : f (d + n) <;> norm_num

/-! ## §D THE CASCADES AS COMMANDS, AND THE BRIDGE -/

noncomputable def cxCom (dim d a : Nat) (n : Nat) : BaseCom dim :=
  (List.range n).foldl
    (fun acc i => Com.useq acc (Com.embedU (BaseUCom.CNOT (d + i) a))) Com.cskip

noncomputable def rzCom (dim d : Nat) (n : Nat) : BaseCom dim :=
  (List.range n).foldl
    (fun acc i => Com.useq acc
      (Com.embedU (BaseUCom.Rz (-(Real.pi / (2:ℝ) ^ (0:Nat))) (d + i)))) Com.cskip

theorem cxCom_succ (dim d a n : Nat) :
    cxCom dim d a (n + 1)
      = Com.useq (cxCom dim d a n) (Com.embedU (BaseUCom.CNOT (d + n) a)) := by
  simp only [cxCom, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rzCom_succ (dim d n : Nat) :
    rzCom dim d (n + 1)
      = Com.useq (rzCom dim d n)
          (Com.embedU (BaseUCom.Rz (-(Real.pi / (2:ℝ) ^ (0:Nat))) (d + n))) := by
  simp only [rzCom, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem cxCom_pure (dim d a : Nat) :
    ∀ (n : Nat) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      c_eval (cxCom dim d a n) (x * xᴴ) = (cxU dim d a n * x) * (cxU dim d a n * x)ᴴ
  | 0,     x => by rw [cxU_zero, Matrix.one_mul]; rfl
  | n + 1, x => by
      rw [cxCom_succ, FormalRV.Framework.BaseCom.c_eval_useq, cxCom_pure dim d a n x,
        c_eval_embedU_pure, cxU_succ]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem rzCom_pure (dim d : Nat) :
    ∀ (n : Nat) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      c_eval (rzCom dim d n) (x * xᴴ) = (rzU dim d n * x) * (rzU dim d n * x)ᴴ
  | 0,     x => by rw [rzU_zero, Matrix.one_mul]; rfl
  | n + 1, x => by
      rw [rzCom_succ, FormalRV.Framework.BaseCom.c_eval_useq, rzCom_pure dim d n x,
        c_eval_embedU_pure, rzU_succ]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]


/-! ## §E THE SCALAR -/

/-- `√2/2`, EXACTLY as `f_to_vec_H_uc_eval` produces it. -/
noncomputable def h2 : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem sqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem h2_sq : h2 * h2 = (2 : ℂ)⁻¹ := by
  show ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = _
  field_simp
  rw [pow_two, sqrt2_sq]

theorem h2_def : h2 = (Real.sqrt 2 : ℂ) / 2 := rfl

theorem h2_star : (starRingEnd ℂ) h2 = h2 := by
  show (starRingEnd ℂ) ((Real.sqrt 2 : ℂ) / 2) = _
  rw [map_div₀, Complex.conj_ofReal, map_ofNat]
  rfl

/-! ## §F ★★★★★★ THE SEVEN OPERATOR IDENTITIES, EACH READ OFF THE BASIS ACTION

⚠ Every one is an equality of `2^dim × 2^dim` matrices proved by `matrix_eq_of_f_to_vec_action` —
so no commutation lemma, no partial-trace theory, and no `n`-fold conjugation bookkeeping. -/

section Ops
variable (dim d a n cb : Nat)

/-- ★★★★★★ **THE `|0⟩` BRANCH OF THE ANCILLA MEASUREMENT CARRIES THE INPUT BACK, SCALED BY `√2/2`.**
    `P₀ · H_a · CX-cascade · P₀ = (√2/2) · P₀`. -/
theorem O1 (ha : a < dim) (hne : ∀ i, i < n → d + i ≠ a) (hlt : ∀ i, i < n → d + i < dim) :
    BaseUCom.proj a dim false
        * (uc_eval (BaseUCom.H a) * (cxU dim d a n * BaseUCom.proj a dim false))
      = h2 • BaseUCom.proj a dim false := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim a ha f]
  cases hfa : f a with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [cxU_basis dim d a ha n f hne hlt, hfa, Bool.false_xor,
        f_to_vec_H_uc_eval dim a ha, update_eq, update_idem, update_idem,
        show update f a false = f from by rw [← hfa, update_self]]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        proj_false_on_f_to_vec dim a ha f, hfa,
        proj_false_on_f_to_vec dim a ha (update f a true), update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, add_zero]
      rfl

/-- ★★★★★★ **THE `|1⟩` BRANCH IS THE INPUT WITH THE Rz-CASCADE'S SIGN AND THE ANCILLA FLIPPED.**
    ⚠ THIS is where `Rz(d+i, 0)` earns its keep: the `-1` it supplies on an odd-parity leg is the
    one the `H` branch introduced. -/
theorem O2 (ha : a < dim) (hne : ∀ i, i < n → d + i ≠ a) (hlt : ∀ i, i < n → d + i < dim) :
    BaseUCom.proj a dim true
        * (uc_eval (BaseUCom.H a) * (cxU dim d a n * BaseUCom.proj a dim false))
      = h2 • (uc_eval (BaseUCom.X a) * (rzU dim d n * BaseUCom.proj a dim false)) := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim a ha f]
  cases hfa : f a with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [cxU_basis dim d a ha n f hne hlt, hfa, Bool.false_xor,
        f_to_vec_H_uc_eval dim a ha, update_eq, update_idem, update_idem,
        show update f a false = f from by rw [← hfa, update_self]]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        proj_true_on_f_to_vec dim a ha f, hfa,
        proj_true_on_f_to_vec dim a ha (update f a true), update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, zero_add]
      rw [rzU_basis dim d n f hlt, Matrix.mul_smul, f_to_vec_X_uc_eval dim a ha, hfa,
        smul_smul, h2_def]
      simp only [Bool.not_false]
      rw [mul_comm]

/-- ★★★★★★ **THE `when` BODY UNDOES THE `|1⟩` BRANCH, LEAVING ONLY THE RECORD FLIP.**
    `X_a · Z · X_cb · X_a · Z = X_cb` — the two `Z`s cancel because the record and ancilla wires are
    outside the data band, and the two `X_a`s cancel outright. -/
theorem O3 (ha : a < dim) (hcb : cb < dim) (hacb : a ≠ cb)
    (hne : ∀ i, i < n → d + i ≠ a) (hnc : ∀ i, i < n → d + i ≠ cb)
    (hlt : ∀ i, i < n → d + i < dim) :
    uc_eval (BaseUCom.X a)
        * (rzU dim d n * (uc_eval (BaseUCom.X cb) * (uc_eval (BaseUCom.X a) * rzU dim d n)))
      = uc_eval (BaseUCom.X cb) := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [rzU_basis dim d n f hlt, Matrix.mul_smul, f_to_vec_X_uc_eval dim a ha,
    Matrix.mul_smul, f_to_vec_X_uc_eval dim cb hcb,
    update_neq _ _ _ _ (Ne.symm hacb),
    Matrix.mul_smul, rzU_basis dim d n _ hlt]
  rw [parAt_update_of_ne d cb n _ _ hnc, parAt_update_of_ne d a n f _ hne]
  rw [smul_smul, Matrix.mul_smul, f_to_vec_X_uc_eval dim a ha, update_neq _ _ _ _ hacb,
    update_eq, Bool.not_not]
  rw [update_comm f a cb (!f a) (!f cb) hacb, update_idem]
  rw [← update_neq f cb a (!f cb) hacb, update_self, f_to_vec_X_uc_eval dim cb hcb]
  cases hp : parAt d n f <;> norm_num

/-- ★★★★ **AFTER THE RECORD WRITE THE RECORD READS `1`.** -/
theorem O4 (hcb : cb < dim) :
    BaseUCom.proj cb dim true
        * (uc_eval (BaseUCom.X cb) * BaseUCom.proj cb dim false)
      = uc_eval (BaseUCom.X cb) * BaseUCom.proj cb dim false := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim cb hcb f]
  cases hfc : f cb with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_X_uc_eval dim cb hcb, proj_true_on_f_to_vec dim cb hcb, update_eq, hfc]
      simp

/-- ★★★★ **…AND NEVER `0`.** -/
theorem O5 (hcb : cb < dim) :
    BaseUCom.proj cb dim false
        * (uc_eval (BaseUCom.X cb) * BaseUCom.proj cb dim false) = 0 := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec dim cb hcb f]
  cases hfc : f cb with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_X_uc_eval dim cb hcb, proj_false_on_f_to_vec dim cb hcb, update_eq, hfc]
      simp

/-- ★★★★ **A RECORD AT `0` IS NOT AT `1`.** -/
theorem O6 (hcb : cb < dim) :
    BaseUCom.proj cb dim true * BaseUCom.proj cb dim false = 0 := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec dim cb hcb f]
  cases hfc : f cb with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [proj_true_on_f_to_vec dim cb hcb, hfc]
      simp

/-- ★★★★★ **THE `when` BODY NEVER TOUCHES THE RECORD WIRE.**  `X_a` and the Rz-cascade preserve
    `c[cb] = 0`, which is what makes the two branches of the second measurement disjoint. -/
theorem O7 (ha : a < dim) (hcb : cb < dim) (hacb : a ≠ cb)
    (hnc : ∀ i, i < n → d + i ≠ cb) (hlt : ∀ i, i < n → d + i < dim) :
    BaseUCom.proj cb dim false
        * (uc_eval (BaseUCom.X a) * (rzU dim d n * BaseUCom.proj cb dim false))
      = uc_eval (BaseUCom.X a) * (rzU dim d n * BaseUCom.proj cb dim false) := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim cb hcb f]
  cases hfc : f cb with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [rzU_basis dim d n f hlt, Matrix.mul_smul, f_to_vec_X_uc_eval dim a ha,
        Matrix.mul_smul, proj_false_on_f_to_vec dim cb hcb,
        update_neq _ _ _ _ (Ne.symm hacb), hfc]
      simp

end Ops


/-! ## §G THE DENSITY BOOKKEEPING -/

theorem σx_conjTranspose : (σx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]

theorem uc_eval_X_eq (dim w : Nat) :
    uc_eval (BaseUCom.X w : BaseUCom dim) = pad_u dim w σx := by
  show ueval_r dim w BaseUCom.U_X = _
  simp only [BaseUCom.U_X, ueval_r]
  rw [rotation_X]

theorem Xw_conjTranspose (dim w : Nat) :
    (uc_eval (BaseUCom.X w : BaseUCom dim))ᴴ = uc_eval (BaseUCom.X w : BaseUCom dim) := by
  rw [uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]

theorem proj_conjTranspose (dim w : Nat) (b : Bool) :
    (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
  show (pad_u dim w (BaseUCom.bool_to_matrix b))ᴴ = _
  rw [pad_u_conjTranspose, bool_to_matrix_conjTranspose]
  rfl

theorem outer_smul (dim : Nat) (c : ℂ) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (c • x) * (c • x)ᴴ = (c * (starRingEnd ℂ) c) • (x * xᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

theorem outer_of_mul (dim : Nat) (P : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hP : Pᴴ = P)
    (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (P * x) * (P * x)ᴴ = P * (x * xᴴ) * P := by
  rw [Matrix.conjTranspose_mul, hP]
  simp only [Matrix.mul_assoc]

/-- one measurement step on ONE pure state. -/
theorem c_eval_meas_pure1 (dim m : Nat) (T E : BaseCom dim)
    (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ)
      = c_eval T ((BaseUCom.proj m dim true * x) * (BaseUCom.proj m dim true * x)ᴴ)
        + c_eval E ((BaseUCom.proj m dim false * x) * (BaseUCom.proj m dim false * x)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, proj_conjTranspose, proj_conjTranspose,
    ← outer_of_mul dim _ (proj_conjTranspose dim m true) x,
    ← outer_of_mul dim _ (proj_conjTranspose dim m false) x]

/-- one measurement step on a SUM of two pure states — the shape the `when` sees. -/
theorem c_eval_meas_pure2 (dim m : Nat) (T E : BaseCom dim)
    (x y : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ + y * yᴴ)
      = c_eval T ((BaseUCom.proj m dim true * x) * (BaseUCom.proj m dim true * x)ᴴ
                  + (BaseUCom.proj m dim true * y) * (BaseUCom.proj m dim true * y)ᴴ)
        + c_eval E ((BaseUCom.proj m dim false * x) * (BaseUCom.proj m dim false * x)ᴴ
                  + (BaseUCom.proj m dim false * y) * (BaseUCom.proj m dim false * y)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, proj_conjTranspose, proj_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul,
    ← outer_of_mul dim _ (proj_conjTranspose dim m true),
    ← outer_of_mul dim _ (proj_conjTranspose dim m false)]

/-! ## §H ★★★★★★ THE CHANNEL, AT GENERIC `n` -/

/-- ★★★★★ **`gadgetPaper`'s LOWERED CHANNEL, AS A FAMILY IN `n`.**  Pinned to the corpus's own
    lowering by `gp_lower_pin` (`rfl`) at two independent points. -/
noncomputable def gpChanN (dim d a n cb : Nat) : BaseCom dim :=
  Com.useq (cxCom dim d a n)
    (Com.useq (Com.embedU (BaseUCom.H a))
      (Com.useq (Com.meas a (Com.embedU (BaseUCom.X cb)) Com.cskip)
        (Com.meas cb (Com.useq (rzCom dim d n) (Com.embedU (BaseUCom.X a))) Com.cskip)))

/-- ★★★★★★ **THE RUN, AT GENERIC `n`, `d`, `a`, `cb`, `dim`.**

On any input whose ancilla and record wires read `|0⟩`, `gadgetPaper`'s channel is

    ρ ↦ ½·ρ + X_cb · (½·ρ) · X_cb

— the two measurement branches, differing by an `X` on the record wire, each carrying HALF the
weight, and each carrying the input back UNCHANGED on the data band.

⚠ THE Rz CASCADE IS LOAD-BEARING.  `O2` is what supplies the parity sign, and `O3` is what cancels
it; reading `Rz(d+i, 0)` as the identity breaks the data marginal, not just a phase. -/
theorem gp_runN (dim d a n cb : Nat) (ha : a < dim) (hcb : cb < dim) (hacb : a ≠ cb)
    (hne : ∀ i, i < n → d + i ≠ a) (hnc : ∀ i, i < n → d + i ≠ cb)
    (hlt : ∀ i, i < n → d + i < dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hPv : BaseUCom.proj a dim false * v = v)
    (hQv : BaseUCom.proj cb dim false * v = v) :
    c_eval (gpChanN dim d a n cb) (v * vᴴ)
      = (2:ℂ)⁻¹ • (v * vᴴ)
        + pad_u dim cb σx * ((2:ℂ)⁻¹ • (v * vᴴ)) * pad_u dim cb σx := by
  -- the two branch vectors
  have hP0 : BaseUCom.proj a dim false
      * (uc_eval (BaseUCom.H a : BaseUCom dim) * (cxU dim d a n * v)) = h2 • v := by
    have h := congrArg (fun M : Square dim => M * v) (O1 dim d a n ha hne hlt)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hPv] at h
  have hP1 : BaseUCom.proj a dim true
      * (uc_eval (BaseUCom.H a : BaseUCom dim) * (cxU dim d a n * v))
        = h2 • (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v)) := by
    have h := congrArg (fun M : Square dim => M * v) (O2 dim d a n ha hne hlt)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hPv] at h
  -- the record wire, on the two branch vectors
  have hQy : BaseUCom.proj cb dim false * (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v))
      = uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v) := by
    have h := congrArg (fun M : Square dim => M * v) (O7 dim d a n cb ha hcb hacb hnc hlt)
    simp only [Matrix.mul_assoc] at h
    rwa [hQv] at h
  have hQ1u : BaseUCom.proj cb dim true
      * (uc_eval (BaseUCom.X cb : BaseUCom dim) * (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v)))
        = uc_eval (BaseUCom.X cb : BaseUCom dim) * (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v)) := by
    have h := congrArg (fun M : Square dim => M * (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v)))
      (O4 dim cb hcb)
    simp only [Matrix.mul_assoc] at h
    rwa [hQy] at h
  have hQ0u : BaseUCom.proj cb dim false
      * (uc_eval (BaseUCom.X cb : BaseUCom dim) * (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v))) = 0 := by
    have h := congrArg (fun M : Square dim => M * (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v)))
      (O5 dim cb hcb)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hQy] at h
  have hQ1v : BaseUCom.proj cb dim true * v = 0 := by
    have h := congrArg (fun M : Square dim => M * v) (O6 dim cb hcb)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hQv] at h
  -- the `when` body undoes the branch
  have hbody : uc_eval (BaseUCom.X a : BaseUCom dim)
      * (rzU dim d n * (uc_eval (BaseUCom.X cb : BaseUCom dim) * (uc_eval (BaseUCom.X a : BaseUCom dim) * (rzU dim d n * v))))
        = uc_eval (BaseUCom.X cb : BaseUCom dim) * v := by
    have h := congrArg (fun M : Square dim => M * v) (O3 dim d a n cb ha hcb hacb hne hnc hlt)
    simpa only [Matrix.mul_assoc] using h
  -- now the four steps
  show c_eval (Com.useq (Com.embedU (BaseUCom.H a))
      (Com.useq (Com.meas a (Com.embedU (BaseUCom.X cb)) Com.cskip)
        (Com.meas cb (Com.useq (rzCom dim d n) (Com.embedU (BaseUCom.X a))) Com.cskip)))
      (c_eval (cxCom dim d a n) (v * vᴴ)) = _
  rw [cxCom_pure dim d a n v, FormalRV.Framework.BaseCom.c_eval_useq, c_eval_embedU_pure]
  rw [FormalRV.Framework.BaseCom.c_eval_useq]
  rw [show uc_eval (BaseUCom.H a : BaseUCom dim) * (cxU dim d a n * v)
        = uc_eval (BaseUCom.H a : BaseUCom dim) * (cxU dim d a n * v) from rfl]
  rw [c_eval_meas_pure1 dim a, hP0, hP1, c_eval_embedU_pure,
    FormalRV.Framework.BaseCom.c_eval_skip, Matrix.mul_smul]
  rw [c_eval_meas_pure2 dim cb]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    hQ1u, hQ1v, hQ0u, hQv]
  simp only [smul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [FormalRV.Framework.BaseCom.c_eval_skip, FormalRV.Framework.BaseCom.c_eval_useq,
    rzCom_pure, c_eval_embedU_pure, Matrix.mul_smul, Matrix.mul_smul, hbody]
  rw [outer_smul, outer_smul, h2_star, h2_sq]
  rw [outer_of_mul dim (uc_eval (BaseUCom.X cb : BaseUCom dim)) (Xw_conjTranspose dim cb) v, uc_eval_X_eq]
  rw [Matrix.mul_smul, Matrix.smul_mul, add_comm]


/-! ## §I ★★★★★★ THE CORRECTED `| none =>` ARM — `specTripleStabilises`, THE NAME
    `QParamMeaning.lean` ALREADY POINTS AT.

`FormalRV/QParamSpec/QParamMeaning.lean:731` says *"see `specTripleStabilises` below for the shape
that is actually owed"* and no such declaration exists.  §I is that declaration, with the machinery
it needs, in the form that can be pasted into `QParamMeaning.lean` §1c/§2.

★ THE NOTION IS THE PARTIAL TRACE, and it needs no partial-trace theory: RESETTING the wires the
`ensures` never names IS `Tr_rest(ρ) ⊗ |0…0⟩⟨0…0|`, and it is built from `Com.meas` — semantics
already in the tree. -/

/-- reset ONE wire, out of the semantics that is already there. -/
noncomputable def resetAt (dim w : Nat) : BaseCom dim :=
  Com.meas w (Com.embedU (BaseUCom.X w)) Com.cskip

noncomputable def resetChain (dim : Nat) : List Nat → BaseCom dim
  | []     => Com.cskip
  | w :: t => Com.useq (resetAt dim w) (resetChain dim t)

/-- ★★★★★ **FORGET A SET OF WIRES.**  `Tr_rs(ρ) ⊗ |0…0⟩⟨0…0|`, written as a `BaseCom`. -/
noncomputable def forgetRest (dim : Nat) (rs : List Nat) (ρ : DensityMat dim) : DensityMat dim :=
  c_eval (resetChain dim rs) ρ

theorem forgetRest_nil (dim : Nat) (ρ : DensityMat dim) : forgetRest dim [] ρ = ρ := rfl

theorem forgetRest_cons (dim w : Nat) (t : List Nat) (ρ : DensityMat dim) :
    forgetRest dim (w :: t) ρ = forgetRest dim t (c_eval (resetAt dim w) ρ) := rfl

theorem σx_proj1_σx : σx * BaseUCom.bool_to_matrix true * σx
    = BaseUCom.bool_to_matrix false := by
  show σx * proj1 * σx = proj0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj0_σx_eq : BaseUCom.bool_to_matrix false * σx = σx * BaseUCom.bool_to_matrix true := by
  show proj0 * σx = σx * proj1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem σx_proj0_eq : σx * BaseUCom.bool_to_matrix false = BaseUCom.bool_to_matrix true * σx := by
  show σx * proj0 = proj1 * σx
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj_eq_pad (dim w : Nat) (b : Bool) :
    BaseUCom.proj w dim b = pad_u dim w (BaseUCom.bool_to_matrix b) := rfl

/-- ★★★★ **THE RESET CELL, AS TWO KRAUS PADS.** -/
theorem c_eval_resetAt (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) ρ
      = pad_u dim w (σx * BaseUCom.bool_to_matrix true) * ρ
          * pad_u dim w (BaseUCom.bool_to_matrix true * σx)
        + pad_u dim w (BaseUCom.bool_to_matrix false) * ρ
          * pad_u dim w (BaseUCom.bool_to_matrix false) := by
  show c_eval (Com.embedU (BaseUCom.X w))
        (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
      + c_eval (Com.cskip : BaseCom dim)
        (BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ) = _
  rw [FormalRV.Framework.BaseCom.c_eval_embedU, FormalRV.Framework.BaseCom.c_eval_skip,
    proj_conjTranspose, proj_conjTranspose, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]
  rw [← pad_u_mul_pad_u dim w (BaseUCom.bool_to_matrix true) σx,
    ← pad_u_mul_pad_u dim w σx (BaseUCom.bool_to_matrix true)]
  simp only [proj_eq_pad, Matrix.mul_assoc]

theorem pad_sandwich (dim w : Nat) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim) :
    pad_u dim w A * (pad_u dim w B * ρ * pad_u dim w C) * pad_u dim w D
      = pad_u dim w (A * B) * ρ * pad_u dim w (C * D) := by
  rw [← pad_u_mul_pad_u dim w B A, ← pad_u_mul_pad_u dim w D C]
  simp only [Matrix.mul_assoc]

/-- ★★★★★ **THE RESET CELL IS BLIND TO AN `X` ON ITS OWN WIRE.** -/
theorem resetAt_blind_to_X (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (pad_u dim w σx * ρ * pad_u dim w σx)
      = c_eval (resetAt dim w) ρ := by
  have hσ : σx * (BaseUCom.bool_to_matrix true * σx) = BaseUCom.bool_to_matrix false := by
    rw [← Matrix.mul_assoc]; exact σx_proj1_σx
  rw [c_eval_resetAt, c_eval_resetAt, pad_sandwich, pad_sandwich, σx_proj1_σx, hσ,
    proj0_σx_eq, σx_proj0_eq, add_comm]

/-- ★★★★★ **A WIRE ALREADY AT `|0⟩` IS UNTOUCHED BY ITS RESET.** -/
theorem resetAt_of_support (dim w : Nat) (ρ : DensityMat dim) (hρ : ρᴴ = ρ)
    (h : BaseUCom.proj w dim false * ρ = ρ) :
    c_eval (resetAt dim w) ρ = ρ := by
  have h1 : BaseUCom.proj w dim true * ρ = 0 := by
    conv_lhs => rw [← h]
    rw [proj_eq_pad, proj_eq_pad, ← Matrix.mul_assoc, pad_u_mul_pad_u]
    show pad_u dim w (proj1 * proj0) * ρ = 0
    rw [proj1_mul_proj0, pad_u_zero, Matrix.zero_mul]
  rw [c_eval_resetAt]
  have e1 : pad_u dim w (σx * BaseUCom.bool_to_matrix true) * ρ = 0 := by
    rw [← pad_u_mul_pad_u dim w (BaseUCom.bool_to_matrix true) σx, Matrix.mul_assoc]
    rw [show pad_u dim w (BaseUCom.bool_to_matrix true) = BaseUCom.proj w dim true from rfl, h1,
      Matrix.mul_zero]
  rw [e1, Matrix.zero_mul, zero_add]
  show BaseUCom.proj w dim false * ρ * BaseUCom.proj w dim false = ρ
  have hs := stabilises_of_support (BaseUCom.proj w dim false) ρ
    (proj_conjTranspose dim w false) hρ h
  rwa [proj_conjTranspose] at hs

/-- ★★★★★ **A STATE ALREADY `|0⟩` ON EVERY FORGOTTEN WIRE IS A FIXED POINT.** -/
theorem forgetRest_of_support (dim : Nat) :
    ∀ (rs : List Nat) (ρ : DensityMat dim), ρᴴ = ρ →
      (∀ w ∈ rs, BaseUCom.proj w dim false * ρ = ρ) → forgetRest dim rs ρ = ρ
  | [],     _, _,  _ => rfl
  | w :: t, ρ, hρ, h => by
      rw [forgetRest_cons, resetAt_of_support dim w ρ hρ (h w (by simp))]
      exact forgetRest_of_support dim t ρ hρ (fun u hu => h u (by simp [hu]))

/-- ★★★★ **AN `X` ON A WIRE, ON A PURE BASIS DENSITY.** -/
theorem pure_flip (dim w : Nat) (hw : w < dim) (f : BasisFn) :
    f_to_vec dim (update f w (!f w)) * (f_to_vec dim (update f w (!f w)))ᴴ
      = pad_u dim w σx * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * pad_u dim w σx := by
  rw [← pad_u_σx_on_f_to_vec dim w hw f, Matrix.conjTranspose_mul, pad_u_conjTranspose,
    σx_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- ★★★★★ **A RESET CELL AT `u` COMMUTES WITH AN `X` AT ANY OTHER WIRE.**  ⚠ THIS is what a
    general rest-set needs and a head-only rule does not: the record wire is almost never first. -/
theorem resetAt_comm_X (dim u w : Nat) (h : u ≠ w) (ρ : DensityMat dim) :
    c_eval (resetAt dim u) (pad_u dim w σx * ρ * pad_u dim w σx)
      = pad_u dim w σx * c_eval (resetAt dim u) ρ * pad_u dim w σx := by
  rw [c_eval_resetAt, c_eval_resetAt]
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1 <;>
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pad_u_disjoint_comm' dim u w _ _ h]
    simp only [Matrix.mul_assoc]
    rw [pad_u_disjoint_comm' dim w u σx _ (Ne.symm h)]

/-- ★★★★★★ **AN `X` ON ANY WIRE OF THE FORGOTTEN SET IS INVISIBLE.**  The general form of the
    fix: the two measurement branches of a one-bit-record block differ by an `X` on the record
    wire, and the obligation must not see it — wherever in `rs` that wire happens to sit. -/
theorem forgetRest_blind_mem (dim w : Nat) :
    ∀ (rs : List Nat), w ∈ rs → ∀ (ρ : DensityMat dim),
      forgetRest dim rs (pad_u dim w σx * ρ * pad_u dim w σx) = forgetRest dim rs ρ
  | [],     h, _ => absurd h (by simp)
  | u :: t, h, ρ => by
      rw [forgetRest_cons, forgetRest_cons]
      by_cases hu : u = w
      · subst hu; rw [resetAt_blind_to_X]
      · have hmem : w ∈ t := by
          rcases List.mem_cons.mp h with h1 | h1
          · exact absurd h1.symm hu
          · exact h1
        rw [resetAt_comm_X dim u w hu, forgetRest_blind_mem dim w t hmem]

/-! ### §I-b THE OBLIGATION -/

/-- ★★★★★★ **`{{ ket }}` MEANS: equal AFTER FORGETTING the wires the `ensures` never names.**

This is the `| none =>` arm `QParamMeaning.lean:731` promises and never wrote.  ⚠ It is a
GENERALISATION, not a different obligation: when the `ensures` names every wire, `rs = []` and
`forgetRest` is the identity, so it IS the old density equality (`satisfiesKetStab_eq_full`). -/
noncomputable def satisfiesKetStab (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) : Prop :=
  let rs := restWires dim (Ket.wires de fuel c kt)
  forgetRest dim rs ρ
    = forgetRest dim rs (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ)

theorem satisfiesKetStab_eq_full (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) (h : restWires dim (Ket.wires de fuel c kt) = []) :
    satisfiesKetStab de fuel c dim kt ρ
      ↔ ρ = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ := by
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) _ ↔ _
  rw [h]
  exact Iff.rfl

/-- ★★★★★★ **THE COLUMN, WITH THE CORRECTED ARM.**  Character-for-character `specTriple` except in
    the `| none =>` line — this is exactly the edit `QParamMeaning.lean` needs. -/
noncomputable def specTripleStabilises (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c =>
  match b.assumes, b.ensures with
  | some pre, some post =>
      let ρin := Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ
      match Assertion.asWriter post with
      | some w => satisfiesWriter de fuel c dim w (c_eval C ρin)
      | none   => satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)
  | _, _ => False)

theorem underBinders_mono (de : DefEnv) (fuel : Nat) :
    ∀ (bs : List (String × Option SExpr)) (c : Ctx) (P Q : Ctx → Prop),
      (∀ c', P c' → Q c') → underBinders de fuel bs c P → underBinders de fuel bs c Q
  | [],                 c, _, _, h, hp => h c hp
  | (_, some _) :: bs,  _, P, Q, h, hp =>
      fun j hj => underBinders_mono de fuel bs _ P Q h (hp j hj)
  | (_, none) :: bs,    _, P, Q, h, hp =>
      fun g => underBinders_mono de fuel bs _ P Q h (hp g)

/-- ★★★★★★ **THE BRIDGE — AND THE WHOLE BLAST-RADIUS ARGUMENT.**

Every currently-proved `none`-arm row establishes the density EQUALITY; `congrArg` on that very
equality gives the corrected arm.  ⇒ adopting the fix in the tree is: change the `| none =>` line,
and append this bridge to the TWO Rail theorems that land in the arm.  Nothing else moves. -/
theorem specTripleStabilises_of_specTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (h : specTriple b de fuel c dim C) :
    specTripleStabilises b de fuel c dim C := by
  refine underBinders_mono de fuel b.binders c
    (fun c' =>
      match b.assumes, b.ensures with
      | some pre, some post =>
          let ρin := Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ
          match Assertion.asWriter post with
          | some w => satisfiesWriter de fuel c' dim w (c_eval C ρin)
          | none   => c_eval C ρin
                        = Assertion.toVec de fuel c' dim post
                          * (Assertion.toVec de fuel c' dim post)ᴴ
      | _, _ => False)
    (fun c' =>
      match b.assumes, b.ensures with
      | some pre, some post =>
          let ρin := Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ
          match Assertion.asWriter post with
          | some w => satisfiesWriter de fuel c' dim w (c_eval C ρin)
          | none   => satisfiesKetStab de fuel c' dim post.ket (c_eval C ρin)
      | _, _ => False)
    (fun c' hc' => ?_) h
  cases hA : b.assumes with
  | none => simp only [hA] at hc'
  | some pre =>
    cases hE : b.ensures with
    | none => simp only [hA, hE] at hc'
    | some post =>
      simp only [hA, hE] at hc' ⊢
      cases hW : Assertion.asWriter post with
      | some w => simp only [hW] at hc' ⊢; exact hc'
      | none => simp only [hW] at hc' ⊢; exact congrArg _ hc'

/-- ⚠⚠ **THE CORRECTED COLUMN INHERITS THE `False` DEFAULT** — the generalisation did not smuggle
    in a vacuous default. -/
theorem triple_stab_fails_without_assumes
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hb : b.binders = []) (h : b.assumes = none) : ¬ specTripleStabilises b de fuel c dim C := by
  unfold specTripleStabilises
  rw [hb, h]
  cases b.ensures.bind Assertion.asWriter <;> exact id

/-! ### §I-c ★★★★★★ THE MEASURED BLAST RADIUS — THE TWO `none`-ARM RAIL DRIVERS, CORRECTED

Measured, not guessed.  Of the nine `specTriple` producers in `Rail.lean` plus MeasAdder's three
plus the six inline `unfold specTriple` rows, EXACTLY TWO land in the `| none =>` arm:
`specTriple_of_phase_eigen` (Rail:2525) and `specTriple_of_conjugation` (Rail:2562).
`specTriple_of_state_map` (2582), `specTriple_of_phase_eigen_com` (2598) and `specTriple_of_hband`
(2892) are corollaries of the second and carry no arm reasoning of their own; every other producer
(`specTriple_of_basis_relabel` 221, `specTriple_of_range_row` 1359, `specTriple_of_gate_transplant`
2048, MeasAdder's `_basis_support` / `_writer_support` / `_basis_mixture`, and the inline rows
Primer probe/qubitSwap/MAJ/mz, DJ:323, Shor:383) is on the WRITER arm and is untouched.
`TransportDriver.specTriple_of_agree_on_assumes` is arm-agnostic by construction.

⇒ HERE ARE BOTH, IN CORRECTED FORM, AND NEITHER RE-PROVES ANYTHING. -/

theorem specTripleStab_of_conjugation
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (C : BaseCom dim) (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hC : ∀ ρ, c_eval C ρ = M * ρ * Mᴴ)
    (pre post : Ket)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        M * Ket.toVec de fuel c' dim pre = Ket.toVec de fuel c' dim post)) :
    specTripleStabilises b de fuel c dim C :=
  specTripleStabilises_of_specTriple _ _ _ _ _ _
    (FormalRV.QParamSpec.CorpusRail.specTriple_of_conjugation
      b de fuel c dim C M hC pre post hA hE hpost hrun)

theorem specTripleStab_of_phase_eigen
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (U : BaseUCom dim)
    (pre : Ket) (e : SExpr)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := .smul e pre })
    (hrun : underBinders de fuel b.binders c (fun c' =>
        uc_eval U * Ket.toVec de fuel c' dim pre
          = (SExpr.evalF de fuel c' e) • Ket.toVec de fuel c' dim pre)) :
    specTripleStabilises b de fuel c dim (Com.embedU U) :=
  specTripleStabilises_of_specTriple _ _ _ _ _ _
    (FormalRV.QParamSpec.CorpusRail.specTriple_of_phase_eigen
      b de fuel c dim U pre e hA hE hrun)

/-- ★★★★★★ **A REAL CORPUS `none`-ARM ROW, CARRIED ACROSS.**  `nparH` is one of the thirteen; it
    keeps its meaning and gains the corrected one, with NO change to its own proof. -/
theorem nparH_stab_row (de : DefEnv) (F : Nat) :
    specTripleStabilises FormalRV.QParamSpec.CorpusPrimer.nparHReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) :=
  specTripleStabilises_of_specTriple _ _ _ _ _ _
    (FormalRV.QParamSpec.CorpusPrimer.nparH_row_is_satisfiable de F)

/-! ### §I-d ★★★★★★ THE DRIVER A ONE-BIT-RECORD MEASURING LANE OWES -/

/-- ★★★★★★ **TWO BRANCHES DIFFERING BY AN `X` ON A FORGOTTEN WIRE.**  Needs NO fact about the
    record wire's own state, and works at ANY position of that wire inside the rest-set — which is
    what makes it usable at generic `dim`. -/
theorem satisfiesKetStab_of_two_branches (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (w : Nat) (ρ A : DensityMat dim)
    (hmem : w ∈ restWires dim (Ket.wires de fuel c kt))
    (hrun : ρ = A + pad_u dim w σx * A * pad_u dim w σx)
    (htgt : A + A = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) :
    satisfiesKetStab de fuel c dim kt ρ := by
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) _
  rw [← htgt, hrun]
  rw [show forgetRest dim (restWires dim (Ket.wires de fuel c kt))
        (A + pad_u dim w σx * A * pad_u dim w σx)
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) A
        + forgetRest dim (restWires dim (Ket.wires de fuel c kt))
            (pad_u dim w σx * A * pad_u dim w σx)
      from FormalRV.Framework.BaseCom.c_eval_add _ _ _]
  rw [forgetRest_blind_mem dim w _ hmem]
  exact (FormalRV.Framework.BaseCom.c_eval_add _ _ _).symm

/-! ### §I-e ⚠⚠ THE TWO CONTROLS — the arm must CHANGE something, and must still REFUSE something -/

theorem pure_diag_one (dim : Nat) (f : BasisFn) (hlt : funbool_to_nat dim f < 2 ^ dim) :
    (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      ⟨funbool_to_nat dim f, hlt⟩ ⟨funbool_to_nat dim f, hlt⟩ = 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
  show basis_vector (2 ^ dim) (funbool_to_nat dim f) ⟨funbool_to_nat dim f, hlt⟩ 0
      * star (basis_vector (2 ^ dim) (funbool_to_nat dim f) ⟨funbool_to_nat dim f, hlt⟩ 0) = 1
  simp [basis_vector_apply]

theorem pure_ne_zero (dim : Nat) (f : BasisFn) : f_to_vec dim f * (f_to_vec dim f)ᴴ ≠ 0 := by
  intro h
  have hlt : funbool_to_nat dim f < 2 ^ dim := funbool_to_nat_lt dim f
  have h1 := pure_diag_one dim f hlt
  rw [h] at h1
  simp at h1

theorem pure_flip_ne (dim w : Nat) (hw : w < dim) :
    f_to_vec dim (update (fun _ => false) w true)
        * (f_to_vec dim (update (fun _ => false) w true))ᴴ
      ≠ f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ := by
  intro h
  have hw1 : update (fun _ => false) w true w = true := by simp [update]
  have h2 : BaseUCom.proj w dim false
      * (f_to_vec dim (update (fun _ => false) w true)
          * (f_to_vec dim (update (fun _ => false) w true))ᴴ) = 0 := by
    rw [← Matrix.mul_assoc, proj_false_on_f_to_vec dim w hw, hw1, if_pos rfl, Matrix.zero_mul]
  rw [h, ← Matrix.mul_assoc, proj_false_on_f_to_vec dim w hw, if_neg (by simp)] at h2
  exact pure_ne_zero dim (fun _ => false) h2

/-- ★★★★★★ **CONTROL 1 — THE FIX ACTUALLY CHANGES SOMETHING**, at a wire in the MIDDLE of the
    rest-set (`rs = [0,1,2]`, `w = 1`) — the case a head-only rule cannot reach. -/
theorem forgetRest_blind_to_an_unnamed_wire (dim w : Nat) (hw : w < dim)
    (rs : List Nat) (hmem : w ∈ rs) :
    forgetRest dim rs (f_to_vec dim (update (fun _ => false) w true)
        * (f_to_vec dim (update (fun _ => false) w true))ᴴ)
      = forgetRest dim rs (f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ)
    ∧ f_to_vec dim (update (fun _ => false) w true)
        * (f_to_vec dim (update (fun _ => false) w true))ᴴ
      ≠ f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ := by
  refine ⟨?_, pure_flip_ne dim w hw⟩
  have hz : (!((fun _ => false : BasisFn) w)) = true := by simp
  have hf := pure_flip dim w hw (fun _ => false)
  rw [hz] at hf
  rw [hf]
  exact forgetRest_blind_mem dim w rs hmem _

/-- ★★★★★★ **CONTROL 2 — AND IT IS NOT VACUOUS: A NAMED WIRE IS STILL SEEN.** -/
theorem forgetRest_sees_a_named_wire (dim w u : Nat) (hw : w < dim) (hu : u < dim) (hne : u ≠ w) :
    forgetRest dim [w] (f_to_vec dim (update (fun _ => false) u true)
        * (f_to_vec dim (update (fun _ => false) u true))ᴴ)
      ≠ forgetRest dim [w] (f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ) := by
  have hzw : update (fun _ => false) u true w = false := by simp [update, Ne.symm hne]
  have h1 : forgetRest dim [w]
      (f_to_vec dim (update (fun _ => false) u true)
        * (f_to_vec dim (update (fun _ => false) u true))ᴴ)
      = f_to_vec dim (update (fun _ => false) u true)
        * (f_to_vec dim (update (fun _ => false) u true))ᴴ := by
    refine forgetRest_of_support dim [w] _ (outer_conjTranspose _) (fun v hv => ?_)
    have hvw : v = w := by simpa using hv
    subst hvw
    rw [← Matrix.mul_assoc, proj_false_on_f_to_vec dim v hw, hzw, if_neg (by simp)]
  have h2 : forgetRest dim [w] (f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ)
      = f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ := by
    refine forgetRest_of_support dim [w] _ (outer_conjTranspose _) (fun v hv => ?_)
    have hvw : v = w := by simpa using hv
    subst hvw
    rw [← Matrix.mul_assoc, proj_false_on_f_to_vec dim v hw, if_neg (by simp)]
  rw [h1, h2]
  exact pure_flip_ne dim u hu


/-! ## §J ★★★★★★ `gadgetPaper` — THE ROW, AT GENERIC `n`

⚠ ONE `qparmspec_def` LINE IS MISSING FROM `FormalRV/QParamSpec/Corpus/Primer/Proof.lean` — the
lane is bound but this block is not.  It is the first line below, verbatim. -/

qparmspec_def gadgetPaperReq from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"
  for "gadgetPaper"

/-- the `assumes`/`ensures` writer, NAMED — pinned to the file by `gadgetPaper_ensures_shape`. -/
noncomputable def gpW : Writer :=
  Writer.tensor
    (Writer.ketE (.var "x") (Band.range .q (.var "d") (.add (.var "d") (.var "n"))))
    (Writer.ketConst false (Band.one .q (.var "a")))

noncomputable def gpKet : Ket :=
  Ket.sum "x" (SExpr.pow (.lit 2) (.var "n"))
    (Ket.smul (SExpr.amp "α" (.var "x")) (Ket.w gpW))

theorem gpW_isBasis : isBasisWriter gpW = true := rfl

/-- ★★★ `gadgetPaper` opens with `∀α .` — an AMPLITUDE binder. -/
theorem gadgetPaper_binders : gadgetPaperReq.binders = [("α", none)] := rfl

/-- ★★★ **`assumes` AND `ensures` ARE THE SAME KET**, read off the FILE. -/
theorem gadgetPaper_assumes_shape : gadgetPaperReq.assumes = some { ket := gpKet } := rfl
theorem gadgetPaper_ensures_shape : gadgetPaperReq.ensures = some { ket := gpKet } := rfl

/-- ★★★★ **AND IT IS NOT A WRITER** — a `Ket.sum`, so this block lands in the `| none =>` arm. -/
theorem gadgetPaper_ensures_is_not_a_writer :
    (gadgetPaperReq.ensures.bind Assertion.asWriter).isSome = false := rfl

/-! ### §J-a THE LOWERING, PINNED -/

/-- ★★★★★ **`gpChanN` IS THE CORPUS'S OWN LOWERING** — `rfl`, at TWO independent points, so the
    family is not fitted to one instance. -/
theorem gp_lower_pin1 :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("d",0),("a",1),("n",1),("cb",2)]
        (Circ.call "gadgetPaper"
          [FormalRV.Shor.Program.GateLang.GExpr.var "d",
           FormalRV.Shor.Program.GateLang.GExpr.var "a",
           FormalRV.Shor.Program.GateLang.GExpr.var "n",
           FormalRV.Shor.Program.GateLang.GExpr.var "cb"]
          FormalRV.Shor.Program.GateLang.MapExpr.idM)).toBaseCom
          [] 3 [("d",0),("a",1),("n",1),("cb",2)] 0
      = some (gpChanN 3 0 1 1 2) := rfl

theorem gp_lower_pin2 :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("d",0),("a",2),("n",2),("cb",3)]
        (Circ.call "gadgetPaper"
          [FormalRV.Shor.Program.GateLang.GExpr.var "d",
           FormalRV.Shor.Program.GateLang.GExpr.var "a",
           FormalRV.Shor.Program.GateLang.GExpr.var "n",
           FormalRV.Shor.Program.GateLang.GExpr.var "cb"]
          FormalRV.Shor.Program.GateLang.MapExpr.idM)).toBaseCom
          [] 4 [("d",0),("a",2),("n",2),("cb",3)] 0
      = some (gpChanN 4 0 2 2 3) := rfl

/-! ### §J-b THE PARSE — the basis functions the `assumes` prepares -/

theorem foldl_setAt_pairs (v : Nat) :
    ∀ (L : List (Nat × Nat)) (f : BasisFn) (w : Nat), (∀ p ∈ L, p.1 ≠ w) →
      (L.foldl (fun g p => setAt g p.1 (Nat.testBit v p.2)) f) w = f w
  | [],     _, _, _ => rfl
  | p :: t, f, w, h => by
      rw [List.foldl_cons, foldl_setAt_pairs v t _ w (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      show (if w == p.1 then _ else f w) = f w
      rw [if_neg (by simpa using Ne.symm (h p (by simp)))]

/-- ★★★★ **A WIRE OUTSIDE THE BAND IS UNTOUCHED BY THE BAND'S WRITE.** -/
theorem writeBits_of_not_mem (ws : List Nat) (v : Nat) (f : BasisFn) (w : Nat) (h : w ∉ ws) :
    writeBits ws v f w = f w := by
  refine foldl_setAt_pairs v ws.zipIdx f w (fun p hp => ?_)
  have hmap : ws.zipIdx.map Prod.fst = ws := by simp
  intro hcon
  exact h (by rw [← hmap]; exact hcon ▸ List.mem_map_of_mem hp)

theorem setAt_self (g : BasisFn) (u : Nat) (b : Bool) : setAt g u b u = b := by simp [setAt]

theorem setAt_ne (g : BasisFn) (u w : Nat) (b : Bool) (h : w ≠ u) : setAt g u b w = g w := by
  simp [setAt, h]

/-- ★★★★★★ **THE PROJECTOR FACT, ON A WHOLE `Ket.denote` LIST.**  Every leg of the parsed state
    reads `|0⟩` on a wire no leg writes — which is exactly what `gp_runN` demands. -/
theorem proj_false_on_denote_sum (dim w : Nat) (hw : w < dim) :
    ∀ (L : List (ℂ × BasisFn)), (∀ p ∈ L, p.2 w = false) →
      BaseUCom.proj w dim false * ((L.map (fun p => p.1 • f_to_vec dim p.2)).sum)
        = (L.map (fun p => p.1 • f_to_vec dim p.2)).sum
  | [],     _ => by rw [List.map_nil, List.sum_nil, Matrix.mul_zero]
  | p :: t, h => by
      have hp : BaseUCom.proj w dim false * f_to_vec dim p.2 = f_to_vec dim p.2 := by
        rw [proj_false_on_f_to_vec dim w hw, h p (by simp)]
        simp
      rw [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul, hp,
        proj_false_on_denote_sum dim w hw t (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-! ### §J-c THE ROW -/

section Row
variable (de : DefEnv) (F : Nat) (c : Ctx) (dim d a n cb : Nat)

/-- the ctx the `∀α` binder produces, then the `Σ`'s trip index. -/
noncomputable def gpAmpCtx (g : ℕ → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

theorem gp_bandD (g : ℕ → ℂ) (z : ℂ)
    (hd : c.lookupVar "d" = (d : ℂ)) (hn : c.lookupVar "n" = (n : ℂ)) :
    Band.wires de F (((gpAmpCtx c g).withVar "x" z))
        (Band.range .q (.var "d") (.add (.var "d") (.var "n")))
      = (List.range n).map (fun i => 0 + d + i) := by
  have hlD : (((gpAmpCtx c g).withVar "x" z) : Ctx).lookupVar "d" = (d : ℂ) := by
    simpa [gpAmpCtx, Ctx.withVar, Ctx.lookupVar] using hd
  have hlN : (((gpAmpCtx c g).withVar "x" z) : Ctx).lookupVar "n" = (n : ℂ) := by
    simpa [gpAmpCtx, Ctx.withVar, Ctx.lookupVar] using hn
  have hD : toN (SExpr.evalF de F ((gpAmpCtx c g).withVar "x" z) (SExpr.var "d")) = d :=
    FormalRV.QParamSpec.CorpusRail.valN_toN
      (FormalRV.QParamSpec.CorpusRail.valN_var _ _ _ _ _ hlD)
  have hH : toN (SExpr.evalF de F ((gpAmpCtx c g).withVar "x" z)
      ((SExpr.var "d").add (SExpr.var "n"))) = d + n :=
    FormalRV.QParamSpec.CorpusRail.valN_toN
      (FormalRV.QParamSpec.CorpusRail.valN_add _ _ _ _ _ d n
        (FormalRV.QParamSpec.CorpusRail.valN_var _ _ _ _ _ hlD)
        (FormalRV.QParamSpec.CorpusRail.valN_var _ _ _ _ _ hlN))
  show (List.range (toN (SExpr.evalF de F _ ((SExpr.var "d").add (SExpr.var "n")))
      - toN (SExpr.evalF de F _ (SExpr.var "d")))).map _ = _
  rw [hD, hH, Nat.add_sub_cancel_left]
  simp

theorem gp_bandA (g : ℕ → ℂ) (z : ℂ) (ha : c.lookupVar "a" = (a : ℂ)) :
    Band.wires de F (((gpAmpCtx c g).withVar "x" z)) (Band.one .q (.var "a")) = [0 + a] := by
  have hlA : (((gpAmpCtx c g).withVar "x" z) : Ctx).lookupVar "a" = (a : ℂ) := by
    simpa [gpAmpCtx, Ctx.withVar, Ctx.lookupVar] using ha
  show [0 + toN (SExpr.evalF de F _ (SExpr.var "a"))] = _
  rw [FormalRV.QParamSpec.CorpusRail.valN_toN
    (FormalRV.QParamSpec.CorpusRail.valN_var _ _ _ _ _ hlA)]

/-- ★★★★★ **THE ONE BASIS FUNCTION EACH TRIP PRODUCES.** -/
theorem gp_basisOf (g : ℕ → ℂ) (z : ℂ)
    (hd : c.lookupVar "d" = (d : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ)) :
    basisOf de F ((gpAmpCtx c g).withVar "x" z) gpW (fun _ => false)
      = setAt (writeBits ((List.range n).map (fun i => 0 + d + i))
          (toN (SExpr.evalF de F ((gpAmpCtx c g).withVar "x" z) (SExpr.var "x")))
          (fun _ => false)) (0 + a) false := by
  show (Band.wires de F ((gpAmpCtx c g).withVar "x" z) (Band.one .q (.var "a"))).foldl
        (fun h w => setAt h w false)
      (writeBits (Band.wires de F ((gpAmpCtx c g).withVar "x" z)
        (Band.range .q (.var "d") (.add (.var "d") (.var "n"))))
        (toN (SExpr.evalF de F ((gpAmpCtx c g).withVar "x" z) (.var "x"))) (fun _ => false)) = _
  rw [gp_bandD de F c d n g z hd hn, gp_bandA de F c a g z ha]
  rfl

/-- …and it reads `|0⟩` on the ancilla and on the record wire. -/
theorem gp_basis_zero_at (g : ℕ → ℂ) (z : ℂ) (w : Nat)
    (hd : c.lookupVar "d" = (d : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ))
    (hw : w = 0 + a ∨ (w ≠ 0 + a ∧ ∀ i, i < n → 0 + d + i ≠ w)) :
    basisOf de F ((gpAmpCtx c g).withVar "x" z) gpW (fun _ => false) w = false := by
  rw [gp_basisOf de F c d a n g z hd ha hn]
  rcases hw with h | ⟨h1, h2⟩
  · rw [h, setAt_self]
  · rw [setAt_ne _ _ _ _ h1]
    exact writeBits_of_not_mem _ _ _ _ (by
      intro hcon
      rcases List.mem_map.mp hcon with ⟨i, hi, hEq⟩
      exact h2 i (List.mem_range.mp hi) hEq)

/-- ★★★★★★ **EVERY LEG OF `gadgetPaper`'s PARSED STATE IS ONE `basisOf`.**
    ⚠ Stated as MEMBERSHIP, not as the list: nothing here has to evaluate the `Σ` bound, so the
    row does not carry a `2^n` hypothesis it does not need. -/
theorem gp_denote_mem (g : ℕ → ℂ) :
    ∀ p ∈ Ket.denote de F (gpAmpCtx c g) gpKet (fun _ => false),
      ∃ z : ℂ, p.2 = basisOf de F ((gpAmpCtx c g).withVar "x" z) gpW (fun _ => false) := by
  intro p hp
  have hp' : p ∈ Ket.denote de F (gpAmpCtx c g)
      (Ket.sum "x" (SExpr.pow (.lit 2) (.var "n"))
        (Ket.smul (SExpr.amp "α" (.var "x")) (Ket.w gpW))) (fun _ => false) := hp
  rw [Ket.denote] at hp'
  rcases List.mem_flatMap.mp hp' with ⟨z, _, hz⟩
  refine ⟨z, ?_⟩
  have hsing : Ket.denote de F ((gpAmpCtx c g).withVar "x" z)
      (Ket.smul (SExpr.amp "α" (.var "x")) (Ket.w gpW)) (fun _ => false)
      = [(SExpr.evalF de F ((gpAmpCtx c g).withVar "x" z) (SExpr.amp "α" (.var "x")) * 1,
          basisOf de F ((gpAmpCtx c g).withVar "x" z) gpW (fun _ => false))] := by
    show (Writer.denote de F ((gpAmpCtx c g).withVar "x" z) gpW (fun _ => false)).map
        (fun q : ℂ × BasisFn =>
          (SExpr.evalF de F ((gpAmpCtx c g).withVar "x" z) (SExpr.amp "α" (.var "x")) * q.1,
            q.2)) = _
    rw [denote_singleton_of_isBasis de F _ gpW gpW_isBasis (fun _ => false)]
    rfl
  rw [hsing] at hz
  rw [List.mem_singleton.mp hz]

/-- ★★★★★ **AND EVERY WIRE THE `ensures` NAMES IS IN THE DATA BAND OR IS THE ANCILLA.** -/
theorem gp_wires_mem (g : ℕ → ℂ) (w : Nat) (hw : w ∈ Ket.wires de F (gpAmpCtx c g) gpKet) :
    ∃ z : ℂ, w ∈ Band.wires de F ((gpAmpCtx c g).withVar "x" z)
          (Band.range .q (.var "d") (.add (.var "d") (.var "n")))
        ++ Band.wires de F ((gpAmpCtx c g).withVar "x" z) (Band.one .q (.var "a")) := by
  have hw' : w ∈ Ket.wires de F (gpAmpCtx c g)
      (Ket.sum "x" (SExpr.pow (.lit 2) (.var "n"))
        (Ket.smul (SExpr.amp "α" (.var "x")) (Ket.w gpW))) := hw
  rw [Ket.wires] at hw'
  rcases List.mem_flatMap.mp hw' with ⟨z, _, hz⟩
  exact ⟨z, hz⟩

/-- ★★★★★★ **THE RECORD WIRE IS FORGOTTEN BY THE `ensures`** — computed from the PARSE, at
    generic `n` and generic `dim`. -/
theorem gp_restWires_mem (g : ℕ → ℂ)
    (hd : c.lookupVar "d" = (d : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ))
    (hcbdim : cb < dim) (hcba : cb ≠ 0 + a) (hcbd : ∀ i, i < n → 0 + d + i ≠ cb) :
    cb ∈ restWires dim (Ket.wires de F (gpAmpCtx c g) gpKet) := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hcbdim, ?_⟩
  simp only [decide_eq_true_eq]
  intro hcon
  rcases gp_wires_mem de F c g cb hcon with ⟨z, hz⟩
  rw [gp_bandD de F c d n g z hd hn, gp_bandA de F c a g z ha] at hz
  rcases List.mem_append.mp hz with h1 | h1
  · rcases List.mem_map.mp h1 with ⟨i, hi, hEq⟩
    exact hcbd i (List.mem_range.mp hi) hEq
  · exact hcba (List.mem_singleton.mp h1)

end Row

/-- ★★★★★★ **`gadgetPaper` MEETS THE CORRECTED `| none =>` ARM, AT EVERY `n`.**

The row the full `dim`-wide equality made FALSE — measured off by `9.36e-01` on the record wire —
is TRUE as a marginal, and this is its proof, at GENERIC `n`, `d`, `a`, `cb` and `dim`.

★ NOTHING HERE EVALUATES AN AMPLITUDE.  `gp_runN` is stated at an arbitrary vector in the ancilla-
and-record-zero subspace, and the parsed `Σ x < 2^n . α(x) · …` lands in it whatever `α` is —
which is why the `∀α` binder costs one `intro`. -/
theorem gadgetPaper_stab_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim d a n cb : Nat)
    (hd : c.lookupVar "d" = (d : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ))
    (hadim : a < dim) (hcbdim : cb < dim) (hacb : a ≠ cb)
    (hne : ∀ i, i < n → d + i ≠ a) (hnc : ∀ i, i < n → d + i ≠ cb)
    (hlt : ∀ i, i < n → d + i < dim) :
    specTripleStabilises gadgetPaperReq de F c dim (gpChanN dim d a n cb) := by
  show ∀ g : ℕ → ℂ,
    satisfiesKetStab de F (gpAmpCtx c g) dim gpKet
      (c_eval (gpChanN dim d a n cb)
        (Ket.toVec de F (gpAmpCtx c g) dim gpKet
          * (Ket.toVec de F (gpAmpCtx c g) dim gpKet)ᴴ))
  intro g
  -- the parsed state reads |0> on the ancilla and on the record wire
  have hzero : ∀ w : Nat, (w = 0 + a ∨ (w ≠ 0 + a ∧ ∀ i, i < n → 0 + d + i ≠ w)) → w < dim →
      BaseUCom.proj w dim false * Ket.toVec de F (gpAmpCtx c g) dim gpKet
        = Ket.toVec de F (gpAmpCtx c g) dim gpKet := by
    intro w hw hwd
    show BaseUCom.proj w dim false
        * ((Ket.denote de F (gpAmpCtx c g) gpKet (fun _ => false)).map
            (fun p : ℂ × BasisFn => p.1 • f_to_vec dim p.2)).sum = _
    refine proj_false_on_denote_sum dim w hwd _ (fun p hp => ?_)
    rcases gp_denote_mem de F c g p hp with ⟨z, hz⟩
    rw [hz]
    exact gp_basis_zero_at de F c d a n g z w hd ha hn hw
  have hPv := hzero a (Or.inl (by omega)) hadim
  have hQv := hzero cb (Or.inr ⟨by omega, fun i hi => by
      have := hnc i hi; omega⟩) hcbdim
  refine satisfiesKetStab_of_two_branches de F (gpAmpCtx c g) dim gpKet cb _
    ((2:ℂ)⁻¹ • (Ket.toVec de F (gpAmpCtx c g) dim gpKet
      * (Ket.toVec de F (gpAmpCtx c g) dim gpKet)ᴴ))
    (gp_restWires_mem de F c dim d a n cb g hd ha hn hcbdim
      (by omega) (fun i hi => by have := hnc i hi; omega)) ?_ ?_
  · rw [gp_runN dim d a n cb hadim hcbdim hacb hne hnc hlt _ hPv hQv]
  · rw [← add_smul, show ((2:ℂ)⁻¹ + (2:ℂ)⁻¹) = 1 by norm_num, one_smul]

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `gadgetPaper_stab_correct` carries nine hypotheses and an
    unsatisfiable set would make it prove nothing while going green.  At `d = 0, a = 1, n = 1,
    cb = 2, dim = 3` — the smallest instantiation the block's own `requires` admits — all nine
    are discharged, and the channel is the one `gp_lower_pin1` pins to the corpus by `rfl`. -/
theorem gadgetPaper_row_is_satisfiable (de : DefEnv) (F : Nat) :
    specTripleStabilises gadgetPaperReq de F
      { vars := [("d", ((0 : Nat) : ℂ)), ("a", ((1 : Nat) : ℂ)),
                 ("n", ((1 : Nat) : ℂ)), ("cb", ((2 : Nat) : ℂ))] } 3
      (gpChanN 3 0 1 1 2) :=
  gadgetPaper_stab_correct de F _ 3 0 1 1 2 rfl rfl rfl
    (by omega) (by omega) (by omega)
    (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega)

/-- ★★★★★★ **AND THE ROW IS ABOUT THE CORPUS'S CIRCUIT, NOT A HAND-BUILT ONE.** -/
theorem gadgetPaper_row_is_about_the_corpus_circuit :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("d",0),("a",1),("n",1),("cb",2)]
        (Circ.call "gadgetPaper"
          [FormalRV.Shor.Program.GateLang.GExpr.var "d",
           FormalRV.Shor.Program.GateLang.GExpr.var "a",
           FormalRV.Shor.Program.GateLang.GExpr.var "n",
           FormalRV.Shor.Program.GateLang.GExpr.var "cb"]
          FormalRV.Shor.Program.GateLang.MapExpr.idM)).toBaseCom
          [] 3 [("d",0),("a",1),("n",1),("cb",2)] 0
      = some (gpChanN 3 0 1 1 2)
    ∧ ∀ de F, specTripleStabilises gadgetPaperReq de F
        { vars := [("d", ((0 : Nat) : ℂ)), ("a", ((1 : Nat) : ℂ)),
                   ("n", ((1 : Nat) : ℂ)), ("cb", ((2 : Nat) : ℂ))] } 3 (gpChanN 3 0 1 1 2) :=
  ⟨gp_lower_pin1, gadgetPaper_row_is_satisfiable⟩


/-! ## §K ⚠⚠⚠ THE NEGATIVE CONTROL — THE **STRICT** ARM IS FALSE OF THIS VERY CHANNEL

A row that passed BOTH arms would prove the change bought nothing.  This is not a numerical
measurement: it is a theorem that `gadgetPaper`'s channel CANNOT satisfy `specTriple`'s current
`| none =>` line on any non-zero input, at every `n`. -/

theorem uc_eval_X_sq (dim cb : Nat) (hcb : cb < dim) :
    uc_eval (BaseUCom.X cb : BaseUCom dim) * uc_eval (BaseUCom.X cb : BaseUCom dim) = 1 := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.mul_assoc, f_to_vec_X_uc_eval dim cb hcb, f_to_vec_X_uc_eval dim cb hcb,
    update_eq, update_idem, Bool.not_not, update_self, Matrix.one_mul]

theorem outer_eq_zero (dim : Nat) (w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (h : w * wᴴ = 0) :
    w = 0 := by
  ext i j
  have hii : (w * wᴴ) i i = 0 := by rw [h]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply] at hii
  have hz : w i 0 * (starRingEnd ℂ) (w i 0) = 0 := hii
  rw [Complex.mul_conj] at hz
  have : Complex.normSq (w i 0) = 0 := by exact_mod_cast hz
  have hw0 : w i 0 = 0 := by
    simpa using (Complex.normSq_eq_zero.mp this)
  rw [Fin.eq_zero j]
  simpa using hw0

/-- ★★★★★★ **THE ROW IS NOT SATISFIED BY THE OLD ARM.**  If it were, the record wire would have to
    come back at `|0⟩` — and the run leaves it maximally mixed.  ⇒ the corrected arm is not a
    weakening for convenience: it is the only arm this block can meet, and the block is the
    corpus's own `01_primer.prog` text. -/
theorem gp_strict_arm_is_false (dim d a n cb : Nat) (ha : a < dim) (hcb : cb < dim) (hacb : a ≠ cb)
    (hne : ∀ i, i < n → d + i ≠ a) (hnc : ∀ i, i < n → d + i ≠ cb)
    (hlt : ∀ i, i < n → d + i < dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hPv : BaseUCom.proj a dim false * v = v)
    (hQv : BaseUCom.proj cb dim false * v = v)
    (hv : v ≠ 0) :
    c_eval (gpChanN dim d a n cb) (v * vᴴ) ≠ v * vᴴ := by
  intro heq
  rw [gp_runN dim d a n cb ha hcb hacb hne hnc hlt v hPv hQv] at heq
  -- both branches carry half the weight, so the record flip must be invisible
  have hflip : uc_eval (BaseUCom.X cb : BaseUCom dim) * (v * vᴴ)
      * uc_eval (BaseUCom.X cb : BaseUCom dim) = v * vᴴ := by
    have h2 : (2:ℂ)⁻¹ • (pad_u dim cb σx * (v * vᴴ) * pad_u dim cb σx)
        = (2:ℂ)⁻¹ • (v * vᴴ) := by
      have := heq
      rw [Matrix.mul_smul, Matrix.smul_mul] at this
      have h3 : (2:ℂ)⁻¹ • (v * vᴴ) + (2:ℂ)⁻¹ • (pad_u dim cb σx * (v * vᴴ) * pad_u dim cb σx)
          = (2:ℂ)⁻¹ • (v * vᴴ) + (2:ℂ)⁻¹ • (v * vᴴ) := by
        rw [this, ← add_smul, show ((2:ℂ)⁻¹ + (2:ℂ)⁻¹) = 1 by norm_num, one_smul]
      exact add_left_cancel h3
    have h4 := congrArg (fun M : Square dim => (2:ℂ) • M) h2
    simp only [smul_smul, show (2:ℂ) * (2:ℂ)⁻¹ = 1 by norm_num, one_smul] at h4
    rw [uc_eval_X_eq]
    exact h4
  -- but the record wire is at |0> on `v` and at |1> on `X_cb v`, so they cannot be equal
  have hQ1v : BaseUCom.proj cb dim true * v = 0 := by
    have h := congrArg (fun M : Square dim => M * v) (O6 dim cb hcb)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hQv] at h
  have hQ1u : BaseUCom.proj cb dim true * (uc_eval (BaseUCom.X cb : BaseUCom dim) * v)
      = uc_eval (BaseUCom.X cb : BaseUCom dim) * v := by
    have h := congrArg (fun M : Square dim => M * v) (O4 dim cb hcb)
    simp only [Matrix.mul_assoc] at h
    rwa [hQv] at h
  have hzero : v * vᴴ = 0 := by
    have h := congrArg (fun M : Square dim => BaseUCom.proj cb dim true * M) hflip
    simp only at h
    have hL : BaseUCom.proj cb dim true * (uc_eval (BaseUCom.X cb : BaseUCom dim) * (v * vᴴ)
        * uc_eval (BaseUCom.X cb : BaseUCom dim)) = v * vᴴ := by
      rw [← outer_of_mul dim _ (Xw_conjTranspose dim cb) v, ← Matrix.mul_assoc, hQ1u,
        outer_of_mul dim _ (Xw_conjTranspose dim cb) v, hflip]
    rw [hL, show BaseUCom.proj cb dim true * (v * vᴴ) = 0 from
      by rw [← Matrix.mul_assoc, hQ1v, Matrix.zero_mul]] at h
    exact h
  exact hv (outer_eq_zero dim v hzero)

end FormalRV.QParamSpec.StabArm

/-! ## §L KERNEL GATES — every declaration this file ships, by `#print axioms`. -/
#print axioms FormalRV.QParamSpec.StabArm.parAt
#print axioms FormalRV.QParamSpec.StabArm.parAt_update_of_ne
#print axioms FormalRV.QParamSpec.StabArm.cxU
#print axioms FormalRV.QParamSpec.StabArm.rzU
#print axioms FormalRV.QParamSpec.StabArm.cxU_zero
#print axioms FormalRV.QParamSpec.StabArm.cxU_succ
#print axioms FormalRV.QParamSpec.StabArm.rzU_zero
#print axioms FormalRV.QParamSpec.StabArm.rzU_succ
#print axioms FormalRV.QParamSpec.StabArm.cxU_basis
#print axioms FormalRV.QParamSpec.StabArm.exp_neg_pi
#print axioms FormalRV.QParamSpec.StabArm.rzU_basis
#print axioms FormalRV.QParamSpec.StabArm.cxCom
#print axioms FormalRV.QParamSpec.StabArm.rzCom
#print axioms FormalRV.QParamSpec.StabArm.cxCom_succ
#print axioms FormalRV.QParamSpec.StabArm.rzCom_succ
#print axioms FormalRV.QParamSpec.StabArm.cxCom_pure
#print axioms FormalRV.QParamSpec.StabArm.rzCom_pure
#print axioms FormalRV.QParamSpec.StabArm.h2
#print axioms FormalRV.QParamSpec.StabArm.sqrt2_sq
#print axioms FormalRV.QParamSpec.StabArm.h2_sq
#print axioms FormalRV.QParamSpec.StabArm.h2_def
#print axioms FormalRV.QParamSpec.StabArm.h2_star
#print axioms FormalRV.QParamSpec.StabArm.O1
#print axioms FormalRV.QParamSpec.StabArm.O2
#print axioms FormalRV.QParamSpec.StabArm.O3
#print axioms FormalRV.QParamSpec.StabArm.O4
#print axioms FormalRV.QParamSpec.StabArm.O5
#print axioms FormalRV.QParamSpec.StabArm.O6
#print axioms FormalRV.QParamSpec.StabArm.O7
#print axioms FormalRV.QParamSpec.StabArm.σx_conjTranspose
#print axioms FormalRV.QParamSpec.StabArm.uc_eval_X_eq
#print axioms FormalRV.QParamSpec.StabArm.Xw_conjTranspose
#print axioms FormalRV.QParamSpec.StabArm.proj_conjTranspose
#print axioms FormalRV.QParamSpec.StabArm.outer_smul
#print axioms FormalRV.QParamSpec.StabArm.outer_of_mul
#print axioms FormalRV.QParamSpec.StabArm.c_eval_meas_pure1
#print axioms FormalRV.QParamSpec.StabArm.c_eval_meas_pure2
#print axioms FormalRV.QParamSpec.StabArm.gpChanN
#print axioms FormalRV.QParamSpec.StabArm.gp_runN
#print axioms FormalRV.QParamSpec.StabArm.resetAt
#print axioms FormalRV.QParamSpec.StabArm.resetChain
#print axioms FormalRV.QParamSpec.StabArm.forgetRest
#print axioms FormalRV.QParamSpec.StabArm.forgetRest_nil
#print axioms FormalRV.QParamSpec.StabArm.forgetRest_cons
#print axioms FormalRV.QParamSpec.StabArm.σx_proj1_σx
#print axioms FormalRV.QParamSpec.StabArm.proj0_σx_eq
#print axioms FormalRV.QParamSpec.StabArm.σx_proj0_eq
#print axioms FormalRV.QParamSpec.StabArm.proj_eq_pad
#print axioms FormalRV.QParamSpec.StabArm.c_eval_resetAt
#print axioms FormalRV.QParamSpec.StabArm.pad_sandwich
#print axioms FormalRV.QParamSpec.StabArm.resetAt_blind_to_X
#print axioms FormalRV.QParamSpec.StabArm.resetAt_of_support
#print axioms FormalRV.QParamSpec.StabArm.forgetRest_of_support
#print axioms FormalRV.QParamSpec.StabArm.pure_flip
#print axioms FormalRV.QParamSpec.StabArm.resetAt_comm_X
#print axioms FormalRV.QParamSpec.StabArm.forgetRest_blind_mem
#print axioms FormalRV.QParamSpec.StabArm.satisfiesKetStab
#print axioms FormalRV.QParamSpec.StabArm.satisfiesKetStab_eq_full
#print axioms FormalRV.QParamSpec.StabArm.specTripleStabilises
#print axioms FormalRV.QParamSpec.StabArm.underBinders_mono
#print axioms FormalRV.QParamSpec.StabArm.specTripleStabilises_of_specTriple
#print axioms FormalRV.QParamSpec.StabArm.triple_stab_fails_without_assumes
#print axioms FormalRV.QParamSpec.StabArm.specTripleStab_of_conjugation
#print axioms FormalRV.QParamSpec.StabArm.specTripleStab_of_phase_eigen
#print axioms FormalRV.QParamSpec.StabArm.nparH_stab_row
#print axioms FormalRV.QParamSpec.StabArm.satisfiesKetStab_of_two_branches
#print axioms FormalRV.QParamSpec.StabArm.pure_diag_one
#print axioms FormalRV.QParamSpec.StabArm.pure_ne_zero
#print axioms FormalRV.QParamSpec.StabArm.pure_flip_ne
#print axioms FormalRV.QParamSpec.StabArm.forgetRest_blind_to_an_unnamed_wire
#print axioms FormalRV.QParamSpec.StabArm.forgetRest_sees_a_named_wire
#print axioms FormalRV.QParamSpec.StabArm.gpW
#print axioms FormalRV.QParamSpec.StabArm.gpKet
#print axioms FormalRV.QParamSpec.StabArm.gpW_isBasis
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaper_binders
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaper_assumes_shape
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaper_ensures_shape
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaper_ensures_is_not_a_writer
#print axioms FormalRV.QParamSpec.StabArm.gp_lower_pin1
#print axioms FormalRV.QParamSpec.StabArm.gp_lower_pin2
#print axioms FormalRV.QParamSpec.StabArm.foldl_setAt_pairs
#print axioms FormalRV.QParamSpec.StabArm.writeBits_of_not_mem
#print axioms FormalRV.QParamSpec.StabArm.setAt_self
#print axioms FormalRV.QParamSpec.StabArm.setAt_ne
#print axioms FormalRV.QParamSpec.StabArm.proj_false_on_denote_sum
#print axioms FormalRV.QParamSpec.StabArm.gpAmpCtx
#print axioms FormalRV.QParamSpec.StabArm.gp_bandD
#print axioms FormalRV.QParamSpec.StabArm.gp_bandA
#print axioms FormalRV.QParamSpec.StabArm.gp_basisOf
#print axioms FormalRV.QParamSpec.StabArm.gp_basis_zero_at
#print axioms FormalRV.QParamSpec.StabArm.gp_denote_mem
#print axioms FormalRV.QParamSpec.StabArm.gp_wires_mem
#print axioms FormalRV.QParamSpec.StabArm.gp_restWires_mem
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaper_stab_correct
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaper_row_is_satisfiable
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaper_row_is_about_the_corpus_circuit
#print axioms FormalRV.QParamSpec.StabArm.uc_eval_X_sq
#print axioms FormalRV.QParamSpec.StabArm.outer_eq_zero
#print axioms FormalRV.QParamSpec.StabArm.gp_strict_arm_is_false
#print axioms FormalRV.QParamSpec.StabArm.gadgetPaperReq

/-- ⚠ ANTI-DRIFT: this file's `qparmspec_def` and the lane's (`CorpusPrimer.gadgetPaperReq`,
    added in 36e5c2c0) are the SAME parsed block, by `rfl`.  Two `qparmspec_def`s of one block are
    harmless only while this holds; if the `.prog` gains a second `gadgetPaper` this goes RED. -/
theorem gadgetPaperReq_is_the_lane_one :
    FormalRV.QParamSpec.StabArm.gadgetPaperReq
      = FormalRV.QParamSpec.CorpusPrimer.gadgetPaperReq := rfl

#print axioms gadgetPaperReq_is_the_lane_one
