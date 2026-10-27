import FormalRV.Descent.Passes.RotBlock
import FormalRV.Descent.Passes.ExactQuat
import FormalRV.Descent.Passes.CliffordT.CliffordTCerts

/-!
# A certified Clifford+T synthesis policy

`ctPolicy` realises a ground synthesis request, a rotation by `±π/2^e` about a Pauli axis `P`:

- for `e ≤ 3`, exactly, by the block of the rotation itself (T, S and Pauli templates);
- for `4 ≤ e ≤ 32`, by the block of a Clifford+T word (`CliffordTCerts`) about `P`, a Pauli `Q` on
  `P`'s first wire that anticommutes with it, and `Y = iQP`;
- otherwise, by nothing (truncation).

`ct_cert`: the policy is certified (`SynthCert`) with `ctEps`: `0` for `e ≤ 3`, the word's
checked bound (at most `10⁻⁹`) for `4 ≤ e ≤ 32`, and `2·|sin θ|·(|sin θ| + |cos θ|)` beyond.  The words' errors come
from `ExactQuat.WordCert.bound`, whose certificates the kernel checks (`CertsOK`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.CliffordT

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)
open FormalRV.QParamSpecPPM.GateDictionary (pauliMatrix)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.PauliRotation (rotOf)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Descent.Passes
open FormalRV.Descent.Passes.PauliQuat
open FormalRV.Descent.Passes.ExactQuat
open FormalRV.Descent.Passes.CliffordTCerts (cert gammaCert)
open Matrix
open scoped ComplexOrder

/-! ## The cyclic Pauli triples -/

/-- The Pauli after `σ` in the cycle `Z → X → Y → Z`. -/
def nextKind : PKind → PKind
  | .z => .x
  | .x => .y
  | .y => .z

/-- The third Pauli, `i·τ·σ`. -/
def thirdKind : PKind → PKind
  | .z => .y
  | .x => .z
  | .y => .x

theorem pauli_sq (k : PKind) : pauliMatrix k * pauliMatrix k = 1 := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_anti (k : PKind) :
    pauliMatrix k * pauliMatrix (nextKind k) = -(pauliMatrix (nextKind k) * pauliMatrix k) := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, nextKind, σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_third (k : PKind) :
    Complex.I • (pauliMatrix (nextKind k) * pauliMatrix k) = pauliMatrix (thirdKind k) := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, nextKind, thirdKind, σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_herm (k : PKind) : (pauliMatrix k)ᴴ = pauliMatrix k :=
  pauliMatrix_conjTranspose k

variable {dim : Nat}

/-! ## The pair of a request axis -/

/-- The pair `P = pad_u j σ · R`, `Q = pad_u j (next σ)`, with `R` off wire `j`. -/
noncomputable def mkPair (j : Nat) (hj : j < dim) (k : PKind) (R : Square dim)
    (hP : (pad_u dim j (pauliMatrix k) * R)ᴴ = pad_u dim j (pauliMatrix k) * R)
    (hPP : (pad_u dim j (pauliMatrix k) * R) * (pad_u dim j (pauliMatrix k) * R) = 1)
    (hRc : ∀ V, R * pad_u dim j V = pad_u dim j V * R) : Pair dim where
  P := pad_u dim j (pauliMatrix k) * R
  Q := pad_u dim j (pauliMatrix (nextKind k))
  hP := hP
  hQ := by rw [pad_u_conjTranspose, pauli_herm]
  PP := hPP
  QQ := by rw [pad_u_mul_pad_u, pauli_sq, pad_u_one hj]
  anti := by
    rw [Matrix.mul_assoc, hRc, ← Matrix.mul_assoc, pad_u_mul_pad_u, pauli_anti,
      ← Matrix.mul_assoc, pad_u_mul_pad_u]
    rw [show -(pauliMatrix (nextKind k) * pauliMatrix k) =
        (-1 : ℂ) • (pauliMatrix (nextKind k) * pauliMatrix k) by simp, pad_u_smul]
    simp [Matrix.neg_mul]

theorem mkPair_P (j : Nat) (hj : j < dim) (k : PKind) (R : Square dim) (hP hPP hRc) :
    (mkPair j hj k R hP hPP hRc).P = pad_u dim j (pauliMatrix k) * R := rfl

theorem mkPair_Q (j : Nat) (hj : j < dim) (k : PKind) (R : Square dim) (hP hPP hRc) :
    (mkPair j hj k R hP hPP hRc).Q = pad_u dim j (pauliMatrix (nextKind k)) := rfl

theorem mkPair_Y (j : Nat) (hj : j < dim) (k : PKind) (R : Square dim) (hP hPP hRc) :
    (mkPair j hj k R hP hPP hRc).Y = pad_u dim j (pauliMatrix (thirdKind k)) * R := by
  simp only [Pair.Y, mkPair]
  rw [← Matrix.mul_assoc, pad_u_mul_pad_u, ← Matrix.smul_mul, ← pad_u_smul, pauli_third]

/-! ## Words about a request axis -/

/-- The axis of a word item, for a request axis `f :: rest`. -/
def itemAxis (f : PFactorS) (rest : List PFactorS) : Ax → List PFactorS
  | .p => f :: rest
  | .q => [{ f with kind := nextKind f.kind }]
  | .y => { f with kind := thirdKind f.kind } :: rest

def itemRot (f : PFactorS) (rest : List PFactorS) (it : ExactQuat.Item) : RotSym :=
  ⟨it.neg, .lit it.k, itemAxis f rest it.ax⟩

def wordRots (w : WordCert) (f : PFactorS) (rest : List PFactorS) : List RotSym :=
  w.items.map (itemRot f rest)

/-! ## The policy -/

/-- What the policy does with a request. -/
inductive Mode
  | phase
  | exact
  | word (w : WordCert) (f : PFactorS) (rest : List PFactorS)
  | drop

def mode (q : Synthesis.Request) : Mode :=
  match q.axis with
  | [] => .phase
  | f :: rest =>
    match q.exp with
    | .lit e =>
      if e ≤ 3 then .exact else
        match cert e q.neg with
        | some w => .word w f rest
        | none => .drop
    | _ => .drop

/-- ★ **The Clifford+T synthesis policy.** -/
def ctPolicy (ae : ArrEnv) : Synthesis.Policy := fun q ↦
  match mode q with
  | .phase => some .nop
  | .exact => some (blockBody ae [reqRot q])
  | .word w f rest => some (blockBody ae (wordRots w f rest))
  | .drop => some .nop

/-- ★ **Its error per request.** -/
noncomputable def ctEps (ae : ArrEnv) (q : Synthesis.Request) : ℝ :=
  match mode q with
  | .phase => 0
  | .exact => 0
  | .word w _ _ => (w.eps : ℝ)
  | .drop => truncEps ae q

/-- The kernel-checked certificates of the word table. -/
def CertsOK : Prop :=
  ∀ e neg w, cert e neg = some w → w.e = e ∧ w.neg = neg ∧ w.check gammaCert = true

/-! ## The request's pair -/

section Request

variable {ae : ArrEnv} {off : Nat}

theorem wire_kind (f : PFactorS) (k : PKind) :
    wire [] ae off { f with kind := k } = wire [] ae off f := rfl

/-- The padded Pauli product of an axis. -/
noncomputable def pads (ae : ArrEnv) (off : Nat) (L : List PFactorS) :
    List (Nat × Matrix (Fin 2) (Fin 2) ℂ) :=
  L.map (fun f ↦ (wire [] ae off f, pauliMatrix f.kind))

theorem axisPads_eq (q : Synthesis.Request) : axisPads ae off q = pads ae off q.axis := rfl

theorem dataAxis_itemAxis {D : Nat} {f : PFactorS} {rest : List PFactorS}
    (h : DataAxis D [] ae off (f :: rest)) : ∀ a, DataAxis D [] ae off (itemAxis f rest a)
  | .p => h
  | .q => ⟨fun g hg ↦ by
        simp only [itemAxis, List.mem_singleton] at hg; subst hg; exact h.quantum f (by simp),
      by simp [itemAxis],
      fun g hg ↦ by
        simp only [itemAxis, List.mem_singleton] at hg; subst hg
        rw [wire_kind]; exact h.bounded f (by simp)⟩
  | .y => ⟨fun g hg ↦ by
        simp only [itemAxis, List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact h.quantum f (by simp)
        · exact h.quantum g (by simp [hg]),
      by simpa [itemAxis, wire_kind] using h.distinct,
      fun g hg ↦ by
        simp only [itemAxis, List.mem_cons] at hg
        rcases hg with rfl | hg
        · rw [wire_kind]; exact h.bounded f (by simp)
        · exact h.bounded g (by simp [hg])⟩

variable {D : Nat} (hD : D ≤ dim) (q : Synthesis.Request) (f : PFactorS) (rest : List PFactorS)
  (hq : q.axis = f :: rest) (hax : DataAxis D [] ae off q.axis)

include hD hq hax in
theorem request_P : padProd (dim := dim) (axisPads ae off q) =
    pad_u dim (wire [] ae off f) (pauliMatrix f.kind) * padProd (pads ae off rest) := by
  rw [axisPads_eq, hq]
  simp [pads, padProd, List.map_cons, List.prod_cons]

include hD hq hax in
theorem request_Rc : ∀ V, padProd (dim := dim) (pads ae off rest) * pad_u dim (wire [] ae off f) V =
    pad_u dim (wire [] ae off f) V * padProd (pads ae off rest) := by
  intro V
  refine padProd_comm _ V _ (fun p hp ↦ ?_)
  simp only [pads, List.mem_map] at hp
  obtain ⟨g, hg, rfl⟩ := hp
  have hd := hax.distinct
  rw [hq] at hd
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
  exact fun h ↦ hd.1 ⟨g, hg, h⟩

/-- ★ **The pair of a request axis.** -/
noncomputable def requestPair : Pair dim :=
  mkPair (wire [] ae off f) (by have := hax.bounded f (by rw [hq]; simp); omega) f.kind
    (padProd (pads ae off rest))
    (by rw [← request_P hD q f rest hq hax]; exact axis_herm hax)
    (by rw [← request_P hD q f rest hq hax]; exact axis_invol hD hax)
    (request_Rc hD q f rest hq hax)

theorem requestPair_P : (requestPair hD q f rest hq hax).P = padProd (axisPads ae off q) :=
  (request_P hD q f rest hq hax).symm

end Request

/-! ## The word's unitary -/

theorem wordMat_cons (X : Pair dim) (it : ExactQuat.Item) (items : List ExactQuat.Item) :
    wordMat X (it :: items) = wordMat X items * Item.mat X it := by
  have key : ∀ (L : List ExactQuat.Item) (A B : Square dim),
      L.foldl (fun acc j ↦ Item.mat X j * acc) (A * B) =
        L.foldl (fun acc j ↦ Item.mat X j * acc) A * B := by
    intro L
    induction L with
    | nil => intro A B; rfl
    | cons j L ih => intro A B; simp only [List.foldl_cons, ← Matrix.mul_assoc, ih]
  simp only [wordMat, List.foldl_cons]
  rw [show Item.mat X it * 1 = 1 * Item.mat X it by simp, key]

section Word

variable {ae : ArrEnv} {off D : Nat} (hD : D ≤ dim) (q : Synthesis.Request) (f : PFactorS)
  (rest : List PFactorS) (hq : q.axis = f :: rest) (hax : DataAxis D [] ae off q.axis)

theorem item_theta (it : ExactQuat.Item) :
    ((reqRot (rotReq (itemRot f rest it))).eval [] ae off).theta = it.theta := by
  simp [reqRot_rotReq, itemRot, RotSym.eval, FormalRV.Descent.AngleDepth.RotN.theta,
    FormalRV.Descent.AngleDepth.RAngleN.val, Item.theta, nexpr_eval]

include hD hq hax in
theorem item_reqU (it : ExactQuat.Item) :
    reqU dim ae off (rotReq (itemRot f rest it)) =
      Item.mat (requestPair hD q f rest hq hax) it := by
  have hax' : DataAxis D [] ae off (rotReq (itemRot f rest it)).axis :=
    dataAxis_itemAxis (hq ▸ hax) it.ax
  rw [reqU_eq hD hax', item_theta]
  simp only [Item.mat]
  congr 1
  rw [axisPads_eq]
  cases hax2 : it.ax <;>
    simp [Item.axis, requestPair, mkPair_P, mkPair_Q, mkPair_Y, rotReq, itemRot, itemAxis, pads,
      padProd, hax2, wire_kind]

include hD hq hax in
theorem wordRots_U (w : WordCert) :
    rotsU dim ae off (wordRots w f rest) = wordMat (requestPair hD q f rest hq hax) w.items := by
  simp only [wordRots]
  induction w.items with
  | nil => simp [rotsU_nil, wordMat]
  | cons it items ih =>
    rw [List.map_cons, rotsU_cons, ih, item_reqU hD q f rest hq hax, wordMat_cons]

end Word

/-! ## The modes -/

theorem mode_phase {q : Synthesis.Request} (h : mode q = .phase) : q.axis = [] := by
  unfold mode at h
  split at h
  · assumption
  · split at h
    · split_ifs at h
      split at h <;> simp at h
    · simp at h

theorem mode_exact {q : Synthesis.Request} (h : mode q = .exact) :
    ∃ e, q.exp = .lit e ∧ e ≤ 3 := by
  unfold mode at h
  split at h
  · simp at h
  · split at h
    · rename_i e he
      split_ifs at h with h3
      · exact ⟨e, he, h3⟩
      · split at h <;> simp at h
    · simp at h

theorem mode_word {q : Synthesis.Request} {w : WordCert} {f : PFactorS} {rest : List PFactorS}
    (h : mode q = .word w f rest) :
    ∃ e, q.exp = .lit e ∧ cert e q.neg = some w ∧ q.axis = f :: rest := by
  unfold mode at h
  split at h
  · simp at h
  · rename_i f' rest' hax
    split at h
    · rename_i e he
      split_ifs at h with h3
      split at h
      · rename_i w' hc
        simp only [Mode.word.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨e, he, hc, hax⟩
      · simp at h
    · simp at h

theorem check_items {g : GammaCert} {w : WordCert} (h : w.check g = true) :
    ∀ it ∈ w.items, it.ok = true := by
  simp only [WordCert.check, Bool.and_eq_true, List.all_eq_true, and_assoc] at h
  exact h.2.1

theorem check_eps_nonneg {g : GammaCert} {w : WordCert} (h : w.check g = true) :
    (0 : ℝ) ≤ (w.eps : ℝ) := by
  simp only [WordCert.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ht, he, -⟩ := h
  have : (0 : ℚ) ≤ w.eps := by
    simp only [WordCert.eps]
    have : 0 < 1 / w.t := by positivity
    positivity
  exact_mod_cast this

/-! ## The certificate -/

variable (genv : PPMGadgetEnv) (ae : ArrEnv) (D Bmax Rmax : Nat)

/-- ★★★ **The Clifford+T policy is certified**, with `ctEps`. -/
theorem ct_cert (hcerts : CertsOK) :
    SynthCert genv ae dim D Bmax Rmax (ctPolicy ae) (ctEps ae) := by
  intro q cfg hL hok
  have hD : D ≤ dim := by
    have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
  set off := cfg.dataOff.eval [] ae
  cases hm : mode q with
  | phase =>
    have hq0 := mode_phase hm
    refine ⟨.nop, by simp [ctPolicy, hm], fun st bb am hst ↦ ⟨[.nop], bb, am, st,
      ⟨1, fun F hF ↦ ?_⟩, hst, le_rfl, le_rfl, ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩,
      fun _ hR ↦ ?_⟩⟩
    · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      rfl
    · set U := reqU dim ae off q
      have hU : Uᴴ * U = 1 := ideal_unitary hD hok.axis
      have hcomm : ∀ w, D ≤ w → CommutesAt U w := ideal_commutes hD hok.axis
      have hUr : U = rotOf (reqTheta ae q) 1 := by
        show reqU dim ae off q = _
        rw [reqU_eq hD hok.axis, axisPads_eq, hq0]; rfl
      refine ⟨Com.cskip, 0, by simp [ctEps, hm], AllocatedAs.nop cfg st ae dim [],
        (trunc_capsule U hU hcomm (by have := hL.data; have := hL.anc; omega)
          (by have := hL.recs; omega) hL.meas 0 le_rfl
          (fun ρ hp O hO ↦ ?_)).ideal_congr (fun ρ ↦ ideal_eq_conj ae off q ρ)⟩
      have hphase : U * ρ * Uᴴ = ρ := by
        set c : ℂ := (Real.cos (reqTheta ae q) : ℂ) - (Real.sin (reqTheta ae q) : ℂ) * Complex.I
        have hUc : U = c • (1 : Square dim) := by
          rw [hUr]; unfold rotOf; rw [← sub_smul]
        have hcc : star c * c = 1 := by
          have hcs := Real.cos_sq_add_sin_sq (reqTheta ae q)
          apply Complex.ext <;>
            simp only [c, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
              Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im] <;> nlinarith [hcs]
        rw [hUc, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one, smul_smul, hcc, one_smul]
      rw [hphase, sub_self, Matrix.mul_zero, trace_zero, norm_zero, zero_mul]
  | exact =>
    obtain ⟨e, he, h3⟩ := mode_exact hm
    refine ⟨blockBody ae [reqRot q], by simp [ctPolicy, hm], fun st bb am hst ↦ ?_⟩
    have hp : ∀ r ∈ [reqRot q], closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3 := by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      simp [reqRot, he, closedE, PrimitiveRotation.depth, nexpr_eval, h3]
    have hd : ∀ r ∈ [reqRot q], DataAxis D [] ae off r.axis := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hok.axis
    have := block_synth genv ae cfg hL [reqRot q] hp hd
      (idealRotations dim [] ae off [reqRot q]) 0 (fun h ↦ h) st bb am hst
    simpa [ctEps, hm] using this
  | word w f rest =>
    obtain ⟨e, he, hc, hqa⟩ := mode_word hm
    obtain ⟨hwe, hwn, hchk⟩ := hcerts e q.neg w hc
    refine ⟨blockBody ae (wordRots w f rest), by simp [ctPolicy, hm], fun st bb am hst ↦ ?_⟩
    have hok' := check_items hchk
    have hax := hok.axis
    set X := requestPair hD q f rest hqa hax
    have hp : ∀ r ∈ wordRots w f rest, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3 := by
      intro r hr
      simp only [wordRots, List.mem_map] at hr
      obtain ⟨it, hit, rfl⟩ := hr
      have hk := hok' it hit
      simp only [Item.ok, Bool.or_eq_true, beq_iff_eq] at hk
      simp only [itemRot, closedE, PrimitiveRotation.depth, nexpr_eval, true_and]
      omega
    have hd : ∀ r ∈ wordRots w f rest, DataAxis D [] ae off r.axis := by
      intro r hr
      simp only [wordRots, List.mem_map] at hr
      obtain ⟨it, _, rfl⟩ := hr
      exact dataAxis_itemAxis (hqa ▸ hax) it.ax
    set V := reqU dim ae off q
    have hV : Vᴴ * V = 1 := ideal_unitary hD hax
    have hVc : ∀ w, D ≤ w → CommutesAt V w := ideal_commutes hD hax
    have hVe : rotOf w.theta X.P = V := by
      show rotOf w.theta X.P = reqU dim ae off q
      rw [requestPair_P, reqU_eq hD hax]
      congr 1
      simp [WordCert.theta, reqRot, RotSym.eval, FormalRV.Descent.AngleDepth.RotN.theta,
        FormalRV.Descent.AngleDepth.RAngleN.val, he, hwe, hwn,
        nexpr_eval]
    have hI : ∀ {M lo hi : Nat} {Cp : BaseCom dim},
        OCapsule dim D M lo hi Cp (idealRotations dim [] ae off (wordRots w f rest)) 0 →
          OCapsule dim D M lo hi Cp (idealRotations dim [] ae off [reqRot q]) (w.eps : ℝ) := by
      intro M lo hi Cp hcap
      set U := wordMat X w.items
      have h1 : OCapsule dim D M lo hi Cp (fun ρ ↦ U * ρ * Uᴴ) 0 :=
        hcap.ideal_congr (fun ρ ↦ by
          rw [idealRotations_rotsU, wordRots_U hD q f rest hqa hax])
      have h2 := OCapsule.swap_unitary U V h1 hV hVc (check_eps_nonneg hchk)
        (fun ρ hρ O hO ↦ by
          have := WordCert.bound gammaCert w hchk X hO hρ
          rwa [hVe] at this)
      rw [zero_add] at h2
      exact h2.ideal_congr (fun ρ ↦ ideal_eq_conj ae off q ρ)
    have := block_synth genv ae cfg hL (wordRots w f rest) hp hd
      (idealRotations dim [] ae off [reqRot q]) (w.eps : ℝ) hI st bb am hst
    simpa [ctEps, hm] using this
  | drop =>
    refine ⟨.nop, by simp [ctPolicy, hm], fun st bb am hst ↦ ⟨[.nop], bb, am, st,
      ⟨1, fun F hF ↦ ?_⟩, hst, le_rfl, le_rfl, ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩,
      fun _ hR ↦ ?_⟩⟩
    · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      rfl
    · set U := reqU dim ae off q
      have hU : Uᴴ * U = 1 := ideal_unitary hD hok.axis
      have hcomm : ∀ w, D ≤ w → CommutesAt U w := ideal_commutes hD hok.axis
      have hUr : U = rotOf (reqTheta ae q) (padProd (axisPads ae off q)) := reqU_eq hD hok.axis
      refine ⟨Com.cskip, truncEps ae q, by simp [ctEps, hm], AllocatedAs.nop cfg st ae dim [],
        (trunc_capsule U hU hcomm (by have := hL.data; have := hL.anc; omega)
          (by have := hL.recs; omega) hL.meas _ (by unfold truncEps; positivity)
          (fun ρ hp O hO ↦ ?_)).ideal_congr (fun ρ ↦ ideal_eq_conj ae off q ρ)⟩
      rw [hUr]
      have := trunc_lowering (axis_herm (dim := dim) hok.axis) (axis_invol hD hok.axis) hO.1 hp
        (reqTheta ae q)
      simpa [truncEps, mul_assoc] using this

end FormalRV.Descent.Passes.CliffordT
