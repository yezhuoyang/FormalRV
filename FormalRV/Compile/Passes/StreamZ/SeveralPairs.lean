import FormalRV.Compile.Passes.StreamZ.OnePair

/-!
# Several scratch pairs

Independent pairs on different wires (`Indep`), whose derived operators and channels commute
(`Wires.sigma_comm`, `Wires.reset_comm`); runs over a list of pairs (`sigmaRun`, `epsRun`,
`resetRun`, `Family`); and the algebra `coreN`: the composite of the `n` splits, the middle and the
`n` erases is `U` followed by the `n` resets.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped Matrix

namespace FormalRV.Compile.Passes.StreamZ

open FormalRV.PauliRotation

/-! ## §7. Several scratch pairs

The call-level pass splits every cold wire of the callee's pattern into its own scratch wire: the
pairs `(c_i, h_i)` are on different wires, so the operators of different pairs commute (`Indep`).
The composite of the `n` splits, the middle, and the `n` erases is `U` followed by the `n` resets.
This section is the algebra (`coreN`); `stream_sound_loop` below runs it on the loops the pass
emits. -/

section Several

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem sand_comm {K L : Matrix d d ℂ} (h : K * L = L * K) (Y : Matrix d d ℂ) :
    sand K (sand L Y) = sand L (sand K Y) := by
  rw [← sand_mul, ← sand_mul, h]

namespace Wires

variable (W W' : Wires d)

/-- The split channel of one pair, summed over its four outcomes. -/
noncomputable def sigma (Y : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) Y

/-- The erase channel of one pair, summed over its two outcomes. -/
noncomputable def eps (Y : Matrix d d ℂ) : Matrix d d ℂ := ∑ b : Bool, sand (W.eraseK b) Y

theorem reset_eq (Y : Matrix d d ℂ) : W.reset Y = sand W.Pi0 (Y + sand W.A Y) := by
  simp [reset, sand, W.Pi0_herm, W.herm_A, mul_assoc]

/-- `core`, in the channels. -/
theorem core' (K K' ρ : Matrix d d ℂ) (hZ : K * W.Z = W.Z * K) (hA : K * W.A = W.A * K)
    (hB : K * W.B = W.B * K) (hP : K' * W.P = K * W.P) :
    W.eps (sand K' (W.sigma ρ)) = W.reset (sand K ρ) :=
  W.core K K' ρ hZ hA hB hP

theorem sigma_add (X Y : Matrix d d ℂ) : W.sigma (X + Y) = W.sigma X + W.sigma Y := by
  simp only [sigma, sand_add, Finset.sum_add_distrib]

theorem sigma_zero : W.sigma 0 = 0 := by simp [sigma, sand_zero]

theorem eps_add (X Y : Matrix d d ℂ) : W.eps (X + Y) = W.eps X + W.eps Y := by
  simp only [eps, sand_add, Finset.sum_add_distrib]

theorem eps_zero : W.eps 0 = 0 := by simp [eps, sand_zero]

/-- The operators of `W'` commute with those of `W`. -/
structure Indep : Prop where
  zz : W.Z * W'.Z = W'.Z * W.Z
  za : W.Z * W'.A = W'.A * W.Z
  zb : W.Z * W'.B = W'.B * W.Z
  az : W.A * W'.Z = W'.Z * W.A
  aa : W.A * W'.A = W'.A * W.A
  ab : W.A * W'.B = W'.B * W.A
  bz : W.B * W'.Z = W'.Z * W.B
  ba : W.B * W'.A = W'.A * W.B
  bb : W.B * W'.B = W'.B * W.B

variable {W W'}

theorem Indep.symm (h : W.Indep W') : W'.Indep W :=
  ⟨h.zz.symm, h.az.symm, h.bz.symm, h.za.symm, h.aa.symm, h.ba.symm, h.zb.symm, h.ab.symm,
    h.bb.symm⟩

end Wires

/-! ### Operators derived from a pair commute with whatever commutes with the pair -/

theorem commute_corr {X M : Matrix d d ℂ} (h : Commute X M) (b : Bool) :
    Commute X (Wires.corr M b) := by
  cases b
  · exact Commute.one_right X
  · exact h

theorem commute_projHalf {X M : Matrix d d ℂ} (h : Commute X M) (b : Bool) :
    Commute X (projHalf M b) := by
  cases b
  · rw [projHalf_false']; exact ((Commute.one_right X).add_right h).smul_right _
  · rw [projHalf_true']; exact ((Commute.one_right X).sub_right h).smul_right _

theorem commute_splitK (W : Wires d) {X : Matrix d d ℂ} (hZ : Commute X W.Z) (hA : Commute X W.A)
    (hB : Commute X W.B) (b0 b1 : Bool) : Commute X (W.splitK b0 b1) := by
  rw [Wires.splitK_def]
  exact ((commute_corr hB b1).mul_right (commute_projHalf (hZ.mul_right hA) b1)).mul_right
    ((commute_corr hA b0).mul_right (commute_projHalf hB b0))

theorem commute_eraseK (W : Wires d) {X : Matrix d d ℂ} (hZ : Commute X W.Z) (hA : Commute X W.A)
    (hB : Commute X W.B) (b : Bool) : Commute X (W.eraseK b) := by
  unfold Wires.eraseK
  exact (commute_corr (hA.mul_right hZ) b).mul_right (commute_projHalf hB b)

/-- Each operator derived from `W` commutes with the three base operators of an independent `W'`. -/
theorem Wires.Indep.base_splitK {W W' : Wires d} (h : W.Indep W') (b0 b1 : Bool) :
    Commute (W.splitK b0 b1) W'.Z ∧ Commute (W.splitK b0 b1) W'.A ∧ Commute (W.splitK b0 b1) W'.B :=
  ⟨(commute_splitK W h.zz.symm h.az.symm h.bz.symm b0 b1).symm,
   (commute_splitK W h.za.symm h.aa.symm h.ba.symm b0 b1).symm,
   (commute_splitK W h.zb.symm h.ab.symm h.bb.symm b0 b1).symm⟩

theorem Wires.Indep.base_eraseK {W W' : Wires d} (h : W.Indep W') (b : Bool) :
    Commute (W.eraseK b) W'.Z ∧ Commute (W.eraseK b) W'.A ∧ Commute (W.eraseK b) W'.B :=
  ⟨(commute_eraseK W h.zz.symm h.az.symm h.bz.symm b).symm,
   (commute_eraseK W h.za.symm h.aa.symm h.ba.symm b).symm,
   (commute_eraseK W h.zb.symm h.ab.symm h.bb.symm b).symm⟩

theorem Wires.Indep.base_P {W W' : Wires d} (h : W.Indep W') :
    Commute W.P W'.Z ∧ Commute W.P W'.A ∧ Commute W.P W'.B :=
  ⟨(W.commute_P_of h.zz.symm h.az.symm).symm, (W.commute_P_of h.za.symm h.aa.symm).symm,
   (W.commute_P_of h.zb.symm h.ab.symm).symm⟩

theorem Wires.Indep.base_Pi0 {W W' : Wires d} (h : W.Indep W') :
    Commute W.Pi0 W'.Z ∧ Commute W.Pi0 W'.A ∧ Commute W.Pi0 W'.B :=
  ⟨(W.commute_Pi0_of h.bz.symm).symm, (W.commute_Pi0_of h.ba.symm).symm,
   (W.commute_Pi0_of h.bb.symm).symm⟩

theorem Wires.Indep.splitK_splitK {W W' : Wires d} (h : W.Indep W') (b0 b1 b0' b1' : Bool) :
    Commute (W.splitK b0 b1) (W'.splitK b0' b1') := by
  obtain ⟨hZ, hA, hB⟩ := h.base_splitK b0 b1
  exact commute_splitK W' hZ hA hB b0' b1'

theorem Wires.Indep.P_splitK {W W' : Wires d} (h : W.Indep W') (b0 b1 : Bool) :
    Commute W.P (W'.splitK b0 b1) := by
  obtain ⟨hZ, hA, hB⟩ := h.base_P
  exact commute_splitK W' hZ hA hB b0 b1

theorem Wires.Indep.P_P {W W' : Wires d} (h : W.Indep W') : Commute W.P W'.P := by
  obtain ⟨hZ, hA, _⟩ := h.base_P
  exact W'.commute_P_of hZ hA

theorem Wires.Indep.eraseK_Pi0 {W W' : Wires d} (h : W.Indep W') (b : Bool) :
    Commute (W.eraseK b) W'.Pi0 := by
  obtain ⟨_, _, hB⟩ := h.base_eraseK b
  exact W'.commute_Pi0_of hB

theorem Wires.Indep.eraseK_A {W W' : Wires d} (h : W.Indep W') (b : Bool) :
    Commute (W.eraseK b) W'.A := (h.base_eraseK b).2.1

theorem Wires.Indep.Pi0_Pi0 {W W' : Wires d} (h : W.Indep W') : Commute W.Pi0 W'.Pi0 := by
  obtain ⟨_, _, hB⟩ := h.base_Pi0
  exact W'.commute_Pi0_of hB

theorem Wires.Indep.Pi0_A {W W' : Wires d} (h : W.Indep W') : Commute W.Pi0 W'.A :=
  h.base_Pi0.2.1

theorem Wires.Indep.A_Pi0 {W W' : Wires d} (h : W.Indep W') : Commute W.A W'.Pi0 :=
  (h.symm.Pi0_A).symm

theorem Wires.Indep.A_A {W W' : Wires d} (h : W.Indep W') : Commute W.A W'.A := h.aa

/-! ### The channels of independent pairs commute -/

theorem Wires.sigma_sum {ι : Type*} (W : Wires d) (s : Finset ι) (f : ι → Matrix d d ℂ) :
    W.sigma (∑ i ∈ s, f i) = ∑ i ∈ s, W.sigma (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.sigma_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, W.sigma_add, ih]

theorem Wires.sigma_sand_comm (W : Wires d) {M : Matrix d d ℂ}
    (h : ∀ b0 b1, M * W.splitK b0 b1 = W.splitK b0 b1 * M) (X : Matrix d d ℂ) :
    W.sigma (sand M X) = sand M (W.sigma X) := by
  have key : ∀ b0 b1, sand (W.splitK b0 b1) (sand M X) = sand M (sand (W.splitK b0 b1) X) :=
    fun b0 b1 => (sand_comm (h b0 b1) X).symm
  simp only [Wires.sigma, key, sand_sum]

theorem Wires.sigma_comm {W W' : Wires d} (h : W.Indep W') (Y : Matrix d d ℂ) :
    W.sigma (W'.sigma Y) = W'.sigma (W.sigma Y) := by
  show W.sigma (∑ b0 : Bool, ∑ b1 : Bool, sand (W'.splitK b0 b1) Y)
    = ∑ b0 : Bool, ∑ b1 : Bool, sand (W'.splitK b0 b1) (W.sigma Y)
  simp only [Wires.sigma_sum]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  exact W.sigma_sand_comm (fun b0' b1' => (h.splitK_splitK b0' b1' b0 b1).symm.eq) Y

theorem Wires.eps_sand_comm (W : Wires d) {M : Matrix d d ℂ}
    (h : ∀ b, M * W.eraseK b = W.eraseK b * M) (X : Matrix d d ℂ) :
    W.eps (sand M X) = sand M (W.eps X) := by
  have key : ∀ b, sand (W.eraseK b) (sand M X) = sand M (sand (W.eraseK b) X) :=
    fun b => (sand_comm (h b) X).symm
  simp only [Wires.eps, key, sand_sum]

theorem Wires.eps_reset_comm {W W' : Wires d} (h : W.Indep W') (Y : Matrix d d ℂ) :
    W.eps (W'.reset Y) = W'.reset (W.eps Y) := by
  rw [Wires.reset_eq, Wires.reset_eq,
    W.eps_sand_comm (fun b => (h.eraseK_Pi0 b).symm.eq), W.eps_add,
    W.eps_sand_comm (fun b => (h.eraseK_A b).symm.eq)]

theorem Wires.reset_sand_comm (W : Wires d) {M : Matrix d d ℂ} (hP : M * W.Pi0 = W.Pi0 * M)
    (hA : M * W.A = W.A * M) (X : Matrix d d ℂ) :
    W.reset (sand M X) = sand M (W.reset X) := by
  rw [Wires.reset_eq, Wires.reset_eq, sand_comm hA.symm X, ← sand_add, sand_comm hP.symm]

theorem Wires.reset_comm {W W' : Wires d} (h : W.Indep W') (Y : Matrix d d ℂ) :
    W.reset (W'.reset Y) = W'.reset (W.reset Y) := by
  rw [W'.reset_eq Y, W.reset_sand_comm h.Pi0_Pi0.eq.symm h.A_Pi0.eq.symm, W.reset_add,
    W.reset_sand_comm h.Pi0_A.eq.symm h.aa.symm, W'.reset_eq (W.reset Y)]

/-! ### Runs over a list of pairs -/

variable (W : Nat → Wires d)

/-- The split channels of the pairs `is`, the first of the list applied first. -/
noncomputable def sigmaRun : List Nat → Matrix d d ℂ → Matrix d d ℂ
  | [], Y => Y
  | i :: is, Y => sigmaRun is ((W i).sigma Y)

/-- The erase channels. -/
noncomputable def epsRun : List Nat → Matrix d d ℂ → Matrix d d ℂ
  | [], Y => Y
  | i :: is, Y => epsRun is ((W i).eps Y)

/-- The resets. -/
noncomputable def resetRun : List Nat → Matrix d d ℂ → Matrix d d ℂ
  | [], Y => Y
  | i :: is, Y => resetRun is ((W i).reset Y)

/-- The product of the projectors `Z_c Z_h = +1` of the pairs. -/
noncomputable def pallRun : List Nat → Matrix d d ℂ
  | [] => 1
  | i :: is => (W i).P * pallRun is

/-- The pairs `is` are distinct and independent. -/
structure Family (is : List Nat) : Prop where
  nodup : is.Nodup
  indep : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → (W i).Indep (W j)

variable {W}

theorem Family.tail {i : Nat} {is : List Nat} (h : Family W (i :: is)) : Family W is :=
  ⟨(List.nodup_cons.mp h.nodup).2,
   fun a ha b hb hab => h.indep a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab⟩

theorem Family.head_notin {i : Nat} {is : List Nat} (h : Family W (i :: is)) : i ∉ is :=
  (List.nodup_cons.mp h.nodup).1

theorem Family.head_indep {i : Nat} {is : List Nat} (h : Family W (i :: is)) :
    ∀ j ∈ is, (W i).Indep (W j) := fun j hj =>
  h.indep i (List.mem_cons_self) j (List.mem_cons_of_mem _ hj)
    (fun hij => h.head_notin (hij ▸ hj))

theorem sigmaRun_nil (Y : Matrix d d ℂ) : sigmaRun W [] Y = Y := by simp only [sigmaRun]

theorem sigmaRun_cons (j : Nat) (is : List Nat) (Y : Matrix d d ℂ) :
    sigmaRun W (j :: is) Y = sigmaRun W is ((W j).sigma Y) := by simp only [sigmaRun]

theorem epsRun_nil (Y : Matrix d d ℂ) : epsRun W [] Y = Y := by simp only [epsRun]

theorem epsRun_cons (j : Nat) (is : List Nat) (Y : Matrix d d ℂ) :
    epsRun W (j :: is) Y = epsRun W is ((W j).eps Y) := by simp only [epsRun]

theorem resetRun_nil (Y : Matrix d d ℂ) : resetRun W [] Y = Y := by simp only [resetRun]

theorem resetRun_cons (j : Nat) (is : List Nat) (Y : Matrix d d ℂ) :
    resetRun W (j :: is) Y = resetRun W is ((W j).reset Y) := by simp only [resetRun]

theorem pallRun_nil : pallRun W [] = 1 := by simp only [pallRun]

theorem pallRun_cons (j : Nat) (is : List Nat) : pallRun W (j :: is) = (W j).P * pallRun W is := by
  simp only [pallRun]

theorem sigmaRun_comm {i : Nat} :
    ∀ {is : List Nat}, (∀ j ∈ is, (W i).Indep (W j)) → ∀ (Y : Matrix d d ℂ),
      (W i).sigma (sigmaRun W is Y) = sigmaRun W is ((W i).sigma Y)
  | [], _, Y => by rw [sigmaRun_nil, sigmaRun_nil]
  | j :: is, hI, Y => by
      rw [sigmaRun_cons, sigmaRun_cons,
        sigmaRun_comm (fun k hk => hI k (List.mem_cons_of_mem _ hk)) ((W j).sigma Y),
        Wires.sigma_comm (hI j List.mem_cons_self)]

theorem epsRun_reset_comm {i : Nat} :
    ∀ {is : List Nat}, (∀ j ∈ is, (W i).Indep (W j)) → ∀ (Y : Matrix d d ℂ),
      (W i).reset (epsRun W is Y) = epsRun W is ((W i).reset Y)
  | [], _, Y => by rw [epsRun_nil, epsRun_nil]
  | j :: is, hI, Y => by
      rw [epsRun_cons, epsRun_cons,
        epsRun_reset_comm (fun k hk => hI k (List.mem_cons_of_mem _ hk)) ((W j).eps Y),
        Wires.eps_reset_comm (hI j List.mem_cons_self).symm]

theorem resetRun_comm {i : Nat} :
    ∀ {is : List Nat}, (∀ j ∈ is, (W i).Indep (W j)) → ∀ (Y : Matrix d d ℂ),
      (W i).reset (resetRun W is Y) = resetRun W is ((W i).reset Y)
  | [], _, Y => by rw [resetRun_nil, resetRun_nil]
  | j :: is, hI, Y => by
      rw [resetRun_cons, resetRun_cons,
        resetRun_comm (fun k hk => hI k (List.mem_cons_of_mem _ hk)) ((W j).reset Y),
        Wires.reset_comm (hI j List.mem_cons_self).symm]

/-! ### Support of the split, and the replacement of `K'` by `K` -/

theorem Wires.sigma_mul_left (W : Wires d) {X : Matrix d d ℂ}
    (h : ∀ b0 b1, X * W.splitK b0 b1 = W.splitK b0 b1 * X) (Y : Matrix d d ℂ) :
    W.sigma (X * Y) = X * W.sigma Y := by
  simp only [Wires.sigma, sand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  calc W.splitK b0 b1 * (X * Y) * (W.splitK b0 b1)ᴴ
      = (W.splitK b0 b1 * X) * Y * (W.splitK b0 b1)ᴴ := by simp only [mul_assoc]
    _ = (X * W.splitK b0 b1) * Y * (W.splitK b0 b1)ᴴ := by rw [← h b0 b1]
    _ = X * (W.splitK b0 b1 * Y * (W.splitK b0 b1)ᴴ) := by simp only [mul_assoc]

theorem Wires.sigma_mul_right (W : Wires d) {X : Matrix d d ℂ} (hX : Xᴴ = X)
    (h : ∀ b0 b1, X * W.splitK b0 b1 = W.splitK b0 b1 * X) (Y : Matrix d d ℂ) :
    W.sigma (Y * X) = W.sigma Y * X := by
  simp only [Wires.sigma, sand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  calc W.splitK b0 b1 * (Y * X) * (W.splitK b0 b1)ᴴ
      = W.splitK b0 b1 * Y * (X * (W.splitK b0 b1)ᴴ) := by simp only [mul_assoc]
    _ = W.splitK b0 b1 * Y * ((W.splitK b0 b1)ᴴ * X) := by
          rw [comm_conjTranspose hX (h b0 b1).symm]
    _ = W.splitK b0 b1 * Y * (W.splitK b0 b1)ᴴ * X := by simp only [mul_assoc]

theorem Wires.P_sigma (W : Wires d) (Y : Matrix d d ℂ) : W.P * W.sigma Y = W.sigma Y := by
  simp only [Wires.sigma, sand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  rw [← mul_assoc, ← mul_assoc, W.P_mul_splitK]

theorem Wires.sigma_P (W : Wires d) (Y : Matrix d d ℂ) : W.sigma Y * W.P = W.sigma Y := by
  simp only [Wires.sigma, sand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  have h : (W.splitK b0 b1)ᴴ * W.P = (W.splitK b0 b1)ᴴ := by
    have := congrArg Matrix.conjTranspose (W.P_mul_splitK b0 b1)
    simpa [Matrix.conjTranspose_mul, W.P_herm] using! this
  rw [mul_assoc, h]

theorem sigmaRun_left {X : Matrix d d ℂ} :
    ∀ {is : List Nat}, (∀ j ∈ is, ∀ b0 b1, X * (W j).splitK b0 b1 = (W j).splitK b0 b1 * X) →
      ∀ (Y : Matrix d d ℂ), sigmaRun W is (X * Y) = X * sigmaRun W is Y
  | [], _, Y => by rw [sigmaRun_nil, sigmaRun_nil]
  | j :: is, hX, Y => by
      rw [sigmaRun_cons, sigmaRun_cons, (W j).sigma_mul_left (hX j List.mem_cons_self),
        sigmaRun_left (fun k hk => hX k (List.mem_cons_of_mem _ hk)) ((W j).sigma Y)]

theorem sigmaRun_right {X : Matrix d d ℂ} (hX : Xᴴ = X) :
    ∀ {is : List Nat}, (∀ j ∈ is, ∀ b0 b1, X * (W j).splitK b0 b1 = (W j).splitK b0 b1 * X) →
      ∀ (Y : Matrix d d ℂ), sigmaRun W is (Y * X) = sigmaRun W is Y * X
  | [], _, Y => by rw [sigmaRun_nil, sigmaRun_nil]
  | j :: is, hY, Y => by
      rw [sigmaRun_cons, sigmaRun_cons, (W j).sigma_mul_right hX (hY j List.mem_cons_self),
        sigmaRun_right hX (fun k hk => hY k (List.mem_cons_of_mem _ hk)) ((W j).sigma Y)]

theorem commute_pallRun {X : Matrix d d ℂ} :
    ∀ {is : List Nat}, (∀ j ∈ is, Commute X (W j).P) → Commute X (pallRun W is)
  | [], _ => by rw [pallRun_nil]; exact Commute.one_right X
  | j :: is, h => by
      rw [pallRun_cons]
      exact (h j List.mem_cons_self).mul_right
        (commute_pallRun (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem pallRun_herm : ∀ {is : List Nat}, Family W is → (pallRun W is)ᴴ = pallRun W is
  | [], _ => by rw [pallRun_nil]; exact Matrix.conjTranspose_one
  | i :: is, hF => by
      rw [pallRun_cons, Matrix.conjTranspose_mul, pallRun_herm hF.tail, (W i).P_herm]
      exact ((commute_pallRun (fun j hj => (hF.head_indep j hj).P_P)).eq).symm

theorem pallRun_sigmaRun_left : ∀ {is : List Nat}, Family W is → ∀ (Y : Matrix d d ℂ),
    pallRun W is * sigmaRun W is Y = sigmaRun W is Y
  | [], _, Y => by rw [pallRun_nil, sigmaRun_nil, one_mul]
  | i :: is, hF, Y => by
      rw [pallRun_cons, sigmaRun_cons, mul_assoc, pallRun_sigmaRun_left hF.tail ((W i).sigma Y),
        ← sigmaRun_left (fun j hj b0 b1 => ((hF.head_indep j hj).P_splitK b0 b1).eq) ((W i).sigma Y),
        (W i).P_sigma Y]

theorem pallRun_sigmaRun_right : ∀ {is : List Nat}, Family W is → ∀ (Y : Matrix d d ℂ),
    sigmaRun W is Y * pallRun W is = sigmaRun W is Y
  | [], _, Y => by rw [pallRun_nil, sigmaRun_nil, mul_one]
  | i :: is, hF, Y => by
      rw [pallRun_cons, sigmaRun_cons, ← mul_assoc,
        ← sigmaRun_right (W i).P_herm (fun j hj b0 b1 => ((hF.head_indep j hj).P_splitK b0 b1).eq)
          ((W i).sigma Y),
        (W i).sigma_P Y, pallRun_sigmaRun_right hF.tail ((W i).sigma Y)]

theorem sand_replace {K K' Pall Y : Matrix d d ℂ} (hH : Pallᴴ = Pall) (hL : Pall * Y = Y)
    (hR : Y * Pall = Y) (hP : K' * Pall = K * Pall) : sand K' Y = sand K Y := by
  have e1 : K' * Y = K * Y := by
    calc K' * Y = K' * (Pall * Y) := by rw [hL]
      _ = (K' * Pall) * Y := by rw [mul_assoc]
      _ = (K * Pall) * Y := by rw [hP]
      _ = K * (Pall * Y) := by rw [mul_assoc]
      _ = K * Y := by rw [hL]
  have hh : Pall * K'ᴴ = Pall * Kᴴ := by
    have := congrArg Matrix.conjTranspose hP
    simpa [Matrix.conjTranspose_mul, hH] using! this
  have e2 : Y * K'ᴴ = Y * Kᴴ := by
    calc Y * K'ᴴ = (Y * Pall) * K'ᴴ := by rw [hR]
      _ = Y * (Pall * K'ᴴ) := by rw [mul_assoc]
      _ = Y * (Pall * Kᴴ) := by rw [hh]
      _ = (Y * Pall) * Kᴴ := by rw [mul_assoc]
      _ = Y * Kᴴ := by rw [hR]
  unfold sand
  rw [mul_assoc, e2, ← mul_assoc, e1]

/-- The composite of the `n` splits, `K`, and the `n` erases, with every operator of the middle
commuting with the pairs: `K` followed by the `n` resets. -/
theorem coreN_same : ∀ {is : List Nat}, Family W is → ∀ (K ρ : Matrix d d ℂ),
    (∀ i ∈ is, K * (W i).Z = (W i).Z * K ∧ K * (W i).A = (W i).A * K ∧ K * (W i).B = (W i).B * K) →
      epsRun W is (sand K (sigmaRun W is ρ)) = resetRun W is (sand K ρ)
  | [], _, K, ρ, _ => by rw [sigmaRun_nil, epsRun_nil, resetRun_nil]
  | i :: is, hF, K, ρ, hK => by
      have hi := hK i List.mem_cons_self
      rw [sigmaRun_cons, epsRun_cons, resetRun_cons,
        ← sigmaRun_comm hF.head_indep ρ,
        (W i).core' K K (sigmaRun W is ρ) hi.1 hi.2.1 hi.2.2 rfl,
        ← epsRun_reset_comm hF.head_indep (sand K (sigmaRun W is ρ)),
        coreN_same hF.tail K ρ (fun j hj => hK j (List.mem_cons_of_mem _ hj)),
        resetRun_comm hF.head_indep (sand K ρ)]

/-- **`coreN`.**  `K` commutes with the operators of every pair, and `K'` agrees with it on the
intersection of the supports `Z_c Z_h = +1`: `splits ;; K' ;; erases` is `K` followed by the resets. -/
theorem coreN {is : List Nat} (hF : Family W is) (K K' ρ : Matrix d d ℂ)
    (hK : ∀ i ∈ is, K * (W i).Z = (W i).Z * K ∧ K * (W i).A = (W i).A * K ∧
      K * (W i).B = (W i).B * K)
    (hP : K' * pallRun W is = K * pallRun W is) :
    epsRun W is (sand K' (sigmaRun W is ρ)) = resetRun W is (sand K ρ) := by
  rw [sand_replace (pallRun_herm hF) (pallRun_sigmaRun_left hF ρ) (pallRun_sigmaRun_right hF ρ) hP]
  exact coreN_same hF K ρ hK


end Several

end FormalRV.Compile.Passes.StreamZ

open FormalRV.Compile.Passes.StreamZ in
#verify_clean coreN
