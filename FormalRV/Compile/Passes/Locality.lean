import FormalRV.Compile.Passes.FamilyTable
import FormalRV.Compile.Passes.Encoding.EncodingInstanceM

/-!
# The locality law of a code model, and its support facts for `codeModelM`

`Model.Local` says that a check acts on its own block only. Its consequence
`Model.Local.check_comm_logical` gives the commutation of the extra checks of a fused fan-out
(`LayoutSoundFanM.comm_of_local`). This module proves the support facts needed to instantiate the
law for the multi-family model `codeModelM`:
- the support of a placed (`ambient`) Pauli string lies on its block's wires;
- Pauli strings with disjoint supports commute, as matrices;
- `onW W`, the scalar multiples of products of unsigned Pauli tensors supported in the wire set
  `W`, is closed under products, adjoints and the identity, contains every signed Pauli supported
  in `W`, and two such sets on disjoint wires commute.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix FormalRV.QParamQEC.Syntax FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.Passes.QecSemantics FormalRV.Framework.PauliSem

/-- A Pauli string is supported in the wire set `W`: every non-identity position is in `W`. -/
def supportedIn (W : Set Nat) (p : PauliString) : Prop := ∀ i, pauliAt p i ≠ .I → i ∈ W

/-- The support of a placed string lies on the wires its block occupies. -/
theorem ambient_supported (width n : Nat) (plc : Nat → Nat) (p : PauliString) :
    supportedIn {j | ∃ i, i < n ∧ plc i = j} (ambient width n plc p) := by
  intro j hj
  simp only [pauliAt, ambient] at hj
  by_cases hjw : j < width
  · simp only [List.getElem?_map, List.getElem?_range hjw, Option.map_some, Option.getD_some] at hj
    cases hf : (List.range n).find? (fun i ↦ plc i == j) with
    | none => rw [hf] at hj; exact absurd rfl hj
    | some i =>
        refine ⟨i, List.mem_range.mp (List.mem_of_find?_eq_some hf), ?_⟩
        simpa using List.find?_some hf
  · have : (List.range width)[j]? = none := List.getElem?_eq_none (by simpa using hjw)
    simp [List.getElem?_map, this] at hj

/-- Strings with disjoint supports commute by the Boolean test. -/
theorem commutes_of_disjoint (n : Nat) (p q : PauliString) (hp : p.ops.length = n)
    (hq : q.ops.length = n) (h : ∀ i, pauliAt p i ≠ .I → pauliAt q i = .I) :
    p.commutes q = true := by
  have hz : (p.ops.zip q.ops).countP (fun ab ↦ !ab.1.commutes ab.2) = 0 := by
    rw [zip_eq_range n p q hp hq, List.countP_eq_zero]
    intro ab hab
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hab
    by_cases hpi : pauliAt p i = .I
    · simp [hpi, Pauli.commutes]
    · simp [h i hpi, Pauli.commutes]
  simp [PauliString.commutes, hz]

/-- The unsigned tensor of a string. -/
noncomputable def tensorOf (width : Nat) (p : PauliString) :
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ :=
  FormalRV.PauliRotation.opsMat width (fun i ↦ pauliBQ (pauliAt p i))

theorem tensorOf_hermitian (width : Nat) (p : PauliString) :
    (tensorOf width p).conjTranspose = tensorOf width p := opsMat_hermitian _ _

theorem signedMatrix_eq (width : Nat) (p : PauliString) :
    signedMatrix width p = phaseScalar p.phase • tensorOf width p := rfl

/-- Disjointly supported strings give commuting tensors. -/
theorem tensorOf_commute (width : Nat) (p q : PauliString) (hp : p.ops.length = width)
    (hq : q.ops.length = width) (h : ∀ i, pauliAt p i ≠ .I → pauliAt q i = .I) :
    tensorOf width p * tensorOf width q = tensorOf width q * tensorOf width p := by
  have := signedMatrix_commutes width ⟨.plus, p.ops⟩ ⟨.plus, q.ops⟩ hp hq
    (commutes_of_disjoint width ⟨.plus, p.ops⟩ ⟨.plus, q.ops⟩ hp hq h)
  simpa [signedMatrix, phaseScalar, tensorOf, pauliAt] using this

/-- The operators supported in a wire set: scalar multiples of products of tensors of strings of
the register's width supported there. -/
def onW (width : Nat) (W : Set Nat) : Set (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  {A | ∃ (c : ℂ) (ps : List PauliString), (∀ p ∈ ps, p.ops.length = width ∧ supportedIn W p) ∧
    A = c • (ps.map (tensorOf width)).prod}

theorem onW_mono (width : Nat) {W W' : Set Nat} (h : W ⊆ W') : onW width W ⊆ onW width W' := by
  rintro A ⟨c, ps, hps, rfl⟩
  exact ⟨c, ps, fun p hp ↦ ⟨(hps p hp).1, fun i hi ↦ h ((hps p hp).2 i hi)⟩, rfl⟩

theorem one_onW (width : Nat) (W : Set Nat) : (1 : Matrix _ _ ℂ) ∈ onW width W :=
  ⟨1, [], by simp, by simp⟩

theorem onW_star (width : Nat) (W : Set Nat) {A : Matrix _ _ ℂ} (hA : A ∈ onW width W) :
    A.conjTranspose ∈ onW width W := by
  obtain ⟨c, ps, hps, rfl⟩ := hA
  refine ⟨star c, ps.reverse, fun p hp ↦ hps p (List.mem_reverse.mp hp), ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_list_prod]
  congr 1
  simp [List.map_reverse, Function.comp_def, tensorOf_hermitian]

theorem onW_mul (width : Nat) (W : Set Nat) {A B : Matrix _ _ ℂ} (hA : A ∈ onW width W)
    (hB : B ∈ onW width W) : A * B ∈ onW width W := by
  obtain ⟨c, ps, hps, rfl⟩ := hA
  obtain ⟨c', qs, hqs, rfl⟩ := hB
  refine ⟨c * c', ps ++ qs, fun p hp ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact hps p h
    · exact hqs p h
  · simp [List.map_append, List.prod_append, smul_smul, mul_comm c c']

theorem signed_onW (width : Nat) (W : Set Nat) (p : PauliString) (hp : p.ops.length = width)
    (hs : supportedIn W p) : signedMatrix width p ∈ onW width W :=
  ⟨phaseScalar p.phase, [p], by simpa using ⟨hp, hs⟩, by simp [signedMatrix_eq]⟩

/-- Operators supported in disjoint wire sets commute. -/
theorem onW_commute (width : Nat) {W W' : Set Nat} (hd : Disjoint W W') {A B : Matrix _ _ ℂ}
    (hA : A ∈ onW width W) (hB : B ∈ onW width W') : A * B = B * A := by
  obtain ⟨c, ps, hps, rfl⟩ := hA
  obtain ⟨c', qs, hqs, rfl⟩ := hB
  have hpq : ∀ p ∈ ps, ∀ q ∈ qs, Commute (tensorOf width p) (tensorOf width q) := by
    intro p hp q hq
    refine tensorOf_commute width p q (hps p hp).1 (hqs q hq).1 fun i hi ↦ ?_
    by_contra hqi
    exact Set.disjoint_left.mp hd ((hps p hp).2 i hi) ((hqs q hq).2 i hqi)
  have hc : Commute (ps.map (tensorOf width)).prod (qs.map (tensorOf width)).prod := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    apply Commute.list_prod_right
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact hpq p hp q hq
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc.eq, mul_comm c c']

end FormalRV.Compile.Passes.LayoutM

/-! ## The law (Pauli part), with the blocks it speaks of -/

namespace FormalRV.Compile.Passes.QecSemantics

open Matrix FormalRV.QParamQEC.Syntax

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Locality of a code model, Pauli part (optional; a `Type`, since it carries the support
predicate).  `valid` is the set of blocks the law speaks of (declared and in range): a concrete
placement keeps distinct valid blocks on disjoint wires, and nothing more. -/
structure Model.Local (M : Model d) where
  valid : Set (String × Nat)
  /-- The operators supported on a block set. -/
  on : Set (String × Nat) → Set (Matrix d d ℂ)
  on_mono : ∀ {B B'}, B ⊆ B' → on B ⊆ on B'
  one_on : ∀ B, (1 : Matrix d d ℂ) ∈ on B
  on_star : ∀ {B} {A : Matrix d d ℂ}, A ∈ on B → A.conjTranspose ∈ on B
  /-- A logical product is supported on its parent blocks. -/
  logical_on : ∀ t P, M.logical t = some P → P ∈ on {b | b ∈ parentBlocks t}
  /-- **A logical product splits at its first factor** (the fan-out's frame loop): when the
  product of `x :: l` is represented, so are `x` and `l`; it is their product, and `x`'s logical
  commutes with every other factor's. -/
  logical_cons : ∀ x l P, M.logical (x :: l) = some P →
    ∃ A B, M.logical [x] = some A ∧ M.logical l = some B ∧ P = A * B ∧
      ∀ y ∈ l, ∀ C, M.logical [y] = some C → A * C = C * A
  /-- A check of block `b` is supported on `b`. -/
  check_on : ∀ b S, S ∈ M.checks b → S ∈ on {b}
  /-- Operators on disjoint sets of valid blocks commute. -/
  commute : ∀ {B B'} {A A' : Matrix d d ℂ}, B ⊆ valid → B' ⊆ valid → Disjoint B B' →
    A ∈ on B → A' ∈ on B' → A * A' = A' * A

/-- The fan-out use: a check of a valid block outside a logical's (valid) parent blocks commutes
with it. -/
theorem Model.Local.check_comm_logical {M : Model d} (L : M.Local) {b S t P}
    (hS : S ∈ M.checks b) (hP : M.logical t = some P) (hb : b ∉ parentBlocks t)
    (hbv : b ∈ L.valid) (htv : ∀ a ∈ parentBlocks t, a ∈ L.valid) : S * P = P * S :=
  L.commute (B := {b}) (B' := {b | b ∈ parentBlocks t})
    (Set.singleton_subset_iff.mpr hbv) (fun a ha ↦ htv a ha)
    (Set.disjoint_singleton_left.mpr hb) (L.check_on b S hS) (L.logical_on t P hP)

/-- The logical of one factor, `0` where it is not represented. -/
noncomputable def Model.one (M : Model d) (f : GroundFactor) : Matrix d d ℂ :=
  (M.logical [f]).getD 0

/-- **A represented product is the product of its factors' logicals, which commute pairwise**
(`logical_cons`, factor by factor). -/
theorem Model.Local.logical_eq_prod {M : Model d} (L : M.Local) :
    ∀ (x : GroundFactor) (l : List GroundFactor) (P : Matrix d d ℂ), M.logical (x :: l) = some P →
      (∀ y ∈ x :: l, M.logical [y] = some (M.one y)) ∧ P = ((x :: l).map M.one).prod ∧
      ∀ y ∈ x :: l, ∀ z ∈ x :: l, M.one y * M.one z = M.one z * M.one y
  | x, [], P, h => by
      refine ⟨fun y hy ↦ ?_, ?_, fun y hy z hz ↦ ?_⟩
      · rw [List.mem_singleton.mp hy, h]; simp [Model.one, h]
      · simp [Model.one, h]
      · rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
  | x, y :: l, P, h => by
      obtain ⟨A, B, hA, hB, rfl, hc⟩ := L.logical_cons x (y :: l) P h
      obtain ⟨ih₁, ih₂, ih₃⟩ := L.logical_eq_prod y l B hB
      have hxA : M.one x = A := by simp [Model.one, hA]
      have hcx : ∀ z ∈ y :: l, M.one x * M.one z = M.one z * M.one x := fun z hz ↦ by
        rw [hxA]; exact hc z hz _ (ih₁ z hz)
      refine ⟨fun z hz ↦ ?_, ?_, fun u hu z hz ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · rw [hA, hxA]
        · exact ih₁ z hz
      · rw [List.map_cons, List.prod_cons, hxA, ← ih₂]
      · rcases List.mem_cons.mp hu with hu | hu <;> rcases List.mem_cons.mp hz with hz | hz
        · rw [hu, hz]
        · rw [hu]; exact hcx z hz
        · rw [hz]; exact (hcx u hu).symm
        · exact ih₃ u hu z hz

end FormalRV.Compile.Passes.QecSemantics

/-! ## The instance for `codeModelM` -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix FormalRV.QParamQEC.Syntax FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.Passes.QecSemantics FormalRV.Framework.PauliSem

/-- The wires a set of blocks occupies under a placement (blocks of a declared family only). -/
def wiresOf (T : CodeTable) (place : Placement) (B : Set Address) : Set Nat :=
  {j | ∃ a ∈ B, ∃ code, T a.1 = some code ∧ ∃ i, i < code.n ∧ place a i = j}

/-- Distinct valid blocks occupy disjoint wires. -/
def PlacementDisjoint (T : CodeTable) (place : Placement) (valid : Set Address) : Prop :=
  ∀ a ∈ valid, ∀ a' ∈ valid, a ≠ a' → ∀ code code' i i', T a.1 = some code → T a'.1 = some code' →
    i < code.n → i' < code'.n → place a i ≠ place a' i'

theorem wiresOf_mono (T : CodeTable) (place : Placement) {B B' : Set Address} (h : B ⊆ B') :
    wiresOf T place B ⊆ wiresOf T place B' := by
  rintro j ⟨a, ha, rest⟩
  exact ⟨a, h ha, rest⟩

theorem wiresOf_disjoint {T : CodeTable} {place : Placement} {valid : Set Address}
    (hp : PlacementDisjoint T place valid) {B B' : Set Address} (hB : B ⊆ valid)
    (hB' : B' ⊆ valid) (hd : Disjoint B B') :
    Disjoint (wiresOf T place B) (wiresOf T place B') := by
  rw [Set.disjoint_left]
  rintro j ⟨a, ha, code, hT, i, hi, rfl⟩ ⟨a', ha', code', hT', i', hi', heq⟩
  have hne : a ≠ a' := fun h ↦ Set.disjoint_left.mp hd ha (h ▸ ha')
  exact hp a (hB ha) a' (hB' ha') hne code code' i i' hT hT' hi hi' heq.symm

theorem prod_onW (width : Nat) (W : Set Nat) :
    ∀ {l : List (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)}, (∀ A ∈ l, A ∈ onW width W) →
      l.prod ∈ onW width W
  | [], _ => by simpa using one_onW width W
  | A :: l, h => by
      rw [List.prod_cons]
      exact onW_mul width W (h A List.mem_cons_self)
        (prod_onW width W fun B hB ↦ h B (List.mem_cons_of_mem _ hB))

variable {T : CodeTable} {width : Nat} {place : Placement}
  {deliver : Delivery → String × Nat × Nat →
    Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
      Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)}

theorem checksM_onW (b : Address) (S : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (hS : S ∈ checksM T width place b) : S ∈ onW width (wiresOf T place {b}) := by
  unfold checksM at hS
  split at hS
  · rename_i code hT
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hS
    refine signed_onW width _ _ (ambient_width _ _ _ _) fun j hj ↦ ?_
    obtain ⟨i, hi, rfl⟩ := ambient_supported width code.n (place b) _ j hj
    exact ⟨b, rfl, code, hT, i, hi, rfl⟩
  · cases hS

theorem addressedFactorM_onW {f : GroundFactor} {B : Set Address} (hf : address f ∈ B)
    {p : PauliString} (h : addressedFactorM T width place f = some p) :
    p.ops.length = width ∧ supportedIn (wiresOf T place B) p := by
  unfold addressedFactorM at h
  cases hT : T f.1 with
  | none => simp [hT] at h
  | some code =>
      simp only [hT, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨q, -, rfl⟩ := h
      refine ⟨ambient_width _ _ _ _, fun j hj ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := ambient_supported width code.n (place (address f)) q j hj
      exact ⟨address f, hf, code, hT, i, hi, rfl⟩

theorem mapM_factors_onW {B : Set Address} :
    ∀ {fs : List GroundFactor} {ps : List PauliString}, (∀ f ∈ fs, address f ∈ B) →
      fs.mapM (addressedFactorM T width place) = some ps →
      ∀ p ∈ ps, p.ops.length = width ∧ supportedIn (wiresOf T place B) p
  | [], ps, _, h => by simp at h; subst h; simp
  | f :: fs, ps, hB, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p, hp, ps', hps', rfl⟩ := h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact addressedFactorM_onW (hB f List.mem_cons_self) hp
      · exact mapM_factors_onW (fun g hg ↦ hB g (List.mem_cons_of_mem _ hg)) hps' q hq

/-- The parent supports of a target lie among those of any target with more blocks. -/
theorem mem_parentPaulisM {fs fs' : List GroundFactor}
    (h : ∀ f ∈ fs, ∃ f' ∈ fs', address f' = address f) {g : PauliString}
    (hg : g ∈ parentPaulisM T width place fs) : g ∈ parentPaulisM T width place fs' := by
  unfold parentPaulisM at hg ⊢
  obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hg
  refine List.mem_flatMap.mpr ⟨a, ?_, hga⟩
  unfold addresses at ha ⊢
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ha)
  obtain ⟨f', hf', he⟩ := h f hf
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f', hf', he⟩)

theorem mapM_mem_some {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {ps : List β}, l.mapM g = some ps → ∀ y ∈ l, ∃ p ∈ ps, g y = some p
  | [], _, _, y, hy => absurd hy List.not_mem_nil
  | x :: l, ps, h, y, hy => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨p, hp, ps', hps', rfl⟩ := h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨p, List.mem_cons_self, hp⟩
      · obtain ⟨q, hq, hgq⟩ := mapM_mem_some hps' y hy
        exact ⟨q, List.mem_cons_of_mem _ hq, hgq⟩

/-- **The code model's logicals split at the first factor**: the interpretation of `x :: l` is
`x`'s factor before `l`'s, its certificate restricts to both, and the factors pairwise commute. -/
theorem codeModelM_logical_cons (x : GroundFactor) (l : List GroundFactor)
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (h : (codeModelM T width place deliver).logical (x :: l) = some P) :
    ∃ A B, (codeModelM T width place deliver).logical [x] = some A ∧
      (codeModelM T width place deliver).logical l = some B ∧ P = A * B ∧
      ∀ y ∈ l, ∀ C, (codeModelM T width place deliver).logical [y] = some C → A * C = C * A := by
  obtain ⟨I, hI, hq, rfl⟩ := codeModelM_logical h
  simp only [interpretM, List.mapM_cons, Option.bind_eq_bind, Option.map_eq_some_iff,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hI
  obtain ⟨_, ⟨px, hpx, ps, hps, rfl⟩, rfl⟩ := hI
  simp only [quantumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_cons, forall_eq_or_imp, List.pairwise_cons] at hq
  obtain ⟨⟨⟨hrx, hrs⟩, ⟨hcx, hcs⟩⟩, hpar⟩ := hq
  have hsub₁ : ∀ f ∈ [x], ∃ f' ∈ x :: l, address f' = address f := fun f hf ↦
    ⟨f, by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self, rfl⟩
  have hsub₂ : ∀ f ∈ l, ∃ f' ∈ x :: l, address f' = address f := fun f hf ↦
    ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
  have hx : (codeModelM T width place deliver).logical [x] =
      some (observable width ⟨[px], parentPaulisM T width place [x]⟩) := by
    simp only [codeModelM, interpretM, List.mapM_cons, List.mapM_nil, hpx, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.map_some]
    rw [ite_eq_left]
    simp only [quantumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_singleton, forall_eq, List.pairwise_singleton, and_true]
    exact ⟨hrx, fun g hg ↦ ⟨(hpar g (mem_parentPaulisM hsub₁ hg)).1,
      (hpar g (mem_parentPaulisM hsub₁ hg)).2.1⟩⟩
  have hl : (codeModelM T width place deliver).logical l =
      some (observable width ⟨ps, parentPaulisM T width place l⟩) := by
    simp only [codeModelM, interpretM, hps, Option.map_some]
    rw [ite_eq_left]
    simp only [quantumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨hrs, hcs⟩, fun g hg ↦ ⟨(hpar g (mem_parentPaulisM hsub₂ hg)).1,
      (hpar g (mem_parentPaulisM hsub₂ hg)).2.2⟩⟩
  refine ⟨_, _, hx, hl, ?_, ?_⟩
  · simp only [observable, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
      Matrix.mul_one]
  · intro y hy C hC
    obtain ⟨py, hpy, hgy⟩ := mapM_mem_some hps y hy
    have hC' : (codeModelM T width place deliver).logical [y] =
        some (observable width ⟨[py], parentPaulisM T width place [y]⟩) := by
      obtain ⟨J, hJ, -, rfl⟩ := codeModelM_logical hC
      simp only [interpretM, List.mapM_cons, List.mapM_nil, hgy, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq] at hJ
      subst hJ
      exact hC
    rw [hC] at hC'
    cases hC'
    simp only [observable, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one]
    exact signedMatrix_commutes width px py hrx.1 (hrs py hpy).1 (hcx py hpy)

/-- **The Pauli part of the locality law holds for the multi-family code model**, given that
distinct valid blocks occupy disjoint wires. -/
noncomputable def codeModelM_local (valid : Set Address) (hp : PlacementDisjoint T place valid) :
    (codeModelM T width place deliver).Local where
  valid := valid
  on B := onW width (wiresOf T place B)
  on_mono h := onW_mono width (wiresOf_mono T place h)
  one_on B := one_onW width _
  on_star h := onW_star width _ h
  logical_on t P h := by
    obtain ⟨I, hI, -, rfl⟩ := codeModelM_logical h
    simp only [interpretM, Option.map_eq_some_iff] at hI
    obtain ⟨ps, hps, rfl⟩ := hI
    have hall := mapM_factors_onW (B := {b | b ∈ parentBlocks t})
      (fun f hf ↦ by
        show address f ∈ parentBlocks t
        unfold parentBlocks
        exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)) hps
    exact prod_onW width _ fun A hA ↦ by
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hA
      exact signed_onW width _ p (hall p hp').1 (hall p hp').2
  logical_cons x l P h := codeModelM_logical_cons x l P h
  check_on b S h := checksM_onW b S h
  commute hB hB' hd hA hA' := onW_commute width (wiresOf_disjoint hp hB hB' hd) hA hA'

end FormalRV.Compile.Passes.LayoutM

/-! ## `multiPlace` keeps distinct valid blocks on disjoint wires -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix FormalRV.QParamQEC.Syntax FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.CodeInterpretation FormalRV.Compile.Passes.QecSemantics

/-- Two different families found by `segFind` occupy disjoint wire intervals. -/
theorem segFind_disjoint : ∀ (segs : List Seg) (F G : String) (nbF kbF nbG kbG : Nat) (sF sG : Seg),
    F ≠ G → segFind segs F = some (nbF, kbF, sF) → segFind segs G = some (nbG, kbG, sG) →
      nbF + sF.code.n * sF.count ≤ nbG ∨ nbG + sG.code.n * sG.count ≤ nbF
  | [], _, _, _, _, _, _, _, _, _, hF, _ => by simp [segFind] at hF
  | t :: r, F, G, nbF, kbF, nbG, kbG, sF, sG, hFG, hF, hG => by
      by_cases htF : t.name = F
      · have htG : t.name ≠ G := fun h ↦ hFG (htF ▸ h)
        simp only [segFind, htF, ite_true] at hF
        simp only [segFind, htG, ite_false, Option.map_eq_some_iff] at hG
        obtain ⟨⟨x1, x2, x3⟩, -, hx⟩ := hG
        simp only [Prod.mk.injEq] at hF hx
        obtain ⟨rfl, -, rfl⟩ := hF
        obtain ⟨rfl, -, -⟩ := hx
        left; omega
      · by_cases htG : t.name = G
        · simp only [segFind, htG, ite_true] at hG
          simp only [segFind, htF, ite_false, Option.map_eq_some_iff] at hF
          obtain ⟨⟨x1, x2, x3⟩, -, hx⟩ := hF
          simp only [Prod.mk.injEq] at hG hx
          obtain ⟨rfl, -, rfl⟩ := hG
          obtain ⟨rfl, -, -⟩ := hx
          right; omega
        · simp only [segFind, htF, htG, ite_false, Option.map_eq_some_iff] at hF hG
          obtain ⟨⟨x1, x2, x3⟩, hxF, hx⟩ := hF
          obtain ⟨⟨y1, y2, y3⟩, hyG, hy⟩ := hG
          simp only [Prod.mk.injEq] at hx hy
          obtain ⟨rfl, -, rfl⟩ := hx
          obtain ⟨rfl, -, rfl⟩ := hy
          rcases segFind_disjoint r F G x1 x2 y1 y2 _ _ hFG hxF hyG with h | h
          · left; omega
          · right; omega

/-- Distinct block indices of one code give distinct wires. -/
theorem block_wire_ne {n b b' i i' : Nat} (hb : b ≠ b') (hi : i < n) (hi' : i' < n) :
    n * b + i ≠ n * b' + i' := by
  intro h
  have h1 : (n * b + i) / n = b := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  have h2 : (n * b' + i') / n = b' := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi', Nat.zero_add]
  exact hb (h1.symm.trans (h ▸ h2))

/-- The valid blocks of the multi-family register: logical-ancilla blocks below `ca`, and blocks
of a data segment below its count. -/
def multiValid (data : List Seg) (ca : Nat) : Set Address :=
  {a | (a.1 = "LogicalAncilla" ∧ a.2 < ca) ∨
    (a.1 ≠ "LogicalAncilla" ∧ ∃ nb kb s, segFind data a.1 = some (nb, kb, s) ∧ a.2 < s.count)}

theorem multiPlace_disjoint (data : List Seg) (anc : CodeBlock) (ca : Nat) :
    PlacementDisjoint (multiCode data anc) (multiPlace data anc) (multiValid data ca) := by
  rintro ⟨F, b⟩ ha ⟨G, b'⟩ ha' hne code code' i i' hT hT' hi hi'
  simp only [multiValid, Set.mem_ofPred_eq] at ha ha'
  simp only [multiPlace]
  rcases ha with ⟨hF, hb⟩ | ⟨hF, nb, kb, s, hs, hb⟩ <;>
    rcases ha' with ⟨hG, hb'⟩ | ⟨hG, nb', kb', s', hs', hb'⟩
  · -- two ancilla blocks
    subst hF; subst hG
    simp only [multiCode, ite_true, Option.some.injEq] at hT hT'
    subst hT; subst hT'
    have hbb : b ≠ b' := fun h ↦ hne (by rw [h])
    simp only [ite_true]
    have := block_wire_ne hbb hi hi'
    omega
  · -- ancilla, data
    subst hF
    simp only [multiCode, ite_true, Option.some.injEq] at hT
    simp only [ite_true, hG, ite_false, hs']
    have := (segFind_bound data G nb' kb' s' hs').1
    simp only [multiCode, hG, ite_false, hs', Option.map_some, Option.some.injEq] at hT'
    subst hT'
    have : s'.code.n * b' + i' < s'.code.n * s'.count := by
      calc s'.code.n * b' + i' < s'.code.n * b' + s'.code.n := by omega
        _ = s'.code.n * (b' + 1) := by ring
        _ ≤ s'.code.n * s'.count := Nat.mul_le_mul_left _ hb'
    omega
  · -- data, ancilla
    subst hG
    simp only [multiCode, ite_true, Option.some.injEq] at hT'
    simp only [ite_true, hF, ite_false, hs]
    have := (segFind_bound data F nb kb s hs).1
    simp only [multiCode, hF, ite_false, hs, Option.map_some, Option.some.injEq] at hT
    subst hT
    have : s.code.n * b + i < s.code.n * s.count := by
      calc s.code.n * b + i < s.code.n * b + s.code.n := by omega
        _ = s.code.n * (b + 1) := by ring
        _ ≤ s.code.n * s.count := Nat.mul_le_mul_left _ hb
    omega
  · -- two data blocks
    simp only [hF, hG, ite_false, hs, hs']
    simp only [multiCode, hF, ite_false, hs, Option.map_some, Option.some.injEq] at hT
    simp only [multiCode, hG, ite_false, hs', Option.map_some, Option.some.injEq] at hT'
    subst hT; subst hT'
    have bound (s : Seg) (b i : Nat) (hb : b < s.count) (hi : i < s.code.n) :
        s.code.n * b + i < s.code.n * s.count := by
      calc s.code.n * b + i < s.code.n * b + s.code.n := by omega
        _ = s.code.n * (b + 1) := by ring
        _ ≤ s.code.n * s.count := Nat.mul_le_mul_left _ hb
    by_cases hFG : F = G
    · subst hFG
      rw [hs] at hs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs'
      obtain ⟨rfl, -, rfl⟩ := hs'
      have hbb : b ≠ b' := fun h ↦ hne (by rw [h])
      have := block_wire_ne hbb hi hi'
      omega
    · have h1 := bound s b i hb hi
      have h2 := bound s' b' i' hb' hi'
      rcases segFind_disjoint data F G nb kb nb' kb' s s' hFG hs hs' with h | h <;> omega

/-- **The locality law (Pauli part) for the multi-family model**, with its valid blocks. -/
noncomputable def multiModel_local (data : List Seg) (anc : CodeBlock) (ca : Nat)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ (segsN data + anc.n * ca))) (Fin (2 ^ (segsN data + anc.n * ca))) ℂ →
        Matrix (Fin (2 ^ (segsN data + anc.n * ca))) (Fin (2 ^ (segsN data + anc.n * ca))) ℂ)) :
    (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
    deliver).Local :=
  codeModelM_local (multiValid data ca) (multiPlace_disjoint data anc ca)

end FormalRV.Compile.Passes.LayoutM

