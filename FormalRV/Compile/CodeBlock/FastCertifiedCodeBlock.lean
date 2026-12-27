import FormalRV.Compile.CodeBlock.CertifiedCodeBlock

/-!
# Sparse-column checks for certified code blocks

`CertifiedCodeBlock.fromSeeds` computes every encoder column as a sparse list
(`ExactMatrixCompleteness.projected`). A signed Pauli matrix is a signed permutation, so each
matrix law of a `CertifiedCodeBlock.Certificate` is decided on these lists: a Pauli moves and
signs the listed basis states (`FastEncodingCompleteness.action`), a Gram entry sums over one
column's entries, and two columns are compared only at their listed indices. The dense
products over `2 ^ n` indices are never formed.

Each check implies the dense predicate it replaces (`gramCheck_sound`,
`stabilizerCheck_sound`, `completeCheck_sound`, `logicalCheck_sound`). `ofChecks` assembles a
certificate whose data are exactly those of `fromSeeds`, so the producer accepts the same
seeds (`ofChecks_accepted`).
-/

namespace FormalRV.Compile.FastCertifiedCodeBlock

open FormalRV.QParamQEC.Syntax FormalRV.PPM.Prog FormalRV.Framework.PauliSem
open CodeInterpretation ExactCodeEncoder FastEncodingCompleteness
open scoped Matrix

local notation "GI" => GaussianInt

section Sparse

variable {P : Type*} [DecidableEq P]

theorem values_eq_zero (xs : Sparse P) (i : P) (h : ∀ e ∈ xs, e.1 ≠ i) : values xs i = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
      obtain ⟨j, c⟩ := e
      have hj : j ≠ i := h (j, c) List.mem_cons_self
      simp only [values, Pi.add_apply, Pi.single_apply, ite_eq_right (Ne.symm hj), zero_add]
      exact ih fun e he ↦ h e (List.mem_cons_of_mem _ he)

/-- Two sparse columns agree at every index they list. -/
def same (xs ys : Sparse P) : Bool :=
  (xs ++ ys).all fun e ↦ decide (values xs e.1 = values ys e.1)

/-- Agreement at the listed indices is agreement everywhere: elsewhere both columns vanish. -/
theorem values_eq_of_same {xs ys : Sparse P} (h : same xs ys = true) : values xs = values ys := by
  funext i
  by_cases hi : ∃ e ∈ xs ++ ys, e.1 = i
  · obtain ⟨e, he, rfl⟩ := hi
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  · simp only [not_exists, not_and] at hi
    rw [values_eq_zero xs i fun e he ↦ hi e (List.mem_append_left _ he),
      values_eq_zero ys i fun e he ↦ hi e (List.mem_append_right _ he)]

def scale (c : GI) (xs : Sparse P) : Sparse P := xs.map fun e ↦ (e.1, e.2 * c)

theorem values_scale (c : GI) (xs : Sparse P) (i : P) :
    values (scale c xs) i = values xs i * c := by
  induction xs with
  | nil => simp [scale, values]
  | cons e xs ih =>
      obtain ⟨j, d⟩ := e
      simp only [scale, List.map_cons, values, Pi.add_apply] at ih ⊢
      rw [ih, add_mul]
      congr 1
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]

theorem values_append (xs ys : Sparse P) : values (xs ++ ys) = values xs + values ys := by
  induction xs with
  | nil => simp [values]
  | cons e xs ih =>
      obtain ⟨j, c⟩ := e
      simp only [List.cons_append, values, ih, add_assoc]

theorem values_flatMap {L : Type*} (ls : List L) (f : L → Sparse P) (i : P) :
    values (ls.flatMap f) i = (ls.map fun l ↦ values (f l) i).sum := by
  induction ls with
  | nil => simp [values]
  | cons l ls ih =>
      simp only [List.flatMap_cons, values_append, Pi.add_apply, ih, List.map_cons, List.sum_cons]

variable [Fintype P]

theorem sum_star_mul (xs : Sparse P) (f : P → GI) :
    ∑ i, star (values xs i) * f i = (xs.map fun e ↦ star e.2 * f e.1).sum := by
  induction xs with
  | nil => simp [values]
  | cons e xs ih =>
      obtain ⟨j, c⟩ := e
      simp only [values, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, ih,
        List.map_cons, List.sum_cons]
      congr 1
      simp [Pi.single_apply, apply_ite star, ite_mul]

end Sparse

/-! ## Column matrices -/

variable {P : Type*} [Fintype P] [DecidableEq P] {m : Nat}

/-- The matrix whose `j`-th column is the sparse list `cols j`. -/
def columns (cols : Fin m → Sparse P) : Matrix P (Fin m) GI := fun i j ↦ values (cols j) i

omit [Fintype P] in
theorem columns_eq {f g : Fin m → Sparse P} (h : ∀ j, same (f j) (g j) = true) :
    columns f = columns g := by
  funext i j
  exact congrFun (values_eq_of_same (h j)) i

/-- A Gram entry sums over the entries of one column. -/
def gram (cols : Fin m → Sparse P) (l l' : Fin m) : GI :=
  ((cols l).map fun e ↦ star e.2 * values (cols l') e.1).sum

theorem conjTranspose_mul_columns (cols : Fin m → Sparse P) (l l' : Fin m) :
    ((columns cols)ᴴ * columns cols) l l' = gram cols l l' := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columns, gram]
  exact sum_star_mul (cols l) (values (cols l'))

def gramCheck (normSquared : Nat) (cols : Fin m → Sparse P) : Bool :=
  decide (0 < normSquared ∧
    ∀ l l' : Fin m, gram cols l l' = if l = l' then (normSquared : GI) else 0)

theorem gramCheck_sound {normSquared : Nat} {cols : Fin m → Sparse P}
    (h : gramCheck normSquared cols = true) :
    ExactMatrixEncoder.check (⟨normSquared, columns cols⟩ : ExactMatrixEncoder.Witness P (Fin m)) =
      true := by
  have hg := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨hg.1, Matrix.ext fun l l' ↦ ?_⟩
  change ((columns cols)ᴴ * columns cols) l l' = ((normSquared : GI) • (1 : Matrix _ _ GI)) l l'
  rw [conjTranspose_mul_columns, hg.2 l l']
  by_cases hl : l = l' <;> simp [Matrix.smul_apply, hl]

/-- `A * Aᴴ`, column `j`: the columns of `A` weighted by the conjugates of row `j`. -/
def outer (cols : Fin m → Sparse P) (j : P) : Sparse P :=
  (List.finRange m).flatMap fun l ↦ scale (star (values (cols l) j)) (cols l)

omit [Fintype P] in
theorem values_outer (cols : Fin m → Sparse P) (i j : P) :
    values (outer cols j) i = (columns cols * (columns cols)ᴴ) i j := by
  rw [outer, values_flatMap, Matrix.mul_apply, Fin.sum_univ_def]
  simp only [values_scale, columns, Matrix.conjTranspose_apply]

/-! ## Pauli actions on columns -/

theorem signed_mul_columns (n : Nat) (p : PauliString) (cols : Fin m → Sparse (Fin (2 ^ n))) :
    exactSigned n p * columns cols = columns fun j ↦ action n p (cols j) := by
  funext i j
  simp only [columns, values_action]
  rfl

omit [Fintype P] in
theorem columns_mul_signed (k : Nat) (word : PauliString) (cols : Fin (2 ^ k) → Sparse P) :
    columns cols * exactSigned k word = columns fun j ↦
      scale (ExactPauliAction.signed k word j).2 (cols (ExactPauliAction.signed k word j).1) := by
  funext i j
  simp only [Matrix.mul_apply, ExactPauliAction.signed_entry, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, columns, values_scale]

/-! ## The four checks -/

/-- Every declared stabilizer fixes every column. -/
def stabilizerCheck (code : CodeBlock) (cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))) :
    Bool :=
  code.stabs.all fun op ↦
    decide (∀ j, same (action code.n (denseOper code.n op) (cols j)) (cols j) = true)

theorem stabilizerCheck_sound {code : CodeBlock} {cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))}
    (h : stabilizerCheck code cols = true) :
    code.stabs.all (fun op ↦ decide
      (exactSigned code.n (denseOper code.n op) * columns cols = columns cols)) = true := by
  apply List.all_eq_true.mpr
  intro op hop
  apply decide_eq_true
  rw [signed_mul_columns]
  exact columns_eq (of_decide_eq_true (List.all_eq_true.mp h op hop))

/-- `2^s · A Aᴴ = N · ∏ (I + S)`, one projector column at a time. -/
def completeColumn (code : CodeBlock) (normSquared : Nat)
    (cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))) (j : Fin (2 ^ code.n)) : Bool :=
  same (scale ((2 ^ code.stabs.length : Nat) : GI) (outer cols j))
    (scale (normSquared : GI) (projector code.n code.stabs j))

def completeCheck (code : CodeBlock) (normSquared : Nat)
    (cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))) : Bool :=
  decide (∀ j : Fin (2 ^ code.n), completeColumn code normSquared cols j = true)

theorem completeCheck_sound {code : CodeBlock} {normSquared : Nat}
    {cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))}
    (h : completeCheck code normSquared cols = true) :
    ExactMatrixCompleteness.check code ⟨normSquared, columns cols⟩ = true := by
  apply decide_eq_true
  intro j i
  have hj := congrFun (values_eq_of_same (of_decide_eq_true h j)) i
  rw [values_scale, values_scale, values_outer] at hj
  simp only [Matrix.smul_apply, nsmul_eq_mul]
  rw [mul_comm, hj, mul_comm]

/-- Columns `size · index + r` for `r < size`: one bounded kernel computation per chunk. -/
def completeChunk (code : CodeBlock) (normSquared : Nat)
    (cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))) (size index : Nat) : Bool :=
  (List.range size).all fun r ↦
    if h : size * index + r < 2 ^ code.n then completeColumn code normSquared cols ⟨_, h⟩
    else true

/-- Chunks covering every column assemble the whole completeness check. -/
theorem completeCheck_of_chunks {code : CodeBlock} {normSquared : Nat}
    {cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))} (size count : Nat)
    (hcover : 2 ^ code.n ≤ size * count)
    (h : ∀ index < count, completeChunk code normSquared cols size index = true) :
    completeCheck code normSquared cols = true := by
  apply decide_eq_true
  intro j
  have hsize : 0 < size := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; simp at hcover
  have hidx : j.val / size < count := by
    rw [Nat.div_lt_iff_lt_mul hsize]
    have := j.isLt
    rw [Nat.mul_comm] at hcover
    omega
  have hr : j.val % size ∈ List.range size := List.mem_range.mpr (Nat.mod_lt _ hsize)
  have hc := List.all_eq_true.mp (h _ hidx) _ hr
  have heq : size * (j.val / size) + j.val % size = j.val := Nat.div_add_mod j.val size
  have hlt : size * (j.val / size) + j.val % size < 2 ^ code.n := by rw [heq]; exact j.isLt
  rw [dite_eq_left hlt] at hc
  convert hc using 2
  exact Fin.ext heq.symm

/-- Every canonical logical representative intertwines the columns with its logical word. -/
def logicalCheck (code : CodeBlock) (cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))) :
    Bool :=
  ([.x, .y, .z] : List PKind).all fun kind ↦ (List.finRange code.k).all fun i ↦
    match selectedLogical code kind i.val with
    | none => false
    | some p => decide (∀ j, same (action code.n p (cols j))
        (scale (ExactPauliAction.signed code.k (logicalWord code.k kind i.val) j).2
          (cols (ExactPauliAction.signed code.k (logicalWord code.k kind i.val) j).1)) = true)

theorem logicalCheck_sound {code : CodeBlock} {normSquared : Nat}
    {cols : Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n))} (h : logicalCheck code cols = true) :
    CertifiedCodeBlock.logicalCheck code ⟨normSquared, columns cols⟩ = true := by
  apply List.all_eq_true.mpr
  intro kind hkind
  apply List.all_eq_true.mpr
  intro i hi
  have hk := List.all_eq_true.mp (List.all_eq_true.mp h kind hkind) i hi
  cases hp : selectedLogical code kind i.val with
  | none => simp [hp] at hk
  | some p =>
      simp only [hp] at hk ⊢
      apply decide_eq_true
      rw [signed_mul_columns, columns_mul_signed]
      exact columns_eq (of_decide_eq_true hk)

/-! ## Assembly -/

/-- The columns `fromSeeds` generates: each seed's image under `∏ (I + S)`. -/
def seedColumns (code : CodeBlock) (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n)) :
    Fin (2 ^ code.k) → Sparse (Fin (2 ^ code.n)) :=
  fun j ↦ projector code.n code.stabs (seeds j)

theorem projected_eq (code : CodeBlock) (normSquared : Nat)
    (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n)) :
    ExactMatrixCompleteness.projected code normSquared seeds =
      ⟨normSquared, columns (seedColumns code seeds)⟩ := rfl

/-- A certificate from the sparse checks, on exactly the amplitudes `fromSeeds` computes. -/
def ofChecks (code : CodeBlock) (rank : CodeRankCertificate.Witness code) (normSquared : Nat)
    (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n))
    (hc : checkCode code = true) (hr : rank.Valid) (hk : rank.rank + code.k = code.n)
    (hg : gramCheck normSquared (seedColumns code seeds) = true)
    (hs : stabilizerCheck code (seedColumns code seeds) = true)
    (hp : completeCheck code normSquared (seedColumns code seeds) = true)
    (hl : logicalCheck code (seedColumns code seeds) = true) :
    CertifiedCodeBlock.Certificate code where
  checked := hc
  rankWitness := rank
  rankValid := hr
  rankCount := hk
  encoding :=
    { encoder := ⟨ExactMatrixCompleteness.projected code normSquared seeds, gramCheck_sound hg⟩
      stabilizers := stabilizerCheck_sound hs
      complete := completeCheck_sound hp }
  logical := logicalCheck_sound hl

theorem ofChecks_witness (code : CodeBlock) (rank : CodeRankCertificate.Witness code)
    (normSquared : Nat) (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n))
    (hc : checkCode code = true) (hr : rank.Valid) (hk : rank.rank + code.k = code.n)
    (hg : gramCheck normSquared (seedColumns code seeds) = true)
    (hs : stabilizerCheck code (seedColumns code seeds) = true)
    (hp : completeCheck code normSquared (seedColumns code seeds) = true)
    (hl : logicalCheck code (seedColumns code seeds) = true) :
    (ofChecks code rank normSquared seeds hc hr hk hg hs hp hl).encoding.encoder.witness =
      ExactMatrixCompleteness.projected code normSquared seeds := rfl

/-- The executable producer accepts the same rank witness, normalization and seeds. -/
theorem ofChecks_accepted (code : CodeBlock) (rank : CodeRankCertificate.Witness code)
    (normSquared : Nat) (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n))
    (hc : checkCode code = true) (hr : rank.Valid) (hk : rank.rank + code.k = code.n)
    (hg : gramCheck normSquared (seedColumns code seeds) = true)
    (hs : stabilizerCheck code (seedColumns code seeds) = true)
    (hp : completeCheck code normSquared (seedColumns code seeds) = true)
    (hl : logicalCheck code (seedColumns code seeds) = true) :
    (CertifiedCodeBlock.fromSeeds code rank normSquared seeds).isOk = true :=
  (ofChecks code rank normSquared seeds hc hr hk hg hs hp hl).accepted

#verify_clean values_eq_of_same
#verify_clean values_scale
#verify_clean values_flatMap
#verify_clean sum_star_mul
#verify_clean conjTranspose_mul_columns
#verify_clean gramCheck_sound
#verify_clean values_outer
#verify_clean signed_mul_columns
#verify_clean columns_mul_signed
#verify_clean stabilizerCheck_sound
#verify_clean completeCheck_sound
#verify_clean completeCheck_of_chunks
#verify_clean logicalCheck_sound
#verify_clean ofChecks
#verify_clean ofChecks_accepted

end FormalRV.Compile.FastCertifiedCodeBlock
