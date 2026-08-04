/-
  FormalRV.QEC.Semantics.ParallelPPMGeneral
  ─────────────────────────────────────────
  **★★★★★★ PARALLEL PPM, FOR ANY GADGET AT ANY WIDTH.**

  `ParallelPPMCapstone` proves the result for `lpBatch2` with its four generators named explicitly.
  That is a demonstration, not a theory: it does not scale to a larger code, a wider batch, or a
  different sector.  This module removes every one of those restrictions.

  ```
      parallel_ppm_general :
        ∀ gadget, ∀ selection of generators, ∀ outcome string of matching length,
        given   (i)  the selected rows lie in the merged generator set,
                (ii) the merged set is isotropic          — the checker's own clause,
                (iii) the selected rows are single-sector — X-type or Z-type,
        the target's operator acts on the branch by the sign of the XOR of the outcomes.
  ```

  Nothing is fixed: not the code, not `t`, not the width, not which generators are chosen.  The
  `lpBatch2` capstone becomes one instantiation (§5), and a larger LP code would be another with no
  new proof.

  ## ★ THE TWO SECTORS

  The operator homomorphism `rowMat (p ⊕ q) = rowMat p · rowMat q` is exact on the **X-type** sector
  and, dually, on the **Z-type** sector, because `X^aX^b = X^{a⊕b}` and `Z^aZ^b = Z^{a⊕b}` carry no
  phase.  §2 and §3 prove both, so a CSS gadget measuring an X-type target and one measuring a
  Z-type target are both covered — `lpBatch2` and `lpZ0` respectively.

  ## ⚠ WHAT GENUINELY MIXED TYPES NEED, AND WHY IT IS NOT HERE

  For a selection mixing the sectors the homomorphism is only *projective*, and the phase is a
  **fourth** root of unity, not a sign: `X·Z = −iY` while `Z·X = +iY`.  A ±1-valued correction
  cannot express it, so `sgn` is the wrong codomain and the decode theorem would need a
  `ZMod 4`-graded phase.  That is a real extension, and §6 states it as an obligation rather than
  pretending the present lemmas cover it.

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration.
-/
import FormalRV.QEC.Semantics.ParallelPPMCapstone
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.General

open Matrix
open FormalRV.BQCode
open FormalRV.PauliRotation
open FormalRV.Framework.LDPC
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Semantics.Symp.SympGadget
open FormalRV.QEC.Semantics.LPSuite
open FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.SympBridge
open FormalRV.QEC.Semantics.Capstone

/-! ## §1. ★★ THE IDENTITY OPERATOR. -/

theorem opsMat_allI (n : Nat) : opsMat n (fun _ => Pauli.I) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
            (opsMat n (fun _ => Pauli.I)) (Pauli.I).toMatrix) = 1
      rw [ih, Matrix.reindex_apply]
      show Matrix.submatrix (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ) 1 (Pauli.I).toMatrix) _ _ = 1
      have hI : (Pauli.I).toMatrix = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.toMatrix, Matrix.one_apply]
      rw [hI, Matrix.kroneckerMap_one_one (· * ·) zero_mul mul_zero (one_mul 1)]
      exact Matrix.submatrix_one _ finProdFinEquiv.symm.injective

theorem xs_zero_vec (m : Nat) : xs m (zero_vec (2 * m)) = zero_vec m := by
  show (List.replicate (2*m) false).take m = List.replicate m false
  rw [List.take_replicate]
  congr 1
  omega

theorem zs_zero_vec (m : Nat) : zs m (zero_vec (2 * m)) = zero_vec m := by
  show (List.replicate (2*m) false).drop m = List.replicate m false
  rw [List.drop_replicate]
  congr 1
  omega

theorem pauliFn_all_zero (m : Nat) : pauliFn (zero_vec m) (zero_vec m) = fun _ => Pauli.I := by
  funext i
  show pauliOfBits ((zero_vec m).getD i false) ((zero_vec m).getD i false) = _
  rw [zero_vec_getD]
  rfl

/-- **★★ THE EMPTY PRODUCT IS THE IDENTITY OPERATOR.**  The base case of §4's induction. -/
theorem rowMat_zero (m : Nat) : rowMat m (zero_vec (2 * m)) = 1 := by
  unfold rowMat
  rw [xs_zero_vec, zs_zero_vec, pauliFn_all_zero, opsMat_allI]

/-! ## §2. ★★★ THE Z-SECTOR HOMOMORPHISM (the dual of the capstone's X-sector one). -/

theorem pauliFn_zero_x (x z : BoolVec) (hx : ∀ i, x.getD i false = false) :
    pauliFn x z = pauliFn [] z := by
  funext i
  show pauliOfBits (x.getD i false) (z.getD i false) = pauliOfBits _ (z.getD i false)
  rw [hx i]
  rfl

theorem pauliFn_shift_nil_z (c : Bool) (cs : BoolVec) :
    (fun i => pauliFn [] (c :: cs) (i + 1)) = pauliFn [] cs := by
  funext i; rfl

/-- Single-qubit: `Z^a Z^b = Z^{a ⊕ b}`. -/
theorem toMatrix_zMul (a b : Bool) :
    (pauliOfBits false a).toMatrix * (pauliOfBits false b).toMatrix
      = (pauliOfBits false (a != b)).toMatrix := by
  cases a <;> cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliOfBits, Pauli.toMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- **★★★★★ THE Z-TYPE HOMOMORPHISM.**  Same induction as the X-type one, dual base case. -/
theorem opsMat_zType_mul : ∀ (n : Nat) (a b : BoolVec), a.length = n → b.length = n →
    opsMat n (pauliFn [] (vec_xor a b)) = opsMat n (pauliFn [] a) * opsMat n (pauliFn [] b) := by
  intro n
  induction n with
  | zero => intro a b _ _; simp [opsMat]
  | succ n ih =>
      intro a b ha hb
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
      cases b with
      | nil => simp at hb
      | cons b₀ bs =>
      have hR : opsMat (n + 1) (pauliFn [] (a₀ :: as)) * opsMat (n + 1) (pauliFn [] (b₀ :: bs))
          = Matrix.submatrix (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (pauliFn [] as) * opsMat n (pauliFn [] bs))
              ((pauliOfBits false a₀).toMatrix * (pauliOfBits false b₀).toMatrix))
              (finProdFinEquiv.symm) (finProdFinEquiv.symm) := by
        show Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
                (opsMat n (fun i => pauliFn [] (a₀ :: as) (i + 1)))
                (pauliFn [] (a₀ :: as) 0).toMatrix)
            * Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * ·)
                (opsMat n (fun i => pauliFn [] (b₀ :: bs) (i + 1)))
                (pauliFn [] (b₀ :: bs) 0).toMatrix) = _
        rw [pauliFn_shift_nil_z, pauliFn_shift_nil_z, Matrix.reindex_apply, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
            ← Matrix.mul_kronecker_mul]
        rfl
      rw [hR]
      show Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (fun i => pauliFn [] ((a₀ != b₀) :: vec_xor as bs) (i + 1)))
              (pauliFn [] ((a₀ != b₀) :: vec_xor as bs) 0).toMatrix) = _
      rw [pauliFn_shift_nil_z, Matrix.reindex_apply]
      show Matrix.submatrix (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (pauliFn [] (vec_xor as bs)))
              (pauliOfBits false (a₀ != b₀)).toMatrix) _ _ = _
      rw [ih as bs (by simpa using ha) (by simpa using hb), ← toMatrix_zMul]

/-- The symplectic form, Z-sector. -/
theorem rowMat_zType_mul (m : Nat) (p q : SPauli)
    (hp : (zs m p).length = m) (hq : (zs m q).length = m)
    (hpx : xs m p = zero_vec m) (hqx : xs m q = zero_vec m) :
    rowMat m (vec_xor p q) = rowMat m p * rowMat m q := by
  have hxx : xs m (vec_xor p q) = zero_vec m := by
    rw [xs_vec_xor, hpx, hqx, vec_xor_zero_self]
  unfold rowMat
  rw [pauliFn_zero_x (xs m (vec_xor p q)) (zs m (vec_xor p q))
        (fun i => by rw [hxx]; exact zero_vec_getD m i),
      pauliFn_zero_x (xs m p) (zs m p) (fun i => by rw [hpx]; exact zero_vec_getD m i),
      pauliFn_zero_x (xs m q) (zs m q) (fun i => by rw [hqx]; exact zero_vec_getD m i),
      zs_vec_xor, opsMat_zType_mul m (zs m p) (zs m q) hp hq]

/-! ## §3. ★★ SECTORS ARE PRESERVED BY THE FOLD. -/

/-- A list of rows, all X-type, folds to an X-type row. -/
theorem foldr_zs_zero (m : Nat) : ∀ (rs : List SPauli),
    (∀ r ∈ rs, zs m r = zero_vec m) →
    zs m (rs.foldr vec_xor (zero_vec (2 * m))) = zero_vec m
  | [], _ => zs_zero_vec m
  | r :: rest, h => by
      show zs m (vec_xor r (rest.foldr vec_xor (zero_vec (2 * m)))) = _
      rw [zs_vec_xor, h r List.mem_cons_self,
          foldr_zs_zero m rest (fun x hx => h x (List.mem_cons_of_mem _ hx)),
          vec_xor_zero_self]

theorem foldr_xs_zero (m : Nat) : ∀ (rs : List SPauli),
    (∀ r ∈ rs, xs m r = zero_vec m) →
    xs m (rs.foldr vec_xor (zero_vec (2 * m))) = zero_vec m
  | [], _ => xs_zero_vec m
  | r :: rest, h => by
      show xs m (vec_xor r (rest.foldr vec_xor (zero_vec (2 * m)))) = _
      rw [xs_vec_xor, h r List.mem_cons_self,
          foldr_xs_zero m rest (fun x hx => h x (List.mem_cons_of_mem _ hx)),
          vec_xor_zero_self]

theorem foldr_xs_len (m : Nat) : ∀ (rs : List SPauli),
    (∀ r ∈ rs, (xs m r).length = m) →
    (xs m (rs.foldr vec_xor (zero_vec (2 * m)))).length = m
  | [], _ => by show (xs m (zero_vec (2 * m))).length = m
                rw [xs_zero_vec]; simp [zero_vec]
  | r :: rest, h => by
      show (xs m (vec_xor r (rest.foldr vec_xor (zero_vec (2 * m))))).length = _
      rw [xs_vec_xor, vec_xor_length, h r List.mem_cons_self,
          foldr_xs_len m rest (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.min_self]

theorem foldr_zs_len (m : Nat) : ∀ (rs : List SPauli),
    (∀ r ∈ rs, (zs m r).length = m) →
    (zs m (rs.foldr vec_xor (zero_vec (2 * m)))).length = m
  | [], _ => by show (zs m (zero_vec (2 * m))).length = m
                rw [zs_zero_vec]; simp [zero_vec]
  | r :: rest, h => by
      show (zs m (vec_xor r (rest.foldr vec_xor (zero_vec (2 * m))))).length = _
      rw [zs_vec_xor, vec_xor_length, h r List.mem_cons_self,
          foldr_zs_len m rest (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.min_self]

/-! ## §4. ★★★★★ THE PRODUCT OF ANY NUMBER OF GENERATORS. -/

/-- **★★★★★ THE LIST HOMOMORPHISM, X-SECTOR.**  ∀ list of X-type rows: the product of their
operators is the operator of their `GF(2)` sum. -/
theorem prod_rowMat_xType (m : Nat) : ∀ (rs : List SPauli),
    (∀ r ∈ rs, (xs m r).length = m) → (∀ r ∈ rs, zs m r = zero_vec m) →
    (rs.map (rowMat m)).prod = rowMat m (rs.foldr vec_xor (zero_vec (2 * m)))
  | [], _, _ => by simp [rowMat_zero]
  | r :: rest, hl, hz => by
      have hlr : ∀ x ∈ rest, (xs m x).length = m := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hzr : ∀ x ∈ rest, zs m x = zero_vec m := fun x hx => hz x (List.mem_cons_of_mem _ hx)
      show rowMat m r * (rest.map (rowMat m)).prod = _
      rw [prod_rowMat_xType m rest hlr hzr]
      exact (rowMat_xType_mul m r (rest.foldr vec_xor (zero_vec (2 * m)))
        (hl r List.mem_cons_self) (foldr_xs_len m rest hlr)
        (hz r List.mem_cons_self) (foldr_zs_zero m rest hzr)).symm

/-- **★★★★★ THE LIST HOMOMORPHISM, Z-SECTOR.** -/
theorem prod_rowMat_zType (m : Nat) : ∀ (rs : List SPauli),
    (∀ r ∈ rs, (zs m r).length = m) → (∀ r ∈ rs, xs m r = zero_vec m) →
    (rs.map (rowMat m)).prod = rowMat m (rs.foldr vec_xor (zero_vec (2 * m)))
  | [], _, _ => by simp [rowMat_zero]
  | r :: rest, hl, hxt => by
      have hlr : ∀ x ∈ rest, (zs m x).length = m := fun x hm => hl x (List.mem_cons_of_mem _ hm)
      have hxr : ∀ x ∈ rest, xs m x = zero_vec m := fun x hm => hxt x (List.mem_cons_of_mem _ hm)
      show rowMat m r * (rest.map (rowMat m)).prod = _
      rw [prod_rowMat_zType m rest hlr hxr]
      exact (rowMat_zType_mul m r (rest.foldr vec_xor (zero_vec (2 * m)))
        (hl r List.mem_cons_self) (foldr_zs_len m rest hlr)
        (hxt r List.mem_cons_self) (foldr_xs_zero m rest hxr)).symm

/-! ## §5. ★★★★★★ THE GENERAL THEOREM. -/

/-- **★★★★★★ PARALLEL PPM, FOR ANY GADGET, ANY BATCH WIDTH, ANY CODE SIZE.**

Hypotheses, all discharged by the checker or by shape:
* `hsub`   — the selected generators come from the merged set;
* `hiso`   — the merged set is isotropic: **the clause the verifier already runs**;
* `hwid`   — rows have full symplectic width;
* `hxlen`, `hxtype` — the selection is X-type (single-sector);
* `hT`     — the target is the `GF(2)` sum of the selection: **this is `recipeOK`**.

Conclusion: the target's operator acts on the selected branch by the sign of the XOR of the
outcomes.  No width, no code, no `t` appears as a numeral anywhere. -/
theorem parallel_ppm_general (m : Nat) (S : BoolMat) (rs : List SPauli) (out : List Bool) (T : SPauli)
    (hsub : ∀ r ∈ rs, r ∈ S)
    (hiso : isotropic m S = true)
    (hwid : ∀ r ∈ S, r.length = 2 * m)
    (hxlen : ∀ r ∈ rs, (xs m r).length = m)
    (hxtype : ∀ r ∈ rs, zs m r = zero_vec m)
    (hout : rs.length = out.length)
    (hT : rs.foldr vec_xor (zero_vec (2 * m)) = T) :
    rowMat m T * bigProj (rs.map (rowMat m)) out
      = sgn (out.foldr xor false) • bigProj (rs.map (rowMat m)) out := by
  have hprod : (rs.map (rowMat m)).prod = rowMat m T := by
    rw [prod_rowMat_xType m rs hxlen hxtype, hT]
  have h := decode_reads_product (rs.map (rowMat m)) out (by simpa using hout)
    (by intro M hM
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hM
        exact opsMat_mul_self m _)
    (by intro M hM N hN
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hM
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hN
        exact isotropic_gives_commuting m S hwid hiso r (hsub r hr) t (hsub t ht))
  rwa [hprod] at h

/-- The Z-sector form of the same theorem. -/
theorem parallel_ppm_general_z (m : Nat) (S : BoolMat) (rs : List SPauli) (out : List Bool)
    (T : SPauli)
    (hsub : ∀ r ∈ rs, r ∈ S) (hiso : isotropic m S = true)
    (hwid : ∀ r ∈ S, r.length = 2 * m)
    (hzlen : ∀ r ∈ rs, (zs m r).length = m) (hztype : ∀ r ∈ rs, xs m r = zero_vec m)
    (hout : rs.length = out.length)
    (hT : rs.foldr vec_xor (zero_vec (2 * m)) = T) :
    rowMat m T * bigProj (rs.map (rowMat m)) out
      = sgn (out.foldr xor false) • bigProj (rs.map (rowMat m)) out := by
  have hprod : (rs.map (rowMat m)).prod = rowMat m T := by
    rw [prod_rowMat_zType m rs hzlen hztype, hT]
  have h := decode_reads_product (rs.map (rowMat m)) out (by simpa using hout)
    (by intro M hM
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hM
        exact opsMat_mul_self m _)
    (by intro M hM N hN
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hM
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hN
        exact isotropic_gives_commuting m S hwid hiso r (hsub r hr) t (hsub t ht))
  rwa [hprod] at h

/-! ## §6. ★★★ THE CAPSTONE AS AN INSTANCE, AND THE REMAINING EXTENSION. -/

/-- **★★★★★ `lpBatch2` IS NOW A COROLLARY**, not a special construction: the same theorem that would
serve a `[[1122,148]]` code with `t = 66`. -/
theorem lpBatch2_via_general (out : List Bool) (hout : out.length = 2) :
    rowMat 17 (lpBatch2.lift (lpBatch2.targets.getD 0 []))
        * bigProj ([r6, r7].map (rowMat 17)) out
      = sgn (out.foldr xor false) • bigProj ([r6, r7].map (rowMat 17)) out := by
  refine parallel_ppm_general 17 lpBatch2.mergedS [r6, r7] out _ ?_ (by decide) mergedS_len
    ?_ ?_ (by simp [hout]) (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h <;> subst h
    · exact r6_mem
    · exact r7_mem
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h <;> subst h
    · exact sel_len.1
    · exact sel_len.2.1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h <;> subst h
    · exact sel_xType.1
    · exact sel_xType.2.1

/-- **⚠★★★ GENUINELY MIXED SECTORS ARE NOT COVERED, AND HERE IS WHY.**

`X·Z = −iY` while `Z·X = +iY`: the discrepancy is a *fourth* root of unity, not a sign.  So no
`±1`-valued correction can make `rowMat` multiplicative across sectors, and `sgn : Bool → ℂ` is the
wrong codomain — a `ZMod 4`-graded phase is needed.  Exhibited rather than asserted. -/
theorem mixed_sector_needs_a_fourth_root :
    (pauliOfBits true false).toMatrix * (pauliOfBits false true).toMatrix
      ≠ (pauliOfBits false true).toMatrix * (pauliOfBits true false).toMatrix
    ∧ (pauliOfBits true false).toMatrix * (pauliOfBits false true).toMatrix
      ≠ (pauliOfBits true true).toMatrix
    ∧ (pauliOfBits true false).toMatrix * (pauliOfBits false true).toMatrix
      ≠ -(pauliOfBits true true).toMatrix := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    (have := congrFun (congrFun h 0) 1
     simp [pauliOfBits, Pauli.toMatrix, Matrix.mul_apply, Fin.sum_univ_two,
           Complex.ext_iff] at this
     try norm_num at this)

/-! ## §7. THE GATE. -/

#verify_clean opsMat_allI
#verify_clean xs_zero_vec
#verify_clean zs_zero_vec
#verify_clean pauliFn_all_zero
#verify_clean rowMat_zero
#verify_clean pauliFn_zero_x
#verify_clean pauliFn_shift_nil_z
#verify_clean toMatrix_zMul
#verify_clean opsMat_zType_mul
#verify_clean rowMat_zType_mul
#verify_clean foldr_zs_zero
#verify_clean foldr_xs_zero
#verify_clean foldr_xs_len
#verify_clean foldr_zs_len
#verify_clean prod_rowMat_xType
#verify_clean prod_rowMat_zType
#verify_clean parallel_ppm_general
#verify_clean parallel_ppm_general_z
#verify_clean lpBatch2_via_general
#verify_clean mixed_sector_needs_a_fourth_root

end FormalRV.QEC.Semantics.General
