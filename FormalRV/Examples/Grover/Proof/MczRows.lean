import FormalRV.Examples.Grover.Proof.AndChainRows

/-!
# Grover corpus rows: the `mcz` matrix and rows

This part proves both arms of the `mcz` row, the corpus's first Σ-with-amplitudes row, through
`specTriple_of_conjugation`. `ConjBy` and `PermAct` build the conjugating matrix and its basis action
from the lowering's own shape, `mczMat` is the whole gadget's matrix, and `mczMat_on_input_band`
states that on a clean-ancilla input word it is the sign `(-1)^[x = 2^n - 1]`. `mcz_correct` covers the
and-chain arm at `n = m0 + 3` and `mcz_correct_n2` the bare `CZ(0,1)` arm at `n = 2`;
`mcz_row_holds_at_a_real_loop_cell` shows the row met where the loop runs.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.Examples.Grover

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Arithmetic

/-!
# THE `mcz` ROW OF `Grover.prog`, BOTH ARMS

`mcz` is the corpus's first Σ-with-amplitudes row: its `assumes` is
`Σ x < 2^n . α(x) * (|x⟩_q[0,n) ⊗ |0⟩_q[anc, anc+n-2))` and its `ensures` is the same with
`grvMcz(n, α)(x) = α(x) - 2·δ(x, 2ⁿ-1)·α(2ⁿ-1)`.  So it is NOT a basis row and
`specTriple_of_basis_relabel` cannot state it; it lands in `specTriple`'s state-EQUALITY arm and
is discharged by Rail §14 `specTriple_of_conjugation`.

THE DRIVER'S ARBITRARY `M` IS WHAT MAKES THIS WORK.  The corpus's `andChain` lowers to a
LEFT-nested `List.range.foldl` and its `andChainRev` to another one, so the composite has no
`comUnitary` normal form to match against a hand-built right-nested chain.  `ConjBy` (§M2) builds
`M` compositionally out of the lowering's own shape, and `PermAct` (§M3) reads its basis action off
the same shape — nothing is ever re-associated.

§M10b is the physics, in one line: on a clean-ancilla input word the whole gadget is the SIGN
`(-1)^[x = 2ⁿ-1]`.  §M11/§M12 are bookkeeping over the Σ.

BOTH ARMS OF THE GADGET'S COMPILE-TIME `if n - 2 ≠ 0` ARE PROVED: `mcz_correct` at `n = m0+3`
(the AND-chain arm) and `mcz_correct_n2` at `n = 2` (the bare `CZ(0,1)`).  Together they cover the
whole parsed `requires 2 ≤ n ∧ n ≤ anc ∧ anc + n ≤ dim`.

`ConjBy`/`PermAct`/`conjBy_*`/`permAct_*` (§M2–§M3) are RAIL material, not `mcz` material — they
belong in `FormalRV/QParamSpec/Basis/Rail.lean` beside §13 once a second row wants them.
-/

qparmspec_def grMczReq from "FormalRV/Examples/Grover/Grover.prog" for "mcz"

theorem grMczReq_present :
    (grMczReq.assumes.isSome && grMczReq.ensures.isSome) = true := rfl

/-! ## §M0 the CZ cell -/

noncomputable abbrev czCom (dim a b : Nat) : BaseCom dim :=
  Com.embedU (FormalRV.SQIRPort.controlled_Rz a b (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))

noncomputable abbrev mczChainCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq (ccxCom dim 0 1 anc)
    ((List.range m0).foldl
      (fun acc k => Com.useq acc (ccxCom dim (k+2) (anc+k) (anc+k+1))) Com.cskip)

noncomputable abbrev mczRevCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq
    ((List.range m0).foldl
      (fun acc k => Com.useq acc (ccxCom dim (m0+1-k) (anc+m0-1-k) (anc+m0-k))) Com.cskip)
    (ccxCom dim 0 1 anc)

/-! ## §M1 The lowering -/

theorem mcz_lower_G (dim m0 anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+8) env
        (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (mczChainCom dim m0 anc)
          (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt grGadgets [] (F+5) env
            (Circ.call "andChain" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM))
          (Circ.seq
            (Circ.ctrl (GExpr.lit (anc+m0)) (Circ.Rz (GExpr.lit (m0+2)) (GExpr.lit 0)))
            (FormalRV.QParam.elabAt grGadgets [] (F+4) env
              (Circ.call "andChainRev" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)))).toBaseCom
        [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ ?_ ?_
  · exact andChain_lower_G dim (m0+3) anc (F+1) env venv
  · refine toBaseCom_seq [] venv 0 _ _ _ _ ?_ ?_
    · show some (Com.embedU (FormalRV.SQIRPort.controlled_Rz (0+(anc+m0)) (0+(m0+2))
            (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))) = _
      simp only [Nat.zero_add]
    · exact andChainRev_lower_G dim m0 anc F env venv

/-! ## §M2 Conjugation — a measurement-free `BaseCom` is a matrix -/

/-- `C`'s channel is conjugation by `M`.

    RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
def ConjBy {dim : Nat} (C : BaseCom dim)
    (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) : Prop :=
  ∀ ρ : DensityMat dim, c_eval C ρ = M * ρ * Matrix.conjTranspose M

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_embedU {dim : Nat} (u : BaseUCom dim) : ConjBy (Com.embedU u) (uc_eval u) :=
  fun ρ => c_eval_embedU u ρ

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_cskip {dim : Nat} : ConjBy (Com.cskip : BaseCom dim) 1 := by
  intro ρ
  show ρ = _
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_useq {dim : Nat} {A B : BaseCom dim}
    {MA MB : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ}
    (hA : ConjBy A MA) (hB : ConjBy B MB) : ConjBy (Com.useq A B) (MB * MA) := by
  intro ρ
  rw [c_eval_useq, hA, hB, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_foldl {dim : Nat} (cell : Nat → BaseCom dim)
    (mc : Nat → Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hcell : ∀ k, ConjBy (cell k) (mc k)) :
    ∀ (l : List Nat) (C0 : BaseCom dim) (M0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ),
      ConjBy C0 M0 →
      ConjBy (l.foldl (fun acc k => Com.useq acc (cell k)) C0)
             (l.foldl (fun m k => mc k * m) M0) := by
  intro l
  induction l with
  | nil => intro _ _ h; exact h
  | cons a t ih => intro C0 M0 h; exact ih _ _ (conjBy_useq h (hcell a))

/-! ## §M3 the basis action of a matrix -/

/-- `M` sends every basis vector to a basis vector.

    RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
def PermAct {dim : Nat} (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (π : BasisFn → BasisFn) : Prop :=
  ∀ g : BasisFn, M * f_to_vec dim g = f_to_vec dim (π g)

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_one {dim : Nat} : PermAct (1 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) id := by
  intro g; rw [Matrix.one_mul]; rfl

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_comp {dim : Nat} {MA MB : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ}
    {πA πB : BasisFn → BasisFn} (hA : PermAct MA πA) (hB : PermAct MB πB) :
    PermAct (MB * MA) (fun g => πB (πA g)) := by
  intro g
  rw [Matrix.mul_assoc, hA, hB]

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_ccx {dim : Nat} (a b t : Nat) (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    PermAct (uc_eval (BaseUCom.CCX a b t : BaseUCom dim)) (ccxA a b t) := by
  intro g
  have h := gate_ccx_acts_on_basis dim a b t ha hb ht hab hat hbt g
  rw [Gate.toUCom_CCX] at h
  rw [h]
  rfl

/-- RAIL MATERIAL — this belongs beside `FormalRV/QParamSpec/Basis/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_foldl {dim : Nat} (mc : Nat → Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (act : Nat → BasisFn → BasisFn) :
    ∀ (l : List Nat), (∀ k, k ∈ l → PermAct (mc k) (act k)) →
      ∀ (M0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (π0 : BasisFn → BasisFn),
        PermAct M0 π0 →
        PermAct (l.foldl (fun m k => mc k * m) M0)
                (fun g => l.foldl (fun h k => act k h) (π0 g)) := by
  intro l
  induction l with
  | nil => intro _ _ _ h; exact h
  | cons a t ih =>
      intro hcell M0 π0 h
      exact ih (fun k hk => hcell k (List.mem_cons_of_mem _ hk)) _ _
        (permAct_comp h (hcell a (List.mem_cons_self ..)))

/-! ## §M4 the CZ cell is a sign -/

theorem czU_act {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (g : BasisFn) :
    uc_eval (FormalRV.SQIRPort.controlled_Rz a b (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
        : BaseUCom dim) * f_to_vec dim g
      = (if g a = true ∧ g b = true then (-1 : ℂ) else 1) • f_to_vec dim g := by
  rw [FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim a b ha hb hab _ g]
  have hang : ((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I
      = -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  have hexp : Complex.exp (((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I)
      = (-1 : ℂ) := by
    rw [hang, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp]

/-! ## §M5 `ccxA` is an involution, and the chain uncomputes -/

theorem ccxA_involutive (a b t : Nat) (hat : a ≠ t) (hbt : b ≠ t) (f : BasisFn) :
    ccxA a b t (ccxA a b t f) = f := by
  funext w
  by_cases hw : w = t
  · subst hw
    rw [ccxA_at, ccxA_at, ccxA_off a b w f a hat, ccxA_off a b w f b hbt,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [ccxA_off _ _ _ _ w hw, ccxA_off _ _ _ _ w hw]

theorem acRFold_acFold (anc m0 : Nat) (hanc : m0 + 3 ≤ anc) (g : BasisFn) :
    ∀ j, j ≤ m0 → acRFold anc m0 j (acFold anc m0 g) = acFold anc (m0 - j) g := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ p ih =>
      intro hp
      rw [acRFold_succ, ih (by omega)]
      rw [show m0 - p = (m0 - p - 1) + 1 from by omega, acFold_succ]
      rw [show m0 + 1 - p = (m0 - p - 1) + 2 from by omega,
          show anc + m0 - 1 - p = anc + (m0 - p - 1) from by omega,
          show anc + m0 - p = anc + (m0 - p - 1) + 1 from by omega]
      rw [ccxA_involutive _ _ _ (by omega) (by omega)]
      exact congrArg (fun q => acFold anc q g) (by omega)

theorem mcz_perm_id (anc m0 : Nat) (hanc : m0 + 3 ≤ anc) (g : BasisFn) :
    ccxA 0 1 anc (acRFold anc m0 m0 (acFold anc m0 (ccxA 0 1 anc g))) = g := by
  rw [acRFold_acFold anc m0 hanc (ccxA 0 1 anc g) m0 (le_refl _), Nat.sub_self]
  show ccxA 0 1 anc (ccxA 0 1 anc g) = g
  exact ccxA_involutive 0 1 anc (by omega) (by omega) g

/-! ## §M6 The whole `mcz` matrix -/

noncomputable def mczMat (dim m0 anc : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  ((uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim)
      * (List.range m0).foldl
          (fun m k => uc_eval (BaseUCom.CCX (m0+1-k) (anc+m0-1-k) (anc+m0-k) : BaseUCom dim) * m) 1)
    * uc_eval (FormalRV.SQIRPort.controlled_Rz (anc+m0) (m0+2)
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom dim))
  * ((List.range m0).foldl
      (fun m k => uc_eval (BaseUCom.CCX (k+2) (anc+k) (anc+k+1) : BaseUCom dim) * m) 1
     * uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim))

theorem mcz_conj (dim m0 anc : Nat) :
    ConjBy (Com.useq (mczChainCom dim m0 anc)
        (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc)))
      (mczMat dim m0 anc) :=
  conjBy_useq
    (conjBy_useq (conjBy_embedU _)
      (conjBy_foldl _ _ (fun _ => conjBy_embedU _) _ _ _ conjBy_cskip))
    (conjBy_useq (conjBy_embedU _)
      (conjBy_useq
        (conjBy_foldl _ _ (fun _ => conjBy_embedU _) _ _ _ conjBy_cskip)
        (conjBy_embedU _)))

theorem mcz_mat_act (dim m0 anc : Nat) (hanc : m0 + 3 ≤ anc) (hdim : anc + m0 < dim)
    (g : BasisFn) :
    mczMat dim m0 anc * f_to_vec dim g
      = (if acFold anc m0 (ccxA 0 1 anc g) (anc+m0) = true
             ∧ acFold anc m0 (ccxA 0 1 anc g) (m0+2) = true then (-1 : ℂ) else 1)
        • f_to_vec dim g := by
  have hchain : PermAct
      ((List.range m0).foldl
        (fun m k => uc_eval (BaseUCom.CCX (k+2) (anc+k) (anc+k+1) : BaseUCom dim) * m) 1
       * uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim))
      (fun g => acFold anc m0 (ccxA 0 1 anc g)) :=
    permAct_comp (permAct_ccx 0 1 anc (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
      (permAct_foldl _ _ (List.range m0)
        (fun k hk => by
          have := List.mem_range.mp hk
          exact permAct_ccx (k+2) (anc+k) (anc+k+1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)) 1 id permAct_one)
  have hrev : PermAct
      (uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim)
        * (List.range m0).foldl
            (fun m k => uc_eval (BaseUCom.CCX (m0+1-k) (anc+m0-1-k) (anc+m0-k) : BaseUCom dim) * m)
            1)
      (fun g => ccxA 0 1 anc (acRFold anc m0 m0 g)) :=
    permAct_comp
      (permAct_foldl _ _ (List.range m0)
        (fun k hk => by
          have := List.mem_range.mp hk
          exact permAct_ccx (m0+1-k) (anc+m0-1-k) (anc+m0-k) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)) 1 id permAct_one)
      (permAct_ccx 0 1 anc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  show ((_ * _) * _) * f_to_vec dim g = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hchain g, czU_act (anc+m0) (m0+2)
        (by omega) (by omega) (by omega), Matrix.mul_smul, hrev _]
  simp only []
  rw [mcz_perm_id anc m0 hanc g]

/-! ## §M7 the AND-chain at `y = 0` is the conjunction of the low bits -/

theorem acBitB_zero_iff (x : Nat) :
    ∀ k, acBitB k x 0 = true ↔ ∀ i, i ≤ k + 1 → Nat.testBit x i = true := by
  intro k
  induction k with
  | zero =>
      show (xor (Nat.testBit 0 0) (Nat.testBit x 0 && Nat.testBit x 1)) = true ↔ _
      rw [Nat.zero_testBit, Bool.false_xor, Bool.and_eq_true]
      constructor
      · rintro ⟨h0, h1⟩ i hi
        interval_cases i
        · exact h0
        · exact h1
      · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  | succ p ih =>
      show (xor (Nat.testBit 0 (p+1)) (Nat.testBit x (p+2) && acBitB p x 0)) = true ↔ _
      rw [Nat.zero_testBit, Bool.false_xor, Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases hip : i ≤ p + 1
        · exact (ih.mp h2) i hip
        · rw [show i = p + 2 from by omega]; exact h1
      · intro h
        exact ⟨h (p+2) (by omega), ih.mpr (fun i hi => h i (by omega))⟩

theorem allLowBits_eq (n x : Nat) (hx : x < 2^n)
    (h : ∀ i, i < n → Nat.testBit x i = true) : x = 2^n - 1 := by
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · rw [h i hi]; simp [hi]
  · have hle : (2:Nat)^n ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle)]; simp [hi]

theorem lowBits_of_eq (n i : Nat) (hi : i < n) : Nat.testBit (2^n - 1) i = true := by
  rw [Nat.testBit_two_pow_sub_one]; simp [hi]

/-- the `mcz` SIGN, AS A NUMBER: the chain's top ancilla AND the top input wire is
    `x = 2^n - 1`, and nothing else. -/
theorem mcz_sign_iff (m0 j : Nat) (hj : j < 2^(m0+3)) :
    (acBitB m0 j 0 = true ∧ Nat.testBit j (m0+2) = true) ↔ j = 2^(m0+3) - 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine allLowBits_eq (m0+3) j hj (fun i hi => ?_)
    by_cases hip : i ≤ m0 + 1
    · exact (acBitB_zero_iff j m0).mp h1 i hip
    · rw [show i = m0 + 2 from by omega]; exact h2
  · intro h
    subst h
    exact ⟨(acBitB_zero_iff _ m0).mpr (fun i hi => lowBits_of_eq (m0+3) i (by omega)),
           lowBits_of_eq (m0+3) (m0+2) (by omega)⟩

/-! ## §M8 `grvMcz`, as a value -/

theorem gr_evalF_amp (F : Nat) (c : Ctx) (nm : String) (i : SExpr) :
    SExpr.evalF grDefs F c (SExpr.amp nm i)
      = c.lookupAmp nm (toN (SExpr.evalF grDefs F c i)) := by
  simp only [SExpr.evalF]

theorem gr_grvDelta_lookup : grDefs.find? (fun p => p.1 == "grvDelta")
    = some ("grvDelta",
        { params := ["x","y"], second := [],
          body := SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0) }) := rfl

theorem gr_grvMark_lookup : grDefs.find? (fun p => p.1 == "grvMark")
    = some ("grvMark",
        { params := ["s","α"], second := ["x"],
          body := SExpr.sub (SExpr.amp "α" (.var "x"))
            (SExpr.mul (SExpr.mul (.lit 2) (SExpr.app "grvDelta" [.var "x", .var "s"]))
              (SExpr.amp "α" (.var "s"))) }) := rfl

theorem gr_grvMcz_lookup : grDefs.find? (fun p => p.1 == "grvMcz")
    = some ("grvMcz",
        { params := ["n","α"], second := ["x"],
          body := SExpr.appFun "grvMark"
            [SExpr.sub (SExpr.pow (.lit 2) (.var "n")) (.lit 1), .var "α"] (.var "x") }) := rfl

theorem gr_grvDelta_unfold (F : Nat) (c : Ctx) (X Y : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.app "grvDelta" [X, Y])
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("y", SExpr.evalF grDefs F c Y)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvDelta_lookup]
  rfl

theorem gr_grvMark_unfold (F : Nat) (c : Ctx) (S A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvMark" [S, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("s", SExpr.evalF grDefs F c S),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.sub (SExpr.amp "α" (.var "x"))
            (SExpr.mul (SExpr.mul (.lit 2) (SExpr.app "grvDelta" [.var "x", .var "s"]))
              (SExpr.amp "α" (.var "s")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvMark_lookup]
  rfl

theorem gr_grvMcz_unfold (F : Nat) (c : Ctx) (N A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvMcz" [N, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.appFun "grvMark"
            [SExpr.sub (SExpr.pow (.lit 2) (.var "n")) (.lit 1), .var "α"] (.var "x")) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvMcz_lookup]
  rfl

set_option maxHeartbeats 1000000 in
theorem gr_grvMcz_value (F : Nat) (c : Ctx) (n j : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+3) c
        (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ((if j = 2^n - 1 then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" (2^n - 1) := by
  have hf3 : F + 3 = ((F + 1) + 1) + 1 := by omega
  rw [hf3, gr_grvMcz_unfold ((F+1)+1) c (SExpr.var "n") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs ((F+1)+1) c "x" j hx, valN_var grDefs ((F+1)+1) c "n" n hn]
  set av : ℂ := SExpr.evalF grDefs ((F+1)+1) c (SExpr.var "α") with hav
  set c1 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc1
  have hc1x : c1.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc1n : c1.lookupVar "n" = ((n:Nat):ℂ) := rfl
  have hS : SExpr.evalF grDefs (F+1) c1
      (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))
      = ((2^n - 1 : Nat) : ℂ) :=
    valN_sub grDefs (F+1) c1 _ _ (2^n) 1
      (valN_pow grDefs (F+1) c1 _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hc1n))
      (evalF_lit_any _ _ _ _) (Nat.one_le_two_pow)
  rw [gr_grvMark_unfold (F+1) c1 _ _ _, valN_var grDefs (F+1) c1 "x" j hc1x, hS]
  set av2 : ℂ := SExpr.evalF grDefs (F+1) c1 (SExpr.var "α") with hav2
  set c2 : Ctx := { c1 with vars := [("x", ((j:Nat):ℂ)), ("s", ((2^n-1 : Nat):ℂ)), ("α", av2)]
                            ++ c1.vars } with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2s : c2.lookupVar "s" = ((2^n-1 : Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hD : SExpr.evalF grDefs (F+1) c2 (SExpr.app "grvDelta" [SExpr.var "x", SExpr.var "s"])
      = ((if j = 2^n - 1 then 1 else 0 : Nat) : ℂ) := by
    rw [gr_grvDelta_unfold F c2 (SExpr.var "x") (SExpr.var "s"),
        valN_var grDefs F c2 "x" j hc2x, valN_var grDefs F c2 "s" (2^n-1) hc2s]
    refine valN_iteCmp_eq grDefs F _ _ _ _ _ j (2^n-1) (if j = 2^n - 1 then 1 else 0)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
    · intro h; rw [ite_eq_left h]; exact evalF_lit_any _ _ _ _
    · intro h; rw [ite_eq_right h]; exact evalF_lit_any _ _ _ _
  rw [evalF_sub_any, evalF_mul_any, evalF_mul_any, gr_evalF_amp, gr_evalF_amp, hD,
      valN_var grDefs (F+1) c2 "x" j hc2x, valN_var grDefs (F+1) c2 "s" (2^n-1) hc2s,
      evalF_lit_any, toN_natCast, toN_natCast, hc2a]
  norm_num

/-! ## §M9 The pins -/

abbrev mczW : Writer :=
  (Writer.ketE (SExpr.var "x") acXBand).tensor (Writer.ketConst false acYBand)

abbrev mczKet (e : SExpr) : Ket :=
  Ket.sum "x" (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (Ket.smul e (Ket.w mczW))

theorem mcz_binders : grMczReq.binders = [("α", none)] := rfl

theorem mcz_assumes : grMczReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem mcz_ensures : grMczReq.ensures
    = some { ket := mczKet (SExpr.appFun "grvMcz"
        [SExpr.var "n", SExpr.var "α"] (SExpr.var "x")) } := rfl

/-! ## §M10 two list arms -/

/-- `toVec_sum` with the branch index kept at ℕ. -/
theorem toVec_sumN (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (v : String) (bd : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.sum v bd k)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map
           (fun j : Nat => Ket.toVec de fuel (c.withVar v ((j : Nat) : ℂ)) dim k)).sum := by
  rw [toVec_sum]
  exact congrArg List.sum (map_flatMap_singleton _ _ _)

-- `mul_list_sum` is in `BasisRail` (`Gidney2025.prog`'s `cxCascade` uses it too), resolved
--   through this file's `open … BasisRail`.

/-! ## §M10b The `mcz` matrix on the input band — the whole physical content, once -/

/-- the `mcz` matrix is a PURE SIGN on a clean-ancilla input word, and the sign is
    `-1` exactly at the all-ones word. -/
theorem mczMat_on_input_band (dim m0 anc j : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) (hjlt : j < 2^(m0+3)) :
    mczMat dim m0 anc * f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false))
      = (if j = 2^(m0+3) - 1 then (-1 : ℂ) else 1)
        • f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)) := by
  have hrx : ∀ i, i < m0+3 →
      writeBits (strideWires 0 1 (m0+3)) j (fun _ => false) i = Nat.testBit j i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 j (by omega) (m0+3) _ i hi
  have hry : ∀ p, p < m0+1 →
      writeBits (strideWires 0 1 (m0+3)) j (fun _ => false) (anc+p) = Nat.testBit 0 p := by
    intro p hp
    rw [Nat.zero_testBit, writeBits_stride_off 0 1 j (m0+3) _ (anc+p) (fun q hq => by omega)]
  have htop := acFold_at (m0+3) anc j 0 (by omega) hanc
      (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)) hrx hry m0 (by omega) m0 (by omega)
  have hbot := acFold_x (m0+3) anc j hanc
      (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)) hrx m0 (m0+2) (by omega)
  rw [mcz_mat_act dim m0 anc hanc (by omega)
        (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)), htop, hbot]
  by_cases hje : j = 2^(m0+3) - 1
  · rw [ite_eq_left ((mcz_sign_iff m0 j hjlt).mpr hje), ite_eq_left hje]
  · rw [ite_eq_right (fun h => hje ((mcz_sign_iff m0 j hjlt).mp h)), ite_eq_right hje]

/-- ANTI-VACUITY: the sign really IS `-1` somewhere, so `mczMat` is not the identity and
    the row is not a fixed-point claim. -/
theorem mczMat_is_not_the_identity (dim m0 anc : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    mczMat dim m0 anc
        * f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) (2^(m0+3)-1) (fun _ => false))
      = (-1 : ℂ)
        • f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) (2^(m0+3)-1) (fun _ => false)) := by
  have h1 : 1 ≤ 2^(m0+3) := Nat.one_le_two_pow
  rw [mczMat_on_input_band dim m0 anc (2^(m0+3)-1) hanc hdim (by omega), ite_eq_left rfl]

/-- ANTI-VACUITY on the SPEC side: the parsed `ensures` amplitude really is the NEGATION of
    the `assumes` amplitude at the marked word — `grvMcz` is not the identity either. -/
theorem grvMcz_flips_the_marked_amplitude (F : Nat) (c : Ctx) (n : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hx : c.lookupVar "x" = (((2^n - 1 : Nat)) : ℂ)) :
    SExpr.evalF grDefs (F+3) c
        (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = -(c.lookupAmp "α" (2^n - 1)) := by
  rw [gr_grvMcz_value F c n (2^n - 1) hn hx, ite_eq_left rfl]
  push_cast
  ring

/-! ## §M11 One branch of the Σ -/

set_option maxHeartbeats 4000000 in
theorem mcz_branch (F : Nat) (dim m0 anc j : Nat) (cx : Ctx)
    (hcxn : cx.lookupVar "n" = ((m0+3 : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) (hjlt : j < 2^(m0+3)) :
    mczMat dim m0 anc * Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
      = Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
          (Ket.w mczW)) := by
  have hwX : Band.wires grDefs (F+3) cx acXBand = strideWires 0 1 (m0+3) :=
    wires_range2 grDefs _ cx _ _ 0 (m0+3) (evalF_lit_any _ _ _ _)
      (by rw [show 0 + (m0+3) = m0+3 from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs (F+3) cx acYBand = strideWires anc 1 (m0+1) :=
    wires_range2 grDefs _ cx _ _ anc (m0+1) (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + (m0+1) = anc + (m0+3) - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+(m0+3)) 2
            (evalF_add_nat _ _ _ _ _ anc (m0+3) (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (evalF_lit_any _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs (F+3) cx acYBand,
      basisOf grDefs (F+3) cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w
        = false := by
    intro w hw
    rw [hwY] at hw
    have hw' : w ∈ (List.range (m0+1)).map (fun p => anc + 1*p) := hw
    have hge : anc ≤ w := by
      rcases List.mem_map.mp hw' with ⟨p, _, hp⟩
      omega
    show writeBits (Band.wires grDefs (F+3) cx acXBand)
        (toN (SExpr.evalF grDefs (F+3) cx (SExpr.var "x"))) (fun _ => false) w = false
    rw [hwX, writeBits_stride_off 0 1 _ (m0+3) _ w (fun p hp => by omega)]
  have hbase : basisOf grDefs (F+3) cx mczW (fun _ => false)
      = writeBits (strideWires 0 1 (m0+3)) j (fun _ => false) := by
    rw [basisOf_tensor_ketConst_of_agrees grDefs (F+3) cx
        (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
    show writeBits (Band.wires grDefs (F+3) cx acXBand)
        (toN (SExpr.evalF grDefs (F+3) cx (SExpr.var "x"))) (fun _ => false) = _
    rw [hwX, valN_toN (valN_var grDefs (F+3) cx "x" j hcxx)]
  rw [toVec_smul, toVec_smul, toVec_of_isBasis grDefs (F+3) cx dim mczW rfl, hbase,
      Matrix.mul_smul, mczMat_on_input_band dim m0 anc j hanc hdim hjlt, smul_smul]
  congr 1
  rw [gr_evalF_amp, valN_var grDefs (F+3) cx "x" j hcxx, toN_natCast,
      gr_grvMcz_value F cx (m0+3) j hcxn hcxx]
  by_cases hje : j = 2^(m0+3) - 1
  · rw [ite_eq_left hje, ite_eq_left hje, hje]
    push_cast
    ring
  · rw [ite_eq_right hje, ite_eq_right hje]
    push_cast
    ring

/-! ## §M12 The row -/

set_option maxHeartbeats 4000000 in
theorem mcz_correct (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grMczReq grDefs (F+3) c dim
      (Com.useq (mczChainCom dim m0 anc)
        (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))) := by
  refine specTriple_of_conjugation grMczReq grDefs (F+3) c dim _ (mczMat dim m0 anc)
    (mcz_conj dim m0 anc) _ _ mcz_assumes mcz_ensures rfl ?_
  rw [mcz_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+3) ({ c with amps := ("α", α) :: c.amps } : Ctx)
      (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))) = 2^(m0+3) :=
    valN_toN (valN_pow grDefs (F+3) _ _ _ 2 (m0+3) (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc))
  show mczMat dim m0 anc * Ket.toVec grDefs (F+3) _ dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  exact mcz_branch F dim m0 anc j _
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hac)
    (by simp [Ctx.withVar, Ctx.lookupVar])
    hanc hdim (List.mem_range.mp hj)

/-! ## §M13 The row, from the corpus's own lowering -/

theorem mcz_meets_its_spec (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+8) env
            (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grMczReq grDefs (F+3) c dim Cm := by
  rw [mcz_lower_G] at hC
  cases hC
  exact mcz_correct F c dim m0 anc hnc hac hanc hdim

/-- ANTI-VACUITY at a real setting, `hC` supplied from the corpus's own lowering. -/
theorem mcz_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((3 : Nat) : ℂ)) :
    specTriple grMczReq grDefs (F+3) c 6
      (Com.useq (mczChainCom 6 0 3) (Com.useq (czCom 6 (3+0) (0+2)) (mczRevCom 6 0 3))) :=
  mcz_meets_its_spec F c 6 0 3 hnc hac (by omega) (by omega) 0 [] [] _
    (mcz_lower_G 6 0 3 0 [] [])

/-! ## §M14 …and the witness point is one the parsed `requires` admits -/

abbrev mczWitCtx : Ctx :=
  { vars := [("n", ((3:Nat):ℂ)), ("anc", ((3:Nat):ℂ)), ("dim", ((6:Nat):ℂ))] }

/-- the anti-vacuity companion: `mcz_row_is_satisfiable`'s environment is not merely
    consistent, it SATISFIES the block's own `requires` (`2 ≤ 3`, `3 ≤ 3`, `3 + 3 ≤ 6`). -/
theorem mcz_requires_is_satisfiable :
    SProp'.holds grDefs (0+3) mczWitCtx grMczReq.requires := by
  have hn : SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "n") = ((3:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have ha : SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "anc") = ((3:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hd : SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "dim") = ((6:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  refine ⟨?_, ?_, ?_⟩
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.lit 2))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "n"))
    rw [evalF_lit_any, hn]
    simp only [toI_natCast]
    omega
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "n"))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "anc"))
    rw [hn, ha]
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx
          (SExpr.add (SExpr.var "anc") (SExpr.var "n")))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "dim"))
    rw [evalF_add_nat _ _ _ _ _ 3 3 ha hn, hd]

/-- …and the ROW holds at that very context. -/
theorem mcz_row_holds_at_the_witness :
    specTriple grMczReq grDefs (0+3) mczWitCtx 6
      (Com.useq (mczChainCom 6 0 3) (Com.useq (czCom 6 (3+0) (0+2)) (mczRevCom 6 0 3))) :=
  mcz_row_is_satisfiable 0 mczWitCtx rfl rfl

#print axioms mcz_lower_G
#print axioms mcz_correct
#print axioms mcz_meets_its_spec
#print axioms mcz_row_is_satisfiable
#print axioms mcz_requires_is_satisfiable
#print axioms mcz_row_holds_at_the_witness

/-! ## §M15 The other arm — `n = 2`, where the gadget's compile-time `if` takes the bare `CZ`

`mcz`'s `requires` is `2 ≤ n`, and at `n = 2` the body is `CZ(0,1)` with NO ancilla: the whole
AND-chain is compiled away.  Stating the row only at `n = m0+3` would leave a third of the
`requires` unproved, so the second arm is discharged here from the SAME driver. -/

theorem mcz_lower_G_n2 (dim anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+8) env
        (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (czCom dim 0 1) := by
  show (Circ.ctrl (GExpr.lit 0) (Circ.Rz (GExpr.lit 1) (GExpr.lit 0))).toBaseCom
      [] dim venv 0 = _
  show some (Com.embedU (FormalRV.SQIRPort.controlled_Rz (0+0) (0+1)
      (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))) = _
  simp only [Nat.zero_add]

theorem mcz_sign_iff2 (j : Nat) (hj : j < 2^2) :
    (Nat.testBit j 0 = true ∧ Nat.testBit j 1 = true) ↔ j = 2^2 - 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    refine allLowBits_eq 2 j hj (fun i hi => ?_)
    interval_cases i
    · exact h0
    · exact h1
  · intro h
    subst h
    exact ⟨lowBits_of_eq 2 0 (by omega), lowBits_of_eq 2 1 (by omega)⟩

set_option maxHeartbeats 4000000 in
theorem mcz_branch_n2 (F : Nat) (dim anc j : Nat) (cx : Ctx)
    (hcxn : cx.lookupVar "n" = ((2 : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) (hjlt : j < 2^2) :
    uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
        : BaseUCom dim)
      * Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
      = Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
          (Ket.w mczW)) := by
  have hwX : Band.wires grDefs (F+3) cx acXBand = strideWires 0 1 2 :=
    wires_range2 grDefs _ cx _ _ 0 2 (evalF_lit_any _ _ _ _)
      (by rw [show 0 + 2 = 2 from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs (F+3) cx acYBand = strideWires anc 1 0 :=
    wires_range2 grDefs _ cx _ _ anc 0 (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + 0 = anc + 2 - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+2) 2
            (evalF_add_nat _ _ _ _ _ anc 2 (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (evalF_lit_any _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs (F+3) cx acYBand,
      basisOf grDefs (F+3) cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w
        = false := by
    intro w hw
    rw [hwY] at hw
    exact absurd hw (by simp [strideWires])
  have hbase : basisOf grDefs (F+3) cx mczW (fun _ => false)
      = writeBits (strideWires 0 1 2) j (fun _ => false) := by
    rw [basisOf_tensor_ketConst_of_agrees grDefs (F+3) cx
        (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
    show writeBits (Band.wires grDefs (F+3) cx acXBand)
        (toN (SExpr.evalF grDefs (F+3) cx (SExpr.var "x"))) (fun _ => false) = _
    rw [hwX, valN_toN (valN_var grDefs (F+3) cx "x" j hcxx)]
  have hrx : ∀ i, i < 2 →
      writeBits (strideWires 0 1 2) j (fun _ => false) i = Nat.testBit j i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 j (by omega) 2 _ i hi
  rw [toVec_smul, toVec_smul, toVec_of_isBasis grDefs (F+3) cx dim mczW rfl, hbase,
      Matrix.mul_smul,
      czU_act 0 1 (by omega) (by omega) (by omega)
        (writeBits (strideWires 0 1 2) j (fun _ => false)),
      hrx 0 (by omega), hrx 1 (by omega), smul_smul]
  congr 1
  rw [gr_evalF_amp, valN_var grDefs (F+3) cx "x" j hcxx, toN_natCast,
      gr_grvMcz_value F cx 2 j hcxn hcxx]
  by_cases hje : j = 2^2 - 1
  · rw [ite_eq_left ((mcz_sign_iff2 j hjlt).mpr hje), ite_eq_left hje, hje]
    push_cast
    ring
  · rw [ite_eq_right (fun h => hje ((mcz_sign_iff2 j hjlt).mp h)), ite_eq_right hje]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
theorem mcz_correct_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) :
    specTriple grMczReq grDefs (F+3) c dim (czCom dim 0 1) := by
  refine specTriple_of_conjugation grMczReq grDefs (F+3) c dim _
    (uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom dim))
    (conjBy_embedU _) _ _ mcz_assumes mcz_ensures rfl ?_
  rw [mcz_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+3) ({ c with amps := ("α", α) :: c.amps } : Ctx)
      (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))) = 2^2 :=
    valN_toN (valN_pow grDefs (F+3) _ _ _ 2 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show uc_eval _ * Ket.toVec grDefs (F+3) _ dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  exact mcz_branch_n2 F dim anc j _
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hac)
    (by simp [Ctx.withVar, Ctx.lookupVar])
    hanc hdim (List.mem_range.mp hj)

theorem mcz_meets_its_spec_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+8) env
            (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grMczReq grDefs (F+3) c dim Cm := by
  rw [mcz_lower_G_n2] at hC
  cases hC
  exact mcz_correct_n2 F c dim anc hnc hac hanc hdim

abbrev mczWitCtx2 : Ctx :=
  { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))] }

theorem mcz_n2_requires_is_satisfiable :
    SProp'.holds grDefs (0+3) mczWitCtx2 grMczReq.requires := by
  have hn : SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "n") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have ha : SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "anc") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hd : SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "dim") = ((4:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  refine ⟨?_, ?_, ?_⟩
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.lit 2))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "n"))
    rw [evalF_lit_any, hn]
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "n"))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "anc"))
    rw [hn, ha]
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx2
          (SExpr.add (SExpr.var "anc") (SExpr.var "n")))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "dim"))
    rw [evalF_add_nat _ _ _ _ _ 2 2 ha hn, hd]

theorem mcz_n2_row_holds_at_the_witness :
    specTriple grMczReq grDefs (0+3) mczWitCtx2 4 (czCom 4 0 1) :=
  mcz_meets_its_spec_n2 0 mczWitCtx2 4 2 rfl rfl (by omega) (by omega) 0 [] []
    _ (mcz_lower_G_n2 4 2 0 [] [])

#print axioms mczMat_on_input_band
#print axioms mczMat_is_not_the_identity
#print axioms grvMcz_flips_the_marked_amplitude
#print axioms mcz_lower_G_n2
#print axioms mcz_correct_n2
#print axioms mcz_meets_its_spec_n2
#print axioms mcz_n2_requires_is_satisfiable
#print axioms mcz_n2_row_holds_at_the_witness

/-! ## §M16 A witness where the and-chain loop actually runs, and the `∀α` `requires`

`mcz_row_holds_at_the_witness` above sits at `n = 3`, i.e. `m0 = 0`, where the AND-chain's
`(List.range m0).foldl` is the EMPTY fold — the loop body is never entered, so that witness alone
does not show a real chain cell is reachable.  `n = 4` (`m0 = 1`) does, and the `Ctx` is
CONSTRUCTED rather than hypothesised while the lowering is SUPPLIED rather than assumed. -/

abbrev mczWitCtxL : Ctx :=
  { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))] }

/-- THE LOAD-BEARING ANTI-VACUITY WITNESS: `n = 4`, so `m0 = 1` and the chain's `List.range m0`
    really has a cell.  The lowering is produced here, not assumed. -/
theorem mcz_row_holds_at_a_real_loop_cell :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt grGadgets [] 8 []
          (Circ.call "mcz" [GExpr.lit 4, GExpr.lit 4] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple grMczReq grDefs (0+3) mczWitCtxL 8 C :=
  ⟨_, mcz_lower_G 8 1 4 0 [] [],
    mcz_meets_its_spec 0 mczWitCtxL 8 1 4 rfl rfl (by omega) (by omega) 0 [] [] _
      (mcz_lower_G 8 1 4 0 [] [])⟩

/-- …and the block's OWN precondition column — `∀α` binder included — holds at that point. -/
theorem mcz_pre_holds_at_a_real_loop_cell : grMczReq.pre grDefs (0+3) mczWitCtxL := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+3)
      { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))],
        amps := ("α", g) :: [] } grMczReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 4 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 8 8
           (evalF_add_nat _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-- the `n = 2` arm, in the same ∃-shape: lowering SUPPLIED, `Ctx` CONSTRUCTED. -/
theorem mcz_n2_row_holds_with_the_lowering :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt grGadgets [] 8 []
          (Circ.call "mcz" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM)).toBaseCom [] 4 [] 0 = some C
      ∧ specTriple grMczReq grDefs (0+3) mczWitCtx2 4 C :=
  ⟨_, mcz_lower_G_n2 4 2 0 [] [],
    mcz_meets_its_spec_n2 0 mczWitCtx2 4 2 rfl rfl (by omega) (by omega) 0 [] [] _
      (mcz_lower_G_n2 4 2 0 [] [])⟩

/-- …and the `∀α` `requires` at the `n = 2` witness. -/
theorem mcz_n2_pre_holds_at_the_witness : grMczReq.pre grDefs (0+3) mczWitCtx2 := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+3)
      { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))],
        amps := ("α", g) :: [] } grMczReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4
           (evalF_add_nat _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

#print axioms mcz_row_holds_at_a_real_loop_cell
#print axioms mcz_pre_holds_at_a_real_loop_cell
#print axioms mcz_n2_row_holds_with_the_lowering
#print axioms mcz_n2_pre_holds_at_the_witness

end FormalRV.Examples.Grover
