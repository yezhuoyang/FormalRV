/-
  **TARGET 1 — THE GENERIC BASIS-PERMUTATION-MATRIX CONSTRUCTOR, AND `RealiserFamily`
  DISCHARGED AT AN ARBITRARY Nat-VALUED TABLE, AT EVERY DEPTH.**

  `SegCohNonConst.segChan_run_gen` demands a family `Qop : Nat → Nat → Nat → Square dim` with
  `CtlOp dim ct' (Qop e ct' wb') (wordMap addrB word e wb')` for every depth `e ≤ d`.
  `SegCohNonConst` ships two POINT witnesses (`RealiserFamily_const`, `RealiserFamily_word2`)
  and leaves the general constructor open.  This file closes it.

  §1  `LocalMap` — the ONE property a basis map needs: it must be a map of the first `dim` wires.
  §2  `basisPermMat` — the constructor.  ★ NO bijectivity is needed for EXISTENCE: `f_to_vec`
      sends a basis assignment to a STANDARD BASIS VECTOR, so `[i = q j]` realises ANY local `q`.
  §3  `wordMap` is local ⟹ `RealiserFamily` for EVERY `word`, EVERY `S`, EVERY depth `d`.
  §4  the Nat-valued table instance (`xorBand` / `tableWord`), and `RealiserFamily_table`.
  §5  ⚠ THE CONTROLS.
      (a) the realiser is NOT abstract junk: at depth 0 it IS the emitted `cxFold` of `CX`s;
      (b) at depth 1 in the shipped `d = 1` layout it IS the hand-built `LookupD1Run.wD`;
      (c) at a NON-CONSTANT table it is NOT any `CNOT` — the demanded control;
      (d) it is a genuine quantum operator: `M * M = 1` and `Mᴴ = M`, hence UNITARY, whenever
          the write is an involution (every QROM write is: it is an XOR).
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohNonConst
import FormalRV.QParamSpec.Corpus.Lookup.SegCohSpecSide

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.RealiserGeneric

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.SegCohNonConst
open FormalRV.QParamSpec.CorpusLookup.SegCohSpecSide
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §1 LOCALITY — THE ONLY HYPOTHESIS THE CONSTRUCTOR NEEDS -/

/-- `p` is a map of the FIRST `dim` WIRES: what it writes below `dim` depends only on what it
    reads below `dim`.  Every QROM write is local; a map that reads wire `dim + 7` is not, and
    genuinely has NO `Square dim` realiser — so this hypothesis cannot be dropped. -/
def LocalMap (dim : Nat) (p : BasisFn → BasisFn) : Prop :=
  ∀ f g : BasisFn, (∀ i, i < dim → f i = g i) → ∀ i, i < dim → p f i = p g i

/-- `p` restricted to the register is an INVOLUTION.  (Every XOR-write is.) -/
def InvolutiveOn (dim : Nat) (p : BasisFn → BasisFn) : Prop :=
  ∀ (f : BasisFn) (i : Nat), i < dim → p (p f) i = f i

theorem LocalMap_id (dim : Nat) : LocalMap dim (fun f => f) := fun _ _ h i hi => h i hi

/-- ★ the depth-`e` DISPATCH is local as soon as its two branches are and the address wire is
    inside the register — this is the `cond` that `wordMap` is built from. -/
theorem LocalMap_cond (dim w : Nat) (p q : BasisFn → BasisFn)
    (hw : w < dim) (hp : LocalMap dim p) (hq : LocalMap dim q) :
    LocalMap dim (fun f => cond (f w) (p f) (q f)) := by
  intro f g hfg i hi
  have hw' : f w = g w := hfg w hw
  show cond (f w) (p f) (q f) i = cond (g w) (p g) (q g) i
  rw [hw']
  cases g w
  · exact hq f g hfg i hi
  · exact hp f g hfg i hi

theorem LocalMap_flipAt (dim tg : Nat) : LocalMap dim (flipAt tg) := by
  intro f g hfg i hi
  show (update f tg (!f tg)) i = (update g tg (!g tg)) i
  by_cases hx : i = tg
  · subst hx
    rw [update_eq, update_eq, hfg i hi]
  · rw [update_neq _ _ _ _ hx, update_neq _ _ _ _ hx]
    exact hfg i hi

theorem LocalMap_word2 (dim p0 p1 : Nat) : ∀ wb, LocalMap dim (word2 p0 p1 wb)
  | 0     => LocalMap_flipAt dim p0
  | _ + 1 => LocalMap_flipAt dim p1

/-! ## §2 THE CONSTRUCTOR

`funbool_to_nat dim` is injective on the first `dim` bits, and `nat_to_funbool dim` is a section
of it there.  So a LOCAL `p` induces a well-defined function on `Fin (2^dim)`, and the 0/1 matrix
that moves the standard basis by it realises `p`. -/

/-- `funbool_to_nat dim` sees exactly the first `dim` wires — and sees them FAITHFULLY. -/
theorem funbool_to_nat_inj_below :
    ∀ (n : Nat) (f g : BasisFn), funbool_to_nat n f = funbool_to_nat n g →
      ∀ i, i < n → f i = g i
  | 0,     _, _, _, _, hi => absurd hi (by omega)
  | n + 1, f, g, h, i, hi => by
      rw [funbool_to_nat_succ, funbool_to_nat_succ] at h
      rcases Nat.lt_or_ge i n with hin | hin
      · refine funbool_to_nat_inj_below n f g ?_ i hin
        cases hf : f n <;> cases hg : g n <;> rw [hf, hg] at h <;>
          simp only [Bool.false_eq_true, if_false, if_true, if_neg, if_pos] at h <;> omega
      · have hi' : i = n := by omega
        subst hi'
        cases hf : f i <;> cases hg : g i <;> rw [hf, hg] at h <;>
          simp only [Bool.false_eq_true, if_false, if_true, if_neg, if_pos] at h <;> omega

/-- two basis states are the same vector only if their assignments agree ON THE REGISTER. -/
theorem f_to_vec_inj_below (dim : Nat) (a b : BasisFn) (h : f_to_vec dim a = f_to_vec dim b) :
    ∀ w, w < dim → a w = b w := by
  refine funbool_to_nat_inj_below dim a b ?_
  have h4 := congrFun (congrFun h ⟨funbool_to_nat dim a, funbool_to_nat_lt dim a⟩) 0
  show funbool_to_nat dim a = funbool_to_nat dim b
  by_contra hne
  rw [show f_to_vec dim a = basis_vector (2 ^ dim) (funbool_to_nat dim a) from rfl,
    show f_to_vec dim b = basis_vector (2 ^ dim) (funbool_to_nat dim b) from rfl,
    basis_vector_apply, basis_vector_apply, if_pos rfl, if_neg hne] at h4
  exact one_ne_zero h4

/-- `nat_to_funbool dim` is a section of `funbool_to_nat dim` ON THE FIRST `dim` WIRES. -/
theorem nat_to_funbool_section (dim : Nat) (f : BasisFn) :
    ∀ i, i < dim → nat_to_funbool dim (funbool_to_nat dim f) i = f i := by
  refine funbool_to_nat_inj_below dim _ f ?_
  exact funbool_to_nat_nat_to_funbool dim (funbool_to_nat dim f) (funbool_to_nat_lt dim f)

/-- ★★★★★★★ **THE GENERIC BASIS-PERMUTATION MATRIX.**  Column `j` is the standard basis vector
    at the index `p` sends `j` to.  ⚠ NOTE WHAT IS *NOT* ASSUMED: `p` need not be injective,
    surjective or involutive for the ACTION theorem — `f_to_vec` lands on standard basis vectors,
    so `[i = q j]` realises any LOCAL `q`.  Bijectivity buys UNITARITY (§5d), not existence. -/
noncomputable def basisPermMat (dim : Nat) (p : BasisFn → BasisFn) : Square dim :=
  Matrix.of fun i j =>
    if funbool_to_nat dim (p (nat_to_funbool dim j.val)) = i.val then (1 : ℂ) else 0

theorem basisPermMat_apply (dim : Nat) (p : BasisFn → BasisFn) (i j : Fin (2 ^ dim)) :
    basisPermMat dim p i j
      = if funbool_to_nat dim (p (nat_to_funbool dim j.val)) = i.val then (1 : ℂ) else 0 := rfl

/-- ★★★★★★★ **THE CONSTRUCTOR IS CORRECT.**  EVERY local basis map has a `Square dim` realiser. -/
theorem basisPermMat_basis (dim : Nat) (p : BasisFn → BasisFn) (hp : LocalMap dim p) :
    BasisOp dim (basisPermMat dim p) p := by
  intro f
  have hlt : funbool_to_nat dim f < 2 ^ dim := funbool_to_nat_lt dim f
  have hround : funbool_to_nat dim (p (nat_to_funbool dim (funbool_to_nat dim f)))
      = funbool_to_nat dim (p f) :=
    funbool_to_nat_congr dim _ _ (hp _ f (nat_to_funbool_section dim f))
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  rw [show f_to_vec dim f = basis_vector (2 ^ dim) (funbool_to_nat dim f) from rfl,
    mul_basis_vector_apply (basisPermMat dim p) (funbool_to_nat dim f) hlt i]
  show (if funbool_to_nat dim (p (nat_to_funbool dim (funbool_to_nat dim f))) = i.val
          then (1 : ℂ) else 0)
      = f_to_vec dim (p f) i 0
  rw [hround, show f_to_vec dim (p f) = basis_vector (2 ^ dim) (funbool_to_nat dim (p f)) from rfl,
    basis_vector_apply]
  by_cases hh : funbool_to_nat dim (p f) = i.val
  · rw [if_pos hh, if_pos hh.symm]
  · rw [if_neg hh, if_neg (fun hc => hh hc.symm)]

/-- the `an`-CONTROLLED realiser of a local body — the exact shape `CtlOp` asks for. -/
noncomputable def ctlMat (dim an : Nat) (δ : BasisFn → BasisFn) : Square dim :=
  basisPermMat dim (fun f => cond (f an) (δ f) f)

/-- ★★★★★★ **EVERY LOCAL BODY HAS A CONTROLLED REALISER.** -/
theorem CtlOp_ctlMat (dim an : Nat) (δ : BasisFn → BasisFn)
    (han : an < dim) (hδ : LocalMap dim δ) :
    CtlOp dim an (ctlMat dim an δ) δ :=
  basisPermMat_basis dim _ (LocalMap_cond dim an δ (fun f => f) han hδ (LocalMap_id dim))

/-! ### §2b ⚠ `LocalMap` IS A REAL SIDE CONDITION, NOT DECORATION -/

/-- a map that READS wire `dim` — one wire outside the register — and flips wire `0` accordingly. -/
def peeker (dim : Nat) (f : BasisFn) : BasisFn := cond (f dim) (flipAt 0 f) f

/-- ★★★★★ **THE CONTROL ON THE HYPOTHESIS: A NON-LOCAL MAP HAS *NO* REALISER AT ALL.**  So
    `basisPermMat_basis` could not have been stated without `LocalMap`, and `RealiserFamily_generic`
    is not assuming something for free. -/
theorem no_realiser_for_a_nonlocal_map (dim : Nat) (hd : 0 < dim) :
    ¬ ∃ M : Square dim, BasisOp dim M (peeker dim) := by
  rintro ⟨M, hM⟩
  have hne : (0 : Nat) ≠ dim := by omega
  have hv : f_to_vec dim (fun _ => false) = f_to_vec dim (update (fun _ => false) dim true) :=
    f_to_vec_congr dim _ _ (fun i hi => (update_neq (fun _ => false) dim i true (by omega)).symm)
  have h0 := hM (fun _ => false)
  have h1 := hM (update (fun _ => false) dim true)
  rw [← hv] at h1
  have hb := f_to_vec_inj_below dim _ _ (h0.symm.trans h1) 0 hd
  have hl : peeker dim (fun _ => false) 0 = false := rfl
  have hr : peeker dim (update (fun _ => false) dim true) 0 = true := by
    show (cond ((update (fun _ => false) dim true) dim)
        (flipAt 0 (update (fun _ => false) dim true)) (update (fun _ => false) dim true)) 0 = true
    rw [update_eq, cond_true]
    show (update (update (fun _ => false) dim true) 0
        (!(update (fun _ => false) dim true) 0)) 0 = true
    rw [update_eq, update_neq (fun _ => false) dim 0 true hne]
    rfl
  rw [hl, hr] at hb
  exact Bool.false_ne_true hb

/-! ## §3 `wordMap` IS LOCAL — SO `RealiserFamily` HOLDS AT EVERY TABLE AND EVERY DEPTH -/

theorem wordMap_local (dim addrB : Nat) (word : Nat → BasisFn → BasisFn)
    (hword : ∀ wb, LocalMap dim (word wb)) :
    ∀ (e wb : Nat), (∀ j, j < e → addrB + j < dim) → LocalMap dim (wordMap addrB word e wb)
  | 0,     wb, _    => hword wb
  | e + 1, wb, haddr => by
      have hlt : addrB + e < dim := haddr e (Nat.lt_succ_self e)
      have hlo : ∀ j, j < e → addrB + j < dim := fun j hj => haddr j (Nat.lt_succ_of_lt hj)
      exact LocalMap_cond dim (addrB + e) _ _ hlt
        (wordMap_local dim addrB word hword e (wb + 2 ^ e) hlo)
        (wordMap_local dim addrB word hword e wb hlo)

/-- ★★★★★★★ **THE RESIDUAL, CLOSED.**  `RealiserFamily` for an ARBITRARY `word`, an ARBITRARY
    side condition `S`, and EVERY depth `d` — the only hypotheses are that each leaf write is a
    map of the register (`LocalMap`) and that the `d` address wires it dispatches on ARE in the
    register.  ⚠ `S` is not used at all: the family exists for every `S`. -/
theorem RealiserFamily_generic (dim addrB ancB d : Nat) (word : Nat → BasisFn → BasisFn)
    (S : Nat → Prop) (hword : ∀ wb, LocalMap dim (word wb))
    (haddr : ∀ j, j < d → addrB + j < dim) :
    RealiserFamily dim addrB ancB d word S :=
  ⟨fun e ct' wb' => ctlMat dim ct' (wordMap addrB word e wb'), by
    intro e ct' wb' he _hle hct _hS
    exact CtlOp_ctlMat dim ct' _ hct
      (wordMap_local dim addrB word hword e wb' (fun j hj => haddr j (by omega)))⟩

/-! ## §4 THE ARBITRARY Nat-VALUED TABLE -/

/-- the QROM write of the Nat table entry `z` into the position band `posB … posB + W - 1`:
    XOR wire `posB + i` for every SET bit `i` of `z`.  ★ this is exactly the basis map
    `SegCohSpecSide.cxFold_basis` reads off the emitted fold of `CX`s (§5a). -/
def xorBand (posB W z : Nat) (f : BasisFn) : BasisFn :=
  fun w => if (posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB) then !f w else f w

/-- the leaf write family of an ARBITRARY Nat-valued table `T`. -/
def tableWord (posB W : Nat) (T : Nat → Nat) : Nat → BasisFn → BasisFn :=
  fun wb => xorBand posB W (T wb)

theorem LocalMap_xorBand (dim posB W z : Nat) : LocalMap dim (xorBand posB W z) := by
  intro f g hfg i hi
  show (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then !f i else f i)
      = (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then !g i else g i)
  rw [hfg i hi]

/-- ★ the OTHER obligation `segChan_run_gen` makes on `word` — `Blind (word wb) w` off the
    position band — also holds at an ARBITRARY Nat table.  Together with `LocalMap_xorBand` this
    discharges everything `segChan_run_gen` asks about the DATA MAP at a general table; what is
    left there is about the leaf CIRCUIT, not about `word`. -/
theorem Blind_xorBand (posB W z w : Nat) (hw : ¬(posB ≤ w ∧ w < posB + W)) :
    Blind (xorBand posB W z) w := by
  intro f x
  funext u
  show (if (posB ≤ u ∧ u < posB + W) ∧ Nat.testBit z (u - posB)
          then !(update f w x) u else (update f w x) u)
      = (update (fun v => if (posB ≤ v ∧ v < posB + W) ∧ Nat.testBit z (v - posB)
                            then !f v else f v) w x) u
  by_cases hu : u = w
  · subst hu
    rw [if_neg (fun hc => hw hc.1), update_eq, update_eq]
  · rw [update_neq _ _ _ _ hu, update_neq _ _ _ _ hu]

/-- exactly the shape of `segChan_run_gen`'s `hword`, at `S w := w` is off the position band. -/
theorem Blind_tableWord (posB W : Nat) (T : Nat → Nat) :
    ∀ wb w, ¬(posB ≤ w ∧ w < posB + W) → Blind (tableWord posB W T wb) w :=
  fun wb w hw => Blind_xorBand posB W (T wb) w hw

/-- ★★★★★★★ **`RealiserFamily` AT AN ARBITRARY Nat-VALUED TABLE, AT EVERY DEPTH.**  This is the
    deliverable: `T : Nat → Nat` is unconstrained, `W` symbolic, `d` symbolic, `S` arbitrary.
    The single side condition is the LAYOUT fact that the `d` address wires are in the register. -/
theorem RealiserFamily_table (dim addrB ancB d posB W : Nat) (T : Nat → Nat) (S : Nat → Prop)
    (haddr : ∀ j, j < d → addrB + j < dim) :
    RealiserFamily dim addrB ancB d (tableWord posB W T) S :=
  RealiserFamily_generic dim addrB ancB d (tableWord posB W T) S
    (fun wb => LocalMap_xorBand dim posB W (T wb)) haddr

/-- ★ THE ANTI-VACUITY WITNESS for the one hypothesis: the REAL segment layout satisfies it.
    At the shipped `d`-address / `W`-position segment (`addrB = 0`, `ancB = d`,
    `dim = 2*d + W + 2^d`) the address wires are the first `d`. -/
theorem RealiserFamily_table_at_seg_layout (d W : Nat) (T : Nat → Nat) (S : Nat → Prop) :
    RealiserFamily (2 * d + W + 2 ^ d) 0 d d (tableWord (2 * d) W T) S :=
  RealiserFamily_table _ 0 d d (2 * d) W T S
    (fun j hj => by have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num); omega)

/-! ## §5 ⚠⚠ THE CONTROLS

A `Prop` of the form `∃ Qop, …` is discharged by ANY matrix with the right basis action, so the
theorems above are worthless unless the matrix that comes out is the one the CIRCUIT builds.
§5a and §5b pin it, as MATRIX EQUALITIES, against the two operators the tree already built by
hand; §5c is the demanded non-`CNOT` control; §5d says it is unitary. -/

/-! ### §5a THE REALISER AT DEPTH 0 *IS* THE EMITTED FOLD OF `CX`s -/

/-- ★★★★★★★ **NOT ABSTRACT JUNK: at depth 0 the generic realiser IS `SegCohSpecSide.cxFold`** —
    the product of `CX (ctl, posB+i)` over the set bits of the table entry that the lowering
    ACTUALLY EMITS.  So the `Qop 0` slot of `RealiserFamily_table` is a real Clifford circuit. -/
theorem ctlMat_zero_is_cxFold (dim ctl posB W z : Nat)
    (hctl : ctl < dim) (hW : posB + W ≤ dim) (hne : ¬(posB ≤ ctl ∧ ctl < posB + W)) :
    ctlMat dim ctl (xorBand posB W z) = cxFold dim ctl posB z W := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [CtlOp_ctlMat dim ctl (xorBand posB W z) hctl (LocalMap_xorBand dim posB W z) f,
    cxFold_basis dim ctl posB z hctl W hW hne f]
  refine f_to_vec_congr dim _ _ (fun i _ => ?_)
  by_cases hin : (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB)
  · cases hc : f ctl
    · show (cond false (xorBand posB W z f) f) i
          = (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then xor (f i) false
              else f i)
      rw [cond_false, if_pos hin, Bool.xor_false]
    · show (cond true (xorBand posB W z f) f) i
          = (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then xor (f i) true
              else f i)
      rw [cond_true, if_pos hin]
      show (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then !f i else f i)
          = xor (f i) true
      rw [if_pos hin, Bool.xor_true]
  · cases hc : f ctl
    · show (cond false (xorBand posB W z f) f) i
          = (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then xor (f i) false
              else f i)
      rw [cond_false, if_neg hin]
    · show (cond true (xorBand posB W z f) f) i
          = (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then xor (f i) true
              else f i)
      rw [cond_true, if_neg hin]
      show (if (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB) then !f i else f i) = f i
      rw [if_neg hin]

/-! ### §5b THE REALISER AT DEPTH 1 *IS* THE HAND-BUILT ADDRESS-DEPENDENT `wD` -/

/-- ★★★★★★★ **AND AT DEPTH 1 IT IS `LookupD1Run.wD`** — the address-DEPENDENT write of the real
    `d = 1` lookup at `T = [1,2]`, which `SegCohNonConst` §5 proves is not any `CNOT`.  Together
    with §5a this says the constructor reproduces BOTH shipped witnesses as EQUALITIES of
    matrices, not merely as another solution of the same `∃`. -/
theorem ctlMat_one_is_wD (n ct ad t1 t2 : Nat)
    (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hca : ct ≠ ad) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2) :
    ctlMat n ct (wordMap ad (word2 t2 t1) 1 0) = LookupD1Run.wD n ct ad t1 t2 := by
  have hlocal : LocalMap n (wordMap ad (word2 t2 t1) 1 0) :=
    wordMap_local n ad (word2 t2 t1) (LocalMap_word2 n t2 t1) 1 0 (fun j hj => by omega)
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [CtlOp_ctlMat n ct _ hct hlocal f,
    BasisOp_wD n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f]
  refine f_to_vec_congr n _ _ (fun i _ => ?_)
  show (cond (f ct) (wordMap ad (word2 t2 t1) 1 0 f) f) i
      = (qFun ct ad (flipAt t1) (flipAt t2) f) i
  unfold qFun
  cases hc : f ct
  · rfl
  · show (wordMap ad (word2 t2 t1) 1 0 f) i = (cond (f ad) (flipAt t1 f) (flipAt t2 f)) i
    rw [wordMap_word2 ad t2 t1 f]

/-! ### §5c THE DEMANDED CONTROL: THE REALISER IS **NOT A CNOT** AT A NON-CONSTANT TABLE -/

/-- the depth-1 realiser of the two-word table, as a `BasisOp` at the `qFun` the block consumes. -/
theorem ctlMat_word2_basis (dim ct addrB p0 p1 : Nat) (hct : ct < dim) (haddr : addrB < dim) :
    BasisOp dim (ctlMat dim ct (wordMap addrB (word2 p0 p1) 1 0))
      (qFun ct addrB (flipAt p1) (flipAt p0)) := by
  have hlocal : LocalMap dim (wordMap addrB (word2 p0 p1) 1 0) :=
    wordMap_local dim addrB (word2 p0 p1) (LocalMap_word2 dim p0 p1) 1 0 (fun j hj => by omega)
  intro f
  rw [CtlOp_ctlMat dim ct _ hct hlocal f]
  refine f_to_vec_congr dim _ _ (fun i _ => ?_)
  show (cond (f ct) (wordMap addrB (word2 p0 p1) 1 0 f) f) i
      = (qFun ct addrB (flipAt p1) (flipAt p0) f) i
  unfold qFun
  cases hc : f ct
  · rfl
  · show (wordMap addrB (word2 p0 p1) 1 0 f) i
        = (cond (f addrB) (flipAt p1 f) (flipAt p0 f)) i
    rw [wordMap_word2 addrB p0 p1 f]

/-- ★★★★★★ **THE CONTROL DEMANDED: THE DEPTH-1 REALISER OF A NON-CONSTANT TABLE IS NOT ANY
    `CNOT`.**  `qFun ct ad (flipAt tg) (flipAt tg)` IS the basis action of `CX (ct, tg)`
    (`SegCohNonConst.BasisOp_CNOT`), so this refutes `ctlMat … = uc_eval (CNOT ct tg)` for EVERY
    target `tg`, at the depth-1 map of a two-word table `T = [T₀, T₁]` with `T₀ ≠ T₁`. -/
theorem ctlMat_nonconstant_is_not_a_cnot (dim ct addrB p0 p1 : Nat)
    (hct : ct < dim) (hp0 : p0 < dim) (hp1 : p1 < dim) (haddr : addrB < dim)
    (h01 : p0 ≠ p1) (hca : ct ≠ addrB)
    (h0c : p0 ≠ ct) (h0a : p0 ≠ addrB) (h1c : p1 ≠ ct) (h1a : p1 ≠ addrB) :
    ∀ tg : Nat, tg < dim → ct ≠ tg →
      ctlMat dim ct (wordMap addrB (word2 p0 p1) 1 0)
        ≠ uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) := by
  intro tg htg hctg hEq
  have hL := ctlMat_word2_basis dim ct addrB p0 p1 hct haddr
  have hR : BasisOp dim (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim))
      (qFun ct addrB (flipAt tg) (flipAt tg)) :=
    BasisOp_CNOT dim ct tg addrB hct htg hctg
  have hmaps : qFun ct addrB (flipAt p1) (flipAt p0)
      = qFun ct addrB (flipAt tg) (flipAt tg) := by
    funext f
    have h1 := hL f
    rw [hEq] at h1
    have h3 : f_to_vec dim (qFun ct addrB (flipAt p1) (flipAt p0) f)
        = f_to_vec dim (qFun ct addrB (flipAt tg) (flipAt tg) f) := h1.symm.trans (hR f)
    have hbelow := f_to_vec_inj_below dim _ _ h3
    funext w
    by_cases hw : w < dim
    · exact hbelow w hw
    · have hoff : ∀ q0 q1 : Nat, q0 < dim → q1 < dim →
          (qFun ct addrB (flipAt q0) (flipAt q1) f) w = f w := by
        intro q0 q1 hq0 hq1
        unfold qFun
        cases f ct
        · rfl
        · cases f addrB
          · show (update f q1 (!f q1)) w = f w
            exact update_neq f q1 w _ (by omega)
          · show (update f q0 (!f q0)) w = f w
            exact update_neq f q0 w _ (by omega)
      rw [hoff p1 p0 hp1 hp0, hoff tg tg htg htg]
  exact qFun_nonconstant_is_not_a_cnot ct addrB p1 p0 (Ne.symm h01) hca h1c h1a h0c h0a tg hmaps

/-! ### §5d THE REALISER IS A GENUINE QUANTUM OPERATOR — UNITARY -/

theorem InvolutiveOn_xorBand (dim posB W z : Nat) : InvolutiveOn dim (xorBand posB W z) := by
  intro f i _
  by_cases hC : (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB)
  · simp only [xorBand, if_pos hC, Bool.not_not]
  · simp only [xorBand, if_neg hC]

theorem InvolutiveOn_ctl (dim an : Nat) (δ : BasisFn → BasisFn)
    (hfix : Fixes δ an) (hinv : InvolutiveOn dim δ) :
    InvolutiveOn dim (fun f => cond (f an) (δ f) f) := by
  intro f i hi
  show cond ((cond (f an) (δ f) f) an) (δ (cond (f an) (δ f) f)) (cond (f an) (δ f) f) i = f i
  cases hb : f an
  · rw [cond_false, hb, cond_false]
  · rw [cond_true, hfix f, hb, cond_true]
    exact hinv f i hi

/-- `M * M = 1` for the realiser of an involutive local map. -/
theorem basisPermMat_mul_self (dim : Nat) (p : BasisFn → BasisFn)
    (hp : LocalMap dim p) (hinv : InvolutiveOn dim p) :
    basisPermMat dim p * basisPermMat dim p = 1 := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.mul_assoc, basisPermMat_basis dim p hp f, basisPermMat_basis dim p hp (p f),
    Matrix.one_mul]
  exact f_to_vec_congr dim _ _ (fun i hi => hinv f i hi)

/-- `Mᴴ = M` for the realiser of an involutive local map: the permutation it names is its own
    inverse, so the 0/1 matrix is symmetric. -/
theorem basisPermMat_conjTranspose (dim : Nat) (p : BasisFn → BasisFn)
    (hp : LocalMap dim p) (hinv : InvolutiveOn dim p) :
    (basisPermMat dim p)ᴴ = basisPermMat dim p := by
  have key : ∀ i j : Fin (2 ^ dim),
      funbool_to_nat dim (p (nat_to_funbool dim i.val)) = j.val →
      funbool_to_nat dim (p (nat_to_funbool dim j.val)) = i.val := by
    intro i j h
    have h1 : ∀ w, w < dim →
        nat_to_funbool dim j.val w = p (nat_to_funbool dim i.val) w := by
      rw [← h]
      exact nat_to_funbool_section dim (p (nat_to_funbool dim i.val))
    have h2 : ∀ w, w < dim →
        p (nat_to_funbool dim j.val) w = p (p (nat_to_funbool dim i.val)) w :=
      hp _ _ h1
    have h3 : funbool_to_nat dim (p (nat_to_funbool dim j.val))
        = funbool_to_nat dim (nat_to_funbool dim i.val) :=
      funbool_to_nat_congr dim _ _ (fun w hw => (h2 w hw).trans (hinv _ w hw))
    rw [h3, funbool_to_nat_nat_to_funbool dim i.val i.isLt]
  ext i j
  rw [Matrix.conjTranspose_apply, basisPermMat_apply, basisPermMat_apply]
  by_cases hc : funbool_to_nat dim (p (nat_to_funbool dim i.val)) = j.val
  · rw [if_pos hc, if_pos (key i j hc), star_one]
  · rw [if_neg hc, if_neg (fun hcon => hc (key j i hcon)), star_zero]

/-- ★★★★★★ **THE REALISER IS UNITARY** whenever the write is an involution — and every QROM
    write is, being an XOR.  So `RealiserFamily` is discharged by a genuine quantum operator,
    not by an arbitrary 0/1 matrix. -/
theorem basisPermMat_unitary (dim : Nat) (p : BasisFn → BasisFn)
    (hp : LocalMap dim p) (hinv : InvolutiveOn dim p) :
    (basisPermMat dim p)ᴴ * basisPermMat dim p = 1 := by
  rw [basisPermMat_conjTranspose dim p hp hinv]
  exact basisPermMat_mul_self dim p hp hinv

/-- the depth-0 slot of `RealiserFamily_table` is unitary — for an ARBITRARY Nat table entry. -/
theorem ctlMat_xorBand_unitary (dim an posB W z : Nat) (han : an < dim)
    (hfix : ¬(posB ≤ an ∧ an < posB + W)) :
    (ctlMat dim an (xorBand posB W z))ᴴ * ctlMat dim an (xorBand posB W z) = 1 := by
  refine basisPermMat_unitary dim _
    (LocalMap_cond dim an _ (fun f => f) han (LocalMap_xorBand dim posB W z) (LocalMap_id dim))
    (InvolutiveOn_ctl dim an _ ?_ (InvolutiveOn_xorBand dim posB W z))
  intro f
  show (if (posB ≤ an ∧ an < posB + W) ∧ Nat.testBit z (an - posB) then !f an else f an) = f an
  rw [if_neg (fun hcon => hfix hcon.1)]

/-! ## §6 THE RESIDUAL IS CLOSED **AT THE CALL SITE**, AND NOTHING IS TRADED AWAY

`RealiserFamily_generic` costs one hypothesis the shipped `RealiserFamily_const` did not pay:
the `d` address wires must be IN the register.  That is not a defect of the constructor — a map
that dispatches on wire `dim + 7` has no `Square dim` realiser at all — and §6a shows it is FREE
wherever it is used: `segChan_run_gen` already assumes `addrB + d ≤ ancB` and `ancB + d < dim`. -/

/-! ### §6a THE CALL-SITE FORM -/

/-- ★★★★★★★ **THE `hQop` ARGUMENT OF `segChan_run_gen` IS NOW FREE.**  `hA` and `hB` are
    VERBATIM two of `segChan_run_gen`'s own layout hypotheses, so at every call site the
    realiser family can be produced with no new obligation beyond leaf locality. -/
theorem RealiserFamily_at_segChan_layout (dim addrB ancB d : Nat)
    (word : Nat → BasisFn → BasisFn) (S : Nat → Prop)
    (hword : ∀ wb, LocalMap dim (word wb))
    (hA : addrB + d ≤ ancB) (hB : ancB + d < dim) :
    RealiserFamily dim addrB ancB d word S :=
  RealiserFamily_generic dim addrB ancB d word S hword (fun j hj => by omega)

/-- …and the same at an ARBITRARY Nat-valued table: the whole `Qop` family, from the table alone. -/
theorem RealiserFamily_table_at_segChan_layout (dim addrB ancB d posB W : Nat)
    (T : Nat → Nat) (S : Nat → Prop) (hA : addrB + d ≤ ancB) (hB : ancB + d < dim) :
    RealiserFamily dim addrB ancB d (tableWord posB W T) S :=
  RealiserFamily_at_segChan_layout dim addrB ancB d (tableWord posB W T) S
    (fun wb => LocalMap_xorBand dim posB W (T wb)) hA hB

/-! ### §6b BOTH SHIPPED WITNESSES, RE-DERIVED -/

theorem RealiserFamily_const_of_generic (dim addrB ancB d tg : Nat)
    (haddr : ∀ j, j < d → addrB + j < dim) :
    RealiserFamily dim addrB ancB d (fun _ => flipAt tg) (fun w => w ≠ tg) :=
  RealiserFamily_generic dim addrB ancB d _ _ (fun _ => LocalMap_flipAt dim tg) haddr

theorem RealiserFamily_word2_of_generic :
    RealiserFamily 6 0 1 1 (word2 2 3) (fun w => w ≠ 2 ∧ w ≠ 3) :=
  RealiserFamily_generic 6 0 1 1 (word2 2 3) _ (LocalMap_word2 6 2 3) (fun j hj => by omega)

/-- THE PIN: the re-derived `word2` witness has the shipped statement, argument for argument. -/
example : @RealiserFamily_word2_of_generic = @RealiserFamily_word2 := rfl

/-! ### §6c ⚠ THE ANTI-VACUITY WITNESSES — the control hypotheses ARE satisfiable, at the REAL
`d = 1` layout of `40_Lookup.prog` (`dim = 6`, address `0`, ancilla `1`, positions `2,3`,
control `4`, record `5`) — the layout of `SegCohNonConst.segChanG_run_at_nonconstant_table`. -/

/-- ★★★★★★ the generic realiser at the shipped `d = 1` non-constant table IS `wD 6 4 0 3 2` —
    the very matrix that `segChanG_run_at_nonconstant_table` concludes with. -/
theorem ctlMat_at_D1_layout_is_wD :
    ctlMat 6 4 (wordMap 0 (word2 2 3) 1 0) = LookupD1Run.wD 6 4 0 3 2 :=
  ctlMat_one_is_wD 6 4 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- ★★★★★★ …AND THE SAME MATRIX IS NOT ANY `CNOT`.  The two together are the control the
    residual asked for: the constructor's output at a non-constant table is a real, hand-checked
    address-DEPENDENT write, provably outside the reach of the constant-table lemma. -/
theorem ctlMat_at_D1_layout_is_not_a_cnot :
    ∀ tg : Nat, tg < 6 → 4 ≠ tg →
      ctlMat 6 4 (wordMap 0 (word2 2 3) 1 0)
        ≠ uc_eval (BaseUCom.CNOT 4 tg : BaseUCom 6) :=
  ctlMat_nonconstant_is_not_a_cnot 6 4 0 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- ★ and the depth-0 slot of the SAME family is the emitted `cxFold` — anti-vacuity for §5a at
    a real layout (positions `2,3`, i.e. `posB = 2`, `W = 2`; control `4` is outside the band). -/
theorem ctlMat_at_D1_layout_zero_is_cxFold (z : Nat) :
    ctlMat 6 4 (xorBand 2 2 z) = cxFold 6 4 2 z 2 :=
  ctlMat_zero_is_cxFold 6 4 2 2 z (by norm_num) (by norm_num) (by omega)

#print axioms basisPermMat_basis
#print axioms CtlOp_ctlMat
#print axioms RealiserFamily_generic
#print axioms RealiserFamily_table
#print axioms RealiserFamily_table_at_seg_layout
#print axioms ctlMat_zero_is_cxFold
#print axioms ctlMat_one_is_wD
#print axioms ctlMat_nonconstant_is_not_a_cnot
#print axioms basisPermMat_unitary
#print axioms ctlMat_xorBand_unitary
#print axioms RealiserFamily_at_segChan_layout
#print axioms RealiserFamily_table_at_segChan_layout
#print axioms RealiserFamily_const_of_generic
#print axioms RealiserFamily_word2_of_generic
#print axioms ctlMat_at_D1_layout_is_wD
#print axioms ctlMat_at_D1_layout_is_not_a_cnot
#print axioms ctlMat_at_D1_layout_zero_is_cxFold
#print axioms Blind_tableWord
#print axioms no_realiser_for_a_nonlocal_map

end FormalRV.QParamSpec.CorpusLookup.RealiserGeneric
