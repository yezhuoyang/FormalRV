/-
  FormalRV.QEC.Semantics.PauliEncode
  ──────────────────────────────────
  **THE ENCODING MAP, AND THE ONE ALGEBRAIC FACT THE SIMULATION SQUARE RESTS ON.**

  A logical Pauli on `k` qubits is sent to a physical Pauli on `n` qubits by selecting logical
  supports: the X-part of the logical selects rows of the `X̄` matrix, the Z-part selects rows of
  the `Z̄` matrix, and the two GF(2) sums become the physical operator's `(x|z)` coordinates.

  Everything the square needs is then ONE theorem:

      ⟪enc a, enc b⟫  =  ⟪a, b⟫                    (`gf2dot_encSupp_encSupp`)

  — the encoding is a SYMPLECTIC ISOMETRY.  And its hypothesis is exactly the δ-pairing that
  `LogicalBasis.pairs_delta` already demands and `LPLogicalBasis.lp15_pairing` already proves:
  `⟪X̄ᵢ, Z̄ⱼ⟫ = δᵢⱼ`.  The same δ that certifies a logical is genuine, and that certifies one PPM
  does not disturb another's target, now certifies that the encoding preserves the whole Pauli
  commutation structure.  Three uses, one certificate.

  ## ⚠ WHY NOT `row_combination`

  `Framework.LDPC.row_combination` truncates: `row_combination_length` can only be stated as
  `= [] ∨ length = n`.  Fed into `PauliString.commutes` — which itself truncates via `zip` — that
  disjunction turns a length slip into a silently-`true` commutation and every theorem downstream
  into a vacuity.  `encSupp` is the same GF(2) selection with an honest `zero_vec n` base, so
  `encSupp_length` is an unconditional equation and the vacuity cannot arise.

  ## ⚠ SCOPE

  Phase-blind, deliberately: see `PauliSymplectic`'s header.  `encPauli` carries the logical
  phase through unchanged, which is what makes `apply_PPM_neg` line up, but no claim is made that
  it is a phase-exact group homomorphism — it is not, and `SimSquare` says why.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.PauliSymplectic
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Enc

open FormalRV.Framework.LDPC
open FormalRV.Framework.PauliSem
open FormalRV.QEC
open FormalRV.QEC.LogicalFinder
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.Sym
open FormalRV.Framework.CliffordConj

/-! ## §1. Symmetry and right-linearity of the GF(2) form.

`LPLogicalBasis` proved `gf2dot_vec_xor` on the left.  The square needs both sides. -/

theorem gf2dot_comm : ∀ u v : BoolVec, gf2dot u v = gf2dot v u
  | [], v => by rw [gf2dot_nil_left, gf2dot_nil_right]
  | u, [] => by rw [gf2dot_nil_left, gf2dot_nil_right]
  | a :: as, b :: bs => by
      rw [gf2dot_cons, gf2dot_cons, gf2dot_comm as bs]
      cases a <;> cases b <;> simp

theorem gf2dot_vec_xor_right (w a b : BoolVec) (h : a.length = b.length) :
    gf2dot w (vec_xor a b) = (gf2dot w a != gf2dot w b) := by
  rw [gf2dot_comm w (vec_xor a b), gf2dot_vec_xor a b w h, gf2dot_comm w a, gf2dot_comm w b]

theorem gf2dot_zero_vec_left (n : Nat) (w : BoolVec) : gf2dot (zero_vec n) w = false :=
  gf2dot_replicate_false_left n w

theorem gf2dot_zero_vec_right (w : BoolVec) (n : Nat) : gf2dot w (zero_vec n) = false :=
  gf2dot_replicate_false w n


/-! ## §1b. GF(2) vector algebra.

`vec_xor` truncates, so commutativity and associativity hold unconditionally (both sides truncate
to the same minimum) while cancellation needs a length.  None of this existed in the repository. -/

theorem vec_xor_comm : ∀ a b : BoolVec, vec_xor a b = vec_xor b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      show (a != b) :: vec_xor as bs = (b != a) :: vec_xor bs as
      rw [vec_xor_comm as bs]
      cases a <;> cases b <;> rfl

theorem vec_xor_assoc : ∀ a b c : BoolVec, vec_xor (vec_xor a b) c = vec_xor a (vec_xor b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
      show ((x != y) != z) :: vec_xor (vec_xor xs ys) zs
             = (x != (y != z)) :: vec_xor xs (vec_xor ys zs)
      rw [vec_xor_assoc xs ys zs]
      cases x <;> cases y <;> cases z <;> rfl

theorem vec_xor_self : ∀ a : BoolVec, vec_xor a a = zero_vec a.length
  | [] => rfl
  | x :: xs => by
      show (x != x) :: vec_xor xs xs = zero_vec (xs.length + 1)
      rw [vec_xor_self xs]
      cases x <;> rfl

theorem vec_xor_zero_left : ∀ (n : Nat) (w : BoolVec), w.length = n → vec_xor (zero_vec n) w = w
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | m + 1, x :: xs, h => by
      show (false != x) :: vec_xor (zero_vec m) xs = x :: xs
      rw [vec_xor_zero_left m xs (by simpa using h)]
      cases x <;> rfl

/-! ## §2. ★ THE SELECTION MAP. -/

/-- `encSupp n a M` — the GF(2) sum of the rows of `M` selected by `a`, on `n` qubits.  Unlike
`row_combination` the empty selection is `zero_vec n`, not `[]`, so the width is unconditional. -/
def encSupp (n : Nat) : BoolVec → BoolMat → BoolVec
  | [],          _      => zero_vec n
  | _,           []     => zero_vec n
  | true  :: bs, r :: M => vec_xor r (encSupp n bs M)
  | false :: bs, _ :: M => encSupp n bs M

@[simp] theorem encSupp_nil_left (n : Nat) (M : BoolMat) : encSupp n [] M = zero_vec n := rfl
@[simp] theorem encSupp_nil_right (n : Nat) (a : BoolVec) : encSupp n a [] = zero_vec n := by
  cases a <;> rfl

theorem encSupp_true (n : Nat) (bs : BoolVec) (r : BoolVec) (M : BoolMat) :
    encSupp n (true :: bs) (r :: M) = vec_xor r (encSupp n bs M) := rfl

theorem encSupp_false (n : Nat) (bs : BoolVec) (r : BoolVec) (M : BoolMat) :
    encSupp n (false :: bs) (r :: M) = encSupp n bs M := rfl

/-- **THE WIDTH IS UNCONDITIONAL** — no disjunction, hence no vacuity channel. -/
theorem encSupp_length (n : Nat) : ∀ (a : BoolVec) (M : BoolMat),
    (∀ r ∈ M, r.length = n) → (encSupp n a M).length = n
  | [], _, _ => by simp [zero_vec]
  | _ :: _, [], _ => by simp [zero_vec]
  | true :: bs, r :: M, hM => by
      have hr : r.length = n := hM r (List.mem_cons_self ..)
      have hrec : (encSupp n bs M).length = n :=
        encSupp_length n bs M (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      rw [encSupp_true, vec_xor_length r _ (by rw [hr, hrec]), hr]
  | false :: bs, _ :: M, hM => by
      rw [encSupp_false]
      exact encSupp_length n bs M (fun x hx => hM x (List.mem_cons_of_mem _ hx))

/-- A vector orthogonal to every row is orthogonal to every selection of rows. -/
theorem gf2dot_encSupp_zero (n : Nat) (w : BoolVec) : ∀ (a : BoolVec) (M : BoolMat),
    (∀ r ∈ M, r.length = n) → (∀ r ∈ M, gf2dot w r = false) →
    gf2dot w (encSupp n a M) = false
  | [], _, _, _ => by rw [encSupp_nil_left]; exact gf2dot_zero_vec_right w n
  | _ :: _, [], _, _ => by rw [encSupp_nil_right]; exact gf2dot_zero_vec_right w n
  | true :: bs, r :: M, hM, hw => by
      have hr : r.length = n := hM r (List.mem_cons_self ..)
      have hrec : (encSupp n bs M).length = n :=
        encSupp_length n bs M (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      rw [encSupp_true, gf2dot_vec_xor_right w r _ (by rw [hr, hrec]),
          hw r (List.mem_cons_self ..),
          gf2dot_encSupp_zero n w bs M (fun x hx => hM x (List.mem_cons_of_mem _ hx))
            (fun x hx => hw x (List.mem_cons_of_mem _ hx))]
      rfl
  | false :: bs, _ :: M, hM, hw => by
      rw [encSupp_false]
      exact gf2dot_encSupp_zero n w bs M (fun x hx => hM x (List.mem_cons_of_mem _ hx))
        (fun x hx => hw x (List.mem_cons_of_mem _ hx))

/-! ## §3. ★★ THE DUAL-BASIS CONDITION — δ, stated so induction can consume it. -/

/-- `Dual X Z` — the pairing matrix of `X` against `Z` is the identity: row `i` of `X` pairs to
`1` with row `i` of `Z` and to `0` with every other row of `Z`, and symmetrically.  This is
`LogicalBasis.pairs_delta` in the shape a simultaneous induction can use. -/
def Dual : BoolMat → BoolMat → Prop
  | [],     []     => True
  | x :: X, z :: Z =>
      gf2dot x z = true ∧ (∀ z' ∈ Z, gf2dot x z' = false) ∧ (∀ x' ∈ X, gf2dot x' z = false)
        ∧ Dual X Z
  | _,      _      => False

/-- Duality is symmetric — needed because the symplectic form has two cross terms. -/
theorem Dual_symm : ∀ X Z : BoolMat, Dual X Z → Dual Z X
  | [], [], _ => trivial
  | x :: X, z :: Z, h => by
      obtain ⟨hxz, hxZ, hXz, hD⟩ := h
      exact ⟨by rw [gf2dot_comm]; exact hxz,
             fun x' hx' => by rw [gf2dot_comm]; exact hXz x' hx',
             fun z' hz' => by rw [gf2dot_comm]; exact hxZ z' hz',
             Dual_symm X Z hD⟩

theorem Dual_length : ∀ X Z : BoolMat, Dual X Z → X.length = Z.length
  | [], [], _ => rfl
  | x :: X, z :: Z, h => by
      have := Dual_length X Z h.2.2.2
      simp [this]


/-! ## §3b. ★ THE DECIDABLE FORM OF DUALITY.

`Dual` is a `Prop` defined by recursion, so it carries no `Decidable` instance.  Instances need a
computable check; this is the `commutesWith_of_B` pattern from `LPLogicalBasis`. -/

/-- Boolean duality test. -/
def dualB : BoolMat → BoolMat → Bool
  | [],     []     => true
  | x :: X, z :: Z =>
      gf2dot x z && Z.all (fun z' => ! gf2dot x z') && X.all (fun x' => ! gf2dot x' z) && dualB X Z
  | _,      _      => false

/-- **THE BRIDGE.**  A `true` from the checker is the `Prop`. -/
theorem Dual_of_dualB : ∀ X Z : BoolMat, dualB X Z = true → Dual X Z
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [dualB] at h
  | _ :: _, [], h => by simp [dualB] at h
  | x :: X, z :: Z, h => by
      simp only [dualB, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine ⟨h1, ?_, ?_, Dual_of_dualB X Z h4⟩
      · intro z' hz'; simpa using h2 z' hz'
      · intro x' hx'; simpa using h3 x' hx'

/-! ## §4. ★★★ THE SYMPLECTIC ISOMETRY.

The whole simulation square is downstream of this one equation. -/

/-- **★★★ THE ENCODING PRESERVES THE SYMPLECTIC FORM.**  Simultaneous induction on the two
matrices and the two selectors; the four `(a₀, b₀)` cases each reduce to δ plus the two
orthogonality clauses of `Dual`. -/
theorem gf2dot_encSupp_encSupp (n : Nat) : ∀ (X Z : BoolMat), Dual X Z →
    ∀ (a b : BoolVec), a.length = X.length → b.length = Z.length →
      (∀ r ∈ X, r.length = n) → (∀ r ∈ Z, r.length = n) →
      gf2dot (encSupp n a X) (encSupp n b Z) = gf2dot a b := by
  intro X
  induction X with
  | nil =>
      intro Z hD a b ha hb _ _
      cases Z with
      | cons z Z' => exact hD.elim
      | nil =>
          cases a with
          | cons _ _ => simp at ha
          | nil =>
              cases b with
              | cons _ _ => simp at hb
              | nil =>
                  rw [encSupp_nil_left, gf2dot_zero_vec_left]
                  rfl
  | cons x X' ih =>
      intro Z hD a b ha hb hXn hZn
      cases Z with
      | nil => exact hD.elim
      | cons z Z' =>
          obtain ⟨hxz, hxZ', hX'z, hD'⟩ := hD
          cases a with
          | nil => simp at ha
          | cons a0 as =>
            cases b with
            | nil => simp at hb
            | cons b0 bs =>
              have has : as.length = X'.length := by simpa using ha
              have hbs : bs.length = Z'.length := by simpa using hb
              have hXn' : ∀ r ∈ X', r.length = n := fun r hr => hXn r (List.mem_cons_of_mem _ hr)
              have hZn' : ∀ r ∈ Z', r.length = n := fun r hr => hZn r (List.mem_cons_of_mem _ hr)
              have hxn : x.length = n := hXn x (List.mem_cons_self ..)
              have hzn : z.length = n := hZn z (List.mem_cons_self ..)
              have hEX : (encSupp n as X').length = n := encSupp_length n as X' hXn'
              have hEZ : (encSupp n bs Z').length = n := encSupp_length n bs Z' hZn'
              have hIH : gf2dot (encSupp n as X') (encSupp n bs Z') = gf2dot as bs :=
                ih Z' hD' as bs has hbs hXn' hZn'
              have hxEZ : gf2dot x (encSupp n bs Z') = false :=
                gf2dot_encSupp_zero n x bs Z' hZn' hxZ'
              have hEXz : gf2dot (encSupp n as X') z = false := by
                rw [gf2dot_comm]
                exact gf2dot_encSupp_zero n z as X' hXn'
                  (fun r hr => by rw [gf2dot_comm]; exact hX'z r hr)
              cases a0 <;> cases b0
              · rw [encSupp_false, encSupp_false, gf2dot_cons, hIH]; simp
              · rw [encSupp_false, encSupp_true,
                    gf2dot_vec_xor_right _ z _ (by rw [hzn, hEZ]), hEXz, hIH, gf2dot_cons]
                simp
              · rw [encSupp_true, encSupp_false,
                    gf2dot_vec_xor x _ _ (by rw [hxn, hEX]), hxEZ, hIH, gf2dot_cons]
                simp
              · rw [encSupp_true, encSupp_true,
                    gf2dot_vec_xor x _ _ (by rw [hxn, hEX]),
                    gf2dot_vec_xor_right x z _ (by rw [hzn, hEZ]),
                    gf2dot_vec_xor_right (encSupp n as X') z _ (by rw [hzn, hEZ]),
                    hxz, hxEZ, hEXz, hIH, gf2dot_cons]
                simp

/-! ## §5. THE ENCODING MAP ON `PauliString`. -/

/-- A symplectic encoding basis: the `X̄` and `Z̄` support matrices of a code. -/
structure EncBasis where
  X : BoolMat
  Z : BoolMat

/-- Well-formedness: both matrices have rows of the code's width, and they are dual. -/
structure EncBasis.Wf (B : EncBasis) (n k : Nat) : Prop where
  xrows : ∀ r ∈ B.X, r.length = n
  zrows : ∀ r ∈ B.Z, r.length = n
  xlen  : B.X.length = k
  zlen  : B.Z.length = k
  dual  : Dual B.X B.Z


/-- Boolean well-formedness check for an encoding basis. -/
def EncBasis.WfB (B : EncBasis) (n k : Nat) : Bool :=
  B.X.all (fun r => decide (r.length = n)) && B.Z.all (fun r => decide (r.length = n))
    && decide (B.X.length = k) && decide (B.Z.length = k) && dualB B.X B.Z

theorem EncBasis.Wf_of_WfB {B : EncBasis} {n k : Nat} (h : B.WfB n k = true) : B.Wf n k := by
  simp only [EncBasis.WfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨fun r hr => by simpa using h1 r hr, fun r hr => by simpa using h2 r hr,
         h3, h4, Dual_of_dualB _ _ h5⟩

/-- Assemble a Pauli letter list from an `(x|z)` support pair — `Y` where both are set. -/
def opsOfSupports (xs zs : BoolVec) : List Pauli := (xs.zip zs).map (fun p => ofSym (p.1, p.2))

theorem xPart_opsOfSupports : ∀ (xs zs : BoolVec), xs.length = zs.length →
    xPart (opsOfSupports xs zs) = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      show xbitOf (ofSym (a, b)) :: xPart (opsOfSupports as bs) = a :: as
      rw [xPart_opsOfSupports as bs (by simpa using h)]
      cases a <;> cases b <;> rfl

theorem zPart_opsOfSupports : ∀ (xs zs : BoolVec), xs.length = zs.length →
    zPart (opsOfSupports xs zs) = zs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      show zbitOf (ofSym (a, b)) :: zPart (opsOfSupports as bs) = b :: bs
      rw [zPart_opsOfSupports as bs (by simpa using h)]
      cases a <;> cases b <;> rfl

theorem opsOfSupports_length (xs zs : BoolVec) (h : xs.length = zs.length) :
    (opsOfSupports xs zs).length = xs.length := by
  simp [opsOfSupports, h]

/-- **★ THE ENCODING MAP.**  The logical phase is carried through unchanged: `X̄`, `Z̄` are the
`+`-phase representatives, so `enc (−P) = −(enc P)` and the `−1` measurement branch lines up. -/
def encPauli (n : Nat) (B : EncBasis) (p : PauliString) : PauliString :=
  ⟨p.phase, opsOfSupports (encSupp n (xPart p.ops) B.X) (encSupp n (zPart p.ops) B.Z)⟩

theorem encPauli_ops (n : Nat) (B : EncBasis) (p : PauliString) :
    (encPauli n B p).ops
      = opsOfSupports (encSupp n (xPart p.ops) B.X) (encSupp n (zPart p.ops) B.Z) := rfl

theorem encPauli_length {B : EncBasis} {n k : Nat} (hw : B.Wf n k) (p : PauliString) :
    (encPauli n B p).ops.length = n := by
  rw [encPauli_ops, opsOfSupports_length _ _
        (by rw [encSupp_length n _ _ hw.xrows, encSupp_length n _ _ hw.zrows]),
      encSupp_length n _ _ hw.xrows]

theorem xPart_encPauli {B : EncBasis} {n k : Nat} (hw : B.Wf n k) (p : PauliString) :
    xPart (encPauli n B p).ops = encSupp n (xPart p.ops) B.X := by
  rw [encPauli_ops, xPart_opsOfSupports _ _
    (by rw [encSupp_length n _ _ hw.xrows, encSupp_length n _ _ hw.zrows])]

theorem zPart_encPauli {B : EncBasis} {n k : Nat} (hw : B.Wf n k) (p : PauliString) :
    zPart (encPauli n B p).ops = encSupp n (zPart p.ops) B.Z := by
  rw [encPauli_ops, zPart_opsOfSupports _ _
    (by rw [encSupp_length n _ _ hw.xrows, encSupp_length n _ _ hw.zrows])]

/-- The `−1` branch is carried: negating the logical negates the encoded image. -/
theorem encPauli_neg (n : Nat) (B : EncBasis) (p : PauliString) :
    encPauli n B p.neg = (encPauli n B p).neg := rfl


/-! ## §4b. ★ SELECTION IS LINEAR IN THE SELECTOR.

This is what makes the Gottesman `g ↦ g · g_anti` branch commute with the encoding, and hence
what makes the simulation square hold WITHOUT a side condition on how many generators the
measurement disturbs. -/

theorem encSupp_vec_xor (n : Nat) : ∀ (u v : BoolVec) (M : BoolMat),
    u.length = v.length → (∀ r ∈ M, r.length = n) →
    encSupp n (vec_xor u v) M = vec_xor (encSupp n u M) (encSupp n v M)
  | [], [], _, _, _ => by
      show zero_vec n = vec_xor (zero_vec n) (zero_vec n)
      rw [vec_xor_self]
      simp [zero_vec]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _ => by
      rw [encSupp_nil_right, encSupp_nil_right, encSupp_nil_right, vec_xor_self]
      simp [zero_vec]
  | a :: as, b :: bs, r :: M, h, hM => by
      have hM' : ∀ x ∈ M, x.length = n := fun x hx => hM x (List.mem_cons_of_mem _ hx)
      have hr : r.length = n := hM r (List.mem_cons_self ..)
      have hrec := encSupp_vec_xor n as bs M (by simpa using h) hM'
      have hEu : (encSupp n as M).length = n := encSupp_length n as M hM'
      have hEv : (encSupp n bs M).length = n := encSupp_length n bs M hM'
      show encSupp n ((a != b) :: vec_xor as bs) (r :: M) = _
      cases a <;> cases b
      · show encSupp n (vec_xor as bs) M = vec_xor (encSupp n as M) (encSupp n bs M)
        exact hrec
      · show vec_xor r (encSupp n (vec_xor as bs) M)
               = vec_xor (encSupp n as M) (vec_xor r (encSupp n bs M))
        rw [hrec, ← vec_xor_assoc, ← vec_xor_assoc, vec_xor_comm r (encSupp n as M)]
      · show vec_xor r (encSupp n (vec_xor as bs) M)
               = vec_xor (vec_xor r (encSupp n as M)) (encSupp n bs M)
        rw [hrec, vec_xor_assoc]
      · show encSupp n (vec_xor as bs) M
               = vec_xor (vec_xor r (encSupp n as M)) (vec_xor r (encSupp n bs M))
        rw [hrec, vec_xor_assoc, ← vec_xor_assoc (encSupp n as M) r (encSupp n bs M),
            vec_xor_comm (encSupp n as M) r,
            vec_xor_assoc r (encSupp n as M) (encSupp n bs M),
            ← vec_xor_assoc r r _, vec_xor_self,
            vec_xor_zero_left r.length _ (by
              rw [vec_xor_length (encSupp n as M) (encSupp n bs M) (by rw [hEu, hEv]), hEu, hr])]

/-- Rebuilding a letter list from its own symplectic coordinates is the identity. -/
theorem opsOfSupports_parts : ∀ l : List Pauli, opsOfSupports (xPart l) (zPart l) = l
  | [] => rfl
  | a :: as => by
      show ofSym (xbitOf a, zbitOf a) :: opsOfSupports (xPart as) (zPart as) = a :: as
      rw [opsOfSupports_parts as, ofSym_bits]

/-- **★★ THE ENCODING IS MULTIPLICATIVE ON THE OPERATOR COLUMN.**  Not phase-exact — see the
module header — but exact on `(x|z)`, which is everything the Gottesman update reads. -/
theorem encPauli_mul_ops {B : EncBasis} {n k : Nat} (hw : B.Wf n k) (a b : PauliString)
    (ha : a.ops.length = k) (hb : b.ops.length = k) :
    (encPauli n B (a.mul b)).ops = ((encPauli n B a).mul (encPauli n B b)).ops := by
  have hlen : a.ops.length = b.ops.length := by rw [ha, hb]
  have henc : (encPauli n B a).ops.length = (encPauli n B b).ops.length := by
    rw [encPauli_length hw, encPauli_length hw]
  rw [encPauli_ops, xPart_mul a b hlen, zPart_mul a b hlen,
      encSupp_vec_xor n _ _ B.X (by rw [xPart_length, xPart_length, ha, hb]) hw.xrows,
      encSupp_vec_xor n _ _ B.Z (by rw [zPart_length, zPart_length, ha, hb]) hw.zrows,
      ← opsOfSupports_parts ((encPauli n B a).mul (encPauli n B b)).ops,
      xPart_mul _ _ henc, zPart_mul _ _ henc,
      xPart_encPauli hw, xPart_encPauli hw, zPart_encPauli hw, zPart_encPauli hw]

/-! ## §6. ★★★ THE HOMOMORPHISM. -/

/-- **★★★ THE ENCODING PRESERVES COMMUTATION.**  Both cross terms of the symplectic form are
instances of `gf2dot_encSupp_encSupp` — the second one after `Dual_symm`. -/
theorem encPauli_commutes {B : EncBasis} {n k : Nat} (hw : B.Wf n k)
    (p q : PauliString) (hp : p.ops.length = k) (hq : q.ops.length = k) :
    (encPauli n B p).commutes (encPauli n B q) = p.commutes q := by
  have hxp : (xPart p.ops).length = B.X.length := by rw [xPart_length, hp, hw.xlen]
  have hzp : (zPart p.ops).length = B.Z.length := by rw [zPart_length, hp, hw.zlen]
  have hxq : (xPart q.ops).length = B.X.length := by rw [xPart_length, hq, hw.xlen]
  have hzq : (zPart q.ops).length = B.Z.length := by rw [zPart_length, hq, hw.zlen]
  rw [commutes_eq_sympBit _ _ (by rw [encPauli_length hw, encPauli_length hw]),
      commutes_eq_sympBit _ _ (by rw [hp, hq])]
  congr 1
  show (gf2dot (xPart (encPauli n B p).ops) (zPart (encPauli n B q).ops)
        != gf2dot (zPart (encPauli n B p).ops) (xPart (encPauli n B q).ops)) = _
  rw [xPart_encPauli hw, zPart_encPauli hw, zPart_encPauli hw, xPart_encPauli hw,
      gf2dot_encSupp_encSupp n B.X B.Z hw.dual _ _ hxp hzq hw.xrows hw.zrows,
      gf2dot_encSupp_encSupp n B.Z B.X (Dual_symm _ _ hw.dual) _ _ hzp hxq hw.zrows hw.xrows]
  rfl

/-! ## §7. ★ THE CODE'S OWN CHECKS COMMUTE WITH EVERY ENCODED LOGICAL. -/

/-- An X-check commutes with every encoded logical, provided the Z-logicals are in `ker H_X`. -/
theorem xStab_commutes_encPauli {B : EncBasis} {n k : Nat} (hw : B.Wf n k)
    (row : BoolVec) (hrow : row.length = n)
    (hker : ∀ z ∈ B.Z, gf2dot row z = false) (p : PauliString) :
    (CSSCode.xStab row).commutes (encPauli n B p) = true := by
  rw [commutes_eq_sympBit _ _ (by
        show (row.map CSSCode.xbit).length = _
        rw [List.length_map, hrow, encPauli_length hw])]
  show (! (gf2dot (xPart (CSSCode.xStab row).ops) (zPart (encPauli n B p).ops)
           != gf2dot (zPart (CSSCode.xStab row).ops) (xPart (encPauli n B p).ops))) = true
  rw [xPart_xStab, zPart_xStab, zPart_encPauli hw,
      gf2dot_encSupp_zero n row _ B.Z hw.zrows hker, gf2dot_replicate_false_left]
  rfl

/-- A Z-check commutes with every encoded logical, provided the X-logicals are in `ker H_Z`. -/
theorem zStab_commutes_encPauli {B : EncBasis} {n k : Nat} (hw : B.Wf n k)
    (row : BoolVec) (hrow : row.length = n)
    (hker : ∀ x ∈ B.X, gf2dot row x = false) (p : PauliString) :
    (CSSCode.zStab row).commutes (encPauli n B p) = true := by
  rw [commutes_eq_sympBit _ _ (by
        show (row.map CSSCode.zbit).length = _
        rw [List.length_map, hrow, encPauli_length hw])]
  show (! (gf2dot (xPart (CSSCode.zStab row).ops) (zPart (encPauli n B p).ops)
           != gf2dot (zPart (CSSCode.zStab row).ops) (xPart (encPauli n B p).ops))) = true
  rw [xPart_zStab, zPart_zStab, xPart_encPauli hw,
      gf2dot_encSupp_zero n row _ B.X hw.xrows hker, gf2dot_replicate_false_left]
  rfl

/-! ## §8. THE GATE. -/

#verify_clean vec_xor_comm
#verify_clean vec_xor_assoc
#verify_clean vec_xor_self
#verify_clean vec_xor_zero_left
#verify_clean encSupp_vec_xor
#verify_clean opsOfSupports_parts
#verify_clean encPauli_mul_ops
#verify_clean gf2dot_comm
#verify_clean gf2dot_vec_xor_right
#verify_clean encSupp_length
#verify_clean gf2dot_encSupp_zero
#verify_clean Dual_of_dualB
#verify_clean EncBasis.Wf_of_WfB
#verify_clean Dual_symm
#verify_clean Dual_length
#verify_clean gf2dot_encSupp_encSupp
#verify_clean xPart_opsOfSupports
#verify_clean zPart_opsOfSupports
#verify_clean encPauli_length
#verify_clean xPart_encPauli
#verify_clean zPart_encPauli
#verify_clean encPauli_neg
#verify_clean encPauli_commutes
#verify_clean xStab_commutes_encPauli
#verify_clean zStab_commutes_encPauli

end FormalRV.QEC.Semantics.Enc
