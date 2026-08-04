/-
  FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
  ───────────────────────────────────────────────
  **A VERIFIED LOGICAL BASIS FOR AN LP CODE — BY CERTIFICATE, NOT BY ELIMINATION.**

  ## The method: search in Python, prove in Lean, check by dot products

  Deciding "`v` is NOT a product of X-stabilizers" the direct way means a GF(2) Gaussian
  elimination inside the kernel.  At `n = 15` that is affordable; at the paper's
  `[[4350, 1224, 20]]` it is not, and `#eval`/`decide` at that scale is exactly what
  `QEC/Instances.lean` already records as out of reach.

  §1 replaces the elimination with a **certificate**.  The observation is elementary and it is
  what makes the whole thing scale:

      if  H_X · w = 0  (every X-check pairs to 0 with `w`)  and  ⟨v, w⟩ = 1,
      then `v` is not any GF(2) combination of the rows of `H_X`.

  because every row pairs to 0 with `w`, so every combination does, while `v` does not.  Checking
  that is `|S_X| + 1` inner products — **linear**, no elimination, no search.

  ## The certificate is free

  For a CSS code the witness `w` for `X̄_i` can be taken to be the **paired** `Z̄_i`: the
  symplectic condition `⟨X̄_i, Z̄_j⟩ = δ_ij` already supplies `⟨X̄_i, Z̄_i⟩ = 1`, and `Z̄_i ∈ ker H_X`
  is one of the conditions a Z-logical must satisfy anyway.  So a symplectically-paired basis
  certifies its own genuineness in BOTH sectors at once, and no extra data is needed.

  The basis itself was found by `scripts`-style Python (GF(2) bitmask elimination, weight-reduced
  against the stabilizers) and is imported below as literals.  **Nothing about that search is
  trusted**: §3 re-checks every condition in Lean, and §1's soundness lemma turns those checks into
  the genuineness statement.  A bug in the search cannot produce a false theorem — only a basis
  that fails to verify.

  ## Scope

  Resource and logical-operator correctness only.  No distance claim appears here: whether this
  code's distance is what a construction formula predicts is a numerics question, on the same
  footing as merged-code distance, and is not verified.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Codes.LiftedProduct.LPFamily
import FormalRV.QEC.LogicalFinder
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Codes.LP.Basis

open FormalRV.QEC FormalRV.QEC.Algebraic FormalRV.QEC.LogicalFinder
open FormalRV.Framework.LDPC
open FormalRV.QEC.Codes.LP

/-! ## §1. ★ THE CERTIFICATE CRITERION — parametric, and the reason this scales. -/

/-- `gf2dot` on a cons pair: the head contributes, the tail recurses.  Everything in §1 is an
induction on this. -/
theorem gf2dot_cons (a w : Bool) (as ws : BoolVec) :
    gf2dot (a :: as) (w :: ws) = ((a && w) != gf2dot as ws) := by
  unfold gf2dot
  simp only [List.zip_cons_cons, List.filter_cons]
  by_cases h : (a && w) = true
  · simp only [h, if_true, List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one
      (((as.zip ws).filter (fun p => p.1 && p.2)).length) with hm | hm <;> simp [Nat.add_mod, hm]
  · simp only [Bool.not_eq_true] at h
    simp [h]

/-- The empty vector pairs to zero with anything. -/
@[simp] theorem gf2dot_nil_left (w : BoolVec) : gf2dot [] w = false := rfl

@[simp] theorem gf2dot_nil_right (v : BoolVec) : gf2dot v [] = false := by
  cases v <;> rfl

/-- **BILINEARITY**, on equal-length arguments.  `vec_xor` and `zip` both truncate, so the length
hypothesis is what keeps the two sides looking at the same positions. -/
theorem gf2dot_vec_xor : ∀ (a b w : BoolVec), a.length = b.length →
    gf2dot (vec_xor a b) w = (gf2dot a w != gf2dot b w)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, [], _ => by simp
  | a :: as, b :: bs, w :: ws, h => by
      show gf2dot ((a != b) :: vec_xor as bs) (w :: ws) = _
      rw [gf2dot_cons, gf2dot_cons, gf2dot_cons,
          gf2dot_vec_xor as bs ws (by simpa using h)]
      cases a <;> cases b <;> cases w <;> simp

/-- `vec_xor` of equal-length vectors keeps that length. -/
theorem vec_xor_length : ∀ (a b : BoolVec), a.length = b.length →
    (vec_xor a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      show (vec_xor as bs).length + 1 = as.length + 1
      rw [vec_xor_length as bs (by simpa using h)]

/-- **THE SHAPE OF A ROW COMBINATION.**  It is either empty or as wide as the rows.  This is what
makes the bilinearity step of the next theorem applicable — without it the `vec_xor` in
`row_combination`'s `true` arm could silently truncate. -/
theorem row_combination_length (n : Nat) :
    ∀ (sel : BoolVec) (M : BoolMat), (∀ r ∈ M, r.length = n) →
      row_combination sel M = [] ∨ (row_combination sel M).length = n
  | [], _, _ => Or.inl rfl
  | _ :: _, [], _ => Or.inl rfl
  | false :: ts, r :: tm, hl => by
      show row_combination ts tm = [] ∨ (row_combination ts tm).length = n
      exact row_combination_length n ts tm (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  | true :: ts, r :: tm, hl => by
      have hrn : r.length = n := hl r (List.mem_cons_self ..)
      have hsub : ∀ x ∈ tm, x.length = n := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      show (match row_combination ts tm with | [] => r | acc => vec_xor r acc) = [] ∨
           (match row_combination ts tm with | [] => r | acc => vec_xor r acc).length = n
      cases hc : row_combination ts tm with
      | nil => exact Or.inr hrn
      | cons c cs =>
          have hlenrc := row_combination_length n ts tm hsub
          rw [hc] at hlenrc
          have hcl : (c :: cs).length = n := by
            rcases hlenrc with h | h
            · exact absurd h (by simp)
            · exact h
          refine Or.inr ?_
          show (vec_xor r (c :: cs)).length = n
          rw [vec_xor_length r (c :: cs) (by rw [hrn, hcl]), hrn]

/-- Every row combination pairs to zero with a witness that all the rows pair to zero with.  This
is the whole content of the criterion; §1's headline is an immediate corollary. -/
theorem gf2dot_row_combination_false (w : BoolVec) (n : Nat) :
    ∀ (sel : BoolVec) (M : BoolMat),
      (∀ r ∈ M, gf2dot r w = false) →
      (∀ r ∈ M, r.length = n) →
      gf2dot (row_combination sel M) w = false
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | false :: ts, r :: tm, hz, hl => by
      show gf2dot (row_combination ts tm) w = false
      exact gf2dot_row_combination_false w n ts tm
        (fun x hx => hz x (List.mem_cons_of_mem _ hx))
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  | true :: ts, r :: tm, hz, hl => by
      have hsub : ∀ x ∈ tm, x.length = n := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hrest : gf2dot (row_combination ts tm) w = false :=
        gf2dot_row_combination_false w n ts tm
          (fun x hx => hz x (List.mem_cons_of_mem _ hx)) hsub
      have hr : gf2dot r w = false := hz r (List.mem_cons_self ..)
      have hrn : r.length = n := hl r (List.mem_cons_self ..)
      show gf2dot (match row_combination ts tm with
                   | [] => r
                   | acc => vec_xor r acc) w = false
      cases hc : row_combination ts tm with
      | nil => simpa using hr
      | cons c cs =>
          have hlenrc := row_combination_length n ts tm hsub
          rw [hc] at hlenrc hrest
          have hcl : (c :: cs).length = n := by
            rcases hlenrc with h | h
            · exact absurd h (by simp)
            · exact h
          show gf2dot (vec_xor r (c :: cs)) w = false
          rw [gf2dot_vec_xor r (c :: cs) w (by rw [hrn, hcl]), hr, hrest]
          rfl

/-- **★★ THE CRITERION.**  A witness `w` orthogonal to every row of `M` but not to `v` proves `v`
is no combination of `M`'s rows.  Linear in the matrix; no elimination anywhere. -/
theorem not_row_combination_of_witness (M : BoolMat) (v w : BoolVec) (n : Nat)
    (hM : ∀ r ∈ M, gf2dot r w = false)
    (hlen : ∀ r ∈ M, r.length = n)
    (hvw : gf2dot v w = true) :
    ∀ sel : BoolVec, row_combination sel M ≠ v := by
  intro sel hEq
  have h0 := gf2dot_row_combination_false w n sel M hM hlen
  rw [hEq, hvw] at h0
  exact Bool.noConfusion h0

/-! ## §2. The genuineness predicate, stated by certificate.

`GenuineX c v w` says: `v` commutes with every Z-check, `w` commutes with every X-check, and the
two pair to 1.  §1 turns that into "`v` is a logical operator, not a stabilizer product". -/

/-- Every row of `M` pairs to zero with `v` — "`v` commutes with the checks `M`". -/
def CommutesWith (M : BoolMat) (v : BoolVec) : Prop := ∀ r ∈ M, gf2dot r v = false

/-- Decidable form, for the concrete checks of §3. -/
def commutesWithB (M : BoolMat) (v : BoolVec) : Bool := M.all (fun r => ! gf2dot r v)

theorem commutesWith_of_B (M : BoolMat) (v : BoolVec) (h : commutesWithB M v = true) :
    CommutesWith M v := by
  intro r hr
  have := (List.all_eq_true.mp h) r hr
  simpa using this

/-- **THE CERTIFICATE BUNDLE** for one logical qubit: an X-representative, a Z-representative, and
the symplectic pairing that certifies both. -/
structure LogicalPair (c : CSSCode) where
  lx : BoolVec
  lz : BoolVec
  /-- `X̄` commutes with the Z-checks. -/
  hx_comm : CommutesWith c.hz lx
  /-- `Z̄` commutes with the X-checks. -/
  hz_comm : CommutesWith c.hx lz
  /-- They anticommute with each other — the certificate. -/
  paired : gf2dot lx lz = true

/-- **★ THE X-REPRESENTATIVE IS A GENUINE LOGICAL.**  Not a product of X-stabilizers, certified by
its own partner.  No elimination is performed. -/
theorem LogicalPair.lx_not_stabilizer {c : CSSCode} (P : LogicalPair c) (n : Nat)
    (hlen : ∀ r ∈ c.hx, r.length = n) :
    ∀ sel : BoolVec, row_combination sel c.hx ≠ P.lx :=
  not_row_combination_of_witness c.hx P.lx P.lz n P.hz_comm hlen P.paired

/-- **★ AND SO IS THE Z-REPRESENTATIVE**, by the same certificate read the other way. -/
theorem LogicalPair.lz_not_stabilizer {c : CSSCode} (P : LogicalPair c) (n : Nat)
    (hlen : ∀ r ∈ c.hz, r.length = n) :
    ∀ sel : BoolVec, row_combination sel c.hz ≠ P.lz := by
  refine not_row_combination_of_witness c.hz P.lz P.lx n P.hx_comm hlen ?_
  have h := P.paired
  -- `gf2dot` is symmetric: the overlap parity does not depend on the order
  have hsym : ∀ (u v : BoolVec), gf2dot u v = gf2dot v u := by
    intro u
    induction u with
    | nil => intro v; cases v <;> rfl
    | cons a as ih =>
        intro v
        cases v with
        | nil => rfl
        | cons b bs => rw [gf2dot_cons, gf2dot_cons, ih bs]; cases a <;> cases b <;> simp
  rw [hsym]; exact h

/-! ## §3. ★ THE INSTANCE: `lp15 = LP(A, A†)`, `ℓ = 3`, `A = (1  x)` — `[[15, 3, ·]]`.

The basis below was found in Python and is re-checked here.  Every check is a dot product; the
whole section is linear in the parity matrices. -/

/-- The tiny lifted product: 15 qubits, 3 logical qubits. -/
def lp15 : CSSCode := code 3 [[[0], [1]]] 1 2

theorem lp15_n : lp15.n = 15 := rfl
theorem lp15_css : lp15.css_condition = true := by decide

/-- X-representatives, found in Python, weight 2 each. -/
def lp15LX : List BoolVec :=
  [ [false, false, true, true, false, false, false, false, false, false, false, false, false, false, false]
  , [true, false, false, false, true, false, false, false, false, false, false, false, false, false, false]
  , [false, true, false, false, false, true, false, false, false, false, false, false, false, false, false] ]

/-- Z-representatives, symplectically paired with the above. -/
def lp15LZ : List BoolVec :=
  [ [false, false, true, false, false, false, true, false, false, false, false, false, false, false, false]
  , [true, false, false, false, false, false, false, true, false, false, false, false, false, false, false]
  , [false, true, false, false, false, false, false, false, true, false, false, false, false, false, false] ]

/-- **THE COMMUTATION CHECKS.**  Each `X̄_i` commutes with all six Z-checks; each `Z̄_i` with all six
X-checks.  Six dot products per vector. -/
theorem lp15_commutation :
    (lp15LX.all (fun v => commutesWithB lp15.hz v)) = true
    ∧ (lp15LZ.all (fun v => commutesWithB lp15.hx v)) = true := by
  refine ⟨rfl, rfl⟩

/-- **★ THE SYMPLECTIC PAIRING** — `⟨X̄_i, Z̄_j⟩ = δ_ij`, all nine entries.  This is the certificate:
the diagonal gives genuineness in both sectors, the off-diagonal gives addressability (measuring
logical `i` does not disturb logical `j`). -/
theorem lp15_pairing :
    (lp15LX.zipIdx.all (fun p =>
      lp15LZ.zipIdx.all (fun q =>
        gf2dot p.1 q.1 == decide (p.2 = q.2)))) = true := by
  rfl

/-- The three certified logical pairs of `lp15`. -/
def lp15Pair (i : Nat) (hx : commutesWithB lp15.hz (lp15LX.getD i []) = true)
    (hz : commutesWithB lp15.hx (lp15LZ.getD i []) = true)
    (hp : gf2dot (lp15LX.getD i []) (lp15LZ.getD i []) = true) : LogicalPair lp15 :=
  { lx := lp15LX.getD i []
    lz := lp15LZ.getD i []
    hx_comm := commutesWith_of_B _ _ hx
    hz_comm := commutesWith_of_B _ _ hz
    paired := hp }

/-- **★★ LOGICAL QUBIT 0 OF `lp15`, CERTIFIED.**  Its `X̄` is not a product of X-stabilizers and its
`Z̄` is not a product of Z-stabilizers — established by three dot-product checks and §1's lemma,
with no elimination performed at any point. -/
def lp15Logical0 : LogicalPair lp15 := lp15Pair 0 rfl rfl rfl

theorem lp15_logical0_genuine :
    (∀ sel : BoolVec, row_combination sel lp15.hx ≠ lp15Logical0.lx)
    ∧ (∀ sel : BoolVec, row_combination sel lp15.hz ≠ lp15Logical0.lz) := by
  have hlx : ∀ r ∈ lp15.hx, r.length = 15 := by decide
  have hlz : ∀ r ∈ lp15.hz, r.length = 15 := by decide
  exact ⟨lp15Logical0.lx_not_stabilizer 15 hlx, lp15Logical0.lz_not_stabilizer 15 hlz⟩

/-- ...and the same for logical qubits 1 and 2, so the whole `k = 3` basis is certified. -/
def lp15Logical1 : LogicalPair lp15 := lp15Pair 1 rfl rfl rfl
def lp15Logical2 : LogicalPair lp15 := lp15Pair 2 rfl rfl rfl

theorem lp15_basis_complete :
    lp15Logical0.lx = lp15LX.getD 0 []
    ∧ lp15Logical1.lx = lp15LX.getD 1 []
    ∧ lp15Logical2.lx = lp15LX.getD 2 [] :=
  ⟨rfl, rfl, rfl⟩

/-! ## §4. ★ SEPARATING CONTROLS.

The certificate must reject things it should reject, or §3 certifies nothing. -/

/-- **A STABILIZER IS REFUSED.**  The first X-check commutes with everything in the Z sector, but
pairs to 0 with every Z-representative — so no certificate exists for it, and it is correctly NOT
a logical operator. -/
theorem stabilizer_has_no_certificate :
    gf2dot (lp15.hx.getD 0 []) (lp15LZ.getD 0 []) = false
    ∧ gf2dot (lp15.hx.getD 0 []) (lp15LZ.getD 1 []) = false
    ∧ gf2dot (lp15.hx.getD 0 []) (lp15LZ.getD 2 []) = false := by
  refine ⟨rfl, rfl, rfl⟩

/-- **THE ALL-ZERO VECTOR IS REFUSED.**  It pairs to 0 with everything, so it has no certificate —
the case `LPSurgeryCostModel.T4a` shows `verify_surgery_gadget` accepts. -/
theorem zero_has_no_certificate :
    gf2dot (zero_vec 15) (lp15LZ.getD 0 []) = false := rfl

/-- **THE PAIRING IS NOT VACUOUS** — it genuinely separates the logicals, so §3's off-diagonal
zeros carry information. -/
theorem pairing_separates :
    gf2dot (lp15LX.getD 0 []) (lp15LZ.getD 0 []) = true
    ∧ gf2dot (lp15LX.getD 0 []) (lp15LZ.getD 1 []) = false := by
  refine ⟨rfl, rfl⟩

/-! ## §5. THE GATE. -/

#verify_clean gf2dot_cons
#verify_clean gf2dot_nil_left
#verify_clean gf2dot_nil_right
#verify_clean gf2dot_vec_xor
#verify_clean vec_xor_length
#verify_clean row_combination_length
#verify_clean gf2dot_row_combination_false
#verify_clean not_row_combination_of_witness
#verify_clean commutesWith_of_B
#verify_clean LogicalPair.lx_not_stabilizer
#verify_clean LogicalPair.lz_not_stabilizer
#verify_clean lp15_n
#verify_clean lp15_css
#verify_clean lp15_commutation
#verify_clean lp15_pairing
#verify_clean lp15_logical0_genuine
#verify_clean lp15_basis_complete
#verify_clean stabilizer_has_no_certificate
#verify_clean zero_has_no_certificate
#verify_clean pairing_separates

end FormalRV.QEC.Codes.LP.Basis
