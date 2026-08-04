/-
  FormalRV.QEC.Semantics.PauliSymplectic
  ──────────────────────────────────────
  **THE SYMPLECTIC VIEW OF `PauliString`, AND WHY `commutes` IS A GF(2) FORM.**

  The repository already has the two halves of the stabilizer formalism and never joined them:

  * `Framework.PauliSem` carries `PauliString` as a phase plus a list of Pauli LETTERS, with
    `commutes` counting anticommuting positions;
  * `Framework.LDPC` / `QEC.LogicalFinder` carry GF(2) vectors with `gf2dot`, and every logical
    basis, check matrix and surgery target is stated there.

  `CSSCode.xStab_zStab_commutes` bridges the two for the special case of one X-string against one
  Z-string.  Everything above that — a logical basis, an encoded operator, a merged stabilizer —
  is a MIXED string, and for those the bridge did not exist.  This module supplies it:

      p.commutes q  =  ! sympBit p q          (`commutes_eq_sympBit`)

  where `sympBit` is the GF(2) symplectic form ⟨x_p, z_q⟩ + ⟨z_p, x_q⟩.  With that one theorem
  the whole letter representation becomes linear algebra, `Pauli.mul` becomes XOR
  (`xPart_mul` / `zPart_mul`), and the existing `gf2dot` lemmas apply to Pauli strings.

  ## ⚠ SCOPE — PHASES

  `xPart`/`zPart` forget the phase, deliberately.  `commutes` already ignores it
  (`PPMUpdate.neg_commutes_left`), and `Pauli.mul`'s letter component is phase-independent, so
  every theorem here is exactly as strong on the letter data as it would be with phases carried.
  What is NOT available from this module is the SIGN of a stabilizer generator, i.e. a
  measurement OUTCOME.  Outcome correspondence is handled separately, in `EncodedSimulation`,
  and is not silently assumed here.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.QEC.Addressing
import FormalRV.PPM.Rules.CliffordConj
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Sym

open FormalRV.Framework.LDPC
open FormalRV.Framework.PauliSem
open FormalRV.QEC.LogicalFinder
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.Framework.CliffordConj

/-! ## §1. The symplectic components of a Pauli letter list. -/

/-- The X-component of a single-qubit Pauli.  **Re-points onto the repository's existing
`CliffordConj.toSym`** rather than redefining the symplectic encoding: `toSym` already fixes
`I = (F,F)`, `X = (T,F)`, `Z = (F,T)`, `Y = (T,T)` and carries its inverse `ofSym`. -/
def xbitOf (p : Pauli) : Bool := (toSym p).1

/-- The Z-component, likewise. -/
def zbitOf (p : Pauli) : Bool := (toSym p).2

@[simp] theorem xbitOf_toSym (p : Pauli) : (toSym p).1 = xbitOf p := rfl
@[simp] theorem zbitOf_toSym (p : Pauli) : (toSym p).2 = zbitOf p := rfl

/-- Reassembling a letter from its symplectic bits is the identity. -/
theorem ofSym_bits (p : Pauli) : ofSym (xbitOf p, zbitOf p) = p := by
  cases p <;> rfl

/-- The X-part of a Pauli string, as a GF(2) vector. -/
def xPart (l : List Pauli) : BoolVec := l.map xbitOf

/-- The Z-part. -/
def zPart (l : List Pauli) : BoolVec := l.map zbitOf

@[simp] theorem xPart_nil : xPart [] = [] := rfl
@[simp] theorem zPart_nil : zPart [] = [] := rfl
@[simp] theorem xPart_cons (a : Pauli) (l : List Pauli) :
    xPart (a :: l) = xbitOf a :: xPart l := rfl
@[simp] theorem zPart_cons (a : Pauli) (l : List Pauli) :
    zPart (a :: l) = zbitOf a :: zPart l := rfl

theorem xPart_length (l : List Pauli) : (xPart l).length = l.length := by
  simp [xPart]

theorem zPart_length (l : List Pauli) : (zPart l).length = l.length := by
  simp [zPart]

/-! ## §2. ★ SINGLE-QUBIT COMMUTATION IS THE SYMPLECTIC FORM.

Sixteen cases, each `rfl`.  Everything in §3 is this fact plus parity bookkeeping. -/

/-- **The letter-level bridge.**  Two single-qubit Paulis anticommute exactly when their
symplectic form is 1. -/
theorem pauli_commutes_symp (a b : Pauli) :
    a.commutes b = ! ((xbitOf a && zbitOf b) != (zbitOf a && xbitOf b)) := by
  cases a <;> cases b <;> rfl

/-- `Pauli.mul` XORs the X-components: the letter algebra IS GF(2) addition. -/
theorem xbitOf_mul (a b : Pauli) :
    xbitOf (Pauli.mul a b).2 = (xbitOf a != xbitOf b) := by
  cases a <;> cases b <;> rfl

/-- ...and the Z-components. -/
theorem zbitOf_mul (a b : Pauli) :
    zbitOf (Pauli.mul a b).2 = (zbitOf a != zbitOf b) := by
  cases a <;> cases b <;> rfl

/-! ## §2b. ★★ THE MISSING BRIDGE BETWEEN THE REPOSITORY'S TWO GF(2) INNER PRODUCTS.

`QEC.GF2Linear.dotBit` and `QEC.LogicalFinder.gf2dot` compute the same parity by different
routes — `countP` versus `filter`+`length` — and until now no theorem related them.  Two
disjoint corpora grew on them: `CSSCode` / `Logical` / `LogicalGenuine` / `GF2Linearity` in the
`dotBit` lane, and `LogicalFinder` / `LPLogicalBasis` in the `gf2dot` lane.  A result in one lane
was unusable in the other.  One `simp` fixes that. -/

/-- **★★ THE TWO INNER PRODUCTS AGREE.**  `List.countP_eq_length_filter` is the whole content;
the value is that every `dotBit` lemma now applies to `gf2dot` and conversely. -/
theorem gf2dot_eq_dotBit (u v : BoolVec) : gf2dot u v = dotBit u v := by
  unfold gf2dot dotBit
  rw [List.countP_eq_length_filter]
  refine Bool.eq_iff_iff.mpr ?_
  simp

/-! ## §3. ★★ THE STRING-LEVEL BRIDGE. -/

/-- The GF(2) symplectic form of two Pauli strings. -/
def sympBit (p q : PauliString) : Bool :=
  gf2dot (xPart p.ops) (zPart q.ops) != gf2dot (zPart p.ops) (xPart q.ops)

/-- The same form, on raw letter lists. -/
def sympOps (u v : List Pauli) : Bool :=
  gf2dot (xPart u) (zPart v) != gf2dot (zPart u) (xPart v)

theorem sympBit_eq (p q : PauliString) : sympBit p q = sympOps p.ops q.ops := rfl

/-- **★★ `commutes` IS THE SYMPLECTIC FORM.**  Induction on the two letter lists: the head
contributes `pauli_commutes_symp` and the tail is the induction hypothesis, with the parity of
`countP` matched against the parity `gf2dot` computes.

This is the theorem that lets every GF(2) lemma in the repository act on Pauli strings. -/
theorem commutes_eq_sympOps :
    ∀ u v : List Pauli, u.length = v.length →
      ((u.zip v).countP FormalRV.Framework.PPMUpdate.antiP % 2 == 0) = ! sympOps u v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have ih := commutes_eq_sympOps as bs (by simpa using h)
      have hpc : FormalRV.Framework.PPMUpdate.antiP (a, b)
          = ((xbitOf a && zbitOf b) != (zbitOf a && xbitOf b)) := by
        show (! a.commutes b) = _
        rw [pauli_commutes_symp]; simp
      show ((((a, b) :: as.zip bs)).countP _ % 2 == 0) = _
      rw [List.countP_cons]
      show (((as.zip bs).countP _ + if FormalRV.Framework.PPMUpdate.antiP (a, b) then 1 else 0)
              % 2 == 0) = ! sympOps (a :: as) (b :: bs)
      have hs : sympOps (a :: as) (b :: bs)
          = (((xbitOf a && zbitOf b) != (zbitOf a && xbitOf b)) != sympOps as bs) := by
        show (gf2dot (xbitOf a :: xPart as) (zbitOf b :: zPart bs)
              != gf2dot (zbitOf a :: zPart as) (xbitOf b :: xPart bs)) = _
        rw [gf2dot_cons, gf2dot_cons]
        show _ = _
        cases h1 : (xbitOf a && zbitOf b) <;> cases h2 : (zbitOf a && xbitOf b) <;>
          cases h3 : gf2dot (xPart as) (zPart bs) <;> cases h4 : gf2dot (zPart as) (xPart bs) <;>
            simp [sympOps, h3, h4]
      rw [hs, hpc]
      rcases Nat.mod_two_eq_zero_or_one ((as.zip bs).countP FormalRV.Framework.PPMUpdate.antiP)
        with hm | hm
      · have : ((as.zip bs).countP FormalRV.Framework.PPMUpdate.antiP % 2 == 0) = true := by
          simp [hm]
        rw [this] at ih
        have hz : sympOps as bs = false := by
          cases hb : sympOps as bs
          · rfl
          · rw [hb] at ih; simp at ih
        cases hx : ((xbitOf a && zbitOf b) != (zbitOf a && xbitOf b)) <;>
          simp [hz, hx, Nat.add_mod, hm]
      · have : ((as.zip bs).countP FormalRV.Framework.PPMUpdate.antiP % 2 == 0) = false := by
          simp [hm]
        rw [this] at ih
        have hz : sympOps as bs = true := by
          cases hb : sympOps as bs
          · rw [hb] at ih; simp at ih
          · rfl
        cases hx : ((xbitOf a && zbitOf b) != (zbitOf a && xbitOf b)) <;>
          simp [hz, hx, Nat.add_mod, hm]

/-- **★★ THE HEADLINE**, on `PauliString`. -/
theorem commutes_eq_sympBit (p q : PauliString) (h : p.ops.length = q.ops.length) :
    p.commutes q = ! sympBit p q := by
  rw [FormalRV.Framework.PPMUpdate.commutes_eq, sympBit_eq]
  exact commutes_eq_sympOps p.ops q.ops h

/-- The convenient direction: commuting is the vanishing of the form. -/
theorem commutes_iff_symp_false (p q : PauliString) (h : p.ops.length = q.ops.length) :
    p.commutes q = true ↔ sympBit p q = false := by
  rw [commutes_eq_sympBit p q h]
  cases sympBit p q <;> simp

/-- The same form written with `dotBit`, so the `CSSCode` / `Logical` corpus can consume it
directly.  This is the shape `LogicalBasis.pairs_delta` and `x_in_ker_hz` are stated in. -/
def sympD (p q : PauliString) : Bool :=
  dotBit (xPart p.ops) (zPart q.ops) != dotBit (zPart p.ops) (xPart q.ops)

theorem sympBit_eq_sympD (p q : PauliString) : sympBit p q = sympD p q := by
  show (gf2dot _ _ != gf2dot _ _) = (dotBit _ _ != dotBit _ _)
  rw [gf2dot_eq_dotBit, gf2dot_eq_dotBit]

/-- **★★ THE FORM THE REST OF THE BUILD USES.**  `commutes` in the `dotBit` lane. -/
theorem commutes_eq_sympD (p q : PauliString) (h : p.ops.length = q.ops.length) :
    p.commutes q = ! sympD p q := by
  rw [commutes_eq_sympBit p q h, sympBit_eq_sympD]

/-! ## §4. ★ THE FORM IS LINEAR IN EACH ARGUMENT.

`Pauli.mul` XORs the symplectic components position by position, so `xPart`/`zPart` are
homomorphisms from the Pauli group onto GF(2)ⁿ.  This is what makes the Gottesman update
`g ↦ g · g_anti` a linear operation. -/

theorem xPart_mulOps :
    ∀ u v : List Pauli, u.length = v.length →
      xPart ((u.zip v).map (fun ab => (Pauli.mul ab.1 ab.2).2))
        = vec_xor (xPart u) (xPart v)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      show xbitOf (Pauli.mul a b).2 :: xPart ((as.zip bs).map _)
             = (xbitOf a != xbitOf b) :: vec_xor (xPart as) (xPart bs)
      rw [xbitOf_mul, xPart_mulOps as bs (by simpa using h)]

theorem zPart_mulOps :
    ∀ u v : List Pauli, u.length = v.length →
      zPart ((u.zip v).map (fun ab => (Pauli.mul ab.1 ab.2).2))
        = vec_xor (zPart u) (zPart v)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      show zbitOf (Pauli.mul a b).2 :: zPart ((as.zip bs).map _)
             = (zbitOf a != zbitOf b) :: vec_xor (zPart as) (zPart bs)
      rw [zbitOf_mul, zPart_mulOps as bs (by simpa using h)]

/-- **`PauliString.mul` XORs the X-parts.**  Uses the repository's own `mul_ops`, which already
proved that the fold's letter component is the pointwise product. -/
theorem xPart_mul (p q : PauliString) (h : p.ops.length = q.ops.length) :
    xPart (p.mul q).ops = vec_xor (xPart p.ops) (xPart q.ops) := by
  rw [FormalRV.Framework.PPMUpdate.mul_ops]
  exact xPart_mulOps p.ops q.ops h

theorem zPart_mul (p q : PauliString) (h : p.ops.length = q.ops.length) :
    zPart (p.mul q).ops = vec_xor (zPart p.ops) (zPart q.ops) := by
  rw [FormalRV.Framework.PPMUpdate.mul_ops]
  exact zPart_mulOps p.ops q.ops h

/-! ## §5. ★ THE X/Z LOWERINGS, IN SYMPLECTIC COORDINATES.

`CSSCode.xStab`/`zStab` are the repository's canonical check-row → Pauli lowering.  In symplectic
coordinates they are exactly "all of the vector in the X slot, nothing in the Z slot" and vice
versa — so the existing corpus of check matrices, logical bases and surgery targets is already
written in the coordinates §3 uses. -/

theorem xPart_xStab (l : BoolVec) : xPart (CSSCode.xStab l).ops = l := by
  show (l.map CSSCode.xbit).map xbitOf = l
  rw [List.map_map]
  have : ∀ b : Bool, (xbitOf ∘ CSSCode.xbit) b = b := by intro b; cases b <;> rfl
  rw [List.map_congr_left (fun b _ => this b)]
  simp

theorem zPart_xStab (l : BoolVec) : zPart (CSSCode.xStab l).ops = List.replicate l.length false := by
  show (l.map CSSCode.xbit).map zbitOf = _
  rw [List.map_map]
  have : ∀ b : Bool, (zbitOf ∘ CSSCode.xbit) b = false := by intro b; cases b <;> rfl
  rw [List.map_congr_left (fun b _ => this b)]
  simp

theorem zPart_zStab (l : BoolVec) : zPart (CSSCode.zStab l).ops = l := by
  show (l.map CSSCode.zbit).map zbitOf = l
  rw [List.map_map]
  have : ∀ b : Bool, (zbitOf ∘ CSSCode.zbit) b = b := by intro b; cases b <;> rfl
  rw [List.map_congr_left (fun b _ => this b)]
  simp

theorem xPart_zStab (l : BoolVec) : xPart (CSSCode.zStab l).ops = List.replicate l.length false := by
  show (l.map CSSCode.zbit).map xbitOf = _
  rw [List.map_map]
  have : ∀ b : Bool, (xbitOf ∘ CSSCode.zbit) b = false := by intro b; cases b <;> rfl
  rw [List.map_congr_left (fun b _ => this b)]
  simp

/-- Pairing against an all-zero vector vanishes — the lemma that kills the cross terms whenever
one side of a form is a pure X- or pure Z-type operator. -/
theorem gf2dot_replicate_false : ∀ (v : BoolVec) (m : Nat), gf2dot v (List.replicate m false) = false
  | [], _ => rfl
  | _ :: _, 0 => by simp [gf2dot]
  | a :: as, m + 1 => by
      show gf2dot (a :: as) (false :: List.replicate m false) = false
      rw [gf2dot_cons, gf2dot_replicate_false as m]
      simp

/-- ...and on the left. -/
theorem gf2dot_replicate_false_left : ∀ (m : Nat) (v : BoolVec),
    gf2dot (List.replicate m false) v = false
  | 0, _ => rfl
  | _ + 1, [] => by simp [gf2dot]
  | m + 1, b :: bs => by
      show gf2dot (false :: List.replicate m false) (b :: bs) = false
      rw [gf2dot_cons, gf2dot_replicate_false_left m bs]
      simp

/-- **★ CONSISTENCY WITH THE EXISTING BRIDGE.**  `CSSCode.xStab_zStab_commutes` said an X-string
and a Z-string commute iff their overlap is even.  §3 must say the same thing, or one of the two
is wrong.  It does. -/
theorem sympBit_xStab_zStab (a b : BoolVec) :
    sympBit (CSSCode.xStab a) (CSSCode.zStab b) = gf2dot a b := by
  show (gf2dot (xPart (CSSCode.xStab a).ops) (zPart (CSSCode.zStab b).ops)
        != gf2dot (zPart (CSSCode.xStab a).ops) (xPart (CSSCode.zStab b).ops)) = _
  rw [xPart_xStab, zPart_zStab, zPart_xStab, xPart_zStab, gf2dot_replicate_false]
  simp

/-- Two X-type strings always commute; two Z-type strings always commute.  Both are corollaries
of §5, and both were already in `CSSCode` — reproved here only to show the symplectic route
agrees, not to replace them. -/
theorem sympBit_xStab_xStab (a b : BoolVec) :
    sympBit (CSSCode.xStab a) (CSSCode.xStab b) = false := by
  show (gf2dot (xPart (CSSCode.xStab a).ops) (zPart (CSSCode.xStab b).ops)
        != gf2dot (zPart (CSSCode.xStab a).ops) (xPart (CSSCode.xStab b).ops)) = _
  rw [zPart_xStab, zPart_xStab, gf2dot_replicate_false, gf2dot_replicate_false_left]
  simp

theorem sympBit_zStab_zStab (a b : BoolVec) :
    sympBit (CSSCode.zStab a) (CSSCode.zStab b) = false := by
  show (gf2dot (xPart (CSSCode.zStab a).ops) (zPart (CSSCode.zStab b).ops)
        != gf2dot (zPart (CSSCode.zStab a).ops) (xPart (CSSCode.zStab b).ops)) = _
  rw [xPart_zStab, xPart_zStab, gf2dot_replicate_false_left, gf2dot_replicate_false]
  simp

/-! ## §6. THE GATE. -/

#verify_clean ofSym_bits
#verify_clean gf2dot_eq_dotBit
#verify_clean sympBit_eq_sympD
#verify_clean commutes_eq_sympD
#verify_clean pauli_commutes_symp
#verify_clean xbitOf_mul
#verify_clean zbitOf_mul
#verify_clean commutes_eq_sympOps
#verify_clean commutes_eq_sympBit
#verify_clean commutes_iff_symp_false
#verify_clean xPart_mul
#verify_clean zPart_mul
#verify_clean xPart_xStab
#verify_clean zPart_zStab
#verify_clean gf2dot_replicate_false
#verify_clean gf2dot_replicate_false_left
#verify_clean sympBit_xStab_zStab
#verify_clean sympBit_xStab_xStab
#verify_clean sympBit_zStab_zStab

end FormalRV.QEC.Sym
