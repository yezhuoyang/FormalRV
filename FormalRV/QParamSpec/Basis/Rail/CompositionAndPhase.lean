import FormalRV.QParamSpec.Basis.Rail.GateLayer

/-!
# The composition rule, the swap fold and the phase driver

The composition rule `c_eval_useq_basis` for `a ⨾ b` on the basis rail; reading a `ketConst` band
(`basisOf_ketConst_of_agrees`); `setAt` as `update` (`setAt_eq_update`); the swap cell and the swap
fold over arbitrary wire maps (`swapCell_basis`, `swapFold`); and the phase driver, by which a
phase row is an eigenvalue claim (`specTriple_of_phase_eigen`), with the `|−⟩` arm, the CNOT
cascade into a `|−⟩` wire (`cnotCascade_minusAt`), the uniform-superposition rows
(`specTriple_of_hband`, `specTriple_of_hband_stride`) and `H` as an involution.
-/

namespace FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §13 The composition rule — `a ⨾ b` on the basis rail

The composable unit is NOT `specTriple` — a triple is about ONE block's `assumes`/`ensures` and a
composite's mid-state is named by neither.  The composable unit is the BASIS ACTION
`∀ f, c_eval C (pureOf dim f) = pureOf dim (a f)`, and this is the only rule needed to chain them.
§12's `c_eval_gateCom` and §5's `c_eval_loop_basis` both produce exactly that shape, so a
`gadget; gadget; gadget` body composes with two applications of this and no new semantics. -/

theorem c_eval_useq_basis {dim : Nat} (C1 C2 : BaseCom dim) (a1 a2 : BasisFn → BasisFn)
    (h1 : ∀ f, c_eval C1 (pureOf dim f) = pureOf dim (a1 f))
    (h2 : ∀ f, c_eval C2 (pureOf dim f) = pureOf dim (a2 f))
    (f : BasisFn) :
    c_eval (Com.useq C1 C2) (pureOf dim f) = pureOf dim (a2 (a1 f)) := by
  rw [c_eval_useq, h1, h2]


/-- **A `⨾` LOWERS TO A `useq`** — the structural half of §13.  `c_eval_useq_basis` composes
    the SEMANTICS; this composes the LOWERING, and a `k`-statement gadget body needs exactly `k-1`
    of it.  `Circ.toBaseCom` is an `Option`, so the two halves cannot simply be juxtaposed: the
    `some`-ness has to be carried, which is what makes this a lemma rather than a rewrite.

    **THIS COPY IS DELIBERATE — DO NOT "CONSOLIDATE" IT BY IMPORTING THE OTHER ONE.**
    `GE2021/IdealQFT/PinnedSeam.lean:248` and `GE2021/IdealQFT/CertInstances.lean:273` hold the
    same lemma with the same proof.  Neither imports `QParamSpec`, and importing either here would
    drag the whole GE2021 IdealQFT chain into the corpus rail — a dependency the rail must not have.
    (Those two DO duplicate each other, in the same directory; that one is a real defect, in that
    lane, not this one.) -/
theorem toBaseCom_seq {dim : Nat} (aenv : ArrEnv) (venv : List (String × Nat)) (off : Nat)
    (a b : Circ) (x y : BaseCom dim)
    (ha : a.toBaseCom aenv dim venv off = some x)
    (hb : b.toBaseCom aenv dim venv off = some y) :
    (Circ.seq a b).toBaseCom aenv dim venv off = some (Com.useq x y) := by
  show (match a.toBaseCom aenv dim venv off, b.toBaseCom aenv dim venv off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [ha, hb]

/-! ### reading a `ketConst` band

§6's `foldl_setAt_*` are about `List (Nat × Bool)` — the shape `writerCells` produces.  `basisOf`'s
`.ketConst` arm folds over a bare `List Nat` instead, and no lemma covered it, which is why the
first row whose `assumes` writes `|0⟩` over a BAND (`condAdd`) had nothing to read it with. -/

/-- a `ketConst` band leaves a wire it does not name alone. -/
theorem foldl_setAtC_notMem (bit : Bool) :
    ∀ (ws : List Nat) (f : BasisFn) (w : Nat), (∀ q ∈ ws, q ≠ w) →
      (ws.foldl (fun g q => setAt g q bit) f) w = f w := by
  intro ws
  induction ws with
  | nil => intro f w _; rfl
  | cons a ws ih =>
      intro f w h
      show (ws.foldl _ (setAt f a bit)) w = f w
      rw [ih (setAt f a bit) w (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      have hne : w ≠ a := fun hh => (h a (by simp)) hh.symm
      simp [setAt, hne]

/-! ### §11b A `ketConst` band over wires that already hold that bit is a no-op

WHY THIS IS A RAIL LEMMA AND NOT A ROW STEP.  A spec that borrows a clean ancilla writes it
twice — `⊗ |0⟩_q[flag]` in BOTH `assumes` and `ensures` — while the prior design's encoding function
(`adder_input_F` and friends) already returns `false` there.  So the corpus writer has one MORE
tensor factor than the legacy state has content, and every such row hits the same obstruction:
an `n`-band bridge where the legacy supplies an `(n-1)`-band fact.

Without this, `maModAddConst` would need its four-band `basisOf` proof written out where
`gidAdder`'s three-band one already exists — a second rail for one wire.  With it, the flag factor
peels off and the row reduces to the bridge that is already proved.

The content is exactly "setting a bit that is already set changes nothing", lifted through the
`foldl`.  `basisOf` applies the RIGHT writer LAST (`FormalRV/QParamSpec/QParam/QParamMeaning.lean`), so the peeled factor
is the OUTERMOST one — which is where a borrowed ancilla is always written. -/

theorem basisOf_ketConst_of_agrees (de : DefEnv) (fuel : Nat) (c : Ctx)
    (bit : Bool) (b : Band) (g : BasisFn)
    (hagree : ∀ w ∈ b.wires de fuel c, g w = bit) :
    basisOf de fuel c (.ketConst bit b) g = g := by
  funext w
  show (b.wires de fuel c).foldl (fun g w => setAt g w bit) g w = g w
  by_cases hw : w ∈ b.wires de fuel c
  · rw [foldl_setAtBit_mem bit _ g w hw]
    exact (hagree w hw).symm
  · exact foldl_setAtC_notMem bit _ g w (fun q hq hqw => hw (hqw ▸ hq))

/-- …hence the whole tensor peels: a trailing clean-ancilla factor drops out of the bridge. -/
theorem basisOf_tensor_ketConst_of_agrees (de : DefEnv) (fuel : Nat) (c : Ctx)
    (W : Writer) (bit : Bool) (b : Band) (f : BasisFn)
    (hagree : ∀ w ∈ b.wires de fuel c, basisOf de fuel c W f w = bit) :
    basisOf de fuel c (.tensor W (.ketConst bit b)) f = basisOf de fuel c W f :=
  basisOf_ketConst_of_agrees de fuel c bit b _ hagree

/-- ANTI-VACUITY.  The hypothesis is SATISFIABLE at a real band: a one-wire band over a
    function that is already `false` there.  Without this the two lemmas above could be discharging
    an empty premise and no row would ever notice. -/
theorem basisOf_ketConst_of_agrees_is_satisfiable :
    basisOf [] 0 (default : Ctx) (.ketConst false (Band.one Space.q (SExpr.lit 0)))
      (fun _ => false) = (fun _ => false) :=
  basisOf_ketConst_of_agrees [] 0 default false _ _ (fun _ _ => rfl)

/-- …AND THE WITNESS'S BAND IS NOT EMPTY — it is exactly `[0]`, ONE wire.

This second check is the one that matters.  `basisOf_ketConst_of_agrees`'s hypothesis is
`∀ w ∈ b.wires …`, which is VACUOUSLY TRUE over an empty band — so a "satisfiability witness" built
on a band that happens to evaluate to `[]` would prove nothing at all, and would look exactly like
a real one.  Pinning the wire list is what makes the witness above load-bearing.

`rfl` CANNOT DO THIS, at any fuel: `Band.wires` goes through `toN` on a `ℂ`, which is
NONCOMPUTABLE.  The working idiom is the `simp` set at line 247 — and a `Band.one`, which is also
the right shape, since a borrowed flag ancilla IS a single wire. -/
theorem basisOf_ketConst_witness_band_is_one_wire :
    Band.wires [] 0 (default : Ctx) (Band.one Space.q (SExpr.lit 0)) = [0] := by
  simp [Band.wires, toN, toI, SExpr.evalF]

/-! ### §11c `setAt` is `update` — the corpus's write and the prior design's, identified

THEY ARE NOT THE SAME FUNCTION.  `setAt f w b = fun k => if k == w then b else f k`
(`setAt` in `FormalRV/QParamSpec/QParam/QParamAst.lean`, a **`Bool` `==`**) and `update f c v = fun i => if i = c then v else f i`
(`update` in `FormalRV/Core/QuantumLib.lean`, a **`Prop` `=`**, matching SQIR's).  They are propositionally equal and
NOT definitionally so — `rfl` will not close it, which is exactly the kind of near-miss that looks
like it should already work.

EVERY CONTROLLED ROW NEEDS THIS.  The prior design states its controlled theorems over
`update (adder_input_F …) controlIdx controlBit` (e.g. `controlledModAddConstGate_correct`,
`controlledModAddConstGate_correct` in `FormalRV/Arithmetic/ModularAdder/Gidney/ControlledPipeline/MultiplierStepBaseCases.lean`), while a corpus `ketE` band over a one-wire band writes with
`setAt`.  Without this bridge the two sides never meet, however right both are. -/

theorem setAt_eq_update (f : BasisFn) (w : Nat) (b : Bool) : setAt f w b = update f w b := by
  funext k
  show (if (k == w) = true then b else f k) = (if k = w then b else f k)
  by_cases h : k = w
  · rw [ite_eq_left h, ite_eq_left (by simp [h])]
  · rw [ite_eq_right h, ite_eq_right (by simpa using! h)]

-- I WROTE A SECOND `writeBits_one` HERE AND DELETED IT: `writeBits_one` ALREADY EXISTS at
--   Rail:1187, with the same statement AND the same observation in its docstring.  Search the rail
--   before adding to it — `search-for-the-parametric-calculus-before-hand-rolling`.

/-- ANTI-VACUITY: the bridge COMPUTES, and on a wire that is actually written. -/
theorem setAt_eq_update_is_satisfiable :
    setAt (fun _ => false) 3 true 3 = true ∧ update (fun _ => false) 3 true 3 = true :=
  ⟨rfl, rfl⟩

/-! ### two more arms of the calculus

`valN_iteCmp_eq` was the only comparison arm, and `Shor`'s `cmpGE` tests with `≤`.
`cmpHolds .le` compares the REAL PARTS in ℂ, and `Nat.cast_le` is what makes that the same test as
the ℕ one — the same bridge `_eq` needs from `Nat.cast_inj`.  Adding the arm is EXTENDING THE
CALCULUS, not adding spec syntax: `≤` was already in the grammar and already parsed. -/

theorem valN_iteCmp_le (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (hthen : x ≤ y → SExpr.evalF de fuel c a = (n : ℂ))
    (helse : ¬ x ≤ y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.le l r a b) = (n : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.le l r a b)
      = if cmpHolds CmpOp.le (SExpr.evalF de fuel c l) (SExpr.evalF de fuel c r)
        then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
    conv_lhs => rw [SExpr.evalF]
  have hc : cmpHolds CmpOp.le ((x : Nat) : ℂ) ((y : Nat) : ℂ) = decide (x ≤ y) := by
    simp [cmpHolds]
  rw [hstep, hl, hr, hc]
  by_cases h : x ≤ y
  · rw [ite_eq_left (by simp [h])]; exact hthen h
  · rw [ite_eq_right (by simp [h])]; exact helse h

/-- The strict-comparison (`.lt`) arm of the calculus, sibling of `valN_iteCmp_le`. -/
theorem valN_if_lt (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (ha : x < y → SExpr.evalF de fuel c a = (n : ℂ))
    (hb : ¬ x < y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (.iteCmp .lt l r a b) = (n : ℂ) := by
  conv_lhs => rw [SExpr.evalF]
  rw [hl, hr]
  have hc : cmpHolds .lt (x : ℂ) (y : ℂ) = decide (x < y) := by
    simp [cmpHolds]
  rw [hc]
  by_cases h : x < y
  · rw [ite_eq_left (by simp [h])]; exact ha h
  · rw [ite_eq_right (by simp [h])]; exact hb h

theorem update_update (f : BasisFn) (w : Nat) (a b : Bool) :
    update (update f w a) w b = update f w b := by
  funext x
  by_cases hx : x = w
  · subst hx; rw [update_eq, update_eq]
  · rw [update_neq _ _ _ _ hx, update_neq _ _ _ _ hx, update_neq _ _ _ _ hx]

/-! ### §S The swap cell and the swap fold, over arbitrary wire maps

Three corpus rows are the same loop of three-CNOT swaps over DIFFERENT wire maps — `revRegSwap`
pairs `oA+r` with `oB+(n-1-r)`, `swapAccMult` pairs a STRIDED band with a CONTIGUOUS one.  So the
fold is stated once over two arbitrary maps `wa`, `wb`, with the only hypotheses being what the
`.prog`'s `requires` actually gives: each map INJECTIVE on `[0,n)` and the two ranges DISJOINT.

`swapFold_at` is the whole content: after all `n` cells, `wa r` holds what `wb r` held and vice
versa.  Its induction needs BOTH halves at once — proving the `wa` half alone leaves the `wb` half
unavailable at the step where the two wires exchange — which is why it returns a conjunction.

`swapFold_succ` exists because `List.range (m+1)` is NOT definitionally `List.range m ++ [m]`;
a `show`/`rfl` at the fold does not typecheck. -/

def swapAct (A B : Nat) (f : BasisFn) : BasisFn :=
  fun k => if k = A then f B else if k = B then f A else f k

theorem swapAct_at_A (A B : Nat) (f : BasisFn) : swapAct A B f A = f B := by
  unfold swapAct; rw [ite_eq_left rfl]

theorem swapAct_at_B (A B : Nat) (f : BasisFn) (h : B ≠ A) : swapAct A B f B = f A := by
  unfold swapAct; rw [ite_eq_right h, ite_eq_left rfl]

theorem swapAct_off (A B : Nat) (f : BasisFn) (w : Nat) (h1 : w ≠ A) (h2 : w ≠ B) :
    swapAct A B f w = f w := by
  unfold swapAct; rw [ite_eq_right h1, ite_eq_right h2]

/-- the three-CNOT cell IS the swap, on the basis rail. -/
theorem swapCell_basis (dim A B : Nat) (hAd : A < dim) (hBd : B < dim) (hne : A ≠ B)
    (f : BasisFn) :
    c_eval (Com.useq (Com.embedU (BaseUCom.CNOT A B))
             (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B))))
        (pureOf dim f) = pureOf dim (swapAct A B f) := by
  refine c_eval_useq_basis _ _ (fun g => update g B (xor (g B) (g A)))
    (fun g => update (update g A (xor (g A) (g B))) B
        (xor ((update g A (xor (g A) (g B))) B) ((update g A (xor (g A) (g B))) A)))
    (fun g => c_eval_cx_basis dim A B hAd hBd hne g)
    (fun g => c_eval_useq_basis _ _ (fun h => update h A (xor (h A) (h B))) _
      (fun h => c_eval_cx_basis dim B A hBd hAd (Ne.symm hne) h)
      (fun h => c_eval_cx_basis dim A B hAd hBd hne h) g) f |>.trans ?_
  congr 1
  funext k
  simp only [swapAct, update]
  by_cases h0 : k = A <;> by_cases h1 : k = B <;>
    simp [h0, h1, hne, Ne.symm hne] <;> cases f A <;> cases f B <;> simp

/-! ### the fold, over arbitrary wire maps -/

def swapFold (wa wb : Nat → Nat) (k : Nat) (g : BasisFn) : BasisFn :=
  (List.range k).foldl (fun h r => swapAct (wa r) (wb r) h) g

theorem swapFold_succ (wa wb : Nat → Nat) (g : BasisFn) (m : Nat) :
    swapFold wa wb (m+1) g = swapAct (wa m) (wb m) (swapFold wa wb m g) := by
  unfold swapFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem swapFold_off (wa wb : Nat → Nat) (g : BasisFn) (w : Nat) :
    ∀ k, (∀ i, i < k → w ≠ wa i ∧ w ≠ wb i) → swapFold wa wb k g w = g w := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
      intro hw
      rw [swapFold_succ, swapAct_off _ _ _ w (hw m (by omega)).1 (hw m (by omega)).2]
      exact ih (fun i hi => hw i (by omega))

theorem swapFold_at (wa wb : Nat → Nat) (g : BasisFn) (n : Nat)
    (hwa : ∀ i j, i < n → j < n → wa i = wa j → i = j)
    (hwb : ∀ i j, i < n → j < n → wb i = wb j → i = j)
    (hab : ∀ i j, i < n → j < n → wa i ≠ wb j) :
    ∀ k, k ≤ n → ∀ r, r < k →
      swapFold wa wb k g (wa r) = g (wb r) ∧ swapFold wa wb k g (wb r) = g (wa r) := by
  intro k
  induction k with
  | zero => intro _ r hr; omega
  | succ m ih =>
      intro hm r hr
      have hstep := swapFold_succ wa wb g m
      by_cases hrm : r = m
      · subst hrm
        have hA : swapFold wa wb r g (wa r) = g (wa r) :=
          swapFold_off wa wb g _ r (fun i hi =>
            ⟨fun h => absurd (hwa r i (by omega) (by omega) h) (by omega),
             hab r i (by omega) (by omega)⟩)
        have hB : swapFold wa wb r g (wb r) = g (wb r) :=
          swapFold_off wa wb g _ r (fun i hi =>
            ⟨(hab i r (by omega) (by omega)).symm,
             fun h => absurd (hwb r i (by omega) (by omega) h) (by omega)⟩)
        refine ⟨?_, ?_⟩
        · rw [hstep, swapAct_at_A, hB]
        · rw [hstep, swapAct_at_B _ _ _ (hab r r (by omega) (by omega)).symm, hA]
      · have h1 : wa r ≠ wa m := fun h => hrm (hwa r m (by omega) (by omega) h)
        have h2 : wa r ≠ wb m := hab r m (by omega) (by omega)
        have h3 : wb r ≠ wa m := (hab m r (by omega) (by omega)).symm
        have h4 : wb r ≠ wb m := fun h => hrm (hwb r m (by omega) (by omega) h)
        obtain ⟨iha, ihb⟩ := ih (by omega) r (by omega)
        exact ⟨by rw [hstep, swapAct_off _ _ _ _ h1 h2, iha],
               by rw [hstep, swapAct_off _ _ _ _ h3 h4, ihb]⟩


/-! ## §14 The phase driver — a phase row is an eigenvalue claim, nothing more

§4 named this gap and left it open: a `.smul` row "lands in `specTriple`'s state-EQUALITY arm and
needs `toVec_smul`".  §11 then built `toVec_smul` — and NOTHING consumed it
(`a-green-module-can-be-dead-only-a-consumer-reveals-it`).  This section is the consumer, and it is
the whole of step 4 for a phase row exactly as §1 is for a basis row.

THE SHAPE.  `ensures {{ e * ket }}` is not a writer, so `Assertion.asWriter` gives `none` and the
obligation is the state EQUALITY `c_eval C ρin = toVec post * (toVec post)ᴴ`.  With `post = e * pre`
the right-hand side is `(e * conj e) • ρin` (§11 `toVec_smul`, then `smul_outer_product`), and the
left-hand side of a UNITARY channel on a pure state is `(U u)(U u)ᴴ`.  So the row reduces to

    **`U u = λ u`** — `u` is an EIGENVECTOR of the channel, with the parsed scalar as eigenvalue.

ONE hypothesis, no matrix algebra, and no `|λ| = 1` side condition: both sides carry the SAME
`λ * conj λ` factor, so it cancels formally rather than numerically.

**AND THAT MAKES THE OBLIGATION STRICTLY WEAKER THAN THE SPEC TEXT READS.**  A density matrix
cannot see a global phase — `((-1)^v • u)((-1)^v • u)ᴴ = u uᴴ` — so `ensures {{ (-1)^v * … }}` and
`ensures {{ 1 * … }}` are *the same obligation*.  `toVec_outer_phase_blind` below PROVES that.

THAT IS WHY THIS DRIVER TAKES THE EIGENVECTOR FACT rather than the density equality it could have
got away with.  `U u = λ u` pins `λ` on the nose, so a row proved through here has really checked
its parsed scalar and the field is not silently discarded
(`parsed-then-discarded-field-is-a-defect-class`).  A row that only proved stabilisation would go
green while saying nothing about the sign the `.prog` wrote. -/

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product smul_outer_product) in
/-- **A SCALAR KET'S DENSITY IS `|scalar|²` TIMES THE KET'S DENSITY.**  §11's `toVec_smul`,
    pushed through the outer product — the form `specTriple`'s state-equality arm actually asks
    for. -/
theorem toVec_smul_outer (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (e : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.smul e k) * (Ket.toVec de fuel c dim (.smul e k))ᴴ
      = ((SExpr.evalF de fuel c e) * star (SExpr.evalF de fuel c e)) •
          (Ket.toVec de fuel c dim k * (Ket.toVec de fuel c dim k)ᴴ) := by
  rw [toVec_smul, smul_outer_product]

/-- **THE PARSED SCALAR'S PHASE IS INVISIBLE TO THE OBLIGATION.**  Two `ensures` scalars of the
    same MODULUS denote the same right-hand side, so `specTriple` cannot tell them apart.  This is
    not a defect to fix — a global phase is genuinely unobservable — but it IS the reason
    `specTriple_of_phase_eigen` demands the eigenvector equation: the obligation alone would let a
    row claim any sign it liked. -/
theorem toVec_outer_phase_blind (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket)
    (e e' : SExpr)
    (h : SExpr.evalF de fuel c e * star (SExpr.evalF de fuel c e)
       = SExpr.evalF de fuel c e' * star (SExpr.evalF de fuel c e')) :
    Ket.toVec de fuel c dim (.smul e k) * (Ket.toVec de fuel c dim (.smul e k))ᴴ
      = Ket.toVec de fuel c dim (.smul e' k) * (Ket.toVec de fuel c dim (.smul e' k))ᴴ := by
  rw [toVec_smul_outer, toVec_smul_outer, h]

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product smul_outer_product) in
/-- **THE PHASE DRIVER.**  A row whose `ensures` is the `assumes` times a scalar reduces to
    ONE claim: the channel's unitary has that `assumes` state as an EIGENVECTOR, with the parsed
    scalar as its eigenvalue.  No matrix algebra survives into the row.

    SCOPE.  `assumes` may be ANY ket — `|±⟩`, a Σ, a sum — because nothing here inspects it; the
    row supplies whatever `toVec` normalisation its own writer needs.  What is fixed is that
    `ensures` is `.smul e assumes`, which is the corpus's phase shape (`kickbackCX`, `djOracle`,
    `mcz`, `groverOracle`). -/
theorem specTriple_of_phase_eigen
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (U : BaseUCom dim)
    (pre : Ket) (e : SExpr)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := .smul e pre })
    (hrun : underBinders de fuel b.binders c (fun c' =>
        uc_eval U * Ket.toVec de fuel c' dim pre
          = (SExpr.evalF de fuel c' e) • Ket.toVec de fuel c' dim pre)) :
    specTriple b de fuel c dim (Com.embedU U) := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  -- the `| none =>` arm is `satisfiesKetStab` (marginal on the wires the `ensures` NAMES), not a
  --   full `dim`-wide equality.  `satisfiesKetStab_of_eq` is the congruence that lets this proof —
  --   which produces the OLD equality verbatim — carry over unchanged beneath it.
  refine satisfiesKetStab_of_eq de fuel c' dim (.smul e pre) _ ?_
  show c_eval (Com.embedU U)
      (Ket.toVec de fuel c' dim pre * (Ket.toVec de fuel c' dim pre)ᴴ) = _
  rw [c_eval_embedU, conj_outer_product, hc', smul_outer_product, toVec_smul_outer]

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product) in
/-- **THE GENERAL DRIVER — A ROW WHOSE `ensures` IS A KET IS A STATE MAP, NOTHING MORE.**

`specTriple_of_phase_eigen` takes a single `Com.embedU`; a corpus row almost never IS one.
`djOracle` lowers to a `foldl` of `useq` over `cskip`, and so do `dj`, `nparH`, `mcz` and
`groverOracle` — every loop does.  `comUnitary` extracts the composite unitary of a
measurement-free `BaseCom` and `c_eval_of_comUnitary`
(`c_eval_of_comUnitary` in `FormalRV/Shor/ProgramAdapters/SignedCircBridge.lean`) says that extraction is FAITHFUL, so the whole
obligation becomes one equation between VECTORS:

    uc_eval U * toVec pre  =  toVec post

THIS SUBSUMES THE PHASE DRIVER.  At `post = .smul e pre` the right-hand side is
`evalF e • toVec pre` (§11 `toVec_smul`), which is exactly the eigenvector equation — so
`specTriple_of_phase_eigen_com` is now a two-line corollary and no longer carries its own proof.
It also covers the Σ rows, where `post` is not a scalar multiple of `pre` at all (`nparH`).

`0 < dim` is needed here and NOT in the `embedU` version, because `cskip`'s extracted unitary is
`SKIP` and `uc_eval SKIP = 1` only at a non-empty register. -/
theorem specTriple_of_conjugation
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (C : BaseCom dim) (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hC : ∀ ρ, c_eval C ρ = M * ρ * Mᴴ)
    (pre post : Ket)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        M * Ket.toVec de fuel c' dim pre = Ket.toVec de fuel c' dim post)) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [hpost, Assertion.toVec]
  -- same one-line repair as `specTriple_of_phase_eigen`: the corrected `| none =>` arm is a
  --   `satisfiesKetStab`, and `satisfiesKetStab_of_eq` accepts the equality this proof already had.
  refine satisfiesKetStab_of_eq de fuel c' dim post _ ?_
  rw [hC, conj_outer_product, hc']

/-- …and the `comUnitary` form, for a row that has the extracted unitary rather than the
    conjugation.  `0 < dim` enters HERE and not above, via `c_eval_of_comUnitary`. -/
theorem specTriple_of_state_map
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 0 < dim)
    (C : BaseCom dim) (U : BaseUCom dim) (hU : FormalRV.QParam.comUnitary C = some U)
    (pre post : Ket)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        uc_eval U * Ket.toVec de fuel c' dim pre = Ket.toVec de fuel c' dim post)) :
    specTriple b de fuel c dim C :=
  specTriple_of_conjugation b de fuel c dim C (uc_eval U)
    (FormalRV.QParam.c_eval_of_comUnitary hd C U hU) pre post hA hE hpost hrun

/-- **THE PHASE ARM, AS A COROLLARY OF THE STATE MAP.**  Kept under its own name because it
    is what a phase row wants to cite, and because the `.smul` shape is what makes the eigenvector
    reading obvious — but it no longer duplicates the proof. -/
theorem specTriple_of_phase_eigen_com
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 0 < dim)
    (C : BaseCom dim) (U : BaseUCom dim) (hU : FormalRV.QParam.comUnitary C = some U)
    (pre : Ket) (e : SExpr)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := .smul e pre })
    (hrun : underBinders de fuel b.binders c (fun c' =>
        uc_eval U * Ket.toVec de fuel c' dim pre
          = (SExpr.evalF de fuel c' e) • Ket.toVec de fuel c' dim pre)) :
    specTriple b de fuel c dim C :=
  specTriple_of_state_map b de fuel c dim hd C U hU pre (.smul e pre) hA hE rfl
    (underBinders_mp1 de fuel b.binders c _ _
      (fun c' h => by rw [h, toVec_smul]) hrun)

/-- **THE ANTI-VACUITY WITNESS.**  `hrun` is an EIGENVECTOR equation, and an unsatisfiable one
    would make the driver prove nothing while going green
    (`unsatisfiable-hypothesis-passes-every-gate`).  It is inhabited, and at a NON-TRIVIAL
    eigenvalue: `Z` on `|1⟩_q[0]` has eigenvalue `-1`.

    Stated through the real `Ket.toVec` path — the writer is parsed-corpus shaped
    (`.ketConst true (.one .q (.lit 0))`), not a bare `f_to_vec` — so it witnesses the hypothesis
    the DRIVER asks for and not a weaker cousin of it.  The eigenvalue is `-1`, not `1`: a
    witness at `λ = 1` would be satisfied by the identity and would not exercise the phase at
    all. -/
theorem specTriple_of_phase_eigen_is_satisfiable
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 0 < dim) :
    uc_eval (BaseUCom.Z 0 : BaseUCom dim)
        * Ket.toVec de fuel c dim (.w (.ketConst true (.one .q (.lit 0))))
      = (-1 : ℂ) • Ket.toVec de fuel c dim (.w (.ketConst true (.one .q (.lit 0)))) := by
  have hw : Band.wires de fuel c (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  have hb : basisOf de fuel c (Writer.ketConst true (Band.one Space.q (SExpr.lit 0)))
      (fun _ => false) = setAt (fun _ => false) 0 true := by
    simp [basisOf, hw]
  rw [toVec_of_isBasis _ _ _ _ _ rfl, hb, f_to_vec_Z_uc_eval dim 0 hd]
  simp [setAt]

/-! ### §14b The `|−⟩` arm of `toVec` — the normalisation every phase row needs

`FormalRV/Examples/DJ/Parsed.lean` recorded this as **OWED, NOT PROVED**: "`branchOver` over a one-wire band
emits exactly `minusAt`'s two branches and the coefficients agree (`1/√2 = √2/2`) … but the
`List.map`/`List.sum` normalisation and the `•`-scalar matching did not close under `simp`/`ring_nf`
in the time budgeted.  It is a COMPUTATION, not a mathematical gap."  Discharged here.

IN RAIL, NOT IN `DJParsed`, because `kickbackCX`, `djOracle`, `dj`, `mcz` and `groverOracle` all
need the SAME object.  Stated against `Basis.minusAt` (`Basis/MinusKickback.lean`) rather than
re-spelling its two branches, so there is one `|−⟩` state in the tree and not two
(`one-canonical-proof-path-no-second-rail`). -/

private theorem one_div_sqrt2_C :
    (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [div_eq_div_iff hne (two_ne_zero), one_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem neg_one_div_sqrt2_C :
    (-1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) = (-1 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
  rw [← one_div_sqrt2_C]; ring

/-- `simp` normalises `1 / ↑√2` to `(↑√2)⁻¹`, and `minusAt` is written `↑√2 / 2`.  This is the
    form the normalisation actually lands in — the SHAPE mismatch that stalled the previous
    attempt at this bridge. -/
private theorem inv_sqrt2_C :
    (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  rw [← one_div_sqrt2_C, one_div]

-- `setAt_eq_update'` WAS HERE, private, and is DELETED: §11c's public `setAt_eq_update` is the
--   same statement and sits ABOVE its only consumer.  Its own docstring asked for exactly this
--   ("should be re-pointed here"), so the private copy was retired rather than kept beside a
--   public twin.  A THIRD copy still lives at `FormalRV/Examples/DJ/Parsed.lean` — out of this lane, but it is
--   now the ONLY remaining duplicate (`one-canonical-proof-path-no-second-rail`).

/-- **`|−⟩_q[e]` ON TOP OF A BASIS WRITER IS `minusAt`.**  The `⊗` runs the right
    writer on the single branch the left one produced, so the whole state is `minusAt` at the
    `|−⟩` wire over the basis assignment the left writer wrote. -/
theorem toVec_tensor_minus (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (hw : isBasisWriter w = true) (e : SExpr) :
    Ket.toVec de fuel c dim (.w (.tensor w (.ketMinus (.one .q e))))
      = FormalRV.QParamSpec.Basis.minusAt dim (toN (SExpr.evalF de fuel c e))
          (basisOf de fuel c w (fun _ => false)) := by
  simp [Ket.toVec, Ket.denote, Writer.denote, denote_singleton_of_isBasis de fuel c w hw,
        Band.wires, branchOver, FormalRV.QParamSpec.Basis.minusAt, neg_one_div_sqrt2_C,
        setAt_eq_update, inv_sqrt2_C]

/-- **THE KICKBACK, ON THE CORPUS RAIL — the phase rows' workhorse.**  A `CX` whose TARGET
    carries the `|−⟩` has the parsed `assumes` state as an EIGENVECTOR, with eigenvalue `±1` read
    off the CONTROL's bit.  §14's driver wants exactly this shape, so a kickback row is now this
    lemma plus a value-calculus step and nothing else.

    This is `cnot_minusAt` (`Basis/MinusKickback.lean`) lifted from `minusAt` onto the PARSE,
    which is what `the-obligation-must-BE-the-parse` asks for. -/
theorem cx_minus_eigen (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (hw : isBasisWriter w = true) (e : SExpr) (b : Nat)
    (hb : b < dim) (ht : toN (SExpr.evalF de fuel c e) < dim)
    (hbt : b ≠ toN (SExpr.evalF de fuel c e)) :
    uc_eval (BaseUCom.CNOT b (toN (SExpr.evalF de fuel c e)) : BaseUCom dim)
        * Ket.toVec de fuel c dim (.w (.tensor w (.ketMinus (.one .q e))))
      = (if (basisOf de fuel c w (fun _ => false)) b then (-1 : ℂ) else 1)
          • Ket.toVec de fuel c dim (.w (.tensor w (.ketMinus (.one .q e)))) := by
  rw [toVec_tensor_minus de fuel c dim w hw e]
  exact FormalRV.QParamSpec.Basis.cnot_minusAt dim b _ hb ht hbt _

/-! ### §14c The CNOT cascade into a `|−⟩` wire is a single sign

§14b handles ONE `CX`.  The corpus's phase rows are loops: `djOracle` is a `for` emitting one
`CX(k, n)` per set bit of the secret, and it lowers to a `foldl` of `useq` over `cskip`.  This
section collapses the whole cascade to one eigenvalue, which is what §14's `_com` arm consumes.

THE SIGN IS AN XOR-PARITY, and `maskParity` is written to mirror the corpus's own `djF`
recursion character for character:

    define djF(0, a, x)   = 0
    define djF(k+1, a, x) = (bit(a, k) * bit(x, k)) ⊕ djF(k, a, x)

so the row's value step is a match against the parse rather than a re-derivation. -/

/-- The XOR-parity of `a ∧ g` strictly below `m` — the corpus's `djF`, as a Lean function. -/
def maskParity (a : Nat) (g : Nat → Bool) : Nat → Bool
  | 0     => false
  | m + 1 => xor (a.testBit m && g m) (maskParity a g m)

/-- `maskParity` reads its assignment only BELOW the bound, so a row may hand it the parsed band
    assignment (which is `false` off the band) and match it against `Nat.testBit` of the band's
    value.  Without this the two spellings would have to agree everywhere, which they do not. -/
theorem maskParity_congr (a : Nat) (g g' : Nat → Bool) :
    ∀ m, (∀ k, k < m → g k = g' k) → maskParity a g m = maskParity a g' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
      intro h
      rw [maskParity, maskParity, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- `(-1)^·` turns XOR into multiplication. -/
private theorem sign_xor (p q : Bool) :
    (if xor p q then (-1 : ℂ) else 1)
      = (if p then (-1 : ℂ) else 1) * (if q then (-1 : ℂ) else 1) := by
  cases p <;> cases q <;> norm_num

/-- **THE CASCADE'S EIGENVALUE.**  A chain of `CX(k, N)` — one per set bit of `a` — has
    `minusAt dim N g` as an eigenvector, with eigenvalue `(-1)^{parity of a ∧ g}`.

    It returns the EXTRACTED unitary alongside the eigenvector equation, because §14's `_com`
    arm needs both and proving them separately would mean two inductions over the same fold.

    The hypothesis is BOUNDED (`∀ k < m`), not `∀ k` — an unbounded cell hypothesis is
    unsatisfiable here exactly as `loop-rule-cell-hypothesis-must-be-bounded` records. -/
theorem cnotCascade_minusAt (dim N a : Nat) (hd : 0 < dim) (hN : N < dim) (g : Nat → Bool) :
    ∀ m, (∀ k, k < m → k < dim ∧ k ≠ N) →
      ∃ u : BaseUCom dim,
        FormalRV.QParam.comUnitary
            ((List.range m).foldl (fun acc k => Com.useq acc
                (if a.testBit k then Com.embedU (BaseUCom.CNOT k N) else Com.cskip))
              Com.cskip) = some u
        ∧ uc_eval u * FormalRV.QParamSpec.Basis.minusAt dim N g
            = (if maskParity a g m then (-1 : ℂ) else 1)
              • FormalRV.QParamSpec.Basis.minusAt dim N g := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨BaseUCom.SKIP, rfl, ?_⟩
      rw [uc_eval_SKIP_eq_one hd, Matrix.one_mul]
      simp [maskParity]
  | succ k ih =>
      intro hk
      obtain ⟨hkd, hkN⟩ := hk k (by omega)
      obtain ⟨u, hu, hact⟩ := ih (fun j hj => hk j (by omega))
      -- the cell at `k`, and its own action on the `|−⟩` state
      refine ⟨UCom.seq u (if a.testBit k then BaseUCom.CNOT k N else BaseUCom.SKIP), ?_, ?_⟩
      · rw [List.range_succ, List.foldl_append]
        refine FormalRV.QParam.comUnitary_useq hu ?_
        by_cases hb : a.testBit k
        · simp only [hb, ite_eq_left]; rfl
        · simp only [hb, Bool.false_eq_true, ite_eq_right, ite_false]; rfl
      · rw [show uc_eval (UCom.seq u (if a.testBit k then (BaseUCom.CNOT k N : BaseUCom dim)
                else BaseUCom.SKIP))
              = uc_eval (if a.testBit k then (BaseUCom.CNOT k N : BaseUCom dim)
                  else BaseUCom.SKIP) * uc_eval u from rfl,
            Matrix.mul_assoc, hact, Matrix.mul_smul]
        have hcell : uc_eval (if a.testBit k then (BaseUCom.CNOT k N : BaseUCom dim)
              else BaseUCom.SKIP) * FormalRV.QParamSpec.Basis.minusAt dim N g
            = (if a.testBit k && g k then (-1 : ℂ) else 1)
              • FormalRV.QParamSpec.Basis.minusAt dim N g := by
          by_cases hb : a.testBit k
          · rw [ite_eq_left hb, FormalRV.QParamSpec.Basis.cnot_minusAt dim k N hkd hN hkN g, hb]
            simp
          · rw [ite_eq_right hb, uc_eval_SKIP_eq_one hd, Matrix.one_mul]
            simp [hb]
        rw [hcell, smul_smul, maskParity, sign_xor, mul_comm]

/-! ### §14d The Σ arm — a uniform-superposition row

§14/§14b/§14c are the PHASE half of the phase/Σ/measurement layer.  This is the Σ half, and it has
the same shape: §11 built `toVec_sum` and, like `toVec_smul` before it, nothing consumed it.

THE OBSERVATION.  `ensures {{ Σ x < 2^n . (1/sqrt(2^n)) * |x⟩_q[base,base+n) }}` is a `Ket.sum`,
so `Assertion.asWriter` is `none` and the row lands in the state-EQUALITY arm — the same arm the
phase rows use, reached by a different §11 lemma.  And the state it names is ALREADY BUILT:
`FormalRV.QParam.Ex1.uniformBand`, whose `bandMat_on_zeros_norm` is `H^⊗n |0…0⟩` at abstract `dim`,
`base` and `n`.  So a Σ row is a TRANSPLANT, exactly as `djOracle` was — the work is joining the
parse to that object, not doing the linear algebra. -/

/-- `toVec_sum`'s `(j : ℂ)` is elaborated as a coercion of the LIST, not of the element, so its
    right-hand side is a `List.flatMap (fun a => [↑a])` and not the `List.map` it reads as. This
    turns it back into a map over ℕ, which is the form a row's per-branch lemma matches. -/
theorem map_flatMap_singleton {α β γ : Type*} (g : β → γ) (h : α → β) (l : List α) :
    List.map g (l.flatMap (fun a => [h a])) = List.map (fun a => g (h a)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- `toVec_sum` produces a `List.range` sum; `uniformBand` is a `Finset.range` sum. -/
theorem finset_range_sum_eq_list {β : Type*} [AddCommMonoid β] (f : Nat → β) :
    ∀ n, ∑ x ∈ Finset.range n, f x = ((List.range n).map f).sum := by
  intro n
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append]; simp

/-- **THE PARSED CONTIGUOUS BAND WRITE IS `Ex1.bandAssign`.**  `q[base, base+n)` is
    `strideWires base 1 n`, and writing `v` across it is exactly what `bandAssign` names. -/
theorem writeBits_range_base (base n v : Nat) :
    writeBits (strideWires base 1 n) v (fun _ => false)
      = FormalRV.QParam.Ex1.bandAssign base n v := by
  funext j
  by_cases h : base ≤ j ∧ j < base + n
  · obtain ⟨h1, h2⟩ := h
    have hj : j = base + 1 * (j - base) := by omega
    rw [hj, writeBits_stride_at base 1 v (by omega) n _ (j - base) (by omega)]
    simp only [FormalRV.QParam.Ex1.bandAssign]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  · rw [writeBits_stride_off base 1 v n _ j (fun i hi => by omega)]
    simp only [FormalRV.QParam.Ex1.bandAssign]
    rw [ite_eq_right h]

/-- **THE PARSED UNIFORM SUPERPOSITION *IS* `Ex1.uniformBand`.**  The Σ counterpart of
    §14b's `toVec_tensor_minus`: one lemma, and the row never writes a `2ⁿ`-term sum itself.

    The hypotheses are stated under `c.withVar xv z` for an ARBITRARY `z`, because `toVec_sum`
    re-reads the band expressions once per branch — a hypothesis at the OUTER `c` would not reach
    them.  Same trap as §14c's `hn`/`ha`. -/
theorem toVec_uniform_band (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (NE BE HE SE : SExpr) (base n : Nat)
    (hN : toN (SExpr.evalF de F c NE) = 2 ^ n)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) BE = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) HE = ((base + n : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var xv)) = j)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) SE
            = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    Ket.toVec de F c dim
        (.sum xv NE (.smul SE (.w (.ketE (.var xv) (.range .q BE HE)))))
      = FormalRV.QParam.Ex1.uniformBand dim base n := by
  rw [toVec_sum, hN]
  have hbr : ∀ j : Nat,
      Ket.toVec de F (c.withVar xv (j : ℂ)) dim (.smul SE (.w (.ketE (.var xv) (.range .q BE HE))))
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
          • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign base n j) := by
    intro j
    rw [toVec_smul, hS, toVec_of_isBasis _ _ _ _ _ rfl]
    congr 2
    simp only [basisOf,
      wires_range_q de F _ BE HE base (base + n) (hB _) (hH _), Nat.add_sub_cancel_left, hX j]
    exact writeBits_range_base base n j
  -- `simp`, not `rw`: the `do`-notation form is not SYNTACTICALLY a `flatMap`, so `rw` cannot
  -- match `map_flatMap_singleton` against it, though `simp` normalises it first.
  simp [hbr, List.smul_sum, FormalRV.QParam.Ex1.uniformBand, finset_range_sum_eq_list,
        map_flatMap_singleton, Function.comp_def]

/-- **THE H-BAND ROW, ONCE.**  `|0⟩_q[b,b+n)` ↦ `Σ x < 2ⁿ . (1/√2ⁿ)·|x⟩_q[b,b+n)` is
    declared by BOTH `primer.prog` and `Shor.prog`, with different binder names and different
    `DefEnv`s.  Proving it per file would be the `composed-columns-were-about-hand-built-circuits`
    mistake in miniature, so it is proved here over an arbitrary block and instantiated twice
    (`prove-parametrically-never-instantiate`).

    NOTE WHAT IS **NOT** A HYPOTHESIS: the band expressions are never evaluated at the OUTER `c`.
    `|0⟩_band` writes `false` over an already-all-`false` assignment, so the `assumes` side does not
    care which wires the band names — only the `ensures` side does, and it reads them under the
    `Σ`'s own binder.  An earlier version carried two outer-`c` hypotheses that no step used. -/
theorem specTriple_of_hband
    (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (BE NE : SExpr) (base n : Nat)
    (hbind : b.binders = [])
    (hA : b.assumes = some { ket := .w (.ketConst false (.range .q BE (BE.add NE))) })
    (hE : b.ensures = some { ket := (Ket.sum xv ((SExpr.lit 2).pow NE)
            (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow NE).sqrt)
              (.w (.ketE (.var xv) (.range .q BE (BE.add NE)))))) })
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) BE = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) (BE.add NE) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow NE)) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow NE).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple b de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) := by
  refine specTriple_of_conjugation b de F c dim _
    (FormalRV.QParam.Ex1.bandMat dim base n)
    (FormalRV.QParam.Ex1.c_eval_hBandCom dim base n) _ _ hA hE rfl ?_
  rw [hbind]
  have hpre : Ket.toVec de F c dim
        (.w (.ketConst false (.range .q BE (BE.add NE))))
      = FormalRV.QParam.Ex1.zeroKet dim := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf]
    exact foldl_setAt_false_eq _ _ (fun _ => rfl)
  show FormalRV.QParam.Ex1.bandMat dim base n * Ket.toVec de F c dim _
      = Ket.toVec de F c dim _
  rw [hpre, toVec_uniform_band de F c dim xv _ _ _ _ base n hbnd hB hH
        (fun j => by
          refine valN_toN ?_
          refine valN_var _ _ _ _ _ ?_
          simp [Ctx.withVar, Ctx.lookupVar]) hS]
  exact FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim base n hfit

/-! ### §14d′ The H-band row at a strided band

**`specTriple_of_hband` IS THE CONTIGUOUS CASE AND `Gidney2025.prog` HAS NONE OF THOSE.**
That lane lays every register out at stride three (`q[accBase+1, accBase + 3*maskBits + 1 : 3)`),
so its `scatterBand` is a band of Hadamards on `accBase + 3*b + 1` — a family the `base + i` rail
cannot name.  `QParam.Ex1_HBandWires` generalises the band's linear algebra to an arbitrary
DISTINCT-wire family, and `Ex1_ParallelH` §4a now derives the contiguous case FROM it, so there is
still one rail rather than two.  These three lemmas are the corpus-side half. -/

/-- the strided twin of `writeBits_range_base`.  `0 < st` is what makes the family injective —
at `st = 0` every cell is the same wire and the band collapses. -/
theorem writeBits_stride_base (a st n v : Nat) (hst : 0 < st) :
    writeBits (strideWires a st n) v (fun _ => false)
      = FormalRV.QParam.Ex1W.bandAssignW (fun i => a + st * i) n v := by
  have hinj : ∀ p q, p < n → q < n →
      (fun i => a + st * i) p = (fun i => a + st * i) q → p = q := by
    intro p q _ _ h
    exact Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel h)
  funext j
  by_cases h : ∃ i, i < n ∧ j = a + st * i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [writeBits_stride_at a st v hst n _ i hi,
      FormalRV.QParam.Ex1W.bandAssignW_at (fun i => a + st * i) v n i hi hinj]
  · push_neg at h
    rw [writeBits_stride_off a st v n _ j (fun i hi he => h i hi he),
      FormalRV.QParam.Ex1W.bandAssignW_off (fun i => a + st * i) v n j
        (fun i hi he => h i hi he)]

set_option maxHeartbeats 1000000 in
/-- **THE PARSED UNIFORM SUPERPOSITION OVER A STRIDED BAND *IS* `Ex1W.uniformBandW`.** -/
theorem toVec_uniform_band_stride (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (NE LO HI ST SE : SExpr) (a st n : Nat) (hst : 0 < st)
    (hN : toN (SExpr.evalF de F c NE) = 2 ^ n)
    (hLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) LO = (a : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) HI = ((a + st * n : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) ST = (st : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var xv)) = j)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) SE
            = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    Ket.toVec de F c dim
        (.sum xv NE (.smul SE (.w (.ketE (.var xv) (.strided .q LO HI ST)))))
      = FormalRV.QParam.Ex1W.uniformBandW dim (fun i => a + st * i) n := by
  rw [toVec_sum, hN]
  have hwires : ∀ z : ℂ, Band.wires de F (c.withVar xv z) (Band.strided Space.q LO HI ST)
      = strideWires a st n := by
    intro z
    rw [wires_strided_q de F _ LO HI ST a (a + st * n) st (hLo z) (hHi z) (hSt z) hst,
      show a + st * n - a + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hbr : ∀ j : Nat,
      Ket.toVec de F (c.withVar xv (j : ℂ)) dim
          (.smul SE (.w (.ketE (.var xv) (.strided .q LO HI ST))))
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
          • f_to_vec dim (FormalRV.QParam.Ex1W.bandAssignW (fun i => a + st * i) n j) := by
    intro j
    rw [toVec_smul, hS, toVec_of_isBasis _ _ _ _ _ rfl]
    congr 2
    simp only [basisOf, hwires, hX j]
    exact writeBits_stride_base a st n j hst
  simp [hbr, List.smul_sum, FormalRV.QParam.Ex1W.uniformBandW, finset_range_sum_eq_list,
        map_flatMap_singleton, Function.comp_def]

set_option maxHeartbeats 1000000 in
/-- **THE H-BAND ROW, AT A STRIDED BAND.**  `|0⟩_band` ↦ `Σ x < 2ⁿ . (1/√2ⁿ)·|x⟩_band`,
where the band names `a, a+st, …, a+st(n-1)`.

`hfit` IS PER-WIRE, not `a + st*n ≤ dim`.  A strided band's TOP is `a + st*(n-1)`, and the
block's own `requires` states it that way (`∀ k < maskBits . accBase + 3*k + 1 < dim`) — reading it
as an interval bound would be a stronger hypothesis than the artifact gives. -/
theorem specTriple_of_hband_stride
    (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (NE LO HI ST SE : SExpr) (a st n : Nat) (hst : 0 < st)
    (hbind : b.binders = [])
    (hA : b.assumes = some { ket := .w (.ketConst false (.strided .q LO HI ST)) })
    (hE : b.ensures = some { ket := (Ket.sum xv NE
            (.smul SE (.w (.ketE (.var xv) (.strided .q LO HI ST))))) })
    (hfit : ∀ i, i < n → a + st * i < dim)
    (hLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) LO = (a : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) HI = ((a + st * n : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) ST = (st : ℂ))
    (hN : toN (SExpr.evalF de F c NE) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) SE
            = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple b de F c dim
      (FormalRV.QParam.Ex1W.hBandComW dim (fun i => a + st * i) n) := by
  have hinj : ∀ p q, p < n → q < n →
      (fun i => a + st * i) p = (fun i => a + st * i) q → p = q := by
    intro p q _ _ h
    exact Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel h)
  refine specTriple_of_conjugation b de F c dim _
    (FormalRV.QParam.Ex1W.bandMatW dim (fun i => a + st * i) n)
    (FormalRV.QParam.Ex1W.c_eval_hBandComW dim (fun i => a + st * i) n) _ _ hA hE rfl ?_
  rw [hbind]
  have hpre : Ket.toVec de F c dim (.w (.ketConst false (.strided .q LO HI ST)))
      = f_to_vec dim (fun _ => false) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf]
    exact foldl_setAt_false_eq _ _ (fun _ => rfl)
  show FormalRV.QParam.Ex1W.bandMatW dim (fun i => a + st * i) n * Ket.toVec de F c dim _
      = Ket.toVec de F c dim _
  rw [hpre, toVec_uniform_band_stride de F c dim xv NE LO HI ST SE a st n hst hN hLo hHi hSt
        (fun j => by
          refine valN_toN ?_
          refine valN_var _ _ _ _ _ ?_
          simp [Ctx.withVar, Ctx.lookupVar]) hS]
  exact FormalRV.QParam.Ex1W.bandMatW_on_zeros_norm dim (fun i => a + st * i) n hfit hinj

/-- the `Com` fold `toBaseCom_unrollAsc` produces IS `hBandComW`. -/
theorem hBandComW_eq_foldl (dim : Nat) (wire : Nat → Nat) :
    ∀ n, FormalRV.QParam.Ex1W.hBandComW dim wire n
      = (List.range n).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (wire k)))) Com.cskip := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rfl

/-- **AN ASCENDING `Circ` LOOP OF `H`s LOWERS TO `hBandComW`**, at an ARBITRARY wire family
— the cell's own lowering is the only thing that names the family. -/
theorem toBaseCom_unrollAsc_HW {dim : Nat} (venv : List (String × Nat))
    (wire : Nat → Nat) (cell : Nat → Circ)
    (hcell : ∀ k, (cell k).toBaseCom [] dim venv 0 = some (Com.embedU (BaseUCom.H (wire k)))) :
    ∀ n, (FormalRV.QParam.unrollAsc cell n).toBaseCom [] dim venv 0
        = some (FormalRV.QParam.Ex1W.hBandComW dim wire n) := by
  intro n
  rw [toBaseCom_unrollAsc [] dim venv 0 cell _ hcell n, hBandComW_eq_foldl]

/-! ### §14e `H` is an involution

`primer`'s `hLayerCollapsed` applies `H` to ONE wire `n` times; the parity collapse of that loop,
`c_eval_hRepeat`, is in `Basis/AscProductBasis.lean` beside the ascending product it folds. -/

/-- `H` on a wire in range IS an involution. -/
theorem uc_eval_H_involutive (dim q : Nat) (hq : q < dim) :
    uc_eval (BaseUCom.H q : BaseUCom dim) * uc_eval (BaseUCom.H q : BaseUCom dim) = 1 := by
  rw [uc_eval_H_eq, pad_u_mul_pad_u, hMatrix_mul_hMatrix, pad_u_id hq]

/-- **ANTI-VACUITY.**  `cnotCascade_minusAt`'s bounded hypothesis is inhabited AND the sign is
    really `-1` somewhere — a witness at parity `false` would be met by the identity and would not
    exercise the cascade at all.  At `a = 1`, `g 0 = true`, one trip: parity is `true`. -/
theorem cnotCascade_minusAt_is_satisfiable :
    maskParity 1 (fun k => decide (k = 0)) 1 = true := by
  simp [maskParity]

end FormalRV.QParamSpec.BasisRail
