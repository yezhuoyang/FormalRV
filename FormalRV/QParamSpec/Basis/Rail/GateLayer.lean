import FormalRV.QParamSpec.Basis.Rail.BandsAndLoops

/-!
# The `Gate` layer on the corpus rail

The reuse of the `Gate`-level arithmetic correctness through `gateCom` (`c_eval_gateCom`); the
loop trees `headGate`, `downGate` and `ascGate` with their lowerings, the proof that the two
nestings compute the same function (`applyNat_ascGate_eq_headGate`), cancellation, peeling and
well-typedness; the transplant driver `specTriple_of_gate_transplant`; the locality of a `Gate`
(`gWithin`, `applyNat_frame_out`); and the value-band stabilisation driver
`specTriple_of_ketE_stabilises`.
-/

namespace FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §12 The `Gate` layer, on the corpus rail — reuse, do not re-prove

**`FormalRV/Arithmetic/` ALREADY CONTAINS THE SEMANTIC CORRECTNESS OF VANILLA SHOR'S
ARITHMETIC** — the previous design's `Gate` IR, with `Cuccaro/`, `RippleCarryAdder/`,
`ModularAdder/`, `ModMult/`, `ModExp/` and their headline theorems (`cuccaro_adder_correct`,
`cuccaro_adder_correct_full`, `gidney_adder_forward_with_propagation_applyNat`, …).  Those are the
SAME circuits `Shor.prog` and `MeasAdder.prog` describe: `cuccaro_MAJ a b c` is
`CX c b ; CX c a ; CCX a b c`, which is the corpus's `MAJ` gadget verbatim, and
`cuccaro_n_bit_adder_full` is `majChain ⨾ umaChainRev`, which is the corpus's `adder`.
Re-deriving any of it here would be the largest second rail in the tree
(`search-for-the-parametric-calculus-before-hand-rolling`).

AND THE JOIN IS ONE INDUCTION, because the two layers already agree on the BASIS ACTION:
`Gate.applyNat`'s arms are LITERALLY §2's conclusions —
`Gate.applyNat (CX c t) f = update f t (xor (f t) (f c))` is `c_eval_cx_basis`'s right-hand side.
So the `Gate` tree's `Com` lowering relabels by `Gate.applyNat`, and every theorem in
`FormalRV/Arithmetic/` about `Gate.applyNat` becomes a statement about `c_eval`.

WHAT THIS DOES **NOT** DO.  It does not connect a `.prog` gadget to a `Gate` tree — that is the
row's job, and for a loop gadget it is an induction relating `unrollHead`/`unrollDown`'s lowering
to `cuccaro_maj_chain`/`cuccaro_uma_chain_reverse`'s recursion.  This section removes the
SEMANTICS from that job and leaves only the SHAPE. -/

/-- the `Com` chain a `Gate` tree lowers to — the shape `Circ.toBaseCom` produces for a `.seq`
    chain of gate leaves. -/
noncomputable def gateCom (dim : Nat) : Gate → BaseCom dim
  | .I         => Com.cskip
  | .X q       => Com.embedU (BaseUCom.X q)
  | .CX c t    => Com.embedU (BaseUCom.CNOT c t)
  | .CCX a b c => Com.embedU (BaseUCom.CCX a b c)
  | .seq g h   => Com.useq (gateCom dim g) (gateCom dim h)

/-- **A `Gate` TREE IS A CONJUGATION BY ITS OWN UNITARY.**  `c_eval_gateCom` below says
what the tree does to a BASIS state; this says what it does to an ARBITRARY one, and that is what a
row over a SUPERPOSITION needs — `specTriple_of_conjugation` wants a matrix, not a basis action.

`Gate.I` IS WHERE `0 < dim` ENTERS (it is `Gate.WellTyped`'s whole content there): `gateCom` maps
it to `Com.cskip` whose `c_eval` is the identity, while `Gate.toUCom` maps it to `BaseUCom.ID 0`
whose matrix is `pad_u dim 0 σi` — the identity only when the register is non-empty.  That is
`Ex1_ParallelH`'s recorded defect D5, met again from the other side. -/
theorem c_eval_gateCom_conj {dim : Nat} : ∀ (g : Gate), Gate.WellTyped dim g →
    ∀ (ρ : DensityMat dim),
      c_eval (gateCom dim g) ρ
        = uc_eval (Gate.toUCom dim g) * ρ * (uc_eval (Gate.toUCom dim g))ᴴ := by
  intro g
  induction g with
  | I =>
      intro hwt ρ
      show ρ = _
      rw [show Gate.toUCom dim Gate.I = (BaseUCom.ID 0 : BaseUCom dim) from rfl,
        uc_eval_ID_eq_one hwt, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | X q => intro _ ρ; exact c_eval_embedU _ ρ
  | CX a b => intro _ ρ; exact c_eval_embedU _ ρ
  | CCX a b c => intro _ ρ; exact c_eval_embedU _ ρ
  | seq g1 g2 ih1 ih2 =>
      intro hwt ρ
      obtain ⟨h1, h2⟩ := hwt
      show c_eval (gateCom dim g2) (c_eval (gateCom dim g1) ρ) = _
      rw [ih1 h1 ρ, ih2 h2 _]
      show _ = uc_eval (Gate.toUCom dim g2) * uc_eval (Gate.toUCom dim g1) * ρ *
        (uc_eval (Gate.toUCom dim g2) * uc_eval (Gate.toUCom dim g1)).conjTranspose
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- **A WELL-TYPED `Gate` TREE RELABELS BY `Gate.applyNat`.**  One induction, four leaves,
    each of which is one of §2's corollaries applied verbatim.  This is the whole bridge from the
    `FormalRV/Arithmetic/` correctness layer onto `c_eval`. -/
theorem c_eval_gateCom {dim : Nat} : ∀ (g : Gate), Gate.WellTyped dim g → ∀ (f : BasisFn),
    c_eval (gateCom dim g) (pureOf dim f) = pureOf dim (Gate.applyNat g f) := by
  intro g
  induction g with
  | I => intro _ f; rfl
  | X q => intro h f; exact c_eval_x_basis dim q h f
  | CX c t =>
      intro h f
      obtain ⟨hc, ht, hct⟩ := h
      exact c_eval_cx_basis dim c t hc ht hct f
  | CCX a b c =>
      intro h f
      obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
      exact c_eval_ccx_basis dim a b c ha hb hc hab hac hbc f
  | seq g1 g2 ih1 ih2 =>
      intro h f
      obtain ⟨h1, h2⟩ := h
      show c_eval (gateCom dim g2) (c_eval (gateCom dim g1) (pureOf dim f)) = _
      rw [ih1 h1 f, ih2 h2 (Gate.applyNat g1 f)]
      rfl

/-! ### §12b The head-first loop, as a `Gate` tree — the shape half of the reuse

§12 removed the SEMANTICS from a reused row; this removes the SHAPE for the head-first loop,
which is the one `FormalRV/Arithmetic/`'s chains are written in.  The two recursions already line
up: `unrollHead_succ` peels the FRONT with a SHIFTED body, and `cuccaro_maj_chain (n+1) q` is
`MAJ q ⨾ cuccaro_maj_chain n (q+2)` — the same peel, with the shift realised as `q ↦ q+2`.

This is the HEAD-first analogue of §10's `toBaseCom_unrollAsc`, and it is a genuinely different
induction: `unrollAsc` appends at the END (seed-independent), `unrollHead` prepends and shifts, so
the trip function must be generalised in the induction. -/

/-- the `Gate` tree a HEAD-FIRST loop builds. -/
def headGate (gt : Nat → Gate) : Nat → Gate
  | 0     => Gate.I
  | n + 1 => Gate.seq (gt 0) (headGate (fun k => gt (k + 1)) n)

/-- **A HEAD-FIRST `Circ` LOOP LOWERS TO THE MATCHING `Gate` TREE.**  With §12 this is a
    reused chain's whole obligation: give the CELL's `Gate`, get the loop's. -/
theorem toBaseCom_unrollHead_gate {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∀ (n : Nat) (g : Nat → Circ) (gt : Nat → Gate),
      (∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (gt k))) →
      (FormalRV.QParam.unrollHead g n).toBaseCom aenv dim env off
        = some (gateCom dim (headGate gt n)) := by
  intro n
  induction n with
  | zero => intro g gt _; rfl
  | succ m ih =>
      intro g gt hg
      rw [FormalRV.QParam.unrollHead_succ]
      show (match (g 0).toBaseCom aenv dim env off,
                  (FormalRV.QParam.unrollHead (fun k => g (k+1)) m).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [hg 0, ih (fun k => g (k+1)) (fun k => gt (k+1)) (fun k => hg (k+1))]
      rfl

/-- the `Gate` tree a DESCENDING loop builds, from an explicit seed — `downFrom`'s shape. -/
def downGate (gt : Nat → Gate) : Gate → Nat → Gate
  | seed, 0     => seed
  | seed, n + 1 => downGate gt (Gate.seq seed (gt n)) n

/-- a DESCENDING `Circ` loop lowers to the matching `Gate` tree.
    A THIRD distinct induction: `downFrom_succ` changes the SEED, not the tail, so the seed must
    be generalised — `Elab.lean` says outright that the descending shape has no seed-independent
    peel rule. -/
theorem toBaseCom_downFrom_gate {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (gt k))) :
    ∀ (n : Nat) (seedC : Circ) (seedG : Gate),
      seedC.toBaseCom aenv dim env off = some (gateCom dim seedG) →
      (FormalRV.QParam.downFrom g seedC n).toBaseCom aenv dim env off
        = some (gateCom dim (downGate gt seedG n)) := by
  intro n
  induction n with
  | zero => intro seedC seedG hs; exact hs
  | succ m ih =>
      intro seedC seedG hs
      rw [FormalRV.QParam.downFrom_succ]
      refine ih (seedC ⨾ g m) (Gate.seq seedG (gt m)) ?_
      show (match seedC.toBaseCom aenv dim env off, (g m).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [hs, hg m]
      rfl

/-- the descending tree ALSO peels its LOWEST index at the OUTSIDE — which is the end
    `cuccaro_uma_chain_reverse` peels.  Generalise the seed; the two ends are different. -/
theorem downGate_succ_outer (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate),
      downGate gt seed (n+1) = Gate.seq (downGate (fun k => gt (k+1)) seed n) (gt 0) := by
  intro n
  induction n with
  | zero => intro seed; rfl
  | succ m ih => intro seed; exact ih (Gate.seq seed (gt (m+1)))

/-! ### §12b′ The ascending arm — the shape §12b was missing, and it is the common one

**§12b SHIPPED `headGate` AND `downGate` AND NO ASCENDING ANALOGUE**, although `unrollAsc` (§10)
is by far the most frequent loop shape in the corpus.  The consequence was three hand-written
copies of one induction, each re-proving that a `foldl` of `Com.useq`s is a `gateCom` of a
left-nested `Gate.seq`:

  * `CorpusShor.pcFold_eq_gateCom`      — `prepConst`'s `X`-wall
  * `CorpusShor.prefixFold_eq_gateCom`  — `modmult_prefix_gate`
  * `CorpusArithGidney.fcFold_eq_gateCom` — `gidney_final_cx_cascade`

They differ only in which `Nat → Gate` they name.  This is the one lemma; each of the three is an
instance of it plus a `rfl`-shaped identification of the family.

`ascGate` is the SAME recursion the corpus's ascending families already use —
`| 0 => I | n+1 => seq (acc n) (cell n)`.  A family written that way lowers by `rfl` at the step.
A family written with a SPECIAL CASE at `1` (as `RippleCarryAdderDef.lean`'s three cascades are)
does **not**: it differs from `ascGate` by exactly one leading `Gate.I`, and since
`gateCom dim Gate.I = Com.cskip` while `Com.useq Com.cskip x` is not `x` as a TERM, such a family
cannot be pinned by a `gateCom` equality at all.  It needs an `applyNat`-level bridge, where the
`I` vanishes.  That is a property of the definition, not of this rule. -/

/-- the `Gate` tree an ASCENDING loop builds — left-nested, seeded at `I`. -/
def ascGate (gt : Nat → Gate) : Nat → Gate
  | 0     => Gate.I
  | n + 1 => Gate.seq (ascGate gt n) (gt n)

/-- **AN ASCENDING `Circ` LOOP LOWERS TO THE MATCHING `Gate` TREE** — the third and last of
    §12b's three inductions, and the one its consumers had been open-coding. -/
theorem toBaseCom_unrollAsc_gate {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (gt k))) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some (gateCom dim (ascGate gt n)) := by
  intro n
  rw [toBaseCom_unrollAsc aenv dim env off g (fun k => gateCom dim (gt k)) hg n]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

/-- **A LOOP IS ITS `p`-TH TRIP, WHEN EVERY OTHER TRIP IS THE IDENTITY ON WHAT IT SEES.**

THE HYPOTHESES ARE ABOUT ONE STATE, NOT ABOUT LOCALITY.  A frame lemma (“cell `q` writes only
its own block”) would be the obvious route and is much more work; this asks only that cells other
than `p` fix the TWO states the loop ever presents them — the input, and the input after trip `p`.
That is exactly what a runway row can supply, because its writer names ONE piece and `basisOf`
pads every other piece with `|0⟩`, on which the gadget is the identity. -/
theorem ascGate_only_trip (gt : Nat → Gate) (p : Nat) (f : BasisFn) :
    ∀ m, (∀ q, q < m → q ≠ p → Gate.applyNat (gt q) f = f) →
      (∀ q, q < m → q ≠ p →
        Gate.applyNat (gt q) (Gate.applyNat (gt p) f) = Gate.applyNat (gt p) f) →
      Gate.applyNat (ascGate gt m) f = if p < m then Gate.applyNat (gt p) f else f := by
  intro m
  induction m with
  | zero => intro _ _; rw [ite_eq_right (by omega)]; rfl
  | succ M ih =>
      intro hidf hidg
      show Gate.applyNat (gt M) (Gate.applyNat (ascGate gt M) f) = _
      rw [ih (fun q hq => hidf q (by omega)) (fun q hq => hidg q (by omega))]
      by_cases hpM : p < M
      · rw [ite_eq_left hpM, ite_eq_left (by omega), hidg M (by omega) (by omega)]
      · by_cases hpe : p = M
        · subst hpe; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right hpM, ite_eq_right (by omega), hidf M (by omega) (by omega)]

/-- ANTI-VACUITY: the hypotheses are INHABITED and the conclusion is NOT the identity — three
    trips, only trip 1 does anything, and it flips wire 0. -/
theorem ascGate_only_trip_is_satisfiable :
    Gate.applyNat (ascGate (fun q => if q = 1 then Gate.X 0 else Gate.I) 3)
      (fun _ => false) 0 = true := by
  rw [ascGate_only_trip (fun q => if q = 1 then Gate.X 0 else Gate.I) 1 (fun _ => false) 3
      (fun q _ hq => by simp only [ite_eq_right hq]; rfl)
      (fun q _ hq => by simp only [ite_eq_right hq]; rfl), ite_eq_left (by omega)]
  simp only [ite_eq_left rfl]
  rfl

/-- ANTI-VACUITY for §12b′: the ascending tree is INHABITED and the rule computes — two `X`
    cells really do fold to `I ⨾ X ⨾ X`. -/
theorem toBaseCom_unrollAsc_gate_is_satisfiable (dim : Nat) :
    ascGate (fun _ => Gate.X 0) 2 = Gate.seq (Gate.seq Gate.I (Gate.X 0)) (Gate.X 0) := rfl

/-! ### §12b‴ The ascending-family meta-rule — *"a legacy `| 0 => I | k+1 => seq (aux k)
(cell k)` recursion is `ascGate cell`"*, proved once

The instances (`prepareConstRead_eq_ascGate`, `prepareMaskedConstRead_eq_ascGate`,
`sqir_prepareMaskedConstRead_eq_ascGate`, `gidney_final_cx_eq_ascGate`, and those for the
multiplier and the three swap families) would each be the same four lines:

    intro n; induction n with
    | zero => rfl
    | succ m ih => show Gate.seq (legacy m) _ = Gate.seq (ascGate _ m) _
                   rw [ih]
                   <cell tidy>

The induction never varies.  Only the `<cell tidy>` does, and that is a fact about one cell, not
about the fold — so it is a hypothesis, stated once and read once.

Both hypotheses are `rfl` for every legacy recursion of this shape, because that shape is
`ascGate`'s.  So the typical instance is a one-liner, and a family whose cell is spelled
differently (`cond`/`bif` against `if … = true`, `read_idx k` against `3*k`) pays for the
difference once, at `hs`, instead of inside an induction. -/
/-! ### §12b⁗ The two nestings compute the same function — `ascGate` ⇄ `headGate`

**§12b SHIPPED BOTH NESTINGS AND NO BRIDGE BETWEEN THEM, AND THAT IS A REAL OBSTRUCTION, NOT
AN AESTHETIC ONE.**  `Gate.seq` is a CONSTRUCTOR, so `((I;g₀);g₁);g₂` and `g₀;(g₁;(g₂;I))` are
DIFFERENT TERMS — the exact defect `corpus-gates-are-not-term-equal-to-arithmetic-legacy` records,
where five factors in the same order but a different nesting broke a whole chain.

WHO NEEDS IT.  A `.prog` loop written `for lo ≤ k < hi` elaborates to `unrollAsc`, i.e. `ascGate`
(LEFT-nested).  Several legacy chains are RIGHT-nested — `cuccaro_maj_chain (n+1) q = MAJ q ⨾
cuccaro_maj_chain n (q+2)` is `headGate`'s shape.  `Shor.prog` dodged this by writing its
`majChain` with `forRangeH`; `CainXu2026.prog`'s `relocMajChain` and `GE2021.prog`'s do NOT —
they are plain ascending `for` loops over the SAME legacy chain.  Without this bridge every such
transplant is blocked on a re-association that cannot be `rfl`.

AND THE BRIDGE IS AT THE **`BasisFn`** LEVEL, WHERE IT IS FREE: `Gate.applyNat (seq a b) f` is
`applyNat b (applyNat a f)`, and function composition IS associative even though `Gate.seq` is not.
So the two trees are unequal as TERMS and equal as ACTIONS — which is all §4's driver ever asks
for.  Do NOT look for a `Gate`-level equality; there is none, and chasing one is the trap. -/

/-- a HEAD-first chain also peels its LAST cell — semantically.  The induction must
    generalise BOTH the cell family and the state: the recursive call is at `gt ∘ succ`, not `gt`. -/
theorem applyNat_headGate_succ (gt : Nat → Gate) :
    ∀ (n : Nat) (f : BasisFn),
      Gate.applyNat (headGate gt (n+1)) f
        = Gate.applyNat (gt n) (Gate.applyNat (headGate gt n) f) := by
  intro n
  induction n generalizing gt with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      show Gate.applyNat (headGate (fun k => gt (k+1)) (m+1)) (Gate.applyNat (gt 0) f) = _
      rw [ih (fun k => gt (k+1)) (Gate.applyNat (gt 0) f)]
      rfl

/-- `ascGate`'s two computation rules at `Gate.applyNat`, which every fold over it opens
with. -/
theorem applyNat_ascGate_zero (gt : Nat → Gate) (f : BasisFn) :
    FormalRV.Arithmetic.Gate.applyNat (ascGate gt 0) f = f := rfl

theorem applyNat_ascGate_succ (gt : Nat → Gate) (m : Nat) (f : BasisFn) :
    FormalRV.Arithmetic.Gate.applyNat (ascGate gt (m + 1)) f
      = FormalRV.Arithmetic.Gate.applyNat (gt m)
          (FormalRV.Arithmetic.Gate.applyNat (ascGate gt m) f) := rfl

/-- **THE BRIDGE.**  The ascending and head-first trees over the same cells are the same
    BASIS ACTION.  This is what lets a plain `for` loop in a `.prog` reuse a right-nested legacy
    chain's correctness theorem. -/
theorem applyNat_ascGate_eq_headGate (gt : Nat → Gate) :
    ∀ (n : Nat) (f : BasisFn),
      Gate.applyNat (ascGate gt n) f = Gate.applyNat (headGate gt n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      show Gate.applyNat (gt m) (Gate.applyNat (ascGate gt m) f) = _
      rw [ih f, ← applyNat_headGate_succ gt m f]

/-- ANTI-VACUITY, and it is the check that matters: the two trees really ARE different TERMS,
    so the theorem above is not a restatement of `rfl`.  At two cells on distinct wires the
    nestings differ syntactically while their actions agree. -/
theorem ascGate_ne_headGate_as_terms :
    ascGate (fun k => Gate.X k) 2 ≠ headGate (fun k => Gate.X k) 2 := by decide

theorem applyNat_ascGate_eq_headGate_is_satisfiable (f : BasisFn) :
    Gate.applyNat (ascGate (fun k => Gate.X k) 2) f
      = Gate.applyNat (headGate (fun k => Gate.X k) 2) f :=
  applyNat_ascGate_eq_headGate _ 2 f

theorem ascGate_of_recursion {gt aux : Nat → Gate}
    (h0 : aux 0 = Gate.I) (hs : ∀ k, aux (k + 1) = Gate.seq (aux k) (gt k)) :
    ∀ n, aux n = ascGate gt n := by
  intro n
  induction n with
  | zero => exact h0
  | succ m ih =>
      rw [hs m, ih]
      -- The trailing `rfl` is needed: `rw` finishes with a `rfl` at reducible transparency, and
      --   `ascGate` is a plain `def`, so `ascGate gt (m+1)` does not unfold to
      --   `Gate.seq (ascGate gt m) (gt m)` for it.  A separate `rfl` runs at default
      --   transparency and closes.
      rfl

/-- ANTI-VACUITY for §12b‴: the meta-rule FIRES on a real recursion of the shape it describes, and
    the result is the tree §12b′ expects — not a fold of `Gate.I`. -/
theorem ascGate_of_recursion_is_satisfiable :
    (fun n => Nat.rec Gate.I (fun k acc => Gate.seq acc (Gate.X k)) n) 2
      = ascGate (fun k => Gate.X k) 2
    ∧ ascGate (fun k => Gate.X k) 2 = Gate.seq (Gate.seq Gate.I (Gate.X 0)) (Gate.X 1) :=
  ⟨ascGate_of_recursion (gt := fun k => Gate.X k) rfl (fun _ => rfl) 2, rfl⟩

/-- the seed comes OUT of a descending tree: running `downGate gt seed n` is running `seed` and
then the seedless tree.  Needed because `downGate`'s own recursion ABSORBS a cell into the seed,
so no statement about `downGate gt Gate.I _` can be peeled without this. -/
theorem applyNat_downGate_seed (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate) (f : BasisFn),
      Gate.applyNat (downGate gt seed n) f
        = Gate.applyNat (downGate gt Gate.I n) (Gate.applyNat seed f) := by
  intro n
  induction n with
  | zero => intro seed f; rfl
  | succ m ih =>
      intro seed f
      show Gate.applyNat (downGate gt (Gate.seq seed (gt m)) m) f = _
      rw [ih (Gate.seq seed (gt m)) f]
      show _ = Gate.applyNat (downGate gt (Gate.seq Gate.I (gt m)) m) (Gate.applyNat seed f)
      rw [ih (Gate.seq Gate.I (gt m)) (Gate.applyNat seed f)]
      rfl

/-- **COMPUTE THEN UNCOMPUTE.**  An ASCENDING run of a family followed by the DESCENDING
run of the SAME family is the identity, provided each cell is an involution.

THIS IS THE SHAPE OF EVERY ANCILLA RESTORATION IN THE CORPUS — `qclaPRounds` /
`qclaPRoundsInv`, `qclaCompute` / `qclaComputeInv`, `powerProduct` / `powerProductRelease`.  It is
NOT the statement that the two trees are inverse GATES: it is about `applyNat`, where an
involution's two applications cancel and `Gate.I` disappears.  A `gateCom`-level equality would be
false, because the two trees are different TERMS.

The cells' involutivity is a HYPOTHESIS, not a consequence: a `ccxLevel` is an involution only
when its controls are off its own target band, which is a layout fact its caller must supply. -/
theorem downGate_ascGate_cancel (L : Nat → Gate)
    (hinv : ∀ (k : Nat) (f : BasisFn), Gate.applyNat (L k) (Gate.applyNat (L k) f) = f) :
    ∀ (m : Nat) (f : BasisFn),
      Gate.applyNat (downGate L Gate.I m) (Gate.applyNat (ascGate L m) f) = f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      rw [applyNat_ascGate_succ]
      show Gate.applyNat (downGate L (Gate.seq Gate.I (L M)) M) _ = _
      rw [applyNat_downGate_seed L M (Gate.seq Gate.I (L M))]
      show Gate.applyNat (downGate L Gate.I M)
          (Gate.applyNat (L M) (Gate.applyNat (L M) (Gate.applyNat (ascGate L M) f))) = _
      rw [hinv M, ih f]

/-- ANTI-VACUITY, AND IT CHECKS THE THING THAT COULD BE WRONG: the two trees are DIFFERENT
    TERMS, so the cancellation is not a restatement of `rfl`. -/
theorem downGate_ascGate_cancel_is_not_rfl :
    downGate (fun k => Gate.X k) Gate.I 2 ≠ ascGate (fun k => Gate.X k) 2 := by decide

/-- **A FRAME CARRIES THROUGH A DESCENDING TREE.**  If every cell preserves a relation
between two states, so does the whole tree.

**THIS IS THE LEMMA A COMPUTE/UNCOMPUTE PAIR NEEDS AND `downGate_ascGate_cancel` DOES NOT
SUPPLY.**  That one restores the ancilla from the state the FORWARD pass left.  In a real gadget
something else runs in between — `qclaCarry`'s G and C rounds — and the uncompute's input only
AGREES with that state on the bands it reads, without being equal to it.  Turning agreement-before
into agreement-after is exactly this induction, and nothing weaker will do.

`P` is arbitrary: the caller supplies "these two states agree on the wires this tree reads and
writes", which is a statement about ITS layout and not about `Gate`. -/
theorem downGate_frame {P : BasisFn → BasisFn → Prop} (L : Nat → Gate)
    (hL : ∀ (k : Nat) (f g : BasisFn), P f g →
      P (Gate.applyNat (L k) f) (Gate.applyNat (L k) g)) :
    ∀ (m : Nat) (seed : Gate),
      (∀ f g : BasisFn, P f g → P (Gate.applyNat seed f) (Gate.applyNat seed g)) →
      ∀ f g : BasisFn, P f g →
        P (Gate.applyNat (downGate L seed m) f) (Gate.applyNat (downGate L seed m) g) := by
  intro m
  induction m with
  | zero => intro seed hs f g h; exact hs f g h
  | succ M ih =>
      intro seed hs f g h
      show P (Gate.applyNat (downGate L (Gate.seq seed (L M)) M) f) _
      exact ih (Gate.seq seed (L M)) (fun a b hab => hL M _ _ (hs a b hab)) f g h

/-- ANTI-VACUITY: the frame rule fires on a real tree and a real relation — two states that agree
    at wire `0` still agree there after two `X`s on wire `1`. -/
theorem downGate_frame_is_satisfiable (f g : BasisFn) (h : f 0 = g 0) :
    Gate.applyNat (downGate (fun _ => Gate.X 1) Gate.I 2) f 0
      = Gate.applyNat (downGate (fun _ => Gate.X 1) Gate.I 2) g 0 :=
  downGate_frame (P := fun a b => a 0 = b 0) (fun _ => Gate.X 1)
    (fun _ a b hab => by
      show update a 1 _ 0 = update b 1 _ 0
      rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
      exact hab)
    2 Gate.I (fun _ _ hab => hab) f g h

/-- **A DESCENDING TREE LEAVES ALONE WHAT EVERY CELL LEAVES ALONE.**  The `_off` companion
of `downGate_frame`, and the same seed-generalising induction. -/
theorem downGate_off (L : Nat → Gate) (w : Nat)
    (hL : ∀ (k : Nat) (f : BasisFn), Gate.applyNat (L k) f w = f w) :
    ∀ (m : Nat) (seed : Gate), (∀ f : BasisFn, Gate.applyNat seed f w = f w) →
      ∀ f : BasisFn, Gate.applyNat (downGate L seed m) f w = f w := by
  intro m
  induction m with
  | zero => intro seed hs f; exact hs f
  | succ M ih =>
      intro seed hs f
      show Gate.applyNat (downGate L (Gate.seq seed (L M)) M) f w = f w
      exact ih (Gate.seq seed (L M)) (fun a => by
        show Gate.applyNat (L M) (Gate.applyNat seed a) w = a w
        rw [hL M, hs a]) f

/-- **UNCOMPUTE THEN COMPUTE** — the other direction of `downGate_ascGate_cancel`.

IT IS A SEPARATE INDUCTION, not a corollary.  `downGate`'s recursion absorbs a cell into the
SEED and `ascGate`'s appends one to the TAIL, so the two orders peel at opposite ends and neither
statement follows from the other by symmetry.  `CainXu2026.prog`'s `qclaCarryInv` needs
exactly this arm: it runs `P ; C⁻¹ ; G⁻¹ ; P⁻¹` after `qclaCarry`'s `P ; G ; C ; P⁻¹`, so the
middle join is a DESCENDING pass followed by the matching ASCENDING one. -/
theorem ascGate_downGate_cancel (L : Nat → Gate)
    (hinv : ∀ (k : Nat) (f : BasisFn), Gate.applyNat (L k) (Gate.applyNat (L k) f) = f) :
    ∀ (m : Nat) (f : BasisFn),
      Gate.applyNat (ascGate L m) (Gate.applyNat (downGate L Gate.I m) f) = f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      have hd : Gate.applyNat (downGate L Gate.I (M + 1)) f
          = Gate.applyNat (downGate L Gate.I M) (Gate.applyNat (L M) f) := by
        show Gate.applyNat (downGate L (Gate.seq Gate.I (L M)) M) f = _
        rw [applyNat_downGate_seed L M (Gate.seq Gate.I (L M))]
        rfl
      rw [hd, applyNat_ascGate_succ, ih (Gate.applyNat (L M) f), hinv M]

/-! ### §12b″ `Gate.WellTyped` for the three loop trees — the fact §12c asks for, and the
one none of the three shapes shipped

§12b gave every loop shape its LOWERING and none of them its `WellTyped`, yet §12c takes
`Gate.WellTyped dim G` as a hypothesis — so every loop-shaped row had to rebuild the same induction
by hand, from the same premise (`each CELL is well typed, and `dim` is positive`).  Three shapes,
three inductions, all mechanical; here once.

The premise is per-CELL and BOUNDED (`∀ k < n`), never `∀ k` — a cell above the trip count is
never built, and demanding it would be an unsatisfiable hypothesis of exactly the kind
`unsatisfiable-hypothesis-passes-every-gate` warns about. -/

theorem ascGate_wellTyped {dim : Nat} (gt : Nat → Gate) (h0 : 0 < dim) :
    ∀ n, (∀ k, k < n → Gate.WellTyped dim (gt k)) → Gate.WellTyped dim (ascGate gt n) := by
  intro n
  induction n with
  | zero => intro _; exact h0
  | succ m ih => intro h; exact ⟨ih (fun k hk => h k (by omega)), h m (by omega)⟩

/-! ### §12b‴ Peeling the last cell off a `downGate`

WHY THIS IS NEEDED.  `downGate` accumulates into a SEED (`downGate gt (seq seed (gt n)) n`),
but the legacy descending chains recurse on the SUFFIX INDEX instead —
`cuccaro_maj_chain_inv (n+1) q = seq (cuccaro_maj_chain_inv n (q+2)) (MAJ_inv q …)`
(`cuccaro_maj_chain_inv` in `FormalRV/Arithmetic/Cuccaro/CuccaroSQIRStyle.lean`).  The two are the same tree and the induction cannot see it: the
legacy's hypothesis is about a SHIFTED CELL MAP, the fold's is about a bigger seed.

This lemma is the join: it re-expresses one `downGate` step as *the shifted map, then cell 0*,
which is exactly the legacy's shape.  Proved by induction on `n` generalising the SEED — with the
seed fixed the step does not go through, because the recursive call changes it. -/
theorem downGate_peel (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate),
      downGate gt seed (n+1) = Gate.seq (downGate (fun k => gt (k+1)) seed n) (gt 0) := by
  intro n
  induction n with
  | zero => intro seed; rfl
  | succ m ih =>
      intro seed
      show downGate gt (Gate.seq seed (gt (m+1))) (m+1) = _
      rw [ih (Gate.seq seed (gt (m+1)))]
      rfl

/-- ANTI-VACUITY: the peel COMPUTES on a real three-cell tree, and the two sides are the SAME
    tree written two ways — not two names for `Gate.I`. -/
theorem downGate_peel_is_satisfiable :
    downGate (fun k => Gate.X k) Gate.I 3
      = Gate.seq (downGate (fun k => Gate.X (k+1)) Gate.I 2) (Gate.X 0) :=
  downGate_peel (fun k => Gate.X k) 2 Gate.I

theorem downGate_wellTyped {dim : Nat} (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate), Gate.WellTyped dim seed →
      (∀ k, k < n → Gate.WellTyped dim (gt k)) →
      Gate.WellTyped dim (downGate gt seed n) := by
  intro n
  induction n with
  | zero => intro seed hs _; exact hs
  | succ m ih =>
      intro seed hs h
      exact ih (Gate.seq seed (gt m)) ⟨hs, h m (by omega)⟩ (fun k hk => h k (by omega))

theorem headGate_wellTyped {dim : Nat} (h0 : 0 < dim) :
    ∀ (n : Nat) (gt : Nat → Gate), (∀ k, k < n → Gate.WellTyped dim (gt k)) →
      Gate.WellTyped dim (headGate gt n) := by
  intro n
  induction n with
  | zero => intro _ _; exact h0
  | succ m ih =>
      intro gt h
      exact ⟨h 0 (by omega), ih (fun k => gt (k+1)) (fun k hk => h (k+1) (by omega))⟩

/-- ANTI-VACUITY for §12b″: the premise is INHABITED and the conclusion computes — two real
    `X` cells on two wires really are well typed. -/
theorem ascGate_wellTyped_is_satisfiable :
    Gate.WellTyped 3 (ascGate (fun k => Gate.X k) 2) :=
  ascGate_wellTyped (fun k => Gate.X k) (by omega) 2 (fun k hk => by
    show k < 3; omega)

/-- ANTI-VACUITY for §12: `Gate.WellTyped` is INHABITED at a real tree and the rule computes —
    a `CX 0 1` on two wires relabels exactly as `c_eval_cx_basis` says.
    The load-bearing consumer is `CorpusShor`'s `cuccaro_meets_the_corpus_rail`, where the
    hypothesis is discharged for the whole Cuccaro adder. -/
theorem c_eval_gateCom_is_satisfiable (dim : Nat) (h : 1 < dim) (f : BasisFn) :
    c_eval (gateCom dim (Gate.CX 0 1)) (pureOf dim f)
      = pureOf dim (update f 1 (xor (f 1) (f 0))) :=
  c_eval_gateCom (Gate.CX 0 1) ⟨by omega, h, by omega⟩ f

/-! ### §12c The transplant driver — a reused row owes exactly two facts

§4 removed the MATRIX boilerplate, §9d the BINDER+BAND boilerplate for one shape, §12 the
SEMANTICS of a `Gate`-level reuse.  This packages what is left: give the `Gate`, the two writer
pins, `Gate.WellTyped`, and the ENCODING the old proof is stated over, and the row reduces to

    (A)  basisOf de fuel c' pre (fun _ => false) = enc c'          the ENCODING BRIDGE
    (B)  ∀ p ∈ writerCells de fuel c' post,
           p.1 < dim ∧ Gate.applyNat G (enc c') p.1 = p.2          the OLD THEOREM, per cell

under the block's own binders, and nothing else.  (A) is the only genuinely new work; (B) is the
prior theorem read bitwise.  Validated by refolding `CorpusShor.majChainInv_correct`.

**`enc` IS THE STATE THE GADGET'S CIRCUIT IS APPLIED TO, NOT THE PIPELINE'S INPUT.**  For a
mid-pipeline gadget like `majChainInv` the `assumes` is the MID state, so
`enc = Gate.applyNat cuccaro_maj_chain (cuccaro_input_F …)`.  Getting this wrong is the first thing
that goes wrong, and it type-errors rather than misleading — but the error is large.

Write `enc` as a function of the CONTEXT (the binder values live there), normalise it once with
`have henc : … cc = … := by simp only [valN_toN …]`, and `rw [henc]` **inside each branch**:
`underBinders … []` is only DEFEQ to its body, so a rewrite before the `refine ⟨_,_⟩` finds nothing.

The full recipe, including what "not cheating" means, is
`FormalRV/QParamSpec/QParam/TRANSPLANT.md`. -/

/-- **THE TRANSPLANT DRIVER.**  A row that reuses an already-proved `Gate`-level theorem
    owes exactly TWO facts, and this says so. -/
theorem specTriple_of_gate_transplant
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (G : Gate) (pre post : Writer) (enc : Ctx → BasisFn)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true) (hpost : isBasisWriter post = true)
    (hwt : Gate.WellTyped dim G)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        basisOf de fuel c' pre (fun _ => false) = enc c'
        ∧ ∀ p ∈ writerCells de fuel c' post,
            p.1 < dim ∧ Gate.applyNat G (enc c') p.1 = p.2)) :
    specTriple b de fuel c dim (gateCom dim G) := by
  refine specTriple_of_basis_relabel b de fuel c dim (gateCom dim G) pre post
    (fun c' => Gate.applyNat G (enc c')) hA hE hpre hpost ?_
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' h
  exact ⟨h.2, by rw [h.1]; exact c_eval_gateCom G hwt (enc c')⟩


/-! ### §12d The locality of a `Gate` — what lets a composite row exist

The prior design's theorems are stated at ONE encoding (`cuccaro_input_F q_start false a b`),
which is `false` on every wire outside the block.  A composite gadget's `assumes` is NOT: `condAdd`
carries a `flag` qubit that the block never touches but the state must remember.  `applyNat_congr_lt`
(`Adder/Gidney.lean`) needs agreement on ALL of `[0, dim)`, so it cannot bridge that gap — the two
states differ exactly at `flag`.

What closes it is INTERVAL locality: a gate all of whose indices lie in `[lo, hi)` (a) leaves every
wire outside that window alone, and (b) computes the same thing inside it from any two states that
agree inside it.  Together those give `applyNat_update_out`: **an off-block wire passes straight
through, and its value cannot change what the block computes.**  Every remaining composite row in
the corpus is blocked on exactly this fact. -/

def gWithin (lo hi : Nat) : Gate → Prop
  | .I         => True
  | .X q       => lo ≤ q ∧ q < hi
  | .CX c t    => (lo ≤ c ∧ c < hi) ∧ (lo ≤ t ∧ t < hi)
  | .CCX a b c => (lo ≤ a ∧ a < hi) ∧ (lo ≤ b ∧ b < hi) ∧ (lo ≤ c ∧ c < hi)
  | .seq g h   => gWithin lo hi g ∧ gWithin lo hi h

theorem gWithin_mono {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    ∀ g : Gate, gWithin lo hi g → gWithin lo' hi' g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; obtain ⟨u1, u2⟩ := h; exact ⟨by omega, by omega⟩
  | CX c t =>
      intro h; obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | CCX a b c =>
      intro h; obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩⟩ := h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

theorem applyNat_frame_out (lo hi : Nat) : ∀ g : Gate, gWithin lo hi g →
    ∀ (f : Nat → Bool) (q : Nat), (q < lo ∨ hi ≤ q) → Gate.applyNat g f q = f q := by
  intro g
  induction g with
  | I => intro _ f q _; rfl
  | X p =>
      intro hw f q hq
      obtain ⟨u1, u2⟩ := hw
      show update f p (!f p) q = f q
      exact update_neq _ _ _ _ (by omega)
  | CX c t =>
      intro hw f q hq
      obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := hw
      show update f t (xor (f t) (f c)) q = f q
      exact update_neq _ _ _ _ (by omega)
  | CCX a b c =>
      intro hw f q hq
      obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩⟩ := hw
      show update f c (xor (f c) (f a && f b)) q = f q
      exact update_neq _ _ _ _ (by omega)
  | seq g h ihg ihh =>
      intro hw f q hq
      show Gate.applyNat h (Gate.applyNat g f) q = f q
      rw [ihh hw.2 _ q hq, ihg hw.1 f q hq]

theorem applyNat_congr_within (lo hi : Nat) : ∀ g : Gate, gWithin lo hi g →
    ∀ (f f' : Nat → Bool), (∀ q, lo ≤ q → q < hi → f q = f' q) →
      ∀ q, lo ≤ q → q < hi → Gate.applyNat g f q = Gate.applyNat g f' q := by
  intro g
  induction g with
  | I => intro _ f f' hff q h1 h2; exact hff q h1 h2
  | X p =>
      intro hw f f' hff q h1 h2
      show update f p (!f p) q = update f' p (!f' p) q
      by_cases hqp : q = p
      · rw [hqp, update_eq, update_eq, hff p hw.1 hw.2]
      · rw [update_neq _ _ _ _ hqp, update_neq _ _ _ _ hqp]; exact hff q h1 h2
  | CX c t =>
      intro hw f f' hff q h1 h2
      show update f t (xor (f t) (f c)) q = update f' t (xor (f' t) (f' c)) q
      by_cases hqt : q = t
      · rw [hqt, update_eq, update_eq, hff t hw.2.1 hw.2.2, hff c hw.1.1 hw.1.2]
      · rw [update_neq _ _ _ _ hqt, update_neq _ _ _ _ hqt]; exact hff q h1 h2
  | CCX a b c =>
      intro hw f f' hff q h1 h2
      show update f c (xor (f c) (f a && f b)) q
        = update f' c (xor (f' c) (f' a && f' b)) q
      by_cases hqc : q = c
      · rw [hqc, update_eq, update_eq, hff c hw.2.2.1 hw.2.2.2,
            hff a hw.1.1 hw.1.2, hff b hw.2.1.1 hw.2.1.2]
      · rw [update_neq _ _ _ _ hqc, update_neq _ _ _ _ hqc]; exact hff q h1 h2
  | seq g h ihg ihh =>
      intro hw f f' hff q h1 h2
      show Gate.applyNat h (Gate.applyNat g f) q = Gate.applyNat h (Gate.applyNat g f') q
      exact ihh hw.2 _ _ (fun w hw1 hw2 => ihg hw.1 f f' hff w hw1 hw2) q h1 h2

/-- **AN OFF-BLOCK WIRE PASSES STRAIGHT THROUGH.** -/
theorem applyNat_update_out (lo hi : Nat) (g : Gate) (hg : gWithin lo hi g)
    (f : Nat → Bool) (w : Nat) (b : Bool) (hw : w < lo ∨ hi ≤ w) :
    Gate.applyNat g (update f w b) = update (Gate.applyNat g f) w b := by
  funext q
  by_cases hqw : q = w
  · subst hqw
    rw [applyNat_frame_out lo hi g hg _ q hw, update_eq, update_eq]
  · rw [update_neq _ _ _ _ hqw]
    by_cases hin : lo ≤ q ∧ q < hi
    · exact applyNat_congr_within lo hi g hg _ f
        (fun x _ _ => update_neq _ _ _ _ (by omega)) q hin.1 hin.2
    · rw [applyNat_frame_out lo hi g hg _ q (by omega),
          applyNat_frame_out lo hi g hg f q (by omega)]
      exact update_neq _ _ _ _ hqw

/-! ### §12g The value-band stabilisation driver — `ensures {{ |u⟩_band }}` at a
measuring block

**NEITHER EXISTING WRITER-ARM DRIVER REACHES THIS SHAPE.**
  * §4 `specTriple_of_basis_relabel` and §12c `specTriple_of_gate_transplant` route through
    `Gate.applyNat`, so they need a body of `X`/`CX`/`CCX` and cannot see a `measure`;
  * `Meaning.satisfiesWriter_ketConst_of_support` — the route Shor §17's `measurePhase` and this
    corpus's `mzDescending` take — fixes ONE bit for the whole band, which is exactly right for
    `ensures {{ |0⟩_band }}` and useless for `|u⟩_band` at a SYMBOLIC `u`.

SIBLING, AND WHY THIS IS NOT A SECOND COPY OF IT: `FormalRV.Examples.MeasAdder.specTriple_of_basis_support`
takes an ARBITRARY `post` but asks for the whole BAND PRODUCT `Writer.proj … * σ = σ` already
assembled.  A lane that measures produces its facts ONE WIRE AT A TIME, so it would still owe the
`foldl` that turns the per-cell facts into that product.  This driver takes the per-cell form and
does the assembly once, in `satisfiesWriter_ketE_of_support`.

NO PURITY HYPOTHESIS IS NEEDED: `outer_conjTranspose` is about any `v * vᴴ`, so `pre` may be any
writer whatsoever — only `post` has to be a `ketE`. -/
theorem specTriple_of_ketE_stabilises
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Writer) (ve : SExpr) (band : Band)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w (.ketE ve band) })
    (hrun : underBinders de fuel b.binders c (fun c' =>
      ∀ p ∈ (band.wires de fuel c').zipIdx,
        BaseUCom.proj p.1 dim (Nat.testBit (toN (SExpr.evalF de fuel c' ve)) p.2)
            * c_eval C (Ket.toVec de fuel c' dim (.w pre)
                * (Ket.toVec de fuel c' dim (.w pre))ᴴ)
          = c_eval C (Ket.toVec de fuel c' dim (.w pre)
                * (Ket.toVec de fuel c' dim (.w pre))ᴴ))) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  show satisfiesWriter de fuel c' dim (.ketE ve band) (c_eval C _)
  exact satisfiesWriter_ketE_of_support de fuel c' dim band ve C _
    (outer_conjTranspose _) hc'

end FormalRV.QParamSpec.BasisRail
