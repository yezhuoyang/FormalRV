/-
  FormalRV.QParamSpec.SpecTripleCallFrame —
  ★★★★★★★★ **THE CALL / FRAME RULE — a CALLEE's row, used INSIDE its caller.**

  `SpecTriple.seqBasisWriter` chains two rows that share ONE binder prefix and ONE middle assertion
  (`majChain ⨾ umaChainRev ⇒ adder`).  It cannot chain a CALL.  `condAdd` is

      prepMasked(bits, base, cst, flag) ⨾ adder(bits, base) ⨾ prepMasked(bits, base, cst, flag)

  and every callee is stated over ITS OWN binders (`adder`: `∀ u < 2^n . ∀ v < 2^n`, params
  `n, base`) while the caller runs `∀ u < 2^bits . ∀ f < 2` with the callee's `v := u`,
  `u := f*cst`, `n := bits` — and with `flag` a wire the callee never names.  Three things are
  missing from every `seq` rule in `QParamCompose.lean`:

    1. **instantiation** — the callee's `∀`-prefix is INSTANTIATED at values the caller's state
       carries, and its parameters are looked up in the callee's OWN `Ctx`;
    2. **the frame** — the callee's `assumes` pins every wire it does not name to `|0⟩` (memory:
       `the-spec-language-has-no-frame-rule`), so its row says NOTHING about a caller state whose
       odd band holds `u ≠ 0`.  The caller needs "`C` leaves what it does not touch alone";
    3. **the middle** — a caller like `condAdd` has NO assertion between its statements; the
       middle state is the callee's `ensures` PLUS the frame, which is not a `Writer` in the
       artifact.

  This module answers all three at the CELL level.  A basis writer denotes a projector that is the
  product of its cells (`writerProj_eq_cellsProj`), so the semantic content of a row is a statement
  about CELL LISTS, not about `Writer` syntax:

      CellStep dim C L M  :=  ∀ ρ, satCells L ρ → satCells M (c_eval C ρ)

  `CellStep` composes by function application (`CellStep.seq`).  A callee's row yields, at any
  instance of its binders, `∀ p ∈ cells(post), π g₀ p.1 = p.2` where `g₀` is the canonical state
  of its `assumes` and `π` is the circuit's basis action (`specTriple_meets`).  The call rule
  `CellStep.ofCall` turns that one fact about one state into a `CellStep` for EVERY caller state
  supported on a cell list `L` that fixes the callee's input, provided:

    * `W` (the callee's footprint — the wires `π` may read or write) is named by the callee's
      `assumes` (`hW`) — this is exactly the `|0⟩`-pinning made explicit: the callee's row holds
      only where the caller's state fixes every footprint wire;
    * `π` is congruent on `W` and the identity off `W` (`hcongr`, `hframe`) — the locality of the
      lowered circuit (`applyNat_congr_within`, `applyNat_frame_out`);
    * the caller's post `M` is the callee's post inside `W` (`hpostW`) and the caller's pre `L`
      outside `W` (`hpostF`) — the framed post.

  Every hypothesis is about the PARSED writers' cells; the caller's row is then
  `specTriple_of_cellStep`, whose input is the parsed `assumes` and whose output is the parsed
  `ensures`.  ⚠ If a callee's `ensures` were wrong, `hpostW` would not close — that is the whole
  point: the top row is now SENSITIVE to the gadget specs below it.

  The semantic core is the same basis expansion as `satisfiesWriter_chain`; the only new step is
  `hmeet`, where the label's image is read off `π g₀` inside `W` and off the label itself outside.
-/
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.QParamSpec.Hoare

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CallFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf outerOf_self outerOf_self_ne_zero
  conj_outerOf_of_basisAction)
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseCom (c_eval c_eval_smul c_eval_finset_sum)
open Matrix

/-! ## §1  STATES IN A CELL LIST, AND THE CELL-LEVEL HOARE STEP -/

/-- `ρ` lies in the joint eigenspace of the cells `L` — `cellsProj L` fixes it. -/
def satCells (dim : Nat) (L : List (Nat × Bool)) (ρ : DensityMat dim) : Prop :=
  cellsProj dim L * ρ * (cellsProj dim L)ᴴ = ρ

/-- a basis writer's `satisfiesWriter` IS `satCells` of its cells. -/
theorem satisfiesWriter_iff_satCells (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (hw : isBasisWriter w = true) (ρ : DensityMat dim) :
    satisfiesWriter de fuel c dim w ρ ↔ satCells dim (writerCells de fuel c w) ρ := by
  unfold satisfiesWriter satCells
  rw [writerProj_eq_cellsProj de fuel c dim w hw]

/-- ★ the semantic Hoare step over cell lists: every state in `L` is sent into `M`. -/
def CellStep (dim : Nat) (C : BaseCom dim) (L M : List (Nat × Bool)) : Prop :=
  Hoare.Triple (satCells dim L) C (satCells dim M)

/-- sequencing is function application — `c_eval (useq C1 C2) ρ` IS `c_eval C2 (c_eval C1 ρ)`. -/
theorem CellStep.seq {dim : Nat} {C1 C2 : BaseCom dim} {L M N : List (Nat × Bool)}
    (h1 : CellStep dim C1 L M) (h2 : CellStep dim C2 M N) :
    CellStep dim (Com.useq C1 C2) L N :=
  Hoare.Triple.seq h1 h2

/-- a state in `L` is in every sublist of `L` — the rule of consequence on the pre side, free
    because `satCells` is antitone in the cell list. -/
theorem satCells_of_sub (dim : Nat) (L M : List (Nat × Bool))
    (hLdim : ∀ p ∈ L, p.1 < dim) (hsub : ∀ p ∈ M, p ∈ L)
    (ρ : DensityMat dim) (h : satCells dim L ρ) : satCells dim M ρ := by
  have hMdim : ∀ p ∈ M, p.1 < dim := fun p hp => hLdim p (hsub p hp)
  have hPL := cellsProj_mul_f_to_vec dim L hLdim
  have hPM := cellsProj_mul_f_to_vec dim M hMdim
  unfold satCells at h ⊢
  conv_lhs => rw [expand_outerOf dim ρ]
  conv_rhs => rw [expand_outerOf dim ρ]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : cellsInd L (labelOf dim i) = 1 ∧ cellsInd L (labelOf dim j) = 1
  · obtain ⟨hi1, hj1⟩ := hij
    rw [cellsInd_eq_one_iff] at hi1 hj1
    have hi : cellsInd M (labelOf dim i) = 1 := by
      rw [cellsInd_eq_one_iff]; exact fun p hp => hi1 p (hsub p hp)
    have hj : cellsInd M (labelOf dim j) = 1 := by
      rw [cellsInd_eq_one_iff]; exact fun p hp => hj1 p (hsub p hp)
    rw [conj_outerOf_of_scalarAction dim _ _ hPM, hi, hj, star_one, one_mul, one_smul]
  · have hz : ρ i j = 0 := by
      have he := entries_of_stab dim _ _ hPL ρ h i j
      rw [star_cellsInd] at he
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he; exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he; exact he
    rw [hz, zero_smul, zero_smul]

/-! ## §2  PURE BASIS STATES: `satCells` IS "MEETS EVERY CELL" -/

/-- a pure basis state in `L` meets every cell of `L`. -/
theorem meets_of_satCells_pure (dim : Nat) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (g : BasisFn) (h : satCells dim L (pureOf dim g)) :
    ∀ p ∈ L, g p.1 = p.2 := by
  have hP := cellsProj_mul_f_to_vec dim L hL
  unfold satCells at h
  change cellsProj dim L * outerOf dim g g * (cellsProj dim L)ᴴ = outerOf dim g g at h
  rw [conj_outerOf_of_scalarAction dim _ _ hP] at h
  by_contra hne
  have hne' : cellsInd L g ≠ 1 := fun h1 => hne ((cellsInd_eq_one_iff _ _).mp h1)
  rw [cellsInd_eq_zero_of_ne_one _ _ hne', zero_mul, zero_smul] at h
  exact outerOf_self_ne_zero dim g h.symm

/-- a pure basis state meeting every cell of `L` is in `L`. -/
theorem satCells_pure_of_meets (dim : Nat) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (g : BasisFn) (hg : ∀ p ∈ L, g p.1 = p.2) :
    satCells dim L (pureOf dim g) := by
  unfold satCells
  change cellsProj dim L * outerOf dim g g * (cellsProj dim L)ᴴ = outerOf dim g g
  rw [conj_outerOf_of_scalarAction dim _ _ (cellsProj_mul_f_to_vec dim L hL),
    (cellsInd_eq_one_iff _ _).mpr hg, star_one, one_mul, one_smul]

/-- cells are CONSISTENT when no wire is written with two different bits. -/
def Consistent (L : List (Nat × Bool)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p.2 = q.2

/-- ★ the canonical state of a CONSISTENT basis writer meets its own cells (`foldl_setAt_eq`). -/
theorem basisOf_meets (de : DefEnv) (fuel : Nat) (c : Ctx) (w : Writer)
    (hw : isBasisWriter w = true) (hcons : Consistent (writerCells de fuel c w)) (f0 : BasisFn) :
    ∀ p ∈ writerCells de fuel c w, basisOf de fuel c w f0 p.1 = p.2 := by
  intro p hp
  rw [basisOf_eq_foldl de fuel c w hw f0]
  exact foldl_setAt_eq _ f0 p.1 p.2 ⟨p, hp, rfl⟩ (fun q hq hqp => (hcons q hq p hp hqp))

/-! ## §3  PAIR CHANNELS — the circuits that conjugate basis pairs by a basis action -/

/-- `C` conjugates every basis pair `|f⟩⟨g|` to `|π f⟩⟨π g|`.  Every unitary that permutes the
    computational basis is one; `gateCom_pair` says every well-typed `Gate` tree is. -/
def IsPairChannel (dim : Nat) (C : BaseCom dim) (π : BasisFn → BasisFn) : Prop :=
  ∀ f g : BasisFn, c_eval C (outerOf dim f g) = outerOf dim (π f) (π g)

theorem IsPairChannel.cskip (dim : Nat) : IsPairChannel dim Com.cskip id := fun _ _ => rfl

theorem IsPairChannel.useq {dim : Nat} {C1 C2 : BaseCom dim} {π1 π2 : BasisFn → BasisFn}
    (h1 : IsPairChannel dim C1 π1) (h2 : IsPairChannel dim C2 π2) :
    IsPairChannel dim (Com.useq C1 C2) (fun f => π2 (π1 f)) := by
  intro f g
  change c_eval C2 (c_eval C1 (outerOf dim f g)) = _
  rw [h1, h2]

/-- a fold of pair channels is the pair channel of the folded actions — the shape every lowered
    `for` has. -/
theorem IsPairChannel.foldl {dim : Nat} (cell : Nat → BaseCom dim)
    (act : Nat → BasisFn → BasisFn) :
    ∀ (L : List Nat), (∀ k ∈ L, IsPairChannel dim (cell k) (act k)) →
      ∀ (C0 : BaseCom dim) (π0 : BasisFn → BasisFn), IsPairChannel dim C0 π0 →
      IsPairChannel dim (L.foldl (fun acc k => Com.useq acc (cell k)) C0)
        (fun f => L.foldl (fun g k => act k g) (π0 f))
  | [], _, _, _, h0 => h0
  | k :: L, h, C0, π0, h0 => by
      simp only [List.foldl_cons]
      exact IsPairChannel.foldl cell act L (fun j hj => h j (List.mem_cons.mpr (Or.inr hj)))
        (Com.useq C0 (cell k)) (fun f => act k (π0 f))
        (IsPairChannel.useq h0 (h k (List.mem_cons.mpr (Or.inl rfl))))

theorem IsPairChannel.loop {dim : Nat} (cell : Nat → BaseCom dim)
    (act : Nat → BasisFn → BasisFn) (L : List Nat)
    (h : ∀ k ∈ L, IsPairChannel dim (cell k) (act k)) :
    IsPairChannel dim (L.foldl (fun acc k => Com.useq acc (cell k)) Com.cskip)
      (fun f => L.foldl (fun g k => act k g) f) :=
  IsPairChannel.foldl cell act L h Com.cskip id (IsPairChannel.cskip dim)

theorem IsPairChannel.gateCom (dim : Nat) (g : Gate) (hwt : Gate.WellTyped dim g) :
    IsPairChannel dim (gateCom dim g) (Gate.applyNat g) := by
  intro f h
  rw [gateCom_pair dim g hwt f h, one_smul]

/-- an embedded unitary acting on basis vectors by `π` is a pair channel. -/
theorem IsPairChannel.embedU (dim : Nat) (u : BaseUCom dim) (π : BasisFn → BasisFn)
    (hu : ∀ f, uc_eval u * f_to_vec dim f = f_to_vec dim (π f)) :
    IsPairChannel dim (Com.embedU u) π := by
  intro f g
  show uc_eval u * outerOf dim f g * (uc_eval u)ᴴ = _
  exact conj_outerOf_of_basisAction dim _ π hu f g

theorem IsPairChannel.cnot (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hne : c ≠ t) :
    IsPairChannel dim (Com.embedU (BaseUCom.CNOT c t))
      (fun f => update f t (xor (f t) (f c))) :=
  IsPairChannel.embedU dim _ _ (fun f => by
    rw [← Gate.toUCom_CX dim c t]; exact gate_cx_acts_on_basis dim c t hc ht hne f)

/-- a pair channel sends a pure basis state to the pure basis state of its image. -/
theorem IsPairChannel.pure {dim : Nat} {C : BaseCom dim} {π : BasisFn → BasisFn}
    (h : IsPairChannel dim C π) (g : BasisFn) :
    c_eval C (pureOf dim g) = pureOf dim (π g) :=
  h g g

/-! ## §4  ★★★★★★ THE CALL RULE, SEMANTIC -/

/-- ★★★★★★ **ONE CALLEE STATE, PLUS LOCALITY, GIVES THE STEP ON EVERY CALLER STATE.**

`g₀` is the callee's canonical input (its `assumes`, `|0⟩` elsewhere); `hpostW` is what the
callee's row says about `π g₀`.  A caller state in `L` is a combination of labels `f` meeting `L`;
each such `f` agrees with `g₀` on the footprint `W` (because `W ⊆ wires(Lpre) ⊆ wires(L)` — `hW`,
`hpre`, `hg₀`), so `π f` agrees with `π g₀` on `W` (`hcongr`) and with `f` off `W` (`hframe`).
Inside `W` the caller's post is read off `π g₀`, outside it off `f` itself. -/
theorem CellStep.ofCall {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop)
    (hcongr : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, W q → π f q = π f' q)
    (hframe : ∀ (f : BasisFn) (q : Nat), ¬ W q → π f q = f q)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostW : ∀ p ∈ M, W p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ W p.1 → p ∈ L) :
    CellStep dim C L M := by
  intro ρ hρ
  have hPL := cellsProj_mul_f_to_vec dim L hLdim
  have hPM := cellsProj_mul_f_to_vec dim M hMdim
  -- any label meeting `L` is sent by `π` to a label meeting `M`
  have hmeet : ∀ f, cellsInd L f = 1 → cellsInd M (π f) = 1 := by
    intro f hf
    rw [cellsInd_eq_one_iff] at hf ⊢
    have hagree : ∀ q, W q → f q = g0 q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := hW q hq
      rw [hf p (hpre p hp), hg0 p hp]
    intro p hp
    by_cases hw : W p.1
    · rw [hcongr f g0 hagree p.1 hw]; exact hpostW p hp hw
    · rw [hframe f p.1 hw]; exact hf p (hpostF p hp hw)
  unfold satCells at hρ ⊢
  have hL : c_eval C ρ = ∑ i, ∑ j,
      ρ i j • outerOf dim (π (labelOf dim i)) (π (labelOf dim j)) := by
    have hp : ∀ f g, c_eval C (outerOf dim f g) = outerOf dim (π f) (π g) := hpair
    conv_lhs => rw [expand_outerOf dim ρ]
    simp only [c_eval_finset_sum, c_eval_smul, hp]
  rw [hL]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : cellsInd L (labelOf dim i) = 1 ∧ cellsInd L (labelOf dim j) = 1
  · rw [conj_outerOf_of_scalarAction dim _ _ hPM, hmeet _ hij.1, hmeet _ hij.2, star_one,
      one_mul, one_smul]
  · have hz : ρ i j = 0 := by
      have he := entries_of_stab dim _ _ hPL ρ hρ i j
      rw [star_cellsInd] at he
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he; exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he; exact he
    rw [hz, zero_smul, zero_smul]

/-! ## §5  THE TWO BRIDGES TO `specTriple` -/

/-- ★ **A CALLEE'S ROW, READ AS CELLS.**  Under the callee's own binders: its `ensures` cells are
    met by `π` of its canonical `assumes` state.  (`hdim` is discharged per instance from the
    callee's `requires`.) -/
theorem specTriple_meets {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C : BaseCom dim} {pre post : Assertion} {wpre wpost : Writer} {π : BasisFn → BasisFn}
    (hA : B.assumes = some pre) (hK : pre.ket = .w wpre) (hB : isBasisWriter wpre = true)
    (hE : B.ensures = some post) (hK' : post.ket = .w wpost) (hB' : isBasisWriter wpost = true)
    (hpair : IsPairChannel dim C π)
    (hrow : specTriple B de fuel c dim C) :
    underBinders de fuel B.binders c (fun cc =>
      (∀ p ∈ writerCells de fuel cc wpost, p.1 < dim) →
      ∀ p ∈ writerCells de fuel cc wpost,
        π (basisOf de fuel cc wpre (fun _ => false)) p.1 = p.2) := by
  unfold specTriple at hrow
  refine underBinders_mp1 de fuel B.binders c _ _ ?_ hrow
  intro cc h hdim
  simp only [hA, hE, asWriter_of_ket hK'] at h
  have hvec : Assertion.toVec de fuel cc dim pre
      = f_to_vec dim (basisOf de fuel cc wpre (fun _ => false)) := by
    unfold Assertion.toVec; rw [hK]; exact toVec_of_isBasis de fuel cc dim wpre hB
  rw [hvec, satisfiesWriter_iff_satCells de fuel cc dim wpost hB'] at h
  change satCells dim _ (c_eval C (pureOf dim _)) at h
  rw [hpair.pure] at h
  exact meets_of_satCells_pure dim _ hdim _ h

/-- ★ **A CALLER'S ROW FROM A CELL STEP.**  The input is the parsed `assumes` (consistent, in
    range), the output the parsed `ensures`; the step is whatever the chain below produced. -/
theorem specTriple_of_cellStep {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C : BaseCom dim} {pre post : Assertion} {wpre wpost : Writer}
    (hA : B.assumes = some pre) (hK : pre.ket = .w wpre) (hB : isBasisWriter wpre = true)
    (hE : B.ensures = some post) (hK' : post.ket = .w wpost) (hB' : isBasisWriter wpost = true)
    (h : underBinders de fuel B.binders c (fun cc =>
      (∀ p ∈ writerCells de fuel cc wpre, p.1 < dim) ∧
      Consistent (writerCells de fuel cc wpre) ∧
      CellStep dim C (writerCells de fuel cc wpre) (writerCells de fuel cc wpost))) :
    specTriple B de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel B.binders c _ _ ?_ h
  intro cc ⟨hdim, hcons, hstep⟩
  simp only [hA, hE, asWriter_of_ket hK']
  have hvec : Assertion.toVec de fuel cc dim pre
      = f_to_vec dim (basisOf de fuel cc wpre (fun _ => false)) := by
    unfold Assertion.toVec; rw [hK]; exact toVec_of_isBasis de fuel cc dim wpre hB
  rw [hvec, satisfiesWriter_iff_satCells de fuel cc dim wpost hB']
  exact hstep _ (satCells_pure_of_meets dim _ hdim _
    (basisOf_meets de fuel cc wpre hB hcons (fun _ => false)))

/-! ## §6  READING CELLS OFF A BAND — the decoding every use site needs -/

theorem zipIdx_strideWires (a st n : Nat) :
    (strideWires a st n).zipIdx = (List.range n).map (fun i => (a + st*i, i)) := by
  apply List.ext_getElem
  · simp [strideWires]
  · intro i h1 h2
    simp [strideWires, List.getElem_zipIdx]

/-- cells of a value written on a stride band. -/
theorem cells_ketE_stride (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (b : Band)
    (a st n v : Nat) (hb : Band.wires de fuel c b = strideWires a st n)
    (he : toN (SExpr.evalF de fuel c e) = v) (p : Nat × Bool) :
    p ∈ writerCells de fuel c (.ketE e b) ↔ ∃ i, i < n ∧ p = (a + st*i, Nat.testBit v i) := by
  simp only [writerCells, hb, he, zipIdx_strideWires, List.map_map, List.mem_map, List.mem_range,
    Function.comp]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- cells of a constant written on a stride band. -/
theorem cells_ketConst_stride (de : DefEnv) (fuel : Nat) (c : Ctx) (bit : Bool) (b : Band)
    (a st n : Nat) (hb : Band.wires de fuel c b = strideWires a st n) (p : Nat × Bool) :
    p ∈ writerCells de fuel c (.ketConst bit b) ↔ ∃ i, i < n ∧ p = (a + st*i, bit) := by
  simp only [writerCells, hb, zipIdx_strideWires, List.map_map, List.mem_map, List.mem_range,
    Function.comp]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- cells of a value written on a one-wire band. -/
theorem cells_ketE_one (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (b : Band)
    (w v : Nat) (hb : Band.wires de fuel c b = [w])
    (he : toN (SExpr.evalF de fuel c e) = v) (p : Nat × Bool) :
    p ∈ writerCells de fuel c (.ketE e b) ↔ p = (w, Nat.testBit v 0) := by
  simp [writerCells, hb, he, List.zipIdx]

/-- cells of a constant written on a one-wire band. -/
theorem cells_ketConst_one (de : DefEnv) (fuel : Nat) (c : Ctx) (bit : Bool) (b : Band)
    (w : Nat) (hb : Band.wires de fuel c b = [w]) (p : Nat × Bool) :
    p ∈ writerCells de fuel c (.ketConst bit b) ↔ p = (w, bit) := by
  simp [writerCells, hb, List.zipIdx]

theorem cells_tensor (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : Writer) (p : Nat × Bool) :
    p ∈ writerCells de fuel c (.tensor l r)
      ↔ p ∈ writerCells de fuel c l ∨ p ∈ writerCells de fuel c r := by
  simp only [writerCells, List.mem_append]

/-! ### the same decoders as LIST EQUATIONS — what a use site `rw`s with -/

theorem writerCells_tensor (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : Writer) :
    writerCells de fuel c (.tensor l r) = writerCells de fuel c l ++ writerCells de fuel c r := rfl

theorem cellsEq_ketE_stride (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (b : Band)
    (a st n v : Nat) (hb : Band.wires de fuel c b = strideWires a st n)
    (he : toN (SExpr.evalF de fuel c e) = v) :
    writerCells de fuel c (.ketE e b)
      = (List.range n).map (fun i => (a + st*i, Nat.testBit v i)) := by
  simp only [writerCells, hb, he, zipIdx_strideWires, List.map_map]; rfl

theorem cellsEq_ketConst_stride (de : DefEnv) (fuel : Nat) (c : Ctx) (bit : Bool) (b : Band)
    (a st n : Nat) (hb : Band.wires de fuel c b = strideWires a st n) :
    writerCells de fuel c (.ketConst bit b) = (List.range n).map (fun i => (a + st*i, bit)) := by
  simp only [writerCells, hb, zipIdx_strideWires, List.map_map]; rfl

theorem cellsEq_ketE_one (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (b : Band)
    (w v : Nat) (hb : Band.wires de fuel c b = [w])
    (he : toN (SExpr.evalF de fuel c e) = v) :
    writerCells de fuel c (.ketE e b) = [(w, Nat.testBit v 0)] := by
  simp [writerCells, hb, he, List.zipIdx]

theorem cellsEq_ketConst_one (de : DefEnv) (fuel : Nat) (c : Ctx) (bit : Bool) (b : Band)
    (w : Nat) (hb : Band.wires de fuel c b = [w]) :
    writerCells de fuel c (.ketConst bit b) = [(w, bit)] := by
  simp [writerCells, hb, List.zipIdx]

/-! ## §7  ★★★ DELETE-THE-HYPOTHESIS CONTROLS

Each drops ONE hypothesis of `CellStep.ofCall` and exhibits a refutation on `dim = 2`. -/

/-- ⚠ drop `hframe` (keep everything else): `X 1` with footprint `W = {0}`, `Lpre = [(0,0)]`,
    `L = [(0,0),(1,0)]`, `M = [(1,0)]` — `M`'s only cell is outside `W` and in `L`, `hpostW` is
    vacuous, `hcongr` holds (wire `0` is untouched), yet the step is FALSE: the circuit flips the
    wire the "footprint" disowned. -/
theorem control_drop_hframe :
    ∃ (C : BaseCom 2) (π : BasisFn → BasisFn) (W : Nat → Prop) (L M Lpre : List (Nat × Bool))
      (g0 : BasisFn),
      IsPairChannel 2 C π ∧
      (∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, W q → π f q = π f' q) ∧
      (∀ p ∈ L, p.1 < 2) ∧ (∀ p ∈ M, p.1 < 2) ∧
      (∀ q, W q → ∃ p ∈ Lpre, p.1 = q) ∧ (∀ p ∈ Lpre, p ∈ L) ∧ (∀ p ∈ Lpre, g0 p.1 = p.2) ∧
      (∀ p ∈ M, W p.1 → π g0 p.1 = p.2) ∧ (∀ p ∈ M, ¬ W p.1 → p ∈ L) ∧
      ¬ CellStep 2 C L M := by
  have hwt : Gate.WellTyped 2 (Gate.X 1) := by show (1 : Nat) < 2; omega
  refine ⟨gateCom 2 (Gate.X 1), Gate.applyNat (Gate.X 1),
    fun q => q = 0, [(0, false), (1, false)], [(1, false)], [(0, false)], fun _ => false,
    IsPairChannel.gateCom 2 _ hwt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' h q hq
    have hq' : q = 0 := hq
    subst hq'
    show update f 1 (!f 1) 0 = update f' 1 (!f' 1) 0
    rw [update_neq f 1 0 _ (by decide), update_neq f' 1 0 _ (by decide)]
    exact h 0 rfl
  · simp
  · simp
  · intro q hq
    have hq' : q = 0 := hq
    subst hq'
    exact ⟨(0, false), by simp, rfl⟩
  · simp
  · simp
  · simp
  · simp
  · intro hstep
    have h := hstep (pureOf 2 (fun _ => false))
      (satCells_pure_of_meets 2 _ (by simp) _ (by simp))
    rw [(IsPairChannel.gateCom 2 _ hwt).pure] at h
    have := meets_of_satCells_pure 2 _ (by simp) _ h (1, false) (by simp)
    exact absurd this (by decide)

/-- ⚠ drop `hW` (the callee names its whole footprint): `CX 0 1` with footprint `W = {0, 1}`, the
    callee's `assumes` naming only wire `1` — `Lpre = L = M = [(1,0)]`, `g₀ = 0`.  `π g₀` keeps
    wire `1` low (control off), every other hypothesis holds, yet the caller's state may have
    wire `0` HIGH — the unnamed footprint wire the callee's `|0⟩`-pinning silently assumed — and
    then the step flips wire `1`. -/
theorem control_drop_hW :
    ∃ (C : BaseCom 2) (π : BasisFn → BasisFn) (W : Nat → Prop) (L M Lpre : List (Nat × Bool))
      (g0 : BasisFn),
      IsPairChannel 2 C π ∧
      (∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, W q → π f q = π f' q) ∧
      (∀ (f : BasisFn) (q : Nat), ¬ W q → π f q = f q) ∧
      (∀ p ∈ L, p.1 < 2) ∧ (∀ p ∈ M, p.1 < 2) ∧
      (∀ p ∈ Lpre, p ∈ L) ∧ (∀ p ∈ Lpre, g0 p.1 = p.2) ∧
      (∀ p ∈ M, W p.1 → π g0 p.1 = p.2) ∧ (∀ p ∈ M, ¬ W p.1 → p ∈ L) ∧
      ¬ CellStep 2 C L M := by
  have hwt : Gate.WellTyped 2 (Gate.CX 0 1) := ⟨by omega, by omega, by omega⟩
  have hwithin : gWithin 0 2 (Gate.CX 0 1) := ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  refine ⟨gateCom 2 (Gate.CX 0 1), Gate.applyNat (Gate.CX 0 1),
    fun q => q < 2, [(1, false)], [(1, false)], [(1, false)], fun _ => false,
    IsPairChannel.gateCom 2 _ hwt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' h q hq
    exact applyNat_congr_within 0 2 _ hwithin f f' (fun r _ hr => h r hr) q (Nat.zero_le q) hq
  · intro f q hq
    exact applyNat_frame_out 0 2 _ hwithin f q (Or.inr (Nat.le_of_not_lt hq))
  · simp
  · simp
  · simp
  · simp
  · intro p hp _
    simp only [List.mem_singleton] at hp
    subst hp
    decide
  · simp
  · intro hstep
    have h := hstep (pureOf 2 (fun q => q == 0))
      (satCells_pure_of_meets 2 _ (by simp) _ (by simp))
    rw [(IsPairChannel.gateCom 2 _ hwt).pure] at h
    have := meets_of_satCells_pure 2 _ (by simp) _ h (1, false) (by simp)
    exact absurd this (by decide)

/-! ## §8  ★★★ `WindowLocal` — THE FOOTPRINT AS ONE OBJECT

`CellStep.ofCall` takes the footprint's two halves (`hcongr`, `hframe`) separately.  Every
gadget above `adder` is a SEQUENCE of window-local actions on the SAME window (or on a smaller
one), so bundle the two halves, close them under `id`, composition and window-widening, and give
the two leaves — a `Gate` within `[lo, hi)` and one `CNOT`.  Then a call link is
`CellStep.ofCallCells` with ONE locality argument and the callee's post read as a cell LIST. -/

/-- `π` reads only wires in `W` and writes only wires in `W`. -/
def WindowLocal (W : Nat → Prop) (π : BasisFn → BasisFn) : Prop :=
  (∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, W q → π f q = π f' q) ∧
  (∀ (f : BasisFn) (q : Nat), ¬ W q → π f q = f q)

theorem WindowLocal.id (W : Nat → Prop) : WindowLocal W id :=
  ⟨fun _ _ hff q hq => hff q hq, fun _ _ _ => rfl⟩

theorem WindowLocal.comp {W : Nat → Prop} {π1 π2 : BasisFn → BasisFn}
    (h1 : WindowLocal W π1) (h2 : WindowLocal W π2) :
    WindowLocal W (fun f => π2 (π1 f)) := by
  refine ⟨fun f f' hff q hq => ?_, fun f q hq => ?_⟩
  · exact h2.1 (π1 f) (π1 f') (fun r hr => h1.1 f f' hff r hr) q hq
  · show π2 (π1 f) q = f q
    rw [h2.2 (π1 f) q hq, h1.2 f q hq]

/-- widening the window keeps locality: outside `W` the map is the identity, so it agrees with
    itself on any `f, f'` that agree there. -/
theorem WindowLocal.mono {W W' : Nat → Prop} {π : BasisFn → BasisFn}
    (h : WindowLocal W π) (hWW : ∀ q, W q → W' q) : WindowLocal W' π := by
  refine ⟨fun f f' hff q hq => ?_, fun f q hq => h.2 f q (fun hw => hq (hWW q hw))⟩
  by_cases hw : W q
  · exact h.1 f f' (fun r hr => hff r (hWW r hr)) q hw
  · rw [h.2 f q hw, h.2 f' q hw]; exact hff q hq

/-- one `CNOT c t` is local to `{c, t}`. -/
theorem WindowLocal.cnot (c t : Nat) :
    WindowLocal (fun q => q = c ∨ q = t) (fun f => update f t (xor (f t) (f c))) := by
  refine ⟨fun f f' hff q hq => ?_, fun f q hq => ?_⟩
  · show update f t (xor (f t) (f c)) q = update f' t (xor (f' t) (f' c)) q
    rcases hq with hqc | hqt
    · rw [hqc]
      by_cases hct : c = t
      · rw [hct, update_eq, update_eq, hff t (Or.inr rfl)]
      · rw [update_neq _ _ _ _ hct, update_neq _ _ _ _ hct, hff c (Or.inl rfl)]
    · rw [hqt, update_eq, update_eq, hff t (Or.inr rfl), hff c (Or.inl rfl)]
  · have hqt : q ≠ t := fun h => hq (Or.inr h)
    show update f t (xor (f t) (f c)) q = f q
    rw [update_neq _ _ _ _ hqt]

/-- a `Gate` within `[lo, hi)` is local to `[lo, hi)` — the two `Rail` lemmas, bundled. -/
theorem WindowLocal.applyNat (lo hi : Nat) (g : Gate) (h : gWithin lo hi g) :
    WindowLocal (fun q => lo ≤ q ∧ q < hi) (Gate.applyNat g) :=
  ⟨fun f f' hff q hq =>
      applyNat_congr_within lo hi g h f f' (fun r h1 h2 => hff r ⟨h1, h2⟩) q hq.1 hq.2,
   fun f q hq => applyNat_frame_out lo hi g h f q (by omega)⟩

/-- `CellStep.ofCall` with the footprint bundled. -/
theorem CellStep.ofCallLocal {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop) (hloc : WindowLocal W π)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostW : ∀ p ∈ M, W p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ W p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCall C π hpair W hloc.1 hloc.2 L M Lpre g0 hLdim hMdim hW hpre hg0 hpostW hpostF

/-- ★ THE CALL RULE ON CELL LISTS — the callee's post is a list `Mc` that `π g₀` meets (that is
    what `specTriple_meets` hands back), and the caller's post inside the window is DRAWN FROM
    `Mc`.  Membership only: no list is ever equated with another. -/
theorem CellStep.ofCallCells {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop) (hloc : WindowLocal W π)
    (L M Lpre Mc : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hMc : ∀ p ∈ Mc, π g0 p.1 = p.2)
    (hM : ∀ p ∈ M, W p.1 → p ∈ Mc)
    (hpostF : ∀ p ∈ M, ¬ W p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallLocal C π hpair W hloc L M Lpre g0 hLdim hMdim hW hpre hg0
    (fun p hp hw => hMc p (hM p hp hw)) hpostF

/-- the rule of consequence on cells: strengthen the pre by membership, weaken the post by
    membership (`satCells_of_sub` both ways). -/
theorem CellStep.conseq {dim : Nat} {C : BaseCom dim} {L M : List (Nat × Bool)}
    (h : CellStep dim C L M) (L' M' : List (Nat × Bool))
    (hL'dim : ∀ p ∈ L', p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hL : ∀ p ∈ L, p ∈ L') (hM : ∀ p ∈ M', p ∈ M) :
    CellStep dim C L' M' :=
  Hoare.Triple.conseq (satCells_of_sub dim L' L hL'dim hL)
    (satCells_of_sub dim M M' hMdim hM) h

/-! ## §9  ★★★ THE LOOP RULE ON CELLS

An ascending `for` lowers to `(List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip`
(`toBaseCom_unrollAsc`).  If the body at trip `k` sends the cell list `L k` to `L (k+1)`, the loop
sends `L 0` to `L n` — `CellStep.seq` iterated, with `Com.cskip` as the identity step.  The trip
count stays symbolic; the invariant `L` is whatever cell family the caller's `ensures` names at
trip `k`.  This is the cell-level twin of `IsPairChannel.loop`. -/

theorem CellStep.cskip (dim : Nat) (L : List (Nat × Bool)) : CellStep dim Com.cskip L L :=
  Hoare.Triple.skip (satCells dim L)

theorem CellStep.range {dim : Nat} (cell : Nat → BaseCom dim) (L : Nat → List (Nat × Bool)) :
    ∀ (n : Nat), (∀ k, k < n → CellStep dim (cell k) (L k) (L (k+1))) →
      CellStep dim ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip)
        (L 0) (L n)
  | n, h => Hoare.Triple.range cell (fun k ↦ satCells dim (L k)) n h

#verify_clean FormalRV.QParamSpec.CallFrame.satisfiesWriter_iff_satCells
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.seq
#verify_clean FormalRV.QParamSpec.CallFrame.satCells_of_sub
#verify_clean FormalRV.QParamSpec.CallFrame.meets_of_satCells_pure
#verify_clean FormalRV.QParamSpec.CallFrame.satCells_pure_of_meets
#verify_clean FormalRV.QParamSpec.CallFrame.basisOf_meets
#verify_clean FormalRV.QParamSpec.CallFrame.IsPairChannel.loop
#verify_clean FormalRV.QParamSpec.CallFrame.IsPairChannel.gateCom
#verify_clean FormalRV.QParamSpec.CallFrame.IsPairChannel.cnot
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCall
#verify_clean FormalRV.QParamSpec.CallFrame.specTriple_meets
#verify_clean FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep
#verify_clean FormalRV.QParamSpec.CallFrame.cells_ketE_stride
#verify_clean FormalRV.QParamSpec.CallFrame.cells_ketConst_stride
#verify_clean FormalRV.QParamSpec.CallFrame.cells_ketE_one
#verify_clean FormalRV.QParamSpec.CallFrame.cells_ketConst_one
#verify_clean FormalRV.QParamSpec.CallFrame.writerCells_tensor
#verify_clean FormalRV.QParamSpec.CallFrame.cellsEq_ketE_stride
#verify_clean FormalRV.QParamSpec.CallFrame.cellsEq_ketConst_stride
#verify_clean FormalRV.QParamSpec.CallFrame.cellsEq_ketE_one
#verify_clean FormalRV.QParamSpec.CallFrame.cellsEq_ketConst_one
#verify_clean FormalRV.QParamSpec.CallFrame.control_drop_hframe
#verify_clean FormalRV.QParamSpec.CallFrame.control_drop_hW
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocal.id
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocal.comp
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocal.mono
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocal.cnot
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocal.applyNat
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCallLocal
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.conseq
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.cskip
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.range

end FormalRV.QParamSpec.CallFrame
