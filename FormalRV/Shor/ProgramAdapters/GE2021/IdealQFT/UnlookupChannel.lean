/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel
  ═════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE ORDER-SENSITIVE RELEASE LAW — the composite of an X-basis
  measurement sweep with its outcome-conditioned diagonal fixups is the IDENTITY on every wire it
  does not release.**

  ## What was actually missing (checked before writing anything)

  The task this file was opened for asked for two things.  The FIRST one already exists:

  * the sweep-level CHANNEL fold — `PhaseLayerSemantics.ppRelease_layer_channel` (§6) and
    `ppRelease_sweep_channel` (§7) already lift `ppRelease_cell_channel_unconditional` over the
    descending-`i` / ascending-`S` double loop, through `FoldAlgebra.forRange_blockProd_congr_of_lt`
    and `forRangeDown_blockProd_congr_of_lt`.  Nothing here re-derives them.  They were VACUOUS until
    2026-07-31 (unbounded growing-wire hypotheses) and are now bounded, with
    `ppRelease_sweep_hypotheses_inhabited` witnessing the class.

  The SECOND one does not, and `Unlookup/ReleaseJoin.lean` §4 names it exactly:

      "One cell only.  Composing the sweep is a genuinely different problem, because each
       `measBitUncompute` REWRITES the family that the next cell's `hbit` is about, so the induction
       carries a moving target.  … nobody has attempted it."

  §2 below is that induction.

  ## Why `measWordUncompute_perfect` does NOT already do it — and the control that proves it

  `MeasuredLookupUncompute.measWordUncompute_perfect` composes a sweep of `measBitUncompute`s, but
  its `hφ` hypothesis is **word-independence**: every cell's phase predicate must be invariant under
  writing EVERY cell's wire, in either direction.  For the shipped `powerProductRelease` that is
  **FALSE**, and `phase_predicate_reads_a_later_cells_wire` (§7a) exhibits the collision: the cell at
  layer `i = 2`, mask `S = 3` reads workspace offset `3`, which is the wire the cell at layer `i = 1`,
  mask `S = 1` releases.  The gadget is correct only because the layer sweep is **DESCENDING**, so
  layer `2` runs BEFORE layer `1` (`the_reader_runs_before_the_releaser`, also §7a).

  ⇒ The right law is not "the predicates are word-independent" but "a cell's predicate does not read
  a wire released EARLIER".  That is an ORDER condition, and §2 states it as a `List.Pairwise`, which
  is exactly the "for every pair, in list order" shape.  §2's induction peels the FRONT of the list —
  the opposite end from `measWordUncompute_perfect`'s — because that is the end at which the moving
  target stands still.

  ## What §3 delivers, and what "identity on the address register" means here

  §3 is the payoff and it is deliberately stated in two halves, because "the channel is the identity
  on the address register" is not one claim:

  * `sweep_fixes_off_support` — every wire NOT in the released set has the SAME value in the output
    family as in the input family, for every branch of the superposition; and the coefficients `α`
    are literally the same `α`.  ⇒ nothing on the address register moved, and no branch was dephased.
  * `sweep_releases_its_own_wires` — every released wire ends in `|0⟩`.

  Together with §2's equation these say: the composite is `id ⊗ (⋅ ↦ |0…0⟩)`.  Neither half alone
  says that: the first is satisfied by a channel that leaves the workspace dirty, the second by one
  that dephases the address.

  ## ⚠ The cleanliness condition is LOAD-BEARING, and §7b proves it

  §2's `hbit` — each cell's wire holds the value its phase predicate computes — is the release's
  cleanliness condition.  §7b exhibits an explicit two-branch superposition at which the conclusion
  **fails** when `hbit` fails: the composite returns `AAᴴ + BBᴴ` where the identity claim demands
  `(A+B)(A+B)ᴴ`, i.e. the two cross terms are gone and the address register has been DEPHASED.  The
  hypothesis is therefore not decorative — and note WHICH way it fails: every population is still
  right, only the coherence is gone, so no diagonal/value-rail check could ever have caught it.

  ## What lands, and the scope caveat that goes with it

  §5 welds §2/§3 to the shipped `powerProductRelease` LAYER (the inner `forRange "S"`), whose index
  list is already a flat `List.range`, through `PhaseLayerSemantics.ppRelease_layer_channel`.
  §6 does the WHOLE descending double sweep — `shipped_release_sweep_clears` — with `listProd_flatMap`
  supplying the flattening and `flatCells_pairwise_desc` the order.  §8 witnesses that §6's six
  hypothesis families are jointly satisfiable on a non-degenerate state.

  ⚠ **SCOPE — the MEASURED HALF only.**  The frozen `powerProductRelease` body is three factors
  (`LoopLeafSemantics.ppRelease_is_a_measStep_sweep`, `rfl` against `gidneyGadgets`): the measured
  double sweep, then a Clifford copy-back `forRange "i" 0 k (CX …)`, then the `|1⟩`-slot reset
  `X ppBase`.  §5/§6 are about the FIRST factor.  The other two are unitary and are characterised
  structurally by `PhaseLayerSemantics.ppRelease_full_channel`; they write the workspace, so composing
  them changes the released-set bookkeeping and is NOT done here.

  ⚠ **NOT HERE: `hbit` for the shipped family.**  That is `powerProduct`'s value invariant.
  `ReleaseJoin.ppBody_hbit` discharges it for ONE cell; §6 needs it at every cell at once, which is a
  VALUE-rail statement.  §9 is the ledger of what that leaves open, gadget by gadget.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute measBitUncompute_perfect)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra (blockProd)
open Matrix

set_option autoImplicit false

noncomputable section

variable {dim : Nat}

/-! ## §1. THE FOLD, AT AN ARBITRARY INDEX TYPE

`FoldAlgebra.blockProd` is `List Nat`-indexed.  The release's cells are naturally indexed by a PAIR
(layer, mask), so §1 re-states the two rungs §2 needs at an arbitrary index type and records that at
`α = Nat` the two definitions are the SAME TERM (`listProd_eq_blockProd`, `rfl`) — so every
`blockProd` theorem in `FoldAlgebra` applies verbatim, and nothing is duplicated. -/

/-- The sequential product of blocks along a list, LEFT-nested from `cskip` — `FoldAlgebra.blockProd`
at an arbitrary index type. -/
def listProd {α : Type*} (f : α → BaseCom dim) (l : List α) : BaseCom dim :=
  l.foldl (fun a k => Com.useq a (f k)) Com.cskip

/-- **At `α = Nat` this IS `FoldAlgebra.blockProd`** — the same term, not a lookalike.  ⇒ §2 and §3
apply directly to every `blockProd`-shaped sweep theorem already in the tree. -/
theorem listProd_eq_blockProd (f : Nat → BaseCom dim) (l : List Nat) :
    listProd f l = blockProd f l := rfl

/-- The fold's accumulator factors out (`FoldAlgebra.foldl_acc`, generalised). -/
theorem listProd_foldl_acc {α : Type*} (f : α → BaseCom dim) (l : List α) :
    ∀ (acc : BaseCom dim) (ρ : DensityMat dim),
      c_eval (l.foldl (fun a k => Com.useq a (f k)) acc) ρ
        = c_eval (listProd f l) (c_eval acc ρ) := by
  induction l with
  | nil => intro acc ρ; rfl
  | cons k l ih =>
      intro acc ρ
      show c_eval (l.foldl (fun a k => Com.useq a (f k)) (Com.useq acc (f k))) ρ = _
      rw [ih (Com.useq acc (f k)) ρ]
      show _ = c_eval (l.foldl (fun a k => Com.useq a (f k)) (Com.useq Com.cskip (f k)))
        (c_eval acc ρ)
      rw [ih (Com.useq Com.cskip (f k)) (c_eval acc ρ)]
      rfl

/-- **★★★ THE PRODUCT PEELS FROM THE FRONT**, pointwise.  This is the direction §2's induction runs
in, and the reason it can run at all. -/
theorem listProd_cons_at {α : Type*} (f : α → BaseCom dim) (c : α) (l : List α)
    (ρ : DensityMat dim) :
    c_eval (listProd f (c :: l)) ρ = c_eval (listProd f l) (c_eval (f c) ρ) := by
  show c_eval (l.foldl (fun a k => Com.useq a (f k)) (Com.useq Com.cskip (f c))) ρ = _
  rw [listProd_foldl_acc f l (Com.useq Com.cskip (f c)) ρ]
  rfl

/-- The product splits along `++` (`FoldAlgebra.blockProd_append`, generalised). -/
theorem listProd_append {α : Type*} (f : α → BaseCom dim) (l₁ l₂ : List α) :
    c_equiv (listProd f (l₁ ++ l₂)) (Com.useq (listProd f l₁) (listProd f l₂)) := by
  funext ρ
  show c_eval ((l₁ ++ l₂).foldl (fun a k => Com.useq a (f k)) Com.cskip) ρ = _
  rw [List.foldl_append]
  exact listProd_foldl_acc f l₂ (l₁.foldl (fun a k => Com.useq a (f k)) Com.cskip) ρ

/-- Reindexing is SYNTACTIC (`FoldAlgebra.blockProd_map`, generalised). -/
theorem listProd_map {α β : Type*} (f : β → BaseCom dim) (g : α → β) (l : List α) :
    listProd f (l.map g) = listProd (fun a => f (g a)) l := by
  simp [listProd, List.foldl_map]

/-- **★★★★ A NESTED PRODUCT IS A FLAT PRODUCT OVER THE FLATTENED INDEX LIST.**

Unlike `FoldAlgebra.blockProd_nested` this does NOT require the inner lists to have a common length —
which is exactly why it is needed here: the release's layer `i` sweeps `2^i − 1` masks, so the inner
length depends on the outer index. -/
theorem listProd_flatMap {α β : Type*} (F : α → β → BaseCom dim) (L : List α)
    (Lf : α → List β) :
    c_equiv (listProd (fun a => listProd (F a) (Lf a)) L)
      (listProd (fun p : α × β => F p.1 p.2)
        (L.flatMap (fun a => (Lf a).map (fun b => (a, b))))) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      funext ρ
      rw [listProd_cons_at _ a L ρ]
      show _ = c_eval (listProd (fun p : α × β => F p.1 p.2)
        ((Lf a).map (fun b => (a, b)) ++ L.flatMap (fun a => (Lf a).map (fun b => (a, b))))) ρ
      rw [congrFun (listProd_append (fun p : α × β => F p.1 p.2) _ _) ρ]
      show _ = c_eval (listProd (fun p : α × β => F p.1 p.2)
          (L.flatMap (fun a => (Lf a).map (fun b => (a, b)))))
        (c_eval (listProd (fun p : α × β => F p.1 p.2) ((Lf a).map (fun b => (a, b)))) ρ)
      rw [listProd_map (fun p : α × β => F p.1 p.2) (fun b => (a, b)) (Lf a)]
      exact congrFun ih _

/-! ## §2. ★★★★★ THE ORDER-SENSITIVE CLEARING LAW

The statement, in words: run a sequence of X-basis measured uncomputes, in list order.  If

  * each cell's correction realises its own diagonal phase predicate (`hP`),
  * each cell's predicate ignores its OWN measured wire (`hself`),
  * the measured wires are pairwise distinct (`hdist`),
  * **a cell's predicate does not read a wire released EARLIER in the list** (`horder`), and
  * on the input family, each cell's wire holds the value its predicate computes (`hbit`) —

then the whole sweep maps `∑ᵢ αᵢ|gᵢ⟩` to `∑ᵢ αᵢ|gᵢ with every released wire set to 0⟩`, with every
coefficient and every cross-branch coherence intact.

⚠ `horder` is strictly weaker than `measWordUncompute_perfect`'s `hφ`, and §6 shows the difference is
real for the shipped gadget: the release DOES read wires that later cells clear. -/

/-- The wire-clearing map along a list of cells, in the order they run. -/
def clearList {α : Type*} (q : α → Nat) : List α → (Nat → Bool) → (Nat → Bool)
  | [], f => f
  | c :: l, f => clearList q l (update f (q c) false)

/-- Wires the sweep never touches keep their value. -/
theorem clearList_apply_ne {α : Type*} (q : α → Nat) (l : List α) (w : Nat)
    (h : ∀ c ∈ l, w ≠ q c) : ∀ f : Nat → Bool, clearList q l f w = f w := by
  induction l with
  | nil => intro f; rfl
  | cons c l ih =>
      intro f
      show clearList q l (update f (q c) false) w = f w
      rw [ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc')) (update f (q c) false),
        update_neq f (q c) w false (h c (List.mem_cons_self ..))]

/-- **Every released wire ends in `|0⟩`** — the second half of "the workspace came back clean".
Needs distinctness: without it a later cell could re-write an earlier cell's released wire. -/
theorem clearList_apply_mem {α : Type*} (q : α → Nat) :
    ∀ (l : List α), l.Pairwise (fun c c' => q c ≠ q c') →
      ∀ (c : α), c ∈ l → ∀ f : Nat → Bool, clearList q l f (q c) = false := by
  intro l
  induction l with
  | nil => intro _ c hc; exact absurd hc (List.not_mem_nil)
  | cons c₀ l ih =>
      intro hpw c hc f
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hc with rfl | hc'
      · show clearList q l (update f (q c) false) (q c) = false
        rw [clearList_apply_ne q l (q c) (fun c' hc' => hhead c' hc') (update f (q c) false),
          update_eq f (q c) false]
      · exact ih htail c hc' _

/-- **★★★★★★ THE LAW.**  An ordered sweep of measured uncomputes clears exactly its own wires and
does nothing else — coherently, through every measurement.

⚠ Read `horder` in the direction it is written: `c` runs BEFORE `c'`, and the conclusion is that
`c'`'s predicate cannot see `c`'s released wire.  The converse — `c`'s predicate reading `c'`'s wire
— is ALLOWED, and is what the shipped descending release actually does. -/
theorem sweep_clears_ordered {α ι : Type*} (q : α → Nat) (P : α → BaseUCom dim)
    (φ : α → (Nat → Bool) → Bool) (s : Finset ι) (a : ι → ℂ) :
    ∀ (l : List α) (g : ι → Nat → Bool),
      (∀ c ∈ l, q c < dim) →
      (∀ c ∈ l, ∀ f : Nat → Bool, uc_eval (P c) * f_to_vec dim f
          = (if φ c f then (-1 : ℂ) else 1) • f_to_vec dim f) →
      (∀ c ∈ l, ∀ (f : Nat → Bool) (v : Bool), φ c (update f (q c) v) = φ c f) →
      l.Pairwise (fun c c' => q c ≠ q c') →
      l.Pairwise (fun c c' => ∀ (f : Nat → Bool) (v : Bool), φ c' (update f (q c) v) = φ c' f) →
      (∀ c ∈ l, ∀ i ∈ s, g i (q c) = φ c (g i)) →
      c_eval (listProd (fun c => measBitUncompute dim (q c) (P c)) l)
          ((∑ i ∈ s, a i • f_to_vec dim (g i)) * (∑ i ∈ s, a i • f_to_vec dim (g i))ᴴ)
        = (∑ i ∈ s, a i • f_to_vec dim (clearList q l (g i)))
            * (∑ i ∈ s, a i • f_to_vec dim (clearList q l (g i)))ᴴ := by
  intro l
  induction l with
  | nil => intro g _ _ _ _ _ _; rfl
  | cons c l ih =>
      intro g hq hP hself hdist horder hbit
      obtain ⟨hdh, hdt⟩ := List.pairwise_cons.mp hdist
      obtain ⟨hoh, hot⟩ := List.pairwise_cons.mp horder
      have hcmem : c ∈ c :: l := List.mem_cons_self ..
      have hmem : ∀ c' ∈ l, c' ∈ c :: l := fun c' h => List.mem_cons_of_mem c h
      rw [listProd_cons_at _ c l]
      -- The head cell fires: it clears its own wire and preserves every coefficient.
      rw [measBitUncompute_perfect (q c) (hq c hcmem) (P c) (φ c) (hP c hcmem) (hself c hcmem)
        s a g (hbit c hcmem)]
      -- …and the tail is the induction hypothesis on the REWRITTEN family.
      exact ih (fun i => update (g i) (q c) false)
        (fun c' hc' => hq c' (hmem c' hc'))
        (fun c' hc' => hP c' (hmem c' hc'))
        (fun c' hc' => hself c' (hmem c' hc'))
        hdt hot
        (fun c' hc' i hi => by
          show update (g i) (q c) false (q c') = φ c' (update (g i) (q c) false)
          rw [update_neq (g i) (q c) (q c') false (Ne.symm (hdh c' hc')),
            hoh c' hc' (g i) false]
          exact hbit c' (hmem c' hc') i hi)

/-! ## §3. ★★★★★ THE COMPOSITE IS THE IDENTITY ON THE ADDRESS REGISTER

§2 says what the output family IS.  §3 reads off the two facts that make it an identity claim, and
keeps them apart on purpose — see the header. -/

/-- **★★★★★ HALF ONE — NOTHING OFF THE RELEASED SET MOVED.**

For every branch `i` of the superposition and every wire `w` the sweep does not release, the output
family agrees with the input family at `w`.  Combined with §2 — whose right-hand side carries the
SAME coefficients `a i` — this is "the channel is the identity on the address register": no wire
value changed, no amplitude changed, no cross-branch coherence was lost. -/
theorem sweep_fixes_off_support {α ι : Type*} (q : α → Nat) (l : List α)
    (g : ι → Nat → Bool) (w : Nat) (hw : ∀ c ∈ l, w ≠ q c) :
    ∀ i : ι, clearList q l (g i) w = g i w :=
  fun i => clearList_apply_ne q l w hw (g i)

/-- **★★★★★ HALF TWO — EVERY RELEASED WIRE CAME BACK `|0⟩`.** -/
theorem sweep_releases_its_own_wires {α ι : Type*} (q : α → Nat) (l : List α)
    (hdist : l.Pairwise (fun c c' => q c ≠ q c')) (g : ι → Nat → Bool) (c : α) (hc : c ∈ l) :
    ∀ i : ι, clearList q l (g i) (q c) = false :=
  fun i => clearList_apply_mem q l hdist c hc (g i)

/-! ## §3b. THE `CZ` FORM — §2 with the release's own correction

`PhaseLayerSemantics.ppRelease_hP` / `ppRelease_hphi` discharge §2's two correction obligations for
Gidney's `CZ` fixup, so at the release the law's hypotheses are pure LAYOUT plus `hbit`. -/

/-- **★★★★★ §2, SPECIALISED TO THE `CZ` CORRECTION.**  Every hypothesis except `hbit` is a statement
about wire indices only. -/
theorem sweep_cz_clears_ordered {α ι : Type*} (q lo hi : α → Nat) (s : Finset ι) (a : ι → ℂ)
    (l : List α) (g : ι → Nat → Bool)
    (hq : ∀ c ∈ l, q c < dim) (hlo : ∀ c ∈ l, lo c < dim) (hhi : ∀ c ∈ l, hi c < dim)
    (hne : ∀ c ∈ l, lo c ≠ hi c)
    (hql : ∀ c ∈ l, lo c ≠ q c) (hqh : ∀ c ∈ l, hi c ≠ q c)
    (hdist : l.Pairwise (fun c c' => q c ≠ q c'))
    (horder : l.Pairwise (fun c c' => lo c' ≠ q c ∧ hi c' ≠ q c))
    (hbit : ∀ c ∈ l, ∀ i ∈ s, g i (q c) = (g i (lo c) && g i (hi c))) :
    c_eval (listProd (fun c => measBitUncompute dim (q c) (BaseUCom.CZ (lo c) (hi c))) l)
        ((∑ i ∈ s, a i • f_to_vec dim (g i)) * (∑ i ∈ s, a i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, a i • f_to_vec dim (clearList q l (g i)))
          * (∑ i ∈ s, a i • f_to_vec dim (clearList q l (g i)))ᴴ :=
  sweep_clears_ordered q (fun c => BaseUCom.CZ (lo c) (hi c)) (fun c f => f (lo c) && f (hi c))
    s a l g hq
    (fun c hc => FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_hP dim
      (lo c) (hi c) (hlo c hc) (hhi c hc) (hne c hc))
    (fun c hc => FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_hphi
      (q c) (lo c) (hi c) (hql c hc) (hqh c hc))
    hdist
    (horder.imp (fun {c c'} h =>
      FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_hphi
        (q c) (lo c') (hi c') h.1 h.2))
    hbit

/-! ## §4. THE SHIPPED RELEASE'S WIRE ARITHMETIC

`PhaseLayerSemantics` names the release's three per-cell wires as `GExpr` evaluations
(`ppWireAt`, `ppCzLoAt`, `ppCzHiAt`).  §4 evaluates them, so §3b's layout hypotheses become plain
arithmetic on `ppBase`, `addrBase` and the layer index — the form in which they can actually be
discharged.  ⚠ Everything here is `rfl`-level structure; nothing is assumed about the layout. -/

/-- A `var` lookup skips a binding for a DIFFERENT name. -/
theorem eval_var_cons_ne (s t : String) (h : (t == s) = false) (v : Nat) (env : VarEnv)
    (aenv : ArrEnv) :
    (GExpr.var s).eval ((t, v) :: env) aenv = (GExpr.var s).eval env aenv := by
  simp [GExpr.eval, List.find?, h]

/-- The workspace base the release measures from. -/
def ppBaseOf (aenv : ArrEnv) (env : VarEnv) : Nat := (GExpr.var "ppBase").eval env aenv

/-- The address base its `CZ` fixup pairs against. -/
def addrBaseOf (aenv : ArrEnv) (env : VarEnv) : Nat := (GExpr.var "addrBase").eval env aenv

open FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics (ppWireAt ppCzLoAt ppCzHiAt)

/-- **The `CZ`'s low operand is the workspace slot `ppBase + S`**, at `S = 1 + m`. -/
theorem ppCzLoAt_eq (aenv : ArrEnv) (env : VarEnv) (off m : Nat) :
    ppCzLoAt aenv env off m = off + (ppBaseOf aenv env + (1 + m)) := by
  show off + ((GExpr.var "ppBase").eval (("S", (1 : Nat) + m) :: env) aenv + (1 + m)) = _
  rw [eval_var_cons_ne "ppBase" "S" rfl]
  rfl

/-- **The measured wire is that slot plus `2 ^ i`** — the release's own index, read off the gadget. -/
theorem ppWireAt_eq (aenv : ArrEnv) (env : VarEnv) (off m : Nat) :
    ppWireAt aenv env off m
      = off + (ppBaseOf aenv env + (1 + m)) + 2 ^ ((GExpr.var "i").eval env aenv) := by
  show off + (((GExpr.var "ppBase").eval (("S", (1 : Nat) + m) :: env) aenv + (1 + m))
    + 2 ^ ((GExpr.var "i").eval (("S", (1 : Nat) + m) :: env) aenv)) = _
  rw [eval_var_cons_ne "ppBase" "S" rfl, eval_var_cons_ne "i" "S" rfl]
  show off + ((ppBaseOf aenv env + (1 + m)) + 2 ^ ((GExpr.var "i").eval env aenv)) = _
  omega

/-- **The `CZ`'s high operand is the address bit `addrBase + i`** — independent of the mask. -/
theorem ppCzHiAt_eq (aenv : ArrEnv) (env : VarEnv) (off m : Nat) :
    ppCzHiAt aenv env off m
      = off + (addrBaseOf aenv env + (GExpr.var "i").eval env aenv) := by
  show off + ((GExpr.var "addrBase").eval (("S", (1 : Nat) + m) :: env) aenv
    + (GExpr.var "i").eval (("S", (1 : Nat) + m) :: env) aenv) = _
  rw [eval_var_cons_ne "addrBase" "S" rfl, eval_var_cons_ne "i" "S" rfl]
  rfl

/-- The layer's own sweep length: `2 ^ i − 1` masks. -/
theorem layerLen_eq (aenv : ArrEnv) (env : VarEnv) :
    (GExpr.pow (.lit 2) (.var "i")).eval env aenv - (GExpr.lit 1).eval env aenv
      = 2 ^ ((GExpr.var "i").eval env aenv) - 1 := rfl

/-! ## §5. ★★★★★ THE SHIPPED LAYER, WELDED — what one `forRange "S"` DOES

§3b is about an abstract cell family; §5 pins it to the term `Circ.toBaseCom` produces for the frozen
`powerProductRelease`'s inner loop, through `PhaseLayerSemantics.ppRelease_layer_channel`.

★ Of §3b's eight obligations, THREE are discharged here from §4's arithmetic alone — the distinctness
of the measured wires, and (twice) the fact that a cell's `CZ` low operand `ppBase + S'` (`S' < 2^i`)
can never be a measured wire `ppBase + S + 2^i` of the same layer.  What remains is the three range
bounds, the address/workspace disjointness (`hne`, `haddr`), and `hbit`.

⚠ Within ONE layer the order condition holds for EVERY pair, so §5 alone does not exercise §2's
order-sensitivity.  §6 does, and §7a is why it has to. -/

open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease (measStep)
open FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics (ppReleaseWire ppReleaseFixup)

/-- **★★★★★★ ONE SHIPPED RELEASE LAYER IS THE IDENTITY ON EVERYTHING IT DOES NOT RELEASE.**

The frozen gadget's inner `forRange "S"` lowers, and its channel maps `∑ᵢ αᵢ|gᵢ⟩` to
`∑ᵢ αᵢ|gᵢ with the layer's `2^i − 1` workspace wires zeroed⟩` — same index set, same coefficients,
every cross-branch coherence intact.

⚠ `hbit` is `powerProduct`'s value invariant at this layer (`ReleaseJoin.ppBody_hbit`), and it is the
one hypothesis that is NOT layout.  §7 shows it is load-bearing. -/
theorem shipped_layer_clears {ι : Type*} (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (s : Finset ι) (a : ι → ℂ) (g : ι → Nat → Bool)
    (hq : ∀ m < 2 ^ ((GExpr.var "i").eval env aenv) - 1, ppWireAt aenv env off m < dim)
    (hlo : ∀ m < 2 ^ ((GExpr.var "i").eval env aenv) - 1, ppCzLoAt aenv env off m < dim)
    (hhi : ∀ m < 2 ^ ((GExpr.var "i").eval env aenv) - 1, ppCzHiAt aenv env off m < dim)
    (hne : ∀ m < 2 ^ ((GExpr.var "i").eval env aenv) - 1,
      ppCzLoAt aenv env off m ≠ ppCzHiAt aenv env off m)
    (haddr : ∀ m < 2 ^ ((GExpr.var "i").eval env aenv) - 1,
      ∀ m' < 2 ^ ((GExpr.var "i").eval env aenv) - 1,
        ppCzHiAt aenv env off m' ≠ ppWireAt aenv env off m)
    (hbit : ∀ m < 2 ^ ((GExpr.var "i").eval env aenv) - 1, ∀ i ∈ s,
      g i (ppWireAt aenv env off m)
        = (g i (ppCzLoAt aenv env off m) && g i (ppCzHiAt aenv env off m))) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim
          (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
            (measStep ppReleaseWire ppReleaseFixup)) env off = some C
      ∧ c_eval C ((∑ i ∈ s, a i • f_to_vec dim (g i)) * (∑ i ∈ s, a i • f_to_vec dim (g i))ᴴ)
        = (∑ i ∈ s, a i • f_to_vec dim
              (clearList (ppWireAt aenv env off)
                (List.range (2 ^ ((GExpr.var "i").eval env aenv) - 1)) (g i)))
          * (∑ i ∈ s, a i • f_to_vec dim
              (clearList (ppWireAt aenv env off)
                (List.range (2 ^ ((GExpr.var "i").eval env aenv) - 1)) (g i)))ᴴ := by
  set iv := (GExpr.var "i").eval env aenv with hiv
  set n := 2 ^ iv - 1 with hn
  have hpow : 0 < 2 ^ iv := Nat.two_pow_pos iv
  -- §4's arithmetic, in the two forms the layout obligations need.
  have hwire : ∀ m, ppWireAt aenv env off m = off + (ppBaseOf aenv env + (1 + m)) + 2 ^ iv :=
    fun m => ppWireAt_eq aenv env off m
  have hlow : ∀ m, ppCzLoAt aenv env off m = off + (ppBaseOf aenv env + (1 + m)) :=
    fun m => ppCzLoAt_eq aenv env off m
  -- (a) distinct masks measure distinct wires.
  have hdist : (List.range n).Pairwise
      (fun m m' => ppWireAt aenv env off m ≠ ppWireAt aenv env off m') := by
    refine List.Pairwise.imp (R := fun m m' => m < m') ?_ List.pairwise_lt_range
    intro m m' hmm'
    rw [hwire m, hwire m']
    omega
  -- (b) ⚠ THE ONE THAT IS NOT TRIVIAL: a `CZ` low operand of THIS layer is never one of its
  --     measured wires, because `S' < 2^i` while every measured wire sits at `S + 2^i`.
  have hlowne : ∀ m' < n, ∀ m, ppCzLoAt aenv env off m' ≠ ppWireAt aenv env off m := by
    intro m' hm' m
    rw [hwire m, hlow m']
    omega
  -- (c) …and a `CZ` high operand is off the workspace entirely — the one genuine layout obligation.
  have horder : (List.range n).Pairwise
      (fun m m' => ppCzLoAt aenv env off m' ≠ ppWireAt aenv env off m
        ∧ ppCzHiAt aenv env off m' ≠ ppWireAt aenv env off m) :=
    List.pairwise_of_forall_mem_list (fun m hm m' hm' =>
      ⟨hlowne m' (List.mem_range.mp hm') m,
       haddr m (List.mem_range.mp hm) m' (List.mem_range.mp hm')⟩)
  obtain ⟨C, hC, hCe⟩ :=
    FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_layer_channel dim aenv env off
      (fun m hm => hlo m hm) (fun m hm => hhi m hm) (fun m hm => hne m hm)
  refine ⟨C, hC, ?_⟩
  rw [congrFun hCe _]
  exact sweep_cz_clears_ordered (ppWireAt aenv env off) (ppCzLoAt aenv env off)
    (ppCzHiAt aenv env off) s a (List.range n) g
    (fun m hm => hq m (List.mem_range.mp hm))
    (fun m hm => hlo m (List.mem_range.mp hm))
    (fun m hm => hhi m (List.mem_range.mp hm))
    (fun m hm => hne m (List.mem_range.mp hm))
    (fun m hm => hlowne m (List.mem_range.mp hm) m)
    (fun m hm => haddr m (List.mem_range.mp hm) m (List.mem_range.mp hm))
    hdist horder
    (fun m hm => hbit m (List.mem_range.mp hm))

/-! ## §6. ★★★★★★ THE WHOLE DESCENDING DOUBLE SWEEP

§5 is one layer, where the order condition happens to hold for every pair.  §6 is the full
`forRangeDown "i" k (forRange "S" 1 (2^i) …)`, where it does NOT — see §7 — and the DESCENDING layer
order is what saves it.

The flat index of the sweep is the pair `(layer, mask)`, enumerated in the order the gadget runs
them: layers descending, masks ascending inside each layer.  `flatCells` is that enumeration and
`flatCells_pairwise_desc` is the order fact everything else is derived from. -/

/-- A `var` lookup finds a binding for its OWN name. -/
theorem eval_var_cons_self (s : String) (v : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var s).eval ((s, v) :: env) aenv = v := by
  simp [GExpr.eval]

theorem ppCzLoAt_layer (aenv : ArrEnv) (env : VarEnv) (off i m : Nat) :
    ppCzLoAt aenv (("i", i) :: env) off m = off + (ppBaseOf aenv env + (1 + m)) := by
  rw [ppCzLoAt_eq]
  show off + ((GExpr.var "ppBase").eval (("i", i) :: env) aenv + (1 + m)) = _
  rw [eval_var_cons_ne "ppBase" "i" rfl]
  rfl

theorem ppWireAt_layer (aenv : ArrEnv) (env : VarEnv) (off i m : Nat) :
    ppWireAt aenv (("i", i) :: env) off m = off + (ppBaseOf aenv env + (1 + m)) + 2 ^ i := by
  rw [ppWireAt_eq]
  show off + ((GExpr.var "ppBase").eval (("i", i) :: env) aenv + (1 + m))
    + 2 ^ ((GExpr.var "i").eval (("i", i) :: env) aenv) = _
  rw [eval_var_cons_ne "ppBase" "i" rfl, eval_var_cons_self "i" i env aenv]
  rfl

theorem ppCzHiAt_layer (aenv : ArrEnv) (env : VarEnv) (off i m : Nat) :
    ppCzHiAt aenv (("i", i) :: env) off m = off + (addrBaseOf aenv env + i) := by
  rw [ppCzHiAt_eq]
  show off + ((GExpr.var "addrBase").eval (("i", i) :: env) aenv
    + (GExpr.var "i").eval (("i", i) :: env) aenv) = _
  rw [eval_var_cons_ne "addrBase" "i" rfl, eval_var_cons_self "i" i env aenv]
  rfl

theorem layerLen_layer (aenv : ArrEnv) (env : VarEnv) (i : Nat) :
    (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
        - (GExpr.lit 1).eval (("i", i) :: env) aenv
      = 2 ^ i - 1 := by
  rw [layerLen_eq, eval_var_cons_self "i" i env aenv]

/-- **THE SWEEP'S FLAT INDEX, IN RUN ORDER** — layers descending, masks ascending inside a layer.
This is exactly the list `FoldAlgebra.forRangeDown_blockProd_congr_of_lt` and
`forRange_blockProd_congr_of_lt` produce for the shipped gadget, flattened by `listProd_flatMap`. -/
def flatCells (k : Nat) : List (Nat × Nat) :=
  (List.range k).reverse.flatMap (fun i => (List.range (2 ^ i - 1)).map (fun m => (i, m)))

/-- Every enumerated cell is a real cell of the sweep. -/
theorem flatCells_mem (k : Nat) {p : Nat × Nat} (h : p ∈ flatCells k) :
    p.1 < k ∧ p.2 < 2 ^ p.1 - 1 := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  exact ⟨List.mem_range.mp (List.mem_reverse.mp hi), List.mem_range.mp hm⟩

/-- **★★★★★ THE ORDER FACT.**  In run order, a later cell's layer is never HIGHER than an earlier
cell's, and within a layer the masks strictly increase.

⇒ This is the whole reason the gadget is correct: §7 shows a cell's phase predicate can read a wire
that some OTHER cell releases, and this is what pins that other cell to be the LATER one. -/
theorem flatCells_pairwise_desc (k : Nat) :
    (flatCells k).Pairwise (fun p p' => p'.1 < p.1 ∨ (p'.1 = p.1 ∧ p.2 < p'.2)) := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun {_ _} h => Or.inr ⟨rfl, h⟩) List.pairwise_lt_range)
  · refine List.pairwise_reverse.mpr (List.Pairwise.imp ?_ List.pairwise_lt_range)
    intro i i' hii' x hx y hy
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m', _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hii'

/-- **★★★★★★ THE SHIPPED `powerProductRelease` MEASURED DOUBLE SWEEP IS THE IDENTITY ON EVERYTHING
IT DOES NOT RELEASE.**

The frozen gadget's `forRangeDown "i" k (forRange "S" 1 (2^i) (measStep …))` lowers, and its channel
maps `∑ᵢ αᵢ|gᵢ⟩` to `∑ᵢ αᵢ|gᵢ with every workspace wire of every layer zeroed⟩` — same index set,
same coefficients, every cross-branch coherence intact through all `∑ᵢ (2^i − 1)` measurements.

★ Of §3b's eight obligations, THREE are discharged here from §6's arithmetic and the DESCENDING order
alone — the measured wires are pairwise distinct, a cell's `CZ` low operand is never a measured wire
of a cell at least as high, and the order condition itself.  What remains is the three range bounds
plus:

  `hcz`   — the workspace slot is not the address bit (pure layout);
  `haddr` — no address bit is a measured workspace wire (pure layout);
  `hbit`  — every workspace wire holds the AND its `CZ` computes (`powerProduct`'s value invariant).

⚠ SCOPE: the MEASURED HALF of the gadget.  `ppRelease_is_a_measStep_sweep` pins this term to the
frozen body's FIRST factor by `rfl`; the trailing Clifford copy-back and `|1⟩`-slot reset are the
other two and are not composed here.

⚠ `hbit` is NOT discharged here and is not layout; §7b shows the conclusion is FALSE without it. -/
theorem shipped_release_sweep_clears {ι : Type*} (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (s : Finset ι) (a : ι → ℂ) (g : ι → Nat → Bool)
    (hq : ∀ p ∈ flatCells ((GExpr.var "k").eval env aenv),
      ppWireAt aenv (("i", p.1) :: env) off p.2 < dim)
    (hlo : ∀ p ∈ flatCells ((GExpr.var "k").eval env aenv),
      ppCzLoAt aenv (("i", p.1) :: env) off p.2 < dim)
    (hhi : ∀ p ∈ flatCells ((GExpr.var "k").eval env aenv),
      ppCzHiAt aenv (("i", p.1) :: env) off p.2 < dim)
    (hcz : ∀ p ∈ flatCells ((GExpr.var "k").eval env aenv),
      ppCzLoAt aenv (("i", p.1) :: env) off p.2 ≠ ppCzHiAt aenv (("i", p.1) :: env) off p.2)
    (haddr : ∀ p ∈ flatCells ((GExpr.var "k").eval env aenv),
      ∀ p' ∈ flatCells ((GExpr.var "k").eval env aenv),
        ppCzHiAt aenv (("i", p'.1) :: env) off p'.2
          ≠ ppWireAt aenv (("i", p.1) :: env) off p.2)
    (hbit : ∀ p ∈ flatCells ((GExpr.var "k").eval env aenv), ∀ i ∈ s,
      g i (ppWireAt aenv (("i", p.1) :: env) off p.2)
        = (g i (ppCzLoAt aenv (("i", p.1) :: env) off p.2)
            && g i (ppCzHiAt aenv (("i", p.1) :: env) off p.2))) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim
          (Circ.forRangeDown "i" (.var "k")
            (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
              (measStep ppReleaseWire ppReleaseFixup))) env off = some C
      ∧ c_eval C ((∑ i ∈ s, a i • f_to_vec dim (g i)) * (∑ i ∈ s, a i • f_to_vec dim (g i))ᴴ)
        = (∑ i ∈ s, a i • f_to_vec dim
              (clearList (fun p : Nat × Nat => ppWireAt aenv (("i", p.1) :: env) off p.2)
                (flatCells ((GExpr.var "k").eval env aenv)) (g i)))
          * (∑ i ∈ s, a i • f_to_vec dim
              (clearList (fun p : Nat × Nat => ppWireAt aenv (("i", p.1) :: env) off p.2)
                (flatCells ((GExpr.var "k").eval env aenv)) (g i)))ᴴ := by
  set k := (GExpr.var "k").eval env aenv with hk
  set q : Nat × Nat → Nat := fun p => ppWireAt aenv (("i", p.1) :: env) off p.2 with hqdef
  set lo : Nat × Nat → Nat := fun p => ppCzLoAt aenv (("i", p.1) :: env) off p.2 with hlodef
  set hi : Nat × Nat → Nat := fun p => ppCzHiAt aenv (("i", p.1) :: env) off p.2 with hhidef
  have hqe : ∀ p : Nat × Nat, q p = off + (ppBaseOf aenv env + (1 + p.2)) + 2 ^ p.1 :=
    fun p => ppWireAt_layer aenv env off p.1 p.2
  have hloe : ∀ p : Nat × Nat, lo p = off + (ppBaseOf aenv env + (1 + p.2)) :=
    fun p => ppCzLoAt_layer aenv env off p.1 p.2
  -- Bounds carried by membership, used repeatedly below.
  have hmb : ∀ p ∈ flatCells k, p.2 + 1 < 2 ^ p.1 := by
    intro p hp
    have h2 : 0 < 2 ^ p.1 := Nat.two_pow_pos p.1
    have := (flatCells_mem k hp).2
    omega
  -- (a) `lo p` is never a measured wire OF ANY CELL WHOSE LAYER IS AT LEAST `p`'s: `S < 2^i`.
  have hlowne : ∀ p' ∈ flatCells k, ∀ p : Nat × Nat, p'.1 ≤ p.1 → lo p' ≠ q p := by
    intro p' hp' p hle
    have h1 := hmb p' hp'
    have h2 : (2 : Nat) ^ p'.1 ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by omega) hle
    rw [hqe p, hloe p']
    omega
  -- (b) distinct cells measure distinct wires.
  have hdist : (flatCells k).Pairwise (fun p p' => q p ≠ q p') := by
    refine List.Pairwise.imp_of_mem ?_ (flatCells_pairwise_desc k)
    intro p p' hp hp' hS
    rw [hqe p, hqe p']
    rcases hS with hlt | ⟨heq, hmlt⟩
    · have h1 := hmb p' hp'
      have h2 : (2 : Nat) ^ (p'.1 + 1) ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (2 : Nat) ^ (p'.1 + 1) = 2 ^ p'.1 + 2 ^ p'.1 := by
        rw [Nat.pow_succ]; omega
      omega
    · rw [heq]; omega
  -- (c) the order condition, where the DESCENDING layer sweep earns its keep.
  have horder : (flatCells k).Pairwise (fun p p' => lo p' ≠ q p ∧ hi p' ≠ q p) := by
    refine List.Pairwise.imp_of_mem ?_ (flatCells_pairwise_desc k)
    intro p p' hp hp' hS
    refine ⟨hlowne p' hp' p ?_, haddr p hp p' hp'⟩
    rcases hS with hlt | ⟨heq, _⟩ <;> omega
  have hmemOf : ∀ i m : Nat, i < k →
      m < (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
            - (GExpr.lit 1).eval (("i", i) :: env) aenv →
      ((i, m) : Nat × Nat) ∈ flatCells k := by
    intro i m hi' hm
    refine List.mem_flatMap.mpr ⟨i, List.mem_reverse.mpr (List.mem_range.mpr hi'), ?_⟩
    exact List.mem_map.mpr ⟨m, List.mem_range.mpr (by rwa [layerLen_layer] at hm), rfl⟩
  obtain ⟨C, hC, hCe⟩ :=
    FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_sweep_channel dim aenv env off
      (fun i hi' m hm => hlo (i, m) (hmemOf i m hi' hm))
      (fun i hi' m hm => hhi (i, m) (hmemOf i m hi' hm))
      (fun i hi' m hm => hcz (i, m) (hmemOf i m hi' hm))
  refine ⟨C, hC, ?_⟩
  rw [congrFun hCe _]
  -- The nested product over (layer, mask) is the flat product over `flatCells`.
  have hnest : blockProd
      (fun i => blockProd
        (fun m => measBitUncompute dim (q (i, m)) (BaseUCom.CZ (lo (i, m)) (hi (i, m))))
        (List.range ((GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
          - (GExpr.lit 1).eval (("i", i) :: env) aenv)))
      (List.range k).reverse
    = listProd (fun i => listProd
        (fun m => measBitUncompute dim (q (i, m)) (BaseUCom.CZ (lo (i, m)) (hi (i, m))))
        (List.range (2 ^ i - 1))) (List.range k).reverse := by
    simp only [layerLen_layer]
    rfl
  rw [hnest, congrFun (listProd_flatMap
    (fun i m => measBitUncompute dim (q (i, m)) (BaseUCom.CZ (lo (i, m)) (hi (i, m))))
    (List.range k).reverse (fun i => List.range (2 ^ i - 1))) _]
  exact sweep_cz_clears_ordered q lo hi s a (flatCells k) g hq hlo hhi hcz
    (fun p hp => hlowne p hp p (Nat.le_refl _))
    (fun p hp => haddr p hp p hp)
    hdist horder hbit

/-! ## §7. ⚠★★★★★★ THE TWO CONTROLS

Both of §6's remaining assumptions are hypotheses a reader is entitled to suspect of being
decorative.  §7 shows neither is. -/

/-! ### §7a. WORD-INDEPENDENCE IS FALSE FOR THE SHIPPED SWEEP — so §2's ORDER really is needed -/

/-- ⚠★★★★★ **A CELL'S PHASE PREDICATE READS A WIRE ANOTHER CELL RELEASES.**

The cell at layer `i = 2`, mask index `m = 2` (i.e. `S = 3`) has its `CZ` low operand on workspace
slot `ppBase + 3` — which is EXACTLY the wire the cell at layer `i = 1`, mask index `m = 0`
(i.e. `S = 1`) measures away, since `1 + 2^1 = 3`.

⇒ The release's phase predicates are NOT word-independent, so
`MeasuredLookupUncompute.measWordUncompute_perfect` cannot be applied to the double sweep at all. -/
theorem phase_predicate_reads_a_later_cells_wire (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ppCzLoAt aenv (("i", 2) :: env) off 2 = ppWireAt aenv (("i", 1) :: env) off 0 := by
  rw [ppCzLoAt_layer, ppWireAt_layer]
  norm_num
  omega

/-- ⚠★★★★★ **…AND THE READER RUNS FIRST.**  In the gadget's own run order the layer-2 cell that
reads slot `ppBase + 3` precedes the layer-1 cell that releases it.

⇒ The collision above is not a defect: it is exactly the configuration §2's `horder` permits and
`measWordUncompute_perfect`'s `hφ` forbids.  Reverse the layer sweep and the gadget breaks. -/
theorem the_reader_runs_before_the_releaser :
    flatCells 3 = [(2, 0), (2, 1), (2, 2), (1, 0)] := rfl

/-- ⚠★★★★★ **THE REFUTATION.**  The word-independence equation `measWordUncompute_perfect` demands
of the layer-2 / mask-2 predicate at the layer-1 / mask-0 wire is FALSE, at the all-ones state. -/
theorem release_phase_is_not_word_independent (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ¬ (∀ (f : Nat → Bool) (v : Bool),
        (update f (ppWireAt aenv (("i", 1) :: env) off 0) v
              (ppCzLoAt aenv (("i", 2) :: env) off 2)
          && update f (ppWireAt aenv (("i", 1) :: env) off 0) v
              (ppCzHiAt aenv (("i", 2) :: env) off 2))
        = (f (ppCzLoAt aenv (("i", 2) :: env) off 2)
            && f (ppCzHiAt aenv (("i", 2) :: env) off 2))) := by
  intro h
  have hbad := h (fun _ => true) false
  rw [← phase_predicate_reads_a_later_cells_wire aenv env off] at hbad
  simp [update] at hbad

/-! ### §7b. ⚠ THE CLEANLINESS CONDITION IS LOAD-BEARING — the ρ at which the identity FAILS

§2's `hbit` says every released wire holds the value its `CZ` computes.  §7b exhibits a two-branch
superposition — one branch clean, one branch NOT — at which the conclusion is false, and it fails in
the physically meaningful way: the two branches survive, but their CROSS TERMS are gone.  The address
register is DEPHASED, which is precisely what "the composite is the identity on the address register"
denies. -/

open FormalRV.Framework.BaseUCom (proj)

/-- **Branch 1 when cleanliness FAILS.**  The measurement leaves the phase `(-1)^{f q}`; the fixup
supplies `(-1)^{φ f}`; when the two disagree the post-state comes back with the OPPOSITE sign.  This
is the mirror of `MeasuredLookupUncompute.measBit_branch1_basis`, and the sign is the whole story. -/
theorem measBit_branch1_basis_flipped {d : Nat} (q : Nat) (hq : q < d)
    (P : BaseUCom d) (φj : (Nat → Bool) → Bool)
    (hP : ∀ f, uc_eval P * f_to_vec d f = (if φj f then (-1 : ℂ) else 1) • f_to_vec d f)
    (hφ : ∀ f v, φj (update f q v) = φj f)
    (f : Nat → Bool) (hf : f q = !(φj f)) :
    uc_eval (BaseUCom.X q : BaseUCom d)
        * (uc_eval P * (proj q d true * (uc_eval (BaseUCom.H q : BaseUCom d) * f_to_vec d f)))
      = (-(Real.sqrt 2 / 2) : ℂ) • f_to_vec d (update f q false) := by
  rw [f_to_vec_H_uc_eval d q hq f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      proj_true_on_f_to_vec d q hq, proj_true_on_f_to_vec d q hq]
  simp only [update_eq, Bool.false_eq_true, if_true, if_false, smul_zero, zero_add]
  rw [Matrix.mul_smul, hP (update f q true), hφ f true]
  rw [Matrix.mul_smul, Matrix.mul_smul, f_to_vec_X_uc_eval d q hq (update f q true)]
  simp only [update_idem, update_eq, Bool.not_true]
  rw [hf, smul_smul]
  cases h : φj f <;> simp

/-- The channel's two branches, kept APART.  `measBitUncompute_pure_step` merges them, which it may
only do when both land on the same vector — exactly what cleanliness buys.  §7b needs the unmerged
form because the whole point is that they land on DIFFERENT vectors. -/
theorem measBitUncompute_split {d : Nat} (q : Nat) (P : BaseUCom d)
    (ψ ψ0 ψ1 : Matrix (Fin (2 ^ d)) (Fin 1) ℂ)
    (h0 : proj q d false * (uc_eval (BaseUCom.H q : BaseUCom d) * ψ) = ψ0)
    (h1 : uc_eval (BaseUCom.X q : BaseUCom d)
            * (uc_eval P * (proj q d true * (uc_eval (BaseUCom.H q : BaseUCom d) * ψ))) = ψ1) :
    c_eval (measBitUncompute d q P) (ψ * ψᴴ) = ψ1 * ψ1ᴴ + ψ0 * ψ0ᴴ := by
  simp only [measBitUncompute, c_eval_useq, c_eval_meas, c_eval_embedU, c_eval_skip]
  rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product (uc_eval (BaseUCom.H q)) ψ,
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product (proj q d true)
        (uc_eval (BaseUCom.H q : BaseUCom d) * ψ),
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product (proj q d false)
        (uc_eval (BaseUCom.H q : BaseUCom d) * ψ),
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product (uc_eval P)
        (proj q d true * (uc_eval (BaseUCom.H q : BaseUCom d) * ψ)),
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product (uc_eval (BaseUCom.X q))
        (uc_eval P * (proj q d true * (uc_eval (BaseUCom.H q : BaseUCom d) * ψ))),
      h0, h1]

/-- The CLEAN branch: the released wire `2` holds `false`, which is the AND of wires `0` and `1`. -/
def cleanBranch : Nat → Bool := fun _ => false

/-- ⚠ The DIRTY branch — the entangled-ancilla state the identity claim breaks on.  Wires `0` and `1`
are both `1`, so the `CZ` fires, but the released wire `2` holds `0`.  `hbit` fails here and nowhere
else. -/
def dirtyBranch : Nat → Bool := fun n => n == 0 || n == 1

/-- ⚠★★ **`hbit` holds on one branch and FAILS on the other** — so the family below violates exactly
one hypothesis of §3b, and every other hypothesis of §3b is pure layout at these numerals. -/
theorem badFamily_violates_only_hbit :
    (cleanBranch 2 = (cleanBranch 0 && cleanBranch 1))
      ∧ ¬ (dirtyBranch 2 = (dirtyBranch 0 && dirtyBranch 1)) := by
  constructor
  · rfl
  · simp [dirtyBranch]

/-- The input superposition `|000⟩ + |011⟩` (little-endian wires `0,1,2`). -/
noncomputable def badIn : Matrix (Fin (2 ^ 3)) (Fin 1) ℂ :=
  f_to_vec 3 cleanBranch + f_to_vec 3 dirtyBranch

/-- What §3b's conclusion would give: the same superposition with wire `2` released. -/
noncomputable def badOut : Matrix (Fin (2 ^ 3)) (Fin 1) ℂ :=
  f_to_vec 3 (update cleanBranch 2 false) + f_to_vec 3 (update dirtyBranch 2 false)

/-- The outcome-0 post-state: the target, weighted. -/
noncomputable def badBranch0 : Matrix (Fin (2 ^ 3)) (Fin 1) ℂ :=
  (Real.sqrt 2 / 2 : ℂ) • badOut

/-- ⚠ The outcome-1 post-state: the SAME two branches, with the dirty one sign-flipped.  Adding the
two outer products therefore cancels the cross terms instead of doubling them. -/
noncomputable def badBranch1 : Matrix (Fin (2 ^ 3)) (Fin 1) ℂ :=
  (Real.sqrt 2 / 2 : ℂ) • f_to_vec 3 (update cleanBranch 2 false)
    + (-(Real.sqrt 2 / 2) : ℂ) • f_to_vec 3 (update dirtyBranch 2 false)

theorem badIn_branch0 :
    proj 2 3 false * (uc_eval (BaseUCom.H 2 : BaseUCom 3) * badIn) = badBranch0 := by
  show proj 2 3 false * (uc_eval (BaseUCom.H 2 : BaseUCom 3)
    * (f_to_vec 3 cleanBranch + f_to_vec 3 dirtyBranch)) = _
  rw [Matrix.mul_add, Matrix.mul_add,
    FormalRV.Shor.MeasuredANDUncompute.measAND_branch0_basis 2 (by omega) cleanBranch,
    FormalRV.Shor.MeasuredANDUncompute.measAND_branch0_basis 2 (by omega) dirtyBranch]
  show _ = (Real.sqrt 2 / 2 : ℂ) • (f_to_vec 3 (update cleanBranch 2 false)
    + f_to_vec 3 (update dirtyBranch 2 false))
  rw [smul_add]

theorem badIn_branch1 :
    uc_eval (BaseUCom.X 2 : BaseUCom 3)
        * (uc_eval (BaseUCom.CZ 0 1 : BaseUCom 3)
          * (proj 2 3 true * (uc_eval (BaseUCom.H 2 : BaseUCom 3) * badIn))) = badBranch1 := by
  have hP := FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_hP 3 0 1
    (by omega) (by omega) (by omega)
  have hφ := FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_hphi 2 0 1
    (by omega) (by omega)
  show uc_eval (BaseUCom.X 2 : BaseUCom 3) * (uc_eval (BaseUCom.CZ 0 1 : BaseUCom 3)
    * (proj 2 3 true * (uc_eval (BaseUCom.H 2 : BaseUCom 3)
      * (f_to_vec 3 cleanBranch + f_to_vec 3 dirtyBranch)))) = _
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    FormalRV.Shor.MeasuredLookupUncompute.measBit_branch1_basis 2 (by omega)
      (BaseUCom.CZ 0 1) (fun f => f 0 && f 1) hP hφ cleanBranch (by rfl),
    measBit_branch1_basis_flipped 2 (by omega)
      (BaseUCom.CZ 0 1) (fun f => f 0 && f 1) hP hφ dirtyBranch (by simp [dirtyBranch])]
  rfl

/-- ⚠★★★★★★ **THE IDENTITY CLAIM IS FALSE WITHOUT CLEANLINESS.**

At the two-branch superposition `|000⟩ + |011⟩` — whose second branch violates `hbit` and nothing
else — the shipped release cell's channel does NOT return `∑ᵢ αᵢ|gᵢ with wire 2 released⟩.  The
witnessing entry is `(0, 6)`: the coherence between the two branches, which the identity claim says
is `1` and which the channel actually returns as `0`.

⇒ `hbit` is load-bearing, and it is load-bearing for coherence, not for the diagonal — every
population is still right.  A cleanliness assumption left undischarged here would not be a technical
gap; it would silently turn a coherent uncompute into a dephasing channel. -/
theorem cleanliness_is_load_bearing :
    c_eval (measBitUncompute 3 2 (BaseUCom.CZ 0 1)) (badIn * badInᴴ) ≠ badOut * badOutᴴ := by
  intro hcon
  rw [measBitUncompute_split 2 (BaseUCom.CZ 0 1) badIn badBranch0 badBranch1
    badIn_branch0 badIn_branch1] at hcon
  -- The two branch vectors, entry by entry, at the clean index `0` and the dirty index `6`.
  have hc0 : f_to_vec 3 (update cleanBranch 2 false) (⟨0, by norm_num⟩ : Fin (2 ^ 3)) 0 = 1 := by
    rw [f_to_vec_apply]
    norm_num [funbool_to_nat, update, cleanBranch]
  have hc6 : f_to_vec 3 (update cleanBranch 2 false) (⟨6, by norm_num⟩ : Fin (2 ^ 3)) 0 = 0 := by
    rw [f_to_vec_apply]
    norm_num [funbool_to_nat, update, cleanBranch]
  have hd0 : f_to_vec 3 (update dirtyBranch 2 false) (⟨0, by norm_num⟩ : Fin (2 ^ 3)) 0 = 0 := by
    rw [f_to_vec_apply]
    norm_num [funbool_to_nat, update, dirtyBranch]
  have hd6 : f_to_vec 3 (update dirtyBranch 2 false) (⟨6, by norm_num⟩ : Fin (2 ^ 3)) 0 = 1 := by
    rw [f_to_vec_apply]
    norm_num [funbool_to_nat, update, dirtyBranch]
  have hentry := congrFun (congrFun hcon (⟨0, by norm_num⟩ : Fin (2 ^ 3)))
    (⟨6, by norm_num⟩ : Fin (2 ^ 3))
  simp only [badBranch0, badBranch1, badOut, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, smul_eq_mul,
    hc0, hc6, hd0, hd6] at hentry
  simp only [mul_one, mul_zero, add_zero, zero_add, star_neg, star_one,
    FormalRV.Shor.MeasuredANDUncompute.star_sqrt2_half, mul_neg,
    FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_self] at hentry
  norm_num at hentry

/-! ## §8. ⚠★★★★★ THE HYPOTHESIS CLASS OF §6 IS JOINTLY INHABITED

`#verify_clean` gates axioms and cannot see vacuity, and §6 carries six hypothesis families at once.
§8 exhibits a SINGLE assignment satisfying all of them, at the frozen program's own window-0 numbers
(`Unlookup/Workspace.envShipped`: `ppBase = 25`, `addrBase = 19`), on a NON-DEGENERATE state — the
released wires all hold `1` going in, so the sweep really has work to do.

⚠ Note what the witness contains: `flatCells 3` has FOUR cells, and among them is the layer-2 /
mask-2 cell whose `CZ` reads slot `28` = the wire the layer-1 / mask-0 cell releases (§7a).  So the
witness exercises the order condition rather than avoiding it. -/

/-- The frozen program's window-0 layout, at the low half's width `k = 3`. -/
def wEnv : VarEnv := [("k", 3), ("ppBase", 25), ("addrBase", 19)]

/-- ⚠ A NON-DEGENERATE state: every workspace slot the sweep touches, and every address bit its
fixups read, holds `1`.  (This is the shape `powerProduct` leaves behind on the all-ones address —
`hbit` then reads `true = true && true` rather than `false = false && _`.) -/
def wG : Nat → Bool :=
  fun w => (Nat.ble 25 w && Nat.ble w 32) || (Nat.ble 19 w && Nat.ble w 21)

theorem flatCells3_cases {p : Nat × Nat} (h : p ∈ flatCells 3) :
    p = (2, 0) ∨ p = (2, 1) ∨ p = (2, 2) ∨ p = (1, 0) := by
  rw [the_reader_runs_before_the_releaser] at h
  simpa using h

/-- ⚠★★★★★★ **ALL SIX HYPOTHESIS FAMILIES OF §6, SIMULTANEOUSLY.**

⇒ `shipped_release_sweep_clears` has content: it is not a theorem whose premises no layout can meet.
Compare `FoldAlgebra.no_universal_growing_wire_bound`, which is what the unbounded form of the
channel column failed on. -/
theorem shipped_sweep_hypotheses_jointly_inhabited :
    (∀ p ∈ flatCells ((GExpr.var "k").eval wEnv []),
        ppWireAt [] (("i", p.1) :: wEnv) 0 p.2 < 64)
    ∧ (∀ p ∈ flatCells ((GExpr.var "k").eval wEnv []),
        ppCzLoAt [] (("i", p.1) :: wEnv) 0 p.2 < 64)
    ∧ (∀ p ∈ flatCells ((GExpr.var "k").eval wEnv []),
        ppCzHiAt [] (("i", p.1) :: wEnv) 0 p.2 < 64)
    ∧ (∀ p ∈ flatCells ((GExpr.var "k").eval wEnv []),
        ppCzLoAt [] (("i", p.1) :: wEnv) 0 p.2 ≠ ppCzHiAt [] (("i", p.1) :: wEnv) 0 p.2)
    ∧ (∀ p ∈ flatCells ((GExpr.var "k").eval wEnv []),
        ∀ p' ∈ flatCells ((GExpr.var "k").eval wEnv []),
          ppCzHiAt [] (("i", p'.1) :: wEnv) 0 p'.2 ≠ ppWireAt [] (("i", p.1) :: wEnv) 0 p.2)
    ∧ (∀ p ∈ flatCells ((GExpr.var "k").eval wEnv []), ∀ _i ∈ ({()} : Finset Unit),
        wG (ppWireAt [] (("i", p.1) :: wEnv) 0 p.2)
          = (wG (ppCzLoAt [] (("i", p.1) :: wEnv) 0 p.2)
              && wG (ppCzHiAt [] (("i", p.1) :: wEnv) 0 p.2))) := by
  have hk : (GExpr.var "k").eval wEnv [] = 3 := rfl
  have hw : ∀ i m : Nat, ppWireAt [] (("i", i) :: wEnv) 0 m = 26 + m + 2 ^ i := by
    intro i m; rw [ppWireAt_layer]; show 0 + (25 + (1 + m)) + 2 ^ i = _; omega
  have hl : ∀ i m : Nat, ppCzLoAt [] (("i", i) :: wEnv) 0 m = 26 + m := by
    intro i m; rw [ppCzLoAt_layer]; show 0 + (25 + (1 + m)) = _; omega
  have hh : ∀ i m : Nat, ppCzHiAt [] (("i", i) :: wEnv) 0 m = 19 + i := by
    intro i m; rw [ppCzHiAt_layer]; show 0 + (19 + i) = _; omega
  rw [hk]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp p' hp' => ?_, fun p hp _ _ => ?_⟩ <;>
    [skip; skip; skip; skip; (rcases flatCells3_cases hp' with rfl | rfl | rfl | rfl); skip] <;>
    rcases flatCells3_cases hp with rfl | rfl | rfl | rfl <;>
    simp only [hw, hl, hh, wG] <;> first | rfl | norm_num

/-- ⚠★★★★★★ **§6, APPLIED.**  Not "its hypotheses are satisfiable" but the theorem itself, at the
witness — the strongest form of anti-vacuity this repo asks for, and the one
`ReleaseJoin.ppRelease_join_witness` sets the precedent for.

⇒ At `dim = 64`, the frozen window-0 layout and a NON-EMPTY index set, the shipped release's measured
double sweep lowers and its channel is the coherent clear. -/
theorem shipped_release_sweep_witness :
    ∃ C : BaseCom 64,
      Circ.toBaseCom [] 64
          (Circ.forRangeDown "i" (.var "k")
            (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
              (measStep ppReleaseWire ppReleaseFixup))) wEnv 0 = some C
      ∧ c_eval C
          ((∑ _i ∈ ({()} : Finset Unit), (1 : ℂ) • f_to_vec 64 wG)
            * (∑ _i ∈ ({()} : Finset Unit), (1 : ℂ) • f_to_vec 64 wG)ᴴ)
        = (∑ _i ∈ ({()} : Finset Unit), (1 : ℂ) • f_to_vec 64
              (clearList (fun p : Nat × Nat => ppWireAt [] (("i", p.1) :: wEnv) 0 p.2)
                (flatCells ((GExpr.var "k").eval wEnv [])) wG))
          * (∑ _i ∈ ({()} : Finset Unit), (1 : ℂ) • f_to_vec 64
              (clearList (fun p : Nat × Nat => ppWireAt [] (("i", p.1) :: wEnv) 0 p.2)
                (flatCells ((GExpr.var "k").eval wEnv [])) wG))ᴴ :=
  shipped_release_sweep_clears 64 [] wEnv 0 ({()} : Finset Unit) (fun _ => 1) (fun _ => wG)
    shipped_sweep_hypotheses_jointly_inhabited.1
    shipped_sweep_hypotheses_jointly_inhabited.2.1
    shipped_sweep_hypotheses_jointly_inhabited.2.2.1
    shipped_sweep_hypotheses_jointly_inhabited.2.2.2.1
    shipped_sweep_hypotheses_jointly_inhabited.2.2.2.2.1
    shipped_sweep_hypotheses_jointly_inhabited.2.2.2.2.2

/-- ⚠★★ **…and the witness sweeps FOUR cells**, so it is not a statement about `Com.cskip`. -/
theorem shipped_release_sweep_witness_is_not_empty :
    (flatCells ((GExpr.var "k").eval wEnv [])).length = 4 := rfl

/-! ## §9. WHAT THIS UNBLOCKS, AND WHAT IT DOES NOT

Stated as a ledger, because this development has a documented history of reading a closed lemma as a
closed column.

**WHAT IS CLOSED.**  `powerProductRelease`'s measured double sweep now has a FUNCTIONAL theorem, not
only a structural one: `shipped_release_sweep_clears` says what it DOES to a state, on layout plus
`hbit` alone.  Before this file the release column stopped at ONE CELL (`ppRelease_cell_perfect`,
`ReleaseJoin.ppRelease_cell_perfect_at_lookup`), and `ReleaseJoin` §4 recorded the sweep as
unattempted.  Nothing else in the tree states it: `SweepDeferral.shipped_sweep_clears_the_word` is
about `ge2021Unlookup`'s `W`-bit output sweep, a different object.

**⚠ WHAT THIS DOES *NOT* CLOSE — the four gadgets are ADVANCED, not unblocked.**  `gLaRunwayAt`,
`gLaRwAtLoaded`, `gMultiplyAddRwLoaded` and `gMultiplicationRwLoaded` are open on the VALUE rail
because they reach measured gadgets and `Circ.applyNat` is blind to `.measure`/`.cif`/`.H`
(`ArithSemanticDischarge` §7).  The measured gadgets they reach are FOUR — `powerProductRelease`,
`ge2021Unlookup`, `unaryQROMSegCoh`, `gExpAllMeasure` — so closing one is one quarter of one leg.
Precisely:

| reached measured gadget | density-rail functional statement |
|---|---|
| `unaryQROMSegCoh` | already had `QROM/CoherentReader.qromXCoh_channel_parametric` |
| `gExpAllMeasure` | already had `CertInstances.gExpAllMeasure_every_cell_clears` |
| `powerProductRelease` | **this file, §6** — measured half, on `hbit` + layout |
| `ge2021Unlookup` | ⚠ STILL OPEN (see 2–3 below) |

**THE RESIDUES, named exactly:**

1. `hbit` AT THE SWEEP LEVEL.  `ReleaseJoin.ppBody_hbit` discharges it for ONE cell from
   `Unlookup/Value.ppBody_and_step`.  §6 needs it at every cell of `flatCells k` simultaneously, on
   the family `powerProduct` actually produces.  That is a VALUE-rail statement and this file does
   not touch the value rail.  §7b proves it cannot simply be dropped.
2. `ge2021Unlookup`'s OWN stages.  This file is about `powerProductRelease`, which `ge2021Unlookup`
   calls twice.  The wrapper's `W`-bit measure/correct/reset sweeps are a different object, covered
   by `Unlookup/SweepDeferral.shipped_sweep_defers` / `shipped_sweep_clears_the_word` — whose three
   correction obligations (`hUproj`/`hUH`/`hUX`, "the correction is supported off the output
   register") remain undischarged for the shipped `maskedPhaseFlips`.
3. THE `.call` BOUNDARY.  `toBaseCom` is `none` on every `.call`, so `ge2021Unlookup`'s five middle
   factors do not lower until `Circ.instantiate` runs.  Composing §6 with the wrapper therefore needs
   `CallFactorsLower`, not more channel algebra.
4. THE GADGET'S OTHER TWO FACTORS.  §6 covers the measured sweep; the Clifford copy-back and the
   `|1⟩`-slot reset are separate and are only characterised structurally
   (`PhaseLayerSemantics.ppRelease_full_channel`).
5. THE FOUR COMPOSITES THEMSELVES.  None of them gains a value or channel spec from this file
   directly; each still needs (1)–(4). -/

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.listProd_cons_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.listProd_flatMap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.clearList_apply_ne
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.clearList_apply_mem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.sweep_clears_ordered
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.sweep_fixes_off_support
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.sweep_releases_its_own_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.sweep_cz_clears_ordered
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.ppWireAt_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.ppCzLoAt_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.ppCzHiAt_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.shipped_layer_clears
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.flatCells_pairwise_desc
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.shipped_release_sweep_clears
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.phase_predicate_reads_a_later_cells_wire
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.the_reader_runs_before_the_releaser
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.release_phase_is_not_word_independent
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.measBit_branch1_basis_flipped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.measBitUncompute_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.badFamily_violates_only_hbit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.cleanliness_is_load_bearing
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.shipped_sweep_hypotheses_jointly_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.shipped_release_sweep_witness
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel.shipped_release_sweep_witness_is_not_empty

end

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel
