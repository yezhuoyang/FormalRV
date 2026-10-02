/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **SWEEP ALGEBRA — how to lift a PER-BIT channel identity to a WHOLE
  `forRange` sweep, generically.**

  ## Why this exists

  `Circ.toBaseCom` lowers a `Circ.forRange` to a LEFT-NESTED `List.foldl` of `Com.useq`
  (`LeafBridge.toBaseCom_forRange_foldl`).  Every sweep-shaped gadget in this repo therefore arrives
  as such a fold, and every per-bit theorem — `Deferral.deferred_single_wire` is the current example —
  has to be lifted across one.  Nothing in the repo did that.  This module does it once.

  ## The shape

  A shipped measured-uncompute emits its per-bit work in THREE separate sweeps (measure-all,
  correct-all, reset-all) while the theory is stated about ONE fused sweep.  §3's `three_sweeps_fuse`
  is exactly that identity:

      (∏ₖ M k) ⨾ (∏ₖ C k) ⨾ (∏ₖ R k)   ⩮   ∏ₖ (M k ⨾ C k ⨾ R k)

  given (a) the per-bit fusion `M k ⨾ C k ⨾ R k ⩮ F k`, (b) the cross-bit commutations, and (c) the
  indices are pairwise distinct (`List.Nodup`).  ⚠ (c) is not bookkeeping — it is where the LAYOUT
  obligation enters, and `Unlookup/PosDistinct.unlkPos_inj` is what discharges it for this gadget.

  ## Method note

  Everything is proved POINTWISE on density matrices rather than by chaining `c_useq_assoc`.  That is
  not laziness: `c_eval (Com.useq a b) ρ = c_eval b (c_eval a ρ)` holds by `rfl`, so at the pointwise
  level `useq`-associativity is DEFINITIONAL and costs nothing, whereas a `c_equiv`-level chain pays
  an explicit `c_useq_assoc` at every regrouping.  The commutation proofs below are 3–6 lines each as
  a result.
-/
import FormalRV.Core.DensitySem
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseUCom (npar)

set_option autoImplicit false

noncomputable section

variable {dim : Nat}

/-! ## §1. THE BLOCK PRODUCT -/

/-- The sequential product of blocks `f k` for `k` along `l`, LEFT-nested from `cskip` — exactly the
term `LeafBridge.toBaseCom_forRange_foldl` produces for a `Circ.forRange`. -/
def blockProd {α : Type*} (f : α → BaseCom dim) (l : List α) : BaseCom dim :=
  l.foldl (fun a k => Com.useq a (f k)) Com.cskip

/-- Pointwise form of a `c_equiv`, used throughout. -/
theorem at_state {a b : BaseCom dim} (h : c_equiv a b) (ρ : DensityMat dim) :
    c_eval a ρ = c_eval b ρ := congrFun h ρ

/-- **The fold's accumulator factors out.**  This is the lemma that makes `foldl` — which has no
useful recursion equation on the RIGHT — behave like a product. -/
theorem foldl_acc {α : Type*} (f : α → BaseCom dim) (l : List α) :
    ∀ (acc : BaseCom dim) (ρ : DensityMat dim),
      c_eval (l.foldl (fun a k => Com.useq a (f k)) acc) ρ = c_eval (blockProd f l) (c_eval acc ρ) := by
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

/-- **★★★ THE PRODUCT PEELS FROM THE LEFT** — `∏ (k :: l) ⩮ f k ⨾ ∏ l`.

`List.foldl` gives no such equation for free; `foldl_acc` is what buys it. -/
theorem blockProd_cons {α : Type*} (f : α → BaseCom dim) (k : α) (l : List α) :
    c_equiv (blockProd f (k :: l)) (Com.useq (f k) (blockProd f l)) := by
  funext ρ
  show c_eval (l.foldl (fun a k => Com.useq a (f k)) (Com.useq Com.cskip (f k))) ρ = _
  rw [foldl_acc f l (Com.useq Com.cskip (f k)) ρ]
  rfl

/-- The product is congruent in its factors. -/
theorem blockProd_congr (f g : Nat → BaseCom dim) (l : List Nat)
    (h : ∀ k ∈ l, c_equiv (f k) (g k)) :
    c_equiv (blockProd f l) (blockProd g l) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
      funext ρ
      rw [at_state (blockProd_cons f k l) ρ, at_state (blockProd_cons g k l) ρ]
      show c_eval (blockProd f l) (c_eval (f k) ρ) = c_eval (blockProd g l) (c_eval (g k) ρ)
      rw [at_state (h k (List.mem_cons_self ..)) ρ,
        at_state (ih (fun j hj => h j (List.mem_cons_of_mem k hj))) (c_eval (g k) ρ)]

/-- Pointwise peel.  ⚠ Stated separately from `blockProd_cons` because the pointwise right-hand side
must be SYNTACTICALLY `c_eval (blockProd f l) (c_eval (f k) rho)` for later `rw`s to match; the
`c_equiv` form leaves a `Com.useq` in the way even though the two are defeq. -/
theorem blockProd_cons_at (f : Nat → BaseCom dim) (k : Nat) (l : List Nat) (rho : DensityMat dim) :
    c_eval (blockProd f (k :: l)) rho = c_eval (blockProd f l) (c_eval (f k) rho) :=
  at_state (blockProd_cons f k l) rho

/-! ## §2. ★★★★ COMMUTING A BLOCK PAST A WHOLE SWEEP -/

/-- **★★★★ A BLOCK THAT COMMUTES WITH EVERY FACTOR COMMUTES WITH THE PRODUCT.**

This is the workhorse: it turns a per-PAIR commutation (which is what a physical disjointness /
frame argument gives you) into a commutation with an entire `forRange` sweep. -/
theorem blockProd_comm (blk : BaseCom dim) (f : Nat → BaseCom dim) (l : List Nat)
    (hcomm : ∀ k ∈ l, c_equiv (Com.useq blk (f k)) (Com.useq (f k) blk)) :
    c_equiv (Com.useq blk (blockProd f l)) (Com.useq (blockProd f l) blk) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
      funext rho
      show c_eval (blockProd f (k :: l)) (c_eval blk rho)
        = c_eval blk (c_eval (blockProd f (k :: l)) rho)
      rw [blockProd_cons_at f k l (c_eval blk rho), blockProd_cons_at f k l rho]
      rw [show c_eval (f k) (c_eval blk rho) = c_eval blk (c_eval (f k) rho) from
        at_state (hcomm k (List.mem_cons_self ..)) rho]
      exact at_state (ih (fun j hj => hcomm j (List.mem_cons_of_mem k hj))) (c_eval (f k) rho)

/-- Pointwise form of `blockProd_comm`, in the orientation the sweep proof consumes. -/
theorem blockProd_comm_at (blk : BaseCom dim) (f : Nat → BaseCom dim) (l : List Nat)
    (hcomm : ∀ k ∈ l, c_equiv (Com.useq blk (f k)) (Com.useq (f k) blk))
    (rho : DensityMat dim) :
    c_eval (blockProd f l) (c_eval blk rho) = c_eval blk (c_eval (blockProd f l) rho) :=
  at_state (blockProd_comm blk f l hcomm) rho

/-! ## §3. ★★★★★ THREE DEFERRED SWEEPS FUSE INTO ONE

The shipped shape.  `M` is the measurement sweep, `C` the correction sweep, `R` the reset sweep, and
`F k` the fused per-bit channel.  ⚠ `Nodup` is the LAYOUT obligation — without it the head index
could reappear inside the tail and the commutation hypotheses would not apply to it. -/

/-- **★★★★★ MEASURE-ALL ⨾ CORRECT-ALL ⨾ RESET-ALL = THE FUSED PER-BIT SWEEP.**

    (prod_k M k) ⨾ (prod_k C k) ⨾ (prod_k R k)   ⩮   prod_k F k

given the per-bit fusion and the three cross-bit commutation families.  Everything is over the SAME
index list, in the SAME order, which is what the three `Circ.forRange`s of a deferred measured
uncompute emit.

⇒ Instantiated at `Deferral.deferred_single_wire` (for `hfuse`), `Deferral.measBlock_cifU_comm` and
`Deferral.cifU_comm` (for the commutations), and `PosDistinct.unlkPos_inj` (for `Nodup`), this is the
sweep-level statement the shipped unlookup needs. -/
theorem three_sweeps_fuse (M C R F : Nat → BaseCom dim) (l : List Nat) (hnd : l.Nodup)
    (hfuse : ∀ k ∈ l, c_equiv (Com.useq (Com.useq (M k) (C k)) (R k)) (F k))
    (hCM : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' →
      c_equiv (Com.useq (C k) (M k')) (Com.useq (M k') (C k)))
    (hRM : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' →
      c_equiv (Com.useq (R k) (M k')) (Com.useq (M k') (R k)))
    (hRC : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' →
      c_equiv (Com.useq (R k) (C k')) (Com.useq (C k') (R k))) :
    c_equiv (Com.useq (Com.useq (blockProd M l) (blockProd C l)) (blockProd R l))
      (blockProd F l) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
      obtain ⟨hk, hnd'⟩ := List.nodup_cons.mp hnd
      have mem : ∀ j ∈ l, j ∈ k :: l := fun j hj => List.mem_cons_of_mem k hj
      have hkmem : k ∈ k :: l := List.mem_cons_self ..
      have hne : ∀ j ∈ l, k ≠ j := fun j hj e => hk (by rw [e]; exact hj)
      funext rho
      show c_eval (blockProd R (k :: l))
          (c_eval (blockProd C (k :: l)) (c_eval (blockProd M (k :: l)) rho))
        = c_eval (blockProd F (k :: l)) rho
      rw [blockProd_cons_at M k l, blockProd_cons_at C k l, blockProd_cons_at R k l,
        blockProd_cons_at F k l]
      -- Move `C k` right, past the tail measurement sweep.
      rw [← blockProd_comm_at (C k) M l
        (fun j hj => hCM k hkmem j (mem j hj) (hne j hj))]
      -- Move `R k` right, past the tail correction sweep and then the tail measurement sweep.
      rw [← blockProd_comm_at (R k) C l
        (fun j hj => hRC k hkmem j (mem j hj) (hne j hj))]
      rw [← blockProd_comm_at (R k) M l
        (fun j hj => hRM k hkmem j (mem j hj) (hne j hj))]
      -- The head triple fuses, and the tail is the induction hypothesis.
      rw [show c_eval (R k) (c_eval (C k) (c_eval (M k) rho)) = c_eval (F k) rho from
        at_state (hfuse k hkmem) rho]
      exact at_state (ih hnd'
        (fun j hj => hfuse j (mem j hj))
        (fun a ha b hb hab => hCM a (mem a ha) b (mem b hb) hab)
        (fun a ha b hb hab => hRM a (mem a ha) b (mem b hb) hab)
        (fun a ha b hb hab => hRC a (mem a ha) b (mem b hb) hab)) (c_eval (F k) rho)

/-! ## §4. ★★★★★ THE BRIDGE — every `Circ.forRange` IS a `blockProd`

`blockProd` was written to describe the shape `toBaseCom` produces.  §4 records that this is not a
resemblance: `blockProd cell l` is DEFINITIONALLY the right-hand side of
`CircBaseComBridge.toBaseCom_forRange_foldl`, so the two are the same term and the bridge is `exact`.

⇒ **Consequence, and the reason §4 is worth stating at all:** any `forRange` gadget whose per-cell
lowering is known becomes a `blockProd`, and therefore inherits §2's commutation algebra and §3's
three-sweep fusion FOR FREE.  Before §4, each gadget had to re-derive its own bridge by hand — which
is exactly what `SweepDeferral.shipped_measure_sweep_is_blockProd` and its reset twin do, one-off, for
the unlookup alone. -/

/-- **★★★★★ A `forRange`'s DENSITY IMAGE IS A `blockProd` OF ITS CELLS.** -/
theorem toBaseCom_forRange_blockProd (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = some (blockProd cell (List.range (hi.eval env aenv - lo.eval env aenv))) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
    dim aenv env off v lo hi b cell hbody

/-- **★★★ …and the descending form**, which the runway chain and `powerProductRelease` use. -/
theorem toBaseCom_forRangeDown_blockProd (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off = some (cell k)) :
    (Circ.forRangeDown v hi b).toBaseCom aenv dim env off
      = some (blockProd cell (List.range (hi.eval env aenv)).reverse) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeDown_foldl
    dim aenv env off v hi b cell hbody

/-- **★★★★★ A LOOP WHOSE CELLS ARE EACH `c_equiv` TO A TARGET IS `c_equiv` TO THE `blockProd` OF
TARGETS.**

The per-cell hypothesis is the shape every gadget-level channel lemma actually has — "it lowers, and
what it lowers to is equivalent to X" — so this is the rung that turns a per-cell result into a whole
sweep without the caller ever naming the intermediate term.

⇒ Without it a caller must supply `toBaseCom_forRange_blockProd`'s EQUATION, which means naming the
lowered cell explicitly; with it, an `∃`-shaped per-cell channel theorem is enough. -/
theorem forRange_blockProd_congr (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (target : Nat → BaseCom dim)
    (h : ∀ k, ∃ C, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C
              ∧ c_equiv C (target k)) :
    ∃ C : BaseCom dim, (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (blockProd target (List.range (hi.eval env aenv - lo.eval env aenv))) := by
  refine ⟨_, toBaseCom_forRange_blockProd aenv env off v lo hi b
    (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip)
    (fun k => by obtain ⟨C, hC, _⟩ := h k; simp only [hC]; rfl), ?_⟩
  refine blockProd_congr _ _ _ (fun k _ => ?_)
  obtain ⟨C, hC, hE⟩ := h k
  rw [hC]
  exact hE

/-- **★★★ …and the DESCENDING form**, which `powerProductRelease`'s layer sweep uses. -/
theorem forRangeDown_blockProd_congr (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ) (target : Nat → BaseCom dim)
    (h : ∀ k, ∃ C, b.toBaseCom aenv dim ((v, k) :: env) off = some C ∧ c_equiv C (target k)) :
    ∃ C : BaseCom dim, (Circ.forRangeDown v hi b).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (blockProd target (List.range (hi.eval env aenv)).reverse) := by
  refine ⟨_, toBaseCom_forRangeDown_blockProd aenv env off v hi b
    (fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip)
    (fun k => by obtain ⟨C, hC, _⟩ := h k; simp only [hC]; rfl), ?_⟩
  refine blockProd_congr _ _ _ (fun k _ => ?_)
  obtain ⟨C, hC, hE⟩ := h k
  rw [hC]
  exact hE

/-! ## §4b. ⚠★★★★★ THE **BOUNDED** RUNGS — a cell hypothesis only INSIDE the loop's own range

⚠ ADDED 2026-07-31, and the reason is a DEFECT, not a generalisation for its own sake.

§4's two rungs take `h : ∀ k, …`.  A caller whose per-cell channel needs a wire bound — and every
channel theorem does, because `toBaseCom` must place the wire below `dim` — is then forced to assume
that bound at EVERY `k`, including `k` beyond the loop.  When the cell's wire grows with `k` (the
usual case: `ppBase + 1 + m`), `∀ k, wire k < dim` is **UNSATISFIABLE** — take `k := dim`.  The
theorem verifies clean and proves nothing.

That is exactly what happened to `PhaseLayerSemantics`' §6/§7/§8, and it is the same shape as the
`∀ ctrl, ctrl < dim` vacuity retracted from `QROM/Coherent` one session earlier.  `#verify_clean`
gates axioms only and cannot see it; a "the loop is non-empty" control cannot see it either, because
the loop range is not what is empty.

⇒ §4b is the structural fix: the cell hypothesis is quantified over the loop's OWN index range, so a
growing wire bound is satisfiable and the caller's obligation is the one the gadget actually incurs.
§4's unbounded rungs are kept — they are strictly weaker to apply and remain correct.

Both rungs go through `foldl_toBaseCom_of_mem`, which is the honest content: `toBaseCom`'s `forRange`
arm only ever evaluates the body at indices drawn from its own `List.range`, so membership is all the
fold can possibly need. -/

/-- **The fold only ever consults indices it actually visits.**

`Circ.toBaseCom`'s `forRange`/`forRangeDown` arms are both this `foldl`; the body equation is needed
only at `k ∈ l`.  Generalised over the accumulator, which is what makes the induction go. -/
private theorem foldl_toBaseCom_of_mem (aenv : ArrEnv) (off : Nat)
    (idx : Nat → VarEnv) (b : Circ) (cell : Nat → BaseCom dim) :
    ∀ (l : List Nat) (acc : BaseCom dim),
      (∀ k ∈ l, b.toBaseCom aenv dim (idx k) off = some (cell k)) →
      l.foldl
          (fun a k =>
            match a, b.toBaseCom aenv dim (idx k) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none)
          (some acc)
        = some (l.foldl (fun a k => Com.useq a (cell k)) acc) := by
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons k l ih =>
      intro acc h
      show (l.foldl _ (match (some acc : Option (BaseCom dim)),
              b.toBaseCom aenv dim (idx k) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none)) = _
      rw [h k (List.mem_cons_self ..)]
      exact ih (Com.useq acc (cell k)) (fun j hj => h j (List.mem_cons_of_mem k hj))

/-- **★★★★★ THE BOUNDED ASCENDING RUNG** — the cell channel is assumed only for
`k < hi − lo`, i.e. exactly the indices the loop visits. -/
theorem forRange_blockProd_congr_of_lt (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (target : Nat → BaseCom dim)
    (h : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      ∃ C, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C
        ∧ c_equiv C (target k)) :
    ∃ C : BaseCom dim, (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (blockProd target (List.range (hi.eval env aenv - lo.eval env aenv))) := by
  have hmem : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
      b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
        = some ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip) := by
    intro k hk
    obtain ⟨C, hC, _⟩ := h k (List.mem_range.mp hk)
    simp only [hC]; rfl
  refine ⟨_, foldl_toBaseCom_of_mem aenv off
    (fun k => (v, lo.eval env aenv + k) :: env) b
    (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip)
    _ Com.cskip hmem, ?_⟩
  refine blockProd_congr _ _ _ (fun k hk => ?_)
  obtain ⟨C, hC, hE⟩ := h k (List.mem_range.mp hk)
  rw [hC]
  exact hE

/-- **★★★★★ THE BOUNDED DESCENDING RUNG** — the cell channel is assumed only for `k < hi`. -/
theorem forRangeDown_blockProd_congr_of_lt (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ) (target : Nat → BaseCom dim)
    (h : ∀ k, k < hi.eval env aenv →
      ∃ C, b.toBaseCom aenv dim ((v, k) :: env) off = some C ∧ c_equiv C (target k)) :
    ∃ C : BaseCom dim, (Circ.forRangeDown v hi b).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (blockProd target (List.range (hi.eval env aenv)).reverse) := by
  have hlt : ∀ k ∈ (List.range (hi.eval env aenv)).reverse, k < hi.eval env aenv := by
    intro k hk
    exact List.mem_range.mp (List.mem_reverse.mp hk)
  have hmem : ∀ k ∈ (List.range (hi.eval env aenv)).reverse,
      b.toBaseCom aenv dim ((v, k) :: env) off
        = some ((b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip) := by
    intro k hk
    obtain ⟨C, hC, _⟩ := h k (hlt k hk)
    simp only [hC]; rfl
  refine ⟨_, foldl_toBaseCom_of_mem aenv off (fun k => (v, k) :: env) b
    (fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip)
    _ Com.cskip hmem, ?_⟩
  refine blockProd_congr _ _ _ (fun k hk => ?_)
  obtain ⟨C, hC, hE⟩ := h k (hlt k hk)
  rw [hC]
  exact hE

/-- ⚠★★★ **THE NEGATIVE CONTROL — the unbounded rungs' hypothesis really is unsatisfiable for a
growing wire.**

`fun m => off + base + 1 + m < dim` at every `m` is false: `m := dim` breaks it.  This is the exact
predicate shape §4's callers were forced into, stated here so the defect class cannot recur silently.

⇒ A caller of §4 whose cell bound grows with the index has a VACUOUS theorem.  Use §4b. -/
theorem no_universal_growing_wire_bound (dim off base : Nat) :
    ¬ (∀ m : Nat, off + base + 1 + m < dim) := by
  intro h
  exact absurd (h dim) (by omega)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.forRange_blockProd_congr_of_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.forRangeDown_blockProd_congr_of_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.no_universal_growing_wire_bound

/-! ## §5. ★★★★ A UNITARY SWEEP COLLAPSES TO ONE `embedU`

When every cell is a unitary — no measurement in the loop — the whole sweep is a single `Com.embedU`
of the `UCom.seq` fold.  That is the step that puts a loop gadget in contact with the repo's `uc_eval`
theory (`npar`, `uc_eval_npar_H_succ`, and the uniform-superposition results), which knows nothing
about `BaseCom`.

⚠ It does NOT apply to a loop containing `measure`/`cif` — there `blockProd` is irreducibly a channel,
which is the whole point of §2/§3. -/

/-- The product peels from the RIGHT as well, which is the direction `npar` recurses in. -/
theorem blockProd_snoc (f : Nat → BaseCom dim) (l : List Nat) (x : Nat) :
    blockProd f (l ++ [x]) = Com.useq (blockProd f l) (f x) := by
  simp [blockProd, List.foldl_append]

/-- **★★★★ A MEASUREMENT-FREE SWEEP IS EXACTLY `npar`.**

`∏ₖ₌ₙ embedU (u k)  ⦮  embedU (npar n u)`.

⇒ This is the step that puts a loop gadget in contact with the repo's `uc_eval` theory, which knows
nothing about `BaseCom`: `npar_H_well_typed`, `uc_eval_npar_H_succ`, and
`npar_H_kron_zeros_pure_eq_uniform_sum` are all stated about `npar`.

⚠ `0 < dim` is genuinely required — `BaseUCom.SKIP = ID 0` (`QuantumGate.lean:138`), whose `uc_eval`
is the identity matrix only when wire `0` is in range. -/
theorem blockProd_embedU_npar (hd : 0 < dim) (u : Nat → BaseUCom dim) (n : Nat) :
    c_equiv (blockProd (fun k => Com.embedU (u k)) (List.range n))
      (Com.embedU (npar n u)) := by
  induction n with
  | zero =>
      funext ρ
      show ρ = uc_eval (BaseUCom.SKIP : BaseUCom dim) * ρ
        * (uc_eval (BaseUCom.SKIP : BaseUCom dim)).conjTranspose
      rw [show (BaseUCom.SKIP : BaseUCom dim) = BaseUCom.ID 0 from rfl, uc_eval_ID_eq_one hd]
      simp
  | succ n ih =>
      rw [List.range_succ, blockProd_snoc]
      exact c_equiv_trans (c_useq_congr _ _ _ _ ih (c_equiv_refl _))
        (c_equiv_useq_embedU_embedU _ _)

/-! ## §5b. ★★★★★ THE BRIDGE TO `npar` FOR A **CONDITIONAL, DOUBLY-NESTED** SWEEP

⚠ ADDED 2026-07-31.  §5's `blockProd_embedU_npar` requires every cell to be `Com.embedU (u k)` over
`List.range n`.  The shipped `maskedPhaseFlips` is neither: it is a DOUBLY-nested loop whose cells
are `Circ.ite (table bit) (Circ.CZ …) Circ.skip`, so its density image is a nested `blockProd` with
`Com.cskip` factors.  §5b supplies the four missing links, each generic:

  `blockProd_append`  — the product splits along `++` (the `snoc` rule, generalised)
  `blockProd_map`     — reindexing along a map is syntactic `=`, so it rewrites anywhere
  `cskip_c_equiv_embedU_ID` — a `cskip` cell IS an `embedU` cell, so §5 applies after `blockProd_congr`
  `blockProd_nested`  — a nested product over `A × B` IS a flat product over `A * B`, row-major

⇒ With these, the frozen gadget's lowered term reaches `Com.embedU (npar …)`, which is the shape
`PhaseLayerSemantics` §14's mask-tolerant algebra consumes. -/

/-- **★★★★ THE PRODUCT SPLITS ALONG `++`.**  `blockProd_snoc` is the `l₂ = [x]` case. -/
theorem blockProd_append {α : Type*} (f : α → BaseCom dim) (l₁ l₂ : List α) :
    c_equiv (blockProd f (l₁ ++ l₂)) (Com.useq (blockProd f l₁) (blockProd f l₂)) := by
  funext ρ
  show c_eval ((l₁ ++ l₂).foldl (fun a k => Com.useq a (f k)) Com.cskip) ρ = _
  rw [List.foldl_append]
  exact foldl_acc f l₂ (l₁.foldl (fun a k => Com.useq a (f k)) Com.cskip) ρ

/-- **★★★ REINDEXING IS SYNTACTIC.**  Not merely `c_equiv` — the two terms are equal, so this
rewrites under any context. -/
theorem blockProd_map {α β : Type*} (f : β → BaseCom dim) (g : α → β) (l : List α) :
    blockProd f (l.map g) = blockProd (fun k => f (g k)) l := by
  simp [blockProd, List.foldl_map]

/-- A nested product with varying inner lengths is the product over its flattened
index list. This is sequence algebra for the existing channel evaluator. -/
theorem blockProd_flatMap {α β : Type*} (F : α → β → BaseCom dim) (L : List α)
    (Lf : α → List β) :
    c_equiv (blockProd (fun a => blockProd (F a) (Lf a)) L)
      (blockProd (fun p : α × β => F p.1 p.2)
        (L.flatMap (fun a => (Lf a).map (fun b => (a, b))))) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      funext ρ
      rw [at_state (blockProd_cons _ a L) ρ]
      show _ = c_eval (blockProd (fun p : α × β => F p.1 p.2)
        ((Lf a).map (fun b => (a, b)) ++ L.flatMap (fun a => (Lf a).map (fun b => (a, b))))) ρ
      rw [at_state (blockProd_append (fun p : α × β => F p.1 p.2) _ _) ρ]
      show _ = c_eval (blockProd (fun p : α × β => F p.1 p.2)
        (L.flatMap (fun a => (Lf a).map (fun b => (a, b)))))
        (c_eval (blockProd (fun p : α × β => F p.1 p.2) ((Lf a).map (fun b => (a, b)))) ρ)
      rw [blockProd_map (fun p : α × β => F p.1 p.2) (fun b => (a, b)) (Lf a)]
      exact at_state ih _

/-- **★★★ A `cskip` CELL IS AN `embedU` CELL.**  This is all §5 needs to tolerate the `skip` branch
of a table-gated cell: rewrite the cells with `blockProd_congr`, then apply
`blockProd_embedU_npar`. -/
theorem cskip_c_equiv_embedU_ID (hd : 0 < dim) :
    c_equiv (Com.cskip : BaseCom dim) (Com.embedU (BaseUCom.ID 0)) := by
  funext ρ
  show ρ = uc_eval (BaseUCom.ID 0 : BaseUCom dim) * ρ
    * (uc_eval (BaseUCom.ID 0 : BaseUCom dim)).conjTranspose
  rw [uc_eval_ID_eq_one hd]
  simp

/-- **★★★★ …AND AN ENUMERATED PRODUCT IS AN `npar`.**  `blockProd_embedU_npar` at `u ∘ e`. -/
theorem blockProd_embedU_npar_of_enum (hd : 0 < dim) (u : Nat → BaseUCom dim)
    (l : List Nat) (n : Nat) (e : Nat → Nat) (henum : l = (List.range n).map e) :
    c_equiv (blockProd (fun k => Com.embedU (u k)) l)
      (Com.embedU (npar n (fun i => u (e i)))) := by
  subst henum
  rw [blockProd_map]
  exact blockProd_embedU_npar hd (fun i => u (e i)) n

/-- **★★★★★ A NESTED PRODUCT OVER `A × B` IS A FLAT PRODUCT OVER `A * B`** — row-major, i.e.
`a = i / B`, `b = i % B`.

This is the flattening the doubly-nested `maskedPhaseFlips` needs, and it is exactly the indexing
`Unlookup/PhaseSeparation.flattened_cz_in_blocks` proves lands in the two power-product blocks. -/
theorem blockProd_nested (f : Nat → Nat → BaseCom dim) (A B : Nat) (hB : 0 < B) :
    c_equiv (blockProd (fun a => blockProd (f a) (List.range B)) (List.range A))
      (blockProd (fun i => f (i / B) (i % B)) (List.range (A * B))) := by
  induction A with
  | zero => rw [Nat.zero_mul]; rfl
  | succ A ih =>
      -- The tail block, reindexed: cell `A*B + k` of the FLAT product IS cell `k` of row `A`.
      -- ⚠ `blockProd_congr` (membership-scoped), NOT `funext`: the identity `(A*B+k)/B = A` holds
      -- only for `k < B`, which is exactly what `k ∈ List.range B` supplies.
      have hcell : c_equiv (blockProd (fun i => f (i / B) (i % B))
            ((List.range B).map (fun k => A * B + k)))
          (blockProd (f A) (List.range B)) := by
        rw [blockProd_map]
        refine blockProd_congr _ _ _ (fun k hk => ?_)
        have hkB : k < B := List.mem_range.mp hk
        have hcomm : A * B + k = k + B * A := by rw [Nat.add_comm, Nat.mul_comm A B]
        have hdiv : (A * B + k) / B = A := by
          rw [hcomm, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hkB, Nat.zero_add]
        have hmod : (A * B + k) % B = k := by
          rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkB]
        rw [hdiv, hmod]
        exact c_equiv_refl _
      rw [List.range_succ, blockProd_snoc, Nat.succ_mul, List.range_add]
      exact c_equiv_trans (c_useq_congr _ _ _ _ ih hcell.symm)
        (blockProd_append _ _ _).symm

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.forRange_blockProd_congr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.forRangeDown_blockProd_congr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_snoc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_embedU_npar
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_append
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_map
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.cskip_c_equiv_embedU_ID
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_embedU_npar_of_enum
/-- **★★★★★ A MASKED PRODUCT OF `embedU`/`cskip` CELLS IS AN `npar` OF `u`/`SKIP` CELLS.**

The last generic rung of the collapse chain, and the one the frozen `maskedPhaseFlips` needs: its
cells are `Circ.ite (table bit) (Circ.CZ …) Circ.skip`, whose density images are
`if msk i then Com.embedU (CZ …) else Com.cskip`.

⇒ Feeds `PhaseLayerSemantics.czProductMasked_meets_all_three` / `sweep_defers_for_masked_cz_product`
directly: the `if … then u i else SKIP` on the right is exactly the family those consume. -/
theorem blockProd_masked_embedU_npar (hd : 0 < dim) (msk : Nat → Bool)
    (u : Nat → BaseUCom dim) (n : Nat) :
    c_equiv (blockProd (fun i => if msk i then Com.embedU (u i) else Com.cskip) (List.range n))
      (Com.embedU (npar n (fun i => if msk i then u i else (BaseUCom.SKIP : BaseUCom dim)))) := by
  refine c_equiv_trans
    (blockProd_congr _
      (fun i => Com.embedU (if msk i then u i else (BaseUCom.SKIP : BaseUCom dim))) _ ?_)
    (blockProd_embedU_npar hd _ n)
  intro i _
  by_cases hm : msk i
  · simp only [hm, if_true]
    exact c_equiv_refl _
  · simp only [hm, Bool.false_eq_true, if_false]
    exact cskip_c_equiv_embedU_ID hd

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_nested
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_masked_embedU_npar
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.toBaseCom_forRange_blockProd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.toBaseCom_forRangeDown_blockProd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.foldl_acc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_cons
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_flatMap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_congr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.blockProd_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra.three_sweeps_fuse

end

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
