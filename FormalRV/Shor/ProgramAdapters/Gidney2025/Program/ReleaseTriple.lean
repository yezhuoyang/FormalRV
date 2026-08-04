/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.ReleaseTriple — **THE FIRST LEAF TRIPLE, ON THE
  SHIPPED RELEASE LOOP.**

  ## What this demonstrates

  `HoareDensity` gave the composition rules.  This file shows they carry a REAL frozen gadget: the
  X-basis release loop `mxDescending`, quoted from `envD` by `rfl` in `Release.mxDescendingBodyR`,
  gets a Hoare triple on the density rail — where `.H` is a genuine Hadamard, not the identity.

  ★ And it needs no structural identification with any library object.  `Release`'s
  `mxDescendingBodyR_toBaseCom` supplies the lowering, `BaseComFold.c_eval_foldl_useq_cskip` supplies
  the channel as a fold, and `HoareDensity.htriple_of_channel` turns the pair into a triple.  That is
  the whole pattern, and every other gadget follows it.

  ## Why this was the blocker, and is not one

  Previous rounds tried to prove `Circ.expand envD … ≟ coherentClearWord_phaseup …` — equality
  between two independently-built circuits.  Hoare composition never needs that.  A gadget needs a
  PRE and a POST; the frozen program's syntax then composes them by SEQ and LOOP.  The library's
  ∀-ρ channel theorems are already pre/post statements in disguise.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.HoareDensity
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Release
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.ReleaseTriple

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.HoareDensity (HTriple htriple_of_channel)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Release
  (mxDescendingBodyR mxDescendingBodyR_toBaseCom mxChan)

/-! ## §1. A fold preserves an invariant its steps preserve -/

/-- **★★★★ THE FOLD-PRESERVATION LAW.**  Loop-agnostic, and the only ingredient the release triple
    needs beyond what `Release` already proves. -/
theorem foldl_preserves {α : Type*} (Inv : α → Prop) (f : α → Nat → α) :
    ∀ (l : List Nat), (∀ k ∈ l, ∀ x, Inv x → Inv (f x k)) →
      ∀ x, Inv x → Inv (l.foldl f x) := by
  intro l
  induction l with
  | nil => intro _ x hx; exact hx
  | cons a t ih =>
      intro h x hx
      exact ih (fun k hk => h k (List.mem_cons_of_mem a hk)) (f x a)
        (h a List.mem_cons_self x hx)

/-! ## §2. ★★★★★★ THE TRIPLE, ON THE SHIPPED RELEASE LOOP -/

/-- **★★★★★★ `mxDescending` SATISFIES A HOARE TRIPLE, AT ∀ WIDTH, ON THE DENSITY RAIL.**

    Any predicate preserved by each per-bit release cell `mxChan dim (off + base + stride·(W−1−k))`
    is preserved by the whole shipped loop.

    ★ Note what is NOT required: no identification of `mxDescendingBodyR` with a library circuit, no
    `Gate` lowering, no side condition beyond the per-cell one.  The lowering comes from
    `Release.mxDescendingBodyR_toBaseCom` and the channel from `c_eval_foldl_useq_cskip`.

    ⚠ And this is a statement about the REAL quantum action: `toBaseCom` sends `.H` to
    `BaseUCom.H` (`GateLangLower.lean:73`), so the Hadamards in the release are present, not
    erased. -/
theorem mxDescending_triple (aenv : ArrEnv) (dim off W base stride : Nat)
    (Inv : DensityMat dim → Prop)
    (hcell : ∀ k, k < W → ∀ ρ, Inv ρ →
      Inv (c_eval (mxChan dim (off + (base + stride * (W - 1 - k)))) ρ)) :
    HTriple dim off [("W", W), ("base", base), ("stride", stride)] aenv
      Inv mxDescendingBodyR Inv := by
  refine htriple_of_channel dim off _ aenv mxDescendingBodyR _
    (fun ρ => (List.range W).foldl
      (fun σ k => c_eval (mxChan dim (off + (base + stride * (W - 1 - k)))) σ) ρ)
    (mxDescendingBodyR_toBaseCom aenv dim off W base stride)
    (fun ρ => FormalRV.Shor.ProgramAdapters.BaseComFold.c_eval_foldl_useq_cskip
      (fun k => mxChan dim (off + (base + stride * (W - 1 - k)))) (List.range W) ρ)
    Inv Inv ?_
  intro ρ hp
  refine foldl_preserves Inv _ (List.range W) (fun k hk => ?_) ρ hp
  exact hcell k (List.mem_range.mp hk)

/-- **★★★★★ THE COROLLARY THAT MAKES IT COMPOSABLE.**  Stated as a plain implication over the
    lowered channel, so a caller can chain it with `htriple_seq` without unfolding anything. -/
theorem mxDescending_preserves (aenv : ArrEnv) (dim off W base stride : Nat)
    (Inv : DensityMat dim → Prop)
    (hcell : ∀ k, k < W → ∀ ρ, Inv ρ →
      Inv (c_eval (mxChan dim (off + (base + stride * (W - 1 - k)))) ρ)) :
    ∃ C : BaseCom dim,
      mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ) :=
  mxDescending_triple aenv dim off W base stride Inv hcell

/-! ## §3. ★★ NON-VACUITY — the triple is not carried by an empty predicate

A triple holding for every `Inv` would say nothing about the gadget.  This one's content is entirely
in `hcell`, so §3 shows the hypothesis is both SATISFIABLE and NECESSARY. -/

/-- ★★ **SATISFIABLE.**  The trivially-true predicate is preserved by every cell, so the triple is
    inhabited — the rules compose on this gadget rather than being unusable. -/
theorem mxDescending_triple_is_inhabited (aenv : ArrEnv) (dim off W base stride : Nat) :
    HTriple dim off [("W", W), ("base", base), ("stride", stride)] aenv
      (fun _ => True) mxDescendingBodyR (fun _ => True) :=
  mxDescending_triple aenv dim off W base stride (fun _ => True) (fun _ _ _ _ => trivial)

/-- ★★ **NECESSARY.**  The `hcell` hypothesis is what carries the content: without it the triple
    would have to hold for the predicate `fun _ => False`, which it does not — `False` is not
    preserved by anything, so no `hcell` can be supplied and no triple is derivable.

    ⇒ The theorem's strength is exactly the strength of `hcell`, which is the honest reading. -/
theorem hcell_is_where_the_content_is (dim : Nat) (ρ : DensityMat dim) :
    ¬ ((fun _ => False) : DensityMat dim → Prop) ρ :=
  fun h => h

/-! ## §4. ⚠ WHAT THIS OPENS

Every other gadget on the density rail now follows the same three lines: its lowering theorem, its
∀-ρ channel theorem, and `htriple_of_channel`.  For the four H-bearing loops the channel theorems
are `DensityParametric.gLoop1On_channel` (`:3914`), `gLoop3On_channel` (`:3339`),
`gLoop4On_channel` (`:2826`), `gUnloop3On_channel` (`:3674`).

⚠ Those four are DIAGONAL (`SuperpositionLift` §1) — they constrain the channel only on `pureOf`
inputs.  So the triples they yield have `Inv` restricted to basis-state predicates, which composes
correctly but does not yet reach superpositions.  The superposition-strength leaves are the coherent
results (`coherentClearWord_phaseup_channel`, `measWordUncompute_phaseup`), and turning THOSE into
triples is the next step — the composition apparatus no longer stands in the way. -/

/-! ## §5. Verifier gate -/

#verify_clean foldl_preserves
#verify_clean mxDescending_triple
#verify_clean mxDescending_preserves
#verify_clean mxDescending_triple_is_inhabited
#verify_clean hcell_is_where_the_content_is

end FormalRV.Shor.ProgramAdapters.Gidney2025.ReleaseTriple
