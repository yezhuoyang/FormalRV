import FormalRV.Shor.ProgramAdapters.SignedTraversalCompleteness

/-!
# ★★★★★★ `Circ.foldAll` — TOTAL TRAVERSAL BY CONSTRUCTION: the recursion is not the caller's to write

## ⚠ FIRST, A CORRECTION TO MY OWN HEADLINE

`SignedTraversalCompleteness` measured the shipped `rzCount` at **0 of 25** and I reported that "~10
phase guards rest on them".  That overstated the LIVE impact.  Measured on a guard's ACTUAL input —
`Circ.instantiate envD arrsD 200000 e (gGradientPrep …)`, which is what `Gidney2025Direct.lean:2903`
feeds it — shipped and complete both give **24**, and **zero embeds survive** instantiation there.

The 0-of-25 was on `Circ.expand` output, where loops are still intact.  The guards instantiate first,
which unrolls every loop, so the missing loop arms cost them nothing.

⇒ the defect is **REAL and LATENT**, not live at that guard: the traversals are incomplete, and they
happen to be fed inputs whose missing constructors have already been eliminated.  A guard whose input
retains an embed WOULD lose gates — the per-prime program instantiated is 7 vs 8 — so which guards are
affected is a per-input question I have not settled for all ten.

⚠ "Incomplete traversal" and "wrong guard" are different claims.  Only the first is established.

## The forcing design

A traversal drops a subtree because its author writes the recursion and forgets an arm.  So the fix is
to take the recursion away from them.

`Circ.foldAll` is THE recursion over `Circ`, written once with **one arm per constructor and no
catch-all** — Lean's exhaustiveness checker refuses a version that forgets one, and adding a
constructor to `Circ` breaks this definition and only this definition.  A caller supplies LEAF
handlers; there is no way to express "skip this subtree" because the caller never sees the recursive
positions.

§3 proves it is total: folding with the constant-1 leaf handler counts every leaf, matching an
independent no-catch-all counter.  §4 rebuilds the `Rz` census on it and proves the rebuilt version
agrees with the complete traversal while the shipped one does not.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE ALGEBRA A CALLER SUPPLIES -/

/-- What a traversal is allowed to specify.  ⚠ Note what is ABSENT: any recursive position.  A caller
cannot drop a subtree because a caller never names one. -/
structure LeafOps (α : Type) where
  /-- Result at a constructor with no body. -/
  empty : α
  /-- How sibling results combine. -/
  join : α → α → α
  /-- Called at every BODYLESS constructor, with the accumulated `.embed` offset. -/
  atLeaf : Nat → Circ → α
  /-- Called at each classical/quantum guard (`cif`, `ctrl`), with its offset — so the classical layer
  is visible to every traversal rather than optional. -/
  atGuard : Nat → GExpr → α

/-! ## §2. ★★★★★★ THE ONE RECURSION -/

/-- **★★★★★★ THE ONLY TRAVERSAL OVER `Circ` THIS LAYER EXPOSES.**

One arm per constructor, NO catch-all.  Three consequences:

* a forgotten constructor is a COMPILE ERROR here, not a silent zero at a call site;
* adding a constructor to `Circ` breaks exactly this definition, so the fix is in one place;
* `.embed` offsets are threaded by the recursion, so no caller can be offset-blind.

⚠ `evalOff` is how an offset expression becomes a number — supplied by the caller because it needs the
environment, but APPLIED by the recursion, so it cannot be skipped. -/
def foldAll {α : Type} (ops : LeafOps α) (evalOff : GExpr → Nat) : Nat → Circ → α
  | off, .skip => ops.atLeaf off .skip
  | off, .X q => ops.atLeaf off (.X q)
  | off, .CX a b => ops.atLeaf off (.CX a b)
  | off, .CCX a b c => ops.atLeaf off (.CCX a b c)
  | off, .H q => ops.atLeaf off (.H q)
  | off, .Rz q k => ops.atLeaf off (.Rz q k)
  | off, .measure q c => ops.atLeaf off (.measure q c)
  | off, .prim n a => ops.atLeaf off (.prim n a)
  | off, .call n a m => ops.atLeaf off (.call n a m)
  | off, .cif c b => ops.join (ops.atGuard off c) (foldAll ops evalOff off b)
  | off, .ctrl q b => ops.join (ops.atGuard off q) (foldAll ops evalOff off b)
  | off, .embed o b => foldAll ops evalOff (off + evalOff o) b
  | off, .inv b => foldAll ops evalOff off b
  | off, .seq a b => ops.join (foldAll ops evalOff off a) (foldAll ops evalOff off b)
  | off, .ite _ a b => ops.join (foldAll ops evalOff off a) (foldAll ops evalOff off b)
  | off, .forRange _ _ _ b => foldAll ops evalOff off b
  | off, .forRangeH _ _ _ b => foldAll ops evalOff off b
  | off, .forRangeDown _ _ b => foldAll ops evalOff off b

/-! ## §3. ★★★★★★ THE FOLD IS TOTAL — proved against an independent counter -/

/-- An independent leaf counter, also with no catch-all.  Written separately so §3 is an agreement
between two definitions rather than a restatement of one. -/
def leafCount : Circ → Nat
  | .skip => 1
  | .X _ => 1
  | .CX _ _ => 1
  | .CCX _ _ _ => 1
  | .H _ => 1
  | .Rz _ _ => 1
  | .measure _ _ => 1
  | .prim _ _ => 1
  | .call _ _ _ => 1
  | .cif _ b => 1 + leafCount b
  | .ctrl _ b => 1 + leafCount b
  | .embed _ b => leafCount b
  | .inv b => leafCount b
  | .seq a b => leafCount a + leafCount b
  | .ite _ a b => leafCount a + leafCount b
  | .forRange _ _ _ b => leafCount b
  | .forRangeH _ _ _ b => leafCount b
  | .forRangeDown _ _ b => leafCount b

/-- The counting algebra: one per leaf, one per guard. -/
def countOps : LeafOps Nat where
  empty := 0
  join := (· + ·)
  atLeaf := fun _ _ => 1
  atGuard := fun _ _ => 1

/-- **★★★★★★ THE FOLD VISITS EVERY LEAF.**

Folding with the constant-1 handler reproduces `leafCount` exactly, at every offset.  So no subtree is
skipped — which is the property the shipped `rzCount` lacks and cannot state. -/
theorem foldAll_is_total (evalOff : GExpr → Nat) :
    ∀ (c : Circ) (off : Nat), foldAll countOps evalOff off c = leafCount c := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X _ => intro _; rfl
  | CX _ _ => intro _; rfl
  | CCX _ _ _ => intro _; rfl
  | H _ => intro _; rfl
  | Rz _ _ => intro _; rfl
  | measure _ _ => intro _; rfl
  | prim _ _ => intro _; rfl
  | call _ _ => intro _; rfl
  | cif _ b ih => intro off; simp only [foldAll, leafCount, ih]; rfl
  | ctrl _ b ih => intro off; simp only [foldAll, leafCount, ih]; rfl
  | embed _ b ih => intro off; simp only [foldAll, leafCount, ih]
  | inv b ih => intro off; simp only [foldAll, leafCount, ih]
  | seq a b iha ihb => intro off; simp only [foldAll, leafCount, iha, ihb]; rfl
  | ite _ a b iha ihb => intro off; simp only [foldAll, leafCount, iha, ihb]; rfl
  | forRange _ _ _ b ih => intro off; simp only [foldAll, leafCount, ih]
  | forRangeH _ _ _ b ih => intro off; simp only [foldAll, leafCount, ih]
  | forRangeDown _ _ b ih => intro off; simp only [foldAll, leafCount, ih]

/-- **⚠★★★★★ AND THE SHIPPED-STYLE TRAVERSAL DOES NOT** — a single `Rz` under an embed or a loop is a
leaf the fold reaches and the shipped recursion does not. -/
theorem the_shipped_recursion_is_not_total :
    foldAll countOps (fun _ => 0) 0 (Circ.embed (.lit 5) (Circ.Rz (.lit 0) (.lit 0))) = 1
      ∧ rzCountAsShipped (Circ.embed (.lit 5) (Circ.Rz (.lit 0) (.lit 0))) = 0 := ⟨rfl, rfl⟩

/-! ## §4. ★★★★★★ THE `Rz` CENSUS, REBUILT ON THE FOLD -/

/-- `Rz` sites with their offset-corrected wire — built from `foldAll`, so completeness and offset
threading are inherited rather than re-implemented. -/
def rzSitesVia (evalOff : GExpr → Nat) : Nat → Circ → List Nat :=
  foldAll
    { empty := []
    , join := (· ++ ·)
    , atLeaf := fun off c => match c with | .Rz q _ => [off + evalOff q] | _ => []
    , atGuard := fun _ _ => [] }
    evalOff

/-- **★★★★★★ THE REBUILT CENSUS SEES WHAT THE SHIPPED ONE MISSES.**

Under an embed and under a loop — the two arms `Gidney2025Direct.lean:2844` omits. -/
theorem the_rebuilt_census_sees_the_dropped_gates :
    rzSitesVia eL 0 (Circ.Rz (.lit 2) (.lit 0)) = [2]
      ∧ rzSitesVia eL 0 (Circ.embed (.lit 5) (Circ.Rz (.lit 2) (.lit 0))) = [7]
      ∧ rzSitesVia eL 0 (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.Rz (.lit 2) (.lit 0))) = [2]
      ∧ rzCountAsShipped (Circ.embed (.lit 5) (Circ.Rz (.lit 2) (.lit 0))) = 0
      ∧ rzCountAsShipped (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.Rz (.lit 2) (.lit 0))) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **★★★★★ AND IT AGREES WITH THE COMPLETE COUNT ON THE FROZEN PROGRAM** — 25 sites on the expanded
per-prime program, where the shipped traversal reports 0. -/
theorem rebuilt_census_on_the_frozen_program :
    (rzSitesVia (fun _ => 0) 0 (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0)))).length = 25
      ∧ rzCountAsShipped (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = 0 := ⟨rfl, rfl⟩

/-! ## §5. ⚠ THE HONEST IMPACT -/

/-- **⚠★★★★★★ LATENT, NOT LIVE AT THE GUARD I CHECKED.**

`Gidney2025Direct.lean:2903` feeds `rzSites` a program instantiated at fuel 200000, which unrolls every
loop, and no embed survives there — so shipped and complete both report 24 and that guard is unaffected.

⇒ the traversals ARE incomplete, and the guard I checked is NOT wrong.  Which of the ten consumers is
affected depends on whether its input retains an embed, and I have not settled that for all of them.

Recorded so the fix is understood as removing a latent hazard, not as invalidating existing results. -/
theorem the_guard_input_is_unaffected :
    rzCountAsShipped (Circ.instantiate envD arrsD 200000
        [("gradBits", 24), ("gradBase", 400)]
        (Circ.call "gGradientPrep" [.var "gradBits", .var "gradBase"] MapExpr.idM)) = 24
      ∧ rzCountComplete (Circ.instantiate envD arrsD 200000
        [("gradBits", 24), ("gradBase", 400)]
        (Circ.call "gGradientPrep" [.var "gradBits", .var "gradBase"] MapExpr.idM)) = 24 := ⟨rfl, rfl⟩

#verify_clean foldAll_is_total
#verify_clean the_shipped_recursion_is_not_total
#verify_clean the_rebuilt_census_sees_the_dropped_gates
#verify_clean rebuilt_census_on_the_frozen_program
#verify_clean the_guard_input_is_unaffected

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
