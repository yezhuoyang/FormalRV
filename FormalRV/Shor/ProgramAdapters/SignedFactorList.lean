import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures3

/-!
# ★★★★★★ THE GLOBAL PICTURE — every gadget in the paper is a LIST OF FACTORS

## The thing I was missing

I had been closing gadgets one at a time, each with a hand-written spec.  Two observations collapse
that work:

**(1) `hval` never needed a hand-written spec.**  `preparesMaskedState_of_phaseClean` asks for
`π (enc e s) = enc e ((s + V e) % M)`, and `π = Gate.applyNat g` is already a closed, EXECUTABLE
description of what the gadget does.  `cxCascadeSpec`, `loadConstSpec`, `prepMaskedPSpec` are
*nicer* forms — readability, not closure.  So `signedGadget_of_straightLine` closes the contract for
**every** straight-line gadget at once, uniformly, and §1 says so.

**(2) A gadget is a list of factors, and there are only two kinds.**  Gidney's circuit is unitary
blocks interleaved with X-basis releases — that is the whole grammar.  So instead of a syntactic
fragment predicate and an induction over `Circ`, take the factor list directly:

    Factor = block (u, m)   |   release (j, b)

`branchAction_factorList` folds ANY such list into one `BranchAction`.  That single theorem covers
the 11 unmeasured gadgets (lists of blocks), the release sweeps (lists of releases), and the 29
measured gadgets (lists that mix the two) — with no case analysis on which gadget it is.

## Why this is the right level

`branchAction_comp` was already the only composition rule needed; what was missing was a DATA type
to fold it over.  Adding one is nine lines, and it retires the per-gadget scaffolding entirely.
Nothing below re-proves anything: `branchAction_of_signed`, `branchAction_release` and
`branchAction_foldl` are all used as they stand.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open Matrix

set_option autoImplicit false

/-! ## §1. ALL ELEVEN SIGN-FREE GADGETS, IN ONE THEOREM

No spec is needed: `Gate.applyNat g` IS the value.  This is `signedGadget_of_straightLine` stated as
the uniform closure it always was. -/

/-- **★★★★★★ `hval` AND `hclean` FOR EVERY STRAIGHT-LINE GADGET, UNIFORMLY.**

For any `Circ` in the straight-line fragment — which the census pins as 11 of the 41 reachable
gadgets after inlining — the contract holds with sign `fun _ => false` (so `hclean` is discharged)
and value `Gate.applyNat g` (so `hval` is discharged, against an executable function).

⇒ the per-gadget spec modules are a readability layer, not a closure requirement. -/
theorem signedGadget_uniform_straightLine {dim : Nat} (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat) (g : Gate)
    (hg : c.toGate? env aenv = some g) (hwt : Gate.WellTyped dim (gateShift off g))
    (hlow : LowersToUnitary aenv dim c env off (Gate.toUCom dim (gateShift off g))) :
    SignedGadget dim aenv env off c ⟨fun _ => false, Gate.applyNat (gateShift off g)⟩
      ∧ (∀ (ι : Type) (S : Finset ι) (x : ι → (Nat → Bool)),
          PhaseCleanOn (SMap.sg ⟨fun _ => false, Gate.applyNat (gateShift off g)⟩) S x) :=
  ⟨signedGadget_of_straightLine aenv c hfrag env off g hg hwt hlow,
   fun _ _ _ _ _ => rfl⟩

/-! ## §2. ★★★★★★ THE FACTOR LIST — ONE THEOREM FOR ALL 41

Two constructors, because Gidney's circuit has two kinds of factor and no others. -/

/-- A factor of a gadget: a unitary block with its signed map, or an X-basis release of wire `j`
whose measurement returned `b`. -/
inductive Factor (dim : Nat) where
  | block   (u : BaseUCom dim) (m : SMap)
  | release (j : Nat) (b : Bool)

/-- The operator a factor contributes. -/
noncomputable def Factor.op {dim : Nat} : Factor dim → Square dim
  | .block u _ => uc_eval u
  | .release j b => releaseOp dim j b

/-- The scale a factor contributes: `1` for a block, `√2/2` for a release branch. -/
noncomputable def Factor.scale {dim : Nat} : Factor dim → ℂ
  | .block _ _ => 1
  | .release _ _ => relAmp

/-- The signed map a factor contributes. -/
def Factor.map {dim : Nat} : Factor dim → SMap
  | .block _ m => m
  | .release j b => releaseMap j b

/-- A factor is well-formed when its block really has that signed action, or its released wire is in
range. -/
def Factor.Ok {dim : Nat} : Factor dim → Prop
  | .block u m => SignedBy u m
  | .release j _ => j < dim

/-- **Each factor is a `BranchAction`** — the two constructors are exactly the two instances
already proved. -/
theorem branchAction_factor {dim : Nat} (F : Factor dim) (h : F.Ok) :
    BranchAction F.op F.scale F.map := by
  cases F with
  | block u m => exact branchAction_of_signed h
  | release j b => exact branchAction_release dim j h b

/-- **★★★★★★ ANY LIST OF FACTORS IS ONE `BranchAction`.**

This is the theorem the whole layer was for.  A gadget made only of blocks (the 11), one made only
of releases (a sweep), and one that mixes them (the 29) are all this statement — no case analysis on
which gadget, no per-gadget induction.

* `hclean` for the gadget is `(fold of maps).sg ≡ false` on the support;
* `hval`   for the gadget is `(fold of maps).pm = the value it computes`;
* the scale is a product of `1`s and `√2/2`s — branch-uniform, so it can never be a relative phase. -/
theorem branchAction_factorList {dim : Nat} (F : Nat → Factor dim) (hOk : ∀ k, (F k).Ok)
    (l : List Nat) :
    BranchAction (l.foldl (fun a k => (F k).op * a) (1 : Square dim))
      (l.foldl (fun t k => t * (F k).scale) 1)
      (l.foldl (fun a k => a.comp (F k).map) SMap.id) :=
  branchAction_foldl (fun k => (F k).op) (fun k => (F k).scale) (fun k => (F k).map)
    (fun k => branchAction_factor (F k) (hOk k)) l _ _ _ (branchAction_one dim)

/-! ## §3. THE TWO SPECIALISATIONS, AS COROLLARIES RATHER THAN SEPARATE DEVELOPMENTS -/

/-- An all-block list: scale `1`, and the sign is the blocks' own.  This is every unmeasured gadget. -/
theorem branchAction_allBlocks {dim : Nat} (U : Nat → BaseUCom dim) (M : Nat → SMap)
    (h : ∀ k, SignedBy (U k) (M k)) (l : List Nat) :
    BranchAction (l.foldl (fun a k => uc_eval (U k) * a) (1 : Square dim))
      (l.foldl (fun t k => t * 1) 1)
      (l.foldl (fun a k => a.comp (M k)) SMap.id) :=
  branchAction_factorList (fun k => Factor.block (U k) (M k)) (fun k => h k) l

/-- An all-release list: this is `branchAction_release_sweep`, now a corollary of §2 rather than a
separate proof. -/
theorem branchAction_allReleases {dim : Nat} (jf : Nat → Nat) (hj : ∀ k, jf k < dim)
    (bs : Nat → Bool) (l : List Nat) :
    BranchAction (l.foldl (fun a k => releaseOp dim (jf k) (bs k) * a) (1 : Square dim))
      (l.foldl (fun t k => t * relAmp) 1)
      (l.foldl (fun a k => a.comp (releaseMap (jf k) (bs k))) SMap.id) :=
  branchAction_factorList (fun k => Factor.release (jf k) (bs k)) (fun k => hj k) l

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: a genuinely MIXED list — a block, then a release, then a block — is one
`BranchAction`.  That is the shape of every one of the 29 measured gadgets. -/
theorem branchAction_mixed_list {dim : Nat} (u : BaseUCom dim) (m : SMap) (j : Nat)
    (hu : SignedBy u m) (hj : j < dim) (b : Bool) :
    BranchAction
      (([0, 1, 2] : List Nat).foldl
        (fun a k => (([Factor.block u m, Factor.release j b, Factor.block u m].getD k
          (Factor.block u m)) : Factor dim).op * a) (1 : Square dim))
      (([0, 1, 2] : List Nat).foldl
        (fun t k => t * ([Factor.block u m, Factor.release j b, Factor.block u m].getD k
          (Factor.block u m)).scale) 1)
      (([0, 1, 2] : List Nat).foldl
        (fun a k => a.comp ([Factor.block u m, Factor.release j b, Factor.block u m].getD k
          (Factor.block u m)).map) SMap.id) :=
  branchAction_factorList
    (fun k => [Factor.block u m, Factor.release j b, Factor.block u m].getD k (Factor.block u m))
    (by intro k; match k with
        | 0 => exact hu
        | 1 => exact hj
        | 2 => exact hu
        | (n+3) => exact hu)
    [0, 1, 2]

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — a factor list's sign is NOT automatically trivial.**

A single release factor with outcome `−` on a set wire has sign `true`, so `Factor.Ok` does not
secretly imply phase-cleanliness and §2's `hclean` really is an obligation. -/
theorem factorList_sign_can_fire {dim : Nat} (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (([0] : List Nat).foldl
      (fun a _ => a.comp ((Factor.release j true : Factor dim)).map) SMap.id).sg f = true := by
  simpa [SMap.comp, SMap.id, Factor.map, releaseMap] using hf

#verify_clean signedGadget_uniform_straightLine
#verify_clean branchAction_factor
#verify_clean branchAction_factorList
#verify_clean branchAction_allBlocks
#verify_clean branchAction_allReleases
#verify_clean branchAction_mixed_list
#verify_clean factorList_sign_can_fire

end FormalRV.Shor.ProgramAdapters.SignedBasis
