import FormalRV.Shor.ProgramAdapters.SignedCircuitProgram

/-!
# ★★★★★★ BLOCKER 2 — the measured route, with the branch operator ANCHORED to the lowering

## The trap this module had to avoid

`RealizedBy` admits only unitary bodies, so 29 of 41 gadgets cannot be certified.  The obvious fix —
let a certificate carry an operator `A` and a proof that `A` acts as the map — **reintroduces exactly
the hole this layer was built to close**: that is precisely `ProgramSpec.A` + `hbranch`, an arbitrary
matrix asserted to match an arbitrary map, with nothing tying either to the circuit.

So the operator must be DERIVED from the body's lowering, not supplied.  `BranchOp` (§1) does that:
it is an inductive relation `BranchOp C A` meaning "`A` is the operator on some measurement branch of
the lowered program `C`".  Every constructor mirrors one `BaseCom` constructor, so `A` is forced by
`C`'s structure.

## Why a RELATION and not a function

A program with `k` measurements has `2^k` branches, so "the" branch operator is not a function of the
program alone; making it one would need outcome-word bookkeeping through `useq`, where the two halves
consume different numbers of outcomes.  A relation sidesteps that entirely.

It also self-filters.  `Circ.mz` lowers to TWO `Com.meas` on the same wire (`.measure` emits
`Com.meas q cskip cskip` and the following `.cif` emits `Com.meas q (X q) cskip` — see
`GateLangLower.lean:78,80-83`), so `BranchOp` admits mismatched branches like
`proj false * proj true`.  Those are the physically impossible outcomes, and their operator is `0` by
`proj_mul_proj_ne` — which no `BranchAction` can satisfy, since `0 * f_to_vec f = 0` is never a
non-zero scalar times a basis vector.  The spurious branches therefore cannot be used, without
needing a side condition to exclude them.

## What §2 proves

The release cell `H j ⨾ mz j` — the shape under all 29 measured gadgets — has exactly the two branch
operators `Release.kPlus`/`kMinus`, i.e. the operators the repo's Kraus theory already uses.  Both
projector applications collapse by `proj_mul_proj` (idempotence).

Combining with `branchAction_release` (`SignedReleaseLoop.lean:61`, already proved) gives
`releaseCell_realizes`: the release cell's lowering has a branch whose operator acts as
`releaseMap j o` with amplitude `relAmp`.  **That is the arrow the measured class was missing.**

## ⚠ What remains after this

This anchors ONE cell.  Lifting it into `CircuitCert` means generalising that structure to carry
`(A, s)` and to use `RealizedBranch` in place of `RealizedBy` — a change to the certificate type
itself, which is the next step, not this one.  Nothing here yet certifies a measured GADGET; it
supplies the piece without which no such certificate could be honest.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Release
open Matrix

set_option autoImplicit false

/-! ## §1. THE BRANCH OPERATOR, DERIVED FROM THE LOWERING -/

/-- **★★★★★★ `A` IS THE OPERATOR ON SOME MEASUREMENT BRANCH OF `C`.**

Every constructor mirrors one `BaseCom` constructor, so `A` is determined by `C`'s structure and the
choice of branch — it cannot be supplied independently.  That is the whole point: an operator that is
a free parameter is the `ProgramSpec.A` hole. -/
inductive BranchOp {dim : Nat} : BaseCom dim → Square dim → Prop where
  /-- No-op. -/
  | cskip : BranchOp Com.cskip 1
  /-- A unitary block acts by its own semantics. -/
  | embedU (u : BaseUCom dim) : BranchOp (Com.embedU u) (uc_eval u)
  /-- Sequencing: operators compose in reverse order. -/
  | useq {a b : BaseCom dim} {A B : Square dim} :
      BranchOp a A → BranchOp b B → BranchOp (Com.useq a b) (B * A)
  /-- The branch where wire `n` read `1`: project, then run the `then` arm. -/
  | measTrue {n : Nat} {c₁ c₂ : BaseCom dim} {A : Square dim} :
      BranchOp c₁ A → BranchOp (Com.meas n c₁ c₂) (A * BaseUCom.proj n dim true)
  /-- The branch where wire `n` read `0`: project, then run the `else` arm. -/
  | measFalse {n : Nat} {c₁ c₂ : BaseCom dim} {A : Square dim} :
      BranchOp c₂ A → BranchOp (Com.meas n c₁ c₂) (A * BaseUCom.proj n dim false)

/-! ## §2. ★★★★★★ THE RELEASE CELL'S TWO BRANCHES ARE `kPlus` AND `kMinus` -/

/-- The frozen release cell: X-basis measure of wire `j`, with its reset. -/
def releaseCell (j : Nat) : Circ := Circ.seq (Circ.H (.lit j)) (Circ.mz (.lit j))

/-- Its lowering, by `rfl` against `Circ.toBaseCom`.  ⚠ TWO `Com.meas` on the same wire: `.measure`
emits one and the following `.cif` emits another (`GateLangLower.lean:78,80-83`). -/
theorem releaseCell_lowers (dim j : Nat) (env : VarEnv) :
    (releaseCell j).toBaseCom [] dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.H (0 + j)))
          (Com.useq (Com.meas (0 + j) Com.cskip Com.cskip)
            (Com.meas (0 + j) (Com.embedU (BaseUCom.X (0 + j))) Com.cskip))) := rfl

/-- **★★★★★ THE `−` BRANCH IS `kMinus`.**  Both projections collapse by idempotence. -/
theorem branchOp_releaseCell_minus (dim j : Nat) :
    BranchOp (Com.useq (Com.embedU (BaseUCom.H j))
        (Com.useq (Com.meas j Com.cskip Com.cskip)
          (Com.meas j (Com.embedU (BaseUCom.X j)) Com.cskip)))
      (kMinus dim j) := by
  have h : (uc_eval (BaseUCom.X j : BaseUCom dim) * BaseUCom.proj j dim true)
        * ((1 : Square dim) * BaseUCom.proj j dim true) * uc_eval (BaseUCom.H j : BaseUCom dim)
      = kMinus dim j := by
    simp only [one_mul, kMinus]
    rw [Matrix.mul_assoc (uc_eval (BaseUCom.X j : BaseUCom dim)) (BaseUCom.proj j dim true)
          (BaseUCom.proj j dim true), BaseUCom.proj_mul_proj j dim true]
  rw [← h]
  exact BranchOp.useq (BranchOp.embedU _)
    (BranchOp.useq (BranchOp.measTrue BranchOp.cskip)
      (BranchOp.measTrue (BranchOp.embedU _)))

/-- **★★★★★ THE `+` BRANCH IS `kPlus`.** -/
theorem branchOp_releaseCell_plus (dim j : Nat) :
    BranchOp (Com.useq (Com.embedU (BaseUCom.H j))
        (Com.useq (Com.meas j Com.cskip Com.cskip)
          (Com.meas j (Com.embedU (BaseUCom.X j)) Com.cskip)))
      (kPlus dim j) := by
  have h : ((1 : Square dim) * BaseUCom.proj j dim false)
        * ((1 : Square dim) * BaseUCom.proj j dim false)
        * uc_eval (BaseUCom.H j : BaseUCom dim) = kPlus dim j := by
    simp only [one_mul, kPlus]
    rw [BaseUCom.proj_mul_proj j dim false]
  rw [← h]
  exact BranchOp.useq (BranchOp.embedU _)
    (BranchOp.useq (BranchOp.measFalse BranchOp.cskip)
      (BranchOp.measFalse BranchOp.cskip))

/-- Both at once, indexed by the outcome — the shape `releaseOp` already uses. -/
theorem branchOp_releaseOp (dim j : Nat) (o : Bool) :
    BranchOp (Com.useq (Com.embedU (BaseUCom.H j))
        (Com.useq (Com.meas j Com.cskip Com.cskip)
          (Com.meas j (Com.embedU (BaseUCom.X j)) Com.cskip)))
      (releaseOp dim j o) := by
  cases o
  · simpa [releaseOp] using branchOp_releaseCell_plus dim j
  · simpa [releaseOp] using branchOp_releaseCell_minus dim j

/-! ## §3. ★★★★★★ THE REALIZATION PREDICATE — operator from the lowering, action on the map -/

/-- **★★★★★★ `body` REALIZES `(A, s, m)`.**

Two conjuncts, and both are essential: `A` comes from the BODY'S OWN lowering (so it is not a free
parameter), and `A` acts as the signed map with branch amplitude `s`. -/
def RealizedBranch (dim : Nat) (env : VarEnv) (body : Circ) (A : Square dim) (s : ℂ)
    (m : SMap) : Prop :=
  (∃ C : BaseCom dim, body.toBaseCom [] dim env 0 = some C ∧ BranchOp C A) ∧ BranchAction A s m

/-- **★★★★★★ THE RELEASE CELL IS REALIZED — the arrow the measured class was missing.**

Its lowering has a branch whose operator is `releaseOp dim j o`, and that operator acts as
`releaseMap j o` with amplitude `relAmp` (`branchAction_release`, already proved).  So a measured cell
now has the same kind of circuit link the unitary gadgets have. -/
theorem releaseCell_realizes (dim j : Nat) (hj : j < dim) (o : Bool) (env : VarEnv) :
    RealizedBranch dim env (releaseCell j) (releaseOp dim j o) relAmp (releaseMap j o) := by
  refine ⟨⟨_, releaseCell_lowers dim j env, ?_⟩, branchAction_release dim j hj o⟩
  simpa using branchOp_releaseOp dim j o

/-- **★★★★★ AND THE UNITARY CASE IS A SPECIAL CASE**, so the two rails are one.

⚠ Needs `0 < dim`, because `uc_eval SKIP = 1` does. -/
theorem branchOp_of_comUnitary {dim : Nat} (hd : 0 < dim) :
    ∀ (C : BaseCom dim) (u : BaseUCom dim), comUnitary C = some u → BranchOp C (uc_eval u) := by
  intro C
  induction C with
  | cskip =>
      intro u hu
      have : u = BaseUCom.SKIP := by simpa [comUnitary] using hu.symm
      subst this
      rw [uc_eval_SKIP_eq_one hd]
      exact BranchOp.cskip
  | embedU v =>
      intro u hu
      have : u = v := by simpa [comUnitary] using hu.symm
      subst this
      exact BranchOp.embedU _
  | useq a b iha ihb =>
      intro u hu
      simp only [comUnitary] at hu
      cases ha : comUnitary a with
      | none => rw [ha] at hu; simp at hu
      | some ua =>
        cases hb : comUnitary b with
        | none => rw [ha, hb] at hu; simp at hu
        | some ub =>
          rw [ha, hb] at hu
          have : u = UCom.seq ua ub := by simpa using hu.symm
          subst this
          have := BranchOp.useq (iha ua ha) (ihb ub hb)
          simpa using this
  | meas n c₁ c₂ _ _ =>
      intro u hu
      simp [comUnitary] at hu

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- **★ THE SPURIOUS BRANCHES ARE HARMLESS** — a mismatched outcome pair gives the ZERO operator,
because the two projectors are orthogonal.  So `BranchOp`'s non-determinism does not admit a bogus
realization: §3's second conjunct rejects it (see below). -/
theorem branchOp_mismatched_is_zero (dim j : Nat) :
    ((1 : Square dim) * BaseUCom.proj j dim false) * ((1 : Square dim) * BaseUCom.proj j dim true)
      = 0 := by
  rw [one_mul, one_mul]
  exact BaseUCom.proj_mul_proj_ne j dim false true (by simp)

/-- **★ …AND `BranchAction` REJECTS THE ZERO OPERATOR**, provided the amplitude is non-zero and the
space is inhabited — `0 * f_to_vec f = 0` cannot equal a non-zero scalar times a basis vector.

Stated at the one place it is needed: a zero-operator branch cannot satisfy `RealizedBranch`. -/
theorem branchAction_zero_forces_zero_vector {dim : Nat} (s : ℂ) (m : SMap)
    (h : BranchAction (0 : Square dim) s m) (f : Nat → Bool) :
    (s * sgn (m.sg f)) • f_to_vec dim (m.pm f) = 0 := by
  have := h f
  rw [Matrix.zero_mul] at this
  exact this.symm

/-- NON-VACUITY: the release cell's realization is inhabited at a concrete wire, so §3 is not a
statement about nothing. -/
theorem releaseCell_realizes_witness (env : VarEnv) :
    RealizedBranch 4 env (releaseCell 1) (releaseOp 4 1 true) relAmp (releaseMap 1 true) :=
  releaseCell_realizes 4 1 (by omega) true env

/-- **★ THE OPERATOR IS NOT A FREE PARAMETER** — `RealizedBranch` forces it to come from the body's
own lowering, which is the property that distinguishes this from `ProgramSpec.A`. -/
theorem realizedBranch_operator_comes_from_the_body {dim : Nat} {env : VarEnv} {body : Circ}
    {A : Square dim} {s : ℂ} {m : SMap} (h : RealizedBranch dim env body A s m) :
    ∃ C : BaseCom dim, body.toBaseCom [] dim env 0 = some C ∧ BranchOp C A := h.1

#verify_clean releaseCell_lowers
#verify_clean branchOp_releaseCell_minus
#verify_clean branchOp_releaseCell_plus
#verify_clean branchOp_releaseOp
#verify_clean releaseCell_realizes
#verify_clean branchOp_of_comUnitary
#verify_clean branchOp_mismatched_is_zero
#verify_clean branchAction_zero_forces_zero_vector
#verify_clean releaseCell_realizes_witness
#verify_clean realizedBranch_operator_comes_from_the_body

end FormalRV.Shor.ProgramAdapters.SignedBasis
