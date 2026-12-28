import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComFF
-- §7 compares the record-aware recogniser with `CircMzFragment.isMx`, which `dFrag` uses.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.ReleaseCells
import FormalRV.Verifier.ProofGate

/-!
# The recorded X-basis release on the feed-forward rail

In the Gidney 2025 program, `gLoop3Step` uses `gidneyModAddBackRec`, which ends with
`H q ⨾ measure q s ⨾ cif s (X q)`, where the slot `s` differs from the wire `q`; this module gives
that cell, `mxAtCell`, its classical-quantum semantics on the feed-forward rail `toBaseComFF`, which
copies the outcome onto a record wire (`toBaseComFF_mxAtCell`). At the vector level the two
post-measurement branches are `(√2/2)|f[q:=0]⟩` and `(−1)^{f q}·(√2/2)|f[q:=1]⟩`, with the sign
named (`h_branch_vector`, `mxAt_named_sign`), and each projected branch is pure with weight `½`
(`h_branch_density`). The main theorem `ff_mxAtCell_records_and_releases` maps `pureOf f` to
`½ • pureOf g + ½ • pureOf (update g rec true)` with `g = update f (off+q) false`, so the branches
differ only in the record wire; `ff_mxAtCell_branchOnRecord` states it after slicing by the record
(`recSlice`). The non-vacuity checks show the hypotheses are jointly satisfiable, the postcondition
depends on the record, and the cell releases the wire (`mxAtCell_hypotheses_inhabited`,
`mxAtCell_postcondition_is_record_dependent`, `ff_mxAtCell_is_not_identity`), and `isMxAt` is a
record-aware recogniser for the shape.

The output is a classical-quantum state, not a mixture: the program keeps the record, which a later
guard reads at slot `s`, so each record branch is subnormalised and pure, and the data label `g` is
the same in both summands. The theorem is an equation, not a bound.

Scope: the statements are about the cell, quantified over `dim`, `recBase`, `off`, `q`, `s` and `f`,
not about the `gLoop3Step` term. The sign is named at the vector level only; on a basis input it is
a global phase within each branch and invisible in `pureOf`, so §4 does not see it, and showing it
on the density rail would need a superposition input. There is no partial trace: that the data
marginal is record-independent is stated only as the shared label off the record wire.
-/

namespace FormalRV.Shor.ProgramAdapters.RecordedRelease

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircBaseComFF
  (toBaseComFF RecBandDisjoint RecBandClear BranchOnRecord branchOnRecord_is_record_dependent
   measWires cifGuardWires)
open Matrix

set_option autoImplicit false

noncomputable section

/-! ## §1. The cell and its feed-forward image

`mxAtCell q s` is the release with the slot named separately from the wire. -/

/-- **The recorded X-basis release.**  `H q ⨾ measure q s ⨾ cif s (X q)` — the slot `s` is a
separate expression from the wire `q`, as in `gidneyModAddBackRec`. -/
def mxAtCell (q s : GExpr) : Circ :=
  Circ.seq (Circ.H q) (Circ.seq (Circ.measure q s) (Circ.cif s (Circ.X q)))

/-- The FF image, by `rfl`.  Read it: the recording `X` targets `recBase + s`, and the guard
    measures `recBase + s`.  Same index — which is the repair
    `CircBaseComFF.toBaseComFF_composite_writes_and_reads_one_record` proves in general. -/
theorem toBaseComFF_mxAtCell (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (q s : GExpr) :
    toBaseComFF aenv dim recBase (mxAtCell q s) env off
      = some (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
          (Com.useq
            (Com.meas (off + q.eval env aenv)
              (Com.embedU (BaseUCom.X (recBase + s.eval env aenv))) Com.cskip)
            (Com.meas (recBase + s.eval env aenv)
              (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip))) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.toBaseComFF_mxAtCell

/-! ## §2. The named sign — the one piece that is not visible on the density rail

The project's standing blocker is that the pair rail's coherence factor is existential.  Here it is
named.  `f_to_vec_H_uc_eval` gives `H|f⟩ = (√2/2)|f[j:=0]⟩ + (−1)^{f j}(√2/2)|f[j:=1]⟩`; projecting
onto outcome `bit` keeps exactly one term, with its sign attached.

This is the deferred phase debt and the record is its receipt: the branch the record marks as `1`
carries `(−1)^{f j}`, and nothing else does. -/

/-- **The post-measurement branch vector, with its sign written down.**  For each outcome
    `bit`, projecting `H|f⟩` gives a named multiple of one basis vector: coefficient `√2/2` on the
    `0` branch, `(−1)^{f j}·√2/2` on the `1` branch. -/
theorem h_branch_vector (dim j : Nat) (hj : j < dim) (f : Nat → Bool) (bit : Bool) :
    proj j dim bit * (uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f)
      = ((if bit then (if f j then (-1 : ℂ) else 1) else 1) * (Real.sqrt 2 / 2 : ℂ))
          • f_to_vec dim (update f j bit) := by
  rw [f_to_vec_H_uc_eval dim j hj f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  cases bit with
  | false =>
      rw [f_to_vec_proj_eq dim j hj false _ (update_eq f j false),
        f_to_vec_proj_neq dim j hj false _ (by rw [update_eq]; simp)]
      simp
  | true =>
      rw [f_to_vec_proj_neq dim j hj true _ (by rw [update_eq]; simp),
        f_to_vec_proj_eq dim j hj true _ (update_eq f j true)]
      simp

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.h_branch_vector

/-- **The phase debt, named.**  Three facts in one statement:

    1. the record-`0` branch vector is `(√2/2)|f[j:=0]⟩` — no sign;
    2. the record-`1` branch vector is `(−1)^{f j}` times `(√2/2)|f[j:=1]⟩` — the sign is an
       explicit `if f j then -1 else 1`, not an existential `∃ ω, |ω| = 1`;
    3. the conditional reset `X j` carries the record-`1` branch's basis vector onto the record-`0`
       branch's basis vector.

    ⇒ Reading 1–3 together: after the cell, the two branches sit on the same data label and differ
    by exactly `(−1)^{f j}`, with the record wire telling you which one you are on. -/
theorem mxAt_named_sign (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    proj j dim false * (uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f)
        = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f j false)
    ∧ proj j dim true * (uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f)
        = (if f j then (-1 : ℂ) else 1)
            • ((Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f j true))
    ∧ uc_eval (BaseUCom.X j : BaseUCom dim) * f_to_vec dim (update f j true)
        = f_to_vec dim (update f j false) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h_branch_vector dim j hj f false]
    simp
  · rw [h_branch_vector dim j hj f true, smul_smul]
    simp
  · rw [f_to_vec_X_uc_eval dim j hj _]
    congr 1
    funext i
    by_cases hi : i = j
    · subst hi; simp [update]
    · simp [update, hi]

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.mxAt_named_sign

/-! ## §3. Each branch is pure and carries weight ½

The density-level consequence of §2.  The sign is gone here: `(k • v)(k • v)ᴴ = |k|² (v vᴴ)` and
`|±√2/2|² = ½` either way.  That is why §2 is stated at the vector level and why item 3 of this file
is not a corollary of item 1. -/

/-- **The projected branch.**  Projecting the post-`H` state onto outcome `bit` gives
    `½ • pureOf (f[j := bit])` — subnormalised (weight ½) and pure (a single basis label). -/
theorem h_branch_density (dim j : Nat) (hj : j < dim) (f : Nat → Bool) (bit : Bool) :
    proj j dim bit * c_eval (Com.embedU (BaseUCom.H j : BaseUCom dim)) (pureOf dim f)
        * (proj j dim bit)ᴴ
      = ((1 : ℂ) / 2) • pureOf dim (update f j bit) := by
  have hs : c_eval (Com.embedU (BaseUCom.H j : BaseUCom dim)) (pureOf dim f)
      = (uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f)
        * (uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f)ᴴ := by
    show uc_eval (BaseUCom.H j : BaseUCom dim) * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
        * (uc_eval (BaseUCom.H j : BaseUCom dim))ᴴ = _
    exact FormalRV.Shor.MeasuredANDUncompute.conj_outer_product _ _
  have hsgn : (if bit then (if f j then (-1 : ℂ) else 1) else 1) = 1
            ∨ (if bit then (if f j then (-1 : ℂ) else 1) else 1) = -1 := by
    cases bit with
    | false => left; rfl
    | true =>
        by_cases h : f j
        · right; simp [h]
        · left; simp [h]
  have hk : ((if bit then (if f j then (-1 : ℂ) else 1) else 1) * (Real.sqrt 2 / 2 : ℂ))
      * star ((if bit then (if f j then (-1 : ℂ) else 1) else 1) * (Real.sqrt 2 / 2 : ℂ))
      = (1 : ℂ) / 2 := by
    rcases hsgn with h | h <;> rw [h]
    · simpa using FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
    · rw [star_mul', star_neg, star_one]
      calc ((-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) * ((-1 : ℂ) * star (Real.sqrt 2 / 2 : ℂ))
          = ((Real.sqrt 2 / 2 : ℂ) * star (Real.sqrt 2 / 2 : ℂ)) * ((-1 : ℂ) * (-1 : ℂ)) := by
            ring
        _ = (1 : ℂ) / 2 := by
            rw [FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star]; ring
  rw [hs, FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
    h_branch_vector dim j hj f bit, FormalRV.Shor.MeasuredANDUncompute.smul_outer_product, hk]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.h_branch_density

/-! ## §4. The main theorem: the classical-quantum semantics of the recorded release

    c_eval C (pureOf f) = ½ • pureOf g  +  ½ • pureOf (update g (recBase+s) true)
                                with  g = update f (off+q) false

* the data label `g` is the same in both summands: the two branches agree everywhere except the
  record wire;
* the wire `off + q` is `false` in both — it is released;
* the record wire `recBase + s` is `false` in the first and `true` in the second — the record
  carries the branch bit;
* each summand has weight ½.

`hclear` (`f (recBase+s) = false`) is the content of `RecBandClear` at this wire. Without it the
recording `X` flips a wire that already read 1, and the record is the negation of the outcome (see
the `#guard`s in `CircBaseComFF` §FF-H.4). `hne` is the content of `RecBandDisjoint` at this wire:
at `off+q = recBase+s` the recording `X` would hit the measured wire itself. -/

/-- **The recorded X-basis release, on the FF rail.**  Two pure, half-weight branches, the
    same data label in both, distinguished by the record wire. -/
theorem ff_mxAtCell_records_and_releases (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q s : GExpr) (f : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + s.eval env aenv < dim)
    (hne : off + q.eval env aenv ≠ recBase + s.eval env aenv)
    (hclear : f (recBase + s.eval env aenv) = false) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (mxAtCell q s) env off = some C
      ∧ c_eval C (pureOf dim f)
          = ((1 : ℂ) / 2) • pureOf dim (update f (off + q.eval env aenv) false)
            + ((1 : ℂ) / 2) • pureOf dim
                (update (update f (off + q.eval env aenv) false)
                  (recBase + s.eval env aenv) true) := by
  refine ⟨_, toBaseComFF_mxAtCell aenv dim recBase off env q s, ?_⟩
  have hrj : ¬ (recBase + s.eval env aenv = off + q.eval env aenv) := fun h => hne h.symm
  -- Stage 1+2: `H` then the recording measurement.
  have hX : c_eval (Com.embedU (BaseUCom.X (recBase + s.eval env aenv)))
        (pureOf dim (update f (off + q.eval env aenv) true))
      = pureOf dim (update (update f (off + q.eval env aenv) true)
          (recBase + s.eval env aenv) true) := by
    refine FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ _ _ ?_
    rw [f_to_vec_X_uc_eval dim _ hrec _]
    congr 1
    funext i
    by_cases hi : i = recBase + s.eval env aenv
    · subst hi; simp [update, hrj, hclear]
    · simp [update, hi]
  have hmid : c_eval (Com.meas (off + q.eval env aenv)
        (Com.embedU (BaseUCom.X (recBase + s.eval env aenv))) Com.cskip)
        (c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv) : BaseUCom dim)) (pureOf dim f))
      = ((1 : ℂ) / 2) • pureOf dim
            (update (update f (off + q.eval env aenv) true) (recBase + s.eval env aenv) true)
        + ((1 : ℂ) / 2) • pureOf dim (update f (off + q.eval env aenv) false) := by
    rw [BaseCom.c_eval_meas, h_branch_density dim _ hq f true, h_branch_density dim _ hq f false,
      BaseCom.c_eval_skip, BaseCom.c_eval_smul, hX]
  -- Stage 3: the guard reads the record wire, and resets the data wire on the `1` branch.
  have hg1 : c_eval (Com.meas (recBase + s.eval env aenv)
        (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)
        (pureOf dim (update (update f (off + q.eval env aenv) true)
          (recBase + s.eval env aenv) true))
      = pureOf dim (update (update f (off + q.eval env aenv) false)
          (recBase + s.eval env aenv) true) := by
    rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
      ite_eq_left (by simp [update])]
    refine FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ _ _ ?_
    rw [f_to_vec_X_uc_eval dim _ hq _]
    congr 1
    funext i
    by_cases hi : i = off + q.eval env aenv
    · subst hi; simp [update, hne]
    · by_cases hk : i = recBase + s.eval env aenv
      · subst hk; simp [update, hrj]
      · simp [update, hi, hk]
  have hg0 : c_eval (Com.meas (recBase + s.eval env aenv)
        (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)
        (pureOf dim (update f (off + q.eval env aenv) false))
      = pureOf dim (update f (off + q.eval env aenv) false) := by
    rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
      ite_eq_right (by simp [update, hrj, hclear])]
    exact BaseCom.c_eval_skip _
  rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq, hmid, BaseCom.c_eval_add,
    BaseCom.c_eval_smul, BaseCom.c_eval_smul, hg1, hg0]
  exact add_comm _ _

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.ff_mxAtCell_records_and_releases

/-! ## §5. The same fact in `BranchOnRecord` form — after slicing by the record

`c_eval` of a
`Com.meas` returns the sum of the two branches (`c_eval` in `FormalRV/Core/DensitySem.lean`), so the
output of §4 is a rank-2 state. A postcondition of the form

    BranchOnRecord dim (recBase+s) A B m (c_eval C (pureOf f))

is therefore false for every `A`, `B`: it asserts that the whole output equals one pure state.  The
record-branch content is recovered by conditioning on the record wire, that is, by conjugation with
its projector. `recSlice` is that conditioning. -/

/-- Conditioning on the record wire reading `bit`: the subnormalised state of that branch. -/
def recSlice (dim w : Nat) (bit : Bool) (ρ : DensityMat dim) : DensityMat dim :=
  proj w dim bit * ρ * (proj w dim bit)ᴴ

theorem recSlice_add (dim w : Nat) (bit : Bool) (ρ σ : DensityMat dim) :
    recSlice dim w bit (ρ + σ) = recSlice dim w bit ρ + recSlice dim w bit σ := by
  simp [recSlice, Matrix.mul_add, Matrix.add_mul]

theorem recSlice_smul (dim w : Nat) (bit : Bool) (k : ℂ) (ρ : DensityMat dim) :
    recSlice dim w bit (k • ρ) = k • recSlice dim w bit ρ := by
  simp [recSlice]

theorem recSlice_pureOf (dim w : Nat) (hw : w < dim) (bit : Bool) (g : Nat → Bool) :
    recSlice dim w bit (pureOf dim g) = if g w = bit then pureOf dim g else 0 :=
  FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.proj_pureOf dim w hw bit g

/-- **The postcondition, record-indexed.**  For every record `m`, conditioning the output on
    the record wire's value under `m` gives a pure, half-weight state — `½ • pureOf` of the released
    label, with the record bit set exactly when `m` says so.

    This is `CircBaseComFF.BranchOnRecord` with
      `A` (the record-`1` state)  = `½ • pureOf (update g (recBase+s) true)`
      `B` (the record-`0` state)  = `½ • pureOf g`,           `g = update f (off+q) false`.
    `BranchOnRecord dim w A B` puts the record-`1` state first. -/
theorem ff_mxAtCell_branchOnRecord (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q s : GExpr) (f : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + s.eval env aenv < dim)
    (hne : off + q.eval env aenv ≠ recBase + s.eval env aenv)
    (hclear : f (recBase + s.eval env aenv) = false) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (mxAtCell q s) env off = some C
      ∧ ∀ m : Nat → Bool,
          BranchOnRecord dim (recBase + s.eval env aenv)
            (((1 : ℂ) / 2) • pureOf dim
              (update (update f (off + q.eval env aenv) false)
                (recBase + s.eval env aenv) true))
            (((1 : ℂ) / 2) • pureOf dim (update f (off + q.eval env aenv) false))
            m
            (recSlice dim (recBase + s.eval env aenv) (m (recBase + s.eval env aenv))
              (c_eval C (pureOf dim f))) := by
  obtain ⟨C, hC, hv⟩ :=
    ff_mxAtCell_records_and_releases dim recBase off aenv env q s f hq hrec hne hclear
  have hrj : ¬ (recBase + s.eval env aenv = off + q.eval env aenv) := fun h => hne h.symm
  have h0 : (update f (off + q.eval env aenv) false) (recBase + s.eval env aenv) = false := by
    simp [update, hrj, hclear]
  have h1 : (update (update f (off + q.eval env aenv) false) (recBase + s.eval env aenv) true)
      (recBase + s.eval env aenv) = true := by simp [update]
  refine ⟨C, hC, fun m => ?_⟩
  show (if m (recBase + s.eval env aenv) then _ = _ else _ = _)
  by_cases hm : m (recBase + s.eval env aenv) = true
  · rw [ite_eq_left hm, hm, hv, recSlice_add, recSlice_smul, recSlice_smul,
      recSlice_pureOf dim _ hrec _ _, recSlice_pureOf dim _ hrec _ _, h0, h1]
    simp
  · simp only [Bool.not_eq_true] at hm
    rw [ite_eq_right (by simp [hm]), hm, hv, recSlice_add, recSlice_smul, recSlice_smul,
      recSlice_pureOf dim _ hrec _ _, recSlice_pureOf dim _ hrec _ _, h0, h1]
    simp

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.ff_mxAtCell_branchOnRecord

/-! ## §6. Non-vacuity -/

/-! ### §6a. The hypotheses are jointly satisfied, together with the record band's side conditions

`dim = 4`, `recBase = 2`, `off = 0`, `q = s = lit 0`, `f = fun _ => false`.  So the data wire is `0`
and the record wire is `2`.  `RecBandDisjoint` and `RecBandClear` are the side conditions of
`CircBaseComFF`, discharged here at the same point. -/

/-- `measWires` and `cifGuardWires` of the cell, by `rfl`. -/
theorem mxAtCell_wires :
    measWires [] (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] 0 = [0]
    ∧ cifGuardWires [] (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] 0 = [0] :=
  ⟨rfl, rfl⟩

/-- **The hypotheses are jointly satisfiable** — every hypothesis of §4, plus both of
    `CircBaseComFF`'s record-band side conditions, at one concrete point. -/
theorem mxAtCell_hypotheses_inhabited :
    (0 + (GExpr.lit 0).eval [] [] < 4)
    ∧ (2 + (GExpr.lit 0).eval [] [] < 4)
    ∧ (0 + (GExpr.lit 0).eval [] [] ≠ 2 + (GExpr.lit 0).eval [] [])
    ∧ ((fun _ => false : Nat → Bool) (2 + (GExpr.lit 0).eval [] []) = false)
    ∧ RecBandDisjoint 4 2 [] (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] 0
    ∧ RecBandClear 2 [] (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] 0 (fun _ => false) := by
  obtain ⟨hm, hc⟩ := mxAtCell_wires
  refine ⟨by show (0 : Nat) < 4; norm_num, by show (2 : Nat) < 4; norm_num,
    by show (0 : Nat) ≠ 2; norm_num, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w hw; rw [hm] at hw; simp at hw; subst hw; norm_num
  · intro w hw v hv; rw [hm] at hw hv; simp at hw hv; subst hw; subst hv; norm_num
  · intro w hw v hv; rw [hm] at hw; rw [hc] at hv; simp at hw hv; subst hw; subst hv; norm_num
  · intro w _; rfl

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.mxAtCell_wires
#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.mxAtCell_hypotheses_inhabited

/-! ### §6b. The postcondition depends on the record

The two branch states differ: the record-`1` state survives conjugation by `proj w true` and the
record-`0` state is annihilated by it, so equating them would force a basis state to be `0`, which
`CircPairRail.outerOf_self_ne_zero` refutes. -/

/-- **Two basis labels that disagree on a wire have different density matrices.** -/
theorem pureOf_ne_of_bit (dim w : Nat) (hw : w < dim) (g₀ g₁ : Nat → Bool)
    (h₀ : g₀ w = false) (h₁ : g₁ w = true) : pureOf dim g₁ ≠ pureOf dim g₀ := by
  intro h
  have e1 : proj w dim true * pureOf dim g₁ * (proj w dim true)ᴴ = pureOf dim g₁ := by
    rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.proj_pureOf dim w hw true g₁, h₁]
    simp
  have e0 : proj w dim true * pureOf dim g₀ * (proj w dim true)ᴴ = 0 := by
    rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.proj_pureOf dim w hw true g₀, h₀]
    simp
  rw [h, e0] at e1
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf_self_ne_zero dim g₀ e1.symm

/-- **The postcondition is record-dependent.**  When `g` reads `0` on the record wire `w`, the two
states that §5 passes to `BranchOnRecord` are different, so two records disagree about the same
state (`branchOnRecord_is_record_dependent`). -/
theorem mxAtCell_postcondition_is_record_dependent (dim w : Nat) (hw : w < dim) (g : Nat → Bool)
    (hg : g w = false) :
    ∃ m₁ m₂ : Nat → Bool, ∃ ρ : DensityMat dim,
      BranchOnRecord dim w (((1 : ℂ) / 2) • pureOf dim (update g w true))
          (((1 : ℂ) / 2) • pureOf dim g) m₁ ρ
      ∧ ¬ BranchOnRecord dim w (((1 : ℂ) / 2) • pureOf dim (update g w true))
          (((1 : ℂ) / 2) • pureOf dim g) m₂ ρ := by
  have hlab : pureOf dim (update g w true) ≠ pureOf dim g :=
    pureOf_ne_of_bit dim w hw g (update g w true) hg (by simp [update])
  have hsm : ((1 : ℂ) / 2) • pureOf dim (update g w true) ≠ ((1 : ℂ) / 2) • pureOf dim g := by
    intro hh
    apply hlab
    have h2 := congrArg (fun M : DensityMat dim => (2 : ℂ) • M) hh
    simpa [smul_smul, show (2 : ℂ) * ((1 : ℂ) / 2) = 1 by norm_num] using h2
  exact branchOnRecord_is_record_dependent dim w _ _ hsm

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.pureOf_ne_of_bit
#verify_clean
  FormalRV.Shor.ProgramAdapters.RecordedRelease.mxAtCell_postcondition_is_record_dependent

/-! ### §6c. The cell is not the identity

The first theorem is about the label: on an input whose data wire reads 1, the output labels differ
from the input. The second is about the state: the output is not `pureOf f`, because conditioning it
on the record wire reading `1` is nonzero, while conditioning `pureOf f` on the same event is `0`
(the record wire starts clear). -/

/-- **The release acts.**  Both output labels clear the data wire, so on an input where it
    read `1` neither equals the input label. -/
theorem mxAtCell_releases_the_wire (j r : Nat) (f : Nat → Bool) (hf : f j = true) (hjr : j ≠ r) :
    update f j false ≠ f ∧ update (update f j false) r true ≠ f := by
  constructor
  · intro h
    have := congrFun h j
    rw [update_eq] at this
    rw [← this] at hf
    exact absurd hf (by simp)
  · intro h
    have := congrFun h j
    rw [update_neq _ _ _ _ hjr, update_eq] at this
    rw [← this] at hf
    exact absurd hf (by simp)

/-- **And the channel is not the identity, at the state level.**  The record-`1` slice of the
    output is `½ • pureOf (…rec := true)`, which is nonzero; the record-`1` slice of the input is
    `0`, because `hclear` says the record wire starts at `0`.

    So the channel is not the identity. -/
theorem ff_mxAtCell_is_not_identity (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q s : GExpr) (f : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + s.eval env aenv < dim)
    (hne : off + q.eval env aenv ≠ recBase + s.eval env aenv)
    (hclear : f (recBase + s.eval env aenv) = false) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (mxAtCell q s) env off = some C
      ∧ recSlice dim (recBase + s.eval env aenv) true (pureOf dim f) = 0
      ∧ recSlice dim (recBase + s.eval env aenv) true (c_eval C (pureOf dim f)) ≠ 0 := by
  obtain ⟨C, hC, hv⟩ :=
    ff_mxAtCell_records_and_releases dim recBase off aenv env q s f hq hrec hne hclear
  have hrj : ¬ (recBase + s.eval env aenv = off + q.eval env aenv) := fun h => hne h.symm
  have h0 : (update f (off + q.eval env aenv) false) (recBase + s.eval env aenv) = false := by
    simp [update, hrj, hclear]
  have h1 : (update (update f (off + q.eval env aenv) false) (recBase + s.eval env aenv) true)
      (recBase + s.eval env aenv) = true := by simp [update]
  refine ⟨C, hC, ?_, ?_⟩
  · rw [recSlice_pureOf dim _ hrec _ _, hclear, ite_eq_right (by simp)]
  · rw [hv, recSlice_add, recSlice_smul, recSlice_smul,
      recSlice_pureOf dim _ hrec _ _, recSlice_pureOf dim _ hrec _ _, h0, h1,
      ite_eq_right (by simp), ite_eq_left rfl]
    intro hz
    apply FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf_self_ne_zero dim
      (update (update f (off + q.eval env aenv) false) (recBase + s.eval env aenv) true)
    have h2 := congrArg (fun M : DensityMat dim => (2 : ℂ) • M) hz
    simpa [smul_smul, show (2 : ℂ) * ((1 : ℂ) / 2) = 1 by norm_num] using! h2

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.mxAtCell_releases_the_wire
#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.ff_mxAtCell_is_not_identity

/-! ## §7. Recognising the recorded release

The recognisers `isMz`, `isMx` and `isMxRz` of `CircMzFragment` accept a release only when its
record slot is the same expression as its wire, so `CircMzFragment.dFrag` does not admit a release
with a separate slot. `isMxAt` accepts it. It is not part of `dFrag`, and no channel theorem for a
fragment that contains it is given here. -/

/-- Recognise a recorded X-basis release, returning the wire of the `H` and the record slot. It
compares no indices: the measured wire, the guard slot and the reset wire are not checked, so it
also accepts circuits that are not an `mxAtCell`. -/
def isMxAt : Circ → Option (GExpr × GExpr)
  | .seq (.H q) (.seq (.measure _ s) (.cif _ (.X _))) => some (q, s)
  | _ => none

/-- **The recogniser separates the two cells.**  `isMxAt` accepts the recorded release for
    every slot `s`, including `s ≠ q`; `CircMzFragment.isMx` returns `none` on the cell with wire 0
    and slot 1. -/
theorem isMxAt_accepts_what_isMx_rejects (q s : GExpr) :
    isMxAt (mxAtCell q s) = some (q, s)
    ∧ FormalRV.Shor.ProgramAdapters.CircMzFragment.isMx
        (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) = none := by
  refine ⟨rfl, ?_⟩
  have hne : Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
      (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0))) ≠ Circ.mz (GExpr.lit 0) := by
    intro h
    injection h with h1 _
    injection h1 with _ h4
    injection h4 with h5
    exact absurd h5 (by simp)
  show (if Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
          (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0))) = Circ.mz (GExpr.lit 0)
        then some (GExpr.lit 0) else none) = none
  rw [ite_eq_right hne]

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.isMxAt_accepts_what_isMx_rejects

end

end FormalRV.Shor.ProgramAdapters.RecordedRelease
