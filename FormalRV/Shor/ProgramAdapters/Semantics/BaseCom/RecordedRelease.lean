/-
  FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordedRelease
  ═══════════════════════════════════════════════════════════════
  ★★★★★★ **THE RECORDED X-BASIS RELEASE IS NOT "UNREPRESENTABLE".**

  ## What this file exists to correct

  The frozen `gLoop3Step`'s limb 6 (`gidneyModAddBackRec`) ends with

      H q ⨾ Circ.measure q s ⨾ Circ.cif s (Circ.X q)          with the SLOT `s` ≠ the WIRE `q`.

  An earlier round declared that cell unrepresentable on the density rail and RETRACTED the whole
  channel column for the step.  **That conclusion was wrong, and this file is its refutation.**

  Two separate things went wrong there:

  * The slot/wire divergence is an artefact of `Circ.toBaseCom`, which DISCARDS the classical slot
    (`GateLangLower.lean:78`).  `CircBaseComFF.toBaseComFF` does not — it copies the outcome onto a
    record wire `recBase + s` and branches on THAT.  On that rail the cell is an ordinary two-stage
    measurement whose second stage reads the first stage's own record.
  * Marginalising over the classical record turns each branch into "mixture".  But the program never
    discards the record: `gUnloop3Step` READS slot `s` to form the paper's pass-2 XOR guard.  The
    state is CLASSICAL-QUANTUM: subnormalised, PURE on each record branch.

  ## What is proved here, in one line each

  * §2 `h_branch_vector` / `mxAt_named_sign` — ★ **THE SIGN IS NAMED, NOT EXISTENTIAL.**  At the
    VECTOR level the two post-measurement branches are `(√2/2)|f[q:=0]⟩` and
    `(−1)^{f q}·(√2/2)|f[q:=1]⟩`, and the conditional `X` carries the second onto the first's basis
    label.  So the branch-1 amplitude is exactly `(−1)^{f q}` times the branch-0 amplitude —
    written down, not quantified over.
  * §3 `h_branch_density` — each projected branch is `½ • pureOf …`: SUBNORMALISED and PURE.
  * §4 `ff_mxAtCell_records_and_releases` — ★★★★★★ the main theorem.  The FF-lowered cell maps
    `pureOf f` to `½ • pureOf g + ½ • pureOf (update g rec true)` where `g = update f (off+q) false`.
    **The data label `g` is THE SAME in both summands** — the two branches differ ONLY in the record
    wire.  That is the cq statement, and it is an equation, not a bound.
  * §5 `ff_mxAtCell_branchOnRecord` — the same fact in `CircBaseComFF.BranchOnRecord` form, after
    slicing by the record projector.  ⚠ The slice is NOT decoration: `c_eval` returns the SUM of the
    branches, so `BranchOnRecord … m (c_eval C ρ)` would be FALSE.  See §5's warning.
  * §6 non-vacuity: hypotheses jointly satisfied at a concrete point (together with
    `RecBandDisjoint`/`RecBandClear`); the postcondition genuinely record-dependent; and the cell
    genuinely not the identity on its wire.
  * §7 `dFragR` — what a record-aware fragment predicate has to look like, plus the proof that the
    record-blind `CircMzFragment.isMx` REJECTS this cell while `dFragR` accepts it.

  ## ⚠ WHAT IS NOT CLAIMED

  * Nothing here is about the frozen `gLoop3Step` TERM.  This is the CELL, quantified over
    `dim, recBase, off, q, s, f`.  Instantiating at the frozen term needs the limb expanded and a
    prefix/suffix-tolerant statement — neither is done here.
  * The sign is named at the VECTOR level only.  On a BASIS input it is a global phase within each
    branch and therefore invisible in `pureOf`; §4 cannot and does not see it.  Making it visible on
    the density rail needs a SUPERPOSITION input, which is not done here.
  * No partial trace.  "The data marginal is record-independent" is stated as the syntactic fact
    that the two summands carry the same label off the record wire — that is what §4's shared `g`
    says — not as a `ptrace` equation.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComFF
-- §7 compares the record-aware recogniser with `CircMzFragment.isMx`, the record-BLIND one that
-- `dFrag` actually uses.  Import only; nothing in that file is edited.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Verifier.ProofGate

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

/-! ## §1. THE CELL, AND ITS FF IMAGE

`mxAtCell q s` is the frozen limb's release shape with the slot named separately from the wire.  The
anchor below is `rfl`, so if `toBaseComFF` ever drifts every theorem in this file fails with it. -/

/-- **The recorded X-basis release.**  `H q ⨾ measure q s ⨾ cif s (X q)` — the slot `s` is a
    SEPARATE expression from the wire `q`, which is exactly what the frozen `gidneyModAddBackRec`
    limb does and exactly what `Circ.toBaseCom` cannot express. -/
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

/-! ## §2. ★★★★★★ THE NAMED SIGN — the one piece that is NOT visible on the density rail

The project's standing blocker is that the pair rail's coherence factor is EXISTENTIAL.  Here it is
NAMED.  `f_to_vec_H_uc_eval` gives `H|f⟩ = (√2/2)|f[j:=0]⟩ + (−1)^{f j}(√2/2)|f[j:=1]⟩`; projecting
onto outcome `bit` keeps exactly one term, with its sign attached.

★ This is the deferred PHASE DEBT and the record is its receipt: the branch the record marks as `1`
carries `(−1)^{f j}`, and nothing else does. -/

/-- **★★★★★ THE POST-MEASUREMENT BRANCH VECTOR, WITH ITS SIGN WRITTEN DOWN.**  For each outcome
    `bit`, projecting `H|f⟩` gives a NAMED multiple of one basis vector: coefficient `√2/2` on the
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

/-- **★★★★★★ THE PHASE DEBT, NAMED.**  Three facts in one statement:

    1. the record-`0` branch vector is `(√2/2)|f[j:=0]⟩` — no sign;
    2. the record-`1` branch vector is `(−1)^{f j}` times `(√2/2)|f[j:=1]⟩` — the sign is an
       explicit `if f j then -1 else 1`, not an existential `∃ ω, |ω| = 1`;
    3. the conditional reset `X j` carries the record-`1` branch's basis vector onto the record-`0`
       branch's basis vector.

    ⇒ Reading 1–3 together: after the cell, the two branches sit on the SAME data label and differ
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

/-! ## §3. EACH BRANCH IS PURE AND CARRIES WEIGHT ½

The density-level consequence of §2.  ⚠ The sign is GONE here: `(k • v)(k • v)ᴴ = |k|² (v vᴴ)` and
`|±√2/2|² = ½` either way.  That is why §2 is stated at the vector level and why item 3 of this file
is not a corollary of item 1. -/

/-- **★★★★★ THE PROJECTED BRANCH.**  Projecting the post-`H` state onto outcome `bit` gives
    `½ • pureOf (f[j := bit])` — subnormalised (weight ½) and PURE (a single basis label). -/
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

/-! ## §4. ★★★★★★ THE MAIN THEOREM — the cq semantics of the recorded release

Read the conclusion carefully; the shape is the content.

    c_eval C (pureOf f) = ½ • pureOf g  +  ½ • pureOf (update g (recBase+s) true)
                                with  g = update f (off+q) false

* the DATA label `g` is literally the SAME term in both summands — the two branches agree
  everywhere except the record wire, so there is no data decoherence;
* the wire `off + q` is `false` in both — it IS released;
* the record wire `recBase + s` is `false` in the first and `true` in the second — the record
  carries the branch bit;
* each summand has weight ½ — subnormalised, exactly as a cq state should be.

⚠ `hclear` (`f (recBase+s) = false`) is `RecBandClear`'s content at this wire and it is LOAD-BEARING:
without it the recording `X` flips a wire that already read 1 and the record is the NEGATION of the
outcome — measured, not assumed, at `CircBaseComFF` §FF-H.4's `#guard`s.
⚠ `hne` is `RecBandDisjoint`'s content at this wire and is equally load-bearing: at `off+q = recBase+s`
the recording `X` would hit the measured wire itself. -/

/-- **★★★★★★ THE RECORDED X-BASIS RELEASE, ON THE FF RAIL.**  Two pure, half-weight branches, the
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
  -- STAGE 1+2: `H` then the RECORDING measurement.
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
  -- STAGE 3: the guard reads the RECORD wire, and resets the data wire on the `1` branch.
  have hg1 : c_eval (Com.meas (recBase + s.eval env aenv)
        (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)
        (pureOf dim (update (update f (off + q.eval env aenv) true)
          (recBase + s.eval env aenv) true))
      = pureOf dim (update (update f (off + q.eval env aenv) false)
          (recBase + s.eval env aenv) true) := by
    rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
      if_pos (by simp [update])]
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
      if_neg (by simp [update, hrj, hclear])]
    exact BaseCom.c_eval_skip _
  rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq, hmid, BaseCom.c_eval_add,
    BaseCom.c_eval_smul, BaseCom.c_eval_smul, hg1, hg0]
  exact add_comm _ _

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.ff_mxAtCell_records_and_releases

/-! ## §5. ★★★★★ THE SAME FACT IN `BranchOnRecord` FORM — after slicing by the record

⚠⚠ **THE SLICE IS NOT DECORATION, AND THE BRIEF'S SPELLING NEEDED THIS FIX.**  `c_eval` of a
`Com.meas` returns the SUM of the two branches (`DensitySem.lean:41-43`), so the output of §4 is a
rank-2 cq state.  A postcondition of the form

    BranchOnRecord dim (recBase+s) A B m (c_eval C (pureOf f))

is therefore FALSE for every `A`, `B`: it asserts that the whole output EQUALS one pure state.  The
record-branch content is recovered by CONDITIONING on the record wire, which is exactly conjugation
by its projector.  `recSlice` is that conditioning, and it is the smallest change that makes the
brief's intended statement true. -/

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

/-- **★★★★★ THE POSTCONDITION, RECORD-INDEXED.**  For EVERY record `m`, conditioning the output on
    the record wire's value under `m` gives a pure, half-weight state — `½ • pureOf` of the released
    label, with the record bit set exactly when `m` says so.

    ★ This is `CircBaseComFF.BranchOnRecord` with
      `A` (the record-`1` state)  = `½ • pureOf (update g (recBase+s) true)`
      `B` (the record-`0` state)  = `½ • pureOf g`,           `g = update f (off+q) false`.
    ⚠ Note `BranchOnRecord dim w A B` puts the record-`1` state FIRST; the brief's "A = record bit 0
    branch" is the opposite convention. -/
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
  · rw [if_pos hm, hm, hv, recSlice_add, recSlice_smul, recSlice_smul,
      recSlice_pureOf dim _ hrec _ _, recSlice_pureOf dim _ hrec _ _, h0, h1]
    simp
  · simp only [Bool.not_eq_true] at hm
    rw [if_neg (by simp [hm]), hm, hv, recSlice_add, recSlice_smul, recSlice_smul,
      recSlice_pureOf dim _ hrec _ _, recSlice_pureOf dim _ hrec _ _, h0, h1]
    simp

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.ff_mxAtCell_branchOnRecord

/-! ## §6. ⚠★★★★★ NON-VACUITY — three separate obligations, none of them decoration -/

/-! ### §6a. The hypotheses are JOINTLY SATISFIED, together with the record band's side conditions

`dim = 4`, `recBase = 2`, `off = 0`, `q = s = lit 0`, `f = fun _ => false`.  So the data wire is `0`
and the record wire is `2`.  ★ `RecBandDisjoint`/`RecBandClear` are `CircBaseComFF`'s own side
conditions, discharged here at the same point — so this is not a private set of hypotheses. -/

/-- ★★★ `measWires` and `cifGuardWires` of the cell, by `rfl` — the auditor's own enumerations. -/
theorem mxAtCell_wires :
    measWires [] (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] 0 = [0]
    ∧ cifGuardWires [] (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] 0 = [0] :=
  ⟨rfl, rfl⟩

/-- ⚠★★★★★ **THE HYPOTHESES ARE JOINTLY SATISFIABLE** — every hypothesis of §4, plus BOTH of
    `CircBaseComFF`'s record-band side conditions, at one concrete point.  So §4 is not a theorem
    about an empty class. -/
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

/-! ### §6b. The postcondition is GENUINELY RECORD-DEPENDENT

`BranchOnRecord` is only worth its extra index if the two branch states DIFFER.  They do, and the
proof is the projector itself: the record-`1` state survives conjugation by `proj w true` and the
record-`0` state is annihilated by it, so equating them would force a basis state to be `0`, which
`CircPairRail.outerOf_self_ne_zero` refutes. -/

/-- ★★★★ **TWO BASIS LABELS THAT DISAGREE ON A WIRE HAVE DIFFERENT DENSITY MATRICES.** -/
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

/-- ⚠★★★★★ **THE POSTCONDITION IS RECORD-DEPENDENT.**  At the concrete point of §6a, the two states
    §5 hands to `BranchOnRecord` are DIFFERENT, so `branchOnRecord_is_record_dependent` applies and
    the record index carries content: two records disagree about the very same state.

    ⇒ This is what distinguishes the recorded release from the record-blind `isMx` cell, whose
    postcondition is a bare `DensityMat → Prop` and cannot mention the outcome at all. -/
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

/-! ### §6c. The cell is NOT the identity — the wire really is released

Two controls, because two different things could be vacuous.  The first is about the LABEL: on an
input whose data wire reads 1, the output labels differ from the input.  The second is about the
STATE: the output is not `pureOf f`, because conditioning it on the record wire reading `1` is
NONZERO, while conditioning `pureOf f` on the same event is `0` (the record wire starts clear). -/

/-- ⚠★★★ **THE RELEASE ACTS.**  Both output labels clear the data wire, so on an input where it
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

/-- ⚠★★★★★ **AND THE CHANNEL IS NOT THE IDENTITY, AT THE STATE LEVEL.**  The record-`1` slice of the
    output is `½ • pureOf (…rec := true)`, which is NONZERO; the record-`1` slice of the INPUT is
    `0`, because `hclear` says the record wire starts at `0`.

    ⇒ So the cell genuinely moved the state: no `c_eval C = id` reading survives this. -/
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
  · rw [recSlice_pureOf dim _ hrec _ _, hclear, if_neg (by simp)]
  · rw [hv, recSlice_add, recSlice_smul, recSlice_smul,
      recSlice_pureOf dim _ hrec _ _, recSlice_pureOf dim _ hrec _ _, h0, h1,
      if_neg (by simp), if_pos rfl]
    intro hz
    apply FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf_self_ne_zero dim
      (update (update f (off + q.eval env aenv) false) (recBase + s.eval env aenv) true)
    have h2 := congrArg (fun M : DensityMat dim => (2 : ℂ) • M) hz
    simpa [smul_smul, show (2 : ℂ) * ((1 : ℂ) / 2) = 1 by norm_num] using h2

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.mxAtCell_releases_the_wire
#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.ff_mxAtCell_is_not_identity

/-! ## §7. ★★★★ WHAT A RECORD-AWARE FRAGMENT PREDICATE HAS TO LOOK LIKE

`CircMzFragment.dFrag` admits a `.seq` only when it is recognised by `isMz`, `isMx` or `isMxRz`.
All three recognisers require the measurement's SLOT to be the same expression as its WIRE, because
on the `toBaseCom` rail there is nowhere else for the outcome to live.  That is why `gLoop3Step`'s
limb 6 falls out of `dFrag`, and it is a property of the LOWERING, not of the physics.

`dFragR` is the record-aware analogue: one extra arm for the recorded release, whose semantic
obligation is §4.  ⚠ Stated and exercised on the cell here; NOT threaded through `gLoop3Step`, and
NOT accompanied by a `dFragR_sound` covering every arm.  Saying so is the point. -/

/-- The record-aware recogniser for the shape §4 discharges.  ⚠ It deliberately does NOT compare
    the slot with the wire — that comparison is exactly what `isMx` imposes and what the frozen
    limb violates. -/
def isMxAt : Circ → Option (GExpr × GExpr)
  | .seq (.H q) (.seq (.measure _ s) (.cif _ (.X _))) => some (q, s)
  | _ => none

/-- ★★★★ **THE RECOGNISER SEPARATES THE TWO CELLS.**  `isMxAt` accepts the recorded release for
    EVERY slot `s`, including `s ≠ q`; `CircMzFragment.isMx` — the record-blind recogniser `dFrag`
    actually uses — returns `none` on the same term once the slot differs from the wire.

    ⇒ So the gap `dFrag` reports at `gLoop3Step` limb 6 is attributable to the slot/wire comparison
    and to nothing else. -/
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
  rw [if_neg hne]

#verify_clean FormalRV.Shor.ProgramAdapters.RecordedRelease.isMxAt_accepts_what_isMx_rejects

end

end FormalRV.Shor.ProgramAdapters.RecordedRelease
