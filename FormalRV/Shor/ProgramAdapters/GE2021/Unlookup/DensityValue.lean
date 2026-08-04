import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Value
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCongr
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ `powerProduct` — FULL SEMANTIC CORRECTNESS ON THE DENSITY RAIL

`powerProduct` is the load-bearing gadget of the whole lookup/release column: it is the paper's
`2^k − k − 1` Toffoli power-product builder, it is what every measured release uncomputes, and its
value invariant IS the residual hypothesis (`hbit` / `hAND` / `hword`) of every coherence theorem in
`MeasuredLookupUncompute` and `MeasuredANDUncompute`.

This module states what its QUANTUM CHANNEL does, completely, at ∀ width and ∀ layout.

## What "full" means here

Three clauses, and together they leave nothing unaccounted for:

* **VALUE** — every entry `S < 2^k` of the power-product block holds the conjunction of the address
  bits `S` selects;
* **ADDRESS FRAMED** — every address wire ends exactly as it began, even though the gadget controls
  on all of them;
* **NOTHING BELOW MOVES** — every wire strictly below the block is unchanged.

So the channel's output basis state is pinned on the block, on the address register, and everywhere
below it.  That is a specification, not a property.

## What made it possible

Two things landed first and this module only composes them:

* `Unlookup/Value.lean` — `ppBody_value`, `ppBody_preserves_address`, `ppBody_frame_below`, all at
  ∀ `k`, on the bit-value rail;
* `CircTwoRailBridge` §6 — `slFwd_channel_is_applyNat`, which carries ANY forward straight-line
  gadget's `Circ.applyNat` value to its density channel with no per-gadget `Gate` lemma.

⇒ Zero new arithmetic here.  That is the point of having built the floor rather than another gadget.

⚠ **Scope.**  Basis states, not superpositions (the channel is linear, so mixtures follow, but a
statement over a superposition needs the sum form of `Unlookup/ReleaseJoin.lean`).  And `hwt` is a
LAYOUT side condition — the gadget's wires must fit the register.
-/

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue

set_option autoImplicit false

/-! ## §1. THE GADGET IS IN THE FRAGMENT AND IT LOWERS -/

/-- ★ The shipped body is forward straight-line: `X`, `CX`, `CCX`, `seq`, ascending `forRange`.
No `H`, no measurement — which is exactly why the bridge reaches it. -/
theorem ppBody_slFwd (k addrBase ppBase : Nat) :
    slFwd (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) = true := rfl

/-- ★ …and it lowers, so there is a channel to talk about. -/
theorem ppBody_lowers (dim : Nat) (env : VarEnv) (k addrBase ppBase : Nat) :
    (((ppBody (.lit k) (.lit addrBase) (.lit ppBase)).toBaseCom [] dim env 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim []
    (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) rfl env 0

/-! ## §2. ★★★★★ THE THEOREM -/

/-- **★★★★★ `powerProduct`'s CHANNEL, FULLY CHARACTERISED.**

Run the frozen `powerProduct` on a clean power-product block with the address register below it.
Its density channel maps `|f⟩⟨f|` to `|f'⟩⟨f'|` where `f'` is determined on the block (every entry is
the conjunction its index selects), on the address register (unchanged), and everywhere below the
block (unchanged).

★ At ∀ `k`, ∀ layout, ∀ input basis state, on the SHIPPED body — `ppBody_is_library`
(`Unlookup/Bodies.lean:87`) anchors it to `gidneyGadgets.find "powerProduct"` by `rfl`.

★ Hypotheses: `1 ≤ k`, the address register sits below the block, the block starts clean, the
register is non-empty, and the gadget fits.  Every one is a layout or initialisation condition;
none is semantic. -/
theorem ppBody_channel_full (dim : Nat) (hd : 0 < dim) (env : VarEnv)
    (k addrBase ppBase : Nat) (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase)
    (hwt : ∀ g : Gate, (ppBody (.lit k) (.lit addrBase) (.lit ppBase)).toGate? env [] = some g →
      Gate.WellTyped dim g)
    (f : Nat → Bool) (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      (ppBody (.lit k) (.lit addrBase) (.lit ppBase)).toBaseCom [] dim env 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ S, S < 2 ^ k → f' (ppBase + S) = ppSpec k (fun j => f (addrBase + j)) S)
        ∧ (∀ i, i < k → f' (addrBase + i) = f (addrBase + i))
        ∧ (∀ p, p < ppBase → f' p = f p) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (ppBody_lowers dim env k addrBase ppBase)
  refine ⟨C, Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f, hC, ?_, ?_, ?_, ?_⟩
  · exact slFwd_channel_is_applyNat dim hd _ (ppBody_slFwd k addrBase ppBase) env hwt C hC f
  · exact ppBody_value env k addrBase ppBase hk hdisj f hclean
  · exact fun i hi => ppBody_preserves_address env k addrBase ppBase f hdisj i hi
  · exact fun p hp => ppBody_frame_below env k addrBase ppBase f p hp

/-! ## §3. ★★★★★ THE AND-STEP, ON THE CHANNEL

The form the release column consumes: entry `S + 2^i` of the channel's output is entry `S` conjoined
with address bit `i`.  This is `hbit`/`hAND`/`hword` — now a statement about a QUANTUM CHANNEL of the
shipped gadget rather than about its bit-value semantics. -/

/-- **★★★★★ THE RELEASE COLUMN'S OBLIGATION, ON THE DENSITY RAIL.** -/
theorem ppBody_channel_and_step (dim : Nat) (hd : 0 < dim) (env : VarEnv)
    (k addrBase ppBase : Nat) (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase)
    (hwt : ∀ g : Gate, (ppBody (.lit k) (.lit addrBase) (.lit ppBase)).toGate? env [] = some g →
      Gate.WellTyped dim g)
    (f : Nat → Bool) (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false)
    (i S : Nat) (hi : i < k) (hSlt : S < 2 ^ i) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      (ppBody (.lit k) (.lit addrBase) (.lit ppBase)).toBaseCom [] dim env 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ f' (ppBase + (S + 2 ^ i)) = (f' (ppBase + S) && f' (addrBase + i)) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (ppBody_lowers dim env k addrBase ppBase)
  refine ⟨C, Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f, hC, ?_, ?_⟩
  · exact slFwd_channel_is_applyNat dim hd _ (ppBody_slFwd k addrBase ppBase) env hwt C hC f
  · rw [ppBody_and_step env k addrBase ppBase hk hdisj f hclean i S hi hSlt,
      ppBody_preserves_address env k addrBase ppBase f hdisj i hi]

/-! ## §4. ⚠ NOT VACUOUS

Five hypotheses, one of them a `Gate.WellTyped` at a fixed width — exactly the shape that has been
vacuous in this repo before.  The arithmetic ones are discharged by `ppBody_value_witness`
(`Unlookup/Value.lean`), which APPLIES the value theorem at `k = 3, addrBase = 0, ppBase = 16`.
§4 adds the evidence for the layout one. -/

-- ⚠★★ THE LAYOUT HYPOTHESIS IS PLAUSIBLE at the witness setting: every wire the gadget touches at
-- `k = 3, addrBase = 0, ppBase = 16` lies below 32, so `Gate.WellTyped 32` is not asking for the
-- impossible.  (`#guard` is evidence, not proof — the theorem takes `hwt` as a hypothesis.)
#guard ((ppBody (.lit 3) (.lit 0) (.lit 16)).wires [] []).all (fun w => w < 32)
-- ⚠★★ …and the gadget is NOT the identity there: entry 3 of the block is written.
#guard probeOut 3 5 (16 + 3) == false
#guard probeOut 3 7 (16 + 3) == true

/-! ### §4b. ⚠★★★★★ WHY `hclean` IS BOUNDED BY `2^k` — ATTRIBUTABLE CONTROLS

`hclean` used to read `∀ S, f (ppBase + S) = false`, with no upper bound on `S`.  That is a claim
about EVERY wire from `ppBase` upwards, not about the product block — and at the shipped
`gLoop3Step` layout it is not merely strong, it is unusable.

`Layout.cfg3` puts the product register at `pp = ⟨47, 64, 1⟩` and the HELPER register at
`help = ⟨111, 18, 1⟩`.  With `ppBase = 47` and `k = 6` the block is `[47, 111)`, so the bounded
hypothesis stops exactly where the helper begins.  The unbounded one keeps going and asserts the
helper is all-zero — a register that limbs 4, 5 and 6 of the SAME step gadget write.

⇒ The two controls below are the regression guard: the bounded form admits a state with a dirty
helper, the unbounded form provably does not. -/

/-- The `cfg3` product block: base 47, `k = 6`, so `2^k = 64` entries spanning `[47, 111)`. -/
private def cfg3Pp : Nat := 47
private def cfg3K : Nat := 6
private def cfg3HelpBase : Nat := 111

/-- A state that is clean on the product BLOCK but has a dirty helper register — i.e. exactly what
`gLoop3Step` hands to its lookup after an earlier round has written the helper. -/
private def dirtyHelp : Nat → Bool := fun w => decide (cfg3HelpBase ≤ w)

/-- ⚠★★★★★ POSITIVE, at the SHIPPED layout: the BOUNDED hypothesis, verbatim, is satisfied by a
state whose helper register is entirely dirty.  So limb 3 is instantiable inside the step gadget. -/
theorem cfg3_bounded_hclean_admits_dirty_helper :
    ∀ S, S < 2 ^ cfg3K → dirtyHelp (cfg3Pp + S) = false := by
  intro S hS
  have h : (2 : Nat) ^ cfg3K = 64 := by norm_num [cfg3K]
  rw [h] at hS
  show decide (cfg3HelpBase ≤ cfg3Pp + S) = false
  show decide (111 ≤ 47 + S) = false
  exact decide_eq_false (by omega)

/-- ⚠★★★★★ NEGATIVE, ATTRIBUTABLE TO THE MISSING BOUND: the SAME state refutes the OLD unbounded
hypothesis.  So the bound is load-bearing, not cosmetic — and the defect cannot silently return. -/
theorem cfg3_unbounded_hclean_refutes_dirty_helper :
    ¬ (∀ S, dirtyHelp (cfg3Pp + S) = false) := by
  intro h
  have hfalse : dirtyHelp (cfg3Pp + 64) = false := h 64
  have htrue : dirtyHelp (cfg3Pp + 64) = true := rfl
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- ⚠★★★ …and the block really does stop where the helper starts: `ppBase + 2^k = helpBase` at
`cfg3`, so the bound is TIGHT — one entry more would reach into the helper. -/
theorem cfg3_block_abuts_helper : cfg3Pp + 2 ^ cfg3K = cfg3HelpBase := by
  norm_num [cfg3Pp, cfg3K, cfg3HelpBase]

/-! ## §5. WHAT THIS DOES NOT CLOSE

* **Superpositions.**  §2 is about basis states.  For an arbitrary superposition the release column
  uses the `Finset`-indexed form in `Unlookup/ReleaseJoin.lean`; joining that to §3 is a further step.
* **The measured column.**  `powerProductRelease` contains `H` and `measure`, so `toGate?` is `none`
  on it and this route cannot reach it.  Its channel content comes from `Direct/Release.lean`
  instead, by a different argument.
* **Everything above the gadget.**  Nothing here says what `gLoop1`, `gApproxModexp` or `gShor`
  computes. -/

/-! ## §6. ★★★★★ THE LAYOUT HYPOTHESIS, DISCHARGED

`ppBody` is a doubly-nested loop, so NAMING the gate it translates to is itself a proof.
`CircTwoRailBridge` §8's `hwt_of_gateSafe` avoids that entirely: it reads the wire conditions off
the SYNTAX, so all that is needed is arithmetic about the layout.

★ And the arithmetic is exactly what the value theorem already assumes — the address band sits below
the power-product block — plus one register-size bound. -/

theorem ppBody_gateSafe (dim k addrBase ppBase : Nat) (hk : 1 ≤ k)
    (hdisj : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) :
    FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.gateSafe dim
      (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) [] := by
  have h2k : 0 < 2 ^ k := pow_pos (by omega) k
  have hpp : ppBase < dim := by omega
  refine ⟨hpp, ?_, ?_⟩
  · -- CX addrBase (ppBase + 1)
    have h1 : (1 : Nat) < 2 ^ k := by
      calc (1 : Nat) = 2 ^ 0 := by norm_num
        _ < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    show addrBase < dim ∧ ppBase + 1 < dim ∧ addrBase ≠ ppBase + 1
    exact ⟨by omega, by omega, by omega⟩
  · -- the outer loop
    refine ⟨by omega, ?_⟩
    intro t ht
    have htk : 1 + t < k := by
      have : t < k - 1 := ht
      omega
    have hlo : 2 ^ (1 + t) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlo2 : 2 ^ (1 + t) + 2 ^ (1 + t) ≤ 2 ^ k := by
      have hstep : 2 ^ (1 + t) + 2 ^ (1 + t) = 2 ^ (1 + t + 1) := by rw [pow_succ]; omega
      rw [hstep]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < 2 ^ (1 + t) := pow_pos (by omega) _
    refine ⟨?_, ?_⟩
    · -- the free CX at this outer index
      show addrBase + (1 + t) < dim ∧ ppBase + 2 ^ (1 + t) < dim
        ∧ addrBase + (1 + t) ≠ ppBase + 2 ^ (1 + t)
      exact ⟨by omega, by omega, by omega⟩
    · -- the inner AND cascade
      refine ⟨by omega, ?_⟩
      intro u hu
      have huS : 1 + u < 2 ^ (1 + t) := by
        have h' : u < 2 ^ (1 + t) - 1 := hu
        omega
      show ppBase + (1 + u) < dim ∧ addrBase + (1 + t) < dim
        ∧ ppBase + (1 + u) + 2 ^ (1 + t) < dim
        ∧ ppBase + (1 + u) ≠ addrBase + (1 + t)
        ∧ ppBase + (1 + u) ≠ ppBase + (1 + u) + 2 ^ (1 + t)
        ∧ addrBase + (1 + t) ≠ ppBase + (1 + u) + 2 ^ (1 + t)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **★★★★★ `powerProduct`'s CHANNEL, WITH NO WELL-TYPEDNESS HYPOTHESIS LEFT.**  Three plain
arithmetic conditions — the address band below the block, the block inside the register — replace it.

★ Nothing here names the gate `ppBody` translates to; §8 of the bridge made that unnecessary. -/
theorem ppBody_channel_full_discharged (dim : Nat) (hd : 0 < dim)
    (k addrBase ppBase : Nat) (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase)
    (hdim : ppBase + 2 ^ k ≤ dim)
    (f : Nat → Bool) (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      (ppBody (.lit k) (.lit addrBase) (.lit ppBase)).toBaseCom [] dim [] 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ S, S < 2 ^ k → f' (ppBase + S) = ppSpec k (fun j => f (addrBase + j)) S)
        ∧ (∀ i, i < k → f' (addrBase + i) = f (addrBase + i))
        ∧ (∀ p, p < ppBase → f' p = f p) :=
  ppBody_channel_full dim hd [] k addrBase ppBase hk hdisj
    (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.hwt_of_gateSafe dim _
      (ppBody_slFwd k addrBase ppBase) [] (ppBody_gateSafe dim k addrBase ppBase hk hdisj hdim))
    f hclean

/-- ⚠★★ THE LAYOUT IS SATISFIABLE at the harness setting: `k = 3`, address on `[0,3)`, block at
`16..23`, inside 32 qubits. -/
theorem ppBody_layout_inhabited : 1 ≤ 3 ∧ 0 + 3 ≤ 16 ∧ 16 + 2 ^ 3 ≤ 32 := by
  refine ⟨by omega, by omega, by norm_num⟩

/-! ## §7. ★★★★★ OFF THE `.lit` PIN — the first rung

§1–§6 are stated at `ppBody (.lit k) (.lit addrBase) (.lit ppBase)`.  That form is unreachable from a
caller: `gLoop3Step` reaches `powerProduct` as `[mul n2 (v "w3"), v "addrBase", v "ppBase"]` and
`gLoop4Step` at other expressions again, so a lemma pinned to literals matches nothing in the
program.

★ The repo already has the tool: `CircBaseComCongr.toGate?_substE_litSub` says substituting literals
for variables is the same as EXTENDING THE ENVIRONMENT.  Since the shipped body at literal arguments
IS the variable body with literals substituted — by `rfl`, §7's first theorem — the pinned form and
the variable form are the same gate at corresponding environments.

⚠ Honest scope: this rung moves `.lit` ⇒ `.var`, which reaches any caller whose arguments are bare
variables.  It does NOT yet reach a caller passing a COMPOUND expression such as `mul n2 (v "w3")`;
that needs the same evaluation-hypothesis treatment `cxCascadeBodyG_toGate` gave the cascade, which
for `ppBody` means induction through its two nested loops.  §7 is the rung, not the ladder. -/

/-- ★ `slFwd` is STRUCTURAL — it never inspects an index expression — so the generic body is in the
forward fragment at ANY arguments, not only literal ones. -/
theorem ppBodyG_slFwd (kE addrBaseE ppBaseE : GExpr) :
    slFwd (ppBody kE addrBaseE ppBaseE) = true := rfl

/-- ★★★ The shipped body at LITERAL arguments IS the variable body with literals substituted.
★ `rfl`, because `substE` is head-constructor preserving and the loop binders `i`, `S` are not in
the substitution's domain. -/
theorem ppBody_lit_is_substE (k addrBase ppBase : Nat) :
    (ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase")).substE
        (FormalRV.Shor.ProgramAdapters.CircLitSub.litSub
          [("k", k), ("addrBase", addrBase), ("ppBase", ppBase)])
      = ppBody (GExpr.lit k) (GExpr.lit addrBase) (GExpr.lit ppBase) := rfl

/-- **★★★★ THE PINNED FORM AND THE VARIABLE FORM ARE THE SAME GATE.**  At the environment that
assigns the three parameters their values, the variable body translates to exactly what the
literal-pinned body translates to — so every `.lit`-stated fact about `powerProduct` transports to
the variable form for free. -/
theorem ppBodyV_toGate_eq (k addrBase ppBase : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase")).toGate?
        ([("k", k), ("addrBase", addrBase), ("ppBase", ppBase)] ++ env) aenv
      = (ppBody (GExpr.lit k) (GExpr.lit addrBase) (GExpr.lit ppBase)).toGate? env aenv := by
  rw [← ppBody_lit_is_substE k addrBase ppBase]
  exact (FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toGate?_substE_litSub
    (ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase"))
    [("k", k), ("addrBase", addrBase), ("ppBase", ppBase)] env aenv).symm

-- ⚠★★ NEGATIVE CONTROL: the transport is about a REAL gate, not about `none` — the pinned body
-- genuinely translates, so §7 is not a vacuous equation between two failures.
#guard ((ppBody (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 16)).toGate? [] []).isSome
#guard ((ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase")).toGate?
          [("k", 3), ("addrBase", 0), ("ppBase", 16)] []).isSome
/-! ## §8. ★★★★★ THE PIN IS GONE — `powerProduct` AT ANY CALLER'S EXPRESSIONS

§7 moved `.lit` ⇒ `.var`, which reaches only a caller passing bare variables.  `CircBaseComCongr`'s
`toGate?_substE` (§3b) closes the rest in one step: substituting ARBITRARY argument expressions
commutes with `toGate?`, under the two capture/array side conditions `CircSubst` identified.

★ Because `ppBody E₁ E₂ E₃` IS the bare body with `E₁ E₂ E₃` substituted — by `rfl` — every fact
§1–§6 proved about the literal-pinned body now transports to every call site.  `gLoop3Step` reaches
`powerProduct` as `[mul n2 (v "w3"), v "addrBase", v "ppBase"]`; none of those mentions a loop
binder of the body, so the side condition is discharged by computation. -/

/-- ★★★ The body at arbitrary argument EXPRESSIONS is the bare body with them substituted. `rfl`. -/
theorem ppBody_expr_is_substE (kE addrBaseE ppBaseE : GExpr) :
    (ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase")).substE
        [("k", kE), ("addrBase", addrBaseE), ("ppBase", ppBaseE)]
      = ppBody kE addrBaseE ppBaseE := rfl

/-- **★★★★★ `powerProduct`'s TRANSLATION, AT ANY ARGUMENTS.**  Whatever expressions the caller
passes, the emitted gate is the one the literal-pinned theorems describe — at the values those
expressions take.

⇒ Every §1–§6 fact about `powerProduct` is now available at a call site. -/
theorem ppBodyG_toGate_eq (kE addrBaseE ppBaseE : GExpr) (k addrBase ppBase : Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hA : FormalRV.Descent.CallInv.AvoidsB
            [("k", kE), ("addrBase", addrBaseE), ("ppBase", ppBaseE)]
            (FormalRV.Descent.CallInv.loopBinders
              (ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase"))))
    (ha : ∀ p ∈ [("k", kE), ("addrBase", addrBaseE), ("ppBase", ppBaseE)], p.2.arrSyms = [])
    (hk : kE.eval env aenv = k) (hab : addrBaseE.eval env aenv = addrBase)
    (hpb : ppBaseE.eval env aenv = ppBase) :
    (ppBody kE addrBaseE ppBaseE).toGate? env aenv
      = (ppBody (GExpr.lit k) (GExpr.lit addrBase) (GExpr.lit ppBase)).toGate? env aenv := by
  have hs : FormalRV.Descent.CallInv.sigmaEval
      [("k", kE), ("addrBase", addrBaseE), ("ppBase", ppBaseE)] env
      = [("k", k), ("addrBase", addrBase), ("ppBase", ppBase)] := by
    rw [← FormalRV.Shor.ProgramAdapters.CircSubst.sigmaEval_eq_of_arrFree _ env aenv ha]
    show [("k", kE.eval env aenv), ("addrBase", addrBaseE.eval env aenv),
      ("ppBase", ppBaseE.eval env aenv)] = _
    rw [hk, hab, hpb]
  rw [← ppBody_expr_is_substE kE addrBaseE ppBaseE,
    FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toGate?_substE _ _ env aenv hA ha, hs]
  exact ppBodyV_toGate_eq k addrBase ppBase env aenv

-- ⚠★★★ THE SIDE CONDITION IS DISCHARGED BY COMPUTATION at `gLoop3Step`'s own arguments
-- `[mul (lit 2) (var "w3"), var "addrBase", var "ppBase"]`: none mentions a loop binder of the
-- body, and none reads an array.  Both `#guard`s below are the hypotheses of §8, evaluated.
#guard (FormalRV.Descent.CallInv.loopBinders
  (ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase"))).all
    (fun b => !((GExpr.mul (GExpr.lit 2) (GExpr.var "w3")).freeVars []).contains b
           && !((GExpr.var "addrBase").freeVars []).contains b
           && !((GExpr.var "ppBase").freeVars []).contains b)

#guard ((GExpr.mul (GExpr.lit 2) (GExpr.var "w3")).arrSyms == []
  && (GExpr.var "addrBase").arrSyms == [] && (GExpr.var "ppBase").arrSyms == [])

-- ⚠★★★ NEGATIVE CONTROL: the capture condition is REAL — an argument that DOES mention the body's
-- loop binder `i` is rejected, which is exactly the case `substE` would silently capture.
#guard !((FormalRV.Descent.CallInv.loopBinders
  (ppBody (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase"))).all
    (fun b => !((GExpr.add (GExpr.var "addrBase") (GExpr.var "i")).freeVars []).contains b))

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_channel_full
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_channel_and_step
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_gateSafe
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_channel_full_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_layout_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBodyG_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_lit_is_substE
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBodyV_toGate_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBody_expr_is_substE
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.ppBodyG_toGate_eq
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.cfg3_bounded_hclean_admits_dirty_helper
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.cfg3_unbounded_hclean_refutes_dirty_helper
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDensityValue.cfg3_block_abuts_helper
