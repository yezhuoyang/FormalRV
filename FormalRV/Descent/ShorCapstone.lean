/-
  FormalRV.Descent.ShorCapstone
  ─────────────────────────────
  **THE WHOLE FROZEN VANILLA-SHOR PROGRAM, COMPILED TO PPM, WITH SEMANTIC CORRECTNESS.**

  Every earlier module in `FormalRV/Descent/` compiled a FRAGMENT.  This module takes
  `FormalRV.Shor.Program.shorProgram` (`Shor/Program/ShorFull.lean:33`) — the frozen term, all
  four stages, the `forRange` loop included and NOT hand-unrolled — pushes stage 2 through the
  four normalisation passes to a single `Gate`, lowers stages 1–3 through the rotation IR to PPM,
  appends stage 4's measurement sweep, and states one theorem about the resulting object.

  ## §A. THE FOUR STAGES, AND WHAT EACH BECOMES

  | # | stage of `shorProgram`                                  | compiled to        | exact?   |
  |---|---------------------------------------------------------|--------------------|----------|
  | 1 | `prim "npar_H" [m]`                                     | `hLayerRots m`     | EXACT    |
  | 2 | `forRange j 0 m (ctrl j (embed m (call "modMulMCP" …)))` | `gateRots oracleG` | EXACT    |
  | 3 | `prim "QFTinv" [m]`                                     | `aqft2Rots m`      | **BANDED** (cutoff 2) |
  | 4 | `prim "measure_phase" [m]`                              | `measurePhasePPM`  | EXACT    |

  `shorProgram_stages` (§1) proves by `rfl` that these four ARE the frozen program — the
  decomposition is not a re-transcription.  Stages 1–3 are exactly `qpeRots m (gateRots oracleG)`;
  `shorPPM` (§6) is `lowerFlat` of that, with stage 4 appended.

  ## §B. THE ORACLE — the input that was missing until now

  `oracleG` is stage 2 as a single `Gate`, produced by the four passes in the ONLY order that
  works (`shorOracleGate?`, §2):

      Circ.expand shorGadgets 22        -- inline `modMulMCP`         (call  ↦ gone)
      Circ.pushEmbed (.lit 0)           -- absolute wire indices      (embed ↦ gone)
      CtrlElim.Circ.elimCtrl sup 0      -- ancilla-mediated control   (ctrl  ↦ gone)
      Circ.toGate? env []               -- now inside the Gate fragment

  The order is forced: `elimCtrl` REFUSES an `embed` under a `ctrl`, and it must — the control
  wire `j` is a phase qubit BELOW the embed offset `m`, so `j - m` truncates in `Nat`
  (`CtrlElim` §0).  A `#guard` in §2a exhibits that refusal.  `elimCtrl` walks THROUGH the
  `forRange`, so the loop is compiled as a loop and `toGate?` unrolls it; nothing here substitutes
  a hand-written body or a pre-evaluated exponent.

  ## §C. WHAT IS PROVED

    §3  `lowerFlat_wfFrom` — **new**: the lowered rotation program is a well-formed `PPMProg`
        whenever every axis is canonical, within the ancilla base, and NONEMPTY.  The repo had
        `lowerFlat_magicT` / `_cwidth` / `_magicCCZ` but no `wf`.
    §4  `qpeRots_forall` — a generic predicate-propagation lemma over the QPE ladder, and its use
        `qpeRots_axis_ne_nil` (the nonemptiness §3 needs).  `QPEBounds` supplies the other two
        conjuncts parametrically.
    §5  `lowerFlat_qpe_wf` — the two combined at `qpeRots`.
    §6  `shorPPM`, `shorPPM_wf`   ← DELIVERABLE 1
    §7  `shorPPM_magicT`          ← DELIVERABLE 2, closed form `Gate.tcount oracleG + 3·k`
    §8  `shorProgram_compiles_and_realizes`  ← DELIVERABLE 3, THE CAPSTONE
    §9  `shorPPM_banded_error_of_link`       ← DELIVERABLE 4, and the one missing link, named
    §10 the concrete instance at `m = 2, bits = 2, N = 3, a = ainv = 2`  ← DELIVERABLE 5

  ## §D. HONEST SCOPE — a numbered list, read before citing anything here

  1. **Stage 1 is EXACT.**  `hLayerRots m` is `H` on each of the `m` phase wires; its matrix
     `hLayerMat n m` appears in the capstone's closed form with no error term.
  2. **Stage 2 is EXACT.**  `gateRots` is exact on the X/CX/CCX fragment (`gateRots_countPi8` is an
     equality, not a bound), and `applyMat n oracleG` appears with no error term.
  3. **Stage 3 is APPROXIMATE, and it is the ONLY inexactness.**  `aqft2Rots m` is the BANDED
     (cutoff-2) inverse QFT: each target keeps only its adjacent controlled-`S†`.  This is not a
     shortcut — `R_k = R_z(2π/2^k)` is exactly Clifford+T only for small `k`, so no exact
     Clifford+T circuit for the full ladder exists.  §9 states what bounds the deviation and what
     does not yet connect.
  4. **Stage 4 is EXACT and IS composed with stages 1–3** — via `MeasureStage`'s
     `lowerShorQPE_then_sweep`, whose hypotheses are exactly `lowerShorQPE_denote`'s.  The
     capstone is a factorisation: branch scalar × (sweep operator applied to the QPE closed form).
     It does NOT evaluate the sweep on that state to a closed form.
  5. **Everything is PER-BRANCH and UN-NORMALISED.**  `progDenote … ω …` is the branch operator
     for one outcome function `ω`.  There is NO Born-rule statement in this file: no sum over `ω`,
     no norm, no probability, no "the measured phase is `⌊2^m φ⌉` with probability ≥ …".  That
     needs the Born layer and is NOT done.
  6. **★ THE NAMED GAP: `Gate`-level faithfulness of the stage-2 pipeline is NOT proved here.**
     `oracleG` is *what the compiler emitted* from the frozen loop, and §2b proves the pipeline's
     STRUCTURAL guarantees (`noCall`, `embedFree`, `ctrlFree` — so `toGate?` is entitled to
     succeed).  It does NOT prove
         `Gate.applyNat oracleG f = Circ.applyNat env (expand shorGadgets 22 shorOracleCirc) f`
     for states whose ancilla starts clean, which is what would make `oracleG` provably the frozen
     loop's ACTION.  The ingredients exist (`PushEmbed.pushEmbed_applyNat`,
     `CtrlElim.elimCtrl_applyNat`, `ProgramAdapters.CircGateBridge.applyNat_eq_toGate`); the
     obstacle is discharging `CtrlElim.ElimOK` (ten conjuncts at the `ctrl` node, including
     `GIndep`, `avoids`, `basisDefined`, `classicalFree` and a `width (toGate env b) ≤ anc` bound)
     for the frozen program's expanded body under the loop binder.  Until that lands, the capstone
     reads: *the PPM program the compiler produced for the frozen program realizes the QPE closed
     form of the `Gate` the compiler produced for stage 2.*
  7. **The `call` layer.**  `Circ.applyNat` sends a `call` to the IDENTITY
     (`GateLang.lean:249`), and `CallInv.expand1_not_applyNat_preserving` PROVES that `expand` does
     not preserve `applyNat`.  The meaning of a program with calls IS `applyNat ∘ expand`.  So
     starting from `Circ.expand shorGadgets 22` is the definition of the frozen program's meaning,
     not a step that needs justifying — but it does mean "the frozen program" always means the
     EXPANDED frozen program.
  8. **The semantics is the rotation IR's `applyMat` / `iqftMat` (LSB-first).**  Connecting it to
     `uc_eval` (MSB-first) is the bit-reversal conjugation of `Descent.Dictionary`; §9 uses that
     bridge but this file does NOT reach `SQIRPort.Shor_correct_var`.
  9. **§10 is at CONCRETE parameters** (`m = 2, bits = 2, N = 3, a = ainv = 2`), and the theorem
     names say so.  Only `opsOK oracleG`, `width oracleG ≤ n` and `Gate.tcount oracleG` are
     size-bound (`decide`); the axis side condition is parametric (`QPEBounds`), and §3–§9 are
     parametric in `n k m anc` and in the oracle.  `m = 2` was chosen because these `decide`s are
     the only size-bound step in the file and the KERNEL completes them in ~20 s at `m = 2`;
     `m = 4` is fine for `#eval`/`#guard` (§2a) but was not attempted for `decide`.

  No `sorry`, no `native_decide`, no new axioms.  Every theorem is `#verify_clean`-gated.
-/
import FormalRV.Descent.MeasureStage
import FormalRV.Descent.QPEBounds
import FormalRV.Descent.CtrlElim
import FormalRV.Descent.PushEmbed
import FormalRV.Descent.CallInv
import FormalRV.Descent.LadderIdentify
import FormalRV.Descent.DictionaryLeg
import FormalRV.Shor.Program.ShorFull
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 400000

namespace FormalRV.Descent.ShorCapstone

open FormalRV.Descent
open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gadgets (shorGadgets)
open FormalRV.Framework (Gate)
open FormalRV.Shor.Program (shorProgram revIdx)
open GExpr Circ

/-! ## §1. The frozen program's four stages.

`shorOracleCirc` is stage 2 copied out of `ShorFull.lean:33` VERBATIM — the `forRange`, the
`ctrl`, the `embed`, the `call`, and the two `mod (pow …) (var "N")` exponent expressions, all
symbolic.  `shorProgram_stages` proves by `rfl` that the four pieces reassemble to the frozen
term, so nothing below is about a re-typed program. -/

/-- **Stage 2 of the frozen program, verbatim.**  The QPE loop. -/
def shorOracleCirc : Circ :=
  forRange "j" (lit 0) (var "m")
    (ctrl (var "j")
      (Circ.embed (var "m")
        (call "modMulMCP"
          [ var "bits", var "N"
          , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
          , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))

/-- **THE FROZEN PROGRAM IS EXACTLY THESE FOUR STAGES** (by `rfl`, so stage 2 above really is the
program's own loop and not a copy that drifted). -/
theorem shorProgram_stages :
    shorProgram
      = (prim "npar_H" [var "m"]
          ⨾ shorOracleCirc
          ⨾ prim "QFTinv" [var "m"]
          ⨾ prim "measure_phase" [var "m"]) := rfl

/-! ## §2. The stage-2 pipeline: `Circ` ↦ `Gate`. -/

/-- The three normalisation passes, in the only order that works (module header §B). -/
def shorOracleNorm (anc : Nat) : Circ :=
  (CtrlElim.Circ.elimCtrl (fun _ => lit anc) 0
    (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc))).getD .skip

/-- The pipeline, as a partial function: `none` means a pass refused. -/
def shorOracleGate? (anc : Nat) (env : VarEnv) : Option Gate :=
  match CtrlElim.Circ.elimCtrl (fun _ => lit anc) 0
          (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc)) with
  | some p => p.toGate? env []
  | none   => none

/-- The oracle `Gate`, total (use only where `shorOracleGate?` is known to succeed). -/
def shorOracleGate (anc : Nat) (env : VarEnv) : Gate :=
  (shorOracleGate? anc env).getD .I

/-! ### §2a. NUMERIC VALIDATION FIRST — every `#guard` below runs before any proof.

`m = 4` is the size the parent measured; `m = 2` is the size §10's KERNEL proofs use.  The guards
are the design check: they fail the build if any pass refuses, if the loop is not actually
unrolled, or if the T-count closed form of §7 is wrong. -/

/-- `m = 2` and `m = 4` instances of the frozen program's parameters. -/
def E2 : VarEnv := [("m", 2), ("bits", 2), ("N", 3), ("a", 2), ("ainv", 2)]
def E4 : VarEnv := [("m", 4), ("bits", 2), ("N", 3), ("a", 2), ("ainv", 2)]

-- PASS 1: the `call` really is inlined.
#guard (Circ.expand shorGadgets 22 shorOracleCirc).noCall = true
#guard (Circ.expand shorGadgets 22 shorOracleCirc).hasCall = false
-- ...and it needed the inlining: the source really does contain a call.
#guard shorOracleCirc.hasCall = true

-- PASS 2: the `embed` really is eliminated, and the capture guard passes.
#guard Circ.pushSafe (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc) = true
#guard (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc)).embedFree = true
#guard (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc)).hasOpaque = false
-- ...and it needed it.
#guard (Circ.expand shorGadgets 22 shorOracleCirc).embedFree = false

-- PASS 3: the `ctrl` really is eliminated — the pass SUCCEEDS (returns `some`).
#guard (CtrlElim.Circ.elimCtrl (fun _ => lit 13) 0
          (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc))).isSome = true
#guard (shorOracleNorm 13).ctrlFree = true
#guard (shorOracleNorm 13).noCall = true
-- ...and it needed it.
#guard (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc)).ctrlFree = false
-- ORDER IS FORCED: without `pushEmbed` first, `elimCtrl` REFUSES.
#guard (CtrlElim.Circ.elimCtrl (fun _ => lit 13) 0
          (Circ.expand shorGadgets 22 shorOracleCirc)) = none

-- PASS 4: the result is inside the `Gate` fragment, at both sizes.
#guard (shorOracleGate? 13 E2).isSome = true
#guard (shorOracleGate? 15 E4).isSome = true

-- THE ORACLE'S SHAPE.  The `forRange` is compiled as a loop and unrolled by `toGate?`, so the
-- m = 4 oracle is FOUR modular multiplications and the m = 2 oracle is TWO: T-counts 10584 and
-- 5292, both exactly 2646 per iteration.
#guard FormalRV.Resource.width (shorOracleGate 13 E2) = 14
#guard Gate.tcount (shorOracleGate 13 E2) = 5292
#guard opsOK (shorOracleGate 13 E2) = true
#guard FormalRV.Resource.width (shorOracleGate 15 E4) = 16
#guard Gate.tcount (shorOracleGate 15 E4) = 10584
#guard opsOK (shorOracleGate 15 E4) = true

-- THE ROTATION IR.  `qpeRots m (gateRots oracleG)` is stages 1–3.
#guard (gateRots (shorOracleGate 13 E2)).length = 9876
#guard (qpeRots 2 (gateRots (shorOracleGate 13 E2))).length = 9900
#guard (qpeRots 4 (gateRots (shorOracleGate 15 E4))).length = 19803
-- §7's closed form, CHECKED BEFORE IT IS PROVED: `tcount oracleG + 3·(m−1)`.
#guard countPi8L (qpeRots 2 (gateRots (shorOracleGate 13 E2))) = 5292 + 3 * 1
#guard countPi8L (qpeRots 4 (gateRots (shorOracleGate 15 E4))) = 10584 + 3 * 3
-- §3's and §4's hypotheses, CHECKED BEFORE THEY ARE PROVED.
#guard (qpeRots 2 (gateRots (shorOracleGate 13 E2))).all
        (fun r => sortedStrict r.axis && decide (PauliProduct.width r.axis ≤ 14)
                    && !r.axis.isEmpty) = true

-- A SMALL END-TO-END EVALUATION of §6's object (`lowerFlat` is not tail-recursive, so the m = 2
-- program itself overflows the interpreter; this is the same pipeline on a toy oracle).
#guard PPMProg.wf (lowerFlat 5 0 (qpeRots 2 (gateRots (.seq (.CCX 2 3 4) (.CX 2 3))))) = true
#guard FormalRV.Resource.countMagicT
        (lowerFlat 5 0 (qpeRots 2 (gateRots (.seq (.CCX 2 3 4) (.CX 2 3))))) = 7 + 3 * 1
#guard PPMProg.wf (lowerFlat 5 0 (qpeRots 2 (gateRots (.seq (.CCX 2 3 4) (.CX 2 3))))
        ++ Prims.measurePhasePPM 5
             (PPMProg.cwidth (lowerFlat 5 0 (qpeRots 2 (gateRots (.seq (.CCX 2 3 4) (.CX 2 3))))))
             2) = true

/-! ### §2b. The pipeline's STRUCTURAL guarantees, parametrically.

These are what entitle `toGate?` to succeed; they are NOT a semantic faithfulness claim (header
§D.6). -/

/-- The normalised stage-2 program is `embed`-free — `pushEmbed`'s own theorem, instantiated. -/
theorem shorOracleNorm_pre_embedFree :
    (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc)).embedFree = true :=
  PushEmbed.pushEmbed_embedFree _ _

/-- The normalised stage-2 program has no `call` — `pushEmbed`'s theorem over `CallInv`'s. -/
theorem shorOracleNorm_pre_noCall :
    (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc)).noCall = true :=
  PushEmbed.pushEmbed_noCall _ _ (by decide)

/-- **The pass output is control-free** — `elimCtrl`'s own theorem, so this holds for EVERY `anc`
at which the pass succeeds, not just the ones §10 evaluates. -/
theorem shorOracleNorm_ctrlFree (anc : Nat) (p : Circ)
    (h : CtrlElim.Circ.elimCtrl (fun _ => lit anc) 0
          (Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 shorOracleCirc)) = some p) :
    p.ctrlFree = true :=
  CtrlElim.elimCtrl_ctrlFree _ _ 0 p h

/-! ## §3. ★ NEW: the lowered rotation program is a WELL-FORMED `PPMProg`.

`Lowering.lean` proves `lowerFlat`'s magic-`T`, `cwidth` and magic-`CCZ`.  It does not prove `wf`,
and `wf` is what DELIVERABLE 1 asks for.  Reading `lowerRot` against `PPMStmt.wfAt`, one rotation
lowers well-formedly exactly when its axis is (i) canonical, (ii) below the ancilla base `a` — so
that `axis ++ [⟨a, Z⟩]` is still canonical — and (iii) NONEMPTY, which `.frame` and `.correct`
both require.  That third condition is the one nothing in the repo had; §4 supplies it. -/

/-- The per-rotation obligation of `lowerRot`. -/
def RotOK (a : Nat) (r : Rot) : Prop :=
  sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ a ∧ r.axis ≠ []

theorem RotOK.mono {a b : Nat} {r : Rot} (h : RotOK a r) (hab : a ≤ b) : RotOK b r :=
  ⟨h.1, Nat.le_trans h.2.1 hab, h.2.2⟩

/-- Appending a factor STRICTLY ABOVE everything in a canonical product keeps it canonical.
This is the ancilla-threading invariant of `lowerRot`, isolated. -/
theorem sortedStrict_append_top :
    ∀ (P : PauliProduct) (a : Nat) (k : PKind),
      sortedStrict P = true → PauliProduct.width P ≤ a →
      sortedStrict (P ++ [⟨a, k⟩]) = true
  | [],           _, _, _,  _  => rfl
  | [f],          a, k, _,  hw => by
      have hwu : max (f.qubit + 1) (PauliProduct.width ([] : PauliProduct)) ≤ a := hw
      have hfa : f.qubit < a := by
        have := le_trans (le_max_left (f.qubit + 1) (PauliProduct.width ([] : PauliProduct))) hwu
        omega
      show (decide (f.qubit < a) && sortedStrict [(⟨a, k⟩ : PFactor)]) = true
      rw [decide_eq_true hfa]; rfl
  | f :: g :: t,  a, k, hs, hw => by
      simp only [sortedStrict, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hwu : max (f.qubit + 1) (PauliProduct.width (g :: t)) ≤ a := hw
      have hw' : PauliProduct.width (g :: t) ≤ a :=
        le_trans (le_max_right (f.qubit + 1) (PauliProduct.width (g :: t))) hwu
      have ih := sortedStrict_append_top (g :: t) a k hs.2 hw'
      show (decide (f.qubit < g.qubit) && sortedStrict ((g :: t) ++ [(⟨a, k⟩ : PFactor)])) = true
      rw [ih, decide_eq_true hs.1]; rfl

/-- Nonemptiness in the Boolean form `wfAt` uses. -/
theorem isEmpty_eq_false_of_ne {P : PauliProduct} (h : P ≠ []) : P.isEmpty = false := by
  cases P with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- **ONE ROTATION LOWERS WELL-FORMEDLY.**  `lowerRot a c r` binds exactly `rotSlots r` slots
starting at `c`, and every product it writes is canonical and nonempty. -/
theorem lowerRot_wfFrom (a c : Nat) (r : Rot) (h : RotOK a r) :
    PPMProg.wfFrom c (lowerRot a c r) = true := by
  obtain ⟨hs, hw, hne⟩ := h
  have hne' : r.axis.isEmpty = false := isEmpty_eq_false_of_ne hne
  have hsa : sortedStrict (r.axis ++ [(⟨a, PKind.z⟩ : PFactor)]) = true :=
    sortedStrict_append_top r.axis a .z hs hw
  have hsae : (r.axis ++ [(⟨a, PKind.z⟩ : PFactor)]).isEmpty = false := by
    cases r.axis <;> rfl
  unfold lowerRot
  cases hang : r.angle
  · rfl
  · simp [PPMProg.wfFrom, PPMStmt.wfAt, hs, hne']
  · cases hneg : r.neg <;>
      simp [PPMProg.wfFrom, PPMStmt.wfAt, PPMStmt.binds, hs, hne', hsa, hsae, sortedStrict]
  · cases hneg : r.neg <;>
      simp [PPMProg.wfFrom, PPMStmt.wfAt, PPMStmt.binds, hs, hne', hsa, hsae, sortedStrict]

/-- **★ THE LOWERED ROTATION PROGRAM IS WELL FORMED**, from any slot base `c`.  Note the ancilla
base only ever INCREASES along `lowerFlat`, so a single bound `a` for the whole sequence suffices
(`RotOK.mono`). -/
theorem lowerFlat_wfFrom :
    ∀ (rs : List Rot) (a c : Nat), (∀ r ∈ rs, RotOK a r) →
      PPMProg.wfFrom c (lowerFlat a c rs) = true
  | [],      _, _, _ => rfl
  | r :: rs, a, c, h => by
      show PPMProg.wfFrom c (lowerRot a c r ++ lowerFlat (a + rotAnc r) (c + rotSlots r) rs) = true
      rw [PPMProg.wfFrom_append, lowerRot_cwidth,
          lowerRot_wfFrom a c r (h r (List.mem_cons_self ..)),
          lowerFlat_wfFrom rs (a + rotAnc r) (c + rotSlots r)
            (fun r' hr' => (h r' (List.mem_cons_of_mem _ hr')).mono (Nat.le_add_right _ _)),
          Bool.and_self]

/-- The slot-base-`0` corollary: `PPMProg.wf`. -/
theorem lowerFlat_wf (rs : List Rot) (a : Nat) (h : ∀ r ∈ rs, RotOK a r) :
    PPMProg.wf (lowerFlat a 0 rs) = true :=
  lowerFlat_wfFrom rs a 0 h

/-! ## §4. Axis NONEMPTINESS over the QPE ladder.

`QPEBounds` propagates `sortedStrict ∧ width ≤ n` through `qpeRots`, arm by arm.  §3 needs a THIRD
conjunct, and rather than re-run that induction for one more predicate, §4a proves it ONCE for an
ARBITRARY predicate closed under the ladder's three generators (`hGate`, `cnotGate`, `csDagRots`).
Anything else needed later about `qpeRots` — kinds, angle sets, wire supports — is now one lemma
away. -/

/-! ### §4a. The generic propagation. -/

theorem swapRots_forall {P : Rot → Prop}
    (hc : ∀ (c t : Nat), ∀ r ∈ (cnotGate c t).flatten, P r) (i j : Nat) :
    ∀ r ∈ swapRots i j, P r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact hc i j r h'
    · exact hc j i r h'
  · exact hc i j r h

theorem bitRevRots_forall {P : Rot → Prop}
    (hc : ∀ (c t : Nat), ∀ r ∈ (cnotGate c t).flatten, P r) (k : Nat) :
    ∀ r ∈ bitRevRots k, P r := by
  intro r hr
  obtain ⟨i, _, hri⟩ := List.mem_flatMap.mp hr
  exact swapRots_forall hc i (k - 1 - i) r hri

theorem aqftLadderLow_forall {P : Rot → Prop}
    (hh : ∀ (q : Nat), ∀ r ∈ (hGate q).flatten, P r)
    (hd : ∀ (t : Nat), ∀ r ∈ csDagRots t, P r) :
    ∀ (t : Nat), ∀ r ∈ aqftLadderLow t, P r
  | 0,     r, hr => by cases hr
  | t + 1, r, hr => by
      rcases List.mem_append.mp hr with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact hd t r h'
        · exact hh t r h'
      · exact aqftLadderLow_forall hh hd t r h

theorem hLayerRots_forall {P : Rot → Prop}
    (hh : ∀ (q : Nat), ∀ r ∈ (hGate q).flatten, P r) (k : Nat) :
    ∀ r ∈ hLayerRots k, P r := by
  intro r hr
  obtain ⟨q, _, hrq⟩ := List.mem_flatMap.mp hr
  exact hh q r hrq

theorem aqft2Rots_forall {P : Rot → Prop}
    (hh : ∀ (q : Nat), ∀ r ∈ (hGate q).flatten, P r)
    (hc : ∀ (c t : Nat), ∀ r ∈ (cnotGate c t).flatten, P r)
    (hd : ∀ (t : Nat), ∀ r ∈ csDagRots t, P r) :
    ∀ (k : Nat), ∀ r ∈ aqft2Rots k, P r
  | 0,     r, hr => by cases hr
  | k + 1, r, hr => by
      rcases List.mem_append.mp hr with h | h
      · exact bitRevRots_forall hc (k + 1) r h
      · rcases List.mem_append.mp h with h' | h'
        · exact hh k r h'
        · exact aqftLadderLow_forall hh hd k r h'

/-- **★ GENERIC PROPAGATION THROUGH `qpeRots`.**  The QPE ladder is generated by exactly three
gadgets; a predicate holding on all three and on the oracle holds on every rotation of the whole
QPE sequence.  (`QPEBounds.qpeRots_bnd` is the same shape for the width predicate, but its base
cases carry side conditions, so the two cannot share a single statement.) -/
theorem qpeRots_forall {P : Rot → Prop}
    (hh : ∀ (q : Nat), ∀ r ∈ (hGate q).flatten, P r)
    (hc : ∀ (c t : Nat), ∀ r ∈ (cnotGate c t).flatten, P r)
    (hd : ∀ (t : Nat), ∀ r ∈ csDagRots t, P r)
    (k : Nat) (oracle : List Rot) (ho : ∀ r ∈ oracle, P r) :
    ∀ r ∈ qpeRots k oracle, P r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hLayerRots_forall hh k r h
  · rcases List.mem_append.mp h with h' | h'
    · exact ho r h'
    · exact aqft2Rots_forall hh hc hd k r h'

/-! ### §4b. The instance §3 needs: every axis is nonempty. -/

theorem hGate_ne (q : Nat) : ∀ r ∈ (hGate q).flatten, r.axis ≠ [] := by
  intro r hr
  simp only [hGate, rot1, List.append_assoc, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp

theorem cnotGate_ne (c t : Nat) : ∀ r ∈ (cnotGate c t).flatten, r.axis ≠ [] := by
  intro r hr
  simp only [cnotGate, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · show mk2 c .z t .x ≠ []
    unfold mk2; by_cases h : c < t <;> simp [h]
  · simp
  · simp

theorem cczGate_ne (x y z : Nat) : ∀ r ∈ (cczGate x y z).flatten, r.axis ≠ [] := by
  intro r hr
  simp only [cczGate, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem csDagRots_ne (t : Nat) : ∀ r ∈ csDagRots t, r.axis ≠ [] := by
  intro r hr
  simp only [csDagRots, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp

/-- Every rotation the Gate-IR compiler emits has a nonempty axis — unconditionally (no `opsOK`
needed: `gateRots .I = []` contributes nothing). -/
theorem gateRots_ne (g : Gate) : ∀ r ∈ gateRots g, r.axis ≠ [] := by
  induction g with
  | I => intro r hr; cases hr
  | X q =>
      intro r hr
      simp only [gateRots, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; simp
  | CX c t => exact cnotGate_ne c t
  | CCX a b t =>
      intro r hr
      simp only [gateRots, List.mem_append] at hr
      rcases hr with (h | h) | h
      · exact hGate_ne t r h
      · exact cczGate_ne _ _ _ r h
      · exact hGate_ne t r h
  | seq g h ihg ihh =>
      intro r hr
      simp only [gateRots, List.mem_append] at hr
      rcases hr with h' | h'
      · exact ihg r h'
      · exact ihh r h'

/-- **★ EVERY AXIS IN `qpeRots k (gateRots g)` IS NONEMPTY.** -/
theorem qpeRots_axis_ne_nil (k : Nat) (g : Gate) :
    ∀ r ∈ qpeRots k (gateRots g), r.axis ≠ [] :=
  qpeRots_forall hGate_ne cnotGate_ne csDagRots_ne k (gateRots g) (gateRots_ne g)

/-! ## §5. The two combined: `RotOK` for the whole QPE sequence. -/

/-- The `RotOK` obligation of §3, discharged for `qpeRots` from the oracle's `opsOK`/`width`
alone: the width half is `QPEBounds` (parametric), the nonemptiness half is §4b. -/
theorem qpeRots_RotOK (k n : Nat) (hk : k ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    ∀ r ∈ qpeRots k (gateRots g), RotOK n r := by
  intro r hr
  obtain ⟨h1, h2⟩ := QPEBounds.qpeRots_gate_bnd k n hk g hops hw r hr
  exact ⟨h1, h2, qpeRots_axis_ne_nil k g r hr⟩

/-- The stages-1–3 PPM program is well formed. -/
theorem lowerFlat_qpe_wf (k n : Nat) (hk : k ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf (lowerFlat n 0 (qpeRots k (gateRots g))) = true :=
  lowerFlat_wf _ n (qpeRots_RotOK k n hk g hops hw)

/-! ## §6. `shorPPM` — the WHOLE compiled program, and DELIVERABLE 1. -/

/-- **THE WHOLE COMPILED PROGRAM.**  Stages 1–3 (`qpeRots`, lowered by `lowerFlat`), then stage 4
(the phase-register measure-and-reset sweep) at the slot base the prefix leaves behind.

`n` = total qubit width, `k+1` = number of phase wires used by the QPE ladder, `m` = number of
phase wires swept, `anc` = the sweep's ancilla base, `g` = the stage-2 oracle. -/
def shorPPM (n k m anc : Nat) (g : Gate) : PPMProg :=
  lowerFlat n 0 (qpeRots (k + 1) (gateRots g))
    ++ Prims.measurePhasePPM anc
         (PPMProg.cwidth (lowerFlat n 0 (qpeRots (k + 1) (gateRots g)))) m

/-- **★★ DELIVERABLE 1 — THE WHOLE COMPILED PROGRAM IS A WELL-FORMED `PPMProg`.**  Every outcome
slot binds in order, every correction reads an already-bound slot, every Pauli product is
canonical and nonempty — across ALL FOUR stages, at every `n k m anc` and every oracle satisfying
the two Gate-IR side conditions.  Nothing here is `decide`d. -/
theorem shorPPM_wf (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf (shorPPM n k m anc g) = true :=
  MeasureStage.lowerFlat_append_sweep_wf n (qpeRots (k + 1) (gateRots g)) anc m
    (lowerFlat_qpe_wf (k + 1) n hk g hops hw)

/-! ## §7. DELIVERABLE 2 — the whole program's magic-`T` budget, in closed form. -/

/-- The flat-list form of the repo's QPE T-count theorem (`qpeSchedule_gate_countPi8` is stated
after scheduling; scheduling preserves the count on the nose). -/
theorem qpeRots_gate_countPi8L (k : Nat) (g : Gate) :
    countPi8L (qpeRots (k + 1) (gateRots g)) = Gate.tcount g + 3 * k := by
  have h := qpeSchedule_gate_countPi8 k g
  rw [qpeSchedule, scheduleList_countPi8] at h
  exact h

/-- **★★ DELIVERABLE 2 — THE WHOLE PROGRAM'S MAGIC-`T` COUNT.**  Stage 2 contributes the oracle's
own `Gate.tcount`; stage 3 contributes `3·k` (three `T`s per kept adjacent controlled-`S†` of the
banded IQFT); stages 1 and 4 contribute NOTHING — the H layer is Clifford and measurement is
magic-free.  Parametric: no `decide`, no concrete size. -/
theorem shorPPM_magicT (n k m anc : Nat) (g : Gate) :
    FormalRV.Resource.countMagicT (shorPPM n k m anc g) = Gate.tcount g + 3 * k := by
  show FormalRV.Resource.countMagicT
        (lowerFlat n 0 (qpeRots (k + 1) (gateRots g)) ++ Prims.measurePhasePPM _ _ m) = _
  rw [MeasureStage.append_sweep_magicT, lowerFlat_magicT, qpeRots_gate_countPi8L]

/-- The companion column: the whole program binds one outcome slot pair per non-Clifford rotation
plus one per swept phase wire. -/
theorem shorPPM_cwidth (n k m anc : Nat) (g : Gate) :
    PPMProg.cwidth (shorPPM n k m anc g)
      = ((qpeRots (k + 1) (gateRots g)).map rotSlots).sum + m := by
  show PPMProg.cwidth (lowerFlat n 0 (qpeRots (k + 1) (gateRots g))
        ++ Prims.measurePhasePPM _ _ m) = _
  rw [MeasureStage.append_sweep_cwidth, lowerFlat_cwidth]

/-! ## §8. ★★★ DELIVERABLE 3 — THE CAPSTONE. -/

/-- **★★★ THE WHOLE FROZEN VANILLA-SHOR PROGRAM COMPILES TO PPM, AND THE COMPILED PROGRAM IS
SEMANTICALLY CORRECT.**

On EVERY measurement branch `ω`, the compiled PPM program of ALL FOUR stages of `shorProgram`

    lowerFlat n 0 (qpeRots (k+1) (gateRots g))  ++  measurePhasePPM anc … m
    ├────────────── stages 1, 2, 3 ─────────────┤    └──── stage 4 ────┘

applied to `ψ ⊗ ancillas` equals the explicit branch scalar

    branchScalar ω … · (iqftPhase k · gphase g · ((−i)·(√2/2))^(k+1))

times the STAGE-4 OPERATOR applied to the QPE closed form

    (iqftMat n k · applyMat n g · hLayerMat n (k+1)) · ψ

with the ancilla register in its collapsed configuration.  Reading right to left inside the closed
form: `hLayerMat` is stage 1, `applyMat g` is stage 2, `iqftMat` is stage 3, and the outer
`progDenote … (measurePhasePPM …)` is stage 4.

**Which stage is exact and which is approximate** (header §D):
  1. stage 1 — EXACT (`hLayerMat`, no error term);
  2. stage 2 — EXACT (`applyMat n g`, no error term);
  3. stage 3 — **APPROXIMATE**: `iqftMat` is the BANDED (cutoff-2) inverse QFT, and this is the
     ONLY inexactness in the theorem.  §9 says what bounds it and what does not yet connect;
  4. stage 4 — EXACT, and genuinely composed (not a factorisation that drops it).

**Residual assumptions**, all inherited from `lowerShorQPE_denote` and none added:
  `hops : opsOK g = true`, `hw : width g ≤ n`, `hk : k+1 ≤ n`, and the axis-shape condition — the
  last of which is DISCHARGED here from the first two by `QPEBounds`, so the caller supplies only
  three.  §10 discharges all three at concrete parameters.

**What this does NOT say** (header §D.5, §D.6): nothing about the PROBABILITY of `ω` (no Born
sum), and nothing connecting `g` to the frozen loop's `Circ.applyNat` action — `g` is the
compiler's output for stage 2, and its `applyNat`-faithfulness is the named open gap. -/
theorem shorProgram_compiles_and_realizes
    (n k m anc : Nat) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote
        (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots g)))) ω []
        (shorPPM n k m anc g)).mulVec
      (stateOver (ancAmps (qpeRots (k + 1) (gateRots g)))
        (ancAmps (qpeRots (k + 1) (gateRots g))) n ψ)
    = (branchScalar ω (qpeRots (k + 1) (gateRots g)) 0
        * (iqftPhase k * gphase g
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote
          (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots g)))) ω
          (MeasureStage.afterTrace ω [] (lowerFlat n 0 (qpeRots (k + 1) (gateRots g))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlat n 0 (qpeRots (k + 1) (gateRots g)))) m)).mulVec
        (stateOver (ancAmps (qpeRots (k + 1) (gateRots g)))
          (ancOutAmps ω (qpeRots (k + 1) (gateRots g)) 0) n
          ((iqftMat n k * applyMat n g * hLayerMat n (k + 1)).mulVec ψ)) := by
  have hb := QPEBounds.qpeRots_gate_bnd (k + 1) n hk g hops hw
  have h := MeasureStage.lowerShorQPE_then_sweep n k m g hops hw hk hb anc ω [] ψ
  rw [MeasureStage.afterTrace_length] at h
  simpa only [List.length_nil, Nat.zero_add, shorPPM] using h

/-- **THE READ-OFF.**  In every branch of the whole compiled program, the output amplitude at every
basis index whose phase register is not all-zero vanishes: the phase register really was measured
and reset by stage 4.

HONEST FLAG (inherited from `MeasureStage`, and it matters): this does NOT carry `hops`/`hw`/`hk`,
because it does not use them — §7 of `MeasureStage` clears the phase register whatever the prefix
did.  The theorem that consumes the QPE semantics is `shorProgram_compiles_and_realizes` above;
this is its structural companion and must not be cited as more. -/
theorem shorPPM_phase_register_cleared
    (n k m anc : Nat) (g : Gate)
    (hm : m ≤ ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots g))))
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ)
    (y : Fin (2 ^ ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots g)))))
    (b : Nat) (hb : b < m) (hyb : (y : Nat).testBit b = true) :
    (progDenote
        (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots g)))) ω []
        (shorPPM n k m anc g)).mulVec
      (stateOver (ancAmps (qpeRots (k + 1) (gateRots g)))
        (ancAmps (qpeRots (k + 1) (gateRots g))) n ψ) y = 0 := by
  have h := MeasureStage.lowerShorQPE_then_sweep_clears n k m g hm anc ω [] ψ y b hb hyb
  rw [MeasureStage.afterTrace_length] at h
  simpa only [List.length_nil, Nat.zero_add, shorPPM] using h

/-! ## §9. DELIVERABLE 4 — the ONE inexactness, named and connected as far as it goes.

Stage 3 is the banded inverse QFT.  Two links exist in the repo, and ONE does not:

  **Link A (EXISTS).**  `Descent.Dictionary.bandedIQFT_dictionary`:
      `uc_eval (bandedIQFT n k) = (√2/2)^(k+1) • (revPerm n * iqftMat n k * revPerm n)`.
  So the capstone's `iqftMat n k` IS a real `BaseUCom`'s `uc_eval`, up to the bit-reversal
  conjugation and one explicit scalar.  This is what crosses the LSB/MSB convention boundary.

  **Link B (EXISTS).**  `Descent.LadderIdentify.real_QFTinv_layer_banded_error`:
      `‖uc_eval (SQIRPort.real_QFTinv_layer n) − approxCountdownMat n c n * uc_eval (bit_reversal_swaps n)‖ ≤ n · 2π/2^c`.
  So the cutoff-`c` countdown is within `n·2π/2^c` of the repo's REAL exact inverse-QFT layer.

  **THE MISSING LINK (named, not papered over).**  Link A's `bandedIQFT n k` and Link B's
  `approxCountdownMat n c n * uc_eval (bit_reversal_swaps n)` are two DIFFERENT Lean objects that
  ought to coincide at `c = 2, n = k+1`: the first is `DictionaryLeg`'s `BaseUCom` mirror of the
  rotation IR's `aqft2Rots`, the second is `LadderIdentify`'s matrix recursion over the countdown.
  Both are "keep the adjacent controlled-`S†` at every target, drop the rest", but they are built
  by different recursions in different files and NOTHING in the repo identifies them.  That
  identification is the honest open item; it is a circuit-identity proof, not an analytic one.

  §9's theorem is therefore the **one-named-lemma reduction**: assume exactly that identity and
  the banded error bound transfers to the capstone's own `iqftMat`.  Its hypothesis `hlink` is a
  Prop the reader can inspect — both sides are concrete repo objects — and nothing else in this
  file depends on it. -/

open FormalRV.Descent.Dictionary (bandedIQFT bandedIQFT_dictionary revPerm)
open FormalRV.Descent.LadderIdentify (approxCountdownMat real_QFTinv_layer_banded_error)
open FormalRV.Framework (BaseUCom uc_eval Square)
open scoped Matrix.Norms.L2Operator

/-- **★ DELIVERABLE 4 — STAGE 3's ERROR, TRANSFERRED TO THE CAPSTONE'S OWN OBJECT, modulo ONE
NAMED CIRCUIT IDENTITY.**  Given `hlink` — that `LadderIdentify`'s cutoff-`c` countdown approximant
is `DictionaryLeg`'s banded-IQFT circuit — the capstone's `iqftMat n k`, put back in the `uc_eval`
convention by the bit-reversal conjugation, is within `n · 2π/2^c` of the repo's REAL exact
inverse-QFT layer.

CONSTANT HONESTY: at `c = 2` (the band `aqft2Rots` actually keeps) the bound is `n·π`, which is
above the trivial two-unitary ceiling `2` for every `n ≥ 1`, i.e. NOT numerically informative; and
`LayerWeld.cliffordT_and_informative_incompatible` proves the exactly-Clifford+T regime and the
accuracy-informative regime are DISJOINT at width ≥ 2.  So this is a correct transfer of a bound
that is, at the band the compiler actually uses, not yet useful — which is exactly why it is
stated as a reduction and not advertised as a result. -/
theorem shorPPM_banded_error_of_link (n k c : Nat) (hn : 0 < n) (hc : 1 ≤ c) (hk : k + 1 ≤ n)
    (hlink : approxCountdownMat n c n
        * uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n)
      = uc_eval (bandedIQFT n k)) :
    ‖(uc_eval (FormalRV.SQIRPort.real_QFTinv_layer n : BaseUCom n) : Square n)
        - (Real.sqrt 2 / 2 : ℂ) ^ (k + 1) • (revPerm n * iqftMat n k * revPerm n)‖
      ≤ (n : ℝ) * (2 * Real.pi / 2 ^ c) := by
  rw [← bandedIQFT_dictionary n k hk, ← hlink]
  exact real_QFTinv_layer_banded_error n c hn hc

/-! ## §10. DELIVERABLE 5 — the concrete, NON-VACUOUS instance.

`#verify_clean` sees axioms, not satisfiability, and §6–§8 are all hypothetical in
`opsOK g`/`width g ≤ n`.  This section discharges them at the FROZEN PROGRAM'S OWN PARAMETERS with
its OWN oracle — not a toy `Gate` — so the capstone is applied, not merely stated.

    m = 2 phase wires, bits = 2, N = 3, a = ainv = 2,  ancilla wire 13,  n = 14,  k = 1.

The oracle is `shorOracleGate 13 E2`: the compiled `forRange`-over-`j` loop with BOTH iterations,
width 14, T-count 5292.  `m = 2` (not 4) because these `decide`s are the only size-bound step in
the whole file and the kernel completes them in ~20 s at `m = 2`; §2a's `#guard`s carry the `m = 4`
numbers. -/

/-- The frozen program's stage-2 oracle at `m = 2, bits = 2, N = 3, a = ainv = 2`. -/
def shorOracleG2 : Gate := shorOracleGate 13 E2

/-- Side condition 1, at the frozen parameters. -/
theorem shorOracleG2_opsOK : opsOK shorOracleG2 = true := by decide

/-- Side condition 2, at the frozen parameters. -/
theorem shorOracleG2_width : FormalRV.Resource.width shorOracleG2 ≤ 14 := by decide

/-- The oracle's T-count, computed by the KERNEL from the compiler's output (not transcribed). -/
theorem shorOracleG2_tcount : Gate.tcount shorOracleG2 = 5292 := by decide

/-- **THE COMPILED FROZEN PROGRAM AT `m = 2` IS WELL FORMED** — `shorPPM_wf` applied. -/
theorem shorPPM_wf_at_m2 :
    PPMProg.wf (shorPPM 14 1 2 14 shorOracleG2) = true :=
  shorPPM_wf 14 1 2 14 (by omega) shorOracleG2 shorOracleG2_opsOK shorOracleG2_width

/-- **THE COMPILED FROZEN PROGRAM AT `m = 2` HAS MAGIC-`T` BUDGET 5295** = 5292 (the two modular
multiplications) + 3 (the banded IQFT's one kept controlled-`S†`) + 0 (H layer) + 0 (measurement). -/
theorem shorPPM_magicT_at_m2 :
    FormalRV.Resource.countMagicT (shorPPM 14 1 2 14 shorOracleG2) = 5295 := by
  rw [shorPPM_magicT, shorOracleG2_tcount]

/-- **★★★ THE CAPSTONE, APPLIED — no hypotheses left.**  The whole frozen vanilla-Shor program at
`m = 2, bits = 2, N = 3, a = ainv = 2`, compiled through all four passes to a well-formed PPM
program, realizes the QPE closed form on every measurement branch.  This is
`shorProgram_compiles_and_realizes` with every side condition discharged, which is what makes the
parametric statement NON-VACUOUS: the hypotheses are jointly satisfiable, at the frozen program's
own oracle. -/
theorem shorProgram_compiles_and_realizes_at_m2
    (ω : Nat → Bool) (ψ : Fin (2 ^ 14) → ℂ) :
    (progDenote
        (ampsWidth 14 (ancAmps (qpeRots 2 (gateRots shorOracleG2)))) ω []
        (shorPPM 14 1 2 14 shorOracleG2)).mulVec
      (stateOver (ancAmps (qpeRots 2 (gateRots shorOracleG2)))
        (ancAmps (qpeRots 2 (gateRots shorOracleG2))) 14 ψ)
    = (branchScalar ω (qpeRots 2 (gateRots shorOracleG2)) 0
        * (iqftPhase 1 * gphase shorOracleG2
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ 2))
      • (progDenote
          (ampsWidth 14 (ancAmps (qpeRots 2 (gateRots shorOracleG2)))) ω
          (MeasureStage.afterTrace ω [] (lowerFlat 14 0 (qpeRots 2 (gateRots shorOracleG2))))
          (Prims.measurePhasePPM 14
            (PPMProg.cwidth (lowerFlat 14 0 (qpeRots 2 (gateRots shorOracleG2)))) 2)).mulVec
        (stateOver (ancAmps (qpeRots 2 (gateRots shorOracleG2)))
          (ancOutAmps ω (qpeRots 2 (gateRots shorOracleG2)) 0) 14
          ((iqftMat 14 1 * applyMat 14 shorOracleG2 * hLayerMat 14 2).mulVec ψ)) :=
  shorProgram_compiles_and_realizes 14 1 2 14 shorOracleG2
    shorOracleG2_opsOK shorOracleG2_width (by omega) ω ψ

/-- **NON-VACUITY, spelled out as one Prop.**  The capstone's three hypotheses hold JOINTLY at the
frozen program's own oracle, and that oracle is NOT trivial: width 14 and T-count 5292 > 0, i.e.
two genuine modular multiplications.  §2a's `#guard`s add that the compiled QPE sequence has 9900
rotations (9876 oracle + 6 H-layer + 18 banded IQFT).  (A capstone whose hypotheses were jointly
contradictory would still pass `#verify_clean`; this is the check that catches that.) -/
theorem shorCapstone_hypotheses_witness :
    opsOK shorOracleG2 = true
      ∧ FormalRV.Resource.width shorOracleG2 ≤ 14
      ∧ (1 : Nat) + 1 ≤ 14
      ∧ Gate.tcount shorOracleG2 = 5292
      ∧ 0 < Gate.tcount shorOracleG2 :=
  ⟨shorOracleG2_opsOK, shorOracleG2_width, by omega, shorOracleG2_tcount,
   by rw [shorOracleG2_tcount]; omega⟩

/-! ## §11. Gates. -/

#verify_clean FormalRV.Descent.ShorCapstone.shorProgram_stages
#verify_clean FormalRV.Descent.ShorCapstone.shorOracleNorm_pre_embedFree
#verify_clean FormalRV.Descent.ShorCapstone.shorOracleNorm_pre_noCall
#verify_clean FormalRV.Descent.ShorCapstone.shorOracleNorm_ctrlFree
#verify_clean FormalRV.Descent.ShorCapstone.RotOK.mono
#verify_clean FormalRV.Descent.ShorCapstone.sortedStrict_append_top
#verify_clean FormalRV.Descent.ShorCapstone.isEmpty_eq_false_of_ne
#verify_clean FormalRV.Descent.ShorCapstone.lowerRot_wfFrom
#verify_clean FormalRV.Descent.ShorCapstone.lowerFlat_wfFrom
#verify_clean FormalRV.Descent.ShorCapstone.lowerFlat_wf
#verify_clean FormalRV.Descent.ShorCapstone.swapRots_forall
#verify_clean FormalRV.Descent.ShorCapstone.bitRevRots_forall
#verify_clean FormalRV.Descent.ShorCapstone.aqftLadderLow_forall
#verify_clean FormalRV.Descent.ShorCapstone.hLayerRots_forall
#verify_clean FormalRV.Descent.ShorCapstone.aqft2Rots_forall
#verify_clean FormalRV.Descent.ShorCapstone.qpeRots_forall
#verify_clean FormalRV.Descent.ShorCapstone.hGate_ne
#verify_clean FormalRV.Descent.ShorCapstone.cnotGate_ne
#verify_clean FormalRV.Descent.ShorCapstone.cczGate_ne
#verify_clean FormalRV.Descent.ShorCapstone.csDagRots_ne
#verify_clean FormalRV.Descent.ShorCapstone.gateRots_ne
#verify_clean FormalRV.Descent.ShorCapstone.qpeRots_axis_ne_nil
#verify_clean FormalRV.Descent.ShorCapstone.qpeRots_RotOK
#verify_clean FormalRV.Descent.ShorCapstone.lowerFlat_qpe_wf
#verify_clean FormalRV.Descent.ShorCapstone.shorPPM_wf
#verify_clean FormalRV.Descent.ShorCapstone.qpeRots_gate_countPi8L
#verify_clean FormalRV.Descent.ShorCapstone.shorPPM_magicT
#verify_clean FormalRV.Descent.ShorCapstone.shorPPM_cwidth
#verify_clean FormalRV.Descent.ShorCapstone.shorProgram_compiles_and_realizes
#verify_clean FormalRV.Descent.ShorCapstone.shorPPM_phase_register_cleared
#verify_clean FormalRV.Descent.ShorCapstone.shorPPM_banded_error_of_link
#verify_clean FormalRV.Descent.ShorCapstone.shorOracleG2_opsOK
#verify_clean FormalRV.Descent.ShorCapstone.shorOracleG2_width
#verify_clean FormalRV.Descent.ShorCapstone.shorOracleG2_tcount
#verify_clean FormalRV.Descent.ShorCapstone.shorPPM_wf_at_m2
#verify_clean FormalRV.Descent.ShorCapstone.shorPPM_magicT_at_m2
#verify_clean FormalRV.Descent.ShorCapstone.shorProgram_compiles_and_realizes_at_m2
#verify_clean FormalRV.Descent.ShorCapstone.shorCapstone_hypotheses_witness

end FormalRV.Descent.ShorCapstone
