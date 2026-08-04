/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Workspace
  ───────────────────────────────────────────────────
  CERTIFICATE tier.  THE LOOP RULE for Arm A's window fold, instantiated — the *prerequisite* of
  plan item 15.

  ## ⚠ THIS IS NOT ITEM 15, and the distinction matters

  Item 15 is "port `multiplyAddAt_consumed_fold` + M1/M2/M3 (`ModExpAtFullOutput.lean:154/:265/
  :282/:299`) to the runway layout".  **That payload is untouched here**, and it is on a DIFFERENT
  RAIL: those theorems are stated over `EGate.applyNat (seqAll ((List.range n).map …))`, whereas
  everything below is `Circ.denote` / `Circ.applyNat`.  They do not compose without
  `CircEGateBridge.denote_eq_toEGate`, which is available at the `gLaRwAt … gMultiplicationRw`
  altitude and provably NOT above it (`mzOnly_rejects_mzRecord`).

  What this module supplies is the thing item 15 could not previously assume: a way to cross a
  `forRange` with a workspace claim at all.  Item 15 remains OPEN.

  ## Why this could not be written before this session

  `Contract.Sequential` is BINARY (`Obligation.lean:363`), and there was **no loop or fold rule for
  any ancilla obligation, in any IR**, while every GE2021 gadget is a loop.  So a workspace claim
  could not cross `forRange "k" 0 numWin` at all.  `Contract/Instances/CircIR.lean` now carries
  `denote_forRange_invariant` / `preservesInvariant_forRange` / `applyNat_forRange_invariant` over
  `Circ.denote`'s and `Circ.applyNat`'s own `List.foldl`, and this module is what they were for.

  ## The rail: `denote`, not `applyNat`

  Arm A's window body reaches `unaryQROMSeg`, which releases its AND-tree with `Circ.mz`, so
  `classicalFree = false` (`CircEGateBridge.segProg_not_classicalFree`, `by decide`) and `applyNat`
  is literally blind to it — `measure` and `cif` are the identity there.  `Circ.denote`, over
  `(qubits, classical bits)`, is the honest semantics, so the fold rules are instantiated at
  `denote`.  The `applyNat` twin is supplied too, for a caller working strictly below the QROM
  (e.g. the runway adder, whose `Runway/Workspace.lean` certificates ARE on that rail).

  ## ⚠ Note A-7 — the windows OVERLAP, and that is fine; the plan's conclusion is not

  Re-derived from `GE2021Paper.lean:199-224` this session: `addrBase k = qStart + regWidth + 1 +
  k·2w` and `ppLow k = addrBase k + 2w`, hence **`ppLow k = addrBase (k+1)` exactly**.  Plan note
  A-7 has the arithmetic right and then concludes "any `RestoresBorrowed`/`PreservesInvariant` over
  `k` will break".  **It does not follow.**  The windows run SEQUENTIALLY, and `ge2021Unlookup`
  step (4) releases both power products *inside* window `k` (`GidneyPrograms.lean:600-604`) before
  window `k+1` loads its address there.  The overlap is deliberate wire REUSE.

  ⚠ **CORRECTION (2026-07-28), found by an adversarial re-derivation.**  The rebuttal above is
  sound for the LOADED chain and NOT for the unloaded one, and the distinction is exactly the word
  "loads".  `GE2021Paper.lean:260-266` records that the `gLaRwAt` family does **not** load its
  address registers — they are PRE-loaded, appear in `Circ.wires` but not `Circ.writeWires`, and
  are read as AND-tree controls only.  So for `gLaRwAt` there is no "window `k+1` loads its address
  there" event to happen after window `k` releases: window `k+1`'s address is already sitting in
  those wires while window `k` is using them as its `ppLow` region.  The wire-reuse defence
  therefore does not apply to the unloaded chain, and no value or footprint claim about `gLaRwAt`
  across more than one window should lean on it.

  ✅ **REPAIRED 2026-07-28** (owner-authorised).  `gLaRwAt`'s window stride is now
  `2·w + 2^⌊w/2⌋ + 2^⌈w/2⌉`, matching what `gLaRwAtLoaded` already used.  Every `#guard` in
  `GE2021Paper.lean` still passes and `RunwayChain/Bodies.lean`'s `rfl` anchor re-verified against
  the new body.  `RunwayChain/Layout.lean` §4 proves the zones are now exactly tight and exhibits
  the collision the old stride produced.  The paragraph below is retained as the record of why.

  This did NOT reopen A-7 for the shipped capstone: `ge2021FullShor` composes the LOADED chain,
  whose stride is `2·wTot + 2^⌊wTot/2⌋ + 2^⌈wTot/2⌉` — wide enough to hold both power products —
  and where the address IS written per window.  The gap is confined to the unloaded, un-composed
  `gModExpRw` subtree.  Recorded rather than repaired: repairing it would edit the FROZEN program
  and break the passing layout guards at `GE2021Paper.lean:1335-1341` and `:1346-1354`, which is a
  decision for the owner, not a refactor.

  What A-7 correctly rules out is a per-window **disjointness** design — one cannot give each
  window a private block and take the union.  The design that does work is the one below: a single
  invariant, re-established by every window, with the per-window step quantified over an ARBITRARY
  state satisfying it.  That is exactly the hypothesis shape `preservesInvariant_forRange` demands
  and exactly what plan §5 warns is scarce.

  ⚠ Second consequence of the overlap: the release is MEASUREMENT-based (X-basis measure + CZ
  fixup), so a window's power-product region is `reset`, not reversibly `clean`.  The right
  obligation is `ResetSafe` / the `reset` role, not `ReturnsZero` — the distinction the `Contract`
  vocabulary draws and `GE2021/QROM/Workspace.lean` already instantiates non-vacuously.

  ## What is a HYPOTHESIS here, and why that is the honest shape

  The per-window step is carried, not discharged.  Discharging it needs the window body EXPANDED
  (the shipped one is a `Circ.call`, whose `denote` is the identity — `Fold/Bodies.lean` proves
  that), and expanding it at symbolic `w` is blocked on the QROM's ∀-depth theory (plan item 17).
  Everything above that leaf is stated relative to it, so the column assembles the moment it lands.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Bodies
import FormalRV.Contract.Instances.CircIR
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies

set_option autoImplicit false

/-! ## §1. ★ The fold preserves any per-window invariant -/

/-- **★ The window fold re-establishes any invariant every window re-establishes.**

`hstep` is quantified over an ARBITRARY state satisfying `inv`, not over the fold's entry state.
That is the price of a loop rule and it is not negotiable: a register-shaped lemma stated only at
its own `inState` does not satisfy it, which is why plan §5 calls triaging each gadget's frame
lemma for ∀-state-ness "the work". -/
theorem mulAddFold_preserves (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (inv : ((Nat → Bool) × (Nat → Bool)) → Prop)
    (hstep : ∀ s k, inv s → inv (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (mulAddFold numWinE laB) s) :=
  CircIR.denote_forRange_invariant env aenv "k" (.lit 0) numWinE laB inv hstep

/-- **★★ The BOUNDED window-fold rule** — `hstep` required only at `k < numWin`.

⚠ `mulAddFold_preserves` above demands the step at every `k : Nat`, and a window step whose proof rests
on a LAYOUT bound does not have that: at the loaded layout, window `k`'s power-product block reaches the
sub-tree control wire once `k` is large enough (`TwoPass.ld_ctrl_frame_fails_at_window_71` exhibits
`k = 71`), so the per-window preservation is available below a bound and nowhere else.  Without this
spelling such a step cannot be fed to the loop at all — even though the loop runs twice. -/
theorem mulAddFold_preserves_lt (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (inv : ((Nat → Bool) × (Nat → Bool)) → Prop)
    (hstep : ∀ s k, k < numWinE.eval env aenv → inv s →
      inv (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (mulAddFold numWinE laB) s) :=
  CircIR.denote_forRange_invariant_lt env aenv "k" (.lit 0) numWinE laB inv
    (fun s k hk hs => hstep s k (by simpa using hk) hs)

/-- The `applyNat` twin, for a caller working strictly BELOW the QROM — e.g. the carry-runway
adder, whose `Runway/Workspace.lean` certificates are on that rail. -/
theorem mulAddFold_preserves_applyNat (env : VarEnv) (numWinE : GExpr) (laB : Circ)
    (inv : (Nat → Bool) → Prop)
    (hstep : ∀ s k, inv s → inv (Circ.applyNat (("k", (0 : Nat) + k) :: env) laB s)) :
    ∀ s, inv s → inv (Circ.applyNat env (mulAddFold numWinE laB) s) :=
  CircIR.applyNat_forRange_invariant env "k" (.lit 0) numWinE laB inv hstep

/-! ## §2. ★ The FRAME across the fold

A frame is an invariant at a fixed wire, so it is the rule above at `inv s := s.1 p = v`.  Stating
it separately is worth the three lines: the frame is what a CALLER of the fold needs, and it is the
form in which the per-window fact is usually available. -/

/-- **★ Any wire every window leaves alone is left alone by the whole fold.** -/
theorem mulAddFold_frame (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ) (p : Nat)
    (hstep : ∀ s k, (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB s).1 p = s.1 p) :
    ∀ s, (Circ.denote env aenv (mulAddFold numWinE laB) s).1 p = s.1 p := by
  intro s
  refine mulAddFold_preserves env aenv numWinE laB (fun t => t.1 p = s.1 p) (fun t k ht => ?_) s rfl
  show (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 p = s.1 p
  rw [hstep t k]
  exact ht

/-- The classical-register half of the frame — separate, because `Circ.mz` DIRTIES the classical
register (`CircEGateBridge.denote_mz_dirties_classical`) and a caller must not assume the two
components move together. -/
theorem mulAddFold_frame_classical (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (c : Nat)
    (hstep : ∀ s k, (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB s).2 c = s.2 c) :
    ∀ s, (Circ.denote env aenv (mulAddFold numWinE laB) s).2 c = s.2 c := by
  intro s
  refine mulAddFold_preserves env aenv numWinE laB (fun t => t.2 c = s.2 c) (fun t k ht => ?_) s rfl
  show (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).2 c = s.2 c
  rw [hstep t k]
  exact ht

/-! ## §2b. ★★ `word_clean` ACROSS THE FOLD — Step 8's workspace column

The window fold's whole point is that every window REUSES one output register: window `k` writes the
table row onto it, the adder consumes it, and `ge2021Unlookup` returns it to `|0⟩`.  So `word_clean`
is not preserved *within* a window — it is destroyed and re-established — and the fold rule is
exactly what turns "each window re-establishes it" into "the fold re-establishes it".

The per-window hypothesis is `LookupAdd/Workspace.laWindow_word_clean`, which holds from an
ARBITRARY entry state; that is what lets it satisfy `mulAddFold_preserves`' ∀-state `hstep`. -/

/-- **★★ The fold preserves `word_clean`.**  Every window returns the shared output register to
`|0⟩`, so window `k+1` meets the precondition window `k` met — which is the invariant that makes a
single output register legitimate across `numWin` windows. -/
theorem mulAddFold_word_clean (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (pos : Nat → Nat) (W : Nat)
    (hstep : ∀ (t : (Nat → Bool) × (Nat → Bool)) (k j : Nat), j < W →
      (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 (pos j) = false) :
    ∀ s, (∀ j, j < W → s.1 (pos j) = false) →
      ∀ j, j < W → (Circ.denote env aenv (mulAddFold numWinE laB) s).1 (pos j) = false := by
  intro s hs
  exact mulAddFold_preserves env aenv numWinE laB (fun t => ∀ j, j < W → t.1 (pos j) = false)
    (fun t k _ => fun j hj => hstep t k j hj) s hs

/-- **★ …and the hypothesis is satisfiable by a body that genuinely DIRTIES the register first.**

A window that sets the output wire and then measures-and-resets it ends clean, so
`mulAddFold_word_clean` is not a theorem about bodies that never touch the word.  (This is the
shape of a real lookup-add window: write the table row, consume it, release it.) -/
theorem word_clean_survives_a_dirtying_window :
    (Circ.denote [] [] (Circ.seq (Circ.X (.lit 7)) (Circ.mz (.lit 7)))
      (fun _ => false, fun _ => false)).1 7 = false := by decide

/-! ## §3. ★ The CONTRACT obligations -/

/-- **★ `PreservesInvariant` for the window fold**, in the measured interpretation. -/
theorem mulAddFold_preservesInvariant (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (laB : Circ) (inState : Unit → CircIR.DState)
    (inv : CircIR.DState → Prop)
    (hinit : inv (inState ()))
    (hstep : ∀ s k, inv s → inv (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB s)) :
    PreservesInvariant (CircIR.denoteInterp env aenv inState) (fun _ => True)
      (fun _ s => inv s) (fun _ => mulAddFold numWinE laB) :=
  CircIR.preservesInvariant_forRange env aenv inState (fun _ => True) (fun _ s => inv s)
    "k" (.lit 0) numWinE (fun _ => laB) (fun _ _ => hinit) (fun _ s k _ hs => hstep s k hs)

/-- **★ …and for the two-pass MULTIPLICATION**, by one `Sequential.preservesInvariant_seq`.
`gMultiplicationRw` is `pass0 ⨾ pass1` and both passes share the accumulator, so a single
invariant re-established by each is re-established by the composite. -/
theorem mulSeq_preservesInvariant (env : VarEnv) (aenv : ArrEnv) (pass0 pass1 : Circ)
    (inState : Unit → CircIR.DState) (inv : CircIR.DState → Prop)
    (h0 : inv (Circ.denote env aenv pass0 (inState ())))
    (h1 : ∀ s, inv s → inv (Circ.denote env aenv pass1 s)) :
    PreservesInvariant (CircIR.denoteInterp env aenv inState) (fun _ => True)
      (fun _ s => inv s) (fun _ => mulSeq pass0 pass1) :=
  (CircIR.denoteSequential env aenv inState).preservesInvariant_seq
    (i₁ := fun _ => pass0) (i₂ := fun _ => pass1)
    (fun _ _ => h0) (fun _ s _ hs => h1 s hs)

/-! ## §4. ANTI-VACUITY — the rules FIRE, and the `.call` trap is exhibited

A fold rule that nobody can instantiate proves nothing.  §4 instantiates all of them on a concrete
body, and then shows what the SHIPPED body would give instead. -/

/-- A concrete window body that dirties its own band and leaves wire 5 alone: measure-and-reset the
window's own wire `100 + k`. -/
def demoBody : Circ := Circ.mz (.add (.lit 100) (.var "k"))

/-- **★ The fold rule FIRES**: three windows of measure-and-reset leave wire 5 untouched. -/
theorem demoFold_frame :
    ∀ s : (Nat → Bool) × (Nat → Bool),
      (Circ.denote [] [] (mulAddFold (.lit 3) demoBody) s).1 5 = s.1 5 := by
  refine mulAddFold_frame [] [] (.lit 3) demoBody 5 (fun s k => ?_)
  show (Circ.denote _ _ (Circ.mz (.add (.lit 100) (.var "k"))) s).1 5 = s.1 5
  rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_mz, Function.update_apply]
  refine if_neg ?_
  show ¬ ((5 : Nat) = (GExpr.add (GExpr.lit 100) (GExpr.var "k")).eval
      (("k", (GExpr.lit 0).eval [] [] + k) :: []) [])
  show ¬ ((5 : Nat) = 100 + (0 + k))
  omega

/-- **…and the fold really acts** — every wire in the swept band ends `false`, so the frame above
is about a circuit that does something. -/
theorem demoFold_acts :
    (Circ.denote [] [] (mulAddFold (.lit 3) demoBody) (fun _ => true, fun _ => false)).1 101
      = false
      ∧ (Circ.denote [] [] (mulAddFold (.lit 3) demoBody) (fun _ => true, fun _ => false)).1 5
      = true := by decide

/-- **★ THE `.call` TRAP, in the workspace column.**  With the SHIPPED (un-inlined) window body,
`Circ.denote` is the IDENTITY — `denote .call = s` (`GateLang.lean:948`) — so every invariant is
"preserved" and every frame holds, vacuously.  This is why §1–§3 take the body as a parameter and
why any use must be paired with a `hasCall = false` obligation. -/
theorem shipped_fold_denote_is_identity (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (wE WE bitsE gSepE pieceLenE qStartE mE tSizeE ctrlE cbE : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (mulAddFold numWinE
          (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE)) s
      = s := by
  show (List.range _).foldl _ s = _
  induction (List.range (numWinE.eval env aenv - (GExpr.lit 0).eval env aenv)) generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih s

/-- …so a fold-level workspace claim about the shipped term would be TRUE and EMPTY.  Stated as a
Prop so the trap cannot be re-entered silently. -/
theorem shipped_fold_preserves_everything (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (wE WE bitsE gSepE pieceLenE qStartE mE tSizeE ctrlE cbE : GExpr)
    (inv : ((Nat → Bool) × (Nat → Bool)) → Prop) :
    ∀ s, inv s → inv (Circ.denote env aenv
        (mulAddFold numWinE
          (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE)) s) := by
  intro s hs
  rw [shipped_fold_denote_is_identity]
  exact hs

end FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulAddFold_preserves
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulAddFold_preserves_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulAddFold_preserves_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulAddFold_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulAddFold_frame_classical
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulAddFold_word_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.word_clean_survives_a_dirtying_window
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulAddFold_preservesInvariant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.mulSeq_preservesInvariant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.demoFold_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.demoFold_acts
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.shipped_fold_denote_is_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace.shipped_fold_preserves_everything
