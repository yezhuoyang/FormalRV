/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.PassValue
  ═══════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **GADGET CORRECTNESS — the per-window VALUE step at the loaded layout.**

  ## Why this module exists, and what changed

  Everything in `Fold/Preservation.lean` and `Fold/TwoPass.lean` is the *invariant* column: the window
  body keeps the workspace clean, the addresses pinned, the ancillas restored.  **That is not a value
  theorem.**  It says the arithmetic does not corrupt its scratch space; it does not say the arithmetic
  computes anything.

  The value ladder that DOES exist:

  | rung | object |
  |---|---|
  | the runway adder adds | `Runway/ValueFold.gRunwayAdd_accumulates` |
  | ONE window adds `word % 2^W` | `Fold/FunctionalAt.windowE_value_at` |
  | the window fold accumulates | `Fold/Functional.mulAddFold_accumulates_inv` |
  | one multiply-add PASS | `Fold/TwoPass.onePass_accumulates_of_windowInv` |

  `onePass_accumulates_of_windowInv` takes three inputs: `WindowDict`, ∀-`k` `WindowArgs`/`WindowGeom`
  (§11b–§11d supply these), and **`hstep` — the per-window value.**  `hstep` was the only one with no
  supplier, so the whole arithmetic ladder stopped one rung below the pass.

  ⚠★★★★★ **CORRECTED 2026-07-30, by an adversarial audit.**  An earlier version of this header said
  "★ This module is `hstep`".  **That was false**, in two independent ways, and both are checkable:

  1. §2's `ldWindow_adds` is NOT in `hstep`'s shape.  It concludes `+ c.word % 2 ^ c.W`, where
     `SegCfg.word c = c.tab (c.base + c.addr)` and `c.addr` READS THE STATE; `hstep` demands `+ word k`
     with `word : Nat → Nat` a function of the window index alone.  And it takes SEVEN hypotheses
     (`hcfg, hs, HL, hready, hno, haug_lt, haug_ne`), none of which `hstep`'s single antecedent
     `WindowInv … t` supplies.  `ldWindow_adds` is applied nowhere in the repo, and `§3` passes `hstep`
     straight through.  **The composition has not been performed.**
  2. Worse, and the reason this is a defect rather than a to-do: `hstep` as stated is not satisfiable at
     a generic nonzero increment.  `WindowInv` constrains the control, the addresses, the ancillas, the
     ADDEND positions and the carry-ins — and nothing at all about the accumulator's augend value.
     `Fold/Witness.windowInv_admits_a_full_accumulator` exhibits an admitted state whose segment-0
     register is maximal, and `Witness.full_accumulator_breaks_the_adder_precondition` shows the
     adder's own `hno` fails there for EVERY addend ≥ 1.

  ## ★★★★★ AND THEN REPAIRED, same day — read §2b/§2c/§3b, not §2/§3

  Both obstructions above are now closed, and the module says what it originally claimed — but as a
  chain of theorems rather than a paragraph:

  | § | what it closes |
  |---|---|
  | §4 | `CfgGeom`/`CfgAt` at the loaded configuration — `LaPre` gets a supplier (`ldLaPre`) |
  | §2b | the increment loses the state: `c.word % 2^c.W = ldWordOf aenv tOff addrVal k` |
  | §2c | `haug_lt`/`haug_ne` discharged; `hready` was a `WindowInv` field all along |
  | §3b | ★ the PASS, carrying only `hno` |

  ⇒ `ldOnePass_accumulates_of_hno`: the two-window fold at the loaded layout raises the accumulator by
  `Σ_{k<2} T[tOff + decodeReg id 3 (addrVal k)] % 2^5` — the program's own table at the pinned
  addresses — with ONE carried obligation, the post-read carry-runway deviation bound.
  `Fold/RunwayHeadroom` reduces that obligation to "every segment still has its runway there" and
  proves that condition is not inductive, so what remains is Gidney–Ekerå's approximate-adder analysis
  and nothing clerical.

  ⚠ §2's `ldWindow_adds` is still NOT `hstep` and is still never applied — §2b–§2c go through
  `ldWindow_adds_in_hstep_shape`, a different statement.  §2 is kept because its bundle is the honest
  record of what `windowE_value_at` asks for.

  ## The shape, and why `word` can be a function of `k` alone

  `onePass_accumulates_of_windowInv` needs `word : Nat → Nat` — the increment must depend on the WINDOW
  INDEX, not on the state.  It does, and the reason is an invariant field:
  `SegCfg.word c = c.tab (c.base + c.addr)` with `c.addr = decodeReg (fun i => c.addrBase + i) c.d c.st`
  reads the address REGISTER out of the state — so without `WindowInv.addr_pinned` the increment would
  differ between states and `word` would not be a function of `k` at all.
  `TwoPass.increment_is_window_determined` is that step, and
  `TwoPass.increment_needs_addr_pinned` is the negative control showing it fails without the field.

  ⚠ So the invariant column is not decoration for the value column — `addr_pinned` is what makes the
  value column's STATEMENT well-formed.  That is the cleanest justification the plumbing has had.

  ## Scope

  This is the per-window step at the LOADED layout, on `Circ.denote`.  It is one rung.  Above it,
  composing the two passes into a multiplication and the multiplications into the modexp are separate
  and currently have nothing.  And `denote` cannot see a phase, so none of this is about the QPE arm.

  ⚠ `hno` is carried, not discharged, and deliberately: `WindowInv.no_overflow` is stated at the ENTRY
  state where `Fold/Preservation` §16 proves it degenerate, while `windowE_value_at` needs it at the
  POST-READ state (`EGate.applyNat c.impl c.st`).  That is the carry-runway deviation bound — the
  paper's own analytic obligation — and `Preservation.PostReadNoOverflow` is where it is sited.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.TwoPass
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.FunctionalAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Contract.CircIR
open FormalRV.BQAlgo (decodeReg cuccaroAdder)
open FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation
open FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (SegCfg posSeg SegLayoutOK)
open FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation (shipPos)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (cfgOf)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional (LaPre)
open FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt (windowBody)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE (qromXE)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (rwEnvOf pieceCount)
open FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant (WindowInv)
open FormalRV.Shor.ProgramAdapters.GE2021FoldFunctionalAt (windowE windowE_value_at)

set_option autoImplicit false
set_option maxRecDepth 100000
-- ⚠ The `windowE_value_at` application below carries ~20 explicit arguments over `GExpr` terms that
-- must unify with the fold body's; the default heartbeat budget is not enough for that `isDefEq`.
set_option maxHeartbeats 1600000

/-! ## §1. THE PER-WINDOW CONFIGURATION AT THE LOADED LAYOUT -/

/-- Window `k`'s `SegCfg` at the loaded layout, over the caller's entry state.

Every field is the loaded numeral or `TwoPass`'s own address family — nothing hand-typed that §11's
`ldLayout_is_program_anchored` does not reach. -/
noncomputable def ldCfg (aenv : ArrEnv) (tOff : Nat) (k : Nat) (st : Nat → Bool) : SegCfg :=
  cfgOf 5 (ldAddrBase k) (ldAncBase k) 2 2 3 9 tOff aenv 3 900 0 st

/-- ★ `windowE` at the loaded arguments IS the fold's body — `windowBody (qromXE …)`, by `rfl`.

`Fold/FunctionalAt.windowE` is `qromXE ⨾ rwAdder ⨾ unlkAt` and `Fold/WorkspaceAt.windowBody prog` is
`prog ⨾ rwAdder ⨾ unlkAt`, so the two names denote one term.  Recorded because the value theorem is
stated about the first and the fold rule about the second. -/
theorem ldWindowE_is_the_fold_body (tOffE : GExpr) :
    windowE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE (.lit 900) 3 0
        (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldPpLowE ldPpHighE
      = windowBody (qromXE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE 3 (.lit 900) 0)
          (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE :=
  rfl

/-! ## §2. ★★★★★ THE PER-WINDOW VALUE STEP — `hstep`, at the loaded layout

The obligations that are DISCHARGED here from §11's bundles: the three `"j"`-freeness conditions, the
power-product argument bundle, and the environment agreement (which is `rfl`).

The obligations CARRIED as hypotheses, each with the reason it cannot be discharged locally:

* `HL : LaPre` — available from `TwoPass.LaPre_of_WindowInv` given `CfgGeom`/`CfgAt`; those are
  per-instance layout dictionaries, not facts about this rung.
* `hready`, `hno` — the accumulator's entry conditions.  `hno` is the carry-runway deviation bound at
  the POST-READ state; see the header.
* `haug_lt`, `haug_ne` — the adder's augend wires versus the address zone and the word.  These are
  half-space facts of exactly the shape §11c discharges, but at the AUGEND family rather than the
  address family. -/

/-- **★★★ ONE LOADED WINDOW ADDS ITS TABLE ENTRY — under this lemma's OWN bundle.**

The per-window value step at the loaded layout: `windowE_value_at` with the loaded arguments supplied
and the three `"j"`-freeness conditions discharged.

⚠★★★ **NOT `hstep`, and never applied.**  An earlier docstring claimed this was "in the exact shape
`onePass_accumulates_of_windowInv` consumes as `hstep`".  It is not:

* the increment here is `c.word % 2 ^ c.W`, which reads the STATE through `c.addr`; `hstep` needs a
  function of `k` alone;
* the seven hypotheses below are not implied by `hstep`'s single `WindowInv … t`;
* `hno` is at the POST-READ state, which no entry-state invariant can supply.

The header records the third, independent obstruction — that `hstep` is unsatisfiable at a generic
nonzero increment because `WindowInv` does not bound the accumulator. -/
theorem ldWindow_adds (aenv : ArrEnv) (tOffE : GExpr)
    (hjt : "j" ∉ tOffE.freeVars []) (k : Nat) (t : DState) (c : SegCfg)
    -- ⚠ stated in `windowE_value_at`'s OWN shape (`.eval` forms, `c.st` on the right).  An earlier
    -- version used the convenience `ldCfg` and failed to unify: `ldAddrBase k` and
    -- `ldAddrBaseE.eval …` are equal by `ldAddrBaseE_at` but not syntactically, and the callee's
    -- environment metavariable is solved FROM this equation.
    (hcfg : c = cfgOf 5
        (ldAddrBaseE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv)
        (ldAncBaseE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv)
        2 2 3 9 (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) aenv 3
        ((GExpr.lit 900).eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) 0 c.st)
    (hs : t.1 = c.st)
    (HL : LaPre c 6 3 0)
    (hready : FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.IterReadyAt 3 0
      (pieceCount 6 3) c.st)
    (hno : ∀ m, m < pieceCount 6 3 →
      FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segReg 3 m
          (fun i => EGate.applyNat c.impl c.st (i + 0))
        + 1 * decodeReg (cuccaroAdder.addendIdx
            (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m)) 3
            (fun i => EGate.applyNat c.impl c.st (i + 0))
        < 2 ^ (3 + 1))
    (haug_lt : ∀ m i', m < pieceCount 6 3 → i' < 3 + 1 →
      cuccaroAdder.augendIdx
          (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i' + 0
        < ldAddrBaseE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) [])
    (haug_ne : ∀ m i' j, m < pieceCount 6 3 → i' < 3 + 1 →
      j < (GExpr.lit 5).eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv →
      cuccaroAdder.augendIdx
          (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i' + 0
        ≠ FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.wAt
            (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv (.lit 2) (.lit 2) (.lit 3) (.lit 9) j) :
    FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3
        (pieceCount 6 3)
        (fun i => (Circ.denote (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv
          (windowBody (qromXE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE 3 (.lit 900) 0)
            (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE)
          t).1 (i + 0))
      = FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3
          (pieceCount 6 3) (fun i => c.st (i + 0)) + c.word % 2 ^ c.W := by
  rw [← ldWindowE_is_the_fold_body tOffE]
  exact windowE_value_at _ aenv 5 2 2 3 9 3 0 ldAddrBaseE ldAncBaseE tOffE (.lit 900)
    (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldPpLowE ldPpHighE
    6 3 0 c hjt (by decide) (by decide) hcfg HL
    ((ldWindowArgs (0 + k) 0 tOffE hjt).pp) (fun f => rfl) t hs hready hno haug_lt haug_ne

/-! ## §3. ★★★★★ THE MILESTONE — ONE MULTIPLY-ADD PASS ACCUMULATES

`onePass_accumulates_of_windowInv_lt` needs `WindowDict`, `WindowArgs`, `WindowGeom` and `hstep`.  §11
supplies the first three at the loaded layout.  ⚠ §2 does NOT supply the fourth — see the header — so
`hstep` remains a hypothesis here and this theorem is the FOLD COMPOSITION at the loaded layout, not a
closed arithmetic result.

⚠ **Which object this is about, stated exactly** — the refactor's whole point is that the theorem is on
the program, so the object must be named precisely:

* It is about `mulAddFold (.lit 2) (windowBody (qromXE …) …)` — the window fold of the INLINED
  `gLaRunwayAt` core, at the loaded layout, on `Circ.denote`.
* It is **not yet** about `gLaRwAtLoaded`, the shipped 5-factor body, which wraps this core in two
  `copyWindowTo` loads and their two unloads (`TwoPass.gLaRwAtLoaded_is_loadUnload`, `rfl`).  Closing
  that step is `TwoPass.loadUnload_reduces_to_inner` plus `copyBody_involutive` — the pieces exist
  (§8b, §10b) and the composition is the next increment.
* `numWin` is `.lit 2`, not `.var "numWin"`: §4b's `rwEnvOf_leaves_numWin_unbound` shows the latter
  evaluates to `0` and would make this the empty fold. -/

/-- **★★★★ IF EACH LOADED WINDOW ADDS `word k`, THE PASS ADDS `Σ_{k<2} word k`.**

The fold composition at the loaded layout: `WindowDict`, `WindowArgs` and `WindowGeom` are discharged
at the shipped numerals (§11 of `TwoPass`), and what remains is exactly the per-window step.

⚠★★★ **Read the quantifiers before reading this as arithmetic.**  `word : Nat → Nat` is a free
parameter; nothing in this statement mentions `SegCfg.word`, `c.tab`, or any table.  The content is
"the 2-window fold multiplies a per-window increment into a sum", with the identification of `word`
left entirely to `hstep` — which §2 does not supply and which, as stated, no nonzero `word` satisfies
(header, and `Fold/Witness` §7).

Non-vacuity of the OUTER hypothesis is separate and IS established: `Fold/Witness` §6 instantiates this
theorem at a concrete state whose entry accumulator is `0`. -/
theorem ldOnePass_accumulates (aenv : ArrEnv) (tOffE : GExpr)
    (hjt : "j" ∉ tOffE.freeVars []) (word : Nat → Nat)
    (addrVal : Nat → Nat → Bool)
    (hstep : ∀ (t : DState) (k : Nat), k < 2 →
      WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t →
      FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3 (6 / 3)
          (fun i => (Circ.denote (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv
            (windowBody (qromXE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE 3 (.lit 900) 0)
              (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE)
            t).1 (i + 0))
        = FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3 (6 / 3)
            (fun i => t.1 (i + 0)) + word k) :
    ∀ (s : DState),
      WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal s →
      FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3 (6 / 3)
          (fun i => (Circ.denote (rwEnvOf 6 3 (3 + 1) 0) aenv
            (FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddFold (.lit 2)
              (windowBody (qromXE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE 3 (.lit 900) 0)
                (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldPpLowE
                ldPpHighE)) s).1 (i + 0))
        = FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3 (6 / 3)
            (fun i => s.1 (i + 0)) + (((List.range 2).map word).sum) :=
  onePass_accumulates_of_windowInv_lt 6 3 0 5 3 2 6 3 18 64 900 0 aenv (.lit 2) 2 2 3 9
    (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldAncBaseE tOffE ldPpLowE
    ldPpHighE (.lit 900) shipPos ldAddrBase ldAncBase addrVal word
    shipped_WindowDict
    (fun k _ => ldWindowArgs (0 + k) 0 tOffE hjt)
    -- ⚠ ascribe first: `hk`'s bound is `(GExpr.lit 2).eval …`, which `omega` treats as an opaque
    -- atom.  `have : k < 2 := hk` is the defeq step that lets it see the numeral.
    (fun k hk => ldWindowGeom (0 + k) (by have hk2 : k < 2 := hk; omega) aenv tOffE)
    hstep

/-- ⚠★ **THE `numWin`-UNBOUND HAZARD, recorded** — `rwEnvOf` does not bind `numWin`, so a caller who
wrote `.var "numWin"` for the trip count would get `0` and a vacuously true statement (§4b).

⚠ **CORRECTED 2026-07-30.**  This was titled "THE FOLD REALLY RUNS" and billed as a non-vacuity
control for the theorem above.  It is not one: it mentions no `mulAddFold`, no `Circ.denote`, and not
that theorem's `word`, and its second conjunct restates a numeral the theorem already writes
literally.  It controls the `.var`-vs-`.lit` hazard and nothing else — which is worth keeping, under
the right title.  ⚠ It also does NOT anchor `2` to the frozen program: `fullEnvG`'s `numWin` has no
`.eval shipEnv` anchor anywhere in the repo, so changing it would leave this green. -/
theorem ldOnePass_trip_count :
    ((List.range 2).map (fun k => k)).sum = 1
    ∧ (GExpr.lit 2).eval (rwEnvOf 6 3 (3 + 1) 0) [] = 2
    ∧ (GExpr.var "numWin").eval (rwEnvOf 6 3 (3 + 1) 0) [] = 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §4. ★★★★★ `CfgGeom` / `CfgAt` AT THE LOADED CONFIGURATION — `LaPre` GETS A SUPPLIER

An adversarial audit on 2026-07-30 found that `TwoPass.LaPre_of_WindowInv` — the theorem that turns
the fold invariant into the window gadget's precondition — was unusable: its two other arguments,
`CfgGeom` and `CfgAt`, had **ZERO inhabitants anywhere in the repo**.  A bridge with no instance of
one side is not a bridge.

§4 supplies both at the loaded configuration, ∀-window, and composes them into `ldLaPre`.

★ Why it goes through with nothing but interval arithmetic: `CfgGeom`'s thirteen fields are all
separations between the window's blocks and the accumulator, and the loaded layout puts the address
zone at `40 + 12k` while the accumulator ends at `18` and the word positions top out at `13`.  The one
field that is not a "far above" argument is `ctrl_anc` — and it holds for a reason worth recording:
`900 = 43 + 12k + i` forces `12k + i = 857`, and `857 % 12 = 5`, which `i < 3` cannot reach.  So the
control misses every window's ancilla block by a modular accident, not by a margin. -/

/-- The word-position family, at the loaded configuration's own numerals.

⚠ Proved by rewriting the three closed atoms rather than by `rfl`: `shipPos` reads its parameters out
of `shipEnv`, and a `GExpr.eval` under a symbolic `j` sits inside `Nat.div`/`Nat.mul`, where the
unifier does not reduce it — the same trap `PassValueLoaded.ldLoad_is_program_anchored` documents. -/
theorem shipPos_at (j : Nat) : shipPos j = posSeg 2 9 2 3 j := by
  have h1 : FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosBase = 2 := rfl
  have h2 : FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegStride = 9 := rfl
  have h3 : FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegLen = 3 := rfl
  simp only [FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos, h1, h2, h3]

/-- The loaded configuration's word positions, as a closed family.  ⚠ Separated out because `decide`
refuses a goal mentioning `aenv`/`tOff`/`k`/`st`, even when those cannot affect the value. -/
theorem ldCfg_pos (aenv : ArrEnv) (tOff : Nat) (k : Nat) (st : Nat → Bool) (j : Nat) :
    (ldCfg aenv tOff k st).pos j = posSeg 2 9 2 3 j := rfl

/-- The five word positions top out at `13` — the interval fact every separation field below uses. -/
theorem ldPos_le (j : Nat) (hj : j < 5) : posSeg 2 9 2 3 j ≤ 13 := by
  interval_cases j <;> decide

/-- **★★★★★ `CfgGeom` AT THE LOADED CONFIGURATION, at EVERY window.**

The thirteen layout obligations of `LaPre`, discharged from the loaded numerals alone — no state, no
window index bound.  ∀-`k`: unlike `WindowGeom`, no field of `CfgGeom` mentions the sub-tree control's
position relative to a power-product base, so none of them fails at `k = 71`. -/
theorem ldCfgGeom (aenv : ArrEnv) (tOff : Nat) (k : Nat) (st : Nat → Bool) :
    CfgGeom (ldCfg aenv tOff k st) 6 3 0 where
  layout := by show SegLayoutOK 5 2 3 9; decide
  anc_out := by
    intro i j hi hj
    have hW : (ldCfg aenv tOff k st).W = 5 := rfl
    have ha : (ldCfg aenv tOff k st).ancBase = 40 + k * 12 + 3 := rfl
    rw [hW] at hj
    rw [ha, ldCfg_pos]
    have hb := ldPos_le j hj
    omega
  anc_addr := by
    intro i i' hi hi'
    have hd : (ldCfg aenv tOff k st).d = 3 := rfl
    have ha : (ldCfg aenv tOff k st).ancBase = 40 + k * 12 + 3 := rfl
    have hb : (ldCfg aenv tOff k st).addrBase = 40 + k * 12 := rfl
    rw [hd] at hi'
    rw [ha, hb]
    omega
  addr_out := by
    intro i j hi hj
    have hW : (ldCfg aenv tOff k st).W = 5 := rfl
    have hb : (ldCfg aenv tOff k st).addrBase = 40 + k * 12 := rfl
    rw [hW] at hj
    rw [hb, ldCfg_pos]
    have hp := ldPos_le j hj
    omega
  ctrl_out := by
    intro j hj
    have hW : (ldCfg aenv tOff k st).W = 5 := rfl
    have hc : (ldCfg aenv tOff k st).ctrl = 900 := rfl
    rw [hW] at hj
    rw [hc, ldCfg_pos]
    have hp := ldPos_le j hj
    omega
  ctrl_anc := by
    -- ★ the modular field: `12k + i = 857` is unsolvable for `i < 3` because `857 % 12 = 5`
    intro i hi
    have hd : (ldCfg aenv tOff k st).d = 3 := rfl
    have hc : (ldCfg aenv tOff k st).ctrl = 900 := rfl
    have ha : (ldCfg aenv tOff k st).ancBase = 40 + k * 12 + 3 := rfl
    rw [hd] at hi
    rw [hc, ha]
    omega
  pos_base := rfl
  seg_stride := rfl
  pos_stride := rfl
  seg_len := rfl
  w_le := by
    show (5 : Nat) ≤ FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount 6 3 * 3
    decide
  anc_out_acc := by
    intro i mm o hi mmlt ho
    have hd : (ldCfg aenv tOff k st).d = 3 := rfl
    have ha : (ldCfg aenv tOff k st).ancBase = 40 + k * 12 + 3 := rfl
    have hpc : FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount 6 3 = 2 := rfl
    have hsb : FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 mm
        = mm * 9 := rfl
    rw [hd] at hi
    rw [hpc] at mmlt
    rw [ha, hsb]
    omega

/-- **★★★★★ `CfgAt` AT THE LOADED CONFIGURATION** — the identification of window `k`'s configuration
with the fold invariant's parameters.  Six `rfl`s and the bounded `pos_eq`. -/
theorem ldCfgAt (aenv : ArrEnv) (tOff : Nat) (k : Nat) (t : DState) :
    CfgAt (ldCfg aenv tOff k t.1) 5 3 k 900 shipPos ldAddrBase ldAncBase t where
  W_eq := rfl
  d_eq := rfl
  ctrl_eq := rfl
  st_eq := rfl
  addr_eq := rfl
  anc_eq := rfl
  pos_eq := by
    intro j _
    rw [ldCfg_pos, shipPos_at]

/-- **★★★★★ `LaPre` FROM `WindowInv`, AT THE LOADED LAYOUT.**

The audit's second confirmed finding, closed: `LaPre` now has a supplier at the configuration the
shipped chain runs, for every window the fold visits.

⚠ This removes ONE of the obstructions between `§2` and `hstep`.  It does not remove the other two:
the increment is still `c.word % 2 ^ c.W`, which reads the state, and `hno` is still at the post-read
state where `Fold/RunwayHeadroom` sites it. -/
theorem ldLaPre (aenv : ArrEnv) (tOff : Nat) (k : Nat) (t : DState)
    (addrVal : Nat → Nat → Bool) (hk : k < 2)
    (I : WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t) :
    LaPre (ldCfg aenv tOff k t.1) 6 3 0 :=
  LaPre_of_WindowInv (ldCfg aenv tOff k t.1) 6 3 0 5 3 2 6 k 18 64 900
    shipPos ldAddrBase ldAncBase addrVal t (by decide) hk (by decide)
    (ldCfgGeom aenv tOff k t.1) (ldCfgAt aenv tOff k t) I

/-! ## §2b. ★★★★★ THE INCREMENT IS A FUNCTION OF THE WINDOW INDEX — obstruction #3

The audit's three obstructions between §2 and `hstep` were: `LaPre` unsuppliable (§4 closes it), `hno`
at the post-read state (`Fold/RunwayHeadroom` re-sites it), and **the increment reads the state**.
§2b closes the third.

`SegCfg.word c = c.tbl (c.tOff + (c.base + c.addr))` with `c.addr = decodeReg (fun i => c.addrBase + i)
c.d c.st` — genuinely state-dependent.  `TwoPass.cfg_addr_is_window_determined` eliminates the state
from it given a `CfgAt` witness and `WindowInv.addr_pinned`; §4's `ldCfgAt` is that witness, so the
corollary is applicable for the first time. -/

/-- **The per-window increment, with the state eliminated.**

A function of `(aenv, tOff, addrVal, k)` and nothing else — which is exactly what `hstep`'s
`word : Nat → Nat` demands once the caller has fixed the table and the pinned addresses. -/
noncomputable def ldWordOf (aenv : ArrEnv) (tOff : Nat) (addrVal : Nat → Nat → Bool) (k : Nat) :
    Nat :=
  (GExpr.idx "T" (.lit (tOff + (0 + decodeReg id 3 (addrVal k))))).eval [] aenv % 2 ^ 5

/-- **★★★★★ THE LOADED WINDOW'S INCREMENT IS WINDOW-DETERMINED.**

Under `WindowInv` — through its `addr_pinned` field alone — the configuration's `word % 2^W` equals
`ldWordOf`, which does not mention the state.

⇒ This is the step the header's "why `word` can be a function of `k` alone" paragraph asserted and did
not prove.  It is a proof now, and it needed `ldCfgAt`. -/
theorem ldCfg_word_is_window_determined (aenv : ArrEnv) (tOff k : Nat) (t : DState)
    (addrVal : Nat → Nat → Bool) (hk : k < 2)
    (I : WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t) :
    (ldCfg aenv tOff k t.1).word % 2 ^ (ldCfg aenv tOff k t.1).W
      = ldWordOf aenv tOff addrVal k := by
  have haddr : (ldCfg aenv tOff k t.1).addr = decodeReg id 3 (addrVal k) :=
    cfg_addr_is_window_determined (ldCfg aenv tOff k t.1) 5 3 2 k 900 shipPos
      ldAddrBase ldAncBase addrVal t hk (ldCfgAt aenv tOff k t) I.addr_pinned
  show (ldCfg aenv tOff k t.1).tbl
      ((ldCfg aenv tOff k t.1).tOff
        + ((ldCfg aenv tOff k t.1).base + (ldCfg aenv tOff k t.1).addr)) % 2 ^ 5 = _
  rw [haddr]
  rfl

/-- ⚠★★ **AND IT IS NOT WINDOW-DETERMINED WITHOUT `addr_pinned`.**  Two address registers that differ
give different decoded addresses, hence different table entries — so §2b rests on a real field.
(`TwoPass.increment_needs_addr_pinned` is the same control one layer down.) -/
theorem ldWord_needs_addr_pinned :
    decodeReg id 3 (fun _ => false) ≠ decodeReg id 3 (fun _ => true) := by decide

/-- Window `k`'s configuration, as the fold's environment presents it. -/
noncomputable def ldCfgAtWindow (aenv : ArrEnv) (tOffE : GExpr) (k : Nat) (t : DState) : SegCfg :=
  ldCfg aenv (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) (0 + k) t.1

/-- **★★★★★ THE PER-WINDOW VALUE STEP, IN `hstep`'s SHAPE.**

Everything `ldWindow_adds` carried that `WindowInv` can supply is now supplied:

| was carried | now |
|---|---|
| `hcfg`, `hs` | `rfl` — the fold's configuration IS `ldCfgAtWindow`, definitionally |
| `HL : LaPre` | §4's `ldLaPre` |
| `hready` | `WindowInv.iter_ready` — it was a field all along |
| increment `c.word % 2^c.W` | §2b's `ldWordOf`, state eliminated |

⚠ **What is still carried, and it is the whole residual:** `hno`, `haug_lt`, `haug_ne`.  The last two
are mechanical half-space facts at the augend family.  `hno` is the carry-runway deviation bound at the
POST-READ state — `Fold/RunwayHeadroom.postReadNoOverflow_of_runwayClear` reduces it to "every segment
still has its runway there", and `RunwayHeadroom.one_add_can_consume_the_runway` proves that condition
is not inductive.  So the residual is Gidney–Ekerå's own approximate-adder analysis and nothing else. -/
theorem ldWindow_adds_in_hstep_shape (aenv : ArrEnv) (tOffE : GExpr)
    (hjt : "j" ∉ tOffE.freeVars []) (k : Nat) (t : DState) (addrVal : Nat → Nat → Bool)
    (hk : k < 2)
    (I : WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t)
    (hno : ∀ m, m < pieceCount 6 3 →
      FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segReg 3 m
          (fun i => EGate.applyNat (ldCfgAtWindow aenv tOffE k t).impl
            (ldCfgAtWindow aenv tOffE k t).st (i + 0))
        + 1 * decodeReg (cuccaroAdder.addendIdx
            (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m)) 3
            (fun i => EGate.applyNat (ldCfgAtWindow aenv tOffE k t).impl
              (ldCfgAtWindow aenv tOffE k t).st (i + 0))
        < 2 ^ (3 + 1))
    (haug_lt : ∀ m i', m < pieceCount 6 3 → i' < 3 + 1 →
      cuccaroAdder.augendIdx
          (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i' + 0
        < ldAddrBaseE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) [])
    (haug_ne : ∀ m i' j, m < pieceCount 6 3 → i' < 3 + 1 →
      j < (GExpr.lit 5).eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv →
      cuccaroAdder.augendIdx
          (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i' + 0
        ≠ FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.wAt
            (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv (.lit 2) (.lit 2) (.lit 3) (.lit 9) j) :
    FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3
        (pieceCount 6 3)
        (fun i => (Circ.denote (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv
          (windowBody (qromXE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE 3 (.lit 900) 0)
            (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE)
          t).1 (i + 0))
      = FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3
          (pieceCount 6 3) (fun i => t.1 (i + 0))
        + ldWordOf aenv (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) addrVal (0 + k) := by
  have hstep := ldWindow_adds aenv tOffE hjt k t (ldCfgAtWindow aenv tOffE k t) rfl rfl
    (ldLaPre aenv (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) (0 + k) t addrVal
      (by omega) I)
    I.iter_ready hno haug_lt haug_ne
  rw [hstep]
  exact congrArg _
    (ldCfg_word_is_window_determined aenv
      (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) (0 + k) t addrVal (by omega) I)

/-! ## §2c. THE TWO MECHANICAL RESIDUALS, DISCHARGED — leaving exactly ONE

`haug_lt` and `haug_ne` say the carry-runway adder's AUGEND wires miss the address zone and miss the
word register.  At the loaded layout the augend wires are `segBase 3 m + 2i' + 1` for `m < 2`,
`i' < 4` — that is `{1,3,5,7} ∪ {10,12,14,16}` — against an address zone starting at `40` and word
positions `{2,4,6,11,13}`.  Both are finite checks, and neither is an assumption anyone should carry. -/

/-- **★★★ THE AUGEND WIRES ARE BELOW THE ADDRESS ZONE**, at every window.  Interval arithmetic:
the augend tops out at `16`, the address zone starts at `40 + 12k`. -/
theorem ldHaugLt (k : Nat) :
    ∀ m i', m < pieceCount 6 3 → i' < 3 + 1 →
      cuccaroAdder.augendIdx
          (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i' + 0
        < ldAddrBaseE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) [] := by
  intro m i' hm hi
  have hpc : pieceCount 6 3 = 2 := rfl
  rw [hpc] at hm
  rw [ldAddrBaseE_at (0 + k) (rwEnvOf 6 3 (3 + 1) 0) []]
  have hidx : cuccaroAdder.augendIdx
      (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i'
      = m * 9 + 2 * i' + 1 := rfl
  rw [hidx]
  omega

/-- **★★★ THE AUGEND WIRES MISS THE WORD REGISTER.**

⚠ Not an interval fact — the two families INTERLEAVE (`{1,3,5,7}` against `{2,4,6}` in segment `0`).
It is a parity/exhaustion check over the `2 × 4 × 5` reachable triples, which is why it is `decide`
after the two families are put in closed form rather than `omega`. -/
theorem ldHaugNe (aenv : ArrEnv) (k : Nat) :
    ∀ m i' j, m < pieceCount 6 3 → i' < 3 + 1 →
      j < (GExpr.lit 5).eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv →
      cuccaroAdder.augendIdx
          (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i' + 0
        ≠ FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.wAt
            (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv (.lit 2) (.lit 2) (.lit 3) (.lit 9) j := by
  intro m i' j hm hi hj
  have hpc : pieceCount 6 3 = 2 := rfl
  rw [hpc] at hm
  have hj5 : j < 5 := hj
  rw [FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace.wAt_eq_posSeg
    (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv (.lit 2) (.lit 2) (.lit 3) (.lit 9)
    2 2 3 9 j rfl rfl rfl rfl]
  have hidx : cuccaroAdder.augendIdx
      (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m) i'
      = m * 9 + 2 * i' + 1 := rfl
  rw [hidx]
  interval_cases m <;> interval_cases i' <;> interval_cases j <;> decide

/-- **★★★★★ `hstep` REDUCED TO EXACTLY ONE OBLIGATION.**

The per-window value step at the loaded layout, in `hstep`'s shape, with everything discharged except
`hno`.

⇒ The residual is a single named condition: **the carry-runway deviation bound at the post-read
state**.  `Fold/RunwayHeadroom.postReadNoOverflow_of_runwayClear` reduces it further, to "every segment
still has its runway at that state", and `RunwayHeadroom.one_add_can_consume_the_runway` proves that
condition is not inductive — so what is left is Gidney–Ekerå's own approximate-adder analysis, and
nothing clerical. -/
theorem ldWindow_adds_of_windowInv (aenv : ArrEnv) (tOffE : GExpr)
    (hjt : "j" ∉ tOffE.freeVars []) (k : Nat) (t : DState) (addrVal : Nat → Nat → Bool)
    (hk : k < 2)
    (I : WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t)
    (hno : ∀ m, m < pieceCount 6 3 →
      FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segReg 3 m
          (fun i => EGate.applyNat (ldCfgAtWindow aenv tOffE k t).impl
            (ldCfgAtWindow aenv tOffE k t).st (i + 0))
        + 1 * decodeReg (cuccaroAdder.addendIdx
            (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m)) 3
            (fun i => EGate.applyNat (ldCfgAtWindow aenv tOffE k t).impl
              (ldCfgAtWindow aenv tOffE k t).st (i + 0))
        < 2 ^ (3 + 1)) :
    FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3
        (pieceCount 6 3)
        (fun i => (Circ.denote (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv
          (windowBody (qromXE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE 3 (.lit 900) 0)
            (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE)
          t).1 (i + 0))
      = FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3
          (pieceCount 6 3) (fun i => t.1 (i + 0))
        + ldWordOf aenv (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) addrVal (0 + k) :=
  ldWindow_adds_in_hstep_shape aenv tOffE hjt k t addrVal hk I hno (ldHaugLt k) (ldHaugNe aenv k)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldHaugLt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldHaugNe
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldWindow_adds_of_windowInv

/-! ## §3b. ★★★★★ THE PASS, WITH ONE CARRIED OBLIGATION

§3 was the fold composition with `hstep` carried whole.  §2c reduces `hstep` to `hno`.  §3b composes
them: the two-window fold at the loaded layout accumulates the sum of its per-window table entries,
carrying **only** the carry-runway deviation bound.

★ And the increment is no longer a free `Nat → Nat`: it is `ldWordOf`, which reads the program's own
table `T` at `tOff + base + decodeReg id 3 (addrVal k)`.  That is what the earlier headline claimed
and did not have. -/

/-- **★★★★★ ONE MULTIPLY-ADD PASS ADDS `Σ_{k<2} T[tOff + addr k]`, MODULO THE DEVIATION BOUND.**

The honest form of the milestone.  Discharged inside: `WindowDict`, `WindowArgs`, `WindowGeom`,
`CfgGeom`, `CfgAt`, `LaPre`, `IterReadyAt`, the augend separations, and the elimination of the state
from the increment.  Carried: `hno`, per window — the post-read carry-runway deviation bound.

⚠ Read the increment: `ldWordOf aenv (tOffE.eval …) addrVal (0 + k)` is the TABLE entry at the pinned
address, not a caller-chosen function. -/
theorem ldOnePass_accumulates_of_hno (aenv : ArrEnv) (tOffE : GExpr)
    (hjt : "j" ∉ tOffE.freeVars []) (addrVal : Nat → Nat → Bool)
    (hno : ∀ (t : DState) (k : Nat), k < 2 →
      WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t →
      ∀ m, m < pieceCount 6 3 →
        FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segReg 3 m
            (fun i => EGate.applyNat (ldCfgAtWindow aenv tOffE k t).impl
              (ldCfgAtWindow aenv tOffE k t).st (i + 0))
          + 1 * decodeReg (cuccaroAdder.addendIdx
              (FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.segBase 3 m)) 3
              (fun i => EGate.applyNat (ldCfgAtWindow aenv tOffE k t).impl
                (ldCfgAtWindow aenv tOffE k t).st (i + 0))
          < 2 ^ (3 + 1)) :
    ∀ (s : DState),
      WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal s →
      FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3 (6 / 3)
          (fun i => (Circ.denote (rwEnvOf 6 3 (3 + 1) 0) aenv
            (FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddFold (.lit 2)
              (windowBody (qromXE 5 2 2 3 9 ldAddrBaseE ldAncBaseE tOffE 3 (.lit 900) 0)
                (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) ldAddrBaseE ldPpLowE
                ldPpHighE)) s).1 (i + 0))
        = FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous.contiguousDecode 3 (6 / 3)
            (fun i => s.1 (i + 0))
          + (((List.range 2).map (fun k =>
              ldWordOf aenv (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv)
                addrVal (0 + k))).sum) :=
  ldOnePass_accumulates aenv tOffE hjt
    (fun k => ldWordOf aenv (tOffE.eval (("k", 0 + k) :: rwEnvOf 6 3 (3 + 1) 0) aenv) addrVal (0 + k))
    addrVal
    (fun t k hk I => ldWindow_adds_of_windowInv aenv tOffE hjt k t addrVal hk I (hno t k hk I))

/-! ## §3c. THE TRIP COUNT'S PROGRAM ANCHOR — audit finding #14

`ldOnePass_trip_count` controls the `.var`-vs-`.lit` hazard and nothing else, and an audit found the
consequence: **`numWin = 2` had no `.eval shipEnv` anchor anywhere in the repo**.  Every other shipped
numeral is derived from the frozen environment (`shipCtrl`, `shipW`, `addrZone`, `wExp`, `wMul`); the
trip count was hand-typed, so changing `fullEnvG`'s `numWin` would have left every theorem here green
while they silently described a different fold. -/

/-- **★★★ THE FOLD BOUND IS THE PROGRAM'S OWN `numWin`.** -/
theorem ldTripCount_is_program_anchored :
    (GExpr.lit 2).eval (rwEnvOf 6 3 (3 + 1) 0) []
      = (GExpr.var "numWin").eval FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipEnv [] :=
  rfl

/-- ⚠★★ **AND THE ANCHOR CATCHES A CHANGE.**  Shadowing `numWin` with `4` breaks the equation — so
§3c is a live check on the frozen program, not a tautology about a literal.  (Contrast
`ldOnePass_trip_count`'s second conjunct, which evaluates a `.lit` and therefore cannot fail.) -/
theorem ldTripCount_anchor_catches_a_change :
    (GExpr.lit 2).eval (rwEnvOf 6 3 (3 + 1) 0) []
      ≠ (GExpr.var "numWin").eval
          (("numWin", 4) :: FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipEnv) [] := by
  decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldTripCount_is_program_anchored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldTripCount_anchor_catches_a_change
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldOnePass_accumulates_of_hno
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldCfg_word_is_window_determined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldWord_needs_addr_pinned
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldWindow_adds_in_hstep_shape

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldCfg_pos
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldPos_le
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.shipPos_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldCfgGeom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldCfgAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldLaPre

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldOnePass_accumulates
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldOnePass_trip_count
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldWindowE_is_the_fold_body
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldWindow_adds

end FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue
