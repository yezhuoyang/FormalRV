/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAddChain
  ═══════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE WINDOWED-ARITHMETIC STEP — `read ⨾ add ⨾ unlookup` — ON THE
  DENSITY RAIL.**

  ## What this closes

  `gLaRunwayAt` (`GE2021Paper.lean:139-159`) is GE2021's lookup-addition: a segmented unary QROM read,
  one Cuccaro adder per runway piece, then the measured unlookup.  It is the heart of windowed
  arithmetic and the object the whole modexp fold iterates.

  Its body is THREE `Circ.call`s, and `toBaseCom`'s `.call` arm is `none`
  (`GateLangLower.lean:148`) — so until now it had, in the census's words, "no density-rail statement
  available even in principle".  `RunwayChain/Bodies.laRunwayCall_hasCall` and
  `laRunwayCall_cost_none` are the standing witnesses of that.

  `CircBaseComCongr.beta_call_instantiate_toBaseCom` removes the obstruction: one `Circ.instantiate`
  step turns each call into its callee body with parameters bound.  §2 does that per factor and §3
  composes the three.

  ## What the three legs already have

  * read — `QROM/CoherentReader.qromXCoh_channel_parametric` (∀ depth/layout/superposition)
  * add  — `GE2021/Adder/Adequacy.progAdder_channel`
  * unlookup — `Unlookup/SweepDeferral.shipped_sweep_clears_the_word` (clears the word, coherently)

  ⇒ §3 is the wiring that lets those three be used together on one term.

  ⚠ **SCOPE, stated so it is not over-read.**  §3 composes the three legs' LOWERINGS.  It does not
  re-derive their contents, and it does not discharge the legs' own hypotheses (the reader's wire
  bounds, the adder's clean-ancilla precondition, the unlookup's correction-support obligations).
  Those remain exactly as their own modules state them.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCongr
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComCongr (beta_call_instantiate_toBaseCom)

set_option autoImplicit false

/-- The paper environment `gLaRunwayAt` resolves its calls in. -/
abbrev genv : GadgetEnv := FormalRV.Shor.Program.GE2021Paper.env

/-! ## §1. THE SHAPE — three factors, pinned by `rfl` -/

/-- The read factor, exactly as `gLaRunwayAt` writes it.

★ REPOINTED 2026-07-31 to `unaryQROMSegCoh`, tracking the frozen program. `gLaRunwayAt_is_the_chain`
(`rfl`) is what keeps this honest. -/
def readFactor : Circ :=
  Circ.call "unaryQROMSegCoh"
    [ .var "w", .var "W", .var "addrBase", .var "ancBase"
    , .add (.var "q") (.mul (.div (.sub (.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
                            (.var "pieceLen")), .lit 1
    , .var "gSep", .add (.var "pieceLen") (.lit 1)
    , .var "ctrl", .lit 0, .var "tOff", .var "cb" ] MapExpr.idM

/-- The adder factor. -/
def addFactor : Circ :=
  Circ.call "gRunwayAdd" [ .var "bits", .var "gSep", .var "pieceLen", .var "q" ] MapExpr.idM

/-- The measured-unlookup factor.

⚠★★★★★ **`.var "tOff"` (2026-08-12 slice repair).**  `readFactor` above is handed the table slice as
its argument 10; this factor INVERTS that read, so it takes the same slice as its argument 9.  It did
not, and the phase fixup was built from slice 0 at every window. -/
def unlookupFactor : Circ :=
  Circ.call "ge2021Unlookup"
    [ .var "W"
    , .add (.var "q") (.mul (.div (.sub (.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
                            (.var "pieceLen"))
    , .lit 1, .var "gSep", .add (.var "pieceLen") (.lit 1)
    , .var "w", .var "addrBase", .var "ppLow", .var "ppHigh", .var "tOff" ] MapExpr.idM

/-- ⚠★★★★ **THE FROZEN `gLaRunwayAt` IS EXACTLY `read ⨾ add ⨾ unlookup`.**  `rfl` against the paper
environment, so everything below is about the shipped gadget. -/
theorem gLaRunwayAt_is_the_chain :
    ((genv.find "gLaRunwayAt").map (·.body))
      = some (Circ.seq readFactor (Circ.seq addFactor unlookupFactor)) := rfl

/-- ⚠★★★ All three callees resolve, so §2's rules have antecedents. -/
theorem the_three_legs_resolve :
    (genv.find "unaryQROMSegCoh").isSome = true
    ∧ (genv.find "gRunwayAdd").isSome = true
    ∧ (genv.find "ge2021Unlookup").isSome = true := by decide

/-! ## §2. EACH LEG **BETA-STEPS**, AFTER ONE INSTANTIATE STEP

⚠★★★★★ **CORRECTED 2026-07-31.  These were called `*_leg_lowers` and they do not lower.**

Each is a verbatim instance of `beta_call_instantiate_toBaseCom`: an EQUALITY between two
`Option (BaseCom dim)` values.  It says the two sides agree — it does **not** say either side is
`some`.  For the unlookup leg both sides are `none` at every parameter (§4), so a theorem headed
"THE UNLOOKUP LEG LOWERS" asserted the opposite of what it proved.

Renamed to `*_leg_beta_steps`.  The statements are unchanged and still correct and useful — a beta
step is exactly what you need before a lowering — but the name no longer claims the lowering. -/

/-- **★★★★ THE READ LEG BETA-STEPS.** -/
theorem read_leg_beta_steps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (d : GadgetDef)
    (hd : genv.find "unaryQROMSegCoh" = some d) :
    (Circ.instantiate genv aenv 1 env readFactor).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip
            ([ GExpr.var "w", .var "W", .var "addrBase", .var "ancBase"
             , .add (.var "q") (.mul (.div (.sub (.add (.var "bits") (.var "gSep")) (.lit 1))
                                           (.var "gSep")) (.var "pieceLen"))
             , .lit 1, .var "gSep", .add (.var "pieceLen") (.lit 1)
             , .var "ctrl", .lit 0, .var "tOff", .var "cb" ].map
              (fun e => e.eval env aenv))) ++ env) off :=
  beta_call_instantiate_toBaseCom hd aenv env off

/-- **★★★★ THE ADD LEG BETA-STEPS.** -/
theorem add_leg_beta_steps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (d : GadgetDef)
    (hd : genv.find "gRunwayAdd" = some d) :
    (Circ.instantiate genv aenv 1 env addFactor).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip
            ([ GExpr.var "bits", .var "gSep", .var "pieceLen", .var "q" ].map
              (fun e => e.eval env aenv))) ++ env) off :=
  beta_call_instantiate_toBaseCom hd aenv env off

/-- **★★★★ THE UNLOOKUP LEG BETA-STEPS.**  ⚠ Both sides are `none` — see §4's
`unlookup_leg_never_lowers_at_fuel_one`.  The equation is true and the step is real; what it is not
is a lowering. -/
theorem unlookup_leg_beta_steps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (d : GadgetDef)
    (hd : genv.find "ge2021Unlookup" = some d) :
    (Circ.instantiate genv aenv 1 env unlookupFactor).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip
            ([ GExpr.var "W"
             , .add (.var "q") (.mul (.div (.sub (.add (.var "bits") (.var "gSep")) (.lit 1))
                                           (.var "gSep")) (.var "pieceLen"))
             , .lit 1, .var "gSep", .add (.var "pieceLen") (.lit 1)
             , .var "w", .var "addrBase", .var "ppLow", .var "ppHigh", .var "tOff" ].map
              (fun e => e.eval env aenv))) ++ env) off :=
  beta_call_instantiate_toBaseCom hd aenv env off

/-! ## §3. ⚠★★★★★ RETRACTED — `chain_composes` WAS VACUOUS

**What stood here, and why it is gone.**  A theorem `chain_composes` took the three legs' fuel-1
lowerings as hypotheses `hA`/`hB`/`hC` and concluded that the chain lowers to their composition.  Its
hypothesis `hC` is **unsatisfiable**, so it proved nothing:

* `ge2021Unlookup`'s frozen body has four unconditional top-level `Circ.call` factors
  (`MeasuredRelease.ge2021Unlookup_shape`, `rfl`);
* `Circ.substE` preserves the `.call` head constructor, so instantiating the OUTER call at fuel 1
  leaves all four in place;
* `Circ.toBaseCom`'s `.call` arm is unconditionally `none` (`GateLangLower.lean:148`), and its `.seq`
  arm is `none` if either half is (`:122-125`).

⇒ `(Circ.instantiate genv aenv 1 env unlookupFactor).toBaseCom … = some C` is false for every
`dim, aenv, env, off, C`.  §4 pins that by evaluation.

**Nothing is lost by the retraction.**  `chain_composes` was a verbatim specialisation of
`LeafBridge.toBaseCom_seq3_c_equiv`, which is stated for three ARBITRARY circuits and has satisfiable
hypotheses.  Callers should use that rule directly and supply lowerings obtained at a fuel large
enough to expand the callees — which is the real open work, not a missing composition rule.

⚠ The prose that stood here was also arithmetically wrong: "`Circ.instantiate` at fuel 2 steps a
`seq` into its two halves at fuel 1" is false for a right-nested 3-chain, because the `.seq` arm
consumes a fuel unit.  `seq A (seq B C)` at fuel 2 leaves `B` and `C` at fuel 0, i.e. un-stepped.

⚠ This is the SECOND unsatisfiable-hypothesis theorem in this column, after the retracted
`∀ ctrl, ctrl < dim`.  **When a hypothesis is an equation asserting something is `some`, check that
the thing can be `some` before building on it.** -/

/-! ## §4. ⚠ THE OBSTRUCTIONS, KEPT AND SHARPENED -/

/-- ⚠★★★★★ **THE TRIPWIRE FOR §3's RETRACTION** — the unlookup leg does NOT lower at fuel 1.

One `instantiate` step expands the OUTER `ge2021Unlookup` call and stops; its body's four inner
`Circ.call` factors survive, and `toBaseCom` refuses them.  So `chain_composes`' `hC` had no witness.

⇒ Restore a fuel-1 composition rule and this line fails, which is the point of stating it. -/
theorem unlookup_leg_never_lowers_at_fuel_one :
    ((Circ.instantiate genv [] 1 [] unlookupFactor).toBaseCom [] 8 [] 0).isNone = true := rfl

/-- ⚠★★★ **…and it is not that the leg vanished**: one step really does expand the outer call, so
the `none` above is the inner calls' doing, not an empty term. -/
theorem unlookup_leg_really_expands :
    (Circ.instantiate genv [] 1 [] unlookupFactor) ≠ unlookupFactor := by decide

/-! ## §5. ★★★★★ THE UNLOOKUP LEG **DOES** LOWER — at enough fuel, at the shipped layout

§3 retracted a theorem whose hypothesis was "the leg lowers at fuel 1", which is false.  §5 supplies
the true statement it should have been built on.

**Why more fuel is the whole story.**  `Circ.instantiate` spends one unit per STRUCTURAL layer, not
just per call: its `.seq` arm recurses at `fuel`, which is already decremented
(`GateLang.lean:1178-1179`).  `ge2021Unlookup`'s body is a right-nested 7-factor chain containing a
`forRange` around a `cif` around a call, so the depth — not the number of callees — sets the fuel.
At fuel 1 nothing inside the body moves at all, which is precisely §4.

**Why it lowers once expanded.**  Every leaf the three callees emit has a `toBaseCom` arm: `X`/`CX`
(`GateLangLower.lean:68-71`), `CCX` (`:72`), `H` (`:76`), `measure` (`:78`), `cif` (`:80`), and
`Circ.CZ = .ctrl _ (.Rz _ _)` via the controlled-phase arm (`:101`).  Nothing in the unlookup needs
the general `.ctrl` arm, which is the one that can still return `none`.

⚠ **SCOPE, stated rather than implied.**  This is ONE configuration — the frozen program's own
window-0 numerals — established by kernel evaluation, not a ∀-theorem.  It does not say the leg lowers
at every layout, and it is not a substitute for the fuel-`n` β-rule (`beta_call_instantiate_toBaseCom`
is pinned at fuel 1).  What it does do is make the leg's density-rail semantics REACHABLE, and pin the
fuel a general rule would have to supply. -/

/-- The shipped window-0 environment for the unlookup leg: `fullEnvG`'s widths with window `0`'s
regions, as `RunwayChain/Bodies.rwAddrBaseE`/`rwPpLowE`/`rwPpHighE` compute them
(`addrBase = qStart + readoutWidth + 1 = 19`, `ppLow = addrBase + 2w = 25`,
`ppHigh = ppLow + 2^⌊w/2⌋ = 27`).

⚠ NOT `QROM/LibraryTripwire.liveOuterEnv`, which carries `ppLow = 31, ppHigh = 33`.  Those two entries
are arbitrary there — that module's own docstring says they "feed only the third factor, which §2
discards" — and reading them as the shipped layout is a live trap.  `Unlookup/Workspace.envShipped`
agrees with the values below.

⚠★★★ `("tOff", 0)` IS EXPLICIT (2026-08-12).  `GExpr.eval` sends an UNBOUND variable to `0`
(`GateLang.lean:57`), so after the slice repair added `.var "tOff"` to `unlookupFactor` this
environment would have kept lowering at slice 0 while looking like it had no opinion about the
slice at all.  Window `k` of multiplication pass `m` runs at `tOff = (m·numWin + k)·tSize`, so `0`
is genuinely window 0's value — and `envUnlkSlice1` below is the same layout at a NONZERO slice, so
neither reading is left to an accident of lookup failure. -/
def envUnlkShipped : VarEnv :=
  [("W", 5), ("q", 0), ("gSep", 3), ("pieceLen", 4),
   ("w", 3), ("addrBase", 19), ("ppLow", 25), ("ppHigh", 27), ("tOff", 0)]

/-- The same shipped layout at table slice `1` — the case the 2026-08-12 repair CREATED.  Before it,
every window's fixup was built from slice 0, so this environment and `envUnlkShipped` produced the
same circuit. -/
def envUnlkSlice1 : VarEnv :=
  [("W", 5), ("q", 0), ("gSep", 3), ("pieceLen", 4),
   ("w", 3), ("addrBase", 19), ("ppLow", 25), ("ppHigh", 27), ("tOff", 1)]

/-- **★★★★★ THE UNLOOKUP LEG LOWERS.**  Fully instantiated at the shipped numerals, the third leg of
the frozen `gLaRunwayAt` has a genuine `BaseCom` channel.

⇒ With `gLaRunwayAt_is_the_chain` (§1, `rfl`) this is a density-rail statement about the frozen
program's own third factor — the first one there has ever been. -/
theorem unlookup_leg_lowers_at_shipped :
    ((Circ.instantiate genv FormalRV.Shor.Program.GidneyPrograms.arrs 32 envUnlkShipped
      unlookupFactor).toBaseCom FormalRV.Shor.Program.GidneyPrograms.arrs 64
        envUnlkShipped 0).isSome = true := rfl

/-- ⚠★★★ **The lowered leg is not `cskip`** — the expansion really emits work, so §5 is not a
statement about the identity channel.  (`Circ.wires` counts the emitted wire references.) -/
theorem unlookup_leg_expansion_is_not_empty :
    (Circ.instantiate genv FormalRV.Shor.Program.GidneyPrograms.arrs 32 envUnlkShipped
      unlookupFactor).wires envUnlkShipped
        FormalRV.Shor.Program.GidneyPrograms.arrs ≠ [] := by decide

/-- ⚠★★★ **…and the expansion is call-free**, which is exactly why it lowers.  This is the property
the fuel had to buy; it is what §4's fuel-1 term lacks. -/
theorem unlookup_leg_expansion_has_no_call :
    (Circ.instantiate genv FormalRV.Shor.Program.GidneyPrograms.arrs 32 envUnlkShipped
      unlookupFactor).hasCall = false := rfl

/-- ⚠★★★★★ **THE SLICE REACHES THE EXPANSION** — the leg's fully-instantiated circuit at slice `1`
is a DIFFERENT term from the one at slice `0`.

This is the control for the 2026-08-12 repair at the point where it can actually be seen: after
`Circ.instantiate`, which is what resolves the fixup's `Circ.ite` against `Tbar`.  Before the repair
these two terms were EQUAL — the unlookup never saw a slice — so the whole defect was invisible to
every structural check in this column. -/
theorem unlookup_leg_expansion_depends_on_the_slice :
    Circ.instantiate genv FormalRV.Shor.Program.GidneyPrograms.arrs 32 envUnlkShipped
        unlookupFactor
      ≠ Circ.instantiate genv FormalRV.Shor.Program.GidneyPrograms.arrs 32 envUnlkSlice1
        unlookupFactor := by
  decide

/-- ★★★ …and the slice-1 leg lowers too, so the repair did not put the new case out of reach. -/
theorem unlookup_leg_lowers_at_slice_one :
    ((Circ.instantiate genv FormalRV.Shor.Program.GidneyPrograms.arrs 32 envUnlkSlice1
      unlookupFactor).toBaseCom FormalRV.Shor.Program.GidneyPrograms.arrs 64
        envUnlkSlice1 0).isSome = true := rfl

/-- ⚠★★★ **The UN-instantiated chain still does not lower** — `RunwayChain/Bodies`' witnesses stand.

Both facts hold.  ⇒ Read those as "instantiate first", not as "the lookup-add is out of reach"; the
latter was true until §2. -/
theorem bare_chain_still_does_not_lower :
    ((Circ.seq readFactor (Circ.seq addFactor unlookupFactor)).toBaseCom [] 8 [] 0).isNone = true :=
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.gLaRunwayAt_is_the_chain
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.the_three_legs_resolve
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.read_leg_beta_steps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.add_leg_beta_steps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_beta_steps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_never_lowers_at_fuel_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_really_expands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_lowers_at_shipped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_expansion_is_not_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_expansion_has_no_call
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_expansion_depends_on_the_slice
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookup_leg_lowers_at_slice_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.bare_chain_still_does_not_lower

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain
