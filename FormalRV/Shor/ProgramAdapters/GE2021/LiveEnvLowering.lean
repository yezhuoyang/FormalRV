/-
  FormalRV.Shor.ProgramAdapters.GE2021.LiveEnvLowering
  ════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE ∀-PARAMETER DENSITY-RAIL LOWERING FOR THE GE2021 LIVE PATH.**

  ## The blocker this removes, and why it was never real

  `CircBaseComBridge.instantiated_program_lowers` (`:886`) is exactly the rule the GE2021 column
  needs: *any* circuit, instantiated at *any* fuel in *any* environment, lowers to `some` on the
  density rail once the instantiation is call-free.  It has **zero call sites**, and the recorded
  reason is that its library hypothesis

      hlib : ∀ d ∈ genv, lowerReadyUC d.body = true

  is FALSE on `GE2021Paper.env`.

  That is true and it is not a blocker.  **Measured: exactly 2 of the 124 gadgets fail
  `lowerReadyUC` — `cosetPrep` and `perPrimeBody` — and NEITHER is reachable from `gLaRunwayAt`,
  from `ge2021Unlookup`, or from `ge2021FullShor`.**  So the live path never consults them, and the
  hypothesis can be met simply by taking the sub-environment that satisfies it.

  ⇒ §1 does that and fires the rule.  The result is ∀-`fuel`, ∀-`env`, ∀-`dim`, ∀-`off`, ∀-`c`.

  ## What is still per-configuration, said plainly

  `hcall` — "this fuel was enough" — remains.  It is a decidable syntactic fact about a concrete
  instantiation, not a hypothesis about the state, and it is honest: `Circ.instantiate` spends one
  fuel unit per STRUCTURAL layer (`GateLang.lean:1178`; its `.seq` arm recurses at the
  already-decremented fuel), so no closed formula bounds it without a depth analysis.

  ⇒ This is the difference between "we can lower ONE configuration by kernel evaluation"
  (`LookupAddChain.unlookup_leg_lowers_at_shipped`) and "we can lower ANY configuration whose fuel we
  can check".  The second is what a fold above the lookup-add needs.

  ## Method note — this module is mostly a JOIN

  Nothing here is new mathematics.  `lowerReady`, `lowerReady_sound`, `lowerReadyUC`,
  `lowerReadyUC_instantiate`, `lowerReady_of_lowerReadyUC` and `instantiated_program_lowers` all
  already existed in `CircBaseComBridge`.  What was missing was a two-line observation about which
  gadgets fail and whether the live path calls them.  **Sixth instance in three sessions of a
  "blocker" that was a missing sentence rather than a missing proof.**
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAddChain
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
  (lowerReadyUC instantiated_program_lowers)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★★★★★ THE LIVE SUB-ENVIRONMENT, AND THE RULE FIRING ON IT -/

/-- The GE2021 gadget environment restricted to the gadgets that can lower.

⚠ Defined as a FILTER rather than by listing names: the `hlib` proof is then `List.mem_filter` and
cannot drift out of date if a gadget is added or edited. -/
def genvLive : GadgetEnv :=
  FormalRV.Shor.Program.GE2021Paper.env.filter (fun d => lowerReadyUC d.body)

/-- **The library hypothesis, discharged by construction.**  Every member of a filter satisfies the
filter's predicate — so this proof survives any future edit to the environment. -/
theorem genvLive_hlib : ∀ d ∈ genvLive, lowerReadyUC d.body = true :=
  fun _ hd => (List.mem_filter.mp hd).2

/-- **★★★★★ THE ∀-PARAMETER LOWERING.**

For every `dim`, `aenv`, `fuel`, `env`, `off` and every `lowerReadyUC` circuit `c`: once the
instantiation in the live environment is call-free, it has a genuine `BaseCom` channel.

⇒ The density rail is now reachable for the GE2021 live path at ARBITRARY parameters, not only at
the one configuration kernel evaluation can settle. -/
theorem live_instantiated_lowers (aenv : ArrEnv) (dim fuel : Nat) (env : VarEnv) (c : Circ)
    (hc : lowerReadyUC c = true)
    (hcall : (Circ.instantiate genvLive aenv fuel env c).hasCall = false) (off : Nat) :
    ((Circ.instantiate genvLive aenv fuel env c).toBaseCom aenv dim env off).isSome = true :=
  instantiated_program_lowers genvLive aenv dim genvLive_hlib fuel env c hc hcall off

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive_hlib
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.live_instantiated_lowers

/-! ## §2. ⚠ WHAT WAS DROPPED, AND THE PROOF THAT IT DOES NOT MATTER

A filtered environment is only honest if the drop is VISIBLE and its irrelevance is CHECKED.  §2 is
that check, in the monotone-baseline discipline `scripts/check_layering.py` uses: the dropped set may
SHRINK, never grow, and a new offender fails the build here rather than silently changing what
`genvLive` means. -/

/-- ⚠★★★ **EXACTLY TWO GADGETS ARE DROPPED, AND THEY ARE NAMED.**

`cosetPrep` and `perPrimeBody` are the only members of `GE2021Paper.env` failing `lowerReadyUC`.
(Count is 125/123 since the 2026-07-31 QPE repair added `gExpWindowRead`, which IS `lowerReadyUC`.)
A third offender appearing breaks this line. -/
theorem dropped_gadgets_are_exactly_two :
    (FormalRV.Shor.Program.GE2021Paper.env.filter
      (fun d => !(lowerReadyUC d.body))).map (·.name) = ["cosetPrep", "perPrimeBody"] := rfl

/-- ⚠★★ **…out of 124**, so `genvLive` is not a degenerate rump environment. -/
theorem genvLive_keeps_almost_everything :
    FormalRV.Shor.Program.GE2021Paper.env.length = 125 ∧ genvLive.length = 123 := ⟨rfl, rfl⟩

/-- ⚠★★★★★ **THE DROP IS INVISIBLE ON THE LIVE PATH.**

Instantiating the shipped unlookup leg in `genvLive` gives the SAME term as instantiating it in the
full environment.  So restricting the environment did not change the circuit the theorems are about —
which is the only thing that could have made §1 a statement about a different program.

⇒ Together with `LookupAddChain.unlookup_leg_lowers_at_shipped`, the ∀-rule and the evaluated
instance agree on the shipped configuration. -/
theorem genvLive_agrees_on_the_unlookup_leg :
    Circ.instantiate genvLive FormalRV.Shor.Program.GidneyPrograms.arrs 32
        FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.envUnlkShipped
        FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookupFactor
      = Circ.instantiate FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.genv
          FormalRV.Shor.Program.GidneyPrograms.arrs 32
          FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.envUnlkShipped
          FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookupFactor := rfl

/-- **★★★★ §1 FIRES ON THE SHIPPED UNLOOKUP LEG.**

The ∀-parameter rule, instantiated: the leg's own `lowerReadyUC` and call-freeness are both `rfl`,
and the conclusion is its density-rail lowering — obtained through the general rule rather than by
evaluating `toBaseCom` itself.

⇒ Two independent routes now reach the same fact, which is the cross-check that the general rule is
about the shipped object. -/
theorem shipped_unlookup_leg_lowers_via_the_rule (dim : Nat) (off : Nat) :
    ((Circ.instantiate genvLive FormalRV.Shor.Program.GidneyPrograms.arrs 32
        FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.envUnlkShipped
        FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.unlookupFactor).toBaseCom
        FormalRV.Shor.Program.GidneyPrograms.arrs dim
        FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.envUnlkShipped off).isSome = true :=
  live_instantiated_lowers _ dim 32 _ _ rfl rfl off

/-! ## §3. ★★★★★ THE MILESTONE — THE WHOLE REPOINTED LOOKUP-ADD LOWERS ON THE DENSITY RAIL

`gLaRunwayAt` was repointed onto the COHERENT reader on 2026-07-31 (`GE2021Paper.lean:144`). §3 is
the certificate that the repointed object is reachable: the entire frozen lookup-add — `read ⨾ add ⨾
unlookup`, all three legs, every callee inlined — has a genuine `BaseCom` channel.

**Why this could not be stated before today**, in the order the obstructions fell:

1. `toBaseCom`'s `.call` arm is `none`, so no composite gadget lowered at all. Removed by
   `beta_call_instantiate_toBaseCom` — but only at fuel 1, i.e. for LEAF callees.
2. The whole QROM column lowered the reader through `EGate`, which has `mz` but no `H` and no `CZ`,
   so the coherent reader "does not lower to `EGate` at all" (`GidneyPrograms.lean:190-197`). That
   is a fact about the **EGate rail** and was read as a blanket obstruction to the repoint.
3. On the DENSITY rail the coherent reader lowers fine — it is `lowerReadyUC` — but the rule that
   turns that into a lowering (`instantiated_program_lowers`) had never been fired, because its
   `hlib` is false on the full environment. §1 fires it.

⇒ The repoint was blocked on a rail migration, and the rail it needed is this one. -/

/-- The shipped window-0 environment for the whole lookup-add. -/
def envLa : VarEnv :=
  [("w", 3), ("W", 5), ("bits", 6), ("gSep", 3), ("pieceLen", 4), ("addrBase", 19),
   ("ancBase", 22), ("ppLow", 25), ("ppHigh", 27), ("q", 0), ("ctrl", 900), ("tOff", 0),
   ("cb", 0)]

/-- The frozen lookup-add, as a call — the object `gLaRwAt` makes at window `k`. -/
def laCallFull : Circ :=
  Circ.call "gLaRunwayAt"
    [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "addrBase",
     .var "ancBase", .var "ppLow", .var "ppHigh", .var "q", .var "ctrl", .var "tOff", .var "cb"] MapExpr.idM

/-- **★★★★★ THE REPOINTED LOOKUP-ADD HAS A DENSITY CHANNEL — at every `dim` and every `off`.**

Fuel 32 suffices (measured: call-free from 24). Both hypotheses of §1's ∀-parameter rule are `rfl`.

⇒ With `LookupAddChain.gLaRunwayAt_is_the_chain` (`rfl`) and
`QROM/LibraryTripwire.progLiveCoh_is_the_reader_gLaRunwayAt_calls` (which pins that the read stage
reached through this very body IS `unaryQROMSegCoh`), this is a density-rail statement about the
frozen program's lookup-add **with the address-collapsing reader off the path**. -/
theorem shipped_lookupAdd_lowers (dim : Nat) (off : Nat) :
    ((Circ.instantiate genvLive FormalRV.Shor.Program.GidneyPrograms.arrs 32 envLa
        laCallFull).toBaseCom FormalRV.Shor.Program.GidneyPrograms.arrs dim envLa off).isSome
      = true :=
  live_instantiated_lowers _ dim 32 _ _ rfl rfl off

/-- ⚠★★★ **Not a statement about `cskip`** — the expansion emits real wires. -/
theorem shipped_lookupAdd_expansion_is_not_empty :
    (Circ.instantiate genvLive FormalRV.Shor.Program.GidneyPrograms.arrs 32 envLa
      laCallFull).wires envLa FormalRV.Shor.Program.GidneyPrograms.arrs ≠ [] := by decide

/-- ⚠★★★★ **AND THE COHERENT RELEASE IS REALLY IN THERE.**

`Circ.applyNatDefined` is `false` exactly when a circuit contains `H` (`GateLang.lean:567`), and it
is the coherent reader's X-basis AND-uncompute that puts one on the READ stage.

⇒ This is the anti-lookalike check for the repoint at the density rail: a body still built on the
`Circ.mz` reader would not carry the read stage's Hadamard. Combined with
`LibraryTripwire.progLive_is_no_longer_the_reader_gLaRunwayAt_calls`, the defective reader is pinned
off the live path from two independent directions. -/
theorem shipped_lookupAdd_is_not_classically_evaluable :
    (Circ.instantiate genvLive FormalRV.Shor.Program.GidneyPrograms.arrs 32 envLa
      laCallFull).applyNatDefined = false := rfl

/-- ⚠★★ **The live sub-environment does not change the object** — same term as the full
environment, so §3 is about the frozen program and not about a filtered copy of it. -/
theorem genvLive_agrees_on_the_lookupAdd :
    Circ.instantiate genvLive FormalRV.Shor.Program.GidneyPrograms.arrs 32 envLa laCallFull
      = Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env
          FormalRV.Shor.Program.GidneyPrograms.arrs 32 envLa laCallFull := rfl

/-! ## §3b. ★★★★★ THE SEMANTIC THEOREM THE REPOINT UNBLOCKS —
     **the lookup-add's channel IS its three legs composed**

This is the statement the RETRACTED `LookupAddChain.chain_composes` claimed and could not have: its
hypothesis `hC` asserted the unlookup leg lowers at fuel 1, which is false at every parameter, so it
was an implication with an unsatisfiable antecedent.

What was missing was never the composition rule — `LeafBridge.toBaseCom_seq3_c_equiv` has always been
there, stated for three arbitrary circuits. What was missing was **three legs that actually lower**.
§3 supplies them: at fuel 32 the frozen body expands to a call-free `Circ.seq read (Circ.seq add
unlookup)` and `CircBaseComBridge.lowerReady_sound` lowers each leg at every `dim`, `env` and `off`.

⇒ **The GE2021 windowed-arithmetic step now has a density-rail channel that factors through its own
three stages** — the coherent QROM read, the carry-runway adder, and the measured unlookup — on the
frozen program, with the address-collapsing reader off the path (§4). -/

/-- The frozen lookup-add, fully expanded at the shipped window-0 layout. -/
def laInst : Circ :=
  Circ.instantiate genvLive FormalRV.Shor.Program.GidneyPrograms.arrs 32 envLa laCallFull

/-- Its read leg — projected out of the expanded body rather than re-transcribed, so it cannot drift
from the program.  (Same discipline as `QROM/LibraryTripwire.liveQromStage`.) -/
def readInst : Circ := match laInst with | .seq r _ => r | c => c

/-- Its adder leg. -/
def addInst : Circ := match laInst with | .seq _ (.seq a _) => a | c => c

/-- Its unlookup leg. -/
def unlkInst : Circ := match laInst with | .seq _ (.seq _ u) => u | c => c

/-- ⚠★★★ **THE EXPANDED BODY REALLY IS `read ⨾ add ⨾ unlookup`** — `rfl`, so the three projections
above are the program's own factors and not a hand-assembled triple.  (The hand-assembly was one of
the defects in the retracted `chain_composes`.) -/
theorem laInst_is_seq3 : laInst = Circ.seq readInst (Circ.seq addInst unlkInst) := rfl

/-- **★★★★★ THE LOOKUP-ADD'S DENSITY CHANNEL IS ITS THREE LEGS, COMPOSED.**

At every `dim` and `off`: each leg has a channel, and the whole step's channel is exactly their
sequential composition `A ⨾ B ⨾ C`.

⇒ This is the windowed-arithmetic step, on the H-faithful rail, factored through the stages the paper
describes — and, via `LookupAddChain.gLaRunwayAt_is_the_chain` (`rfl`) and §4, it is about the frozen
`gLaRunwayAt` with the coherent reader. -/
theorem shipped_lookupAdd_channel_is_the_three_legs (dim : Nat) (off : Nat) :
    ∃ A B C : BaseCom dim,
      readInst.toBaseCom FormalRV.Shor.Program.GidneyPrograms.arrs dim envLa off = some A
      ∧ addInst.toBaseCom FormalRV.Shor.Program.GidneyPrograms.arrs dim envLa off = some B
      ∧ unlkInst.toBaseCom FormalRV.Shor.Program.GidneyPrograms.arrs dim envLa off = some C
      ∧ laInst.toBaseCom FormalRV.Shor.Program.GidneyPrograms.arrs dim envLa off
          = some (Com.useq A (Com.useq B C)) := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp
    (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim
      FormalRV.Shor.Program.GidneyPrograms.arrs readInst rfl envLa off)
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp
    (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim
      FormalRV.Shor.Program.GidneyPrograms.arrs addInst rfl envLa off)
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim
      FormalRV.Shor.Program.GidneyPrograms.arrs unlkInst rfl envLa off)
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  rw [laInst_is_seq3]
  exact (FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toBaseCom_seq3_c_equiv
    FormalRV.Shor.Program.GidneyPrograms.arrs envLa off _ _ _ A B C A B C hA hB hC
    (BaseCom.c_equiv_refl _) (BaseCom.c_equiv_refl _) (BaseCom.c_equiv_refl _)).1

/-- ⚠★★★ **EACH LEG IS NON-TRIVIAL** — all three emit wires, so the factorisation is not
`cskip ⨾ cskip ⨾ (the whole thing)`. -/
theorem the_three_legs_are_all_real :
    readInst.wires envLa FormalRV.Shor.Program.GidneyPrograms.arrs ≠ []
    ∧ addInst.wires envLa FormalRV.Shor.Program.GidneyPrograms.arrs ≠ []
    ∧ unlkInst.wires envLa FormalRV.Shor.Program.GidneyPrograms.arrs ≠ [] := by
  refine ⟨by decide, by decide, by decide⟩

/-- ⚠★★★★ **AND THE READ LEG IS THE COHERENT ONE** — it contains an `H`, so the value rail is
undefined on it (`GateLang.lean:567`).  The retired `Circ.mz` reader is Hadamard-free at the read
stage, so this distinguishes them.

⇒ The factorisation above is about the REPOINTED step, not about the pre-repoint one. -/
theorem read_leg_is_the_coherent_reader :
    readInst.applyNatDefined = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.laInst_is_seq3
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.shipped_lookupAdd_channel_is_the_three_legs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.the_three_legs_are_all_real
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.read_leg_is_the_coherent_reader

/-! ## §4. ★★★★★ THE DEFECTIVE READER IS UNREACHABLE FROM THE LIVE PATH — by call-graph closure

§3 certifies the lookup-add. §4 certifies the whole runway modexp: walking `ge2021Gadgets`' call
graph from the live roots never reaches `unaryQROMSeg`.

⚠ This is the statement the repoint is actually FOR, and it is checked rather than asserted. Note
`unaryQROMSeg` still EXISTS and is still called — by its own recursion (which must stay: it is the
retired gadget, and the `Live`/`Forall` column and both tripwires are about it) and by `unaryQROM`,
whose callers (`gidneyLookupAddAt`, `babbushLookupAdd`, `contigWindowAddStep`) are the NON-runway
lookup-add family. Those are outside the GE2021 runway path and are recorded, not hidden. -/

/-- Call names a gadget body mentions. -/
private def callNamesOf : Circ → List String
  | .call n _ _            => [n]
  | .seq a b             => callNamesOf a ++ callNamesOf b
  | .ite _ a b           => callNamesOf a ++ callNamesOf b
  | .cif _ b             => callNamesOf b
  | .ctrl _ b            => callNamesOf b
  | .embed _ b           => callNamesOf b
  | .inv b               => callNamesOf b
  | .forRange _ _ _ b    => callNamesOf b
  | .forRangeH _ _ _ b   => callNamesOf b
  | .forRangeDown _ _ b  => callNamesOf b
  | _                    => []

private def calleesOf (n : String) : List String :=
  ((FormalRV.Shor.Program.GE2021Paper.env.find n).map (fun d => callNamesOf d.body)).getD []

/-- Fuel-bounded transitive closure of the call graph.  Structural, so it is `#guard`-evaluable. -/
private def reachN : Nat → List String → List String → List String
  | 0,   seen, _        => seen
  | _+1, seen, []       => seen
  | f+1, seen, n :: rest =>
      if seen.contains n then reachN f seen rest
      else reachN f (n :: seen) (calleesOf n ++ rest)

-- ★★★★★ THE HEADLINE, MACHINE-CHECKED.  Restore the old call site and the first two lines fail.
#guard !((reachN 2000 [] ["gModExpRwLoaded"]).contains "unaryQROMSeg")
#guard !((reachN 2000 [] ["gLaRwAt"]).contains "unaryQROMSeg")
#guard (reachN 2000 [] ["gModExpRwLoaded"]).contains "unaryQROMSegCoh"
#guard (reachN 2000 [] ["gLaRwAt"]).contains "unaryQROMSegCoh"
-- ⚠ NON-VACUITY: the walk really explores (a closure of 1 would make the above trivially true).
#guard (reachN 2000 [] ["gModExpRwLoaded"]).length > 10
-- ⚠ THE RESIDUE, VISIBLE AND MONOTONE: who still calls the defective reader at all.
#guard (FormalRV.Shor.Program.GE2021Paper.env.filter
          (fun d => (callNamesOf d.body).contains "unaryQROMSeg")).map (·.name)
        == ["unaryQROMSeg", "unaryQROM"]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.shipped_lookupAdd_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.shipped_lookupAdd_expansion_is_not_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.shipped_lookupAdd_is_not_classically_evaluable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive_agrees_on_the_lookupAdd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.dropped_gadgets_are_exactly_two
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive_keeps_almost_everything
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive_agrees_on_the_unlookup_leg
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.shipped_unlookup_leg_lowers_via_the_rule

end FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering
