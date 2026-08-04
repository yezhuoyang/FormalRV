/-
  FormalRV.Shor.ProgramAdapters.CircEGateRail
  ───────────────────────────────────────────
  ★★★ THE TRANSPORT RAIL: `Circ.denote` ⟶ `EGate`, in CONTRACT VOCABULARY.

  ## The problem this closes

  `CircEGateBridge.denote_eq_toEGate` proves the right thing and says it in the wrong language:
  a raw equality `(Circ.denote env aenv c s).1 = EGate.applyNat (toEGate env aenv c) s.1`.
  Because it is a bespoke equality rather than a rail, every measured result had to be restated by
  hand on the program side.  The measured drift this repairs, counted as Contract-vocabulary
  mentions per file before this module existed:

    | file                       | FunctionalCorrect | SameAction | LayoutSafe |
    |----------------------------|-------------------|------------|------------|
    | `GE2021AdderCertificate`   |                 2 |          4 |          2 |
    | `GE2021RunwayCertificate`  |                 0 |          0 |          2 |  (46 theorems)
    | `GE2021QROMCertificate`    |                 0 |          0 |          0 |  (7 theorems)
    | `CircEGateBridge`          |                 0 |          0 |          0 |

  ## ★ Why the rail is `SimulatesVia`, not `SameAction` — the state-type crux

  `SameAction φ₁ φ₂ Pre i₁ i₂` is `∀ c, Pre c → φ₂.run (i₂ c) = φ₁.run (i₁ c)`: an equality of
  state-transformer FUNCTIONS, so both interpretations must share ONE state type.  They do not.
  `CircIR.denoteInterp` runs on `DState = (Nat → Bool) × (Nat → Bool)`; any honest `EGate` interp
  runs on `Nat → Bool`.  Three routes were considered and two are REFUTED, not merely disliked:

  * **Lift `EGate` to the pair state**, `fun g s => (EGate.applyNat g s.1, s.2)`.  REFUTED on the
    actual target.  `Circ.mz` WRITES the pre-measurement value into the classical register, so the
    second component is not preserved: `CircEGateBridge.denote_mz_dirties_classical` exhibits
    exactly that, and on `segProg` the shipped reader leaves a set classical slot.  The equation
    is FALSE at that state; proving it would need a `sorry` or a `Pre` excluding the gadget the
    exercise is for.
  * **Give `EGate` a classical register** so the pair really matches.  This changes the IR's
    meaning, not the plumbing: `EGate.mz` is `Function.update f q false`, which RECORDS NOTHING,
    so there is no faithful classical component to supply without a new constructor — and every
    existing `EGate` theorem is stated about `Nat → Bool`.
  * **`SimulatesVia Prod.fst`** — agreement modulo a state PROJECTION (`Contract.Obligation` §6,
    transports in `Contract.Transfer` §2b).  This is `CircEGateBridge`'s own scope note
    (":56-63 — stated on the QUBIT component only") promoted from prose to a typed obligation.
    `SameAction` is recovered at `π = id` (`sameAction_iff_simulatesVia_id`), so this is one
    vocabulary generalised, not a second one.

  ★ THE HONEST SCOPE, stated up front rather than discovered later: `SimulatesVia Prod.fst` can
  carry only obligations that FACTOR THROUGH the qubit register.  Anything about the classical
  register — a measured OUTCOME, a feed-forward decision, a `Circ.mzRecord` — is outside it BY
  CONSTRUCTION, because `EGate.mz` discards the measured bit.  That is the honest reach of the
  measured IR, and it is enforced by the types (`WorkspaceRoles.pull Prod.fst`), not by a comment.

  ## Layering: why the heavy `EGate` columns live HERE and not in `Contract/Instances/EGateIR.lean`

  `EGate`'s cost and typing functions are scattered across four namespaces with very different
  import weights (measured transitive closures, module counts): `MeasUncompute` 78,
  `MeasuredAdder…Def` 79, `GidneyTCount` 290, `EGateToUnitaryBridge` 291, `GidneyRunwayMul` 305.
  `FormalRV.Contract`'s own closure is 36.  Taking the heavy two into the obligation layer would
  make it 301 — the exact coupling that layer exists to remove.  This module already sits on the
  307-module `CircEGateBridge` closure, so supplying them here costs +19 modules instead of +265.
  `EGateIR.lean` takes the cheap half; this file takes the expensive half; both headers say so.
  The real fix is to move `numCCX` / `WellTypedAt` next to the IR they describe.

  No `sorry`, no `native_decide`, no `flatC`.  Gated by `#verify_clean` below — which also gates
  the new `Contract.Transfer` §2b lemmas TRANSITIVELY, since `Contract/` may not import the
  verifier (`Contract/README.md`, "Why there is no `#verify_clean` inside this layer").
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Contract.Instances.EGateIR
import FormalRV.Contract.Instances.CircIR
import FormalRV.Shor.GidneyRunwayMul
import FormalRV.Shor.ProgramAdapters.EGateFlatten
import FormalRV.Shor.GidneyTCount
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircEGateRail

open FormalRV.Contract
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Framework (Gate)

set_option autoImplicit false
set_option maxRecDepth 100000

universe u

variable {Cfg : Type u}

/-! ## §1. ★★★ THE RAIL

One theorem.  Everything else in this file, and every measured result the program layer will ever
transport, is an application of it. -/

/-- **★★★ THE MEASURED TRANSPORT RAIL.**  For any program in the measured fragment, the program
language's `denote` semantics SIMULATES the repo's measured `EGate` IR via the qubit projection —
at every configuration, environment, array environment and state.

This is `CircEGateBridge.denote_eq_toEGate_of_mzFragment` restated in the shared vocabulary, and
it is the whole content of the rail: the proof term is the bridge itself, unchanged.  What the
restatement buys is that `Contract.Transfer` §2b now applies, so a `FunctionalCorrect`,
`ReturnsZero`, `RestoresBorrowed`, `ResetSafe` or `PreservesInvariant` proved about the `EGate`
image lands on the `Circ` program with NO new induction and NO new bespoke lemma. -/
theorem simulatesVia_toEGate {env : VarEnv} {aenv : ArrEnv}
    {inState : Cfg → CircIR.DState} {Pre : Cfg → Prop} {prog : Cfg → Circ}
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true) :
    SimulatesVia Prod.fst (CircIR.denoteInterp env aenv inState)
      (EGateIR.interp (fun c => (inState c).1)) Pre prog
      (fun c => toEGate env aenv (prog c)) :=
  fun c hc s => denote_eq_toEGate_of_mzFragment (prog c) (hfrag c hc) env aenv s

/-- The entry-state side condition the transports need, discharged once: the `EGate`
interpretation's entry state IS the projection of the program's.  Every use below passes this. -/
theorem inState_proj {env : VarEnv} {aenv : ArrEnv} {inState : Cfg → CircIR.DState} :
    ∀ c, Prod.fst ((CircIR.denoteInterp env aenv inState).inState c)
      = (EGateIR.interp (fun c => (inState c).1)).inState c :=
  fun _ => rfl

/-! ## §2. The rail, specialised to each obligation family

Three one-line corollaries, so a consumer writes one application instead of assembling the rail,
the entry-state condition and the transport by hand.  These are the generic forms; §5 instantiates
them at the shipped GE2021 reader. -/

/-- **Functional correctness transports onto the program.**  Note the decoder composes with
`Prod.fst`: the answer lives in the qubit register, which is exactly where a measured gadget's
`EGate` certificate puts it. -/
theorem functionalCorrect_of_egate {V : Type} {env : VarEnv} {aenv : ArrEnv}
    {inState : Cfg → CircIR.DState} {Pre : Cfg → Prop} {prog : Cfg → Circ}
    {decode : Cfg → (Nat → Bool) → V} {eval : Cfg → V}
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hf : FunctionalCorrect (EGateIR.interp (fun c => (inState c).1)) Pre decode eval
      (fun c => toEGate env aenv (prog c))) :
    FunctionalCorrect (CircIR.denoteInterp env aenv inState) Pre
      (fun c s => decode c (Prod.fst s)) eval prog :=
  SimulatesVia.functionalCorrect (simulatesVia_toEGate hfrag) inState_proj hf

/-- **Borrowed-workspace restoration transports.**  At an INFINITE borrowed role this is the frame
condition (`Contract.Obligation` §3), which is what §4 uses. -/
theorem restoresBorrowed_of_egate {env : VarEnv} {aenv : ArrEnv}
    {inState : Cfg → CircIR.DState} {Pre : Cfg → Prop} {prog : Cfg → Circ}
    {roles : WorkspaceRoles Cfg (Nat → Bool)}
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hb : RestoresBorrowed (EGateIR.interp (fun c => (inState c).1)) Pre roles
      (fun c => toEGate env aenv (prog c))) :
    RestoresBorrowed (CircIR.denoteInterp env aenv inState) Pre
      (WorkspaceRoles.pull Prod.fst roles) prog :=
  SimulatesVia.restoresBorrowed (simulatesVia_toEGate hfrag) inState_proj hb

/-- **`ResetSafe` transports** — the obligation a MEASURED gadget actually has, and the one a
reversible-only rail could not carry at all. -/
theorem resetSafe_of_egate {env : VarEnv} {aenv : ArrEnv}
    {inState : Cfg → CircIR.DState} {Pre : Cfg → Prop} {prog : Cfg → Circ}
    {roles : WorkspaceRoles Cfg (Nat → Bool)}
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hr : ResetSafe (EGateIR.interp (fun c => (inState c).1)) Pre roles
      (fun c => toEGate env aenv (prog c))) :
    ResetSafe (CircIR.denoteInterp env aenv inState) Pre
      (WorkspaceRoles.pull Prod.fst roles) prog :=
  SimulatesVia.resetSafe (simulatesVia_toEGate hfrag) inState_proj hr

/-- Clean-workspace restoration, for completeness of the three families. -/
theorem returnsZero_of_egate {env : VarEnv} {aenv : ArrEnv}
    {inState : Cfg → CircIR.DState} {Pre : Cfg → Prop} {prog : Cfg → Circ}
    {roles : WorkspaceRoles Cfg (Nat → Bool)}
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hz : ReturnsZero (EGateIR.interp (fun c => (inState c).1)) Pre roles
      (fun c => toEGate env aenv (prog c))) :
    ReturnsZero (CircIR.denoteInterp env aenv inState) Pre
      (WorkspaceRoles.pull Prod.fst roles) prog :=
  SimulatesVia.returnsZero (simulatesVia_toEGate hfrag) inState_proj hz

/-! ## §3. The heavy half of the `EGateIR` instance

Parked here for import weight (see the header).  These complete the instance's cost and layout
columns; none of them is invented — every counter and predicate already existed in the repo. -/

/-- **The literal AND-count** (`GidneyTCount.EGate.numCCX`): no `tcount / 7` anywhere. -/
def numCCXModel : CostModel EGate Nat :=
  { name := "egate-numCCX", eval := FormalRV.Shor.GidneyTCount.EGate.numCCX }

/-- **The Gidney-2018 temporary-AND T-count** (4 T per AND, 0 to uncompute by measurement). -/
def gidneyTCountModel : CostModel EGate Nat :=
  { name := "egate-gidney-tcount", eval := FormalRV.Shor.GidneyTCount.gidneyTCount }

theorem numCCXAdditive : Additive EGateIR.seqOp numCCXModel := ⟨fun _ _ => rfl⟩

/-- **`EGate.toffoli` IS additive** — the `Additive` theorem `EGateIR.toffoliModel` could not
carry, because `tcount / 7` is not additive by `rfl`.  The route is the repo's own
`toffoli_eq_numCCX`: integer division is eliminated in favour of the literal AND-count, which is
additive definitionally. -/
theorem toffoliAdditive : Additive EGateIR.seqOp EGateIR.toffoliModel :=
  ⟨fun a b => by
    simp only [EGateIR.toffoliModel, FormalRV.Shor.GidneyTCount.EGate.toffoli_eq_numCCX]
    rfl⟩

theorem gidneyTCountAdditive : Additive EGateIR.seqOp gidneyTCountModel :=
  ⟨fun a b => by
    simp only [gidneyTCountModel, FormalRV.Shor.GidneyTCount.gidneyTCount,
      FormalRV.Shor.GidneyTCount.EGate.toffoli_eq_numCCX]
    show _ * (FormalRV.Shor.GidneyTCount.EGate.numCCX a +
      FormalRV.Shor.GidneyTCount.EGate.numCCX b) = _
    ring⟩

/-- **`EGate.WellTypedAt`** as the second `LayoutSafe` predicate — index bound AND pairwise-wire
distinctness, which is what the DENSITY lowering (`EGateToUnitaryBridge.eGate_toCom_basis`) needs
and what `EGateIR.boundedBy` deliberately does not supply. -/
def wellTyped (dim : Cfg → Nat) : Cfg → EGate → Prop :=
  fun c g => FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt (dim c) g

/-- Well-typedness composes over `EGate.seq` definitionally, as boundedness does. -/
theorem layoutSafe_wellTyped_seq {dim : Cfg → Nat} {Pre : Cfg → Prop} {i₁ i₂ : Cfg → EGate}
    (h₁ : LayoutSafe (wellTyped dim) Pre i₁) (h₂ : LayoutSafe (wellTyped dim) Pre i₂) :
    LayoutSafe (wellTyped dim) Pre (fun c => EGate.seq (i₁ c) (i₂ c)) :=
  fun c hc => ⟨h₁ c hc, h₂ c hc⟩

/-! ## §4. The frame, as a REUSABLE obligation — no evaluation anywhere

`Contract.Obligation` §3 records that a gadget's frame condition — "every wire outside the declared
footprint is untouched" — IS `RestoresBorrowed` at an INFINITE borrowed role, and that every gadget
in this repo restates it by hand.  For the measured IR the frame follows from the LAYOUT alone:
`GidneyRunwayMul.EGate_applyNat_ge_of_boundedBy` says a circuit whose indices are all `< B` fixes
every index `≥ B`.

The lemma below turns that into the obligation, on the `EGate` side, generically.  §5 rides it
through the rail onto a real program.  Note there is no evaluation of any circuit here: the
hypothesis is a LAYOUT fact and the conclusion is a SEMANTIC one, which is precisely the trade a
frame lemma exists to make. -/

/-- **Layout bound ⟹ frame, as `RestoresBorrowed`.**  Every wire at or above the declared width is
returned to its entry value — the infinite borrowed role, discharged from `boundedBy` alone. -/
theorem restoresBorrowed_frame_of_boundedBy {B : Cfg → Nat} {Pre : Cfg → Prop}
    {inState : Cfg → (Nat → Bool)} {impl : Cfg → EGate}
    (hb : LayoutSafe (EGateIR.boundedBy B) Pre impl) :
    RestoresBorrowed (EGateIR.interp inState) Pre
      { clean := fun _ _ => False
        borrowed := fun c o => ∃ q, B c ≤ q ∧ o = EGateIR.wire q
        reset := fun _ _ _ => False }
      impl := by
  rintro c hc o ⟨q, hq, rfl⟩
  have hframe := FormalRV.Shor.GidneyRunwayMul.EGate_applyNat_ge_of_boundedBy (B c) (impl c)
    (hb c hc) (inState c) q hq
  show (if EGate.applyNat (impl c) (inState c) q then 1 else 0)
      = (if inState c q then 1 else 0)
  rw [hframe]

/-! ## §5. ★ THE RETROFIT — the SHIPPED GE2021 QROM reader, as Contract obligations

`CircEGateBridge.segProg` is the frozen library's own `unaryQROMSeg`, reached through the string
`"unaryQROMSeg"` and `gidneyGadgets` (d = 3, W = 6, segment-major, control on wire 20, address on
10-12, ancillas on 13-15), instantiated at fuel 23.  `segProg_hasCall = false` is the paired fuel
obligation, without which a residual `.call` would make every statement below a claim about a
no-op.

Everything here is UNCONDITIONAL — no hypothesis about what the reader computes, and in particular
NO use of the `unaryQROMAt` transport, which is out of scope for this module. -/

/-- The EGate image of the shipped reader, named once. -/
def eSeg : EGate :=
  toEGate segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg

/-- **★ The retrofit of `segProg_bridged`.**  The shipped reader's raw bridging equality, restated
as a Contract obligation: the program SIMULATES its measured `EGate` image via the qubit
projection, at every configuration, entry state and state.

This is the statement `segProg_bridged` was making all along; the difference is that this one is
in the vocabulary `Contract.Transfer` §2b consumes, so the four corollaries below follow from it
with no further work. -/
theorem segProg_simulatesVia {inState : Cfg → CircIR.DState} :
    SimulatesVia Prod.fst
      (CircIR.denoteInterp segEnv FormalRV.Shor.Program.GidneyPrograms.arrs inState)
      (EGateIR.interp (fun c => (inState c).1)) (fun _ => True)
      (fun _ => segProg) (fun _ => eSeg) :=
  simulatesVia_toEGate (fun _ _ => segProg_mzFragment)

/-- **★ The reader's LAYOUT, by computation.**  `21` is TIGHT: the control wire is 20, so no
smaller bound holds.  Decidable via `EGateIR.instDecidableEGateBoundedBy`. -/
theorem eSeg_boundedBy : FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy 21 eSeg := by decide

/-- The same fact as the `LayoutSafe` obligation. -/
theorem segProg_layoutSafe :
    LayoutSafe (EGateIR.boundedBy (Cfg := Cfg) (fun _ => 21)) (fun _ => True) (fun _ => eSeg) :=
  fun _ _ => eSeg_boundedBy

/-- **★★★ THE PAYOFF — a genuinely non-vacuous obligation about the SHIPPED program, derived
THROUGH the rail with no new induction and no evaluation of the circuit's action.**

Every wire at or above 21 is returned to its entry value by the GE2021 QROM reader's `Circ.denote`
semantics.  The chain is: `eSeg_boundedBy` (layout, by `decide`) → `restoresBorrowed_frame_of_
boundedBy` (frame, from `EGate_applyNat_ge_of_boundedBy`) → `restoresBorrowed_of_egate` (the rail,
`SimulatesVia Prod.fst`).  Three existing results, composed in Contract vocabulary; previously
this would have been a fourth bespoke theorem.

The borrowed role is INFINITE — `∃ q, 21 ≤ q` — which is the frame condition that
`Contract.Obligation` §3 says every gadget in this repo restates by hand. -/
theorem segProg_restoresBorrowed_frame {inState : Cfg → CircIR.DState} :
    RestoresBorrowed
      (CircIR.denoteInterp segEnv FormalRV.Shor.Program.GidneyPrograms.arrs inState)
      (fun _ => True)
      (WorkspaceRoles.pull Prod.fst
        { clean := fun _ _ => False
          borrowed := fun _ o => ∃ q, 21 ≤ q ∧ o = EGateIR.wire q
          reset := fun _ _ _ => False })
      (fun _ => segProg) :=
  restoresBorrowed_of_egate (fun _ _ => segProg_mzFragment)
    (restoresBorrowed_frame_of_boundedBy segProg_layoutSafe)

/-! ### The reader's cost, computed once and stated as obligations

The three raw counts are separate lemmas because a `decide` inside a lambda cannot see past the
bound configuration variable; separating them also makes the numbers greppable. -/

/-- 49 T under the textbook 7-T Toffoli decomposition. -/
theorem eSeg_tcount : EGate.tcount eSeg = 49 := by decide

/-- 7 measurement-uncomputed ANDs — the `2^d - 1 = 7` unary-iteration nodes of a d = 3 read. -/
theorem eSeg_numCCX : FormalRV.Shor.GidneyTCount.EGate.numCCX eSeg = 7 := by decide

/-- 28 T under Gidney's temporary-AND model (4 T per AND, 0 to uncompute by measurement). -/
theorem eSeg_gidneyTCount : FormalRV.Shor.GidneyTCount.gidneyTCount eSeg = 28 := by decide

/-- **★ The reader's COST, as an `ExactCost` obligation.**  49 T under the textbook 7-T Toffoli
model — the literal count of the shipped program's `EGate` image, by kernel computation.

Cost rides no rail, and correctly so: `Contract.Transfer.cost_does_not_descend_along_refines`
proves cost cannot descend along an action-preserving relation, because refining to a cheaper
circuit is the entire point.  A cost claim is a claim about the emitted TERM, so it is stated
directly about the image. -/
theorem segProg_exactCost_tcount :
    ExactCost EGateIR.tcountModel (Cfg := Cfg) (fun _ => True) (fun _ => eSeg) 49 :=
  fun _ _ => eSeg_tcount

/-- The same circuit under the Gidney temporary-AND model: 7 ANDs, 28 T.  Two models, one
implementation, distinguished by `CostModel.name` — which is why that field exists. -/
theorem segProg_exactCost_numCCX :
    ExactCost numCCXModel (Cfg := Cfg) (fun _ => True) (fun _ => eSeg) 7 :=
  fun _ _ => eSeg_numCCX

theorem segProg_exactCost_gidney :
    ExactCost gidneyTCountModel (Cfg := Cfg) (fun _ => True) (fun _ => eSeg) 28 :=
  fun _ _ => eSeg_gidneyTCount

/-! ### Anti-vacuity — the retrofit is not describing a no-op

`segProg_hasCall = false` (the fuel obligation) and `segProg_mzFragment = true` are proved in
`CircEGateBridge`.  The two facts below pin down that the object these obligations are about is a
real measured circuit and not an identity that everything is trivially true of. -/

/-- **The image is not an identity.**  It contains 7 measurement-uncomputed ANDs (`eSeg_numCCX`)
and 49 T (`eSeg_tcount`); a no-op would have 0 of each.  So the obligations above — layout, frame,
cost — are about a real 7-Toffoli, 7-measurement circuit, not about a silent `base I`. -/
theorem eSeg_is_not_trivial :
    FormalRV.Shor.GidneyTCount.EGate.numCCX eSeg ≠ 0 ∧ EGate.tcount eSeg ≠ 0 :=
  ⟨by rw [eSeg_numCCX]; decide, by rw [eSeg_tcount]; decide⟩

/-! ### The scope boundary, machine-checked

The rail carries the qubit register and nothing else.  This is the honest limit stated in the
header, and it is not a matter of taste: the classical register genuinely differs, so no rail over
the FULL `DState` could exist for this program. -/

/-- **The classical register is NOT carried, and could not be.**  `Circ.mz` writes the
pre-measurement value into the classical register while `EGate.mz` discards it, so a
`SimulatesVia id` over the full `DState` is refuted by a single measurement.  `CircEGateBridge.
denote_mz_dirties_classical` is that refutation; this restates it as the scope of the rail. -/
theorem classical_register_outside_rail :
    (Circ.denote [] [] (Circ.mz (.lit 1)) (fun _ => true, fun _ => false)).2 1 = true
      ∧ EGate.applyNat (toEGate [] [] (Circ.mz (.lit 1))) (fun _ => true) 1 = false :=
  ⟨denote_mz_dirties_classical, by decide⟩

/-! ## ★ COUNTS SURVIVE THE `eflat` QUOTIENT — the transport that reuses the repo's count proofs

`EGateFlatten.applyNat_eq_of_eflat_eq` transports the ACTION across equal atom lists.  The same
argument transports a COUNT, and that is what makes the repo's existing count theorems reusable on
the program: `MeasUncomputeAt.toffoli_unaryQROMAt` already proves `EGate.toffoli (unaryQROMAt …)
= 2^d - 1` at EVERY depth, so a program that lowers to `unaryQROMAt` inherits the count instead of
needing a fresh induction over `Circ.instantiate`.

`EGate.numCCX` is additive over `.seq` and zero on `.mz` (GidneyTCount.lean:105-108) — exactly the
structure `eflat` quotients — so the proof is the `applyNat` one with `eapply` replaced by a sum.
This mirrors that proof deliberately rather than inventing a second style. -/

/-- The AND-count of a single atom. -/
def atomCCX : (FormalRV.Framework.Gate ⊕ Nat) → Nat
  | Sum.inl g => FormalRV.Framework.Gate.numCCX g
  | Sum.inr _ => 0

/-- The AND-count of an atom list. -/
def ccxOf (l : List (FormalRV.Framework.Gate ⊕ Nat)) : Nat := (l.map atomCCX).sum

theorem ccxOf_append (l₁ l₂ : List (FormalRV.Framework.Gate ⊕ Nat)) :
    ccxOf (l₁ ++ l₂) = ccxOf l₁ + ccxOf l₂ := by
  simp [ccxOf, List.map_append, List.sum_append]

theorem numCCX_eq_ccxOf_gflat (g : FormalRV.Framework.Gate) :
    FormalRV.Framework.Gate.numCCX g
      = ccxOf ((FormalRV.Shor.ProgramAdapters.EGateFlatten.gflat g).map Sum.inl) := by
  induction g with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl
  | seq a b iha ihb =>
      show FormalRV.Framework.Gate.numCCX a + FormalRV.Framework.Gate.numCCX b = _
      rw [show FormalRV.Shor.ProgramAdapters.EGateFlatten.gflat (FormalRV.Framework.Gate.seq a b)
            = FormalRV.Shor.ProgramAdapters.EGateFlatten.gflat a
              ++ FormalRV.Shor.ProgramAdapters.EGateFlatten.gflat b from rfl,
          List.map_append, ccxOf_append, ← iha, ← ihb]

theorem numCCX_eq_ccxOf_eflat (e : EGate) :
    FormalRV.Shor.GidneyTCount.EGate.numCCX e
      = ccxOf (FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat e) := by
  induction e with
  | base g => exact numCCX_eq_ccxOf_gflat g
  | mz q => rfl
  | seq a b iha ihb =>
      show FormalRV.Shor.GidneyTCount.EGate.numCCX a
            + FormalRV.Shor.GidneyTCount.EGate.numCCX b = _
      rw [show FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat (EGate.seq a b)
            = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat a
              ++ FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat b from rfl,
          ccxOf_append, ← iha, ← ihb]

/-- **★★★ THE COUNT TRANSPORT.**  Equal atom lists ⟹ equal AND-count.  Paired with
`applyNat_eq_of_eflat_eq` (equal action), this makes one `decide` on a flattened list carry BOTH
the semantics and the resource claim. -/
theorem numCCX_eq_of_eflat_eq {g h : EGate}
    (hf : FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat g
        = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat h) :
    FormalRV.Shor.GidneyTCount.EGate.numCCX g = FormalRV.Shor.GidneyTCount.EGate.numCCX h := by
  rw [numCCX_eq_ccxOf_eflat g, numCCX_eq_ccxOf_eflat h, hf]

/-- …and the same for `EGate.toffoli`, via `toffoli_eq_numCCX`. -/
theorem toffoli_eq_of_eflat_eq {g h : EGate}
    (hf : FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat g
        = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat h) :
    EGate.toffoli g = EGate.toffoli h := by
  rw [FormalRV.Shor.GidneyTCount.EGate.toffoli_eq_numCCX,
      FormalRV.Shor.GidneyTCount.EGate.toffoli_eq_numCCX, numCCX_eq_of_eflat_eq hf]

end FormalRV.Shor.ProgramAdapters.CircEGateRail

-- Axiom-cleanliness gates.  These also gate `Contract.Transfer` §2b (`SimulatesVia.*`,
-- `sameAction_iff_simulatesVia_id`) and `Contract.Instances.EGateIR` TRANSITIVELY: the `Contract/`
-- layer may not import the verifier without breaking its own import invariant, so it is gated from
-- outside.  See `Contract/README.md`, "Why there is no `#verify_clean` inside this layer".
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.simulatesVia_toEGate
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.inState_proj
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.functionalCorrect_of_egate
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.restoresBorrowed_of_egate
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.resetSafe_of_egate
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.returnsZero_of_egate
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.numCCXAdditive
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.toffoliAdditive
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.gidneyTCountAdditive
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.layoutSafe_wellTyped_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.restoresBorrowed_frame_of_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.segProg_simulatesVia
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.eSeg_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.segProg_layoutSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.segProg_restoresBorrowed_frame
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.eSeg_tcount
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.eSeg_numCCX
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.eSeg_gidneyTCount
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.segProg_exactCost_tcount
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.segProg_exactCost_numCCX
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.segProg_exactCost_gidney
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.eSeg_is_not_trivial
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.classical_register_outside_rail
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.ccxOf_append
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.numCCX_eq_ccxOf_gflat
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.numCCX_eq_ccxOf_eflat
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.numCCX_eq_of_eflat_eq
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateRail.toffoli_eq_of_eflat_eq
