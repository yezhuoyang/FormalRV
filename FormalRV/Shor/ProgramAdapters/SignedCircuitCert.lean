import FormalRV.Shor.ProgramAdapters.SignedRegistryLink

/-!
# ★★★★★★ THE ENFORCING ABSTRACTION — a spec that CANNOT be stated without its circuit

## The problem this exists to make impossible

Every vacuity this development has hit shares one shape: a specification drifting free of the circuit
it is supposed to describe.

* `GadgetCert` (`SignedGadgetCert.lean`) has fields `map/Pre/Rel/value/phase` and **no circuit at
  all**, so a certificate can be written about any `SMap` whatsoever.
* `ClosedGadget` bolted a `name` on but never related `cert` to it — `SignedRegistryLink.theRegistryCheat`
  compiles the identity map registered as `cxCascade`.
* `PairedObligation` names a gadget in one conjunct and constrains `(P, j, φ)` in another, with
  nothing joining them.
* `straightLine_preparesMaskedState` took a `Circ` and two hypotheses about it and used none of them.

Each was repaired individually.  That is not enough: the next abstraction written in this style will
have the same hole.  **The fix has to be structural — the circuit must be a FIELD, so that a
certificate without one does not typecheck.**

## The design

    structure CircuitCert (dim) where
      env      : VarEnv
      body     : Circ                              -- ★ the circuit is a FIELD
      map      : SMap
      Pre, Rel : …                                 -- the spec
      realizes : RealizedBy dim env body map       -- ★ MANDATORY, and mentions `body`
      value    : ∀ f, Pre f → Rel f (map.pm f)
      phase    : ∀ f, Pre f → map.sg f = false

There is no constructor that omits `realizes`, and `realizes`'s type mentions `body`.  So:

* you cannot state a spec without naming a circuit;
* you cannot name a circuit and then prove something about a different map;
* and `circuitCert_spec_holds_on_the_circuit` (§4) extracts, from ANY `CircuitCert`, the statement
  that the spec holds AND the map is that circuit's action — in one theorem.

## Why `RealizedBy` is an INDUCTIVE, not a `def`

An inductive `Prop` can only be inhabited through its constructors.  Each constructor here is a
proved circuit fact:

* `unitary` — from `LowersToUnitary`, i.e. the body really lowers to that unitary;
* `seq`     — from `toBaseCom_seq` + `signedBy_seq`, proved in §1.

So there is no back door.  Admitting a new KIND of gadget means adding a constructor — a visible,
reviewable edit to a four-line inductive — rather than quietly passing a `Prop` that happens to hold.

## ⚠⚠ WHAT THIS EXCLUDES — CORRECTED, because the first version of this paragraph was FALSE

An earlier draft said: "`SignedGadget` requires a lowering to a UNITARY (`comUnitary` returns `none`
on `Com.meas`), so **a body containing `measure` cannot be realized here** — and therefore the 29
measured gadgets, INCLUDING the `powerProductRelease` cell, cannot be given a `CircuitCert` today."

**The emphasised clause is false, and the concrete consequence is false at the very gadget it names.**
`comUnitary` does refuse `Com.meas`, but `Circ.toBaseCom` does not EMIT a `Com.meas` for every `Circ`
that CONTAINS `measure` — two arms discard subterms before any `Com` is produced:

* `.ite` lowers only the TAKEN arm (`GateLangLower.lean:120-121`), so a `measure` in the untaken arm
  vanishes;
* all three loop arms fold over `List.range (hi-lo)` seeded at `some Com.cskip`
  (`GateLangLower.lean:126-147`), so an EMPTY range never lowers the body at all.

`measure_can_lower_to_a_unitary` (§5) pins the second as a `rfl` counterexample, kept in the build.

⇒ the true invariant is about the LOWERING, not the syntax: *a body whose lowering contains
`Com.meas` cannot be realized*.  And the consequence genuinely fails — `powerProductRelease`'s frozen
body is two loops over `k` followed by an unconditional `X (ppBase)`, so at `k = 0` it lowers to a
measure-free unitary, and its map is a real bit flip, so even `AtomicCert.acts` is satisfied.

## The repair, and where it lives

Degenerate parameters are a legitimate instantiation — at `k = 0` the gadget really IS a unitary — so
the fix is not to forbid them but to stop such a certificate COUNTING as the measured gadget's
closure.  `AtomicCert.notMeasured` (`SignedSpecChain`) does exactly that: it requires the gadget's
FROZEN CLASS, computed parameter-independently from the AST, not to be `measured`.

⇒ the honest ledger is: 5 gadgets have a circuit-linked certificate; the measured ones have specs
awaiting a `releaseBranch` constructor, which needs the `BranchAction` rail
(`SignedBranch`/`SignedRelease`, where `branchAction_release` already exists) lifted to `RealizedBy`.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.WindowedCircuit (cxCascade)

set_option autoImplicit false

/-! ## §1. THE COMPOSITION KEYSTONE — already proved, REUSED

⚠ `signedGadget_seq` (`SignedGadgetContract.lean:79`) already establishes that bodies concatenate
while maps compose.  I started to rebuild it here and the duplicate-declaration error caught it; it is
reused instead.  It is the load-bearing lemma for §2's `seq` constructor — without it a
circuit-carrying certificate could not be composed, and the design would collapse back to per-gadget
statements with no way to build a program. -/

/-! ## §2. THE LINK, AS AN INDUCTIVE — no back door -/

/-- **★★★★★★ THE ONLY WAYS A MAP MAY BE JUSTIFIED AGAINST A CIRCUIT.**

Inhabiting this `Prop` requires a constructor, and every constructor mentions the body.  Adding a new
kind of gadget is a visible edit here, not a silent hypothesis elsewhere. -/
inductive RealizedBy (dim : Nat) (env : VarEnv) : Circ → SMap → Prop where
  /-- The body lowers to a unitary whose signed basis action is `m`. -/
  | unitary {body : Circ} {m : SMap} (h : SignedGadget dim [] env 0 body m) :
      RealizedBy dim env body m
  /-- Sequencing: the CIRCUITS concatenate and the maps compose. -/
  | seq {a b : Circ} {ma mb : SMap} (ha : RealizedBy dim env a ma) (hb : RealizedBy dim env b mb) :
      RealizedBy dim env (Circ.seq a b) (ma.comp mb)

/-- Both constructors really do produce a `SignedGadget`, so `RealizedBy` is not weaker than the
contract it is built from — it is exactly that contract, closed under sequencing. -/
theorem realizedBy_signedGadget {dim : Nat} {env : VarEnv} {body : Circ} {m : SMap}
    (h : RealizedBy dim env body m) : SignedGadget dim [] env 0 body m := by
  induction h with
  | unitary h => exact h
  | seq _ _ iha ihb => exact signedGadget_seq iha ihb

/-! ## §3. ★★★★★★ THE CERTIFICATE — the circuit is a FIELD -/

/-- **★★★★★★ A SPECIFICATION THAT CANNOT BE STATED WITHOUT ITS CIRCUIT.**

Compare `GadgetCert`, which has the same spec fields and NO circuit: that is the abstraction every
vacuity in this development slipped through.  Here `body` is a field and `realizes` mentions it, so
the spec and the circuit cannot come apart. -/
structure CircuitCert (dim : Nat) where
  /-- The parameter environment. -/
  env : VarEnv
  /-- ★ THE CIRCUIT.  A field, not an afterthought. -/
  body : Circ
  /-- The signed map. -/
  map : SMap
  /-- The precondition. -/
  Pre : (Nat → Bool) → Prop
  /-- The guarantee. -/
  Rel : (Nat → Bool) → (Nat → Bool) → Prop
  /-- ★★★★★★ MANDATORY: the map IS this body's action.  No constructor omits it. -/
  realizes : RealizedBy dim env body map
  /-- The value obligation. -/
  value : ∀ f, Pre f → Rel f (map.pm f)
  /-- The phase obligation — `hclean`. -/
  phase : ∀ f, Pre f → map.sg f = false

/-- Forgetting the circuit is allowed (old consumers still work); manufacturing one is not. -/
def CircuitCert.toGadgetCert {dim : Nat} (C : CircuitCert dim) : GadgetCert where
  map := C.map
  Pre := C.Pre
  Rel := C.Rel
  value := C.value
  phase := C.phase

/-- **★★★★★ COMPOSITION PRESERVES THE CIRCUIT LINK.**

The composite's body is the CONCATENATION of the two bodies, so a chain of certificates describes a
chain of circuits — the property the whole design exists to guarantee. -/
def CircuitCert.comp {dim : Nat} (A B : CircuitCert dim) (henv : B.env = A.env)
    (h : ∀ f g, A.Pre f → A.Rel f g → B.Pre g) : CircuitCert dim where
  env := A.env
  body := Circ.seq A.body B.body
  map := A.map.comp B.map
  Pre := A.Pre
  Rel := fun f g => g = B.map.pm (A.map.pm f)
  realizes := RealizedBy.seq A.realizes (henv ▸ B.realizes)
  value := fun _ _ => rfl
  phase := fun f hf => by
    show Bool.xor (A.map.sg f) (B.map.sg (A.map.pm f)) = false
    rw [A.phase f hf, B.phase _ (h f (A.map.pm f) hf (A.value f hf))]
    rfl

/-- The composite's body really is the concatenation — stated so the claim is checkable. -/
theorem circuitCert_comp_body {dim : Nat} (A B : CircuitCert dim) (henv : B.env = A.env)
    (h : ∀ f g, A.Pre f → A.Rel f g → B.Pre g) :
    (A.comp B henv h).body = Circ.seq A.body B.body := rfl

/-! ## §4. ★★★★★★ THE ENFORCEMENT, AS A THEOREM -/

/-- **★★★★★★ EVERY CERTIFICATE'S SPEC HOLDS *ON ITS CIRCUIT*.**

From an ARBITRARY `CircuitCert` — no extra hypothesis — this produces, in one statement: the body
lowers to a unitary, that unitary's signed action IS the certificate's map, the guarantee holds at
the map's output, and the phase vanishes.

This is the theorem that could not be stated for `GadgetCert`, because `GadgetCert` has no circuit to
name.  It is the formal content of "the spec is proved on the real circuit". -/
theorem circuitCert_spec_holds_on_the_circuit {dim : Nat} (C : CircuitCert dim) (f : Nat → Bool)
    (hf : C.Pre f) :
    ∃ u : BaseUCom dim,
      LowersToUnitary [] dim C.body C.env 0 u
        ∧ SignedBy u C.map
        ∧ C.Rel f (C.map.pm f)
        ∧ C.map.sg f = false := by
  obtain ⟨u, hlow, hsb⟩ := realizedBy_signedGadget C.realizes
  exact ⟨u, hlow, hsb, C.value f hf, C.phase f hf⟩

/-- …and the circuit named is not decoration: the unitary produced is a lowering of `C.body`
specifically, so replacing the body invalidates the certificate. -/
theorem circuitCert_body_is_load_bearing {dim : Nat} (C : CircuitCert dim) :
    ∃ u : BaseUCom dim, (C.body.toBaseCom [] dim C.env 0).bind comUnitary = some u := by
  obtain ⟨u, hlow, _⟩ := realizedBy_signedGadget C.realizes
  exact ⟨u, hlow⟩

/-! ## §5. THE FIVE SIGN-FREE GADGETS, AS CIRCUIT-LINKED CERTIFICATES -/

def cxCascadeCircuitCert (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k) :
    CircuitCert dim where
  env := cxEnv n cStride cBase tStride tBase
  body := cxCascadeBody
  map := (cxCascadeCert n cStride cBase tStride tBase).map
  Pre := fun _ => True
  Rel := fun f g => g = cxCascadeSpec n cStride cBase tStride tBase f
  realizes := RealizedBy.unitary
    (cxCascade_signed_contract dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

def loadConstCircuitCert (dim W d : Nat) (g : Gate)
    (hg : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    CircuitCert dim where
  env := [("W", W), ("d", d)]
  body := loadConstBody
  map := (loadConstCert W d).map
  Pre := fun _ => True
  Rel := fun f g => g = loadConstSpec W d f
  realizes := RealizedBy.unitary (loadConst_signed_contract dim W d g hg hwt hlow)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

def prepMaskedPCircuitCert (dim W pc flag : Nat) (g : Gate) (hflag : ∀ b, flag ≠ 3 * b)
    (hg : prepMaskedPBody.toGate? [("W", W), ("p", pc), ("flag", flag)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim prepMaskedPBody [("W", W), ("p", pc), ("flag", flag)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    CircuitCert dim where
  env := [("W", W), ("p", pc), ("flag", flag)]
  body := prepMaskedPBody
  map := (prepMaskedPCert W pc flag).map
  Pre := fun _ => True
  Rel := fun f g => g = prepMaskedPSpec W pc flag f
  realizes := RealizedBy.unitary (prepMaskedP_signed_contract dim W pc flag g hflag hg hwt hlow)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

def finalCxCascadeCircuitCert (dim n : Nat) (g : Gate)
    (hg : finalCxCascadeBody.toGate? [("n", n)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim finalCxCascadeBody [("n", n)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    CircuitCert dim where
  env := [("n", n)]
  body := finalCxCascadeBody
  map := (finalCxCascadeCert n).map
  Pre := fun _ => True
  Rel := fun f g => g = Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) f
  realizes := RealizedBy.unitary (finalCxCascade_signed_contract dim n g hg hwt hlow)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

def accYSwapGCircuitCert (dim bits aBase aStride yBase yStride : Nat) (g : Gate)
    (hg : (Circ.expand envD 1 accYSwapGBody).toGate?
      (aySwEnv bits aBase aStride yBase yStride) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim (Circ.expand envD 1 accYSwapGBody)
      (aySwEnv bits aBase aStride yBase yStride) 0 (Gate.toUCom dim (gateShift 0 g))) :
    CircuitCert dim where
  env := aySwEnv bits aBase aStride yBase yStride
  body := Circ.expand envD 1 accYSwapGBody
  map := (accYSwapGCert bits aBase aStride yBase yStride).map
  Pre := fun _ => True
  Rel := fun f g => g = Gate.applyNat (WindowedModNShor.swapCascade
    (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits) f
  realizes := RealizedBy.unitary
    (accYSwapG_signed_contract dim bits aBase aStride yBase yStride g hg hwt hlow)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-! ## §6. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- NON-VACUITY: a `CircuitCert` is producible, and its spec really is checkable on its circuit. -/
theorem cxCascadeCircuitCert_spec_on_circuit (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (f : Nat → Bool) :
    ∃ u : BaseUCom dim,
      LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0 u
        ∧ SignedBy u (cxCascadeCert n cStride cBase tStride tBase).map
        ∧ (cxCascadeCircuitCert dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj).Rel f
            (cxCascadeSpec n cStride cBase tStride tBase f)
        ∧ (cxCascadeCert n cStride cBase tStride tBase).map.sg f = false :=
  circuitCert_spec_holds_on_the_circuit
    (cxCascadeCircuitCert dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj) f trivial

/-- **★★★★★ THE CHEAT THAT `GadgetCert` ADMITS IS NOT EVEN STATABLE HERE.**

`SignedRegistryLink.theRegistryCheat` builds the identity certificate under the name `cxCascade`.
The analogous `CircuitCert` cannot be written at all: `realizes` would have to be
`RealizedBy dim env cxCascadeBody SMap.id`, whose only constructors demand a lowering of
`cxCascadeBody` whose signed action is the identity.

What IS provable, and is the attributable control, is that the two maps disagree — so the obligation
a cheater faces is a different proposition from the one the repo proves. -/
theorem circuitCert_cheat_would_need_a_false_map :
    (SMap.id).pm (fun i => decide (10 ≤ i)) 0
      ≠ (cxCascadeCert 2 1 10 1 0).map.pm (fun i => decide (10 ≤ i)) 0 := by
  rw [show (cxCascadeCert 2 1 10 1 0).map.pm (fun i => decide (10 ≤ i)) 0 = true from
        cxCascadeSpec_nontrivial.1]
  simp [SMap.id]

/-- **★ THE `realizes` FIELD IS LOAD-BEARING** — dropping it gives back exactly `GadgetCert`, which
`toGadgetCert` witnesses.  The forgetful direction exists; the reverse cannot, because a `GadgetCert`
carries no body to realize.  Stated as the round-trip that DOES hold, so the asymmetry is visible. -/
theorem toGadgetCert_forgets_the_circuit {dim : Nat} (C : CircuitCert dim) :
    C.toGadgetCert.map = C.map ∧ C.toGadgetCert.Pre = C.Pre ∧ C.toGadgetCert.Rel = C.Rel :=
  ⟨rfl, rfl, rfl⟩

/-! ## §5. ⚠★★★★★★ THE COUNTEREXAMPLE TO THE ORIGINAL EXCLUSION CLAIM, KEPT IN THE BUILD -/

/-- **⚠★★★★★★ A BODY CONTAINING `measure` CAN LOWER TO A UNITARY.**

An empty loop never lowers its body (`GateLangLower.lean:126-147`: the fold over
`List.range (hi-lo)` is seeded at `some Com.cskip`), so this circuit — which syntactically contains
`Circ.mz`, i.e. a `measure` — lowers to `Com.cskip` and is therefore realizable.

This refutes the syntactic reading of the exclusion claim, and it is compiled rather than described
so the claim cannot quietly return.  `.ite` gives a second, non-inert instance: the untaken arm is
discarded (`GateLangLower.lean:120-121`). -/
theorem measure_can_lower_to_a_unitary (dim : Nat) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 0) (Circ.mz (.lit 0))).toBaseCom [] dim env 0
      = some Com.cskip := rfl

/-- …so it lowers to a UNITARY, which is the part that matters: `RealizedBy.unitary` is available for
a body that contains a measurement. -/
theorem measure_can_lower_to_a_unitary_com (dim : Nat) (env : VarEnv) :
    ((Circ.forRange "i" (.lit 0) (.lit 0) (Circ.mz (.lit 0))).toBaseCom [] dim env 0).bind comUnitary
      = some BaseUCom.SKIP := rfl

/-- **★ THE TRUE INVARIANT** — stated about the LOWERING, where it actually holds.  `comUnitary`
refuses a measurement, so anything realizable lowers to a measure-free `BaseCom`. -/
theorem realized_lowering_rejects_meas {dim : Nat} (a : Nat) (c₁ c₂ : BaseCom dim) :
    comUnitary (Com.meas a c₁ c₂) = none := rfl

#verify_clean measure_can_lower_to_a_unitary
#verify_clean measure_can_lower_to_a_unitary_com
#verify_clean realized_lowering_rejects_meas
#verify_clean realizedBy_signedGadget
#verify_clean circuitCert_comp_body
#verify_clean circuitCert_spec_holds_on_the_circuit
#verify_clean circuitCert_body_is_load_bearing
#verify_clean cxCascadeCircuitCert_spec_on_circuit
#verify_clean circuitCert_cheat_would_need_a_false_map
#verify_clean toGadgetCert_forgets_the_circuit

end FormalRV.Shor.ProgramAdapters.SignedBasis
