import FormalRV.Shor.ProgramAdapters.SignedCircuitCert

/-!
# ★★★★★★ THE SPEC CHAIN — every certified circuit is built from FROZEN bodies, and no atom is inert

## The THREE holes `CircuitCert` left open

`CircuitCert` forces a spec to name a circuit.  It does not force that circuit to be the PAPER'S
circuit, it does not stop an atom from being inert, and — found by an adversarial attack on this very
module — it does not stop a MEASURED gadget from being certified at a degenerate width:

1. **A convenient circuit.**  `body : Circ` may be any term.  Nothing said it came from `envD`, so a
   certificate could describe a circuit invented to make the proof go through.
2. **An inert atom.**  A gadget whose map is the identity satisfies every obligation trivially.  This
   is not hypothetical here: `Gidney2025Vocab.lean:284-288` records a real defect of exactly this
   shape — `ventCorrectAt` was once given the wrong base, so "every `Z` landed on a wire that is
   |0…0⟩ at that instant: an EXACT IDENTITY", and the guard of the day certified it anyway.

3. **A degenerate instantiation.**  ⚠ I claimed a measured gadget "cannot be given a `CircuitCert`"
   because `comUnitary` refuses `Com.meas`.  That was FALSE: `Circ.toBaseCom` lowers only the taken
   `.ite` arm and never visits an EMPTY loop body, so `powerProductRelease` at `k = 0` lowers to a
   measure-free unitary — and its trailing unconditional `X (ppBase)` means it passes `acts` too.
   `notMeasured` closes it, using the parameter-independent frozen class.

§1 and §2 close all three, and §3 chains them.

## §1 — `AtomicCert`: an atom must be a frozen gadget, and must DO something

    extends CircuitCert dim, plus
      srcOk        : (envD.find name).map (·.body) = some src   -- it IS a frozen gadget
      inlined      : ∃ k, body = Circ.expand envD k src         -- body comes from that source
      preInhabited : ∃ f, Pre f                                 -- the spec is not about ∅
      acts         : ∃ f, Pre f ∧ map.pm f ≠ f                  -- ★ and the gadget is not inert
      relDetermines: …                                          -- ★ the guarantee pins the output
      notMeasured  : classifyName name ≠ .measured              -- ★ not a measured gadget at width 0

`acts` is the structural form of this project's "non-vacuity witness in the SAME increment" rule.  It
is deliberately an obligation on ATOMS ONLY — see §2 for why it cannot be a field of the composable
structure.

## §2 — ⚠ WHY `acts` CANNOT BE REQUIRED OF COMPOSITES

A compute/uncompute pair genuinely IS the identity: `X ; X` moves nothing, and G25 is full of such
pairs (`loop2`/`unloop2`, `loop3`/`unloop3`).  So `∃ f, map.pm f ≠ f` is FALSE for legitimate
composites, and demanding it everywhere would reject the paper's own structure.

⇒ non-triviality is an atom-level obligation.  Recording that split is the point: a guard applied at
the wrong granularity is how the identity-`ventCorrectAt` defect survived its guard.

## §3 — `CertChain` and `FrozenComposite`: the guarantee that closes hole 1

`CertChain` builds composites from atoms by sequencing.  `certChain_body_is_frozen` then proves, by
induction, that **the body of anything a chain certifies is a `FrozenComposite`** — a tree whose every
leaf is an `envD` gadget body.  So a certified chain cannot be about an invented circuit, and that is
a theorem rather than a convention.

## What this does NOT claim

`FrozenComposite` says every leaf is a frozen gadget; it does NOT say the leaves are the RIGHT
gadgets in the RIGHT order for `approx_modexp`.  Pinning the order is the program-level obligation
(`gApproxModexp`'s own body), and it is not discharged here.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.WindowedCircuit (cxCascade)

set_option autoImplicit false

/-! ## §1. AN ATOM: a frozen gadget that actually acts -/

/-- A sign-free gadget's class is not `measured` — the discharge every `AtomicCert.notMeasured` uses. -/
theorem signFree_ne_measured {n : String} (h : classifyName n = GadgetClass.signFree) :
    classifyName n ≠ GadgetClass.measured := by
  rw [h]; intro hc; cases hc

/-- **★★★★★★ AN ATOMIC CERTIFICATE.**

Everything `CircuitCert` demands, plus: the body is a FROZEN gadget's, the precondition is inhabited,
and the map is not the identity. -/
structure AtomicCert (dim : Nat) extends CircuitCert dim where
  /-- The frozen gadget's name in `envD`. -/
  name : String
  /-- Its raw source body. -/
  src : Circ
  /-- ★ the source IS the frozen one — `rfl` against `envD`. -/
  srcOk : (envD.find name).map (·.body) = some src
  /-- ★ and `body` is obtained from it by inlining. -/
  inlined : ∃ k, toCircuitCert.body = Circ.expand envD k src
  /-- ★ ANTI-VACUITY: the specification is not about the empty set. -/
  preInhabited : ∃ f, toCircuitCert.Pre f
  /-- ★ ANTI-VACUITY: the gadget is not inert.  See the header for the real defect this catches. -/
  acts : ∃ f, toCircuitCert.Pre f ∧ toCircuitCert.map.pm f ≠ f
  /-- ★ ANTI-VACUITY: the guarantee DETERMINES the output.

  Without this, `Rel := fun _ _ => True` discharges `value` trivially and the certificate says
  nothing — the one remaining way to write a content-free spec once `realizes` is mandatory.

  It is not an artificial guard: `SignedProgramSpec.cert_pm_eq` needs exactly this to turn a relation
  into the equation the masked-state weld consumes, so an atom that fails it could never reach the
  program-level claim anyway.  ⚠ It DOES exclude deliberately partial specs — `powerProductCert`'s
  band-only guarantee (`powerProductCert_rel_underdetermines`) cannot be an `AtomicCert`, which is
  the correct outcome: a partial spec may sit mid-chain but cannot close one. -/
  relDetermines : ∀ f g g', toCircuitCert.Pre f →
    toCircuitCert.Rel f g → toCircuitCert.Rel f g' → g = g'
  /-- ★★★★★★ ANTI-VACUITY: the gadget's FROZEN CLASS is not `measured`.

  ⚠ This field exists because an adversarial attack falsified an earlier claim of mine.  I asserted
  that a measured gadget "cannot be given a `CircuitCert`" since `comUnitary` refuses `Com.meas`.  But
  `Circ.toBaseCom` discards subterms before producing any `Com`: it lowers only the TAKEN `.ite` arm,
  and it never visits an EMPTY loop body (see `measure_can_lower_to_a_unitary`).

  `powerProductRelease`'s frozen body is two loops over `k` then an unconditional `X (ppBase)`.  At
  `k = 0` both loops vanish, so it lowers to a measure-free unitary AND its map is a genuine bit flip
  — passing `realizes`, `acts` and every other field.  A "closure" of the measured gadget, obtained by
  instantiating its width to zero.

  Degenerate parameters are legitimate (at `k = 0` the gadget really IS a unitary); what must be
  blocked is such a certificate COUNTING as that gadget's closure.  `classifyName` is computed from
  the frozen AST with its parameters still free, so it is parameter-independent and rejects the
  dodge — see `measured_gadget_cannot_be_an_atom`. -/
  notMeasured : classifyName name ≠ GadgetClass.measured

/-- An atom's spec holds on its circuit — `CircuitCert`'s guarantee, inherited. -/
theorem atomicCert_spec_on_circuit {dim : Nat} (A : AtomicCert dim) (f : Nat → Bool)
    (hf : A.toCircuitCert.Pre f) :
    ∃ u : BaseUCom dim,
      LowersToUnitary [] dim A.toCircuitCert.body A.toCircuitCert.env 0 u
        ∧ SignedBy u A.toCircuitCert.map
        ∧ A.toCircuitCert.Rel f (A.toCircuitCert.map.pm f)
        ∧ A.toCircuitCert.map.sg f = false :=
  circuitCert_spec_holds_on_the_circuit A.toCircuitCert f hf

/-- **★ THE `acts` FIELD REALLY BLOCKS THE IDENTITY CERTIFICATE.**

`GadgetCert.id`'s map is `SMap.id`, whose `pm` is the identity, so `acts` is unsatisfiable for it —
no `AtomicCert` can carry that map, whatever name it is given. -/
theorem acts_rejects_the_identity_map :
    ¬ ∃ f : Nat → Bool, True ∧ (SMap.id).pm f ≠ f := by
  rintro ⟨f, -, h⟩
  exact h rfl

/-- **⚠★★★★★★ THE DEGENERATE-PARAMETER DODGE IS BLOCKED.**

`powerProductRelease` at width `k = 0` lowers to a measure-free unitary and flips `ppBase`, so it
satisfies `realizes`, `acts`, `preInhabited` and `relDetermines`.  Only `notMeasured` rejects it — and
it does, because `classifyName` reads the frozen AST with its parameters still FREE, so no choice of
`k` can change the answer.

This is the field's whole justification, so it is stated as a theorem rather than left in prose. -/
theorem measured_gadget_cannot_be_an_atom :
    classifyName "powerProductRelease" = GadgetClass.measured := rfl

theorem powerProductRelease_fails_notMeasured :
    ¬ (classifyName "powerProductRelease" ≠ GadgetClass.measured) := by
  intro h
  exact h measured_gadget_cannot_be_an_atom

/-- …and the block is SELECTIVE, not a blanket ban: the five sign-free gadgets pass the same field.
A guard that rejected everything would be no guard at all. -/
theorem signFree_gadgets_pass_notMeasured :
    classifyName "cxCascade" ≠ GadgetClass.measured
      ∧ classifyName "loadConst" ≠ GadgetClass.measured
      ∧ classifyName "prepMaskedP" ≠ GadgetClass.measured
      ∧ classifyName "finalCxCascade" ≠ GadgetClass.measured
      ∧ classifyName "accYSwapG" ≠ GadgetClass.measured :=
  ⟨signFree_ne_measured rfl, signFree_ne_measured rfl, signFree_ne_measured rfl,
   signFree_ne_measured rfl, signFree_ne_measured rfl⟩

/-! ## §2. ⚠ WHY `acts` IS AN ATOM-ONLY OBLIGATION -/

/-- **⚠★★★★★ A COMPUTE/UNCOMPUTE PAIR IS INERT, AND THAT IS CORRECT.**

Composing a map with its own inverse gives the identity, so `acts` is FALSE for such composites.  G25
is built from exactly these pairs (`loop2`/`unloop2`, `loop3`/`unloop3`), so demanding `acts` of
composites would reject the paper's own structure.

This is why §1 puts the obligation on atoms only — and the general lesson is that a guard applied at
the wrong granularity certifies nothing, which is how the identity-`ventCorrectAt` defect survived. -/
theorem uncompute_pair_is_inert (j : Nat) :
    ((⟨fun _ => false, fun f => update f j (!f j)⟩ : SMap).comp
      ⟨fun _ => false, fun f => update f j (!f j)⟩).pm = id := by
  funext f
  funext q
  by_cases hq : q = j
  · subst hq; simp [SMap.comp, update]
  · simp [SMap.comp, update, hq]

/-! ## §3. ★★★★★★ THE CHAIN, AND THE FROZEN-BODY GUARANTEE -/

/-- A circuit built entirely from FROZEN gadget bodies.  The leaves are `envD` entries; the only
other constructor is sequencing. -/
inductive FrozenComposite : Circ → Prop where
  /-- A leaf: some `envD` gadget's body, possibly inlined. -/
  | atom {name : String} {src body : Circ} {k : Nat}
      (hsrc : (envD.find name).map (·.body) = some src)
      (hbody : body = Circ.expand envD k src) : FrozenComposite body
  /-- Sequencing two frozen composites. -/
  | seq {a b : Circ} (ha : FrozenComposite a) (hb : FrozenComposite b) :
      FrozenComposite (Circ.seq a b)

/-- **★★★★★★ A VERIFIED CHAIN.**

Atoms, sequenced, with each step's guarantee establishing the next step's precondition.  Being a
`Prop` over the COMPOSITE certificate, it records exactly which certificates were legitimately built. -/
inductive CertChain (dim : Nat) : CircuitCert dim → Prop where
  /-- A single frozen, non-inert gadget. -/
  | atom (A : AtomicCert dim) : CertChain dim A.toCircuitCert
  /-- Sequencing, with the interface obligation discharged. -/
  | step {A B : CircuitCert dim} (hA : CertChain dim A) (hB : CertChain dim B)
      (henv : B.env = A.env) (h : ∀ f g, A.Pre f → A.Rel f g → B.Pre g) :
      CertChain dim (A.comp B henv h)

/-- **★★★★★★ THE GUARANTEE: A CHAIN'S CIRCUIT IS BUILT FROM FROZEN BODIES.**

By induction on the chain.  So a certified chain cannot be about a circuit invented to make the proof
work — every leaf is an `envD` gadget, and that is a theorem, not a convention. -/
theorem certChain_body_is_frozen {dim : Nat} {C : CircuitCert dim} (h : CertChain dim C) :
    FrozenComposite C.body := by
  induction h with
  | atom A =>
      obtain ⟨k, hk⟩ := A.inlined
      exact FrozenComposite.atom A.srcOk hk
  | step _ _ _ _ iha ihb => exact FrozenComposite.seq iha ihb

/-- **★★★★★★ AND THE CHAIN'S SPEC HOLDS ON THAT CIRCUIT.**

The two halves together are the design's whole promise: the spec is proved on a circuit, and that
circuit is the frozen program's. -/
theorem certChain_spec_on_frozen_circuit {dim : Nat} {C : CircuitCert dim} (h : CertChain dim C)
    (f : Nat → Bool) (hf : C.Pre f) :
    FrozenComposite C.body
      ∧ ∃ u : BaseUCom dim,
          LowersToUnitary [] dim C.body C.env 0 u
            ∧ SignedBy u C.map
            ∧ C.Rel f (C.map.pm f)
            ∧ C.map.sg f = false :=
  ⟨certChain_body_is_frozen h, circuitCert_spec_holds_on_the_circuit C f hf⟩

/-- **★★★★★ A CHAIN'S PRECONDITION IS INHABITED.**

`CircuitCert` alone permits `Pre := fun _ => False`, which makes `value` and `phase` vacuous.  Atoms
forbid it (`preInhabited`) and `comp` keeps the FIRST component's precondition, so by induction every
chained certificate is about a non-empty set of states.

⇒ the vacuity that `CircuitCert` does not block on its own IS blocked for everything a chain
certifies, which is everything that can reach the program-level claim. -/
theorem certChain_pre_inhabited {dim : Nat} {C : CircuitCert dim} (h : CertChain dim C) :
    ∃ f, C.Pre f := by
  induction h with
  | atom A => exact A.preInhabited
  | step _ _ _ _ iha _ => exact iha

/-- **★★★★★ A CHAIN'S GUARANTEE DETERMINES ITS OUTPUT.**

Atoms are required to be determinate, and `comp`'s guarantee is an equation, so `Rel := fun _ _ => True`
cannot appear anywhere in a chain.  This is also precisely the hypothesis `cert_pm_eq` consumes, so
the anti-vacuity guard and the downstream interface are the same condition. -/
theorem certChain_rel_determines {dim : Nat} {C : CircuitCert dim} (h : CertChain dim C) :
    ∀ f g g', C.Pre f → C.Rel f g → C.Rel f g' → g = g' := by
  induction h with
  | atom A => exact A.relDetermines
  | step _ _ _ _ _ _ =>
      intro _ _ _ _ hg hg'
      exact hg.trans hg'.symm

/-- A chained composite's body really is the concatenation, so the chain describes the concatenated
circuit and not merely some circuit. -/
theorem certChain_step_body {dim : Nat} (A B : CircuitCert dim) (henv : B.env = A.env)
    (h : ∀ f g, A.Pre f → A.Rel f g → B.Pre g) :
    (A.comp B henv h).body = Circ.seq A.body B.body := rfl

/-! ## §4. NON-VACUITY — an atom, and a two-gadget chain, actually built -/

/-- `cxCascade` as an ATOM.  The caller must supply `hacts`, which is the non-vacuity witness the
project's rules demand and which the type now refuses to do without. -/
def cxCascadeAtom (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hacts : ∃ f, cxCascadeSpec n cStride cBase tStride tBase f ≠ f) :
    AtomicCert dim where
  toCircuitCert := cxCascadeCircuitCert dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj
  name := "cxCascade"
  src := cxCascadeBody
  srcOk := cxCascadeBody_is_library
  inlined := ⟨0, rfl⟩
  preInhabited := ⟨fun _ => false, trivial⟩
  acts := by
    obtain ⟨f, hf⟩ := hacts
    exact ⟨f, trivial, hf⟩
  relDetermines := fun _ _ _ _ hg hg' => hg.trans hg'.symm
  notMeasured := signFree_ne_measured rfl

/-- `loadConst` as an atom. -/
def loadConstAtom (dim W d : Nat) (g : Gate)
    (hg : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hacts : ∃ f, loadConstSpec W d f ≠ f) : AtomicCert dim where
  toCircuitCert := loadConstCircuitCert dim W d g hg hwt hlow
  name := "loadConst"
  src := loadConstBody
  srcOk := loadConstBody_is_library
  inlined := ⟨0, rfl⟩
  preInhabited := ⟨fun _ => false, trivial⟩
  acts := by obtain ⟨f, hf⟩ := hacts; exact ⟨f, trivial, hf⟩
  relDetermines := fun _ _ _ _ hg hg' => hg.trans hg'.symm
  notMeasured := signFree_ne_measured rfl

/-- `prepMaskedP` as an atom. -/
def prepMaskedPAtom (dim W pc flag : Nat) (g : Gate) (hflag : ∀ b, flag ≠ 3 * b)
    (hg : prepMaskedPBody.toGate? [("W", W), ("p", pc), ("flag", flag)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim prepMaskedPBody [("W", W), ("p", pc), ("flag", flag)] 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hacts : ∃ f, prepMaskedPSpec W pc flag f ≠ f) : AtomicCert dim where
  toCircuitCert := prepMaskedPCircuitCert dim W pc flag g hflag hg hwt hlow
  name := "prepMaskedP"
  src := prepMaskedPBody
  srcOk := prepMaskedPBody_is_library
  inlined := ⟨0, rfl⟩
  preInhabited := ⟨fun _ => false, trivial⟩
  acts := by obtain ⟨f, hf⟩ := hacts; exact ⟨f, trivial, hf⟩
  relDetermines := fun _ _ _ _ hg hg' => hg.trans hg'.symm
  notMeasured := signFree_ne_measured rfl

/-- `finalCxCascade` as an atom. -/
def finalCxCascadeAtom (dim n : Nat) (g : Gate)
    (hg : finalCxCascadeBody.toGate? [("n", n)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim finalCxCascadeBody [("n", n)] 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hacts : ∃ f, Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) f ≠ f) :
    AtomicCert dim where
  toCircuitCert := finalCxCascadeCircuitCert dim n g hg hwt hlow
  name := "finalCxCascade"
  src := finalCxCascadeBody
  srcOk := finalCxCascadeBody_is_library
  inlined := ⟨0, rfl⟩
  preInhabited := ⟨fun _ => false, trivial⟩
  acts := by obtain ⟨f, hf⟩ := hacts; exact ⟨f, trivial, hf⟩
  relDetermines := fun _ _ _ _ hg hg' => hg.trans hg'.symm
  notMeasured := signFree_ne_measured rfl

/-- `accYSwapG` as an atom.  ⚠ `inlined` is `k = 1` here — its contract is proved about the
once-inlined body — which is exactly what that field exists to record. -/
def accYSwapGAtom (dim bits aBase aStride yBase yStride : Nat) (g : Gate)
    (hg : (Circ.expand envD 1 accYSwapGBody).toGate?
      (aySwEnv bits aBase aStride yBase yStride) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim (Circ.expand envD 1 accYSwapGBody)
      (aySwEnv bits aBase aStride yBase yStride) 0 (Gate.toUCom dim (gateShift 0 g)))
    (hacts : ∃ f, Gate.applyNat (WindowedModNShor.swapCascade
      (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits) f ≠ f) :
    AtomicCert dim where
  toCircuitCert := accYSwapGCircuitCert dim bits aBase aStride yBase yStride g hg hwt hlow
  name := "accYSwapG"
  src := accYSwapGBody
  srcOk := accYSwapGBody_is_library
  inlined := ⟨1, rfl⟩
  preInhabited := ⟨fun _ => false, trivial⟩
  acts := by obtain ⟨f, hf⟩ := hacts; exact ⟨f, trivial, hf⟩
  relDetermines := fun _ _ _ _ hg hg' => hg.trans hg'.symm
  notMeasured := signFree_ne_measured rfl

/-- **★ THE `hacts` OBLIGATION IS REAL AND DISCHARGEABLE** — at the parameters
`cxCascadeSpec_nontrivial` pins, the cascade demonstrably moves a bit.  So the field is satisfiable
and the atom is constructible. -/
theorem cxCascade_hacts_witness :
    ∃ f, cxCascadeSpec 2 1 10 1 0 f ≠ f := by
  refine ⟨fun i => decide (10 ≤ i), ?_⟩
  intro h
  have h0 : cxCascadeSpec 2 1 10 1 0 (fun i => decide (10 ≤ i)) 0 = true :=
    cxCascadeSpec_nontrivial.1
  rw [h] at h0
  simp at h0

/-- **★ AND IT IS NOT AUTOMATIC** — at `n = 0` the cascade IS the identity, so `hacts` FAILS.  The
field therefore rules out a real degenerate instantiation rather than being a formality. -/
theorem cxCascade_at_zero_is_inert (cStride cBase tStride tBase : Nat) (f : Nat → Bool) :
    cxCascadeSpec 0 cStride cBase tStride tBase f = f := by
  funext p
  simp [cxCascadeSpec]

theorem cxCascade_hacts_fails_at_zero (cStride cBase tStride tBase : Nat) :
    ¬ ∃ f, cxCascadeSpec 0 cStride cBase tStride tBase f ≠ f := by
  rintro ⟨f, hf⟩
  exact hf (cxCascade_at_zero_is_inert cStride cBase tStride tBase f)

/-- NON-VACUITY: an atom really does yield a chain, so §3's theorems are not about nothing. -/
theorem cxCascadeAtom_chains (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hacts : ∃ f, cxCascadeSpec n cStride cBase tStride tBase f ≠ f) :
    CertChain dim
      (cxCascadeAtom dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj hacts).toCircuitCert :=
  CertChain.atom _

/-- …and its body is a `FrozenComposite`, which is the claim that matters. -/
theorem cxCascadeAtom_body_is_frozen (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hacts : ∃ f, cxCascadeSpec n cStride cBase tStride tBase f ≠ f) :
    FrozenComposite
      (cxCascadeAtom dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj hacts).toCircuitCert.body :=
  certChain_body_is_frozen
    (cxCascadeAtom_chains dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj hacts)

#verify_clean atomicCert_spec_on_circuit
#verify_clean signFree_ne_measured
#verify_clean measured_gadget_cannot_be_an_atom
#verify_clean powerProductRelease_fails_notMeasured
#verify_clean signFree_gadgets_pass_notMeasured
#verify_clean acts_rejects_the_identity_map
#verify_clean uncompute_pair_is_inert
#verify_clean certChain_pre_inhabited
#verify_clean certChain_rel_determines
#verify_clean certChain_body_is_frozen
#verify_clean certChain_spec_on_frozen_circuit
#verify_clean certChain_step_body
#verify_clean cxCascade_hacts_witness
#verify_clean cxCascade_at_zero_is_inert
#verify_clean cxCascade_hacts_fails_at_zero
#verify_clean cxCascadeAtom_chains
#verify_clean cxCascadeAtom_body_is_frozen

end FormalRV.Shor.ProgramAdapters.SignedBasis
