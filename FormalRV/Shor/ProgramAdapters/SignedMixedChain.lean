import FormalRV.Shor.ProgramAdapters.SignedMeasuredGadget

/-!
# ★★★★★★ THE MIXED CHAIN — a unitary gadget and a MEASURED gadget, in one certificate

## What this completes

`cxThenLoadConst` composed two UNITARY gadgets.  `mxDescending_realized` realized a MEASURED one.  The
two could not meet, for the reason `SignedChainEnv` records: each lived at its own parameter
environment.  §1 transfers the measured rail to the empty environment by the same route
`SignedCallSite` used for the unitary rail, and §3 then composes across the two kinds.

`cxThenMx` is the result: ONE certificate whose body is a unitary gadget followed by a measured one,
whose operator is derived from that concatenated body's own lowering, and whose spec is proved on it.
That is the shape `approx_modexp` is made of.

## §2 — the frozen guarantee, restated for call sites

`FrozenComposite` (`SignedSpecChain`) has leaves `body = Circ.expand envD k src` with `src` the RAW
frozen body — which the parameter-free bodies are not.  `UFrozen` fixes the leaf to the EXPANDED CALL
SITE instead, which is both the object the program contains and the object that composes.
`uChain_body_is_frozen` then proves, by induction, that every leaf of a chained certificate is an
expansion of a call to a named `envD` gadget.

## ⚠ THE ALL-`+` RESTRICTION, CARRIED HONESTLY

`mxDescendingUCert` certifies `mxDescending` on the branch where EVERY outcome was `+`.  That is one
branch of `2^W`, and `SignedReleaseLoop`'s own header warns against quoting it as the general case:
"the outcomes are random, and the paper's whole optimization #4 exists to handle `bs k = true`."

It is not a cheat — it is the only branch on which a correction-free sweep is phase-clean, and
`mxDescending` contains no correction (`releaseOnly`, 1 of 18).  The other `2^W − 1` branches need the
caller's vent.  §4 states both halves as theorems so the restriction travels with the result.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.Gidney2025.Release
open FormalRV.Shor.ProgramAdapters.CircBaseComCongr
open FormalRV.Shor.ProgramAdapters.CircLitSub

set_option autoImplicit false

/-! ## §1. THE MEASURED RAIL TRANSFERS TO THE EMPTY ENVIRONMENT -/

/-- **★★★★★ THE MEASURED COUNTERPART OF `signedGadget_substE_lit`.**

Same route: `toBaseCom_substE_litSub` at `env = []`, where `β ++ [] = β`.  The branch operator and the
action are untouched — substitution changes the syntax, not the lowering's semantics.

⚠ Unlike `toBaseCom_substE`, the litSub form needs NO capture side condition, because literals have no
free variables to capture. -/
theorem realizedBranch_substE_lit {dim : Nat} (c : Circ) (β : List (String × Nat))
    (A : Square dim) (s : ℂ) (m : SMap) (h : RealizedBranch dim β c A s m) :
    RealizedBranch dim [] (c.substE (litSub β)) A s m := by
  obtain ⟨⟨C, hC, hop⟩, hba⟩ := h
  refine ⟨⟨C, ?_, hop⟩, hba⟩
  rw [toBaseCom_substE_litSub [] c β [] 0]
  simpa using hC

/-- The unitary transfer, restated on the branch rail so both kinds land at `env = []` the same way. -/
theorem realizedBranch_substE_lit_of_signed {dim : Nat} (hd : 0 < dim) (c : Circ)
    (β : List (String × Nat)) (m : SMap) (h : SignedGadget dim [] β 0 c m) :
    ∃ u : BaseUCom dim, RealizedBranch dim [] (c.substE (litSub β)) (uc_eval u) 1 m := by
  obtain ⟨u, hu⟩ := realizedBranch_of_realizedBy hd (RealizedBy.unitary h)
  exact ⟨u, realizedBranch_substE_lit c β _ _ _ hu⟩

/-! ## §2. THE FROZEN GUARANTEE, FOR CALL-SITE LEAVES -/

/-- A circuit built from EXPANDED CALL SITES of named `envD` gadgets.

⚠ `FrozenComposite`'s leaves are raw frozen bodies; the parameter-free bodies that actually compose
are expansions of `Circ.call`.  This is the same guarantee at the object that composes. -/
inductive UFrozen : Circ → Prop where
  /-- A leaf: the expansion of a call to a named gadget. -/
  | atom {body : Circ} {name : String} {args : List GExpr} {k : Nat}
      (h : body = Circ.expand envD k (Circ.call name args MapExpr.idM)) : UFrozen body
  /-- Sequencing. -/
  | seq {a b : Circ} (ha : UFrozen a) (hb : UFrozen b) : UFrozen (Circ.seq a b)

/-- **★★★★★ AN ATOM ON THE UNIFIED RAIL** — a `UCert` pinned to a frozen call site, with the three
anti-vacuity guards. -/
structure UAtom (dim : Nat) extends UCert dim where
  /-- Which frozen gadget. -/
  name : String
  /-- At which arguments. -/
  args : List GExpr
  /-- ★ the body IS the expanded call site. -/
  isCallSite : ∃ k, toUCert.body = Circ.expand envD k (Circ.call name args MapExpr.idM)
  /-- ★ ANTI-VACUITY: the spec is not about the empty set. -/
  preInhabited : ∃ f, toUCert.Pre f
  /-- ★ ANTI-VACUITY: the guarantee pins the output. -/
  relDetermines : ∀ f g g', toUCert.Pre f → toUCert.Rel f g → toUCert.Rel f g' → g = g'

/-- A chain on the unified rail: atoms, sequenced, interfaces discharged. -/
inductive UChain (dim : Nat) : UCert dim → Prop where
  /-- A single frozen gadget. -/
  | atom (A : UAtom dim) : UChain dim A.toUCert
  /-- Sequencing. -/
  | step {X Y : UCert dim} (hX : UChain dim X) (hY : UChain dim Y) (henv : Y.env = X.env)
      (h : ∀ f g, X.Pre f → X.Rel f g → Y.Pre g) : UChain dim (X.comp Y henv h)

/-- **★★★★★★ EVERY LEAF OF A CHAINED CERTIFICATE IS A FROZEN CALL SITE.** -/
theorem uChain_body_is_frozen {dim : Nat} {U : UCert dim} (h : UChain dim U) : UFrozen U.body := by
  induction h with
  | atom A => obtain ⟨k, hk⟩ := A.isCallSite; exact UFrozen.atom hk
  | step _ _ _ _ ihX ihY => exact UFrozen.seq ihX ihY

/-- …and its precondition is inhabited, so nothing a chain certifies is vacuous. -/
theorem uChain_pre_inhabited {dim : Nat} {U : UCert dim} (h : UChain dim U) : ∃ f, U.Pre f := by
  induction h with
  | atom A => exact A.preInhabited
  | step _ _ _ _ ihX _ => exact ihX

/-! ## §3. ★★★★★★ THE MIXED COMPOSITE -/

/-- `mxDescending`'s parameter-free body. -/
def mxFreeBody (W base stride : Nat) : Circ :=
  (Circ.forRange "k" (.lit 0) (.var "W") (releaseCellE mxExpr)).substE
    (litSub (mxEnv W base stride))

/-- **★★★★★★ `mxDescending` AS A `UCert`, ON THE ALL-`+` BRANCH.**

The first measured certificate for a real frozen gadget.  `phase` is `sweep_phaseClean_of_all_plus`;
see §4 for exactly how far that reaches. -/
noncomputable def mxDescendingUCert (dim W base stride : Nat)
    (hj : ∀ k, mxWire W base stride k < dim) : UCert dim where
  env := []
  body := mxFreeBody W base stride
  A := (List.range (W - 0)).foldl
        (fun a k => releaseOp dim (mxWire W base stride k) false * a) (1 : Square dim)
  s := (List.range (W - 0)).foldl (fun t _ => t * relAmp) 1
  map := (List.range (W - 0)).foldl
        (fun a k => a.comp (releaseMap (mxWire W base stride k) false)) SMap.id
  Pre := fun _ => True
  Rel := fun f g => g = ((List.range (W - 0)).foldl
        (fun a k => a.comp (releaseMap (mxWire W base stride k) false)) SMap.id).pm f
  realizes := realizedBranch_substE_lit _ _ _ _ _
    (mxDescending_realized dim W base stride hj (fun _ => false))
  value := fun _ _ => rfl
  phase := fun f _ => sweep_phaseClean_of_all_plus (mxWire W base stride) f _

/-- **★★★★★★ A UNITARY GADGET FOLLOWED BY A MEASURED ONE, AS ONE CERTIFICATE.**

`cxCascade ⨾ mxDescending`.  Both live at `env = []`, so they compose; the composite's operator is
`mxDescending`'s branch operator times `cxCascade`'s unitary, derived from the concatenated body's own
lowering.  This is the shape `approx_modexp` is built from, certified for the first time. -/
noncomputable def cxThenMx (dim n cStride cBase tStride tBase W base stride : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hd : 0 < dim) (hj : ∀ k, mxWire W base stride k < dim) : UCert dim :=
  (circuitCert_toUCert hd
    (cxCascadeFree dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj)).comp
    (mxDescendingUCert dim W base stride hj)
    rfl
    (fun _ _ _ _ => trivial)

/-- **★ ITS BODY IS THE CONCATENATION** — a unitary gadget's expanded body, then a measured one's. -/
theorem cxThenMx_body (dim n cStride cBase tStride tBase W base stride : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hd : 0 < dim) (hj : ∀ k, mxWire W base stride k < dim) :
    (cxThenMx dim n cStride cBase tStride tBase W base stride g
        hg hwt hlow hinj hdisj hd hj).body
      = Circ.seq (cxCascadeBody.substE (litSub (cxEnv n cStride cBase tStride tBase)))
                 (mxFreeBody W base stride) := rfl

/-- **★★★★★★ AND ITS SPEC HOLDS ON THAT MIXED CIRCUIT** — the operator comes from the concatenated
body's lowering, acts as the composed map, and the phase vanishes. -/
theorem cxThenMx_spec_on_circuit (dim n cStride cBase tStride tBase W base stride : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hd : 0 < dim) (hj : ∀ k, mxWire W base stride k < dim) (f : Nat → Bool) :
    let U := cxThenMx dim n cStride cBase tStride tBase W base stride g
      hg hwt hlow hinj hdisj hd hj
    (∃ C : BaseCom dim, U.body.toBaseCom [] dim U.env 0 = some C ∧ BranchOp C U.A)
      ∧ BranchAction U.A U.s U.map
      ∧ U.Rel f (U.map.pm f)
      ∧ U.map.sg f = false :=
  uCert_spec_holds_on_the_circuit _ f trivial

/-! ## §4. ⚠ HOW FAR THE ALL-`+` BRANCH REACHES — both halves, as theorems -/

/-- The all-`+` sweep really is phase-clean, at every state and every width. -/
theorem mx_all_plus_is_clean (W base stride : Nat) (f : Nat → Bool) :
    ((List.range (W - 0)).foldl
      (fun a k => a.comp (releaseMap (mxWire W base stride k) false)) SMap.id).sg f = false :=
  sweep_phaseClean_of_all_plus (mxWire W base stride) f _

/-- **⚠★★★★★ AND A SINGLE `−` OUTCOME BREAKS IT** — so §3's certificate covers ONE branch of `2^W`,
and the other `2^W − 1` need the caller's vent.  Same wire, same template, opposite answers according
to the outcome alone: the restriction is attributable to `bs`, not to anything else. -/
theorem mx_one_minus_is_not_clean (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (([0] : List Nat).foldl (fun a _ => a.comp (releaseMap j true)) SMap.id).sg f = true :=
  sweep_sign_fires_on_minus j f hf

/-! ## §5. NON-VACUITY -/

/-- NON-VACUITY: the measured certificate exists at concrete parameters. -/
theorem mxDescendingUCert_witness :
    (mxDescendingUCert 8 2 0 1 (by intro k; simp [mxWire]; omega)).Pre (fun _ => false) := trivial

/-- **★ THE MIXED COMPOSITE'S TWO HALVES ARE GENUINELY DIFFERENT KINDS** — the unitary half's
amplitude is `1`, the measured half's is a product of `relAmp`s.  If the composite had collapsed to a
single kind, this would not be recorded in its `s`. -/
theorem mixed_amplitudes_differ (dim W base stride : Nat)
    (hj : ∀ k, mxWire W base stride k < dim) :
    (mxDescendingUCert dim W base stride hj).s
      = (List.range (W - 0)).foldl (fun t _ => t * relAmp) 1 := rfl

#verify_clean realizedBranch_substE_lit
#verify_clean realizedBranch_substE_lit_of_signed
#verify_clean uChain_body_is_frozen
#verify_clean uChain_pre_inhabited
#verify_clean cxThenMx_body
#verify_clean cxThenMx_spec_on_circuit
#verify_clean mx_all_plus_is_clean
#verify_clean mx_one_minus_is_not_clean
#verify_clean mixed_amplitudes_differ


/-! ## §6. ★★★★★★ THE COMPOSITE REALLY IS A CHAIN — the frozen guarantee, instantiated

⚠ §2 PROVED `uChain_body_is_frozen` but nothing yet EXHIBITED a `UChain`, so the guarantee applied to
nothing.  §6 builds the two atoms and the chain, so the mixed composite actually carries it. -/

/-- `cxCascade` as a `UAtom`: its parameter-free body IS the expanded call site, by `rfl`. -/
noncomputable def cxCascadeUAtom (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hd : 0 < dim) : UAtom dim where
  toUCert := circuitCert_toUCert hd
    (cxCascadeFree dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj)
  name := "cxCascade"
  args := [.lit n, .lit cStride, .lit cBase, .lit tStride, .lit tBase]
  isCallSite := ⟨1, rfl⟩
  preInhabited := ⟨fun _ => false, trivial⟩
  relDetermines := fun _ _ _ _ hgg hgg' => hgg.trans hgg'.symm

/-- `mxDescending` as a `UAtom` — a MEASURED gadget carrying the frozen-call-site anchor. -/
noncomputable def mxDescendingUAtom (dim W base stride : Nat)
    (hj : ∀ k, mxWire W base stride k < dim) : UAtom dim where
  toUCert := mxDescendingUCert dim W base stride hj
  name := "mxDescending"
  args := [.lit W, .lit base, .lit stride]
  isCallSite := ⟨1, rfl⟩
  preInhabited := ⟨fun _ => false, trivial⟩
  relDetermines := fun _ _ _ _ hgg hgg' => hgg.trans hgg'.symm

/-- **★★★★★★ THE MIXED COMPOSITE IS A `UChain`.** -/
theorem cxThenMx_is_a_chain (dim n cStride cBase tStride tBase W base stride : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hd : 0 < dim) (hj : ∀ k, mxWire W base stride k < dim) :
    UChain dim (cxThenMx dim n cStride cBase tStride tBase W base stride g
      hg hwt hlow hinj hdisj hd hj) :=
  UChain.step
    (UChain.atom (cxCascadeUAtom dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj hd))
    (UChain.atom (mxDescendingUAtom dim W base stride hj))
    rfl (fun _ _ _ _ => trivial)

/-- **★★★★★★ …SO ITS BODY IS FROZEN.**  Every leaf of the mixed composite is the expansion of a call
to a named `envD` gadget — the guarantee, now applied to a real object rather than proved in the
abstract. -/
theorem cxThenMx_body_is_frozen (dim n cStride cBase tStride tBase W base stride : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hd : 0 < dim) (hj : ∀ k, mxWire W base stride k < dim) :
    UFrozen (cxThenMx dim n cStride cBase tStride tBase W base stride g
      hg hwt hlow hinj hdisj hd hj).body :=
  uChain_body_is_frozen (cxThenMx_is_a_chain dim n cStride cBase tStride tBase W base stride g
    hg hwt hlow hinj hdisj hd hj)

#verify_clean cxThenMx_is_a_chain
#verify_clean cxThenMx_body_is_frozen

end FormalRV.Shor.ProgramAdapters.SignedBasis
