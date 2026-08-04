import FormalRV.Shor.ProgramAdapters.SignedChainEnv
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCongr

/-!
# ★★★★★★ BLOCKER 1 CLOSED — two real gadgets, chained

## The resolution

`SignedChainEnv` diagnosed the obstruction: atoms carry per-gadget parameter environments, which
collide (`loadConst` and `prepMaskedP` both bind `W`), so `CircuitCert.comp`'s `henv : B.env = A.env`
is unsatisfiable.  It also named the missing piece as an env-weakening congruence.

⚠ THAT DIAGNOSIS WAS RIGHT ABOUT THE OBSTRUCTION AND WRONG ABOUT THE REMEDY.  No new congruence is
needed, because the repo already has the litSub form of the substitution lemma
(`CircBaseComCongr.lean:550`):

    (c.substE (litSub β)).toBaseCom aenv dim env off = c.toBaseCom aenv dim (β ++ env) off

Instantiate it at `env = []`.  Then `β ++ [] = β`, so:

**a gadget's SUBSTITUTED body, lowered at the EMPTY environment, is its raw body lowered at its own
parameter environment.**

The substituted body has no parameters left, so it needs no environment — and every gadget in a
program can therefore be certified at `env = []`.  `henv` becomes `[] = []`.

## Why this is the right object anyway

`Circ.expand envD 1 (Circ.call name args)` is `d.body.substE (d.params.zip args)`
(`GateLang.lean:413-415`), and for literal arguments `d.params.zip args` IS `litSub` of the parameter
environment.  So the parameter-free body is exactly the EXPANDED CALL SITE — the object the frozen
program actually contains, which `SignedChainEnv.callSiteBody` already identified as the target.

`toBaseCom (.call _ _) = none` (`GateLangLower.lean:148`), so a call to a name absent from `envD`
cannot be realized at all: the anchor to the frozen environment is enforced by the lowering itself.

## What §3 delivers

The FIRST composition of two real gadgets — `cxCascade` then `loadConst`, as one certificate whose
body is the concatenation of their two expanded bodies.  Until now `CertChain` had only ever been
exercised by a single atom, for the reason `SignedChainEnv` records.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComCongr
open FormalRV.Shor.ProgramAdapters.CircLitSub

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE TRANSFER — a contract at its parameter env becomes one at the EMPTY env -/

/-- **★★★★★★ BLOCKER 1's KEY LEMMA.**

A gadget certified at its own parameter environment `β` transfers to its PARAMETER-FREE substituted
body at the empty environment.  Proved from `toBaseCom_substE_litSub` at `env = []`; the signed action
is untouched, because substitution changes the syntax, not the unitary. -/
theorem signedGadget_substE_lit {dim : Nat} (c : Circ) (β : List (String × Nat)) (m : SMap)
    (h : SignedGadget dim [] β 0 c m) :
    SignedGadget dim [] [] 0 (c.substE (litSub β)) m := by
  obtain ⟨u, hlow, hsb⟩ := h
  refine ⟨u, ?_, hsb⟩
  show ((c.substE (litSub β)).toBaseCom [] dim [] 0).bind comUnitary = some u
  rw [toBaseCom_substE_litSub [] c β [] 0]
  simpa using hlow

/-- …hence the parameter-free body is `RealizedBy`, which is what a `CircuitCert` needs. -/
theorem realizedBy_substE_lit {dim : Nat} (c : Circ) (β : List (String × Nat)) (m : SMap)
    (h : SignedGadget dim [] β 0 c m) :
    RealizedBy dim [] (c.substE (litSub β)) m :=
  RealizedBy.unitary (signedGadget_substE_lit c β m h)

/-! ## §2. THE TWO GADGETS, PARAMETER-FREE AND AT A SHARED ENVIRONMENT -/

/-- `cxCascade`'s expanded call site, certified at `env = []`. -/
def cxCascadeFree (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k) :
    CircuitCert dim where
  env := []
  body := cxCascadeBody.substE (litSub (cxEnv n cStride cBase tStride tBase))
  map := (cxCascadeCert n cStride cBase tStride tBase).map
  Pre := fun _ => True
  Rel := fun f g' => g' = cxCascadeSpec n cStride cBase tStride tBase f
  realizes := realizedBy_substE_lit _ _ _
    (cxCascade_signed_contract dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-- `loadConst`'s expanded call site, certified at `env = []` — the SAME environment. -/
def loadConstFree (dim W d : Nat) (g : Gate)
    (hg : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    CircuitCert dim where
  env := []
  body := loadConstBody.substE (litSub [("W", W), ("d", d)])
  map := (loadConstCert W d).map
  Pre := fun _ => True
  Rel := fun f g' => g' = loadConstSpec W d f
  realizes := realizedBy_substE_lit _ _ _ (loadConst_signed_contract dim W d g hg hwt hlow)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-- **★ THE ENVIRONMENTS NOW AGREE** — the collision `SignedChainEnv` recorded is gone, because
neither body has parameters to bind. -/
theorem free_envs_agree (dim n cStride cBase tStride tBase W d : Nat) (g g' : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hg' : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g')
    (hwt' : Gate.WellTyped dim (gateShift 0 g'))
    (hlow' : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g'))) :
    (loadConstFree dim W d g' hg' hwt' hlow').env
      = (cxCascadeFree dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj).env := rfl

/-! ## §3. ★★★★★★ THE FIRST TWO-GADGET COMPOSITE -/

/-- **★★★★★★ `cxCascade` THEN `loadConst`, AS ONE CIRCUIT-LINKED CERTIFICATE.**

The first time two real frozen gadgets have been composed on this rail.  The composite's body is the
CONCATENATION of their two expanded bodies, and `realizes` is carried through `RealizedBy.seq`, so the
result is a statement about the sequenced circuit — not about two circuits considered separately. -/
def cxThenLoadConst (dim n cStride cBase tStride tBase W d : Nat) (g g' : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hg' : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g')
    (hwt' : Gate.WellTyped dim (gateShift 0 g'))
    (hlow' : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g'))) :
    CircuitCert dim :=
  (cxCascadeFree dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj).comp
    (loadConstFree dim W d g' hg' hwt' hlow')
    rfl
    (fun _ _ _ _ => trivial)

/-- **★ ITS BODY IS THE CONCATENATION** — so the certificate really is about the sequenced circuit. -/
theorem cxThenLoadConst_body (dim n cStride cBase tStride tBase W d : Nat) (g g' : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hg' : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g')
    (hwt' : Gate.WellTyped dim (gateShift 0 g'))
    (hlow' : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g'))) :
    (cxThenLoadConst dim n cStride cBase tStride tBase W d g g'
        hg hwt hlow hinj hdisj hg' hwt' hlow').body
      = Circ.seq (cxCascadeBody.substE (litSub (cxEnv n cStride cBase tStride tBase)))
                 (loadConstBody.substE (litSub [("W", W), ("d", d)])) := rfl

/-- **★★★★★ AND ITS SPEC HOLDS ON THAT SEQUENCED CIRCUIT** — the composite lowers to a unitary whose
signed action is the composed map, with the phase discharged.  This is
`circuitCert_spec_holds_on_the_circuit` at a genuine two-gadget object. -/
theorem cxThenLoadConst_spec_on_circuit (dim n cStride cBase tStride tBase W d : Nat) (g g' : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (hg' : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g')
    (hwt' : Gate.WellTyped dim (gateShift 0 g'))
    (hlow' : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g')))
    (f : Nat → Bool) :
    ∃ u : BaseUCom dim,
      LowersToUnitary [] dim
          (Circ.seq (cxCascadeBody.substE (litSub (cxEnv n cStride cBase tStride tBase)))
                    (loadConstBody.substE (litSub [("W", W), ("d", d)]))) [] 0 u
        ∧ SignedBy u ((cxCascadeCert n cStride cBase tStride tBase).map.comp (loadConstCert W d).map)
        ∧ (loadConstSpec W d (cxCascadeSpec n cStride cBase tStride tBase f)
            = loadConstSpec W d (cxCascadeSpec n cStride cBase tStride tBase f))
        ∧ ((cxCascadeCert n cStride cBase tStride tBase).map.comp
            (loadConstCert W d).map).sg f = false :=
  circuitCert_spec_holds_on_the_circuit
    (cxThenLoadConst dim n cStride cBase tStride tBase W d g g'
      hg hwt hlow hinj hdisj hg' hwt' hlow') f trivial

/-! ## §4. THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- **★ THE TRANSFER IS NOT FREE — it changes the CIRCUIT.**

`c.substE (litSub β)` is a different term from `c` whenever `β` binds a variable `c` reads, so §1 is
substituting, not merely relabelling an environment.  Here the parameter `q` becomes the literal `7`. -/
theorem substE_lit_changes_the_body :
    (Circ.X (.var "q")).substE (litSub [("q", 7)]) = Circ.X (.lit 7) := rfl

theorem substE_lit_is_not_the_identity :
    (Circ.X (.var "q")).substE (litSub [("q", 7)]) ≠ Circ.X (.var "q") := by
  intro h
  rw [substE_lit_changes_the_body] at h
  cases h

#verify_clean signedGadget_substE_lit
#verify_clean realizedBy_substE_lit
#verify_clean free_envs_agree
#verify_clean cxThenLoadConst_body
#verify_clean cxThenLoadConst_spec_on_circuit
#verify_clean substE_lit_changes_the_body
#verify_clean substE_lit_is_not_the_identity

end FormalRV.Shor.ProgramAdapters.SignedBasis
