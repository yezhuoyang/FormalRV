import FormalRV.Shor.ProgramAdapters.SignedPPRelease
import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures
import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures2
import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures3

/-!
# ⚠★★★★★★ THE REGISTRY WAS CHEATABLE — the missing link, supplied

## The defect, stated exactly

`SignedObligationRegistry`'s header claims `ClosedGadget` "cannot be cheated by editing a list"
because it "carries the actual `GadgetCert`".  **That claim is false**, and §3 proves it by
CONSTRUCTING the cheat: `ClosedGadget` has exactly one cross-field invariant,
`classOk : classifyName name = cls`, which constrains the CLASS LABEL and nothing else.  The `cert`
field is unconstrained by `name`, so

    { name := "cxCascade", cls := .signFree, cert := GadgetCert.id, classOk := rfl }

typechecks — the identity map, registered as `cxCascade`, which `cxCascadeSpec_nontrivial`
(`Inline.lean:1431`) shows it is not.

An adversarial audit found this independently from four different lenses.  It is a defect in my own
abstraction, and it invalidated the word "uncheatable", not the certificates themselves — the five
registered certs are fine; the STRUCTURE simply never demanded they be about their gadget.

## The repair

`RealizedGadget` adds the field that was missing:

    srcOk    : (envD.find name).map (·.body) = some src     -- the source IS the frozen body
    inlined  : ∃ k, body = Circ.expand envD k src           -- and `body` comes from it
    realizes : SignedGadget dim [] env 0 body cert.map      -- ★ the cert's map IS that body's action

`SignedGadget dim aenv env off c m := ∃ u, LowersToUnitary aenv dim c env off u ∧ SignedBy u m`
(`SignedGadgetContract.lean:53`), so `realizes` is a statement about the CIRCUIT, not about a spec
function.  Registering a wrong certificate now requires proving a false theorem about the named body
rather than merely writing a different string.

Nothing new had to be proved to supply it: the five `*_signed_contract` theorems already exist and
already conclude at exactly the map each certificate carries, and `*Body_is_library` already anchors
each body to `envD` by `rfl`.  The link was available the whole time and the structure just did not
ask for it.

## ⚠ What is still NOT proved

That a wrong certificate is IMPOSSIBLE to register needs "a circuit has at most one signed action".
§4 gets most of the way — two realizations share the SAME unitary (`realizations_share_a_unitary`),
hence produce the same vector on every basis state (`realizations_agree_on_basis`) — but concluding
`m.pm = m'.pm` from that additionally needs `f_to_vec ≠ 0`, which is not a lemma in this repo.  So
the enforcement here is constructive (you must exhibit a proof about the named body) rather than a
formal impossibility theorem, and this module says so instead of repeating the earlier overclaim.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE REPAIRED REGISTRY ENTRY -/

/-- **★★★★★★ A GADGET CLOSED *AND LINKED TO ITS OWN BODY*.**

The three new fields are the whole repair.  `realizes` is a `SignedGadget`, i.e. an existential over
a lowering of the actual `Circ` — so it cannot be satisfied by any map other than the body's. -/
structure RealizedGadget (dim : Nat) where
  /-- The frozen gadget's name in `envD`. -/
  name : String
  /-- Its class, checked against the computed classification. -/
  cls : GadgetClass
  /-- The certificate. -/
  cert : GadgetCert
  /-- The recorded class matches the class COMPUTED from the frozen body. -/
  classOk : classifyName name = cls
  /-- The parameter environment the gadget is instantiated at. -/
  env : VarEnv
  /-- The raw body as it appears in `envD`. -/
  src : Circ
  /-- The body the contract is proved about. -/
  body : Circ
  /-- ★ `src` IS the frozen source, by `rfl` against `envD`. -/
  srcOk : (envD.find name).map (·.body) = some src
  /-- ★ `body` is obtained from it by inlining (`k = 0` when the contract uses the raw body). -/
  inlined : ∃ k, body = Circ.expand envD k src
  /-- ★★★★★★ THE MISSING LINK: the certificate's map IS this body's signed action. -/
  realizes : SignedGadget dim [] env 0 body cert.map

/-- A realized gadget's phase obligation — `hclean` — on its own accepted states. -/
theorem realizedGadget_phase {dim : Nat} (G : RealizedGadget dim) (f : Nat → Bool)
    (hf : G.cert.Pre f) : G.cert.map.sg f = false := G.cert.phase f hf

/-- …and the map really is the frozen body's action, which is the point of the repair. -/
theorem realizedGadget_map_is_body_action {dim : Nat} (G : RealizedGadget dim) :
    SignedGadget dim [] G.env 0 G.body G.cert.map := G.realizes

/-! ## §2. THE FIVE SIGN-FREE GADGETS, RE-REGISTERED *WITH* THE LINK

Each takes the same hypotheses its `*_signed_contract` already required — decidable layout side
conditions, not behavioural assumptions. -/

def cxCascadeRealized (dim n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k) :
    RealizedGadget dim where
  name := "cxCascade"
  cls := GadgetClass.signFree
  cert := cxCascadeCert n cStride cBase tStride tBase
  classOk := rfl
  env := cxEnv n cStride cBase tStride tBase
  src := cxCascadeBody
  body := cxCascadeBody
  srcOk := cxCascadeBody_is_library
  inlined := ⟨0, rfl⟩
  realizes := cxCascade_signed_contract dim n cStride cBase tStride tBase g hg hwt hlow hinj hdisj

def finalCxCascadeRealized (dim n : Nat) (g : Gate)
    (hg : finalCxCascadeBody.toGate? [("n", n)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim finalCxCascadeBody [("n", n)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    RealizedGadget dim where
  name := "finalCxCascade"
  cls := GadgetClass.signFree
  cert := finalCxCascadeCert n
  classOk := rfl
  env := [("n", n)]
  src := finalCxCascadeBody
  body := finalCxCascadeBody
  srcOk := finalCxCascadeBody_is_library
  inlined := ⟨0, rfl⟩
  realizes := finalCxCascade_signed_contract dim n g hg hwt hlow

def loadConstRealized (dim W d : Nat) (g : Gate)
    (hg : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    RealizedGadget dim where
  name := "loadConst"
  cls := GadgetClass.signFree
  cert := loadConstCert W d
  classOk := rfl
  env := [("W", W), ("d", d)]
  src := loadConstBody
  body := loadConstBody
  srcOk := loadConstBody_is_library
  inlined := ⟨0, rfl⟩
  realizes := loadConst_signed_contract dim W d g hg hwt hlow

def prepMaskedPRealized (dim W pc flag : Nat) (g : Gate) (hflag : ∀ b, flag ≠ 3 * b)
    (hg : prepMaskedPBody.toGate? [("W", W), ("p", pc), ("flag", flag)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim prepMaskedPBody [("W", W), ("p", pc), ("flag", flag)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    RealizedGadget dim where
  name := "prepMaskedP"
  cls := GadgetClass.signFree
  cert := prepMaskedPCert W pc flag
  classOk := rfl
  env := [("W", W), ("p", pc), ("flag", flag)]
  src := prepMaskedPBody
  body := prepMaskedPBody
  srcOk := prepMaskedPBody_is_library
  inlined := ⟨0, rfl⟩
  realizes := prepMaskedP_signed_contract dim W pc flag g hflag hg hwt hlow

/-- ⚠ `accYSwapG`'s contract is proved about the ONCE-INLINED body, so its `inlined` witness is
`k = 1` rather than `0`.  That is exactly what the field exists to record. -/
def accYSwapGRealized (dim bits aBase aStride yBase yStride : Nat) (g : Gate)
    (hg : (Circ.expand envD 1 accYSwapGBody).toGate?
      (aySwEnv bits aBase aStride yBase yStride) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim (Circ.expand envD 1 accYSwapGBody)
      (aySwEnv bits aBase aStride yBase yStride) 0 (Gate.toUCom dim (gateShift 0 g))) :
    RealizedGadget dim where
  name := "accYSwapG"
  cls := GadgetClass.signFree
  cert := accYSwapGCert bits aBase aStride yBase yStride
  classOk := rfl
  env := aySwEnv bits aBase aStride yBase yStride
  src := accYSwapGBody
  body := Circ.expand envD 1 accYSwapGBody
  srcOk := accYSwapGBody_is_library
  inlined := ⟨1, rfl⟩
  realizes := accYSwapG_signed_contract dim bits aBase aStride yBase yStride g hg hwt hlow

/-! ## §3. ⚠★★★★★★ THE OLD REGISTRY'S CHEAT, EXHIBITED AS A TERM

Not an argument that the old structure was weak — the counterexample itself. -/

/-- **⚠★★★★★★ THE CHEAT `ClosedGadget` ADMITS.**

The identity certificate, registered under the name `cxCascade`, with every field discharged.  This
term compiles.  It is the proof that "the registry cannot be cheated by editing a list" was FALSE,
and it is kept in the build so the claim cannot quietly return. -/
def theRegistryCheat : ClosedGadget where
  name := "cxCascade"
  cls := GadgetClass.signFree
  cert := GadgetCert.id
  classOk := rfl

/-- …and the cheat is not harmless: the identity is demonstrably NOT what `cxCascade` computes.
`cxCascadeSpec_nontrivial` exhibits an input the real gadget moves. -/
theorem theRegistryCheat_is_wrong :
    cxCascadeSpec 2 1 10 1 0 (fun i => decide (10 ≤ i)) 0 = true
      ∧ (fun i => decide (10 ≤ i)) 0 = false := by
  refine ⟨cxCascadeSpec_nontrivial.1, rfl⟩

/-- **★ AND `RealizedGadget` BLOCKS IT** — the cheat's remaining obligation is a statement about
`cxCascadeBody` itself.  Stated as the exact `Prop` a cheater would have to prove, so a reader can
see there is no theorem of that shape in the repo. -/
def theBlockedObligation (dim : Nat) (env : VarEnv) : Prop :=
  SignedGadget dim [] env 0 cxCascadeBody (GadgetCert.id).map

/-- …and it is a DIFFERENT proposition from the one actually proved, because the two maps differ at
the witness input.  (`GadgetCert.id.map.pm` is the identity; `cxCascadeCert`'s is `cxCascadeSpec`.) -/
theorem blocked_obligation_differs (n cStride cBase tStride tBase : Nat) :
    (GadgetCert.id).map.pm (fun i => decide (10 ≤ i)) 0
      ≠ (cxCascadeCert 2 1 10 1 0).map.pm (fun i => decide (10 ≤ i)) 0 := by
  rw [show (cxCascadeCert 2 1 10 1 0).map.pm (fun i => decide (10 ≤ i)) 0 = true from
        cxCascadeSpec_nontrivial.1]
  simp [GadgetCert.id, SMap.id]

/-! ## §4. HOW CLOSE THE IMPOSSIBILITY PROOF IS

Two realizations of the SAME body share a unitary, hence agree as vectors on every basis state.  The
one missing step to `m.pm = m'.pm` is `f_to_vec ≠ 0`. -/

/-- **★ THE LOWERING IS A FUNCTION**, so two realizations of one body cannot pick different
unitaries.  This is the first half of uniqueness and it is unconditional. -/
theorem realizations_share_a_unitary {dim : Nat} {env : VarEnv} {c : Circ} {m m' : SMap}
    (h : SignedGadget dim [] env 0 c m) (h' : SignedGadget dim [] env 0 c m') :
    ∃ u : BaseUCom dim, SignedBy u m ∧ SignedBy u m' := by
  obtain ⟨u, hlow, hsb⟩ := h
  obtain ⟨u', hlow', hsb'⟩ := h'
  have : some u = some u' := by
    rw [← hlow, ← hlow']
  cases Option.some.inj this
  exact ⟨u, hsb, hsb'⟩

/-- **★ …hence the two maps produce the SAME VECTOR on every basis state.**

⚠ This is as far as the repo's lemmas reach: turning it into `m.pm = m'.pm` needs `f_to_vec ≠ 0`,
which does not exist here.  Recorded as the named residual rather than glossed. -/
theorem realizations_agree_on_basis {dim : Nat} {env : VarEnv} {c : Circ} {m m' : SMap}
    (h : SignedGadget dim [] env 0 c m) (h' : SignedGadget dim [] env 0 c m') (f : Nat → Bool) :
    sgn (m.sg f) • f_to_vec dim (m.pm f) = sgn (m'.sg f) • f_to_vec dim (m'.pm f) := by
  obtain ⟨u, hsb, hsb'⟩ := realizations_share_a_unitary h h'
  rw [← hsb f, ← hsb' f]

#verify_clean realizedGadget_phase
#verify_clean realizedGadget_map_is_body_action
#verify_clean theRegistryCheat_is_wrong
#verify_clean blocked_obligation_differs
#verify_clean realizations_share_a_unitary
#verify_clean realizations_agree_on_basis

end FormalRV.Shor.ProgramAdapters.SignedBasis
