import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeAccumulatorBounds
import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex
import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.QParam.QParamCtxCongr

/-!
# The coherent `gOnePrime` input with a masked prime-loop prefix

This module instantiates the actual coherent `gOnePrime` input with a masked prime-loop prefix. The
amplitude collection preserves cross terms; it is not a mixture of basis inputs. It defines the parsed
`input` and `output` assertions with their reindexing (`input_reindexed`, `output_reindexed`), proves one
full coherent transition with the omitted records forgotten (`coherent_step_from_contract`), and binds the
step to the `gOnePrime` call resolved from the canonical parsed gadget environment
(`parsed_step_from_contract`, `parsed_block_step_from_contract`); the supplied contract bundle carries the
call's lowering witness as well as its source Hoare row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

namespace FormalRV.Audit.Gidney2025.HoarePrimeCoherentInput
open scoped BigOperators
open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open Matrix
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open ResourceProof (gDefs gOnePrimeReq gPrimesReq)
open HoarePrimeStepAdmission HoarePrimeAccumulatorBounds HoareMaskAdmission

def input : Assertion := gOnePrimeReq.assumes.getD default

def inputBody : Ket := match input.ket with
  | .sum _ _ (.sum _ _ (.sum _ _ (.smul _ body))) => body
  | _ => default

def amplitudeIndex : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
  (.add (.var "y") (.mul (.pow (.lit 2) (.var "m")) (.var "a"))))

theorem input_shape : gOnePrimeReq.assumes = some input ∧ input.ket =
    .sum "z" (.pow (.lit 2) (.var "dim"))
      (.sum "y" (.pow (.lit 2) (.var "m"))
        (.sum "a" accumulatorBound (.smul (.amp "α" amplitudeIndex) inputBody))) := ⟨rfl, rfl⟩

def envelope (body : Ket) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "y" (.pow (.lit 2) (.var "m"))
      (.sum "a" accumulatorBound (.smul (.amp "α" amplitudeIndex) body)))

def output : Assertion := gOnePrimeReq.ensures.getD default

def outputBody : Ket := match output.ket with
  | .sum _ _ (.sum _ _ (.sum _ _ (.smul _ body))) => body
  | _ => default

theorem output_shape : gOnePrimeReq.ensures = some output ∧
    output.ket = envelope outputBody ∧ Assertion.asWriter output = none := ⟨rfl, rfl, rfl⟩

abbrev Index := Nat × Nat × Nat

def indices (z y a : Nat) : Finset Index :=
  (Finset.range z).product ((Finset.range y).product (Finset.range a))

def encode (z y : Nat) (p : Index) : Nat := p.1 + z * (p.2.1 + y * p.2.2)

def termCtx (c : Ctx) (p : Index) : Ctx :=
  ((c.withVar "z" (p.1 : ℂ)).withVar "y" (p.2.1 : ℂ)).withVar "a" (p.2.2 : ℂ)

theorem encode_injective (z y a : Nat) : Set.InjOn (encode z y) (↑(indices z y a)) := by
  intro p hp q hq he
  have lift_mem (r : Index) (hr : r ∈ indices z y a) :
      (r.1, r.2.1, r.2.2, 0) ∈ indices4 z y a 1 := by
    simpa [indices, indices4] using! hr
  have h := pack4_injective_on z y a 1 (lift_mem p hp) (lift_mem q hq)
    (by simpa [pack4, encode] using! he)
  exact Prod.ext (congrArg (fun r : Index4 ↦ r.1) h)
    (Prod.ext (congrArg (fun r : Index4 ↦ r.2.1) h)
      (congrArg (fun r : Index4 ↦ r.2.2.1) h))

private theorem envelope_vector (F : Nat) (c : Ctx) (dim m a : Nat) (body : Ket)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hm : c.lookupVar "m" = (m : ℂ))
    (ha : ∀ z y : Nat, SExpr.evalF gDefs F
      ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)) accumulatorBound = (a : ℂ)) :
    Ket.toVec gDefs F c dim (envelope body) =
      ∑ p ∈ indices (2 ^ dim) (2 ^ m) a,
        c.lookupAmp "α" (encode (2 ^ dim) (2 ^ m) p) •
          Ket.toVec gDefs F (termCtx c p) dim body := by
  rw [envelope, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z hz
  have hm' : (c.withVar "z" (z : ℂ)).lookupVar "m" = (m : ℂ) := by
    simpa [lookupVar_withVar] using! hm
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm'))]
  apply Finset.sum_congr rfl
  intro y hy
  rw [sum_toVec _ _ _ _ _ _ _ _ (ha z y)]
  apply Finset.sum_congr rfl
  intro b hb
  rw [toVec_smul]
  have hv (name : String) : (termCtx c (z, y, b)).lookupVar name =
      if name = "a" then (b : ℂ) else if name = "y" then (y : ℂ)
      else if name = "z" then (z : ℂ) else c.lookupVar name := by
    simp [termCtx, lookupVar_withVar, eq_comm]
  have hi : SExpr.evalF gDefs F (termCtx c (z, y, b)) amplitudeIndex =
      (encode (2 ^ dim) (2 ^ m) (z, y, b) : ℂ) := by
    unfold amplitudeIndex encode
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (by simp [hv])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (by simpa [hv] using! hd))
      · apply evalF_add_nat
        · exact valN_var _ _ _ _ _ (by simp [hv])
        · exact evalF_mul_nat _ _ _ _ _ _ _
            (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _)
              (valN_var _ _ _ _ _ (by simpa [hv] using! hm)))
            (valN_var _ _ _ _ _ (by simp [hv]))
  change SExpr.evalF gDefs F (termCtx c (z, y, b)) (.amp "α" amplitudeIndex) •
    Ket.toVec gDefs F (termCtx c (z, y, b)) dim body = _
  congr 1
  simp only [SExpr.evalF]
  rw [hi, toN_natCast]
  rfl

/-- Evaluate the existing source envelope without replacing its register writer. -/
theorem input_vector (F : Nat) (c : Ctx) (dim m a : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hm : c.lookupVar "m" = (m : ℂ))
    (ha : ∀ z y : Nat, SExpr.evalF gDefs F
      ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)) accumulatorBound = (a : ℂ)) :
    Assertion.toVec gDefs F c dim input =
      ∑ p ∈ indices (2 ^ dim) (2 ^ m) a,
        c.lookupAmp "α" (encode (2 ^ dim) (2 ^ m) p) •
          Ket.toVec gDefs F (termCtx c p) dim inputBody := by
  simpa only [Assertion.toVec, input_shape.2, envelope] using!
    envelope_vector F c dim m a inputBody hd hm ha

/-- The output uses the same envelope with the actual updated register writer. -/
theorem output_vector (F : Nat) (c : Ctx) (dim m a : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hm : c.lookupVar "m" = (m : ℂ))
    (ha : ∀ z y : Nat, SExpr.evalF gDefs F
      ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)) accumulatorBound = (a : ℂ)) :
    Assertion.toVec gDefs F c dim output =
      ∑ p ∈ indices (2 ^ dim) (2 ^ m) a,
        c.lookupAmp "α" (encode (2 ^ dim) (2 ^ m) p) •
          Ket.toVec gDefs F (termCtx c p) dim outputBody := by
  simpa only [Assertion.toVec, output_shape.2.1] using!
    envelope_vector F c dim m a outputBody hd hm ha

noncomputable def prefixAmount (F : Nat) (c : Ctx) (i y : Nat) : Nat :=
  toN (SExpr.evalF gDefs (F + 1) c (.app "approxResidue" [.lit i, .lit y]))

/-- The accumulator word of a masked prefix term: the mask value plus the prefix, modulo
`trunc`. -/
noncomputable def prefixKey (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat) (p : Index) : Index :=
  (p.1, p.2.1, (p.2.2 + prefixAmount F c i p.2.1) % v "trunc")

/-- All masked prefix terms inhabit the actual next gadget's finite input family: its accumulator
binder ranges over every word below `trunc`. -/
theorem prefixKey_admitted (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) :
    ∀ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
      prefixKey F c v i p ∈ indices (2 ^ v "dim") (2 ^ v "m") (v "trunc") := by
  intro p hp
  simp only [indices, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨hp.1, hp.2.1, Nat.mod_lt _ (trunc_pos_of_primes F c v hv hr)⟩

/-- Reindex the complete coherent family, using the source-derived range proof.
The body vector remains the actual callee writer evaluated at each source assignment. -/
theorem collect_prefix_vector (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) (α : Index → ℂ)
    (ψ : Index → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ) :
    let S := indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits")
    let K := indices (2 ^ v "dim") (2 ^ v "m") (v "trunc")
    let β := collectAmplitude S α (prefixKey F c v i) (encode (2 ^ v "dim") (2 ^ v "m"))
    (∑ p ∈ K, β (encode (2 ^ v "dim") (2 ^ v "m") p) • ψ p) =
      ∑ p ∈ S, α p • ψ (prefixKey F c v i p) :=
  sum_collectAmplitude _ _ _ _ _ (prefixKey_admitted F c v i hv hr)
    (encode_injective _ _ _) ψ

noncomputable def collectedCtx (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (α : Index → ℂ) : Ctx :=
  let S := indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits")
  let β := collectAmplitude S α (prefixKey F c v i) (encode (2 ^ v "dim") (2 ^ v "m"))
  { stepCtx c v i with amps := ("α", β) :: c.amps }

private theorem envelope_reindexed (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) (α : Index → ℂ) (body : Ket) :
    let cc := collectedCtx F c v i α
    Ket.toVec gDefs (F + 1) cc (v "dim") (envelope body) =
      ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
        α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") body := by
  let cc := collectedCtx F c v i α
  have hc (name : String) : cc.lookupVar name = (stepValues v i name : ℂ) :=
    step_values c v i hv name
  have hd : cc.lookupVar "dim" = (v "dim" : ℂ) := by simpa [stepValues] using! hc "dim"
  have hm : cc.lookupVar "m" = (v "m" : ℂ) := by simpa [stepValues] using! hc "m"
  have hbound (z y : Nat) : SExpr.evalF gDefs (F + 1)
      ((cc.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)) accumulatorBound =
      ((v "trunc" : Nat) : ℂ) :=
    accumulator_bound_value _ _ _ (by simpa [lookupVar_withVar, stepValues] using! hc "trunc")
  dsimp only
  rw [envelope_vector (F + 1) cc _ _ _ body hd hm hbound]
  simpa only [cc, collectedCtx, Ctx.lookupAmp, List.find?_cons, String.reduceEq,
    ↓reduceIte, Option.map_some, Option.getD_some] using!
    collect_prefix_vector F c v i hv hr α
      (fun p ↦ Ket.toVec gDefs (F + 1) (termCtx cc p) (v "dim") body)

/-- The reindexed family is exactly the parsed input assertion at its collected amplitude
assignment. No input-state equality is requested as a premise. -/
theorem input_reindexed (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) (α : Index → ℂ) :
    let cc := collectedCtx F c v i α
    Assertion.toVec gDefs (F + 1) cc (v "dim") input =
      ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
        α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") inputBody := by
  simpa only [Assertion.toVec, input_shape.2, envelope] using!
    envelope_reindexed F c v i hv hr α inputBody

/-- The same collected amplitudes give the complete coherent output family. -/
theorem output_reindexed (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) (α : Index → ℂ) :
    let cc := collectedCtx F c v i α
    Assertion.toVec gDefs (F + 1) cc (v "dim") output =
      ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
        α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") outputBody := by
  simpa only [Assertion.toVec, output_shape.2.1] using!
    envelope_reindexed F c v i hv hr α outputBody

/-- Consume the guarded source row on the coherent prefix family. Both admission and
the input equality are derived; only the actual gadget's contract remains conditional. -/
theorem step_from_contract (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires)
    (hparent : gPrimesReq.pre gDefs (F + 1) c) (α : Index → ℂ)
    (C : BaseCom (v "dim"))
    (hrow : underBinders gDefs (F + 1) gOnePrimeReq.binders (stepCtx c v i)
      (fun cc ↦ SProp'.holds gDefs (F + 1) cc gOnePrimeReq.requires →
        PreparedAt gOnePrimeReq gDefs (F + 1) cc (v "dim") C)) :
    let cc := collectedCtx F c v i α
    let ψ := ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
      α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") inputBody
    postHolds gDefs (F + 1) cc (v "dim") gOnePrimeReq.assumes gOnePrimeReq.ensures
      (BaseCom.c_eval C (ψ * ψᴴ)) := by
  let S := indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits")
  let β := collectAmplitude S α (prefixKey F c v i) (encode (2 ^ v "dim") (2 ^ v "m"))
  have hpre := one_prime_pre_of_primes F c v i hv hi hparent
  have hs : PreparedAt gOnePrimeReq gDefs (F + 1) (collectedCtx F c v i α) (v "dim") C :=
    hrow β (hpre β)
  have hout := hs (PreparedState gDefs (F + 1) (collectedCtx F c v i α) (v "dim") input)
    ⟨input, input_shape.1, rfl⟩
  simpa only [PreparedState, input_reindexed F c v i hv hr α] using! hout

/-- One full coherent transition, with the output's omitted records forgotten exactly
as specified by the existing ket assertion semantics. -/
theorem coherent_step_from_contract (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires)
    (hparent : gPrimesReq.pre gDefs (F + 1) c) (α : Index → ℂ)
    (C : BaseCom (v "dim"))
    (hrow : underBinders gDefs (F + 1) gOnePrimeReq.binders (stepCtx c v i)
      (fun cc ↦ SProp'.holds gDefs (F + 1) cc gOnePrimeReq.requires →
        PreparedAt gOnePrimeReq gDefs (F + 1) cc (v "dim") C)) :
    let cc := collectedCtx F c v i α
    let V := fun body ↦ ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
      α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") body
    let discard := restWires (v "dim") (Ket.wires gDefs (F + 1) cc output.ket)
    forgetRest (v "dim") discard (BaseCom.c_eval C (V inputBody * (V inputBody)ᴴ)) =
      forgetRest (v "dim") discard (V outputBody * (V outputBody)ᴴ) := by
  have hout := step_from_contract F c v i hv hi hr hparent α C hrow
  dsimp only at hout ⊢
  simp only [postHolds, input_shape.1, output_shape.1, output_shape.2.2,
    satisfiesKetStab] at hout
  change forgetRest _ _ _ = forgetRest _ _
    (Assertion.toVec gDefs (F + 1) (collectedCtx F c v i α) (v "dim") output *
      (Assertion.toVec gDefs (F + 1) (collectedCtx F c v i α) (v "dim") output)ᴴ) at hout
  rw [output_reindexed F c v i hv hr α] at hout
  exact hout

/-- A canonical parsed Hoare contract applies directly to the retained input state.
The omitted old records may be mixed or correlated; no pure preparation or unexplained
frame equality is supplied. The pre/post predicates are the reindexed source assertions. -/
theorem coherent_block_step_from_contract (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires)
    (hparent : gPrimesReq.pre gDefs (F + 1) c) (α : Index → ℂ)
    (C : BaseCom (v "dim"))
    (hrow : Block gOnePrimeReq gDefs (F + 1) (stepCtx c v i) (v "dim") C) :
    let cc := collectedCtx F c v i α
    let V := fun body ↦ ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
      α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") body
    let before := restWires (v "dim") (Ket.wires gDefs (F + 1) cc input.ket)
    let after := restWires (v "dim") (Ket.wires gDefs (F + 1) cc output.ket)
    Triple (fun ρ ↦ forgetRest (v "dim") before ρ =
        forgetRest (v "dim") before (V inputBody * (V inputBody)ᴴ)) C
      (fun ρ ↦ forgetRest (v "dim") after ρ =
        forgetRest (v "dim") after (V outputBody * (V outputBody)ᴴ)) := by
  let S := indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits")
  let β := collectAmplitude S α (prefixKey F c v i) (encode (2 ^ v "dim") (2 ^ v "m"))
  have hpre := one_prime_pre_of_primes F c v i hv hi hparent
  have hs : BlockAt gOnePrimeReq gDefs (F + 1) (collectedCtx F c v i α) (v "dim") C :=
    hrow β (hpre β)
  have hw : Assertion.asWriter input = none := rfl
  dsimp only
  intro ρ hρ
  have hin : AssertionHolds gDefs (F + 1) (collectedCtx F c v i α) (v "dim")
      gOnePrimeReq.assumes ρ := by
    simp only [AssertionHolds, postHolds, input_shape.1, hw, satisfiesKetStab]
    change forgetRest _ _ ρ = forgetRest _ _
      (Assertion.toVec gDefs (F + 1) (collectedCtx F c v i α) (v "dim") input *
        (Assertion.toVec gDefs (F + 1) (collectedCtx F c v i α) (v "dim") input)ᴴ)
    rw [input_reindexed F c v i hv hr α]
    exact hρ
  have hout := hs ρ hin
  simp only [AssertionHolds, postHolds, output_shape.1, output_shape.2.2,
    satisfiesKetStab] at hout
  change forgetRest _ _ _ = forgetRest _ _
    (Assertion.toVec gDefs (F + 1) (collectedCtx F c v i α) (v "dim") output *
      (Assertion.toVec gDefs (F + 1) (collectedCtx F c v i α) (v "dim") output)ᴴ) at hout
  rw [output_reindexed F c v i hv hr α] at hout
  exact hout

/-- Bind the step to gOnePrime resolved from the canonical parsed gadget environment.
The supplied contract includes successful lowering of that specific call. -/
theorem parsed_step_from_contract (F fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires)
    (hparent : gPrimesReq.pre gDefs (F + 1) c) (α : Index → ℂ)
    (hcontract : ∃ C : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt ResourceProof.gGadgets aenv fuel env
        (.call "gOnePrime" [.lit i, .lit (v "cb" + i * recordWidth v)] .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
      underBinders gDefs (F + 1) gOnePrimeReq.binders (stepCtx c v i)
        (fun cc ↦ SProp'.holds gDefs (F + 1) cc gOnePrimeReq.requires →
          PreparedAt gOnePrimeReq gDefs (F + 1) cc (v "dim") C)) :
    let cc := collectedCtx F c v i α
    let ψ := ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
      α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") inputBody
    ∃ C : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt ResourceProof.gGadgets aenv fuel env
        (.call "gOnePrime" [.lit i, .lit (v "cb" + i * recordWidth v)] .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
      postHolds gDefs (F + 1) cc (v "dim") gOnePrimeReq.assumes gOnePrimeReq.ensures
        (BaseCom.c_eval C (ψ * ψᴴ)) := by
  obtain ⟨C, hC, hrow⟩ := hcontract
  exact ⟨C, hC, step_from_contract F c v i hv hi hr hparent α C hrow⟩

/-- The canonical retained-state triple is bound to the actual parsed gadget call.
The contract bundle carries its lowering witness as well as its source Hoare row. -/
theorem parsed_block_step_from_contract (F fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hr : SProp'.holds gDefs (F + 1) c gPrimesReq.requires)
    (hparent : gPrimesReq.pre gDefs (F + 1) c) (α : Index → ℂ)
    (hcontract : ∃ C : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt ResourceProof.gGadgets aenv fuel env
        (.call "gOnePrime" [.lit i, .lit (v "cb" + i * recordWidth v)] .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
      Block gOnePrimeReq gDefs (F + 1) (stepCtx c v i) (v "dim") C) :
    let cc := collectedCtx F c v i α
    let V := fun body ↦ ∑ p ∈ indices (2 ^ v "dim") (2 ^ v "m") (2 ^ v "maskBits"),
      α p • Ket.toVec gDefs (F + 1) (termCtx cc (prefixKey F c v i p)) (v "dim") body
    let before := restWires (v "dim") (Ket.wires gDefs (F + 1) cc input.ket)
    let after := restWires (v "dim") (Ket.wires gDefs (F + 1) cc output.ket)
    ∃ C : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt ResourceProof.gGadgets aenv fuel env
        (.call "gOnePrime" [.lit i, .lit (v "cb" + i * recordWidth v)] .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
      Triple (fun ρ ↦ forgetRest (v "dim") before ρ =
          forgetRest (v "dim") before (V inputBody * (V inputBody)ᴴ)) C
        (fun ρ ↦ forgetRest (v "dim") after ρ =
          forgetRest (v "dim") after (V outputBody * (V outputBody)ᴴ)) := by
  obtain ⟨C, hC, hrow⟩ := hcontract
  exact ⟨C, hC, coherent_block_step_from_contract F c v i hv hi hr hparent α C hrow⟩

#verify_clean input_shape
#verify_clean output_shape
#verify_clean encode_injective
#verify_clean input_vector
#verify_clean output_vector
#verify_clean prefixKey_admitted
#verify_clean collect_prefix_vector
#verify_clean input_reindexed
#verify_clean output_reindexed
#verify_clean step_from_contract
#verify_clean coherent_step_from_contract
#verify_clean coherent_block_step_from_contract
#verify_clean parsed_block_step_from_contract
#verify_clean parsed_step_from_contract
end FormalRV.Audit.Gidney2025.HoarePrimeCoherentInput
