import FormalRV.Compile.Passes.Link.Program
import FormalRV.Compile.Passes.Certify.Certify

/-!
# A source contract at the compiled `.qec` program

The first compiler carries the contract of a `.prog` program to its `.qppm` program; the second
proves that a validated `.qec` program simulates the branches of that `.qppm` program.
`contract_carry` joins the two at the branches: whatever a second theorem says of the branches that
start from the instrument's input, it says of branches that meet the source's contract.
`compiled_contract` and `compiled_contract_hygienic` are the joined statements for one certified
code block, as `Certify` states them.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.QParamPPM.CczTeleport (rv)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Descent.Passes
open FormalRV.Compile
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.Passes.Layout (dataWiring)

variable {L : Layout}

/-- The instrument's input is already read off the data wires. -/
theorem dataWiring_input (ρ : DensityMat L.dim) :
    (dataWiring L.dc L.lw).view (input L ρ).quantum = (input L ρ).quantum := by
  show (dataWiring L.dc L.lw).view ((dataIn L).view (rv L.dim ρ)) = (dataIn L).view (rv L.dim ρ)
  rw [view_comp, show Wiring.comp (dataWiring L.dc L.lw) (dataIn L) = dataIn L from ?_]
  refine Wiring.ext (funext fun e ↦ ?_)
  simp only [Wiring.comp, dataIn, dataWiring]
  split
  · rename_i h; simp [h.1]
  · rfl

/-- What the first compiler proves of the emitted channel, with everything the comparison of the two
meanings asks of the program.  All but `spec` is decided by evaluation at a parameter point. -/
structure Emitted (L : Layout) (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (f F : Nat)
    (ae : ArrEnv) (env : VarEnv) (p : QParamPPMAST) (b : SpecBlock) (de : DefEnv) (fl : Nat)
    (ctx : Ctx) (r : Nat) (ε : ℝ) : Prop where
  layout : L.OK
  gadgets : ∀ g ∈ genv, shiftClean g.body = true
  body : shiftClean p = true
  records : L.mb + r ≤ L.dim
  walk : ∃ G st', inst genv ae f env p = some G ∧ link L {} 0 (QParamPPMAST.seqAll G) = some st'
  spec : ∃ C, groundDenote policy genv f F ae L.dim L.ab L.mb L.ma env p = some C ∧
    ApproxSemanticAt b de fl ctx L.dim L.D
      (FormalRV.QParamSpecPPM.RegionComposition.pool L.ma L.mb (L.mb + r)) ε C

variable {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv} {env : VarEnv}
  {p : QParamPPMAST} {b : SpecBlock} {de : DefEnv} {fl : Nat} {ctx : Ctx} {r : Nat} {ε : ℝ}

/-- **A contract carried through a statement about branches.** -/
theorem contract_carry (hE : Emitted L policy genv f F ae env p b de fl ctx r ε)
    {ρ : DensityMat L.dim} (hv : ValidState ρ)
    (ha : StateAssertionHolds de fl ctx L.dim b.assumes ρ)
    (hρ : CleanStart L ρ) {fuel : Nat} (hf : f ≤ fuel) {α β : Type*}
    {A : α → List (State (Density L.lw)) → β → Prop}
    (h : ∃ Γ S T, eval (CanonicalPreparation.sourceLeaf L.dc L.lw) genv fuel
    { env := env, aenv := ae } p
        ⟨(dataWiring L.dc L.lw).view (input L ρ).quantum, fun _ _ ↦ false⟩ = .ok S ∧ A Γ S T) :
    ∃ Γ S T, A Γ S T ∧ ∃ σ, ValidState σ ∧ SemanticPost b de fl ctx L.dim σ ∧
      DClose L.D ε (placed L S) σ := by
  obtain ⟨G, st', hG, hlink⟩ := hE.walk
  obtain ⟨C, hC, hspec⟩ := hE.spec
  obtain ⟨S, σ, h1, h2⟩ :=
    contract_branches hE.layout hE.gadgets hE.body hG hlink hC hE.records hspec
    hv ha hρ hf
  obtain ⟨Γ, S', T, h3, h4⟩ := h
  rw [dataWiring_input] at h3
  have : S' = S := Except.ok.inj (h3.symm.trans h1)
  subst this
  exact ⟨Γ, S', T, h4, σ, h2⟩

/-! ## One certified code block -/

open FormalRV.Compile.Passes.Select FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Env run codeModel)
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog)

/-- The channel's layout for a register of `cd` data blocks and `ca` ancilla blocks of `code`. -/
abbrev blockLayout (code : CodeBlock) (cd ca dim D ab mb ma : Nat) : Link.Layout :=
  ⟨dim, code.k * (cd + ca), code.k * cd, D, ab, mb, ma⟩

/-- **The compiled `.qec` program meets the source's contract.**  A printed `.qppm` program that
meets a specification up to `ε`, and a printed `.qec` program that `validateProgram` accepts for it,
run on the encoding of a clean input meeting `assumes`: the physical branches `T` simulate branches
`S` whose sum, on data and records, is within `ε` of a state meeting `ensures` and `outcomes`. -/
theorem compiled_contract {code : CodeBlock} (c : CertifiedCodeBlock.Certificate code)
    (hk : 0 < code.k) (cd ca : Nat) {dim D ab mb ma : Nat} {fam : String}
    (hfam : fam ≠ "LogicalAncilla") {π : Protocol} (hR : 0 < π.rounds) {qgs : List Gadget}
    {body : Prog}
    (hE : Emitted (blockLayout code cd ca dim D ab mb ma) policy genv f F ae env p b de fl ctx r ε)
    (hvalid : validateProgram fam π code.stabs.length code.k genv p qgs body = true)
    {fuel : Nat} (hf : f ≤ fuel)
    (hfuel : programFuel fam π code.stabs.length code.k genv p env ae ≤ fuel)
    (hops : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam genv p env ae fuel π.eligible =
    true) (hq : qokB (codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd))
      (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs fuel
      (qenv { env := env, aenv := ae, base := 0 }) body = true)
    {ρ : DensityMat dim} (hv : ValidState ρ) (ha : StateAssertionHolds de fl ctx dim b.assumes ρ)
    (hρ : CleanStart (blockLayout code cd ca dim D ab mb ma) ρ) (r₀ y : Nat → Bool) :
    ∃ Γ' S T,
      (run (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
            (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k))
          qgs fuel (qenv { env := env, aenv := ae, base := 0 }) body
          ⟨encoded (multiBlock c cd ca fam)
            (input (blockLayout code cd ca dim D ab mb ma) ρ).quantum,
            r₀, y, .idle, fun _ _ ↦ false⟩ = .ok T ∧
        Layout.Sim (multiBlock c cd ca fam) (qenv { env := env, aenv := ae, base := 0 }) Γ' S T) ∧
      ∃ σ, ValidState σ ∧ SemanticPost b de fl ctx dim σ ∧
        DClose D ε (placed (blockLayout code cd ca dim D ab mb ma) S) σ :=
  contract_carry hE hv ha hρ hf (compile_sound_certified c hk cd ca hfam hR hvalid fuel env ae hfuel
    hops hq (input (blockLayout code cd ca dim D ab mb ma) ρ).quantum (fun _ _ ↦ false) r₀ y)

/-- **The same through the export's renaming**: the `.qec` program is laid out from the renamed
source, and the contract is that of the program as written. -/
theorem compiled_contract_hygienic {code : CodeBlock} (c : CertifiedCodeBlock.Certificate code)
    (hk : 0 < code.k) (cd ca : Nat) {dim D ab mb ma : Nat} {fam : String}
    (hfam : fam ≠ "LogicalAncilla") {π : Protocol} (hR : 0 < π.rounds) {h : Hygiene.Header}
    {qgs : List Gadget} {body : Prog}
    (hE : Emitted (blockLayout code cd ca dim D ab mb ma) policy genv f F ae env p b de fl ctx r ε)
    (hvalid : validateHygienic fam π code.stabs.length code.k h genv p qgs body = true)
    {fuel : Nat} (hf : f ≤ fuel)
    (hfuel : programFuel fam π code.stabs.length code.k (hygienic h genv p).1
    (hygienic h genv p).2 env ae ≤ fuel)
    (hops : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam (hygienic h genv p).1
      (hygienic h genv p).2 env ae fuel π.eligible = true)
    (hq : qokB (codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd))
      (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs fuel
      (qenv { env := env, aenv := ae, base := 0 }) body = true)
    {ρ : DensityMat dim} (hv : ValidState ρ) (ha : StateAssertionHolds de fl ctx dim b.assumes ρ)
    (hρ : CleanStart (blockLayout code cd ca dim D ab mb ma) ρ) (r₀ y : Nat → Bool) :
    ∃ Γ' S T,
      (run (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
            (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k))
          qgs fuel (qenv { env := env, aenv := ae, base := 0 }) body
          ⟨encoded (multiBlock c cd ca fam)
            (input (blockLayout code cd ca dim D ab mb ma) ρ).quantum,
            r₀, y, .idle, fun _ _ ↦ false⟩ = .ok T ∧
        Layout.Sim (multiBlock c cd ca fam) (qenv { env := env, aenv := ae, base := 0 }) Γ' S T) ∧
      ∃ σ, ValidState σ ∧ SemanticPost b de fl ctx dim σ ∧
        DClose D ε (placed (blockLayout code cd ca dim D ab mb ma) S) σ :=
  contract_carry hE hv ha hρ hf
    (compile_sound_certified_hygienic c hk cd ca hfam hR hvalid fuel env ae
    hfuel hops hq (input (blockLayout code cd ca dim D ab mb ma) ρ).quantum (fun _ _ ↦ false) r₀ y)

#verify_clean contract_carry
#verify_clean compiled_contract
#verify_clean compiled_contract_hygienic

end FormalRV.Compile.Passes.Link
