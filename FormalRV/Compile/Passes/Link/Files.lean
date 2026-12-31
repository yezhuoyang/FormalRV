import FormalRV.Compile.Passes.Certify.CertifyDistinctOne
import FormalRV.Compile.Passes.Link.Contract
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.Descent.Passes.SynthWitness

/-!
# Printed files mean the program they were compiled from

The two compilers are trusted with nothing: each file they print is compared with its source by
evaluation, and the theorems below say what a successful comparison proves.

* `PrintedFrom`: the `.qppm` file is what the rules give for the `.prog` file, at one parameter
  point.  Every field is decided by evaluation.
* `PrintedFrom.channel`: the `.qppm` program, read as a channel, agrees with the source on every
  observable on the data, on every input that is clean on the resource sites and records
  (`ChannelMeans`).
* `ChannelMeans.branches`: then so does the list of branches that the second compiler reads
  (`BranchesSumTo`).
* `LaidOutFrom.blocks`: then so does the printed `.qec` program that the layout rules give for the
  `.qppm` (`LaidOutFrom`), on the encoding of the input in a certified code block.

They cover the programs without a rotation to synthesize, for which the agreement is exact.
`Examples/DJ` applies them to three files on disk; the Python package applies them to the files a
user compiled.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.Descent.Passes FormalRV.Compile FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Layout FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog)
open scoped ComplexOrder

/-- The program `p` with the gadgets `lib` is the compilation of the source `c` with the gadgets
`gs`, and the rules cover the source at the parameter point `env`, `ae`, up to call depth `n`: `D`
data wires, then `b` resource sites, then `r` measurement records, then one workspace wire. -/
structure PrintedFrom (gs : GadgetEnv) (c : Circ) (lib : PPMGadgetEnv) (p : QParamPPMAST)
    (ae : ArrEnv) (env : VarEnv) (D b r n f F : Nat) : Prop where
  program : (compileK c).map printed = some p
  gadgets : compileGadgets gs = some lib
  closed : gadgetsOKB gs = true
  shifts : (rawShiftFree c && gs.all fun d ↦ rawShiftFree d.body) = true
  admitted : (dict c).map (fun R ↦ admitLB D ae (admitCallB gs D ae (synthOKB D ae) n)
    (synthOKB D ae) env 0 R) = some true
  fits : groundFit Synthesis.truncate lib f F ae D (D + b) (D + b + r) env p = some (b, r)
  rotations : (inst lib ae f env p).map (fun G ↦ G.all ReqFree) = some true

variable {gs : GadgetEnv} {c : Circ} {lib : PPMGadgetEnv} {p : QParamPPMAST} {ae : ArrEnv}
  {env : VarEnv} {D b r n f F : Nat}

/-- The program `p` denotes a channel that agrees with the source `c` on the data, exactly. -/
def ChannelMeans (gs : GadgetEnv) (c : Circ) (lib : PPMGadgetEnv) (p : QParamPPMAST) (ae : ArrEnv)
    (env : VarEnv) (D b r f F : Nat) : Prop :=
  ∃ actual Cs : BaseCom (D + b + r + 1),
    groundDenote Synthesis.truncate lib f F ae (D + b + r + 1) D (D + b) (D + b + r) env p =
      some actual ∧
    GAt gs ae (D + b + r + 1) env 0 c Cs ∧
    OCapsule (D + b + r + 1) D (D + b + r) (D + b) (D + b + r) actual (c_eval Cs) 0

/-- **The printed `.qppm` program means its source**, read as a channel, exactly on the data. -/
theorem PrintedFrom.channel (h : PrintedFrom gs c lib p ae env D b r n f F) :
    ChannelMeans gs c lib p ae env D b r f F := by
  obtain ⟨T, hT, hTp⟩ := Option.map_eq_some_iff.mp h.program
  have hg := h.gadgets
  rw [compileGadgets_raw] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hs := h.shifts
  rw [Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨-, hall⟩ := ground_endpoint_truncate gs L ae (D + b + r + 1) D b r D (D + b) (D + b + r)
    env c T (gadgetsOK_of_b h.closed) (libCompiled_raw gs L hL hs.2) hT hs.1 le_rfl le_rfl le_rfl
    (Nat.lt_succ_self _) n (fun R hR ↦ by
      have ha := h.admitted
      rw [hR, Option.map_some, Option.some.injEq] at ha
      exact admit_of_b gs n env 0 R ha)
  rw [hLp, hTp] at hall
  obtain ⟨actual, Cs, ε, G, hden, hinst, hε, hsrc, hcap⟩ := hall f F b r h.fits le_rfl le_rfl
  have hfree := h.rotations
  rw [hinst, Option.map_some, Option.some.injEq, List.all_eq_true] at hfree
  rw [budget_free _ G hfree] at hε
  obtain rfl : ε = 0 := le_antisymm hε hcap.error_nonneg
  exact ⟨actual, Cs, hden, hsrc, hcap⟩

/-- The wires of the comparison: `dc` data qubits among `lw` logical ones, `D` data wires of the
source (its qubits and records), and the sites and records of `PrintedFrom`. -/
abbrev filesLayout (lw dc D b r : Nat) : Link.Layout :=
  ⟨D + b + r + 1, lw, dc, D, D, D + b, D + b + r⟩

/-- The branches of the program `p` on the input `ρ` sum to `σ` on the data: `p` runs without error
as an instrument on `lw` logical qubits, and no observable on the data tells the sum of its branches
from `σ`. -/
def BranchesSumTo (lib : PPMGadgetEnv) (p : QParamPPMAST) (ae : ArrEnv) (env : VarEnv)
    (lw dc D b r f : Nat) (ρ σ : DensityMat (D + b + r + 1)) : Prop :=
  ∀ fuel, f ≤ fuel →
    ∃ S, eval (CanonicalPreparation.sourceLeaf dc lw) lib fuel { env := env, aenv := ae } p
        (input (filesLayout lw dc D b r) ρ) = .ok S ∧
      ∀ O : Square (D + b + r + 1), DObs D O →
        Matrix.trace (O * σ) = Matrix.trace (O * placed (filesLayout lw dc D b r) S)

/-- **The branches of a `.qppm` program mean the source when its channel does**, for a program that
the walk `link` accepts. -/
theorem ChannelMeans.branches {lw dc : Nat} (h : ChannelMeans gs c lib p ae env D b r f F)
    (hL : (filesLayout lw dc D b r).OK)
    (hshift : (shiftClean p && lib.all fun g ↦ shiftClean g.body) = true)
    (hwalk : ((inst lib ae f env p).bind fun G ↦
      link (filesLayout lw dc D b r) {} 0 (QParamPPMAST.seqAll G)).isSome = true) :
    ∃ Cs : BaseCom (D + b + r + 1), GAt gs ae (D + b + r + 1) env 0 c Cs ∧
      ∀ ρ : DensityMat (D + b + r + 1), ρ.PosSemidef → CleanStart (filesLayout lw dc D b r) ρ →
        BranchesSumTo lib p ae env lw dc D b r f ρ (c_eval Cs ρ) := by
  obtain ⟨actual, Cs, hC, hsrc, hcap⟩ := h
  obtain ⟨st', hw⟩ := Option.isSome_iff_exists.mp hwalk
  obtain ⟨G, hG, hlink⟩ := Option.bind_eq_some_iff.mp hw
  rw [Bool.and_eq_true, List.all_eq_true] at hshift
  refine ⟨Cs, hsrc, fun ρ hρ hclean fuel hf ↦ ?_⟩
  obtain ⟨S, hS, hO⟩ := groundDenote_branches (L := filesLayout lw dc D b r) hL hshift.2 hshift.1
    hG hlink hC hclean hf
  refine ⟨S, hS, fun O hD ↦ ?_⟩
  have hdc : dc ≤ D := hL.records
  have hpool : CleanOn (D + b + r + 1)
      (RegionComposition.pool (D + b + r) (D + b) (D + b + r)) ρ := by
    intro w hw
    rcases (RegionComposition.mem_pool _ _ _ _).mp hw with rfl | ⟨h1, h2⟩
    · exact hclean _ (by change dc ≤ D + b + r; omega) (Nat.lt_succ_self _)
    · exact hclean _ (by change dc ≤ w; omega) (by change w < D + b + r + 1; omega)
  have hle := hcap.lowering ρ hpool hρ O hD
  rw [zero_mul] at hle
  have heq := norm_le_zero_iff.mp hle
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at heq
  exact heq.symm.trans (hO O hD)

/-- The printed gadgets `qgs` and body `q` are the layout rules' output for the printed `.qppm`
program, for `cd` data blocks and `ca` ancilla blocks of `code`, and every operator of the body lies
on those blocks. -/
structure LaidOutFrom (code : CodeBlock) (cd ca : Nat) (fam : String) (π : Protocol)
    (lib : PPMGadgetEnv) (p : QParamPPMAST) (qgs : List Gadget) (q : Prog) (ae : ArrEnv)
    (env : VarEnv) (f : Nat) : Prop where
  rounds : 0 < π.rounds
  valid : validateProgram fam π code.stabs.length code.k lib p qgs q = true
  fuel : programFuel fam π code.stabs.length code.k lib p env ae ≤ f
  operands : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam lib p env ae f
    π.eligible = true
  body : qokB (codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd))
    (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs f
    (qenv { env := env, aenv := ae, base := 0 }) q = true

/-- The declared code's own model on `cd` data blocks and `ca` ancilla blocks. -/
noncomputable abbrev blocksModel {code : CodeBlock} (cert : CertifiedCodeBlock.Certificate code)
    (cd ca : Nat) : Model (Fin (2 ^ (code.n * (cd + ca)))) :=
  codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
    (encDeliver (BlockRegister.certificate cert.block (cd + ca)).matrix (code.k * cd) code.k)

/-- **The printed `.qec` program means the source when the branches of the `.qppm` do**: run on the
encoding of a clean input it ends without error, in branches that simulate logical branches whose
sum agrees with the source on every observable on the data. -/
theorem LaidOutFrom.blocks {code : CodeBlock} (cert : CertifiedCodeBlock.Certificate code)
    (hk : 0 < code.k) {cd ca : Nat} {fam : String} (hfam : fam ≠ "LogicalAncilla") {π : Protocol}
    {qgs : List Gadget} {q : Prog}
    (h : ∃ Cs : BaseCom (D + b + r + 1), GAt gs ae (D + b + r + 1) env 0 c Cs ∧
      ∀ ρ : DensityMat (D + b + r + 1), ρ.PosSemidef →
        CleanStart (filesLayout (code.k * (cd + ca)) (code.k * cd) D b r) ρ →
        BranchesSumTo lib p ae env (code.k * (cd + ca)) (code.k * cd) D b r f ρ (c_eval Cs ρ))
    (hq : LaidOutFrom code cd ca fam π lib p qgs q ae env f) :
    ∃ Cs : BaseCom (D + b + r + 1), GAt gs ae (D + b + r + 1) env 0 c Cs ∧
      ∀ ρ : DensityMat (D + b + r + 1), ρ.PosSemidef →
        CleanStart (filesLayout (code.k * (cd + ca)) (code.k * cd) D b r) ρ →
        ∀ r₀ y : Nat → Bool, ∃ Γ' S T,
          run (blocksModel cert cd ca) qgs f (qenv { env := env, aenv := ae, base := 0 }) q
              ⟨encoded (multiBlock cert cd ca fam)
                (input (filesLayout (code.k * (cd + ca)) (code.k * cd) D b r) ρ).quantum,
                r₀, y, .idle, fun _ _ ↦ false⟩ = .ok T ∧
          Layout.Sim (multiBlock cert cd ca fam) (qenv { env := env, aenv := ae, base := 0 })
            Γ' S T ∧
          ∀ O : Square (D + b + r + 1), DObs D O →
            Matrix.trace (O * c_eval Cs ρ) =
              Matrix.trace (O *
                placed (filesLayout (code.k * (cd + ca)) (code.k * cd) D b r) S) := by
  obtain ⟨Cs, hsrc, hb⟩ := h
  refine ⟨Cs, hsrc, fun ρ hρ hclean r₀ y ↦ ?_⟩
  obtain ⟨S, hS, hO⟩ := hb ρ hρ hclean f le_rfl
  obtain ⟨Γ', S', T, hS', hT, hsim⟩ := compile_sound_certified cert hk cd ca hfam hq.rounds hq.valid
    f env ae hq.fuel hq.operands hq.body
    (input (filesLayout (code.k * (cd + ca)) (code.k * cd) D b r) ρ).quantum
    (fun _ _ ↦ false) r₀ y
  rw [show (dataWiring (code.k * cd) (code.k * (cd + ca))).view
      (input (filesLayout (code.k * (cd + ca)) (code.k * cd) D b r) ρ).quantum = _ from
    dataWiring_input (L := filesLayout (code.k * (cd + ca)) (code.k * cd) D b r) ρ] at hS'
  obtain rfl : S' = S := Except.ok.inj (hS'.symm.trans hS)
  exact ⟨Γ', S', T, hT, hsim, hO⟩

#verify_clean PrintedFrom.channel
#verify_clean ChannelMeans.branches
#verify_clean LaidOutFrom.blocks

end FormalRV.Compile.Passes.Link
