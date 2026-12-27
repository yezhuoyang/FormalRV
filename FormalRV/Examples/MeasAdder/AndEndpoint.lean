import FormalRV.Examples.MeasAdder.Proof.ProgramRow
import FormalRV.Descent.Passes.CczLeaf.AndEndpoint
import FormalRV.Descent.Passes.CczLeaf.AndElim
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.QParamSpec.Hoare.Basis.BasisCover
import FormalRV.QParamPPM.Quarter.QuarterRotPin
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# The measured adder under the AND form, at two bits

The pass chain's endpoint for the Toffoli form `.andOpen` (`CliffordT.ground_endpoint_ct_and`),
instantiated on the gadget library of `MeasAdder.prog` and its program `maProgC`, the call
`gidneyAddMeasured(n, 3·n)`, at `n = 2`: the adder on the qubits `q[0, 6)` with its two measurement
records at `c[6, 8)`.  Every hypothesis is discharged by kernel evaluation:

- the body and the gadget library compile under `.andOpen` (`body_compiles`, `lib_compiles`), and
  S-AND takes the Toffoli of `gidneyFirst` (`gidneyFirst_takes_and`);
- the source library is well formed, and no source body uses a raw shift;
- the body is admitted to call depth 5 on 8 data wires;
- the artifact's footprint is 60 ancilla sites and 180 records;
- the instantiated artifact makes no synthesis request.

`measAdder_and_endpoint`: the compiled artifact denotes, under `groundDenote`, a channel that no
observable on the 8 data wires distinguishes, on every input clean on the used records, from the
channel of `Ci`, where the source executes to `Cs` and `Ci` is `Cs` with the measured reset of the
target in front of the Toffolis S-AND took (`AndRef`); the error is zero.

`measAdder_and_meets_spec`: the compiled artifact meets the row `maAndRow` in the approximate
sense (`ApproxSemanticAt`), with error zero, at every binder instance `a, b < 4`.  `maAndRow` is the
program row `measAdder` of `MeasAdder.prog` (`maMeasAdderReq`: `|a⟩`, `|b⟩` on the strided bands,
the carries at `|0⟩`) with every wire from `3·n` to `dim` at `|0⟩` added to its `assumes`; its
`ensures` is the row's.  The row as written leaves the records free, and with a record at `1` the
measured uncompute leaves a carry at `1`, so the source does not meet it on every valid state.  The
proof: the source's execution is the lowering `maProg_lower` pins; a valid state meeting the
`assumes` is the basis state `maG0 2 a b` (the `assumes` names every wire); the row's prepared
triple `measAdder_meets_its_spec` gives the `ensures`; and the two Toffoli targets, carries `2` and
`5`, are clean when their Toffolis run (`maFwd_clean`; the rest of the program has no Toffoli),
so the AND refinement has the source's channel there (`andRef_elim`, `endpoint_spec_and`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.MeasAdder.AndEndpoint

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame (satCells satisfiesWriter_iff_satCells writerCells_tensor
  cellsEq_ketE_stride cellsEq_ketConst_stride)
open FormalRV.QParamPPM.MeasureResetCore (SuppAt)
open FormalRV.QParamSpecPPM.Junk (CleanOn)
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open Matrix

/-- The parameter point. -/
def env : VarEnv := [("n", 2)]

/-- No array parameters. -/
def ae : ArrEnv := []

/-- The body the chain compiles under `.andOpen`. -/
def andBody : QParamPPMAST := (compileKW false .andOpen maProgC).getD .nop

/-- The library the chain compiles under `.andOpen`. -/
def andLib : PPMGadgetEnv := (compileGadgetsRawW false .andOpen maGadgets).getD []

/-- The first template of a program's first block. -/
def firstTmpl : TmplIR → Option Tmpl
  | .leaf (t :: _) :: _ => some t
  | _ => none

/-! ## The hypotheses, by evaluation -/

theorem body_compiles : compileKW false .andOpen maProgC = some andBody := by
  qppm_kernel_rfl

theorem lib_compiles : compileGadgetsRawW false .andOpen maGadgets = some andLib := by
  qppm_kernel_rfl

theorem gidneyFirst_takes_and :
    ((maGadgets.find? (·.name == "gidneyFirst")).bind (fun d ↦ dict d.body)).map
      (fun R ↦ firstTmpl (selectIRWith false .andOpen (mergeW .andOpen R))) =
      some (some (.andTel (.lit 0) (.lit 1) (.lit 2))) := by
  qppm_kernel_rfl

theorem gadgets_ok : gadgetsOKB maGadgets = true := by
  qppm_kernel_rfl

theorem shift_free :
    rawShiftFree maProgC = true ∧ maGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

theorem lib_dict : maGadgets.all (fun d ↦ (dict d.body).isSome && rawShiftFree d.body) = true := by
  qppm_kernel_rfl

theorem main_dict : (dict maProgC).isSome = true := by
  qppm_kernel_rfl

/-- Eight data wires, call depth 5. -/
theorem admitted :
    (dict maProgC).map (fun R ↦ admitLB 8 ae (admitCallB maGadgets 8 ae (synthOKB 8 ae) 5)
      (synthOKB 8 ae) env 0 R) = some true := by
  qppm_kernel_rfl

/-- 60 ancilla sites from 8, 180 records from 68, the parity workspace at 248. -/
theorem fits :
    groundFit (CliffordT.ctPolicy ae) (printedLib andLib) 100 100 ae 8 68 248 env
      (printed andBody) = some (60, 180) := by
  qppm_kernel_rfl

theorem request_free :
    (inst (printedLib andLib) ae 100 env (printed andBody)).map (fun G ↦ G.all ReqFree) =
      some true := by
  qppm_kernel_rfl

/-- The elaborated program is ground at fuel 24, so every larger fuel elaborates it the same way. -/
theorem ground24 :
    FormalRV.QParam.isGround (FormalRV.QParam.elabAt maGadgets ae 24 env maProgC) = true := by
  qppm_kernel_rfl

theorem hadm : ∀ R, dict maProgC = some R →
    AdmitL (AdmitCall maGadgets (SynthOK 8 ae) 8 ae 5) (SynthOK 8 ae) 8 ae env 0 R := by
  intro R hR
  have h := admitted
  rw [hR, Option.map_some, Option.some.injEq] at h
  exact admit_of_b maGadgets 5 env 0 R h

theorem hlib : LibCompiledW false .andOpen maGadgets andLib :=
  libCompiledW_raw false .andOpen maGadgets andLib lib_compiles
    (fun d hd ↦ List.all_eq_true.mp shift_free.2 d hd)

/-- **The endpoint of the AND form for the measured adder.** -/
theorem endpoint :
    EndpointR (CliffordT.ctPolicy ae) (CliffordT.ctEps ae) andLib ae 249 8 60 180 8 68 248
      (AndL maGadgets ae 249) env maProgC andBody :=
  CliffordT.ground_endpoint_ct_and false maGadgets andLib ae 249 8 60 180 8 68 248 env maProgC
    andBody (gadgetsOK_of_b gadgets_ok) hlib body_compiles shift_free.1 le_rfl le_rfl le_rfl
    (by norm_num) 5 hadm

/-! ## The endpoint -/

/-- **The measured adder compiled under `.andOpen` is an observable capsule, with error zero, for
an AND refinement of its source at `n = 2`.** -/
theorem measAdder_and_endpoint :
    ∃ (actual Cs Ci : BaseCom 249),
      groundDenote (CliffordT.ctPolicy ae) (printedLib andLib) 100 100 ae 249 8 68 248 env
        (printed andBody) = some actual ∧
      GAt maGadgets ae 249 env 0 maProgC Cs ∧ AndRef Cs Ci ∧
      OCapsule 249 8 248 68 (68 + 180) actual (c_eval Ci) 0 := by
  obtain ⟨-, hall⟩ := endpoint
  obtain ⟨actual, Ci, ε, Gp, hden, hinst, hε, ⟨Cs, hsrc, href⟩, hcap⟩ :=
    hall 100 100 60 180 fits le_rfl le_rfl
  have hfree := request_free
  rw [hinst, Option.map_some, Option.some.injEq, List.all_eq_true] at hfree
  rw [budget_free _ Gp hfree] at hε
  have h0 : ε = 0 := le_antisymm hε hcap.error_nonneg
  subst h0
  exact ⟨actual, Cs, Ci, hden, hsrc, href, hcap⟩

/-! ## The source's execution -/

/-- The lowered program at `n = 2` (`maProg_lower`). -/
noncomputable def maCs : BaseCom 249 :=
  Com.useq (maFwdCom 249 0 0) (Com.useq (maCasCom 249 0 (0+2)) (maRevComAt 249 0 0 (3*(0+2))))

/-- The source executes to its pinned lowering. -/
theorem gat_eq {Cs : BaseCom 249} (h : GAt maGadgets ae 249 env 0 maProgC Cs) : Cs = maCs := by
  obtain ⟨f, hf⟩ := h
  have h1 := hf (f + 24) (by omega) env
  rw [FormalRV.QParam.elab_ge_of_ground maGadgets ae 24 maProgC env ground24 (f + 24)
    (by omega)] at h1
  exact Option.some.inj (h1.symm.trans (maProg_lower 249 0))

/-! ## The two Toffoli targets are clean -/

/-- **The forward sweep finds both carries clean**: `gidneyFirst`'s Toffoli writes carry `2`, and
`gidneyLast 1`'s writes carry `5`, which nothing before it touches. -/
theorem maFwd_clean : CleanTriple [2, 5] (maFwdCom 249 0 0) [] := by
  show CleanTriple [2, 5] (Com.useq (Com.useq Com.cskip (fpCell 249 0 0)) (glCell 249 0 1)) []
  refine CleanTriple.useq (Z₁ := [5])
    (CleanTriple.useq (Z₁ := [2, 5]) (CleanTriple.skip (fun _ h ↦ h)) ?_) ?_
  · exact (CleanTriple.ccx (Z' := [5]) (by decide) (by decide)).useq
      ((CleanTriple.cnot (Z' := [5]) (by decide)).useq (CleanTriple.cnot (by decide)))
  · exact (CleanTriple.ccx (Z' := []) (by decide) (by decide)).useq
      (CleanTriple.cnot (by decide))

/-- The cascade and the reverse sweep have no Toffoli. -/
theorem maRest_noCcx :
    NoCcx (Com.useq (maCasCom 249 0 (0+2)) (maRevComAt 249 0 0 (3*(0+2))) : BaseCom 249) := by
  simp [NoCcx, maCasCom, maRevComAt, maLastRevComAt, maFirstRevComAt, relCom, fixCom,
    List.range_succ, X_ne_CCX, H_ne_CCX, CNOT_ne_CCX, controlled_Rz_ne_CCX]

/-! ## The row with every wire named -/

/-- The `assumes` writer of `measAdder` with every wire from `3·n` to `dim` at `|0⟩`. -/
def maAndAssumesW : Writer :=
  (((Writer.ketE (.var "a") (maBand 0)).tensor (Writer.ketE (.var "b") (maBand 1))).tensor
    (Writer.ketConst false (maBand 2))).tensor
    (Writer.ketConst false (Band.range Space.q (SExpr.mul (.lit 3) (.var "n")) (SExpr.var "dim")))

/-- **The row**: `measAdder`'s, with every wire from `3·n` to `dim` at `|0⟩` in its `assumes`. -/
def maAndRow : SpecBlock := { maMeasAdderReq with assumes := some { ket := .w maAndAssumesW } }

/-- The context of a binder instance. -/
def cc (c0 : Ctx) (av bv : Nat) : Ctx :=
  (c0.withVar "a" ((av : Nat) : ℂ)).withVar "b" ((bv : Nat) : ℂ)

section Row

variable (F : Nat) (c0 : Ctx) (hn : c0.lookupVar "n" = ((2 : Nat) : ℂ))
  (hd : c0.lookupVar "dim" = ((249 : Nat) : ℂ)) (av bv : Nat)

include hn in
theorem cc_n : (cc c0 av bv).lookupVar "n" = ((2 : Nat) : ℂ) := by
  simpa [cc, Ctx.withVar, Ctx.lookupVar] using! hn

include hd in
theorem cc_dim : (cc c0 av bv).lookupVar "dim" = ((249 : Nat) : ℂ) := by
  simpa [cc, Ctx.withVar, Ctx.lookupVar] using! hd

theorem cc_a : (cc c0 av bv).lookupVar "a" = ((av : Nat) : ℂ) := by
  simp [cc, Ctx.withVar, Ctx.lookupVar]

theorem cc_b : (cc c0 av bv).lookupVar "b" = ((bv : Nat) : ℂ) := by
  simp [cc, Ctx.withVar, Ctx.lookupVar]

include hn in
theorem cc_W : SExpr.evalF maDefs F (cc c0 av bv) (SExpr.mul (.lit 3) (.var "n")) =
    ((3 * 2 : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ 3 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (cc_n c0 hn av bv))

include hn in
/-- The `assumes` of `measAdder` writes the basis state `maG0 2 a b`. -/
theorem basis_ma : basisOf maDefs F (cc c0 av bv)
    (((Writer.ketE (.var "a") (maBand 0)).tensor (Writer.ketE (.var "b") (maBand 1))).tensor
      (Writer.ketConst false (maBand 2))) (fun _ => false) = maG0 2 av bv := by
  have hW := cc_W F c0 hn av bv
  simp only [basisOf, maBand_wires F (cc c0 av bv) 2 0 (by omega) (by omega) hW,
    maBand_wires F (cc c0 av bv) 2 1 (by omega) (by omega) hW,
    maBand_wires F (cc c0 av bv) 2 2 (by omega) (by omega) hW,
    valN_toN (valN_var _ _ _ _ _ (cc_a c0 av bv)), valN_toN (valN_var _ _ _ _ _ (cc_b c0 av bv)),
    maG0]

include hn hd in
/-- **The row's `assumes` pins a valid state**: it is the basis state `maG0 2 a b`. -/
theorem pins (ρ : DensityMat 249) (hv : ValidState ρ)
    (h : satisfiesWriter maDefs F (cc c0 av bv) 249 maAndAssumesW ρ) :
    ρ = f_to_vec 249 (maG0 2 av bv) * (f_to_vec 249 (maG0 2 av bv))ᴴ := by
  have hc : satCells 249 (writerCells maDefs F (cc c0 av bv) maAndAssumesW) ρ :=
    (satisfiesWriter_iff_satCells maDefs F _ 249 maAndAssumesW rfl ρ).mp h
  refine valid_satCells_cover _ _ ?_ hv hc
  have hW := cc_W F c0 hn av bv
  have hR : Band.wires maDefs F (cc c0 av bv)
      (Band.range Space.q (SExpr.mul (.lit 3) (.var "n")) (SExpr.var "dim")) =
      strideWires 6 1 (249 - 6) :=
    wires_range_q maDefs F _ _ _ 6 249 hW (valN_var _ _ _ _ _ (cc_dim c0 hd av bv))
  intro q hq
  simp only [maAndAssumesW, writerCells_tensor,
    cellsEq_ketE_stride maDefs F _ _ _ 0 3 2 av
      (maBand_wires F (cc c0 av bv) 2 0 (by omega) (by omega) hW)
      (valN_toN (valN_var _ _ _ _ _ (cc_a c0 av bv))),
    cellsEq_ketE_stride maDefs F _ _ _ 1 3 2 bv
      (maBand_wires F (cc c0 av bv) 2 1 (by omega) (by omega) hW)
      (valN_toN (valN_var _ _ _ _ _ (cc_b c0 av bv))),
    cellsEq_ketConst_stride maDefs F _ false _ 2 3 2
      (maBand_wires F (cc c0 av bv) 2 2 (by omega) (by omega) hW),
    cellsEq_ketConst_stride maDefs F _ false _ 6 1 (249 - 6) hR, List.mem_append, List.mem_map,
    List.mem_range]
  by_cases h6 : q < 6
  · obtain ⟨i, hi, rfl | rfl | rfl⟩ : ∃ i, i < 2 ∧ (q = 3 * i ∨ q = 3 * i + 1 ∨ q = 3 * i + 2) :=
      ⟨q / 3, by omega, by omega⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, by simp [maG0_read 2 av bv i hi]⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, by simp [maG0_tgt 2 av bv i hi]; omega⟩))
    · exact Or.inl (Or.inr ⟨i, hi, by simp [maG0_carry 2 av bv i]; omega⟩)
  · exact Or.inr ⟨q - 6, by omega, by simp [maG0_high 2 av bv q (by omega)]; omega⟩

include hn hd in
/-- **The source meets the row** at every binder instance `a, b < 4`. -/
theorem source_semantic (hav : av < 4) (hbv : bv < 4) (Cs : BaseCom 249)
    (hCs : GAt maGadgets ae 249 env 0 maProgC Cs) :
    SemanticAt maAndRow maDefs F (cc c0 av bv) 249 Cs := by
  have e := gat_eq hCs
  have htri := measAdder_meets_its_spec F c0 249 0 hn (by norm_num) maCs (maProg_lower 249 0)
  rw [specTriple_eq_runPost, measAdder_binders] at htri
  have hp0 : toN (SExpr.evalF maDefs F c0 (SExpr.pow (.lit 2) (.var "n"))) = 4 :=
    valN_toN (valN_pow _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
  have hp1 : toN (SExpr.evalF maDefs F (c0.withVar "a" ((av : Nat) : ℂ))
      (SExpr.pow (.lit 2) (.var "n"))) = 4 :=
    valN_toN (valN_pow _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hn)))
  have hrun : runPost maDefs F (cc c0 av bv) 249 maMeasAdderReq.assumes maMeasAdderReq.ensures
      maCs := htri av (by rw [hp0]; exact hav) bv (by rw [hp1]; exact hbv)
  rw [measAdder_assumes, measAdder_ensures] at hrun
  have hpre : Ket.toVec maDefs F (cc c0 av bv) 249
      (.w (((Writer.ketE (.var "a") (maBand 0)).tensor (Writer.ketE (.var "b") (maBand 1))).tensor
        (Writer.ketConst false (maBand 2)))) = f_to_vec 249 (maG0 2 av bv) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl, basis_ma F c0 hn av bv]
  have hens : satisfiesWriter maDefs F (cc c0 av bv) 249
      (((Writer.ketE (.var "a") (maBand 0)).tensor
        (Writer.ketE (SExpr.mod (SExpr.add (.var "a") (.var "b"))
          (SExpr.pow (.lit 2) (.var "n"))) (maBand 1))).tensor
        (Writer.ketConst false (maBand 2)))
      (c_eval maCs (f_to_vec 249 (maG0 2 av bv) * (f_to_vec 249 (maG0 2 av bv))ᴴ)) := by
    have h := hrun
    simp only [runPost, Assertion.toVec, Assertion.asWriter] at h
    rwa [hpre] at h
  have htr : FormalRV.Descent.Passes.TracePres Cs :=
    source_tracePres 8 (by norm_num) (gadgetsOK_of_b gadgets_ok)
      (fun g d hd ↦ by
        have h := List.all_eq_true.mp lib_dict d (List.mem_of_find?_eq_some hd)
        simp only [Bool.and_eq_true] at h
        exact ⟨Option.isSome_iff_exists.mp h.1, h.2⟩)
      5 env maProgC shift_free.1 hadm (Option.isSome_iff_exists.mp main_dict) hCs
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, measAdder_ensures, rfl⟩, fun ρ hρ ↦ ?_⟩
  obtain ⟨hv, hA, -⟩ := hρ
  have hsat : satisfiesWriter maDefs F (cc c0 av bv) 249 maAndAssumesW ρ := hA
  have hρ0 := pins F c0 hn hd av bv ρ hv hsat
  subst hρ0 e
  refine ⟨⟨c_eval_psd_preserving maCs _ hv.1, (htr _).trans hv.2⟩, ⟨?_, ?_⟩, ?_⟩
  · show postHolds maDefs F (cc c0 av bv) 249 maMeasAdderReq.ensures maMeasAdderReq.ensures _
    rw [measAdder_ensures]
    exact hens
  · show (match maMeasAdderReq.ensures with
      | some assertion => cregHolds maDefs F (cc c0 av bv) 249 _ assertion.creg
      | none => False)
    rw [measAdder_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · have ho : maMeasAdderReq.outcomes = .none := rfl
    show outcomesHolds maDefs F (cc c0 av bv) 249 _ maMeasAdderReq.outcomes
    rw [ho]
    trivial

include hn hd in
/-- **The clean-target premise**: on every valid input meeting the row's `assumes`, the Toffoli
targets of the source's execution are clean. -/
theorem source_clean (Cs : BaseCom 249) (hCs : GAt maGadgets ae 249 env 0 maProgC Cs) :
    CcxClean (fun ρ ↦ ValidState ρ ∧
      StateAssertionHolds maDefs F (cc c0 av bv) 249 maAndRow.assumes ρ) Cs := by
  rw [gat_eq hCs]
  have hS : ∀ ρ : DensityMat 249, (ValidState ρ ∧
      StateAssertionHolds maDefs F (cc c0 av bv) 249 maAndRow.assumes ρ) →
      CleanOn 249 [2, 5] ρ := by
    rintro ρ ⟨hv, hA, -⟩
    rw [pins F c0 hn hd av bv ρ hv hA]
    intro w hw
    have hw' : w = 2 ∨ w = 5 := by simpa using! hw
    have h := FormalRV.QParamPPM.QuarterRotPin.suppAt_f_to_vec_outer 249 w (by omega)
      (maG0 2 av bv)
    rcases hw' with rfl | rfl
    · rwa [maG0_carry 2 av bv 0] at h
    · rwa [maG0_carry 2 av bv 1] at h
  exact ⟨maFwd_clean.ccxClean hS, ccxClean_of_noCcx _ _ maRest_noCcx⟩

include hn hd in
/-- **The measured adder compiled under `.andOpen` meets the row `maAndRow`** at `n = 2`, at every
binder instance `a, b < 4`, with error zero: on every valid input meeting the `assumes` and clean
on the artifact's records, its output is a state that no observable on the 8 data wires tells
apart from a valid state meeting the `ensures`. -/
theorem measAdder_and_meets_spec (hav : av < 4) (hbv : bv < 4) :
    ∃ actual : BaseCom 249,
      groundDenote (CliffordT.ctPolicy ae) (printedLib andLib) 100 100 ae 249 8 68 248 env
        (printed andBody) = some actual ∧
      ApproxSemanticAt maAndRow maDefs F (cc c0 av bv) 249 8 (pool 248 68 (68 + 180)) 0 actual := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := endpoint_spec_and endpoint
    (source_semantic F c0 hn hd av bv hav hbv) (source_clean F c0 hn hd av bv) 100 100 60 180 fits
    le_rfl le_rfl
  have hfree := request_free
  rw [hinst, Option.map_some, Option.some.injEq, List.all_eq_true] at hfree
  rw [budget_free _ Gp hfree] at hε
  exact ⟨actual, hden, happ.mono hε⟩

end Row

#verify_clean gidneyFirst_takes_and
#verify_clean measAdder_and_endpoint
#verify_clean source_semantic
#verify_clean source_clean
#verify_clean measAdder_and_meets_spec

end FormalRV.Examples.MeasAdder.AndEndpoint
