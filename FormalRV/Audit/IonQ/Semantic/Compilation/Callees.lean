import FormalRV.Audit.IonQ.Semantic.Compilation.EndToEnd
import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Top
import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Top
import FormalRV.Descent.Passes.Ground.GroundLowers
import FormalRV.Descent.Passes.Ground.GroundFresh
import FormalRV.Descent.Passes.MapInline.MapInlineExec

/-!
# The two callees' lowerings: trace, records, controls

The program's proof takes the lowerings of its two callees as windows
(`Composition/Contracts.IqWindows`).  This module proves what the readout argument uses of them
on every input (`Contracts.WinOK`), at every parameter point meeting the row's `requires`:

* `calls_contracts`: the call of the first lookup and the call of each point addition meet their
  callees' admission contracts, with the quantum width `iqQ` and any data width from `iqR0` on.
  `iqR0` is the readout's first record: the callees' records end where the readout's begin.
* Each call is therefore admitted (`Admission/Top.libK`), eventually lowers in the inlined library
  (`GroundLowers.callLowers`), to a command that preserves trace (`GroundChannel.callTracePres`)
  and acts below `iqR0` (`GroundFresh.callFreshAbove`).
* `calls_control`: for each exponent window wire `q`, the two calls meet their callees' control
  contracts (`Control/Contracts.KC`): `q` is an address wire of the lookup, off its ancillas and
  its outputs.  So the command's channel commutes with the basis projectors of `q`
  (`call_ctl`, from `Control/Top.libKC` and `GroundControl.callChanPar`): the command reads `q` as
  a control (`Blocks/ControlChannel.readsAsControl_of_chan`).
* A call with literal arguments is unchanged by map inlining (`mapInline_lit`), so that command
  is the one the source library lowers the call to (`MapInlineSound.mapInline_gAt`), and the run
  of the call on words in the authored library, its placed calls run through their maps, is its
  run in the inlined library (`lit_exec`, from `MapInlineExec.mapInline_exec`).

`iq_windows_ok`: both callees lower to windows meeting `WinOK`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Descent.Passes.MapInline
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets iqProgram)
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqRb iqXw iqAnc iqCtl firstCall addCall IqWindows
  WinWF WinCtl WinOK)
open FormalRV.Audit.Shared.Semiclassical (readsAsControl_of_chan)
open FormalRV.QParamSpec.Hoare (ChanPar)

/-! ## The two calls meet their callees' contracts -/

section Contracts

variable (D : Nat) (ae : ArrEnv)

set_option maxHeartbeats 4000000 in
/-- **The two callees' call sites meet their contracts**, at every parameter point whose values
meet the clauses of the row's `requires`, with quantum width `iqQ` and a data width covering the
callees' records (`iqR0 ≤ D`). -/
theorem calls_contracts (u : String → Nat) (env : VarEnv)
    (hu : ∀ s, (GExpr.var s).eval env ae = u s) (A : IqAdm u) (hD : iqR0 u ≤ D) :
    CallKP iqInlinedLit ae (K (iqQ u) D) (u "w0" + u "wWin" + 21) "iqQrom2"
        ([u "w0", u "nb", iqXw u, iqAnc u, u "nb" + 1, 0, iqCtl u, 0, 0, iqQ u].map GExpr.lit)
        MapExpr.idM env 0 ∧
      ∀ m < u "nWin",
        CallKP iqInlinedLit ae (K (iqQ u) D) (u "w0" + u "wWin" + 21) "iqAffineAdd"
          ([m, 2 ^ u "w0" + m * 2 ^ u "wWin", iqQ u + (2 ^ u "w0" - 1 + m * u "bAff")].map
            GExpr.lit) MapExpr.idM env 0 := by
  have hu : ∀ s, (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    fun s ↦ by simpa [nexpr_eval] using! hu s
  obtain ⟨nb4, even, kap1, kapHalf, del1, delHalf, tau3, tauFit, d1, d2, d3, d4, dFit, hw2, gw,
    gwFit, gG2, tr1, trFit, mKap, mRho, mGw, mG, shrink, tape, w2, ww, hb1, hb2, bSq, bAff⟩ := A
  have hb3 := sq_budget _ _ _ _ _ _ _ even bSq
  have hb4 := aff_budget _ _ _ _ _ _ _ _ _ bAff
  simp only [lenSqLow, lenSqHigh, lenSqCross, lenAffine] at hb3 hb4
  clear bSq bAff
  have hp0 := Nat.one_le_two_pow (n := u "w0")
  have hR : Rcd (3 * u "nb" + 10 + 2 * u "gM" + 2 * u "w0" +
      (2 ^ u "w0" - 1 + u "nWin" * u "bAff") ≤ D) := ⟨hD⟩
  obtain ⟨Q, hL⟩ : ∃ Q, Q = 3 * u "nb" + 10 + 2 * u "gM" + 2 * u "w0" := ⟨_, rfl⟩
  have hQD : Q ≤ D := by
    have := hR.out
    omega
  simp only [iqXw, iqAnc, iqCtl]
  rw [show iqQ u = Q from hL.symm]
  clear hD
  refine ⟨?_, fun m hm ↦ ?_⟩
  · callk <;> (try simp only [hu]) <;> (repeat' (first | apply And.intro | intro))
    all_goals (first
      | (clear hb1 hb2 hb3 hb4; omega)
      | (clear hb1 hb2 hb3 hb4
         refine Nat.le_trans ?_ (Nat.add_le_add_right hR.out 1)
         omega))
  · have F1 := mul_succ_le m (u "nWin") (u "bAff") hm
    callk <;> (try simp only [hu]) <;> (repeat' (first | apply And.intro | intro))
    all_goals (first
      | (show _ ≤ u "bRec"; clear * - hb1; omega)
      | (show _ ≤ u "bRpl"; clear * - hb2; omega)
      | (show _ ≤ u "bSq"; clear * - hb3; omega)
      | (show _ ≤ u "bAff"; clear * - hb4; omega)
      | (clear hL hb1 hb2 hb3 hb4 F1; omega)
      | (clear hb1 hb2 hb3 hb4; refine Nat.le_trans ?_ hR.out; omega)
      | (clear hb1 hb2 hb3 hb4; omega))

/-- The same at a parameter point given but for `dim` and the loop's binder `m`, which neither
callee reads. -/
theorem calls_contracts_of (v : String → Nat) (env : VarEnv)
    (hv : ∀ s, s ≠ "dim" → s ≠ "m" → (GExpr.var s).eval env ae = v s) (A : IqAdm v)
    (hD : iqR0 v ≤ D) :
    CallKP iqInlinedLit ae (K (iqQ v) D) (v "w0" + v "wWin" + 21) "iqQrom2"
        ([v "w0", v "nb", iqXw v, iqAnc v, v "nb" + 1, 0, iqCtl v, 0, 0, iqQ v].map GExpr.lit)
        MapExpr.idM env 0 ∧
      ∀ m < v "nWin",
        CallKP iqInlinedLit ae (K (iqQ v) D) (v "w0" + v "wWin" + 21) "iqAffineAdd"
          ([m, 2 ^ v "w0" + m * 2 ^ v "wWin", iqQ v + (2 ^ v "w0" - 1 + m * v "bAff")].map
            GExpr.lit) MapExpr.idM env 0 := by
  have hu : ∀ s, (GExpr.var s).eval env ae =
      (fun s ↦ if s = "dim" ∨ s = "m" then (GExpr.var s).eval env ae else v s) s := by
    intro s
    by_cases hs : s = "dim" ∨ s = "m"
    · simp only [hs, ite_true]
    · simp only [hs, ite_false]
      exact hv s (fun h ↦ hs (Or.inl h)) (fun h ↦ hs (Or.inr h))
  have A' : IqAdm (fun s ↦ if s = "dim" ∨ s = "m" then (GExpr.var s).eval env ae else v s) :=
    ⟨A.nb4, A.even, A.kap1, A.kapHalf, A.del1, A.delHalf, A.tau3, A.tauFit, A.d1, A.d2, A.d3, A.d4,
      A.dFit, A.hw2, A.gw, A.gwFit, A.gG2, A.tr1, A.trFit, A.mKap, A.mRho, A.mGw, A.mG, A.shrink,
      A.tape, A.w2, A.ww, A.bRec, A.bRpl, A.bSq, A.bAff, A.cc1, A.cck⟩
  have h := calls_contracts D ae _ env hu A' hD
  exact h

set_option maxHeartbeats 4000000 in
/-- **The two call sites meet their callees' control contracts** for an exponent window wire
`q`: an address wire of the first lookup, off its ancillas and its outputs; one of the window
wires the point addition's contract names. -/
theorem calls_control (u : String → Nat) (env : VarEnv)
    (hu : ∀ s, (GExpr.var s).eval env ae = u s) (A : IqAdm u) (hD : iqR0 u ≤ D) (q : Nat)
    (hq1 : iqXw u ≤ q) (hq2 : q < iqXw u + u "w0") :
    CallKC iqInlinedLit ae (Control.KC q (iqQ u) D) (u "w0" + u "wWin" + 21) "iqQrom2"
        ([u "w0", u "nb", iqXw u, iqAnc u, u "nb" + 1, 0, iqCtl u, 0, 0, iqQ u].map GExpr.lit)
        MapExpr.idM env 0 ∧
      ∀ m < u "nWin",
        CallKC iqInlinedLit ae (Control.KC q (iqQ u) D) (u "w0" + u "wWin" + 21) "iqAffineAdd"
          ([m, 2 ^ u "w0" + m * 2 ^ u "wWin", iqQ u + (2 ^ u "w0" - 1 + m * u "bAff")].map
            GExpr.lit) MapExpr.idM env 0 := by
  obtain ⟨h1, h2⟩ := calls_contracts D ae u env hu A hD
  have hu' : ∀ s, (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    fun s ↦ by simpa [nexpr_eval] using! hu s
  simp only [iqXw] at hq1 hq2
  refine ⟨callKC_of_callKP (fun g e ↦ Control.KC_rank q _ D _ D g e) h1 ?_, fun m hm ↦
    callKC_of_callKP (fun g e ↦ Control.KC_rank q _ D _ D g e) (h2 m hm) ?_⟩
  · refine upgC_id _ (params_of_find rfl) rfl ?_
    simp only [Control.KC, Control.X, String.reduceEq, or_self, or_false, false_or, or_true,
      true_or, ↓reduceIte]
    refine fun h _ ↦ ⟨h, ?_⟩
    simp only [val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip, List.zipWith,
      List.cons_append, List.nil_append, List.find?, nexpr_eval, Off, iqXw, iqAnc, iqCtl, iqQ]
    simp
    omega
  · refine upgC_id _ (params_of_find rfl) rfl ?_
    simp only [Control.KC, Control.X, String.reduceEq, or_self, or_false, false_or, or_true,
      true_or, ↓reduceIte]
    refine fun h _ ↦ ⟨h, ?_⟩
    simp only [val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip, List.zipWith,
      List.cons_append, List.nil_append, List.find?, nexpr_eval]
    simp
    simp only [hu']
    omega

/-- The same at a parameter point given but for `dim` and the loop's binder `m`. -/
theorem calls_control_of (v : String → Nat) (env : VarEnv)
    (hv : ∀ s, s ≠ "dim" → s ≠ "m" → (GExpr.var s).eval env ae = v s) (A : IqAdm v)
    (hD : iqR0 v ≤ D) (q : Nat) (hq1 : iqXw v ≤ q) (hq2 : q < iqXw v + v "w0") :
    CallKC iqInlinedLit ae (Control.KC q (iqQ v) D) (v "w0" + v "wWin" + 21) "iqQrom2"
        ([v "w0", v "nb", iqXw v, iqAnc v, v "nb" + 1, 0, iqCtl v, 0, 0, iqQ v].map GExpr.lit)
        MapExpr.idM env 0 ∧
      ∀ m < v "nWin",
        CallKC iqInlinedLit ae (Control.KC q (iqQ v) D) (v "w0" + v "wWin" + 21) "iqAffineAdd"
          ([m, 2 ^ v "w0" + m * 2 ^ v "wWin", iqQ v + (2 ^ v "w0" - 1 + m * v "bAff")].map
            GExpr.lit) MapExpr.idM env 0 := by
  have hu : ∀ s, (GExpr.var s).eval env ae =
      (fun s ↦ if s = "dim" ∨ s = "m" then (GExpr.var s).eval env ae else v s) s := by
    intro s
    by_cases hs : s = "dim" ∨ s = "m"
    · simp only [hs, ite_true]
    · simp only [hs, ite_false]
      exact hv s (fun h ↦ hs (Or.inl h)) (fun h ↦ hs (Or.inr h))
  have A' : IqAdm (fun s ↦ if s = "dim" ∨ s = "m" then (GExpr.var s).eval env ae else v s) :=
    ⟨A.nb4, A.even, A.kap1, A.kapHalf, A.del1, A.delHalf, A.tau3, A.tauFit, A.d1, A.d2, A.d3, A.d4,
      A.dFit, A.hw2, A.gw, A.gwFit, A.gG2, A.tr1, A.trFit, A.mKap, A.mRho, A.mGw, A.mG, A.shrink,
      A.tape, A.w2, A.ww, A.bRec, A.bRpl, A.bSq, A.bAff, A.cc1, A.cck⟩
  have h := calls_control D ae _ env hu A' hD q hq1 hq2
  exact h

end Contracts

/-! ## An admitted call lowers -/

/-- The inlined library's bodies have a dictionary IR and no raw shift: the library is the one the
artifact's gadgets are compiled from. -/
theorem inlined_lib_dicts : ∀ g d, iqInlinedGadgets.find g = some d →
    (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true := by
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hg
  obtain ⟨L, hL, -⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .plainOpen iqInlinedGadgets L :=
    libCompiledW_raw false .plainOpen iqInlinedGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp inlined_shift_free.2 d hd)
  intro g d hd
  obtain ⟨pg, -, -, hcomp, hshift⟩ := hlib g d hd
  simp only [compileKW, Option.bind_eq_some_iff] at hcomp
  obtain ⟨R, hR, -⟩ := hcomp
  exact ⟨⟨R, hR⟩, hshift⟩

/-- **A call site that meets its callee's contract lowers**, in the inlined library, to a command
that preserves trace and acts below the data width. -/
theorem call_window (Q D dim : Nat) (ae : ArrEnv) (hQD : Q ≤ D) (hD : D ≤ dim) {n : Nat}
    {g : String} {as : List GExpr} {env : VarEnv}
    (h : CallKP iqInlinedLit ae (K Q D) n g as MapExpr.idM env 0) :
    ∃ C : BaseCom dim, GAt iqInlinedGadgets ae dim env 0 (.call g as MapExpr.idM) C ∧
      TracePres C ∧ FreshAbove D C := by
  have hgs := gadgetsOK_of_b inlined_gadgets_ok
  have hadm : AdmitCall iqInlinedGadgets (SynthOK D ae) D ae n g as MapExpr.idM env 0 := by
    rw [inlined_lit]
    exact callKP_admit (libK Q D ae hQD) n g as _ env 0 h
  have hsrc : callSrc g as MapExpr.idM = .call g as MapExpr.idM := by
    simp [callSrc, shiftOf, MapExpr.idM]
  obtain ⟨C, hC⟩ := callLowers D hD hgs inlined_lib_dicts n g as _ env 0 hadm
  exact ⟨C, hsrc ▸ hC, callTracePres D hD hgs inlined_lib_dicts n g as _ env 0 C hadm hC,
    callFreshAbove D hD hgs inlined_lib_dicts n g as _ env 0 C hadm hC⟩

/-- **A call site that meets its callee's control contract for the wire `q` lowers to a command
whose channel commutes with the basis projectors of `q`.** -/
theorem call_ctl (q Q D dim : Nat) (ae : ArrEnv) (hlt : q < Q) (hQD : Q ≤ D) (hD : D ≤ dim)
    {n : Nat} {g : String} {as : List GExpr} {env : VarEnv} {C : BaseCom dim}
    (h : CallKP iqInlinedLit ae (K Q D) n g as MapExpr.idM env 0)
    (hc : CallKC iqInlinedLit ae (Control.KC q Q D) n g as MapExpr.idM env 0)
    (hC : GAt iqInlinedGadgets ae dim env 0 (.call g as MapExpr.idM) C) : ChanPar q false C := by
  have hgs := gadgetsOK_of_b inlined_gadgets_ok
  have hadm : AdmitCall iqInlinedGadgets (SynthOK D ae) D ae n g as MapExpr.idM env 0 := by
    rw [inlined_lit]
    exact callKP_admit (libK Q D ae hQD) n g as _ env 0 h
  have hctl : CtlCall iqInlinedGadgets q ae n g as MapExpr.idM env 0 := by
    rw [inlined_lit]
    exact callKC_ctl (Control.libKC q Q D ae hlt hQD) n g as _ env 0 hc
  have hsrc : callSrc g as MapExpr.idM = .call g as MapExpr.idM := by
    simp [callSrc, shiftOf, MapExpr.idM]
  exact callChanPar q D (by omega) hD hgs inlined_lib_dicts n g as _ env 0 C hadm hctl
    (hsrc ▸ hC)

/-! ## A call with literal arguments, from the inlined library to the source's -/

/-- The source library places calls by non-affine maps: map inlining changes it. -/
theorem lib_needed : (iqGadgets.any fun d ↦ needed d.body) = true := by qppm_kernel_rfl

/-- Map inlining's walk of the library gives the inlined library. -/
theorem walk_lib :
    walkGadgets iqGadgets (iqGadgets.length + 1) iqGadgets = some iqInlinedGadgets := by
  qppm_kernel_rfl

/-- **A call with literal arguments is unchanged by map inlining.** -/
theorem mapInline_lit (g : String) (ns : List Nat) :
    mapInline iqGadgets (.call g (ns.map GExpr.lit) MapExpr.idM) =
      some (iqInlinedGadgets, .call g (ns.map GExpr.lit) MapExpr.idM) := by
  have hsub : (ns.map GExpr.lit).map (fun e ↦ e.subst []) = ns.map GExpr.lit := by
    rw [List.map_map]
    rfl
  have hwalk : walk iqGadgets (iqGadgets.length + 1) [] [] none
      (.call g (ns.map GExpr.lit) MapExpr.idM) = some (.call g (ns.map GExpr.lit) MapExpr.idM) := by
    have hx : FormalRV.Symbolic.NExpr.subst [] (GExpr.var "#i") = GExpr.var "#i" := rfl
    simp [walk, walkC, MapExpr.idM, affine, idxVar, hsub, hx]
  unfold mapInline
  simp only [lib_needed, hwalk, walk_lib]
  simp

/-- **A forward call with literal arguments lowers in the source library to what it lowers to in
the inlined one.** -/
theorem lit_gAt (ae : ArrEnv) (dim : Nat) (g : String) (hg : isRev g = false) (ns : List Nat)
    (env : VarEnv) (off : Nat) (C : BaseCom dim) :
    GAt iqInlinedGadgets ae dim env off (.call g (ns.map GExpr.lit) MapExpr.idM) C →
      GAt iqGadgets ae dim env off (.call g (ns.map GExpr.lit) MapExpr.idM) C :=
  mapInline_gAt iqGadgets ae dim (mapInline_lit g ns) (libOK_of_b side_conditions.1)
    (ambientOK_of_b side_conditions.2.1) (idxOK_of_b side_conditions.2.2.1)
    (by simp [shapeB, hg, MapExpr.idM]) rfl (by simp [idxFree, mentions]) env off C

/-- Every call of the authored library is at its callee's arity, and none is placed by a
shift. -/
theorem lib_callsOK : (iqGadgets.all fun d ↦ callsOK iqGadgets d.body) = true := by
  qppm_kernel_rfl

/-- A call with literal arguments at its callee's arity. -/
theorem calls_lit (g : String) (ns : List Nat) (n : Nat)
    (hf : ((GadgetEnv.find iqGadgets g).map fun d ↦ d.params.length) = some n)
    (hl : ns.length = n) :
    callsOK iqGadgets (.call g (ns.map GExpr.lit) MapExpr.idM) = true := by
  cases hfind : GadgetEnv.find iqGadgets g with
  | none => rw [hfind] at hf; simp at hf
  | some d =>
      rw [hfind] at hf
      have hn : d.params.length = n := by simpa using! hf
      simp [callsOK, MapExpr.idM, hfind, hn, hl]

/-- **The run of a forward call with literal arguments in the authored library is its run in the
inlined library**: every run on words of the authored source, its placed calls run through their
maps, that is not refused is the run of the inlined source, at every depth at least the
source's. -/
theorem lit_exec (ae : ArrEnv) (dim : Nat) (g : String) (hg : isRev g = false) (ns : List Nat)
    (hc : callsOK iqGadgets (.call g (ns.map GExpr.lit) MapExpr.idM) = true)
    (tape : Nat → Bool) (env : VarEnv) (W : Nat → Nat) (d : Nat) (s : GroundExec.WState)
    (d' : Nat) (hd : d ≤ d') :
    (GroundExec.exec iqInlinedGadgets ae dim false tape d'
        (.call g (ns.map GExpr.lit) MapExpr.idM) env W s).Ext
      (GroundExec.exec iqGadgets ae dim true tape d
        (.call g (ns.map GExpr.lit) MapExpr.idM) env W s) :=
  mapInline_exec iqGadgets ae dim (mapInline_lit g ns) (by simp [lib_needed])
    (libOK_of_b side_conditions.1) (ambientOK_of_b side_conditions.2.1)
    (idxOK_of_b side_conditions.2.2.1) (fun d hd ↦ List.all_eq_true.mp lib_callsOK d hd)
    (by simp [shapeB, hg, MapExpr.idM]) rfl (by simp [idxFree, mentions]) hc tape env W d s d' hd

/-! ## The windows -/

/-- **Both callees lower to windows meeting `WinOK`**: they preserve trace, avoid the readout's
records and read the exponent window wires as controls, at every parameter point whose values
meet the clauses of the row's `requires`, on a device that holds the callees' records. -/
theorem iq_windows_ok (dim : Nat) (ae : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 ae = v s) (A : IqAdm v)
    (hdim : iqR0 v ≤ dim) : IqWindows dim ae env0 v (fun _ M ↦ WinOK v M) := by
  have hQD : iqQ v ≤ iqR0 v := Nat.le_add_right _ _
  have key : ∀ (env : VarEnv) (g : String) (ns : List Nat) (n : Nat), isRev g = false →
      CallKP iqInlinedLit ae (K (iqQ v) (iqR0 v)) n g (ns.map GExpr.lit) MapExpr.idM env 0 →
      (∀ q, iqXw v ≤ q → q < iqXw v + v "w0" →
        CallKC iqInlinedLit ae (Control.KC q (iqQ v) (iqR0 v)) n g (ns.map GExpr.lit)
          MapExpr.idM env 0) →
      ∃ M : BaseCom dim,
        GAt iqGadgets ae dim env 0 (.call g (ns.map GExpr.lit) MapExpr.idM) M ∧ WinOK v M := by
    intro env g ns n hg h hc
    obtain ⟨C, hC, htr, hfr⟩ := call_window (iqQ v) (iqR0 v) dim ae hQD hdim h
    refine ⟨C, lit_gAt ae dim g hg ns env 0 C hC, ⟨htr, fun q hq _ ↦ hfr.avoids hq⟩,
      fun q h1 h2 ↦ ?_⟩
    have hlt : q < iqQ v := by
      simp only [iqXw, iqQ] at h1 h2 ⊢
      omega
    exact readsAsControl_of_chan
      (call_ctl q (iqQ v) (iqR0 v) dim ae hlt hQD hdim h (hc q h1 h2) hC)
  have hm : ∀ m s, s ≠ "dim" → s ≠ "m" → (GExpr.var s).eval (("m", m) :: env0) ae = v s := by
    intro m s hd hm'
    show FormalRV.Symbolic.ScalarEnv.get (("m", m) :: env0) s = v s
    rw [FormalRV.Symbolic.ScalarEnv.get_cons, ite_eq_right (Ne.symm hm')]
    exact hv s hd
  refine ⟨?_, fun m hmn ↦ ?_⟩
  · exact key env0 _ _ _ (by decide)
      (calls_contracts_of (iqR0 v) ae v env0 (fun s h _ ↦ hv s h) A le_rfl).1
      (fun q h1 h2 ↦
        (calls_control_of (iqR0 v) ae v env0 (fun s h _ ↦ hv s h) A le_rfl q h1 h2).1)
  · exact key _ _ _ _ (by decide)
      ((calls_contracts_of (iqR0 v) ae v (("m", m) :: env0) (hm m) A le_rfl).2 m hmn)
      (fun q h1 h2 ↦
        (calls_control_of (iqR0 v) ae v (("m", m) :: env0) (hm m) A le_rfl q h1 h2).2 m hmn)

#verify_clean calls_contracts
#verify_clean calls_contracts_of
#verify_clean calls_control
#verify_clean calls_control_of
#verify_clean inlined_lib_dicts
#verify_clean call_window
#verify_clean call_ctl
#verify_clean mapInline_lit
#verify_clean lit_gAt
#verify_clean lib_callsOK
#verify_clean lit_exec
#verify_clean iq_windows_ok

end FormalRV.Audit.IonQ.Compilation.Admission
