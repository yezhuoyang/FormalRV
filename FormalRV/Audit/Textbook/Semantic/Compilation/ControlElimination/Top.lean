import FormalRV.Audit.Textbook.Semantic.Compilation.ControlElimination.SourceWires

/-!
# Textbook Shor: control elimination is sound against the source as written, at every parameter point

`ctrlElim_sound` relates an execution of the control-eliminated program to an execution of the
source with its `ctrl` nodes, given the slot conditions (`ProgOK`) and a source execution that
stays off the added wires (`NoTouch`).  At the witness point both are kernel evaluations
(`Examples/Shor/SourceContract.lean`).  Here they are proved at every parameter point with
`4 ≤ m`, `m + 4·bits + 3 ≤ rec` and `rec + 2·m ≤ dim`:

* `mul_win`: the slot conditions along the controlled multiplication.  Its two windows
  (`modMulMCP` at `@ shift(m)`, `modMulInPlace` at `@ shift(bits)` inside it) are unfolded by
  hand; every body below them has no window and is discharged by `winOK_of_flat`, whose check
  is on the syntax.
* `mul_src`, `program_src`: the wires of the source (`SourceWires`).
* `vanilla_ctrlElim_sound`: for every execution of the control-eliminated program there is an
  execution of `Shor.prog` as written with the same channel on every state that is `|0⟩` on the
  four added wires `Wadd`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation.ControlElimination

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Descent.Passes.P2bContract
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)
open FormalRV.Examples.Shor.Compilation (sourceGadgets sourceProgram elaborated ctrlElim_accepts
  gadgets_ok)
open FormalRV.Examples.Shor.SourceContract (S0 noCapture_of_b src_gadgets_ok src_callOK)

/-- The wires control elimination adds: the copied control and the scratch of the `modMulMCP`
window, then of the `modMulInPlace` window. -/
def Wadd (m bits : Nat) : List Nat :=
  [m + 4 * bits + 5, m + 4 * bits + 6, m + 4 * bits + 3, m + 4 * bits + 4]

set_option hygiene false in
/-- The value of a name in the environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

variable (ae : ArrEnv) (dim m bits : Nat)

/-! ## The slots -/

theorem mcp_cw (env : VarEnv) :
    (shSlots "modMulMCP").cw.eval env ae = 4 * (GExpr.var "bits").eval env ae + 5 := rfl

theorem mcp_anc (env : VarEnv) :
    (shSlots "modMulMCP").anc.eval env ae = 4 * (GExpr.var "bits").eval env ae + 6 := rfl

theorem inPlace_cw (env : VarEnv) :
    (shSlots "modMulInPlace").cw.eval env ae = 3 * (GExpr.var "bits").eval env ae + 3 := rfl

theorem inPlace_anc (env : VarEnv) :
    (shSlots "modMulInPlace").anc.eval env ae = 3 * (GExpr.var "bits").eval env ae + 4 := rfl

/-- A membership in the added wires, or in what a window leaves of them: evaluate, then
arithmetic. -/
scoped macro "wmem" : tactic => `(tactic| (
  simp only [mcp_cw, mcp_anc, inPlace_cw, inPlace_anc]
  simp [twinEnv, ctlCwParam, ctlAncParam, nexpr_eval, Wadd] <;> omega))

/-- ★★ **The slot conditions along the controlled multiplication**, at every parameter point. -/
theorem mul_win (env : VarEnv) (hm : (GExpr.var "m").eval env ae = m)
    (hb : (GExpr.var "bits").eval env ae = bits) (a1 a2 : GExpr) (mp : MapExpr) (cv av : Nat) :
    WinOK shSlots sourceGadgets elaborated.1 S0 ae 40 env 0 cv av (Wadd m bits)
      (.embed (.var "m") (.call "modMulMCP" [.var "bits", .var "N", a1, a2] mp)) := by
  have em : lk "m" = m := by simpa [nexpr_eval] using hm
  have eb : lk "bits" = bits := by simpa [nexpr_eval] using hb
  refine ⟨_, rfl, twinOf_of_b (by qppm_kernel_rfl), freshTwin_of_b (by qppm_kernel_rfl), ?_, ?_⟩
  · wmem
  · refine ⟨winOK_of_flat _ _ (by qppm_kernel_rfl) _ _ _ _ _ ?_,
      ⟨_, rfl, twinOf_of_b (by qppm_kernel_rfl), freshTwin_of_b (by qppm_kernel_rfl), ?_,
        winOK_of_flat _ _ (by qppm_kernel_rfl) _ _ _ _ _ ?_⟩,
      winOK_of_flat _ _ (by qppm_kernel_rfl) _ _ _ _ _ ?_⟩
    all_goals wmem

/-! ## The wires of the source -/

/-- ★★ **The controlled multiplication names only the wires `[m, m + 4·bits + 3)`**, and is well
typed. -/
theorem mul_src (hB : m + 4 * bits + 3 ≤ dim) (env : VarEnv)
    (hm : (GExpr.var "m").eval env ae = m) (hb : (GExpr.var "bits").eval env ae = bits)
    (a1 a2 : GExpr) (mp : MapExpr) :
    SrcEv sourceGadgets ae dim true (Reg m (m + 4 * bits + 3)) 100 env 0
      (.embed (.var "m") (.call "modMulMCP" [.var "bits", .var "N", a1, a2] mp)) := by
  have em : lk "m" = m := by simpa [nexpr_eval] using hm
  have eb : lk "bits" = bits := by simpa [nexpr_eval] using hb
  repeat' sstep
  scall (src_modMulMCP ae dim m (m + 4 * bits + 3) hB)

/-- ★★ **The source program names only wires below `m + 4·bits + 3` and records from `rec + m`
on.** -/
theorem program_src (rec : Nat) (env : VarEnv) (hm : (GExpr.var "m").eval env ae = m)
    (hb : (GExpr.var "bits").eval env ae = bits) (hr : (GExpr.var "rec").eval env ae = rec)
    (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim) :
    SrcEv sourceGadgets ae dim false (RegP (m + 4 * bits + 3) (rec + m)) 120 env 0
      sourceProgram := by
  have em : lk "m" = m := by simpa [nexpr_eval] using hm
  have eb : lk "bits" = bits := by simpa [nexpr_eval] using hb
  have er : lk "rec" = rec := by simpa [nexpr_eval] using hr
  repeat' sstep
  · scall (src_nparH ae dim (m + 4 * bits + 3) (rec + m) (by omega))
  · refine SrcEv.ctrl rfl ?_ (((mul_src ae dim m bits (by omega) _ ?_ ?_ _ _ _).weaken
      (fun w hw ↦ Or.inl hw.2)).mono (by decide))
    · sleaf
    · simpa [nexpr_eval] using em
    · simpa [nexpr_eval] using eb
  · scall (src_qftInv ae dim (m + 4 * bits + 3) (rec + m) (by omega))
  · scall (src_measurePhase ae dim (m + 4 * bits + 3) (rec + m) (by omega))

/-! ## The pass -/

/-- ★★★ **The slot conditions of control elimination on `Shor.prog`**, at every parameter point
of the layout. -/
theorem prog_ok (rec : Nat) (env : VarEnv) (hm : (GExpr.var "m").eval env ae = m)
    (hb : (GExpr.var "bits").eval env ae = bits) (h4 : 4 ≤ m) (hrec : m + 4 * bits + 3 ≤ rec)
    (hdim : rec + m + m ≤ dim) :
    ProgOK shSlots sourceGadgets elaborated.1 S0 ae dim shAnc (Wadd m bits) 8 env 0
      sourceProgram := by
  have em : lk "m" = m := by simpa [nexpr_eval] using hm
  have eb : lk "bits" = bits := by simpa [nexpr_eval] using hb
  refine ⟨trivial, fun k hk ↦ ?_, trivial, trivial⟩
  simp [nexpr_eval] at hk
  refine ⟨rfl, ?_, ?_, ?_, ⟨40, mul_win ae m bits _ ?_ ?_ _ _ _ _ _⟩, fun B hB ↦ ?_⟩
  · simp [nexpr_eval]
    omega
  · simp [nexpr_eval, Wadd]
    omega
  · intro v hv
    simp [bindersC] at hv
  · simpa [nexpr_eval] using em
  · simpa [nexpr_eval] using eb
  · refine SrcEv.fct (gadgetsOK_of_b src_gadgets_ok) le_rfl rfl
      (mul_src ae dim m bits (by omega) _ ?_ ?_ _ _ _) ?_ (fun w hw ↦ ?_) B hB
    · simpa [nexpr_eval] using em
    · simpa [nexpr_eval] using eb
    · simp [Reg, nexpr_eval]
      omega
    · simp only [Wadd, List.mem_cons, List.not_mem_nil, or_false] at hw
      unfold Reg
      omega

/-- ★★★★ **Control elimination on `Shor.prog` is sound at every parameter point of the
layout.**  For every execution `P` of the control-eliminated program there is an execution `C`
of the source as written, with its `ctrl` nodes, and the two channels are equal on every state
that is `|0⟩` on the four added wires. -/
theorem vanilla_ctrlElim_sound (rec : Nat) (env : VarEnv)
    (hm : (GExpr.var "m").eval env ae = m) (hb : (GExpr.var "bits").eval env ae = bits)
    (hr : (GExpr.var "rec").eval env ae = rec) (h4 : 4 ≤ m) (hrec : m + 4 * bits + 3 ≤ rec)
    (hdim : rec + m + m ≤ dim) {P : BaseCom dim}
    (hP : GAt elaborated.1 ae dim env 0 elaborated.2 P) :
    ∃ C, GAt sourceGadgets ae dim env 0 sourceProgram C ∧
      ∀ ρ, Clean (Wadd m bits) ρ → c_eval P ρ = c_eval C ρ := by
  obtain ⟨hok, hS⟩ := noCapture_of_b src_gadgets_ok
  have hW : ∀ w ∈ Wadd m bits, w < dim := by
    intro w hw
    simp only [Wadd, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  have hu : ctrlElim shSlots shAnc (sourceGadgets, sourceProgram) =
      some (elaborated.1, elaborated.2) := ctrlElim_accepts
  obtain ⟨C, hC, hrel⟩ := ctrlElim_sound hu hok hS (gadgetsOK_of_b gadgets_ok) hW src_callOK
    (prog_ok ae dim m bits rec env hm hb h4 hrec hdim) hP
  refine ⟨C, hC, hrel (SrcEv.noTouch (gadgetsOK_of_b src_gadgets_ok) le_rfl src_callOK
    (program_src ae dim m bits rec env hm hb hr hrec hdim) (fun w hw ↦ ?_) C hC)⟩
  simp only [Wadd, List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold RegP
  omega

/-- Anti-vacuity: at the witness point the added wires are the four of
`Examples/Shor/SourceContract.lean`. -/
theorem wadd_at_witness : Wadd 4 3 = [21, 22, 19, 20] := rfl

#verify_clean mul_win
#verify_clean program_src
#verify_clean prog_ok
#verify_clean vanilla_ctrlElim_sound

end FormalRV.Audit.Vanilla.Compilation.ControlElimination
