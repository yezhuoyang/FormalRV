import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.FirstWindow

/-!
# The point additions' windows are exact

Window `m + 1` of `ionq` is the point addition `iqAffineAdd(m, …)`.  The command it lowers to is
not written anywhere: it is the lowering of 58 gadgets.  Its Kraus operators on words are runs of
the reference interpreter on the inlined source (`GroundExec.exec_kraus`): for each operator
there is a tape whose run gives the operator's action on every word.  And a run on the authored
source, its placed calls run through their maps, that is not refused is the run on the inlined
source (`Callees.lit_exec`, from `MapInlineExec.mapInline_exec`).

`add_exact`: so the window is exact (`Blocks/Exact.ExactWindow`) for every model that reads the
point additions' runs (`Contracts.IqAdd`).  An operator whose tape is refused by its own tags is
zero on the admitted words; any other sends each of them to the tape's coefficient times a clean
word with the model's data.

`iqContracts_exact`: the named contracts (`Contracts.IqContracts`) give what the program's proof
uses (`Composition/Contracts.IqExact`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList Word)
open FormalRV.Descent.Passes.GroundExec (WState WRun exec exec_kraus)
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Compilation.Admission
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqXw addCall IqWin IqModel IqExact iqWid)
open FormalRV.Audit.Shared.Semiclassical (ExactWindow blkWord)
open GEWordContract (word)

/-- The point addition has three formals. -/
theorem affine_arity :
    ((GadgetEnv.find iqGadgets "iqAffineAdd").map fun d ↦ d.params.length) = some 3 := by
  qppm_kernel_rfl

/-- **The window of each point addition is exact** for every model that reads the point
additions' runs, at every parameter point whose values meet the clauses of the row's
`requires`. -/
theorem add_exact {δ : Type} (dim : Nat) (ae : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 ae = v s) (A : IqAdm v)
    (hdim : iqR0 v ≤ dim) (mdl : IqModel δ) (hA : IqAdd dim ae env0 v mdl) (m : Nat)
    (hm : m < v "nWin") (M : BaseCom dim)
    (hM : GAt iqGadgets ae dim (("m", m) :: env0) 0 (addCall v m) M) :
    IqWin v mdl (m + 1) M := by
  have hQD : iqQ v ≤ iqR0 v := Nat.le_add_right _ _
  have hmv : ∀ s, s ≠ "dim" → s ≠ "m" → (GExpr.var s).eval (("m", m) :: env0) ae = v s := by
    intro s hd hm'
    show FormalRV.Symbolic.ScalarEnv.get (("m", m) :: env0) s = v s
    rw [FormalRV.Symbolic.ScalarEnv.get_cons, ite_eq_right (Ne.symm hm')]
    exact hv s hd
  -- the window is the command the call lowers to in the inlined library
  obtain ⟨C, hC, -, -⟩ := call_window (iqQ v) (iqR0 v) dim ae hQD hdim
    ((calls_contracts_of (iqR0 v) ae v (("m", m) :: env0) hmv A le_rfl).2 m hm)
  obtain rfl : M = C :=
    GAt.unique hM (lit_gAt ae dim "iqAffineAdd" (by decide) _ (("m", m) :: env0) 0 C hC)
  obtain ⟨d, L, κ, ρ, ⟨t0, ht0⟩, hrun⟩ := hA.runs m hm
  -- each Kraus operator is a run on words of the inlined source, on its tape
  have hk := exec_kraus (gadgetsOK_of_b inlined_gadgets_ok) d hC
  have h0 : (fun w : Nat ↦ 0 + w) = fun w ↦ w := funext fun w ↦ Nat.zero_add w
  rw [h0] at hk
  -- a run of the authored source that is not refused is the run of the inlined source
  have hsrc : ∀ (tape : Nat → Bool) (f : Word),
      exec iqGadgets ae dim true tape d (addCall v m) (("m", m) :: env0) (fun w ↦ w)
        ⟨1, f, none, 0⟩ ≠ .err →
      exec iqInlinedGadgets ae dim false tape d (addCall v m) (("m", m) :: env0) (fun w ↦ w)
        ⟨1, f, none, 0⟩ =
        exec iqGadgets ae dim true tape d (addCall v m) (("m", m) :: env0) (fun w ↦ w)
          ⟨1, f, none, 0⟩ :=
    fun tape f hne ↦ lit_exec ae dim "iqAffineAdd" (by decide) _
      (calls_lit "iqAffineAdd" _ 3 affine_arity rfl) tape _ _ d _ d le_rfl hne
  classical
  obtain ⟨tp, htp⟩ : ∃ tp : Square dim → Nat → Bool, ∀ K ∈ krausList M, ∀ f : Word,
      match exec iqInlinedGadgets ae dim false (tp K) d (addCall v m) (("m", m) :: env0)
        (fun w ↦ w) ⟨1, f, none, 0⟩ with
      | .err => True
      | .zero => K * f_to_vec dim f = 0
      | .st r => K * f_to_vec dim f = r.vec dim :=
    ⟨fun K ↦ if h : K ∈ krausList M then Classical.choose (hk K h) else fun _ ↦ false,
      fun K h ↦ by simp only [dite_eq_left h]; exact Classical.choose_spec (hk K h)⟩
  refine ⟨fun K ↦ if L (tp K) then ρ (tp K) else ρ t0,
    fun K ↦ if L (tp K) then κ (tp K) else 0, ?_⟩
  intro K hK a ha z hz hcan hcl hG
  have ha' : a < 2 ^ v "wWin" := ha
  obtain ⟨hdead, hlive⟩ := hrun (tp K) a z ha' hz hcan hcl hG
  have hK' := htp K hK (Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z))
  by_cases hL : L (tp K)
  · obtain ⟨r, z', hr, hpend, hcoef, hz', hcan', hcl', hdat, hrest, hbits⟩ := hlive hL
    have hr' : exec iqGadgets ae dim true (tp K) d (addCall v m) (("m", m) :: env0) (fun w ↦ w)
        ⟨1, Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z), none, 0⟩ = .st r :=
      hr
    rw [hsrc (tp K) _ (by rw [hr']; simp), hr'] at hK'
    refine ⟨z', hz', hcan', hcl', hdat, ?_, ?_⟩
    · beta_reduce
      rw [ite_eq_left hL]
      exact hrest
    · beta_reduce
      rw [ite_eq_left hL]
      show K * f_to_vec dim (Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z)) =
        κ (tp K) • f_to_vec dim
          (Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z'))
      rw [hK', WState.vec_none hpend, hcoef]
      congr 1
      exact f_to_vec_congr dim _ _ hbits
  · obtain ⟨-, hlive0⟩ := hrun t0 a z ha' hz hcan hcl hG
    obtain ⟨r, z', -, -, -, hz', hcan', hcl', hdat, hrest, -⟩ := hlive0 ht0
    have hr' : exec iqGadgets ae dim true (tp K) d (addCall v m) (("m", m) :: env0) (fun w ↦ w)
        ⟨1, Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z), none, 0⟩ = .zero :=
      hdead hL
    rw [hsrc (tp K) _ (by rw [hr']; simp), hr'] at hK'
    refine ⟨z', hz', hcan', hcl', hdat, ?_, ?_⟩
    · beta_reduce
      rw [ite_eq_right hL]
      exact hrest
    · beta_reduce
      rw [ite_eq_right hL, zero_smul]
      exact hK'

/-- **The named contracts give what the program's proof uses**: the first window's exactness
from the model's reading of the first lookup's words, the point additions' from its reading of
their runs. -/
theorem iqContracts_exact {δ : Type} (dim : Nat) (ae : ArrEnv) (env0 : VarEnv)
    (v : String → Nat) (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 ae = v s) (A : IqAdm v)
    (hdim : iqR0 v + iqNE v ≤ dim) (mdl : IqModel δ) (h : IqContracts dim ae env0 v mdl) :
    IqExact dim ae env0 v mdl :=
  { first := first_exact dim ae env0 v hv A hdim mdl h.first
    add := fun m hm ↦ by
      have hR0 : iqR0 v ≤ dim := Nat.le_trans (Nat.le_add_right _ _) hdim
      obtain ⟨M, hM, -⟩ := (iq_windows_ok dim ae env0 v hv A hR0).add m hm
      exact ⟨M, hM, add_exact dim ae env0 v hv A hR0 mdl h.add m hm M hM⟩
    init := h.init
    inj := h.inj }

#verify_clean affine_arity
#verify_clean add_exact
#verify_clean iqContracts_exact

end FormalRV.Audit.IonQ.Compilation.Exact
