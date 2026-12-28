import FormalRV.Compile.Passes.Layout.LayoutCallM

/-!
# The call rule with the operand obligation on the summarised gadgets only

A restriction of `LayoutCallM.lean`.
`CallOKs sums` is `CallOK` for the gadgets that have a summary: a derivation calls only those, so
`run_soundS` needs no operand fact about the other gadgets of the table.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv NExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext VGadget vLeafL veval vevalBody
  PLayout PFam
  VCallAlgebra rvDatabase Visible vbinders vcalls vfv VClosed vbelow find_name staticCtx
  static_visible get_append_key get_append_notKey)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
    {dc lw k : Nat} {πm : ProtocolM} {ck : String → Nat} {sums : String → Option GSum}

/-- The operand obligation of a call at budget `n`, for the summarised gadgets (the only ones a
derivation calls): the callee's operands, in its static context. -/
def CallOKs (sums : String → Option GSum) (N : PLayout) (dc lw : Nat) (P : VarEnv)
    (vgs : List VGadget) : Nat → VContext → String → List IdxExpr → IdxExpr → Prop
  | 0 => fun _ _ _ _ ↦ True
  | n + 1 => fun vctx g args δ ↦ (∃ sg, sums g = some sg) → ∀ vg, vgs.find? (fun h ↦ h.name == g) =
    some vg → LeavesOK N dc lw (CallOKs sums N dc lw P vgs n) (staticCtx P vctx vg args δ) vg.body

/-- **The call algebras of the two semantics implement every summarised gadget** at every call
whose rank is below the budget. -/
theorem callsOKs_fuel (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) (hk : 0 < k) (E : Encoding M N dc lw k) {R : String → List String}
    {P : VarEnv} {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fams πm ck sums R vgs qgs) (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) :
    ∀ n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n) (qcallAlg M qgs n) R P
      (CallOKs sums N dc lw P vgs n) (QCallOK M qgs n) (FCallOK M (wireOf N dc lw k) qgs n)
      (sums := sums) (fams := fams) n := by
  intro n
  induction n with
  | zero =>
      intro g sg _ Γ args δ _ _ _ _ vctx env _ _ _ _ _ _ _ _ hC
      rw [Env.eval_add, Env.eval_lit] at hC
      omega
  | succ n ih =>
      intro g sg hfind Γ args δ hlen hargs hδ hmir vctx env hA hvis hglob _ hok hqok hfok _ hC
      obtain ⟨vg, qg, hvf, hqf, hparams, hform, ⟨qb, hlays, hconv⟩, hpar, hbinders, hnb, hfv, hdep,
        _⟩ := hlaid g sg hfind
      have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
      have hnb' : ∀ x ∈ vg.params, x ∉ vbelow R vg.body := fun x hx ↦ hnb x (hparams ▸ hx)
      have hlen' : vg.params.length = args.length := hparams ▸ hlen
      have hbase : ∀ x ∈ vg.params, x ∉ baseNames := fun x hx ↦ (hpar x (hparams ▸ hx)).1
      have hok' : LeavesOK N dc lw (CallOKs sums N dc lw P vgs n)
          (staticCtx P vctx vg args δ) vg.body := hok ⟨sg, hfind⟩ vg hvf
      have hqb : QOK M (QCallOK M qgs n) (calleeEnv env sg.params args δ Γ.cur) qb :=
        qok_conv (qcallOK_respects M qgs n) hconv (hqok qg hqf _
          (enter_eq env qg fams sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)))
      have hfb : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs n)
        (calleeEnv env sg.params args δ Γ.cur) qb :=
        fanOK_conv M _ (fcallOK_respects M _ qgs n) hconv (hfok qg hqf _
          (enter_eq env qg fams sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)))
      -- the callee body, simulated one budget lower
      have hAc := agrees_callee hA hglob vg args δ Γ.cur hargs hδ hlen' hbase
      rw [hparams] at hAc
      -- the callee's ceiling, in the callee's frame, is the call's rank
      have hceil : (calleeEnv env sg.params args δ Γ.cur).eval sg.ceiling ≤ n := by
        rw [callee_eval hA hvis' hglob (hRg g) sg.params args δ Γ.cur hlen
          (fun x hx ↦ (hpar x hx).1) (fun x hx ↦ (hpar x hx).2) sg.ceiling (fun x hx ↦ by
            simp only [GSum.ceiling, NExpr.freeVars, List.nil_append] at hx
            exact hdep x hx)]
        rw [Env.eval_add, Env.eval_lit] at hC
        show env.eval (sg.callRank args δ) ≤ n
        omega
      obtain ⟨Kc, hKc₀⟩ := lays_simK E (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n)
        (qcallAlg M qgs n) R P (CallOKs sums N dc lw P vgs n) (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) hM hchecks hR hk ih
        (selfCallsOK_of_callsOK E hlaid hRg ih) (lays_addPorts (pfreeze_freeVars env Γ.ports)
          (lays_addRecs (freeze_freeVars env Γ.recs) hlays))
        _ _ hAc (static_visible R P vctx vg args δ hlen' hnb') (by simp [calleeEnv, hglob])
        hbinders hok' hqb hfb (fun _ h ↦ absurd h List.not_mem_nil) hceil
      have hKc := simK_conv E (qcallAlg_respects M qgs n) hKc₀ hconv
      -- the two call steps are the callee's
      have hv : vevalBody (vLeafL N dc lw) (vcallAlg (N := N) (dc := dc) (lw := lw) vgs (n + 1))
          vctx (.call g args δ) =
          vevalBody (vLeafL N dc lw) (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n)
            (staticCtx P vctx vg args δ) vg.body := by
        funext s
        show vcallAlg (N := N) (dc := dc) (lw := lw) vgs (n + 1) vctx g args δ s = _
        simp only [vcallAlg, hvf, ite_eq_left hlen']
        rw [called_static R hclosed (List.mem_of_find?_eq_some hvf)
            (by rw [find_name hvf]; exact hvis') args δ hlen' n,
          veval_eq]
        rfl
      have hq : runBody M (qcallAlg M qgs (n + 1)) env (.call g (callActualsM fams args δ Γ.cur)) =
          runBody M (qcallAlg M qgs n) (calleeEnv env sg.params args δ Γ.cur) qg.gbody := by
        funext t
        show qcallAlg M qgs (n + 1) env g (callActualsM fams args δ Γ.cur) t = _
        simp only [qcallAlg, hqf,
          enter_eq env qg fams sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)]
        rw [run_eq]
        rfl
      refine ⟨Kc, simKR_congr ⟨hKc.1, fun s t hr ↦ ?_⟩ hv hq⟩
      obtain ⟨S', hS', hsim⟩ := hKc.2 s t (rel_callee E hmir.symm hr)
      exact ⟨S', hS', simR_mono (fun s' t' hr' ↦ rel_afterCall E hA hvis' hglob (hRg g) hlen
        (fun x hx ↦ (hpar x hx).1) (fun x hx ↦ (hpar x hx).2) hfv hr.fresh hmir hr') hsim⟩

/-- **The layout theorem for whole runs, calls included**: at a budget above the rank ceiling
of the program. -/
theorem run_soundS (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) (hk : 0 < k) (E : Encoding M N dc lw k) {R : String → List String}
    {P : VarEnv} {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fams πm ck sums R vgs qgs) (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {n : Nat}
    {C : IdxExpr} {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fams πm ck sums C [] Γ v q Γ')
    (vctx : VContext) (env : Env) (hA : Agrees fams vctx env) (hvis : Visible (vbelow R v) P vctx)
    (hglob : env.globals = P) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (hok : LeavesOK N dc lw (CallOKs sums N dc lw P vgs n) vctx v)
    (hq : QOK M (QCallOK M qgs n) env q)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs n) env q)
    (hC : env.eval C ≤ n) (s : SState lw) (t : TState width) (hr : Rel E env Γ s t) :
    ∃ S' T', veval (vLeafL N dc lw) vgs n vctx v s = .ok S' ∧ run M qgs n env q t = .ok T' ∧
      Sim E env Γ' S' T' := by
  rw [veval_eq, run_eq]
  exact layout_sound E _ _ R P _ _ _ hM hchecks hR hk
    (callsOKs_fuel hM hchecks hR hk E hlaid hclosed hRg n)
    (selfCallsOK_of_callsOK E hlaid hRg (callsOKs_fuel hM hchecks hR hk E hlaid hclosed hRg n)) h
      vctx env hA hvis hglob hbind hok
    hq hfan (fun _ h ↦ absurd h List.not_mem_nil) hC s t hr

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean callsOKs_fuel
open FormalRV.Compile.Passes.LayoutM in
#verify_clean run_soundS
