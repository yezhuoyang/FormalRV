import FormalRV.Descent.Passes.Admit.AdmitContractPlaced

/-!
# Call sites and unused gadgets, for any library and contract table

`AdmitContractPlaced` defines what it is for a call site to meet its callee's contract (`CallKP`)
and for a library to meet its contracts (`LibKP`).  A proof that one gadget meets its contract
reads the callee's precondition at the callee's own formals.  The lemmas here do that step for any
library `gs` and contract table `K`: an identity-placed call (`callKP_id`), a shifted call
(`callKP_shift`), the formals of a gadget from a computed lookup (`params_of_find`), and a gadget
whose contract is `False` because the program never reaches it (`gadgetKP_unused`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

variable {gs : GadgetEnv} {admS : Circ → VarEnv → Nat → Prop} {D : Nat} {ae : ArrEnv}
  {K : String → Contract}

/-- A gadget's formals, from a computed lookup. -/
theorem params_of_find {g : String} {ps : List String}
    (h : (gs.find g).map (·.params) = some ps) : ∀ d, gs.find g = some d → d.params = ps := by
  intro d hd
  rw [hd] at h
  simpa using h

/-- ★ **A gadget meets its contract**, with both placements: its body is admitted under its
precondition, every call in it discharged by the callee's contract below the gadget's rank. -/
def GadgetKP (gs : GadgetEnv) (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv)
    (K : String → Contract) (g : String) : Prop :=
  ∀ d, gs.find g = some d → ∀ R, dict d.body = some R → ∀ env off, (K g).pre env off →
    AdmitL (CallKP gs ae K ((K g).rank env)) admS D ae env off R

/-- A gadget the program never reaches meets a contract no call site can meet. -/
theorem gadgetKP_unused (g : String) (h : ∀ e o, ¬ (K g).pre e o) : GadgetKP gs admS D ae K g :=
  fun _ _ _ _ env off hp ↦ absurd hp (h env off)

/-- ★★ **The library meets its contracts when each of its gadgets does.** -/
theorem libKP_of_names (h : ∀ g ∈ gs.map (·.name), GadgetKP gs admS D ae K g) :
    LibKP gs admS D ae K := by
  intro g d hd R hR env off hpre
  have hmem : d ∈ gs := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by simpa using List.find?_some hd
  exact h g (hname ▸ List.mem_map_of_mem hmem) d hd R hR env off hpre

/-- ★ **An identity-placed call site from the callee's formals**: the precondition and the rank
read at the callee's environment, each formal bound to its evaluated argument, at the caller's
offset. -/
theorem callKP_id {g : String} (ps : List String)
    (hps : ∀ d, gs.find g = some d → d.params = ps) (hex : ∃ d, gs.find g = some d)
    (hrev : isRev g = false) {as : List GExpr} (hlen : ps.length = as.length) {m : MapExpr}
    (hm : m = MapExpr.idM) {r : Nat} {env : VarEnv} {off : Nat}
    (hpre : (K g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off)
    (hr : (K g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallKP gs ae K r g as m env off := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hrev, by rw [hp, hlen], ?_, Or.inl ⟨hm, ?_⟩⟩
  · simpa only [calleeEnv, hp] using hr
  · simpa only [calleeEnv, hp] using hpre

/-- ★ **A shifted call site from the callee's formals**: the same, with the precondition read at
the caller's offset plus the shift. -/
theorem callKP_shift {g : String} (ps : List String)
    (hps : ∀ d, gs.find g = some d → d.params = ps) (hex : ∃ d, gs.find g = some d)
    (hrev : isRev g = false) {as : List GExpr} (hlen : ps.length = as.length) {m : MapExpr}
    {o : GExpr} (hm : shiftOf m = some o) {r : Nat} {env : VarEnv} {off : Nat}
    (hpre : (K g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) (off + o.eval env ae))
    (hr : (K g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallKP gs ae K r g as m env off := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hrev, by rw [hp, hlen], ?_, Or.inr ⟨o, hm, ?_⟩⟩
  · simpa only [calleeEnv, hp] using hr
  · simpa only [calleeEnv, hp] using hpre

#verify_clean libKP_of_names
#verify_clean callKP_id
#verify_clean callKP_shift

end FormalRV.Descent.Passes
