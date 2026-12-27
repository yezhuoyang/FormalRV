import FormalRV.Descent.Passes.Admit.AdmitContractIntro
import FormalRV.Descent.Passes.Ground.GroundControl

/-!
# The control judgment by contracts

`GroundControl` asks a source, for one wire `q`, for the judgment `CtlL` with the call rule
`CtlCall`: each callee's body meets the judgment one call level down and is even.  As for the
admission (`AdmitContractPlaced`), a library meets it gadget by gadget: one control contract a
gadget, a precondition on its formals and a rank.

* `CallKC`: an identity-placed call site meets its callee's control contract below a rank;
  `LibKC`: every body meets the judgment under its gadget's precondition, each call discharged
  by the callee's contract below the gadget's rank, and is even;
  `callKC_ctl`: such a call site meets `CtlCall`, to every depth above the rank.
* A control contract usually extends admission contracts, and the admission of a body already
  states its callees' admission preconditions at every call site.  `CtlL.of_admitK` reuses them:
  a body admitted against the contracts `K1` and against the contracts `K2` (two instances of one
  parametric table, say) meets the judgment against the contracts `KC` when each call site gives
  its callee's `KC` precondition from the callee's `K1` and `K2` preconditions (`UpgC`,
  `upgC_id`).  `gadgetKC_of_admit`: a gadget's control contract from its admission contracts;
  `callKC_of_callKP`: a call site's, from its admission.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

variable (gs : GadgetEnv) (q : Nat) (ae : ArrEnv) (KC : String → Contract)

/-- **A call site meets its callee's control contract below rank `r`**, identity-placed. -/
def CallKC (r : Nat) (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) :
    Prop :=
  ∃ d, gs.find g = some d ∧ m = MapExpr.idM ∧ (KC g).rank (calleeEnv ae d as env) < r ∧
    (KC g).pre (calleeEnv ae d as env) off

/-- **A gadget meets its control contract**: under its precondition its body meets the judgment
for `q`, every call in it discharged by the callee's contract below the gadget's rank, and is
even on `q`. -/
def GadgetKC (g : String) : Prop :=
  ∀ d, gs.find g = some d → ∀ R, dict d.body = some R → ∀ env off, (KC g).pre env off →
    CtlL (CallKC gs ae KC ((KC g).rank env)) q ae env off R ∧ parL q ae env off R = false

/-- **The library meets its control contracts.** -/
def LibKC : Prop := ∀ g, GadgetKC gs q ae KC g

variable {gs q ae KC}

theorem CallKC.mono {r r' : Nat} (hr : r ≤ r') {g : String} {as : List GExpr} {m : MapExpr}
    {env : VarEnv} {off : Nat} (h : CallKC gs ae KC r g as m env off) :
    CallKC gs ae KC r' g as m env off := by
  obtain ⟨d, hd, hm, hrank, hpre⟩ := h
  exact ⟨d, hd, hm, by omega, hpre⟩

/-- **Control contracts give the judgment's call rule**: a call site meeting its callee's
control contract below rank `n` meets `CtlCall` to call depth `n`. -/
theorem callKC_ctl (hlib : LibKC gs q ae KC) :
    ∀ n g as m env off, CallKC gs ae KC n g as m env off → CtlCall gs q ae n g as m env off
  | 0, _, _, _, _, _, ⟨_, _, _, hrank, _⟩ => absurd hrank (Nat.not_lt_zero _)
  | n + 1, g, as, m, env, off, ⟨d, hd, hm, hrank, hpre⟩ => by
      intro d' hd' R hR
      obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hd)
      have hle : (KC g).rank (calleeEnv ae d' as env) ≤ n := by omega
      have hb := hlib g d' hd R hR _ off hpre
      refine ⟨fun _ ↦ ⟨CtlL.mono (fun g' as' m' env' off' hc ↦
        callKC_ctl hlib n g' as' m' env' off' (hc.mono hle)) _ off R hb.1, hb.2⟩, fun o ho ↦ ?_⟩
      subst hm
      simp [shiftOf, MapExpr.idM] at ho

/-- An identity-placed call site from the callee's formals. -/
theorem callKC_id {g : String} (ps : List String)
    (hps : ∀ d, gs.find g = some d → d.params = ps) (hex : ∃ d, gs.find g = some d)
    {as : List GExpr} {m : MapExpr} (hm : m = MapExpr.idM) {r : Nat} {env : VarEnv} {off : Nat}
    (hpre : (KC g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off)
    (hr : (KC g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallKC gs ae KC r g as m env off := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hm, ?_, ?_⟩
  · simpa only [calleeEnv, hp] using! hr
  · simpa only [calleeEnv, hp] using! hpre

/-- A gadget the program never reaches meets a control contract no call site can meet. -/
theorem gadgetKC_unused (g : String) (h : ∀ e o, ¬ (KC g).pre e o) : GadgetKC gs q ae KC g :=
  fun _ _ _ _ env off hp ↦ absurd hp (h env off)

/-- **The library meets its control contracts when each of its gadgets does.** -/
theorem libKC_of_names (h : ∀ g ∈ gs.map (·.name), GadgetKC gs q ae KC g) : LibKC gs q ae KC := by
  intro g d hd
  have hmem : d ∈ gs := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by simpa using! List.find?_some hd
  exact h g (hname ▸ List.mem_map_of_mem hmem) d hd

/-! ## From the admission's contracts -/

/-- **A call site gives its callee's control precondition from its admission preconditions**
under the two contract tables `K1` and `K2`: identity-placed, at the callee's environment. -/
structure UpgC (gs : GadgetEnv) (ae : ArrEnv) (K1 K2 KC : String → Contract) (g : String)
    (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) : Prop where
  idm : m = MapExpr.idM
  up : ∀ d, gs.find g = some d → (K1 g).pre (calleeEnv ae d as env) off →
    (K2 g).pre (calleeEnv ae d as env) off → (KC g).pre (calleeEnv ae d as env) off

/-- The same at a call site, from the callee's formals. -/
theorem upgC_id {K1 K2 : String → Contract} {g : String} (ps : List String)
    (hps : ∀ d, gs.find g = some d → d.params = ps) {as : List GExpr} {m : MapExpr}
    (hm : m = MapExpr.idM) {env : VarEnv} {off : Nat}
    (h : (K1 g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off →
      (K2 g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off →
      (KC g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off) :
    UpgC gs ae K1 K2 KC g as m env off := by
  refine ⟨hm, fun d hd hp1 hp2 ↦ ?_⟩
  have hd' := hps d hd
  simp only [calleeEnv, hd'] at hp1 hp2 ⊢
  exact h hp1 hp2

variable {K1 K2 : String → Contract} {admS : Circ → VarEnv → Nat → Prop} {D : Nat}

mutual
/-- An item admitted against `K1` and against `K2` meets the judgment against `KC` when its call
sites give the callee's control precondition from the two admission preconditions. -/
theorem CtlI.of_admitK (hrank : ∀ g e, (KC g).rank e = (K1 g).rank e) {r r' : Nat} :
    ∀ (env : VarEnv) (off : Nat) (i : Item Run),
      AdmitI (CallKP gs ae K1 r) admS D ae env off i →
      AdmitI (CallKP gs ae K2 r') admS D ae env off i →
      CtlI (UpgC gs ae K1 K2 KC) q ae env off i → CtlI (CallKC gs ae KC r) q ae env off i
  | _, _, .leaf _, _, _, hc => hc
  | _, _, .meas _ _, _, _, hc => hc
  | env, _, .embed _ b, ha, ha', hc => CtlL.of_admitK hrank env _ b ha ha' hc
  | _, off, .loop .asc _ _ _ b, ha, ha', hc =>
      fun k hk ↦ ⟨CtlL.of_admitK hrank _ off b (ha k hk) (ha' k hk) (hc k hk).1, (hc k hk).2⟩
  | _, off, .loop .head _ _ _ b, ha, ha', hc =>
      fun k hk ↦ ⟨CtlL.of_admitK hrank _ off b (ha k hk) (ha' k hk) (hc k hk).1, (hc k hk).2⟩
  | _, off, .loop .desc _ _ _ b, ha, ha', hc =>
      fun k hk ↦ ⟨CtlL.of_admitK hrank _ off b (ha k hk) (ha' k hk) (hc k hk).1, (hc k hk).2⟩
  | env, off, .ite _ x y, ha, ha', hc =>
      ⟨fun hp ↦ CtlL.of_admitK hrank env off x (ha.1 hp) (ha'.1 hp) (hc.1 hp),
        fun hp ↦ CtlL.of_admitK hrank env off y (ha.2 hp) (ha'.2 hp) (hc.2 hp)⟩
  | env, off, .cond _ b, ha, ha', hc =>
      ⟨CtlL.of_admitK hrank env off b ha.2.2 ha'.2.2 hc.1, hc.2⟩
  | _, _, .call g _ _, ha, ha', hc => by
      obtain ⟨d, hd, -, -, hr, hcase⟩ := ha
      obtain ⟨d', hd', -, -, -, hcase'⟩ := ha'
      obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hd)
      obtain ⟨hm, hup⟩ := hc
      subst hm
      rcases hcase with ⟨-, hpre⟩ | ⟨o, ho, -⟩
      · rcases hcase' with ⟨-, hpre'⟩ | ⟨o, ho, -⟩
        · exact ⟨d', hd, rfl, by rw [hrank]; exact hr, hup d' hd hpre hpre'⟩
        · simp [shiftOf, MapExpr.idM] at ho
      · simp [shiftOf, MapExpr.idM] at ho
  | _, _, .condPar _ _ _ _ _, _, _, hc => hc

/-- A list admitted against `K1` and against `K2` meets the judgment against `KC` when its call
sites give the callee's control precondition from the two admission preconditions. -/
theorem CtlL.of_admitK (hrank : ∀ g e, (KC g).rank e = (K1 g).rank e) {r r' : Nat} :
    ∀ (env : VarEnv) (off : Nat) (is : List (Item Run)),
      AdmitL (CallKP gs ae K1 r) admS D ae env off is →
      AdmitL (CallKP gs ae K2 r') admS D ae env off is →
      CtlL (UpgC gs ae K1 K2 KC) q ae env off is → CtlL (CallKC gs ae KC r) q ae env off is
  | _, _, [], _, _, _ => trivial
  | env, off, i :: is, ha, ha', hc =>
      ⟨CtlI.of_admitK hrank env off i ha.1 ha'.1 hc.1,
        CtlL.of_admitK hrank env off is ha.2 ha'.2 hc.2⟩
end

/-- **A call site that meets its callee's admission contract meets its control contract** when
the callee's control precondition follows from its admission precondition there. -/
theorem callKC_of_callKP (hrank : ∀ g e, (KC g).rank e = (K1 g).rank e) {r : Nat} {g : String}
    {as : List GExpr} {env : VarEnv} {off : Nat}
    (h : CallKP gs ae K1 r g as MapExpr.idM env off)
    (hup : UpgC gs ae K1 K1 KC g as MapExpr.idM env off) :
    CallKC gs ae KC r g as MapExpr.idM env off := by
  obtain ⟨d, hd, -, -, hr, hcase⟩ := h
  rcases hcase with ⟨-, hpre⟩ | ⟨o, ho, -⟩
  · exact ⟨d, hd, rfl, by rw [hrank]; exact hr, hup.up d hd hpre hpre⟩
  · simp [shiftOf, MapExpr.idM] at ho

/-- **A gadget's control contract from its admission contracts**: the gadget meets the admission
contracts `K1` and `K2`, its control precondition implies both admission preconditions, and
under the control precondition its body meets the judgment, each call site giving the callee's
control precondition from the two admission preconditions, and is even. -/
theorem gadgetKC_of_admit {g : String} (hrank : ∀ g e, (KC g).rank e = (K1 g).rank e)
    (hpre : ∀ e o, (KC g).pre e o → (K1 g).pre e o ∧ (K2 g).pre e o)
    (hadm : GadgetKP gs admS D ae K1 g) (hadm' : GadgetKP gs admS D ae K2 g)
    (hctl : ∀ d, gs.find g = some d → ∀ R, dict d.body = some R → ∀ env off, (KC g).pre env off →
      CtlL (UpgC gs ae K1 K2 KC) q ae env off R ∧ parL q ae env off R = false) :
    GadgetKC gs q ae KC g := by
  intro d hd R hR env off hp
  obtain ⟨hc, hpar⟩ := hctl d hd R hR env off hp
  refine ⟨?_, hpar⟩
  rw [hrank]
  exact CtlL.of_admitK hrank env off R (hadm d hd R hR env off (hpre env off hp).1)
    (hadm' d hd R hR env off (hpre env off hp).2) hc

#verify_clean callKC_ctl
#verify_clean callKC_id
#verify_clean libKC_of_names
#verify_clean callKC_of_callKP
#verify_clean upgC_id
#verify_clean CtlL.of_admitK
#verify_clean gadgetKC_of_admit

end FormalRV.Descent.Passes
