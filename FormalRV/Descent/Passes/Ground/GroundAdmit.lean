import FormalRV.Descent.Passes.Ground.GroundSynth
import FormalRV.Descent.Passes.Ground.GroundCall

/-!
# Admission, by evaluation

The pass chain's endpoints hold at every parameter point where the source's IR is admitted
(`AdmitL`, with `AdmitCall` for calls and `SynthOK` for synthesised runs).  Admission is a
proposition; this module gives it an executable checker, `admitLB`, and proves the checker sound.
At a concrete parameter point, admission is then a computation.

The checker follows `AdmitI` clause by clause: the run and backend checks or the synthesised-run
check for a run, the ranges of a measurement and of a retained-record branch, every trip of a
loop, the decided arm of a branch, and a call's callee to the remaining call depth.  The library
condition `GadgetsOK` gets a checker too, `gadgetsOKB`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

/-! ## Runs -/

/-- A template is a synthesis request. -/
def Tmpl.isSynth : Tmpl → Bool
  | .synth _ => true
  | _ => false

theorem select_synth {r : RotSym} (h : (select r).isSynth = true) : select r = .synth r := by
  have hs := Select_select r
  generalize select r = t at hs h ⊢
  cases hs <;> simp_all [Tmpl.isSynth]

/-- The run and backend checks, executable. -/
def runOKB (D : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (c : Circ) : Bool :=
  check D env ae off c && ScopedCheckedRunIntervals.backendCheck c

theorem runOK_of_b {D : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : runOKB D env ae off c = true) : RunOK D env ae off c := by
  simpa [runOKB, RunOK] using h

/-- The synthesised-run check, executable. -/
def synthOKB (D : Nat) (ae : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) : Bool :=
  check D env ae off c && (merged c).all (fun r ↦ (select r).isSynth)

theorem synthOK_of_b {D : Nat} {ae : ArrEnv} {c : Circ} {env : VarEnv} {off : Nat}
    (h : synthOKB D ae c env off = true) : SynthOK D ae c env off := by
  simp only [synthOKB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun r hr ↦ select_synth (h.2 r hr)⟩

/-! ## Items -/

variable (D : Nat) (ae : ArrEnv)

mutual
/-- ★ **The admission of an item, executable.** -/
def admitIB (admC : String → List GExpr → MapExpr → VarEnv → Nat → Bool)
    (admS : Circ → VarEnv → Nat → Bool) : VarEnv → Nat → Item Run → Bool
  | env, off, .leaf r => runOKB D env ae off r.src || admS r.src env off
  | env, off, .meas q k =>
      decide (off + q.eval env ae < D) && decide (k.eval env ae < D) &&
        decide (k.eval env ae ≠ off + q.eval env ae)
  | env, off, .embed o b => admitLB admC admS env (off + o.eval env ae) b
  | env, off, .loop .asc v lo hi b =>
      (List.range (hi.eval env ae - lo.eval env ae)).all fun k ↦
        admitLB admC admS ((v, lo.eval env ae + k) :: env) off b
  | env, off, .loop .head v lo hi b =>
      (List.range (hi.eval env ae - lo.eval env ae)).all fun k ↦
        admitLB admC admS ((v, lo.eval env ae + k) :: env) off b
  | env, off, .loop .desc v _ hi b =>
      (List.range (hi.eval env ae)).all fun k ↦ admitLB admC admS ((v, k) :: env) off b
  | env, off, .ite p x y =>
      if p.eval env ae then admitLB admC admS env off x else admitLB admC admS env off y
  | env, off, .cond s b =>
      decide (s.reg = .c) && decide (s.idx.eval env ae < D) && admitLB admC admS env off b
  | env, off, .call g as m => admC g as m env off
  | env, off, .condPar v n s q b =>
      decide (s.reg = .c) && (paritySel env ae v n s q).all (· < D) &&
        parBodyOK D ae env off v (srcL b) (paritySel env ae v n s q) && admitLB admC admS env off b

/-- The admission of an item list, executable. -/
def admitLB (admC : String → List GExpr → MapExpr → VarEnv → Nat → Bool)
    (admS : Circ → VarEnv → Nat → Bool) : VarEnv → Nat → List (Item Run) → Bool
  | _, _, [] => true
  | env, off, i :: is => admitIB admC admS env off i && admitLB admC admS env off is
end

variable {D ae}
variable {admCB : String → List GExpr → MapExpr → VarEnv → Nat → Bool}
variable {admSB : Circ → VarEnv → Nat → Bool}
variable {admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop}
variable {admS : Circ → VarEnv → Nat → Prop}

mutual
/-- ★ **The checker is sound**, for an item. -/
theorem admitIB_sound (hC : ∀ g as m env off, admCB g as m env off = true → admC g as m env off)
    (hS : ∀ c env off, admSB c env off = true → admS c env off) :
    ∀ (env : VarEnv) (off : Nat) (i : Item Run), admitIB D ae admCB admSB env off i = true →
      AdmitI admC admS D ae env off i
  | env, off, .leaf r, h => by
      simp only [admitIB, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl (runOK_of_b h)
      · exact Or.inr (hS _ _ _ h)
  | env, off, .meas q k, h => by
      simp only [admitIB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
  | env, off, .embed o b, h => admitLB_sound hC hS env _ b h
  | env, off, .loop .asc v lo hi b, h => by
      simp only [admitIB, List.all_eq_true, List.mem_range] at h
      exact fun k hk ↦ admitLB_sound hC hS _ off b (h k hk)
  | env, off, .loop .head v lo hi b, h => by
      simp only [admitIB, List.all_eq_true, List.mem_range] at h
      exact fun k hk ↦ admitLB_sound hC hS _ off b (h k hk)
  | env, off, .loop .desc v lo hi b, h => by
      simp only [admitIB, List.all_eq_true, List.mem_range] at h
      exact fun k hk ↦ admitLB_sound hC hS _ off b (h k hk)
  | env, off, .ite p x y, h => by
      simp only [admitIB] at h
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · rw [hp] at h; exact admitLB_sound hC hS env off x h
      · rw [hp] at h; exact admitLB_sound hC hS env off y (by simpa using h)
  | env, off, .cond s b, h => by
      simp only [admitIB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, admitLB_sound hC hS env off b h.2⟩
  | env, off, .call g as m, h => hC g as m env off h
  | env, off, .condPar v n s q b, h => by
      simp only [admitIB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, admitLB_sound hC hS env off b h.2⟩

/-- The checker is sound, for an item list. -/
theorem admitLB_sound (hC : ∀ g as m env off, admCB g as m env off = true → admC g as m env off)
    (hS : ∀ c env off, admSB c env off = true → admS c env off) :
    ∀ (env : VarEnv) (off : Nat) (is : List (Item Run)),
      admitLB D ae admCB admSB env off is = true →
      AdmitL admC admS D ae env off is
  | _, _, [], _ => trivial
  | env, off, i :: is, h => by
      simp only [admitLB, Bool.and_eq_true] at h
      exact ⟨admitIB_sound hC hS env off i h.1, admitLB_sound hC hS env off is h.2⟩
end

/-! ## Calls -/

/-- ★ **The admission of a call site to call depth `n`, executable.** -/
def admitCallB (gs : GadgetEnv) (D : Nat) (ae : ArrEnv) (admS : Circ → VarEnv → Nat → Bool) :
    Nat → String → List GExpr → MapExpr → VarEnv → Nat → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, g, as, m, env, off =>
      match gs.find g with
      | none => false
      | some d =>
          let env' := d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env
          let body : Nat → Bool := fun o ↦ match dict d.body with
            | none => true
            | some R => admitLB D ae (admitCallB gs D ae admS n) admS env' o R
          !isRev g && d.params.length == as.length &&
            ((m == MapExpr.idM && body off) ||
              (match shiftOf m with
               | some o => body (off + o.eval env ae)
               | none => false))

theorem admitCallB_sound (gs : GadgetEnv)
    (hS : ∀ c env off, admSB c env off = true → admS c env off) :
    ∀ n g as m env off, admitCallB gs D ae admSB n g as m env off = true →
      AdmitCall gs admS D ae n g as m env off
  | 0, _, _, _, _, _, h => by simp [admitCallB] at h
  | n + 1, g, as, m, env, off, h => by
      simp only [admitCallB] at h
      cases hd : gs.find g with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨⟨hr, har⟩, hcase⟩ := h
        have ih := admitCallB_sound gs hS n
        have hbody : ∀ o, (match dict d.body with
            | none => true
            | some R => admitLB D ae (admitCallB gs D ae admSB n) admSB
                (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) o R) = true →
            ∀ R, dict d.body = some R → AdmitL (AdmitCall gs admS D ae n) admS D ae
              (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) o R := by
          intro o ho R hR
          rw [hR] at ho
          exact admitLB_sound (fun g as m env off h ↦ ih g as m env off h) hS _ o R ho
        refine ⟨d, hd, hr, har, ?_⟩
        rcases hcase with ⟨hm, hb⟩ | hs
        · exact Or.inl ⟨hm, hbody off hb⟩
        · cases ho : shiftOf m with
          | none => simp [ho] at hs
          | some o =>
            simp only [ho] at hs
            exact Or.inr ⟨o, rfl, hbody _ hs⟩

/-- ★★ **Admission of a program body, by evaluation**: with synthesised runs and calls. -/
theorem admit_of_b (gs : GadgetEnv) (n : Nat) (env : VarEnv) (off : Nat) (R : List (Item Run))
    (h : admitLB D ae (admitCallB gs D ae (synthOKB D ae) n) (synthOKB D ae) env off R = true) :
    AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env off R :=
  admitLB_sound (fun g as m env off h ↦ admitCallB_sound gs (fun _ _ _ h ↦ synthOK_of_b h)
    n g as m env off h) (fun _ _ _ h ↦ synthOK_of_b h) env off R h

/-! ## The library -/

/-- A gadget's own globals: the free names of its body that are not its formals. -/
def ownGlobals (d : GadgetDef) : List String :=
  ((fvC d.body).filter (fun x ↦ !d.params.contains x)).eraseDups

/-- One round of the table of transitive globals: each gadget's own globals and its callees'. -/
def globalsStep (info : List (String × List String × List String))
    (T : List (String × List String)) : List (String × List String) :=
  info.map fun (n, own, cs) ↦ (n, (own ++ cs.flatMap (fun m ↦ (T.lookup m).getD [])).eraseDups)

/-- The table of transitive globals, after `k` rounds.  The checker below verifies the closure
conditions of the table it computes, so no fixpoint argument is needed for soundness. -/
def globalsTable (gs : GadgetEnv) (k : Nat) : List (String × List String) :=
  let info := gs.map fun d ↦ (d.name, ownGlobals d, (calleesC d.body).eraseDups)
  Nat.iterate (globalsStep info) k []

/-- The computed table, as a function. -/
def globalsT (gs : GadgetEnv) (k : Nat) (n : String) : List String :=
  ((globalsTable gs k).lookup n).getD []

/-- The library conditions, executable: every call is well formed, and the computed table of
transitive globals (`globalsT`, to depth `gs.length + 1`) witnesses `NoCapture`. -/
def gadgetsOKB (gs : GadgetEnv) : Bool :=
  let S := globalsT gs (gs.length + 1)
  gs.all fun d ↦ callOK gs d.body &&
    (fvC d.body).all (fun x ↦ d.params.contains x || (S d.name).contains x) &&
    (calleesC d.body).all (fun m ↦ (S m).all (fun x ↦
      (S d.name).contains x && !d.params.contains x))

theorem gadgetsOK_of_b {gs : GadgetEnv} (h : gadgetsOKB gs = true) : GadgetsOK gs := by
  have hd : ∀ n d, gs.find n = some d → d ∈ gs ∧ d.name = n := fun n d hd ↦
    ⟨List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩
  simp only [gadgetsOKB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun n d hn ↦ (h d (hd n d hn).1).1.1, globalsT gs (gs.length + 1), fun n d hn ↦ ?_⟩
  obtain ⟨hmem, rfl⟩ := hd n d hn
  obtain ⟨⟨_, hfv⟩, hcal⟩ := h d hmem
  refine ⟨fun x hx hxp ↦ ?_, fun m hm x hx ↦ ?_⟩
  · rcases hfv x hx with h1 | h1
    · exact absurd h1 hxp
    · exact h1
  · obtain ⟨h1, h2⟩ := hcal m hm x hx
    refine ⟨h1, fun hp ↦ ?_⟩
    simp_all

#verify_clean admitLB_sound
#verify_clean admitCallB_sound
#verify_clean admit_of_b
#verify_clean gadgetsOK_of_b

end FormalRV.Descent.Passes
