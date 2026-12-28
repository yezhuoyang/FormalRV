import FormalRV.Descent.Passes.P2bContract.BodyMain

/-!
# P2b's program rule and unit rule are sound

`prog_rel`: if `ElimCtrl slots anc c p` and the control-eliminated library executes `p` to `P`,
then the source library executes `c` (with its `ctrl` nodes) to some `C`, and, when `C` does not
touch the clean wires `W` (`NoTouch`), the channels agree on every state clean on `W`:

    ∀ ρ, Clean W ρ → c_eval P ρ = c_eval C ρ.

Exact equality, not a marginal: every scratch and copy wire is restored (`toffoli3_agree`,
`window_agree`), so nothing is left to trace out.  On a state that is not clean on `W` the two
channels differ in general (the three-Toffoli rewrite is not a controlled Toffoli there).

`ctrlElim_sound` lifts this to the unit pass `ctrlElim`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.SQIRPort.ControlChannel
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b

variable {gs gs' : GadgetEnv} {ae : ArrEnv} {dim : Nat} {slots : SlotTable}
    {S : String → List String}

/-! ## §1. Wires a command touches, and keeping clean -/

/-- Every wire a command names: gate wires, measured wires, record wires. -/
def allW : BaseCom dim → List Nat
  | Com.cskip => []
  | Com.embedU u => u.support
  | Com.useq a b => allW a ++ allW b
  | Com.meas n a b => n :: (allW a ++ allW b)

/-- The command names no wire of `W`. -/
def NoTouch (W : List Nat) (C : BaseCom dim) : Prop := ∀ w ∈ W, w ∉ allW C

theorem clean_add {W : List Nat} {X Y : Square dim} (hx : Clean W X) (hy : Clean W Y) :
    Clean W (X + Y) := by
  unfold Clean at *
  rw [Matrix.mul_add, Matrix.add_mul, hx, hy]

/-- A command that names no clean wire keeps a clean state clean. -/
theorem keeps_of_noTouch {W : List Nat} :
    ∀ (C : BaseCom dim), NoTouch W C → ∀ ρ, Clean W ρ → Clean W (c_eval C ρ) := by
  intro C
  induction C with
  | cskip => intro _ ρ h; exact h
  | embedU u =>
      intro hn ρ h
      exact clean_conj (cleanP_comm_comMat (Com.embedU u) trivial W (fun w hw ↦ hn w hw)) h
  | useq a b iha ihb =>
      intro hn ρ h
      have hna : NoTouch W a := fun w hw hm ↦ hn w hw (List.mem_append_left _ hm)
      have hnb : NoTouch W b := fun w hw hm ↦ hn w hw (List.mem_append_right _ hm)
      exact ihb hnb _ (iha hna ρ h)
  | meas n a b iha ihb =>
      intro hn ρ h
      have hnW : n ∉ W := fun hm ↦ hn n hm (List.mem_cons_self ..)
      have hna : NoTouch W a :=
        fun w hw hm ↦ hn w hw (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      have hnb : NoTouch W b :=
        fun w hw hm ↦ hn w hw (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      have hp : ∀ bb : Bool, BaseUCom.proj n dim bb * cleanP dim W = cleanP dim W *
        BaseUCom.proj n dim bb :=
        fun bb ↦ cleanP_comm_pad _ W hnW
      exact clean_add (iha hna _ (clean_conj (hp true) h)) (ihb hnb _ (clean_conj (hp false) h))

/-- The program-level relation: equal channels on the states clean on `W`. -/
def PRel (W : List Nat) (C P : BaseCom dim) : Prop := ∀ ρ, Clean W ρ → c_eval P ρ = c_eval C ρ

theorem prel_useq {W : List Nat} {X Y X' Y' : BaseCom dim} (hx : PRel W X X') (hy : PRel W Y Y')
    (hk : NoTouch W X) : PRel W (Com.useq X Y) (Com.useq X' Y') := by
  intro ρ h
  show c_eval Y' (c_eval X' ρ) = c_eval Y (c_eval X ρ)
  rw [hx ρ h, hy _ (keeps_of_noTouch X hk ρ h)]

theorem noTouch_useq {W : List Nat} {X Y : BaseCom dim} (h : NoTouch W (Com.useq X Y)) :
    NoTouch W X ∧ NoTouch W Y :=
  ⟨fun w hw hm ↦ h w hw (List.mem_append_left _ hm),
    fun w hw hm ↦ h w hw (List.mem_append_right _ hm)⟩

theorem prel_foldl {W : List Nat} (X Y : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (S0 S0' : BaseCom dim),
      (NoTouch W S0 → PRel W S0 S0') → (∀ k ∈ ks, NoTouch W (X k) → PRel W (X k) (Y k)) →
      NoTouch W (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S0) →
      PRel W (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S0)
      (ks.foldl (fun acc k ↦ Com.useq acc (Y k)) S0')
  | [], _, _, h0, _, hn => h0 hn
  | k :: ks, S0, S0', h0, hk, hn =>
      prel_foldl X Y ks _ _ (fun hn' ↦ by
        obtain ⟨h1, h2⟩ := noTouch_useq hn'
        exact prel_useq (h0 h1) (hk k (by simp) h2) h1) (fun j hj ↦ hk j (by simp [hj])) hn

theorem prel_foldr {W : List Nat} (X Y : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ k ∈ ks, NoTouch W (X k) → PRel W (X k) (Y k)) →
      NoTouch W (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip) →
      PRel W (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
        (ks.foldr (fun k acc ↦ Com.useq (Y k) acc) Com.cskip)
  | [], _, _ => fun _ _ ↦ rfl
  | k :: ks, hk, hn => by
      obtain ⟨h1, h2⟩ := noTouch_useq hn
      exact prel_useq (hk k (by simp) h1) (prel_foldr X Y ks (fun j hj ↦ hk j (by simp [hj])) h2) h1

/-! ## §2. The source side of a `ctrl` node -/

/-- The head of a controlled body is not something that elaborates to a bare `Rz` (for which the
source lowering uses its separate controlled-phase arm, not `Com.control?`). -/
def RzHeadFree : Circ → Bool
  | .Rz _ _ => false
  | .ite _ _ _ => false
  | .call _ _ _ => false
  | _ => true

theorem foldl_seq_ne_rz (g : Nat → Circ) (t k : GExpr) :
    ∀ (l : List Nat) (acc : Circ), acc ≠ .Rz t k → l.foldl (fun a j ↦ Circ.seq a (g j)) acc ≠
    .Rz t k
  | [], _, h => h
  | j :: l, acc, _ => foldl_seq_ne_rz g t k l _ (by intro h; cases h)

theorem foldr_seq_ne_rz (g : Nat → Circ) (t k : GExpr) :
    ∀ (l : List Nat), l.foldr (fun j a ↦ Circ.seq (g j) a) Circ.skip ≠ .Rz t k
  | [] => by intro h; cases h
  | _ :: _ => by intro h; cases h

theorem elab_not_rz {b : Circ} (hb : RzHeadFree b = true) :
    ∀ (g : Nat) (env : VarEnv) (t k : GExpr), elabAt gs ae g env b ≠ .Rz t k := by
  intro g env t k
  cases g with
  | zero =>
      rw [elab_fuel_zero]
      intro h; subst h; simp [RzHeadFree] at hb
  | succ g =>
      cases b with
      | Rz _ _ => simp [RzHeadFree] at hb
      | ite _ _ _ => simp [RzHeadFree] at hb
      | call _ _ _ => simp [RzHeadFree] at hb
      | forRange v lo hi b =>
          rw [elab_forRange]; exact foldl_seq_ne_rz _ t k _ _ (by intro h; cases h)
      | forRangeH v lo hi b =>
          rw [elab_forRangeH]; exact foldr_seq_ne_rz _ t k _
      | forRangeDown v hi b =>
          rw [elab_forRangeDown]
          simp only [unrollDown]
          exact foldl_seq_ne_rz _ t k _ _ (by intro h; cases h)
      | cifPar v n c q b =>
          simp only [elabAt, Circ.instantiate]
          split
          · intro h; cases h
          · exact foldl_seq_ne_rz _ t k _ _ (by intro h; cases h)
      | _ => intro h; cases h

theorem toBaseCom_ctrl_of_not_rz {q : GExpr} {E : Circ} (hE : ∀ t k, E ≠ .Rz t k) (r : VarEnv)
    (off : Nat) :
    (Circ.ctrl q E).toBaseCom ae dim r off =
      match E.toBaseCom ae dim r off with
      | some bc => Com.control? (off + q.eval r ae) bc
      | none => none := by
  cases E <;> first | exact absurd rfl (hE _ _) | rfl

/-- The source executes a controlled body by compiling the control onto the body's execution. -/
theorem gat_ctrl {env : VarEnv} {off : Nat} {cw : GExpr} {b : Circ} {B C : BaseCom dim}
    (hrh : RzHeadFree b = true) (hB : GAt gs ae dim env off b B)
    (hC : Com.control? (off + cw.eval env ae) B = some C) :
    GAt gs ae dim env off (.ctrl cw b) C := by
  obtain ⟨f, hf⟩ := hB
  refine ⟨f + 1, fun g hg ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro r
  rw [elab_ctrl, toBaseCom_ctrl_of_not_rz (elab_not_rz hrh g env) r off, hf g (by omega) r]
  exact hC

theorem control?_some {c : Nat} :
    ∀ (B : BaseCom dim), MeasFree B → c ∉ B.leafWires → ∃ C, Com.control? c B = some C := by
  intro B
  induction B with
  | cskip => intro _ _; exact ⟨_, rfl⟩
  | embedU u => intro _ h; exact ⟨_, Com.control?_embedU_of_not_mem c u (by simpa using h)⟩
  | useq a b iha ihb =>
      intro hm h
      simp only [Com.leafWires_useq, List.mem_append, not_or] at h
      obtain ⟨A, hA⟩ := iha hm.1 h.1
      obtain ⟨Bc, hBc⟩ := ihb hm.2 h.2
      exact ⟨_, Com.control?_useq c hA hBc⟩
  | meas n a b _ _ => intro hm; exact hm.elim

/-! ## §3. Unchanged parts: the extended library executes them as the source library does -/

theorem elab_ext (hext : ∀ n d, gs.find n = some d → gs'.find n = some d)
    (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) :
    ∀ (f : Nat) (env : VarEnv) (c : Circ), callOK gs c = true →
      elabAt gs' ae f env c = elabAt gs ae f env c := by
  intro f
  induction f with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro env c hc
    have key : ∀ (e : VarEnv) (c' : Circ), callOK gs c' = true →
        Circ.instantiate gs' ae f e c' = Circ.instantiate gs ae f e c' := ih
    cases c with
    | call n args m =>
        obtain ⟨d, hd, hr, hm, -⟩ := callOK_call hc
        rw [elab_call_idM gs' ae f env (hext n d hd) args hm hr,
          elab_call_idM gs ae f env hd args hm hr]
        apply ih
        rw [zip_litSub]
        exact callOK_subst_lit gs d.body _ (hok n d hd)
    | seq a b =>
        simp only [callOK, Bool.and_eq_true] at hc
        simp only [elabAt, Circ.instantiate, key _ _ hc.1, key _ _ hc.2]
    | ite p a b =>
        simp only [callOK, Bool.and_eq_true] at hc
        simp only [elabAt, Circ.instantiate, key _ _ hc.1, key _ _ hc.2]
    | cif k b =>
        simp only [callOK] at hc
        simp only [elabAt, Circ.instantiate, key _ _ hc]
    | ctrl q b =>
        simp only [callOK] at hc
        simp only [elabAt, Circ.instantiate, key _ _ hc]
    | embed o b =>
        simp only [callOK] at hc
        simp only [elabAt, Circ.instantiate, key _ _ hc]
    | forRange v lo hi b =>
        simp only [callOK] at hc
        have hb : ∀ e, Circ.instantiate gs' ae f e b = Circ.instantiate gs ae f e b :=
          fun e ↦ key e b hc
        simp only [elabAt, Circ.instantiate, hb]
    | forRangeH v lo hi b =>
        simp only [callOK] at hc
        have hb : ∀ e, Circ.instantiate gs' ae f e b = Circ.instantiate gs ae f e b :=
          fun e ↦ key e b hc
        simp only [elabAt, Circ.instantiate, hb]
    | forRangeDown v hi b =>
        simp only [callOK] at hc
        have hb : ∀ e, Circ.instantiate gs' ae f e b = Circ.instantiate gs ae f e b :=
          fun e ↦ key e b hc
        simp only [elabAt, Circ.instantiate, hb]
    | cifPar v n k q b =>
        simp only [callOK] at hc
        have hb : ∀ e, Circ.instantiate gs' ae f e b = Circ.instantiate gs ae f e b :=
          fun e ↦ key e b hc
        simp only [elabAt, Circ.instantiate, hb]
    | _ => rfl

theorem gat_ext (hext : ∀ n d, gs.find n = some d → gs'.find n = some d)
    (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) {c : Circ} (hc : callOK gs c = true)
    {env : VarEnv} {off : Nat} {P : BaseCom dim} (h : GAt gs' ae dim env off c P) :
    GAt gs ae dim env off c P := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun g hg r ↦ by rw [← elab_ext hext hok g env c hc]; exact hf g hg r⟩

theorem elimCtrl_id {anc : GExpr} {b b' : Circ} (h : ElimCtrl slots anc b b')
    (hb : hasCtrl b = false) : b' = b := by
  induction h with
  | ctrlRz => simp [hasCtrl] at hb
  | ctrl => simp [hasCtrl] at hb
  | seq _ _ ihx ihy =>
      simp only [hasCtrl, Bool.or_eq_false_iff] at hb
      rw [ihx hb.1, ihy hb.2]
  | ite _ _ _ ihx ihy =>
      simp only [hasCtrl, Bool.or_eq_false_iff] at hb
      rw [ihx hb.1, ihy hb.2]
  | forRange _ _ _ _ ih => simp only [hasCtrl] at hb; rw [ih hb]
  | forRangeH _ _ _ _ ih => simp only [hasCtrl] at hb; rw [ih hb]
  | forRangeDown _ _ _ ih => simp only [hasCtrl] at hb; rw [ih hb]
  | _ => rfl

end FormalRV.Descent.Passes.P2bContract
