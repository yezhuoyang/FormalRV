import FormalRV.Descent.Passes.P2bContract.Check

/-!
# The conditions of P2b at every parameter point

`Check` decides the slot conditions (`WinOK`, `ProgOK`) and the facts about the source's wires
(`srcChk`) at one parameter point, by evaluation.  A proof for symbolic parameters cannot evaluate
a loop.  This module gives the rules such a proof composes:

* `SrcEv`: the source check passes at every fuel above a bound, with every named wire in a region
  `R` and, when asked, every gate well typed.  One rule per source construct (`SrcEv.seq`,
  `SrcEv.forRange`, `SrcEv.call`, the gates, ...); a loop's rule quantifies over its trips.
  `SrcEv.fct` and `SrcEv.noTouch` turn it into the two facts `ProgOK` and `ctrlElim_sound` ask of
  a source execution (`srcChk_sound`).
* `flatB` / `winOK_of_flat`: a body without a window (gates, sequences, branches, loops and
  identity calls whose callees have twins) meets `WinOK` at every parameter point where its
  scratch wire is clean.  The check is on the syntax, so it is evaluated once.
* `clean_basis`: a basis state that is zero on a list of wires is `Clean` on it, the input
  condition of `ctrlElim_sound`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b

variable {gs gs' : GadgetEnv} {ae : ArrEnv} {dim bd : Nat} {slots : SlotTable}
  {S : String → List String}

/-! ## §1. The source check, at every fuel above a bound -/

/-- A result of the source check with every wire in `R` and, when `wt`, the well-typed flag. -/
def GoodR (wt : Bool) (R : Nat → Prop) (x : Option (List Nat × Bool)) : Prop :=
  ∃ r, x = some r ∧ (wt = true → r.2 = true) ∧ ∀ w ∈ r.1, R w

/-- **The source check passes at every fuel from `n` on**, with every named wire in `R` and,
when `wt`, every gate well typed. -/
def SrcEv (gs : GadgetEnv) (ae : ArrEnv) (bd : Nat) (wt : Bool) (R : Nat → Prop) (n : Nat)
    (env : VarEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ F, n ≤ F → GoodR wt R (srcChk gs ae bd F env off c)

variable {wt : Bool} {R : Nat → Prop} {n : Nat} {env : VarEnv} {off : Nat}

theorem SrcEv.mono {m : Nat} {c : Circ} (h : SrcEv gs ae bd wt R n env off c) (hle : n ≤ m) :
    SrcEv gs ae bd wt R m env off c := fun F hF ↦ h F (by omega)

/-- A larger region, and the well-typed flag dropped. -/
theorem SrcEv.weaken {R' : Nat → Prop} {c : Circ} (h : SrcEv gs ae bd wt R n env off c)
    (hR : ∀ w, R w → R' w) : SrcEv gs ae bd false R' n env off c := by
  intro F hF
  obtain ⟨r, hr, -, hw⟩ := h F hF
  exact ⟨r, hr, (fun h ↦ absurd h Bool.false_ne_true), fun w hm ↦ hR w (hw w hm)⟩

theorem collect2_good {α : Type} (f : α → Option (List Nat × Bool)) :
    ∀ l : List α, (∀ a ∈ l, GoodR wt R (f a)) → GoodR wt R (collect2 f l)
  | [], _ => ⟨([], true), rfl, fun _ ↦ rfl, fun _ h ↦ by cases h⟩
  | a :: as, h => by
      obtain ⟨x, hx, hxt, hxw⟩ := h a (by simp)
      obtain ⟨xs, hxs, hxst, hxsw⟩ := collect2_good f as (fun b hb ↦ h b (by simp [hb]))
      obtain ⟨x1, x2⟩ := x
      obtain ⟨xs1, xs2⟩ := xs
      refine ⟨(x1 ++ xs1, x2 && xs2), by simp only [collect2, hx, hxs], fun hwt ↦ ?_, fun w hm ↦ ?_⟩
      · simp only [Bool.and_eq_true]
        exact ⟨hxt hwt, hxst hwt⟩
      · rcases List.mem_append.mp hm with hm | hm
        · exact hxw w hm
        · exact hxsw w hm

/-- Peel one fuel level. -/
theorem srcEv_succ {c : Circ}
    (h : ∀ F, n ≤ F → GoodR wt R (srcChk gs ae bd (F + 1) env off c)) :
    SrcEv gs ae bd wt R (n + 1) env off c := by
  intro F hF
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  exact h F (by omega)

theorem SrcEv.skip : SrcEv gs ae bd wt R (n + 1) env off .skip :=
  srcEv_succ fun _ _ ↦ ⟨([], true), by simp only [srcChk], fun _ ↦ rfl, fun _ h ↦ by cases h⟩

theorem gateOK_of_one {x : Nat} (h : x < bd) : gateOK bd [x] = true := by
  simp [gateOK, h]

theorem gateOK_of_two {x y : Nat} (hx : x < bd) (hy : y < bd) (hxy : x ≠ y) :
    gateOK bd [x, y] = true := by
  simp [gateOK, hx, hy, hxy]

theorem gateOK_of_three {x y z : Nat} (hx : x < bd) (hy : y < bd) (hz : z < bd) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : gateOK bd [x, y, z] = true := by
  simp [gateOK, hx, hy, hz, hxy, hxz, hyz]

theorem SrcEv.X {q : GExpr} (h : off + q.eval env ae < bd) (hR : R (off + q.eval env ae)) :
    SrcEv gs ae bd wt R (n + 1) env off (.X q) :=
  srcEv_succ fun _ _ ↦ ⟨([off + q.eval env ae],
    true), by simp only [srcChk, gateOK_of_one h, ite_true],
    fun _ ↦ rfl, fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact hR⟩

theorem SrcEv.H {q : GExpr} (h : off + q.eval env ae < bd) (hR : R (off + q.eval env ae)) :
    SrcEv gs ae bd wt R (n + 1) env off (.H q) :=
  srcEv_succ fun _ _ ↦ ⟨([off + q.eval env ae],
    true), by simp only [srcChk, gateOK_of_one h, ite_true],
    fun _ ↦ rfl, fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact hR⟩

theorem SrcEv.CX {a b : GExpr} (ha : off + a.eval env ae < bd) (hb : off + b.eval env ae < bd)
    (hab : a.eval env ae ≠ b.eval env ae) (Ra : R (off + a.eval env ae))
    (Rb : R (off + b.eval env ae)) : SrcEv gs ae bd wt R (n + 1) env off (.CX a b) :=
  srcEv_succ fun _ _ ↦ ⟨([off + a.eval env ae, off + b.eval env ae], true),
    by simp only [srcChk, gateOK_of_two ha hb (by omega), ite_true], fun _ ↦ rfl, fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Ra
      · exact Rb⟩

theorem SrcEv.CCX {a b t : GExpr} (ha : off + a.eval env ae < bd) (hb : off + b.eval env ae < bd)
    (ht : off + t.eval env ae < bd) (hab : a.eval env ae ≠ b.eval env ae)
    (hat : a.eval env ae ≠ t.eval env ae) (hbt : b.eval env ae ≠ t.eval env ae)
    (Ra : R (off + a.eval env ae)) (Rb : R (off + b.eval env ae)) (Rt : R (off + t.eval env ae)) :
    SrcEv gs ae bd wt R (n + 1) env off (.CCX a b t) :=
  srcEv_succ fun _ _ ↦ ⟨([off + a.eval env ae, off + b.eval env ae, off + t.eval env ae], true),
    by simp only [srcChk, gateOK_of_three ha hb ht (by omega) (by omega) (by omega), ite_true],
    fun _ ↦ rfl, fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact Ra
      · exact Rb
      · exact Rt⟩

theorem SrcEv.measure {q k : GExpr} (hq : off + q.eval env ae < bd) (hk : k.eval env ae < bd)
    (Rq : R (off + q.eval env ae)) (Rk : R (k.eval env ae)) :
    SrcEv gs ae bd wt R (n + 1) env off (.measure q k) :=
  srcEv_succ fun _ _ ↦ ⟨([off + q.eval env ae, k.eval env ae], true),
    by simp only [srcChk, gateOK_of_one hq, gateOK_of_one hk, Bool.and_self, ite_true], fun _ ↦ rfl,
    fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Rq
      · exact Rk⟩

theorem SrcEv.cif {k : GExpr} {b : Circ} (Rk : R (k.eval env ae))
    (hb : SrcEv gs ae bd wt R n env off b) : SrcEv gs ae bd wt R (n + 1) env off (.cif k b) :=
  srcEv_succ fun F hF ↦ by
    obtain ⟨r, hr, ht, hw⟩ := hb F hF
    refine ⟨(k.eval env ae :: r.1, r.2), by simp only [srcChk, hr, Option.map_some], ht,
      fun w hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Rk
    · exact hw w hm

/-- A controlled rotation: two wires, no well-typed flag. -/
theorem SrcEv.ctrlRz {cw q k : GExpr} (Rc : R (off + cw.eval env ae))
    (Rq : R (off + q.eval env ae)) :
    SrcEv gs ae bd false R (n + 1) env off (.ctrl cw (.Rz q k)) :=
  srcEv_succ fun _ _ ↦ ⟨([off + cw.eval env ae, off + q.eval env ae], false),
    by simp only [srcChk], (fun h ↦ absurd h Bool.false_ne_true), fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Rc
      · exact Rq⟩

/-- A controlled body: its wires and the control, no well-typed flag. -/
theorem SrcEv.ctrl {wt' : Bool} {cw : GExpr} {b : Circ} (hrz : RzHeadFree b = true)
    (Rc : R (off + cw.eval env ae)) (hb : SrcEv gs ae bd wt' R n env off b) :
    SrcEv gs ae bd false R (n + 1) env off (.ctrl cw b) :=
  srcEv_succ fun F hF ↦ by
    obtain ⟨r, hr, -, hw⟩ := hb F hF
    refine ⟨((off + cw.eval env ae) :: r.1, false), ?_, (fun h ↦ absurd h Bool.false_ne_true),
      fun w hm ↦ ?_⟩
    · cases b <;> first | (simp [RzHeadFree] at hrz; done) | simp [srcChk, RzHeadFree, hr]
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Rc
      · exact hw w hm

theorem SrcEv.embed {o : GExpr} {b : Circ}
    (hb : SrcEv gs ae bd wt R n env (off + o.eval env ae) b) :
    SrcEv gs ae bd wt R (n + 1) env off (.embed o b) :=
  srcEv_succ fun F hF ↦ by simpa only [srcChk] using hb F hF

theorem SrcEv.seq {x y : Circ} (hx : SrcEv gs ae bd wt R n env off x)
    (hy : SrcEv gs ae bd wt R n env off y) : SrcEv gs ae bd wt R (n + 1) env off (.seq x y) :=
  srcEv_succ fun F hF ↦ by
    obtain ⟨⟨x1, x2⟩, hx', hxt, hxw⟩ := hx F hF
    obtain ⟨⟨y1, y2⟩, hy', hyt, hyw⟩ := hy F hF
    refine ⟨(x1 ++ y1, x2 && y2), by simp only [srcChk, hx', hy'], fun h ↦ ?_, fun w hm ↦ ?_⟩
    · simp only [Bool.and_eq_true]
      exact ⟨hxt h, hyt h⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact hxw w hm
      · exact hyw w hm

theorem SrcEv.ite {p : GPred} {x y : Circ}
    (hx : p.eval env ae = true → SrcEv gs ae bd wt R n env off x)
    (hy : p.eval env ae = false → SrcEv gs ae bd wt R n env off y) :
    SrcEv gs ae bd wt R (n + 1) env off (.ite p x y) :=
  srcEv_succ fun F hF ↦ by
    cases hp : p.eval env ae with
    | true => simpa only [srcChk, hp, ite_true] using hx hp F hF
    | false => simpa only [srcChk, hp, Bool.false_eq_true, ite_false] using hy hp F hF

theorem SrcEv.forRange {v : String} {lo hi : GExpr} {b : Circ}
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      SrcEv gs ae bd wt R n ((v, lo.eval env ae + k) :: env) off b) :
    SrcEv gs ae bd wt R (n + 1) env off (.forRange v lo hi b) :=
  srcEv_succ fun F hF ↦ by
    simp only [srcChk]
    exact collect2_good _ _ (fun k hk ↦ h k (List.mem_range.mp hk) F hF)

theorem SrcEv.forRangeH {v : String} {lo hi : GExpr} {b : Circ}
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      SrcEv gs ae bd wt R n ((v, lo.eval env ae + k) :: env) off b) :
    SrcEv gs ae bd wt R (n + 1) env off (.forRangeH v lo hi b) :=
  srcEv_succ fun F hF ↦ by
    simp only [srcChk]
    exact collect2_good _ _ (fun k hk ↦ h k (List.mem_range.mp hk) F hF)

theorem SrcEv.forRangeDown {v : String} {hi : GExpr} {b : Circ}
    (h : ∀ k < hi.eval env ae, SrcEv gs ae bd wt R n ((v, k) :: env) off b) :
    SrcEv gs ae bd wt R (n + 1) env off (.forRangeDown v hi b) :=
  srcEv_succ fun F hF ↦ by
    simp only [srcChk]
    exact collect2_good _ _ (fun k hk ↦ h k (List.mem_range.mp hk) F hF)

/-- A call: the callee's body at its formals, at any smaller bound. -/
theorem SrcEv.call {g : String} {d : GadgetDef} {args : List GExpr} {m : MapExpr} {k : Nat}
    (hd : gs.find g = some d)
    (h : SrcEv gs ae bd wt R k (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) off d.body)
    (hle : k ≤ n) : SrcEv gs ae bd wt R (n + 1) env off (.call g args m) :=
  srcEv_succ fun F hF ↦ by simpa only [srcChk, hd] using h F (by omega)

/-- **What the frame needs of a controlled body's execution**, from the check at every fuel:
well typed, and off the control and the clean wires when these lie outside the region. -/
theorem SrcEv.fct (hgs : GadgetsOK gs) (hbd : bd ≤ dim) {b : Circ} (hb : callOK gs b = true)
    (h : SrcEv gs ae bd true R n env off b) {c : Nat} {W : List Nat} (hc : ¬ R c)
    (hW : ∀ w ∈ W, ¬ R w) (B : BaseCom dim) (hB : GAt gs ae dim env off b B) : Fct c W B := by
  obtain ⟨r, hr, ht, hw⟩ := h n le_rfl
  obtain ⟨h1, h2⟩ := srcChk_sound hgs hbd n env off b B r hb hB hr
  exact ⟨h2 (ht rfl), fun hm ↦ hc (hw c (h1 c (leafWires_sub_allW B c hm))),
    fun w hm hl ↦ hW w hm (hw w (h1 w (leafWires_sub_allW B w hl)))⟩

/-- **A source execution names no wire outside the region.** -/
theorem SrcEv.noTouch (hgs : GadgetsOK gs) (hbd : bd ≤ dim) {c : Circ} (hc : callOK gs c = true)
    (h : SrcEv gs ae bd wt R n env off c) {W : List Nat} (hW : ∀ w ∈ W, ¬ R w) (C : BaseCom dim)
    (hC : GAt gs ae dim env off c C) : NoTouch W C := by
  obtain ⟨r, hr, -, hw⟩ := h n le_rfl
  obtain ⟨h1, -⟩ := srcChk_sound hgs hbd n env off c C r hc hC hr
  exact fun w hm hl ↦ hW w hm (hw w (h1 w hl))

/-! ## §2. Bodies without a window -/

/-- A body without a window: gates, sequences, branches, loops, and identity calls to gadgets
that have a twin, fresh twin formals and a body of the same kind. -/
def flatB (slots : SlotTable) (gs gs' : GadgetEnv) (S : String → List String) : Nat → Circ → Bool
  | 0, _ => false
  | F + 1, c =>
    match c with
    | .skip => true
    | .X _ => true
    | .CX _ _ => true
    | .H _ => true
    | .Rz _ _ => true
    | .CCX _ _ _ => true
    | .seq x y => flatB slots gs gs' S F x && flatB slots gs gs' S F y
    | .ite _ x y => flatB slots gs gs' S F x && flatB slots gs gs' S F y
    | .forRange _ _ _ b => flatB slots gs gs' S F b
    | .forRangeH _ _ _ b => flatB slots gs gs' S F b
    | .forRangeDown _ _ b => flatB slots gs gs' S F b
    | .call n _ _ =>
        match gs.find n with
        | some d => twinOfB slots gs' n d && freshTwinB S d && flatB slots gs gs' S F d.body
        | none => false
    | _ => false

/-- **A body without a window meets the slot conditions at every parameter point** where the
frame's scratch wire is clean: the only condition that reads the point is the one at a `CCX`. -/
theorem winOK_of_flat : ∀ (F : Nat) (c : Circ), flatB slots gs gs' S F c = true →
    ∀ (env : VarEnv) (off cv av : Nat) (W : List Nat), off + av ∈ W →
      WinOK slots gs gs' S ae F env off cv av W c := by
  intro F
  induction F with
  | zero => intro _ h; simp [flatB] at h
  | succ F ih =>
    intro c h env off cv av W hav
    cases c with
    | skip => trivial
    | X _ => trivial
    | CX _ _ => trivial
    | H _ => trivial
    | Rz _ _ => trivial
    | CCX _ _ _ => exact hav
    | seq x y =>
        simp only [flatB, Bool.and_eq_true] at h
        exact ⟨ih x h.1 env off cv av W hav, ih y h.2 env off cv av W hav⟩
    | ite p x y =>
        simp only [flatB, Bool.and_eq_true] at h
        simp only [WinOK]
        split
        · exact ih x h.1 env off cv av W hav
        · exact ih y h.2 env off cv av W hav
    | forRange v lo hi b =>
        simp only [flatB] at h
        exact fun k _ ↦ ih b h _ off cv av W hav
    | forRangeH v lo hi b =>
        simp only [flatB] at h
        exact fun k _ ↦ ih b h _ off cv av W hav
    | forRangeDown v hi b =>
        simp only [flatB] at h
        exact fun k _ ↦ ih b h _ off cv av W hav
    | call n args m =>
        simp only [flatB] at h
        split at h
        · rename_i d hd
          simp only [Bool.and_eq_true] at h
          exact ⟨d, hd, twinOf_of_b h.1.1, freshTwin_of_b h.1.2, ih d.body h.2 _ off cv av W hav⟩
        · cases h
    | embed _ _ => simp [flatB] at h
    | measure _ _ => simp [flatB] at h
    | prim _ _ => simp [flatB] at h
    | cif _ _ => simp [flatB] at h
    | cifPar _ _ _ _ _ => simp [flatB] at h
    | ctrl _ _ => simp [flatB] at h

/-! ## §3. A basis state that is zero on the clean wires -/

open Matrix in
/-- `|f⟩⟨f|` is clean on in-range wires where `f` is `false`.  `hW` is needed: a wire outside
the register makes `cleanP` zero. -/
theorem clean_basis {dim : Nat} (W : List Nat) (f : Nat → Bool)
    (hW : ∀ w ∈ W, w < dim) (hf : ∀ w ∈ W, f w = false) :
    Clean W (f_to_vec dim f * (f_to_vec dim f)ᴴ) := by
  have h1 : cleanP dim W * f_to_vec dim f = f_to_vec dim f := cleanP_clean hW hf
  have h2 : (f_to_vec dim f)ᴴ * cleanP dim W = (f_to_vec dim f)ᴴ := by
    have e := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, cleanP_herm] at e
  unfold Clean
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2]

#verify_clean clean_basis
#verify_clean SrcEv.fct
#verify_clean SrcEv.noTouch
#verify_clean winOK_of_flat

end FormalRV.Descent.Passes.P2bContract
