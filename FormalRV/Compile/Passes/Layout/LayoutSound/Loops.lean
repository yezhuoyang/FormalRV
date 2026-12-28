import FormalRV.Compile.Passes.Layout.LayoutSound.Measure

/-!
# L5 soundness: loops and loop exports

The loop invariant `LastHolds`: between trips the bindings from before the loop hold except at the
slots the body may write. The facts a loop exports to the code after it are `ExportFacts`
(`exportOK_facts`), folded over the trips by `export_fold` and `export_fold_fresh`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame
  FusedGate Trio toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}
variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §6. Loops -/

/-- The bindings `pre` a loop's last trip made, read in that trip's environment `env'`, hold
outright and lie below the record cursor `c`. -/
def LastHolds (env' : Env) (pre : List Entry) (c : Nat) (s : SState lw) (t : TState width) :
    Prop :=
  Holds env' s.records t.records (fun _ _ ↦ False) pre ∧ Fresh env' c pre

theorem shift_lit_records (env : Env) (c W : Cursors) (j : Nat) :
    env.recAt (c.shift (.lit j) W).records = env.recAt c.records + j * env.eval W.records := by
  simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit]
  omega

theorem shift_lit_logical (env : Env) (c W : Cursors) (j : Nat) :
    env.eval (c.shift (.lit j) W).logical = env.eval c.logical + j * env.eval W.logical := by
  simp only [Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit]

theorem pbarriers_freeVars (W : List IdxExpr) (ports : List PEntry) :
    (W.map PEntry.barrier ++ ports).flatMap PEntry.freeVars = ports.flatMap PEntry.freeVars := by
  induction W with
  | nil => rfl
  | cons w W ih => simp [PEntry.freeVars, ih]

theorem holds_split (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (pre : List Entry) (e : Entry) (rest : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop)
    (h : Holds env src tgt H (pre ++ e :: rest)) :
    e.Asserts env src tgt (fun r i ↦ H r i ∨ ∃ e' ∈ pre, e'.hides env r i) :=
  (holds_append env src tgt (e :: rest) pre H h).1

theorem fresh_of_each (env : Env) (c : Nat) :
    ∀ X : List Entry, (∀ e ∈ X, Fresh env c [e]) → Fresh env c X
  | [], _ => trivial
  | e :: X, h => fresh_append_intro env c X [e] (h e (List.mem_cons_self ..))
      (fresh_of_each env c X (fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')))


/-- Entries that each hold outright hold under any hiding. -/
theorem holds_of_asserts (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) :
    ∀ (X : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      (∀ e ∈ X, e.Asserts env src tgt (fun _ _ ↦ False)) → Holds env src tgt H X
  | [], _, _ => trivial
  | e :: X, _, h => ⟨asserts_mono (fun _ _ hf ↦ hf.elim) e (h e (List.mem_cons_self ..)),
      holds_of_asserts env src tgt X _ (fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))⟩

/-- Bindings inserted below the newest ones `X` shadow only older ones. -/
theorem holds_insert (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (L recs : List Entry) :
    ∀ (X : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds env src tgt H (X ++ recs) → Holds env src tgt (fun _ _ ↦ False) L →
        Holds env src tgt H (X ++ (L ++ recs))
  | [], H, h, hL => holds_append_intro env src tgt recs L H
      (holds_weaken env src tgt L _ _ (fun _ _ hf ↦ hf.elim) hL)
      (holds_weaken env src tgt recs _ _ (fun _r _i hri ↦ Or.inl hri) h)
  | _ :: X, _, ⟨h1, h2⟩, hL => ⟨h1, holds_insert env src tgt L recs X _ h2 hL⟩

theorem hides_reg {env : Env} {e : Entry} {r : FormalRV.QParamPPM.CReg} {i : Nat}
    (h : e.hides env r i) : r = e.slot.reg :=
  (hides_covers env h).1

/-- The first component of a fresh entry in a fresh list. -/
theorem fresh_split (env : Env) (c : Nat) (e : Entry) (rest : List Entry) (pre : List Entry)
    (h : Fresh env c (pre ++ e :: rest)) : Fresh env c [e] := by
  have h' := fresh_append env c (e :: rest) pre h
  cases e with
  | bound _ _ => exact ⟨h'.1, trivial⟩
  | barrier _ => trivial
  | family _ _ _ _ _ => exact ⟨h'.1, trivial⟩
  | frozen _ _ => exact ⟨h'.1, trivial⟩

/-- What `exportOK` gives. -/
structure ExportFacts (b : VProg) (v : String) (start stop : LState) (e : Export) : Prop where
  xv : e.x ≠ v
  site : v ∉ e.site.idx.freeVars []
  bandLo : v ∉ e.band.lo.freeVars []
  bandHi : v ∉ e.band.hi.freeVars []
  mono : posConst (.sub (e.site.idx.subst [(e.x, .add (.var e.x) (.lit 1))]) e.site.idx) = true
  found : ∃ band, lookup [] ⟨e.site.idx.subst [(e.x, .var v)], e.site.reg⟩ stop.recs = some band ∧
    Core.Symbolic.norm (e.band.lo.subst [(e.x, .var v)]) = FormalRV.Core.Symbolic.norm band.lo ∧
    Core.Symbolic.norm (e.band.hi.subst [(e.x, .var v)]) = FormalRV.Core.Symbolic.norm band.hi
  pre : ∀ en ∈ stop.recs.take (stop.recs.length - start.recs.length), en.slot.reg = e.site.reg →
    ∃ s band, en = .bound s band ∧
      Core.Symbolic.norm s.idx = FormalRV.Core.Symbolic.norm (e.site.idx.subst [(e.x, .var v)])

theorem exportOK_facts {b : VProg} {v : String} {start stop : LState} {e : Export}
    (h : exportOK sums b v start stop e = true) : ExportFacts b v start stop e := by
  unfold exportOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hxv⟩, hvs⟩, hvl⟩, hvh⟩, hmono⟩, hmatch⟩, hall⟩, _⟩ := h
  refine ⟨by simpa using hxv, by simpa using hvs, by simpa using hvl, by simpa using hvh, hmono,
    ?_, ?_⟩
  · split at hmatch
    · rename_i band hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      exact ⟨band, hb, hmatch.1, hmatch.2⟩
    · cases hmatch
  · intro en hen hreg
    have := List.all_eq_true.mp hall en hen
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with hne | hb
    · exact absurd hreg hne
    · cases en with
      | bound s band => exact ⟨s, band, rfl, by simpa using hb⟩
      | barrier _ => simp at hb
      | family _ _ _ _ _ => simp at hb
      | frozen _ _ => simp at hb

/-- A register not among the earlier exports' registers is hidden by none of their families. -/
theorem not_hides_other {env : Env} {lo hi : IdxExpr} {exA : List Export}
    {r : FormalRV.QParamPPM.CReg} (hr : r ∉ exA.map (·.site.reg)) {i : Nat} :
    ¬ ∃ e' ∈ exA.map (·.entry lo hi), e'.hides env r i := by
  rintro ⟨e', he', hh⟩
  obtain ⟨e'', he'', rfl⟩ := List.mem_map.mp he'
  exact hr (List.mem_map.mpr ⟨e'', he'', (hides_reg hh).symm⟩)

theorem reg_not_before {ex exA exB : List Export} {e : Export} (hsplit : ex = exA ++ e :: exB)
    (hexn : (ex.map (·.site.reg)).Nodup) : e.site.reg ∉ exA.map (·.site.reg) := by
  intro hm
  rw [hsplit, List.map_append, List.map_cons] at hexn
  exact List.disjoint_of_nodup_append hexn hm (List.mem_cons_self ..)

/-- **A trip folds into its loop's family.**  At the end of trip `j`, with `v` at `l + j`, the
family of export `e` holds with `v` at `l + j + 1`: the slots of the earlier trips are
untouched, since the trip rebinds only its own slot and the slot increases with the trip; the
trip's own slot holds the band `lookup` finds. -/
theorem export_fold {env : Env} {v : String} {lo : IdxExpr} {b : VProg} {start stop : LState}
    {ex exA exB : List Export} {e : Export} {rest : List Entry} {l j : Nat}
    (hsplit : ex = exA ++ e :: exB) (hexn : (ex.map (·.site.reg)).Nodup)
    (hok : ExportFacts b v start stop e)
    (hstart : start.recs = famTrip ex lo v ++ rest) {pre : List Entry}
    (hpre : stop.recs = pre ++ start.recs) (hvlo : v ∉ lo.freeVars []) (hl : env.eval lo = l)
    {src : FormalRV.QParamPPM.CReg → Nat → Bool} {tgt : Nat → Bool}
    (hholds : Holds (env.bind v (l + j)) src tgt (fun _ _ ↦ False) stop.recs) :
    (e.entry lo (.var v)).Asserts (env.bind v (l + (j + 1))) src tgt (fun _ _ ↦ False) := by
  obtain ⟨_, hvs, hvbl, hvbh, hmono, ⟨b', hb', hbl, hbh⟩, hpres⟩ := hok
  have htake : stop.recs.take (stop.recs.length - start.recs.length) = pre := by
    rw [hpre]; simp
  rw [htake] at hpres
  have hvj : (env.bind v (l + j)).eval (.var v) = l + j := Env.eval_bind_self _ _ _
  have hlo : ∀ a, (env.bind v a).eval lo = l := fun a ↦ by
    rw [(envAgreeOn_bind env hvlo a).eval (fun _ h ↦ h)]; exact hl
  simp only [Export.entry, Entry.Asserts]
  intro n hn1 hn2 _
  rw [hlo] at hn1
  rw [Env.eval_bind_self] at hn2
  show src e.site.reg (((env.bind v (l + (j + 1))).bind e.x n).eval e.site.idx) =
    parity tgt (((env.bind v (l + (j + 1))).bind e.x n).recAt e.band.lo)
      (((env.bind v (l + (j + 1))).bind e.x n).recAt e.band.hi)
  rw [Env.eval_bind_other env hvs, Env.recAt_bind_other env hvbl, Env.recAt_bind_other env hvbh]
  by_cases hn : n < l + j
  · have hrecs : stop.recs = (pre ++ exA.map (·.entry lo (.var v))) ++
        e.entry lo (.var v) :: (exB.map (·.entry lo (.var v)) ++ rest) := by
      rw [hpre, hstart, famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    rw [hrecs] at hholds
    have ha := holds_split (env.bind v (l + j)) src tgt _ _ _ _ hholds
    have := ha n (by rw [hlo]; exact hn1) (by rw [hvj]; exact hn) (by
      rintro (hF | ⟨e', he', hh⟩)
      · exact hF
      · rcases List.mem_append.mp he' with hp | ha'
        · have hreg := hides_reg hh
          obtain ⟨s, bb, rfl, hb⟩ := hpres e' hp hreg.symm
          obtain ⟨_, hi⟩ := hh
          have hs := FormalRV.Core.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hb
            ((env.bind v (l + j)).vars ++ (env.bind v (l + j)).globals) (env.bind v (l + j)).arrays
          have hs' : (env.bind v (l + j)).eval s.idx =
              ((env.bind v (l + j)).bind e.x (l + j)).eval e.site.idx := by
            have h2 := Env.eval_subst1 (env.bind v (l + j)) e.x (.var v) e.site.idx
            rw [hvj] at h2
            exact hs.trans h2
          rw [hs', Env.eval_bind_other env hvs, Env.eval_bind_other env hvs] at hi
          exact absurd hi (ne_of_lt (slot_strictMono env hmono hn))
        · exact not_hides_other (reg_not_before hsplit hexn) ⟨e', ha', hh⟩)
    rwa [Env.eval_bind_other env hvs, Env.recAt_bind_other env hvbl,
      Env.recAt_bind_other env hvbh] at this
  · have hnj : n = l + j := by omega
    subst hnj
    have hlk := lookup_holds (env.bind v (l + j)) src tgt (F := []) (fun _ h ↦ by cases h) _
      stop.recs _ b' hb' not_false hholds
    have e1 : (env.bind v (l + j)).recAt b'.lo =
        (env.bind v (l + j)).recAt (e.band.lo.subst [(e.x, .var v)]) := by
      simp only [Env.recAt]
      congr 1
      exact (FormalRV.Core.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hbl _ _).symm
    have e2 : (env.bind v (l + j)).recAt b'.hi =
        (env.bind v (l + j)).recAt (e.band.hi.subst [(e.x, .var v)]) := by
      simp only [Env.recAt]
      congr 1
      exact (FormalRV.Core.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hbh _ _).symm
    rw [e1, e2, Env.recAt_subst1, Env.recAt_subst1, hvj, Env.recAt_bind_other env hvbl,
      Env.recAt_bind_other env hvbh] at hlk
    show src e.site.reg ((env.bind e.x (l + j)).eval e.site.idx) = _
    rw [← hlk]
    congr 1
    rw [Env.eval_subst1, hvj, Env.eval_bind_other env hvs]

/-- The family of export `e` is fresh below the next trip's cursor. -/
theorem export_fold_fresh {env : Env} {v : String} {lo : IdxExpr} {b : VProg}
    {start stop : LState} {ex exA exB : List Export} {e : Export} {rest : List Entry} {l j c : Nat}
    (hsplit : ex = exA ++ e :: exB) (hok : ExportFacts b v start stop e)
    (hstart : start.recs = famTrip ex lo v ++ rest) {pre : List Entry}
    (hpre : stop.recs = pre ++ start.recs) (hvlo : v ∉ lo.freeVars []) (hl : env.eval lo = l)
    (hfresh : Fresh (env.bind v (l + j)) (env.bind v (l + j) |>.recAt stop.cur.records) stop.recs)
    (hc : (env.bind v (l + j)).recAt stop.cur.records ≤ c) :
    Fresh (env.bind v (l + (j + 1))) c [e.entry lo (.var v)] := by
  obtain ⟨_, hvs, hvbl, hvbh, hmono, ⟨b', hb', hbl, hbh⟩, hpres⟩ := hok
  have hvj : (env.bind v (l + j)).eval (.var v) = l + j := Env.eval_bind_self _ _ _
  have hlo : ∀ a, (env.bind v a).eval lo = l := fun a ↦ by
    rw [(envAgreeOn_bind env hvlo a).eval (fun _ h ↦ h)]; exact hl
  simp only [Export.entry, Fresh, and_true]
  intro n hn1 hn2
  rw [hlo] at hn1
  rw [Env.eval_bind_self] at hn2
  rw [Env.recAt_bind_other env hvbh]
  by_cases hn : n < l + j
  · have hrecs : stop.recs = (pre ++ exA.map (·.entry lo (.var v))) ++
        e.entry lo (.var v) :: (exB.map (·.entry lo (.var v)) ++ rest) := by
      rw [hpre, hstart, famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    rw [hrecs] at hfresh
    have hf := (fresh_split _ _ _ _ _ hfresh).1 n (by rw [hlo]; exact hn1) (by rw [hvj]; exact hn)
    rw [Env.recAt_bind_other env hvbh] at hf
    omega
  · have hnj : n = l + j := by omega
    subst hnj
    have hf := lookup_fresh (env.bind v (l + j)) (F := []) (fun _ h ↦ by cases h) _ _ stop.recs b'
      hb' hfresh
    have e2 : (env.bind v (l + j)).recAt b'.hi =
        (env.bind v (l + j)).recAt (e.band.hi.subst [(e.x, .var v)]) := by
      simp only [Env.recAt]
      congr 1
      exact (FormalRV.Core.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hbh _ _).symm
    rw [e2, Env.recAt_subst1, hvj, Env.recAt_bind_other env hvbh] at hf
    omega

end FormalRV.Compile.Passes.Layout
