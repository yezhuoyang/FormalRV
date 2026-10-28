import FormalRV.Examples.Grover.GadgetSpec

/-!
# Grover depth: the serialisation rungs

This part adds the rungs of `FormalRV.Shor.Program.Layering.Serial` that the depth proof needs, as
general rules beside the serialisation layer of `FormalRV/QParam/DepthOne.lean`. `opSupports_forRange_eq`
gives `opSupports` on a loop equationally; `Ripple_foldl_range` and `Ripple_unrollAsc` carry `Ripple`
through the loop fold, `Ripple_reverse` through reversal, `Ripple_palindrome_mid` and
`Ripple_repeat` through palindromes and repeated blocks, and `mem_foldl_append_of_mem` gives
membership through the loop fold. Each rule has a negative control (`f1_negative_control` and its
neighbours).
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Shor.Program.Layering.Serial

open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.GateLang

/-! ## §H. F1 — `opSupports` on a loop, equationally.  (foundation lane) -/

theorem foldl_append_acc {α : Type} (L : Nat → List α) :
    ∀ (l : List Nat) (acc : List α),
      l.foldl (fun a k => a ++ L k) acc = acc ++ l.foldl (fun a k => a ++ L k) [] := by
  intro l
  induction l with
  | nil => intro acc; exact (List.append_nil acc).symm
  | cons k r ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih (acc ++ L k), ih (List.nil ++ L k),
        List.nil_append, List.append_assoc]

theorem opSupports_fold_some (F : Nat → Option (List (Bool × List Nat)))
    (L : Nat → List (Bool × List Nat)) :
    ∀ (l : List Nat), (∀ k ∈ l, F k = some (L k)) → ∀ (acc : List (Bool × List Nat)),
      (l.foldl (fun a k => match a, F k with
          | some x, some y => some (x ++ y) | _, _ => none) (some acc))
        = some (l.foldl (fun a k => a ++ L k) acc) := by
  intro l
  induction l with
  | nil => intro _ acc; rfl
  | cons k r ih =>
      intro hall acc
      have hk : F k = some (L k) := hall k (List.mem_cons_self ..)
      rw [List.foldl_cons, List.foldl_cons]
      show (r.foldl _ (match some acc, F k with
              | some x, some y => some (x ++ y) | _, _ => none)) = _
      rw [hk]
      exact ih (fun j hj => hall j (List.mem_cons_of_mem _ hj)) (acc ++ L k)

theorem opSupports_foldl_seq (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (L : Nat → List (Bool × List Nat)) :
    ∀ (l : List Nat), (∀ k ∈ l, opSupports env aenv off ctrls deps (g k) = some (L k)) →
      ∀ (seed : Circ) (X : List (Bool × List Nat)),
        opSupports env aenv off ctrls deps seed = some X →
        opSupports env aenv off ctrls deps (l.foldl (fun acc k => acc ⨾ g k) seed)
          = some (l.foldl (fun a k => a ++ L k) X) := by
  intro l
  induction l with
  | nil => intro _ seed X hX; exact hX
  | cons k r ih =>
      intro hall seed X hX
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (fun j hj => hall j (List.mem_cons_of_mem _ hj)) (seed ⨾ g k) (X ++ L k)
        (opSupports_seq_eq env aenv off ctrls deps seed (g k) X (L k) hX
          (hall k (List.mem_cons_self ..)))

theorem opSupports_unrollAsc (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (L : Nat → List (Bool × List Nat)) (m : Nat)
    (h : ∀ k, k < m → opSupports env aenv off ctrls deps (g k) = some (L k)) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
      = some ((List.range m).foldl (fun a k => a ++ L k) []) :=
  opSupports_foldl_seq env aenv off ctrls deps g L (List.range m)
    (fun k hk => h k (List.mem_range.mp hk)) Circ.skip [] rfl

theorem opSupports_forRange_eq (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (L : Nat → List (Bool × List Nat))
    (h : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b = some (L k)) :
    opSupports env aenv off ctrls deps (Circ.forRange v lo hi b)
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => a ++ L k) []) :=
  opSupports_fold_some
    (fun k => opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b) L
    (List.range (hi.eval env aenv - lo.eval env aenv))
    (fun k hk => h k (List.mem_range.mp hk)) []

private def f1Good (_ : Nat) : Circ := Circ.X (.lit 0)
private def f1Bad (k : Nat) : Circ := if k = 1 then Circ.prim "bad" [] else Circ.X (.lit 0)

theorem f1_positive_control :
    opSupports [] [] 0 [] [] (FormalRV.QParam.unrollAsc f1Good 3)
      = some [(false, [0]), (false, [0]), (false, [0])] := rfl

theorem f1_negative_control :
    opSupports [] [] 0 [] [] (FormalRV.QParam.unrollAsc f1Bad 3) = none := rfl

/-! ## §I. F2 — `Ripple` under the loop fold.  (foundation lane) -/

theorem Ripple_of_all_cliff (bound : Nat) : ∀ (L : List (Bool × List Nat)),
    (∀ op ∈ L, op.1 = false) → ∀ (p : Option (List Nat)), Ripple bound p L := by
  intro L
  induction L with
  | nil => intro _ p; trivial
  | cons a t ih =>
      intro hall p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (fun op hop => hall op (List.mem_cons_of_mem _ hop)) p
      · exact absurd (hall (true, s) (List.mem_cons_self ..)) (by simp)

/-- NEW (BANDS LANE): the `lastTagged` mirror of `Ripple_of_all_cliff`. -/
theorem lastTagged_of_all_cliff : ∀ (L : List (Bool × List Nat)),
    (∀ op ∈ L, op.1 = false) → ∀ (p : Option (List Nat)), lastTagged p L = p := by
  intro L
  induction L with
  | nil => intro _ p; rfl
  | cons a t ih =>
      intro hall p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (fun op hop => hall op (List.mem_cons_of_mem _ hop)) p
      · exact absurd (hall (true, s) (List.mem_cons_self ..)) (by simp)

theorem Ripple_foldl_range (bound : Nat) (L : Nat → List (Bool × List Nat))
    (P : Nat → Option (List Nat) → Prop) (p : Option (List Nat)) (acc : List (Bool × List Nat))
    (hacc : Ripple bound p acc) (h0 : P 0 (lastTagged p acc)) :
    ∀ (m : Nat),
      (∀ k, k < m → ∀ q, P k q → Ripple bound q (L k) ∧ P (k + 1) (lastTagged q (L k))) →
      Ripple bound p ((List.range m).foldl (fun a k => a ++ L k) acc)
        ∧ P m (lastTagged p ((List.range m).foldl (fun a k => a ++ L k) acc)) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hacc, h0⟩
  | succ j ih =>
      intro hstep
      obtain ⟨hr, hp⟩ := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
      have hrange : (List.range (j + 1)).foldl (fun a k => a ++ L k) acc
          = ((List.range j).foldl (fun a k => a ++ L k) acc) ++ L j := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hcell, hnext⟩ := hstep j (Nat.lt_succ_self j) _ hp
      rw [hrange, lastTagged_append]
      exact ⟨(Ripple_append bound _ _ p).mpr ⟨hr, hcell⟩, hnext⟩

theorem Ripple_unrollAsc (bound : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ) (L : Nat → List (Bool × List Nat))
    (P : Nat → Option (List Nat) → Prop) (m : Nat) (p : Option (List Nat))
    (hsome : ∀ k, k < m → opSupports env aenv off ctrls deps (g k) = some (L k))
    (hstep : ∀ k, k < m → ∀ q, P k q → Ripple bound q (L k) ∧ P (k + 1) (lastTagged q (L k)))
    (h0 : P 0 p) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
        = some ((List.range m).foldl (fun a k => a ++ L k) [])
      ∧ Ripple bound p ((List.range m).foldl (fun a k => a ++ L k) [])
      ∧ P m (lastTagged p ((List.range m).foldl (fun a k => a ++ L k) [])) := by
  have h := Ripple_foldl_range bound L P p [] (Ripple_nil bound p) h0 m hstep
  exact ⟨opSupports_unrollAsc env aenv off ctrls deps g L m hsome, h.1, h.2⟩

private def f2Bad : Nat → List (Bool × List Nat)
  | 0 => [(true, [0, 1, 2])]
  | _ => [(true, [3, 4, 5])]

theorem f2_negative_control :
    Ripple 10 none (f2Bad 0) ∧ Ripple 10 none (f2Bad 1)
      ∧ ¬ Ripple 10 none ((List.range 2).foldl (fun a k => a ++ f2Bad k) []) := by
  refine ⟨⟨fun l hl => absurd hl (by simp), trivial⟩,
          ⟨fun l hl => absurd hl (by simp), trivial⟩, ?_⟩
  intro h
  have hfold : (List.range 2).foldl (fun a k => a ++ f2Bad k) []
      = [(true, [0, 1, 2]), (true, [3, 4, 5])] := rfl
  rw [hfold] at h
  obtain ⟨w, hw1, hw2, -⟩ := h.2.1 [0, 1, 2] rfl
  simp at hw1 hw2
  omega

/-! ## §J. F3 — `Ripple` under reversal.  (foundation lane) -/

def firstTagged : List (Bool × List Nat) → Option (List Nat)
  | []              => none
  | (true,  s) :: _ => some s
  | (false, _) :: r => firstTagged r

theorem firstTagged_nil : firstTagged [] = none := rfl

theorem firstTagged_true (s : List Nat) (r : List (Bool × List Nat)) :
    firstTagged ((true, s) :: r) = some s := rfl

theorem firstTagged_false (s : List Nat) (r : List (Bool × List Nat)) :
    firstTagged ((false, s) :: r) = firstTagged r := rfl

theorem lastTagged_split : ∀ (L : List (Bool × List Nat)) (p : Option (List Nat)),
    (lastTagged none L = none ∧ lastTagged p L = p)
      ∨ (∃ s, lastTagged none L = some s ∧ lastTagged p L = some s) := by
  intro L
  induction L with
  | nil => intro p; exact Or.inl ⟨rfl, rfl⟩
  | cons a t ih =>
      intro p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih p
      · rcases ih (some s) with ⟨h1, h2⟩ | ⟨s', h1, h2⟩
        · exact Or.inr ⟨s, h2, h2⟩
        · exact Or.inr ⟨s', h2, h2⟩

theorem lastTagged_none_some (L : List (Bool × List Nat)) (p : Option (List Nat)) (l : List Nat)
    (h : lastTagged none L = some l) : lastTagged p L = some l := by
  rcases lastTagged_split L p with ⟨h1, -⟩ | ⟨s, h1, h2⟩
  · exact absurd (h1.symm.trans h) (by simp)
  · rw [h2, ← Option.some_inj.mp (h1.symm.trans h)]

theorem lastTagged_of_firstTagged_none : ∀ (L : List (Bool × List Nat)),
    firstTagged L = none → ∀ (p : Option (List Nat)), lastTagged p L = p := by
  intro L
  induction L with
  | nil => intro _ p; rfl
  | cons a t ih =>
      intro h p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih h p
      · exact absurd h (by simp [firstTagged])

theorem lastTagged_none_reverse : ∀ (L : List (Bool × List Nat)),
    lastTagged none L.reverse = firstTagged L := by
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
      obtain ⟨b, s⟩ := a
      rw [List.reverse_cons, lastTagged_append]
      cases b
      · rw [ih]; rfl
      · rfl

theorem Ripple_firstTagged (bound : Nat) : ∀ (L : List (Bool × List Nat))
    (p : Option (List Nat)), Ripple bound p L → ∀ (l : List Nat), p = some l →
      ∀ (f : List Nat), firstTagged L = some f → ∃ w, w ∈ l ∧ w ∈ f ∧ w < bound := by
  intro L
  induction L with
  | nil => intro _ _ _ _ f hf; exact absurd hf (by simp [firstTagged])
  | cons a t ih =>
      intro p hrip l hp f hf
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih p hrip l hp f hf
      · obtain rfl : s = f := Option.some_inj.mp hf
        exact hrip.1 l hp

theorem Ripple_reverse_gen (bound : Nat) : ∀ (L : List (Bool × List Nat))
    (p q : Option (List Nat)), Ripple bound p L →
      (∀ l, lastTagged none L = some l → ∀ l', q = some l' → ∃ w, w ∈ l' ∧ w ∈ l ∧ w < bound) →
      Ripple bound q L.reverse := by
  intro L
  induction L with
  | nil => intro _ q _ _; exact Ripple_nil bound q
  | cons a t ih =>
      intro p q hrip hturn
      obtain ⟨b, s⟩ := a
      rw [List.reverse_cons]
      cases b
      · refine (Ripple_append bound _ _ q).mpr ⟨ih p q hrip hturn, ?_⟩
        exact trivial
      · obtain ⟨hsh, hrest⟩ := hrip
        refine (Ripple_append bound _ _ q).mpr ⟨?_, ?_⟩
        · refine ih (some s) q hrest ?_
          intro l hl l' hq
          exact hturn l (lastTagged_none_some t (some s) l hl) l' hq
        · refine ⟨?_, trivial⟩
          intro l hl
          rcases lastTagged_split t.reverse q with ⟨h1, h2⟩ | ⟨s', h1, h2⟩
          · have hft : firstTagged t = none := by rw [← lastTagged_none_reverse]; exact h1
            have hq : q = some l := by rw [← h2]; exact hl
            have hlast : lastTagged (some s) t = some s :=
              lastTagged_of_firstTagged_none t hft (some s)
            exact hturn s hlast l hq
          · have hls : l = s' := (Option.some_inj.mp (h2.symm.trans hl)).symm
            have hft : firstTagged t = some s' := by rw [← lastTagged_none_reverse]; exact h1
            obtain ⟨w, hw1, hw2, hw3⟩ := Ripple_firstTagged bound t (some s) hrest s rfl s' hft
            exact ⟨w, by rw [hls]; exact hw2, hw1, hw3⟩

theorem Ripple_reverse (bound : Nat) (L : List (Bool × List Nat)) (h : Ripple bound none L) :
    Ripple bound none L.reverse :=
  Ripple_reverse_gen bound L none none h (fun _ _ _ hq => absurd hq (by simp))

private def f3Blk : List (Bool × List Nat) := [(true, [5, 0]), (true, [0, 1])]

theorem f3_negative_control :
    Ripple 10 (some [5]) f3Blk ∧ ¬ Ripple 10 (some [5]) f3Blk.reverse := by
  refine ⟨⟨fun l hl => ⟨5, ?_, by simp, by omega⟩, ⟨fun l hl => ⟨0, ?_, by simp, by omega⟩,
      trivial⟩⟩, ?_⟩
  · obtain rfl : [5] = l := Option.some_inj.mp hl; simp
  · obtain rfl : [5, 0] = l := Option.some_inj.mp hl; simp
  · intro h
    have hrev : f3Blk.reverse = [(true, [0, 1]), (true, [5, 0])] := rfl
    rw [hrev] at h
    obtain ⟨w, hw1, hw2, -⟩ := h.1 [5] rfl
    simp at hw1 hw2
    omega

/-! ## §K. F4 — the two convenience rules.  (foundation lane) -/

theorem Ripple_of_common_wire_none (bound w : Nat) (hwb : w < bound)
    (sups : List (Bool × List Nat)) (h : ∀ op ∈ sups, op.1 = true → w ∈ op.2) :
    Ripple bound none sups :=
  Ripple_of_common_wire bound w hwb sups none h (fun _ hl => absurd hl (by simp))

theorem Ripple_append_reverse (bound : Nat) (L : List (Bool × List Nat)) (p : Option (List Nat))
    (hL : Ripple bound p L)
    (hturn : ∀ l, lastTagged none L = some l → ∃ w, w ∈ l ∧ w < bound) :
    Ripple bound p (L ++ L.reverse) := by
  refine (Ripple_append bound L L.reverse p).mpr ⟨hL, ?_⟩
  refine Ripple_reverse_gen bound L p (lastTagged p L) hL ?_
  intro l hl l' hpl
  obtain ⟨w, hw, hwb⟩ := hturn l hl
  have hll : l = l' := Option.some_inj.mp ((lastTagged_none_some L p l hl).symm.trans hpl)
  exact ⟨w, by rw [← hll]; exact hw, hw, hwb⟩

theorem lastTagged_append_reverse (L : List (Bool × List Nat)) (p : Option (List Nat))
    (s : List Nat) (hs : firstTagged L = some s) :
    lastTagged p (L ++ L.reverse) = some s := by
  rw [lastTagged_append]
  exact lastTagged_none_some L.reverse _ s (by rw [lastTagged_none_reverse]; exact hs)

private def f4Out : List (Bool × List Nat) := [(true, [5])]

theorem f4_negative_control_turn :
    Ripple 2 none f4Out ∧ ¬ Ripple 2 none (f4Out ++ f4Out.reverse) := by
  refine ⟨⟨fun l hl => absurd hl (by simp), trivial⟩, ?_⟩
  intro h
  have hcat : f4Out ++ f4Out.reverse = [(true, [5]), (true, [5])] := rfl
  rw [hcat] at h
  obtain ⟨w, hw1, -, hw3⟩ := h.2.1 [5] rfl
  simp at hw1
  omega

private def f4Cw : List (Bool × List Nat) := [(true, [0, 1, 2]), (false, [9]), (true, [2, 3, 4])]
private def f4CwBad : List (Bool × List Nat) := [(true, [0, 1, 2]), (false, [9]), (true, [3, 4, 5])]

theorem f4_negative_control_common :
    Ripple 10 none f4Cw ∧ ¬ Ripple 10 none f4CwBad
      ∧ layerWidthsOf 10 f4Cw = [1, 1] ∧ layerWidthsOf 10 f4CwBad = [2] := by
  have hcw : ∀ op ∈ f4Cw, op.1 = true → 2 ∈ op.2 := by
    intro op hop h1
    simp only [f4Cw, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · simp
    · exact absurd h1 (by simp)
    · simp
  have hrip : Ripple 10 none f4Cw := Ripple_of_common_wire_none 10 2 (by omega) f4Cw hcw
  refine ⟨hrip, ?_, ?_, rfl⟩
  · intro h
    obtain ⟨w, hw1, hw2, -⟩ := h.2.1 [0, 1, 2] rfl
    simp at hw1 hw2
    omega
  · have h := layerWidthsOf_ripple 10 f4Cw hrip
    rw [h]
    rfl

/-! ## §M1.  The `List.range`-`map` companion.  (andchain lane) -/

theorem foldl_append_singleton {α : Type} (e : Nat → α) :
    ∀ (l : List Nat) (acc : List α), l.foldl (fun a k => a ++ [e k]) acc = acc ++ l.map e := by
  intro l
  induction l with
  | nil => intro acc; exact (List.append_nil acc).symm
  | cons k r ih =>
      intro acc
      rw [List.foldl_cons, ih (acc ++ [e k]), List.map_cons, List.append_assoc]
      rfl

theorem Ripple_map_range_chain (bound : Nat) :
    ∀ (m : Nat) (S : Nat → List Nat) (w : Nat → Nat),
      (∀ k, k + 1 < m → w k ∈ S k ∧ w k ∈ S (k + 1) ∧ w k < bound) →
      ∀ (p : Option (List Nat)),
        (0 < m → ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ S 0 ∧ v < bound) →
        Ripple bound p ((List.range m).map (fun k => ((true : Bool), S k))) := by
  intro m
  induction m with
  | zero => intro S w _ p _; exact Ripple_nil bound p
  | succ j ih =>
      intro S w hsh p hp
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨hp (Nat.succ_pos j), ?_⟩
      refine ih (fun k => S (k + 1)) (fun k => w (k + 1)) (fun k hk => hsh (k + 1) (by omega))
        (some (S 0)) ?_
      intro hj l hl
      obtain rfl : S 0 = l := Option.some_inj.mp hl
      obtain ⟨h1, h2, h3⟩ := hsh 0 (by omega)
      exact ⟨w 0, h1, h2, h3⟩

theorem lastTagged_map_range_true_zero (S : Nat → List Nat) (p : Option (List Nat)) :
    lastTagged p ((List.range 0).map (fun k => ((true : Bool), S k))) = p := rfl

theorem lastTagged_map_range_true_succ (S : Nat → List Nat) (j : Nat) (p : Option (List Nat)) :
    lastTagged p ((List.range (j + 1)).map (fun k => ((true : Bool), S k))) = some (S j) := by
  rw [List.range_succ, List.map_append, lastTagged_append]
  rfl

theorem opSupports_unrollAsc_map (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (e : Nat → Bool × List Nat) (m : Nat)
    (h : ∀ k, k < m → opSupports env aenv off ctrls deps (g k) = some [e k]) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
      = some ((List.range m).map e) := by
  rw [opSupports_unrollAsc env aenv off ctrls deps g (fun k => [e k]) m h]
  exact congrArg some ((foldl_append_singleton e (List.range m) []).trans (List.nil_append _))

/-! ## §M2.  The compute / kick / uncompute block.  (MCZ lane) -/

theorem firstTagged_append : ∀ (x y : List (Bool × List Nat)),
    firstTagged (x ++ y) = Option.or (firstTagged x) (firstTagged y) := by
  intro x
  induction x with
  | nil => intro y; rfl
  | cons a t ih =>
      intro y
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih y
      · rfl

theorem Ripple_of_firstTagged_none : ∀ (bound : Nat) (L : List (Bool × List Nat)),
    firstTagged L = none → ∀ (p : Option (List Nat)), Ripple bound p L := by
  intro bound L
  induction L with
  | nil => intro _ p; trivial
  | cons a t ih =>
      intro h p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih h p
      · exact absurd h (by simp [firstTagged])

/-- `Ripple`'s dependence on the incoming frontier is ENTIRELY through `firstTagged`.
    DEDUP: the kLoop lane delivered this same rule under the name `Ripple_relax_front`; one
    copy is kept and every consumer routed through it. -/
theorem Ripple_refront (bound : Nat) : ∀ (L : List (Bool × List Nat)) (p q : Option (List Nat)),
    Ripple bound p L →
    (∀ e, firstTagged L = some e → ∀ l, q = some l → ∃ w, w ∈ l ∧ w ∈ e ∧ w < bound) →
    Ripple bound q L := by
  intro L
  induction L with
  | nil => intro _ _ _ _; trivial
  | cons a t ih =>
      intro p q hrip hq
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih p q hrip hq
      · exact ⟨fun l hl => hq s rfl l hl, hrip.2⟩

theorem Ripple_palindrome_mid (bound : Nat) (A M : List (Bool × List Nat))
    (p : Option (List Nat)) (hM : firstTagged M = none) (hA : Ripple bound p A)
    (hturn : ∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound) :
    Ripple bound p (A ++ (M ++ A.reverse)) := by
  refine (Ripple_append bound A (M ++ A.reverse) p).mpr ⟨hA, ?_⟩
  refine (Ripple_append bound M A.reverse (lastTagged p A)).mpr
    ⟨Ripple_of_firstTagged_none bound M hM _, ?_⟩
  rw [lastTagged_of_firstTagged_none M hM (lastTagged p A)]
  refine Ripple_reverse_gen bound A p (lastTagged p A) hA ?_
  intro l hl l' hpl
  obtain ⟨w, hw, hwb⟩ := hturn l hl
  have hll : l = l' := Option.some_inj.mp ((lastTagged_none_some A p l hl).symm.trans hpl)
  exact ⟨w, by rw [← hll]; exact hw, hw, hwb⟩

theorem lastTagged_palindrome_mid (A M : List (Bool × List Nat)) (p : Option (List Nat))
    (hM : firstTagged M = none) :
    lastTagged p (A ++ (M ++ A.reverse)) = Option.or (firstTagged A) p := by
  rw [lastTagged_append, lastTagged_append, lastTagged_of_firstTagged_none M hM]
  cases hf : firstTagged A with
  | some s =>
      show lastTagged (lastTagged p A) A.reverse = some s
      exact lastTagged_none_some A.reverse _ s (by rw [lastTagged_none_reverse]; exact hf)
  | none =>
      show lastTagged (lastTagged p A) A.reverse = p
      have hrn : firstTagged A.reverse = none := by
        have := lastTagged_none_reverse A.reverse
        rw [List.reverse_reverse] at this
        rw [← this]
        exact lastTagged_of_firstTagged_none A hf none
      rw [lastTagged_of_firstTagged_none A.reverse hrn, lastTagged_of_firstTagged_none A hf]

/-! ## §M3.  The repeated-block / loop rule.  (kloop lane) -/

theorem Ripple_of_countP_zero (bound : Nat) : ∀ (L : List (Bool × List Nat)),
    L.countP (fun op => op.1) = 0 → ∀ (p : Option (List Nat)), Ripple bound p L := by
  intro L
  induction L with
  | nil => intro _ p; trivial
  | cons a t ih =>
      intro h p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (by simpa [List.countP_cons] using h) p
      · rw [List.countP_cons] at h; simp at h

theorem lastTagged_idem (B : List (Bool × List Nat)) :
    lastTagged (lastTagged none B) B = lastTagged none B := by
  rcases lastTagged_split B (lastTagged none B) with ⟨_, h2⟩ | ⟨s, h1, h2⟩
  · rw [h2]
  · rw [h2, h1]

theorem lastTagged_repeat (B : List (Bool × List Nat)) : ∀ m : Nat,
    lastTagged none ((List.range m).foldl (fun a _ => a ++ B) [])
      = (if m = 0 then none else lastTagged none B) := by
  intro m
  induction m with
  | zero => rfl
  | succ j ih =>
      have hrange : (List.range (j + 1)).foldl (fun a _ => a ++ B) []
          = ((List.range j).foldl (fun a _ => a ++ B) []) ++ B := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hrange, lastTagged_append, ih]
      by_cases hj : j = 0
      · subst hj; simp
      · rw [if_neg hj, if_neg (Nat.succ_ne_zero j)]
        exact lastTagged_idem B

theorem Ripple_repeat_gen (bound : Nat) (B : List (Bool × List Nat))
    (hB : ∀ q, (q = none ∨ q = lastTagged none B) → Ripple bound q B) :
    ∀ m : Nat, Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) := by
  intro m
  refine (Ripple_foldl_range bound (fun _ => B) (fun _ q => q = none ∨ q = lastTagged none B)
    none [] (Ripple_nil bound none) (Or.inl rfl) m ?_).1
  intro k _ q hq
  refine ⟨hB q hq, ?_⟩
  rcases lastTagged_split B q with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · rcases hq with rfl | rfl
    · exact Or.inl h2
    · exact Or.inl (h2.trans h1)
  · exact Or.inr (h2.trans h1.symm)

theorem Ripple_repeat (bound : Nat) (B : List (Bool × List Nat))
    (hrip : Ripple bound none B)
    (hseam : ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound) :
    ∀ m : Nat, Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) := by
  refine Ripple_repeat_gen bound B ?_
  intro q hq
  refine Ripple_refront bound B none q hrip ?_
  intro fr hfr l hl
  rcases hq with rfl | rfl
  · exact absurd hl (by simp)
  · exact hseam l hl fr hfr

theorem Ripple_repeat_block_derived (bound : Nat) (B : List (Bool × List Nat)) (s0 : List Nat)
    (hB : ∀ q, (q = none ∨ q = some s0) → Ripple bound q B ∧ lastTagged q B = some s0) (m : Nat) :
    Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) := by
  have h0 : lastTagged none B = some s0 := (hB none (Or.inl rfl)).2
  refine Ripple_repeat_gen bound B (fun q hq => (hB q ?_).1) m
  rcases hq with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr h0

theorem seam_of_same_cell (bound : Nat) (B : List (Bool × List Nat))
    (hfl : firstTagged B = lastTagged none B)
    (hin : ∀ fr, firstTagged B = some fr → ∃ w, w ∈ fr ∧ w < bound) :
    ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound := by
  intro e he fr hfr
  obtain ⟨w, hw, hwb⟩ := hin fr hfr
  have hfe : some fr = some e := by rw [← hfr, hfl, he]
  obtain rfl : fr = e := Option.some_inj.mp hfe
  exact ⟨w, hw, hw, hwb⟩

theorem Ripple_repeat_same_cell (bound : Nat) (B : List (Bool × List Nat))
    (hrip : Ripple bound none B)
    (hfl : firstTagged B = lastTagged none B)
    (hin : ∀ fr, firstTagged B = some fr → ∃ w, w ∈ fr ∧ w < bound) :
    ∀ m : Nat, Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) :=
  Ripple_repeat bound B hrip (seam_of_same_cell bound B hfl hin)

theorem Ripple_unrollAsc_repeat (bound : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ) (B : List (Bool × List Nat)) (m : Nat)
    (hcell : ∀ j, j < m → opSupports env aenv off ctrls deps (g j) = some B)
    (hrip : Ripple bound none B)
    (hseam : ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
        = some ((List.range m).foldl (fun a _ => a ++ B) [])
      ∧ Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) [])
      ∧ lastTagged none ((List.range m).foldl (fun a _ => a ++ B) [])
        = (if m = 0 then none else lastTagged none B) :=
  ⟨opSupports_unrollAsc env aenv off ctrls deps g (fun _ => B) m hcell,
   Ripple_repeat bound B hrip hseam m, lastTagged_repeat B m⟩

theorem opSupports_unrollAsc_zero (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g 0) = some [] := rfl

private def mBlk : List (Bool × List Nat) :=
  [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9]),
   (false, [5,9]),
   (true, [4,8,9]), (true, [3,7,8]), (true, [2,6,7]), (true, [0,1,6])]

private def mBlkNoUncompute : List (Bool × List Nat) :=
  [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9]), (false, [5,9])]

theorem m_block_ripples : Ripple 12 none mBlk := by
  refine ⟨by simp, ?_⟩
  refine ⟨fun l hl => ⟨6, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨7, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨7, by cases hl; simp, by simp, by omega⟩, ?_⟩
  exact ⟨fun l hl => ⟨6, by cases hl; simp, by simp, by omega⟩, trivial⟩

theorem m_blockNo_ripples : Ripple 12 none mBlkNoUncompute := by
  refine ⟨by simp, ?_⟩
  refine ⟨fun l hl => ⟨6, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨7, by cases hl; simp, by simp, by omega⟩, ?_⟩
  exact ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, trivial⟩

theorem m_repeat_positive_control :
    Ripple 12 none ((List.range 2).foldl (fun a _ => a ++ mBlk) [])
      ∧ layerWidthsOf 12 ((List.range 2).foldl (fun a _ => a ++ mBlk) []) = List.replicate 16 1 := by
  have h := Ripple_repeat_same_cell 12 mBlk m_block_ripples rfl
    (fun fr hfr => ⟨0, by cases hfr; simp, by omega⟩) 2
  refine ⟨h, ?_⟩
  have hc : ((List.range 2).foldl (fun a _ => a ++ mBlk) []).countP (fun op => op.1) = 16 := rfl
  rw [layerWidthsOf_ripple 12 _ h, hc]

set_option maxRecDepth 8000 in
theorem m_repeat_negative_control :
    layerWidthsOf 12 mBlkNoUncompute = List.replicate 4 1
      ∧ ¬ Ripple 12 none ((List.range 2).foldl (fun a _ => a ++ mBlkNoUncompute) [])
      ∧ layerWidthsOf 12 ((List.range 2).foldl (fun a _ => a ++ mBlkNoUncompute) [])
          = [1, 1, 2, 2, 1, 1] := by
  have hc4 : mBlkNoUncompute.countP (fun op => op.1) = 4 := rfl
  refine ⟨by rw [layerWidthsOf_ripple 12 _ m_blockNo_ripples, hc4], ?_, rfl⟩
  intro h
  have hcat : (List.range 2).foldl (fun a _ => a ++ mBlkNoUncompute) []
      = [(true,[0,1,6]), (true,[2,6,7]), (true,[3,7,8]), (true,[4,8,9]), (false,[5,9]),
         (true,[0,1,6]), (true,[2,6,7]), (true,[3,7,8]), (true,[4,8,9]), (false,[5,9])] := rfl
  rw [hcat] at h
  obtain ⟨w, hw1, hw2, -⟩ := h.2.2.2.2.1 [4, 8, 9] rfl
  simp at hw1 hw2
  omega

private def mOut : List (Bool × List Nat) := [(true, [5])]

theorem m_range_negative_control :
    firstTagged mOut = lastTagged none mOut ∧ Ripple 2 none mOut
      ∧ ¬ Ripple 2 none ((List.range 2).foldl (fun a _ => a ++ mOut) []) := by
  refine ⟨rfl, ⟨fun l hl => absurd hl (by simp), trivial⟩, ?_⟩
  intro h
  have hcat : (List.range 2).foldl (fun a _ => a ++ mOut) []
      = [(true, [5]), (true, [5])] := rfl
  rw [hcat] at h
  obtain ⟨w, hw1, -, hw3⟩ := h.2.1 [5] rfl
  simp at hw1
  omega

/-! ## §M4.  New (assembly lane) — membership through the loop fold.

The wire-range side conditions of every block rule are discharged, at the top of the assembly,
from ONE fact: every wire occurring in an entry of the whole program's supports list is a wire of
the program (`opSupports_mem_wires`, §24).  To USE that fact on a wire buried inside the `k`-loop
we need the entry carrying it to be a MEMBER of the whole list — hence these two rungs. -/

/-- The accumulator survives an appending fold. -/
theorem mem_foldl_append_acc {α : Type} (L : Nat → List α) (x : α) :
    ∀ (l : List Nat) (acc : List α), x ∈ acc → x ∈ l.foldl (fun a k => a ++ L k) acc := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons k r ih =>
      intro acc h
      rw [List.foldl_cons]
      exact ih (acc ++ L k) (List.mem_append_left _ h)

/-- An entry of any cell of an appending fold is an entry of the fold. -/
theorem mem_foldl_append_of_mem {α : Type} (L : Nat → List α) (x : α) :
    ∀ (l : List Nat) (acc : List α) (j : Nat), j ∈ l → x ∈ L j →
      x ∈ l.foldl (fun a k => a ++ L k) acc := by
  intro l
  induction l with
  | nil => intro _ _ hj; exact absurd hj (by simp)
  | cons k r ih =>
      intro acc j hj hx
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | h
      · exact mem_foldl_append_acc L x r (acc ++ L j) (List.mem_append_right acc hx)
      · exact ih (acc ++ L k) j h hx

end FormalRV.Shor.Program.Layering.Serial
