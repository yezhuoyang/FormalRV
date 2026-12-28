import FormalRV.Descent.Passes.Rules
import FormalRV.QParamSpecPPM.PrimitiveRuns.RunCertificateProducer

/-!
# The source, regrouped by the runs P3 fused

P3 fuses a trailing run with a leading one across any `seq`/`skip` nesting, so a run of the
rotation IR need not be a subterm of the source.  The channel theorem is proved over the IR, so it
speaks about the source as the IR groups it: `srcL R`, built from the `src` each run carries.
This module proves, syntactically,

* every run is faithful to its source gates — its rotations and distinctness are exactly the
  run-table's (`dict_faithful`), the objects the existing run certificates are about;
* the regrouped source differs from the source only by sequence association and `skip` units,
  inside any structure (`dict_regroup`).  The channel semantics of that relation is proved
  separately.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (rotations distinct)

/-! ## Runs are faithful to their source gates -/

mutual
/-- Every run of an item, at every depth. -/
def leavesI : Item Run → List Run
  | .leaf r => [r]
  | .meas _ _ => []
  | .call _ _ _ => []
  | .cond _ b => leavesL b
  | .embed _ b => leavesL b
  | .loop _ _ _ _ b => leavesL b
  | .ite _ x y => leavesL x ++ leavesL y
  | .condPar _ _ _ _ b => leavesL b

def leavesL : List (Item Run) → List Run
  | [] => []
  | i :: is => leavesI i ++ leavesL is
end

theorem leavesL_append (A B : List (Item Run)) : leavesL (A ++ B) = leavesL A ++ leavesL B := by
  induction A with
  | nil => simp [leavesL]
  | cons i is ih => simp [leavesL, ih]

/-- A run is faithful when its rotations and distinctness are its source gates'. -/
def Run.Faithful (r : Run) : Prop := rotations r.src = r.rots ∧ distinct r.src = r.dist

def Faithful (R : RotIR) : Prop := ∀ r ∈ leavesL R, r.Faithful

theorem fuse_leaves {A B : RotIR} {r : Run} (h : r ∈ leavesL (fuse A B)) :
    r ∈ leavesL A ∨ r ∈ leavesL B ∨
      ∃ r₁ ∈ leavesL A, ∃ r₂ ∈ leavesL B,
        r = ⟨r₁.rots ++ r₂.rots, r₁.dist ++ r₂.dist, .seq r₁.src r₂.src, r₂.read⟩ := by
  unfold fuse at h
  split at h
  · rename_i _ r₁ ra r₂ rb hA
    have hA' : A = ra.reverse ++ [.leaf r₁] := by
      have := congrArg List.reverse hA
      simpa using this
    subst hA'
    simp only [leavesL_append, leavesL, leavesI, List.mem_append, List.mem_cons,
      List.mem_nil_iff, or_false] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr ⟨r₁, by simp, r₂, by simp, h⟩)
    · exact Or.inr (Or.inl (Or.inr (by simpa using h)))
  · rw [leavesL_append, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Every P3 run is faithful to its source gates.** -/
theorem dict_faithful {c : Circ} {R : RotIR} (h : Dict c R) : Faithful R := by
  induction h with
  | x q | cx a b | ccx a b c | h q | rz q k | ctrlRz a b k =>
      intro r hr
      simp only [leavesL, leavesI, List.append_nil, List.mem_singleton] at hr
      subst hr
      exact ⟨rfl, rfl⟩
  | skip | measure | placedCall | call => intro r hr; simp [leavesL, leavesI] at hr
  | seq _ _ iha ihb =>
      intro r hr
      rcases fuse_leaves hr with h | h | ⟨r₁, h₁, r₂, h₂, rfl⟩
      · exact iha r h
      · exact ihb r h
      · exact ⟨by simp [rotations, (iha r₁ h₁).1, (ihb r₂ h₂).1],
          by simp [distinct, (iha r₁ h₁).2, (ihb r₂ h₂).2]⟩
  | cif _ ih | embed _ _ ih | forRange _ ih | forRangeH _ ih | forRangeDown _ ih | cifPar _ ih =>
      intro r hr
      simp only [leavesL, leavesI, List.append_nil] at hr
      exact ih r hr
  | ite _ _ ihx ihy =>
      intro r hr
      simp only [leavesL, leavesI, List.append_nil, List.mem_append] at hr
      rcases hr with h | h
      · exact ihx r h
      · exact ihy r h

/-! ## The regrouped source -/

/-- `o + #i`: the shift placement P3 gives a placed call. -/
def shiftOf : MapExpr → Option GExpr
  | .gen (.add o (.var v)) => if v = idxVar then some o else none
  | _ => none

/-- A call item's source: a shift-placed call came from `embed o (g(args) @ id)`. -/
def callSrc (g : String) (as : List GExpr) (m : MapExpr) : Circ :=
  match shiftOf m with
  | some o => .embed o (.call g as .idM)
  | none => .call g as m

mutual
def srcI : Item Run → Circ
  | .leaf r => r.src
  | .meas q k => .measure q k
  | .cond s b => .cif s.idx (srcL b)
  | .embed o b => .embed o (srcL b)
  | .loop .asc v lo hi b => .forRange v lo hi (srcL b)
  | .loop .head v lo hi b => .forRangeH v lo hi (srcL b)
  | .loop .desc v _ hi b => .forRangeDown v hi (srcL b)
  | .ite p x y => .ite p (srcL x) (srcL y)
  | .call g as m => callSrc g as m
  | .condPar v n s q b => .cifPar v n s.idx q (srcL b)

/-- The source as the IR groups it. -/
def srcL : List (Item Run) → Circ
  | [] => .skip
  | [i] => srcI i
  | i :: j :: is => .seq (srcI i) (srcL (j :: is))
end

/-! ## Sequence normal form -/

/-- The atoms of a sequence, `skip`s dropped. -/
def flat : Circ → List Circ
  | .seq a b => flat a ++ flat b
  | .skip => []
  | c => [c]

/-- A right-nested sequence of atoms. -/
def chain : List Circ → Circ
  | [] => .skip
  | [c] => c
  | c :: d :: cs => .seq c (chain (d :: cs))

/-- Equality up to sequence association and `skip` units, at every depth. -/
inductive SrcEquiv : Circ → Circ → Prop where
  | refl (c : Circ) : SrcEquiv c c
  | symm {a b : Circ} : SrcEquiv a b → SrcEquiv b a
  | trans {a b c : Circ} : SrcEquiv a b → SrcEquiv b c → SrcEquiv a c
  | assoc (a b c : Circ) : SrcEquiv (.seq (.seq a b) c) (.seq a (.seq b c))
  | skipL (a : Circ) : SrcEquiv (.seq .skip a) a
  | skipR (a : Circ) : SrcEquiv (.seq a .skip) a
  | seq {a a' b b' : Circ} : SrcEquiv a a' → SrcEquiv b b' → SrcEquiv (.seq a b) (.seq a' b')
  | cif (k : GExpr) {b b' : Circ} : SrcEquiv b b' → SrcEquiv (.cif k b) (.cif k b')
  | embed (o : GExpr) {b b' : Circ} : SrcEquiv b b' → SrcEquiv (.embed o b) (.embed o b')
  | forRange (v : String) (lo hi : GExpr) {b b' : Circ} :
      SrcEquiv b b' → SrcEquiv (.forRange v lo hi b) (.forRange v lo hi b')
  | forRangeH (v : String) (lo hi : GExpr) {b b' : Circ} :
      SrcEquiv b b' → SrcEquiv (.forRangeH v lo hi b) (.forRangeH v lo hi b')
  | forRangeDown (v : String) (hi : GExpr) {b b' : Circ} :
      SrcEquiv b b' → SrcEquiv (.forRangeDown v hi b) (.forRangeDown v hi b')
  | ite (p : GPred) {x x' y y' : Circ} :
      SrcEquiv x x' → SrcEquiv y y' → SrcEquiv (.ite p x y) (.ite p x' y')
  /-- A record parity is its per-record loop: `for v < n: if cond: when c[src]: body`. -/
  | parUnfold (v : String) (n k : GExpr) (q : GPred) (b : Circ) :
      SrcEquiv (.cifPar v n k q b) (.forRange v (.lit 0) n (.ite q (.cif k b) .skip))

theorem chain_append (X Y : List Circ) :
    SrcEquiv (chain (X ++ Y)) (.seq (chain X) (chain Y)) := by
  induction X with
  | nil => exact .symm (.skipL _)
  | cons x X ih =>
    cases X with
    | nil =>
      cases Y with
      | nil => exact .symm (.skipR _)
      | cons y Y => exact .refl _
    | cons x' X =>
      -- chain (x :: x' :: X ++ Y) = seq x (chain (x' :: X ++ Y))
      show SrcEquiv (.seq x (chain (x' :: X ++ Y))) (.seq (.seq x (chain (x' :: X))) (chain Y))
      exact .trans (.seq (.refl x) ih) (.symm (.assoc _ _ _))

theorem equiv_chain_flat : ∀ c : Circ, SrcEquiv c (chain (flat c))
  | .seq a b => .trans (.seq (equiv_chain_flat a) (equiv_chain_flat b))
      (.symm (chain_append (flat a) (flat b)))
  | .skip => .refl _
  | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .prim _ _
  | .call _ _ _ | .ctrl _ _ | .embed _ _ | .ite _ _ _ | .forRange _ _ _ _ | .forRangeH _ _ _ _
  | .forRangeDown _ _ _ | .cifPar _ _ _ _ _ => .refl _

/-- Same atoms, same sequence. -/
theorem equiv_of_flat {c c' : Circ} (h : flat c = flat c') : SrcEquiv c c' :=
  .trans (equiv_chain_flat c) (h ▸ .symm (equiv_chain_flat c'))

theorem flat_srcL : ∀ L : List (Item Run), flat (srcL L) = L.flatMap (fun i ↦ flat (srcI i))
  | [] => rfl
  | [i] => by simp [srcL]
  | i :: j :: is => by
      simp only [srcL, flat, flat_srcL (j :: is), List.flatMap_cons]

theorem flat_srcL_fuse (A B : RotIR) :
    flat (srcL (fuse A B)) = flat (srcL A) ++ flat (srcL B) := by
  rw [flat_srcL, flat_srcL, flat_srcL]
  unfold fuse
  split
  · rename_i _ r₁ ra r₂ rb hA
    have hA' : A = ra.reverse ++ [.leaf r₁] := by
      have := congrArg List.reverse hA
      simpa using this
    subst hA'
    simp [List.flatMap_append, srcI, flat]
  · simp [List.flatMap_append]

/-- No source call carries the shift placement P3 reserves for placed calls. -/
def rawShiftFree : Circ → Bool
  | .call _ _ m => (shiftOf m).isNone
  | .seq a b | .ite _ a b => rawShiftFree a && rawShiftFree b
  | .cif _ b | .embed _ b | .ctrl _ b => rawShiftFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => rawShiftFree b
  | .cifPar _ _ _ _ b => rawShiftFree b
  | _ => true

/-- **The regrouped source is the source, up to association and `skip` units.** -/
theorem dict_regroup {c : Circ} {R : RotIR} (h : Dict c R) (hs : rawShiftFree c = true) :
    SrcEquiv (srcL R) c := by
  induction h with
  | x | cx | ccx | h | rz | ctrlRz | skip | measure => exact .refl _
  | seq _ _ iha ihb =>
      simp only [rawShiftFree, Bool.and_eq_true] at hs
      exact .trans (equiv_of_flat (by rw [flat_srcL_fuse]; rfl)) (.seq (iha hs.1) (ihb hs.2))
  | cif _ ih =>
      simp only [rawShiftFree] at hs
      exact .cif _ (ih hs)
  -- a record parity: unfold both sides to the per-record loop, where the body is congruent
  | cifPar _ ih =>
      simp only [rawShiftFree] at hs
      exact .trans (.parUnfold _ _ _ _ _)
        (.trans (.forRange _ _ _ (.ite _ (.cif _ (ih hs)) (.refl _)))
        (.symm (.parUnfold _ _ _ _ _)))
  | embed _ _ ih =>
      simp only [rawShiftFree] at hs
      exact .embed _ (ih hs)
  | placedCall o g as => simp [srcL, srcI, callSrc, shiftOf]; exact .refl _
  | forRange _ ih =>
      simp only [rawShiftFree] at hs
      exact .forRange _ _ _ (ih hs)
  | forRangeH _ ih =>
      simp only [rawShiftFree] at hs
      exact .forRangeH _ _ _ (ih hs)
  | forRangeDown _ ih =>
      simp only [rawShiftFree] at hs
      exact .forRangeDown _ _ (ih hs)
  | ite _ _ ihx ihy =>
      simp only [rawShiftFree, Bool.and_eq_true] at hs
      exact .ite _ (ihx hs.1) (ihy hs.2)
  | call g as m =>
      simp only [rawShiftFree, Option.isNone_iff_eq_none] at hs
      simp only [srcL, srcI, callSrc, hs]
      exact .refl _

end FormalRV.Descent.Passes
