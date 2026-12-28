import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Slices

/-!
# Descriptions of runs, and words of several registers

A gadget made of several calls is described from its callees' descriptions.  The parts of a
description that do not depend on the data are kept together here, and compose by themselves.

* `Desc`: the tapes on which a run is live, its count of releases, the tape positions it reads,
  the records it uses and the change it makes to them.  A gadget's description is a function of
  the tape position and of the first record wire it starts from.  `Shaped run s D f`: the run
  has the description `D`, leaves no sign and ends in the word `f`.
* `Desc.then`: one after the other, the second from the tape position and the record wire where
  the first ends; `Shaped.bind`.  `Desc.Fits`: the change of records stays in the description's
  slot; `Desc.Fits.then`.  `relDesc`, `wrapDesc`: a run of releases, the wrap addition;
  `slotDesc`: a run of releases in a slot of more records than it writes.
  `wrapOk`: the inputs on which the wrap addition leaves no sign (`sgn_wrapOk`).
* `OffRec`: a change of the word that keeps the records and does not read them.  It passes a
  change of the records only (`OffRec.comm`), so a composite's word is written as its change of
  the data applied to its change of the records: `Shaped.bindOff`, `Shaped.afterOff`.
* `Desc.iter`, `iterW`, `Shaped.loop`: a loop of shaped runs, the descriptions and the changes
  of the word one after the other; `Shaped.forRange`: a `for` loop in slots of one width.
* `Desc.Live`: every run of a description is live; `Desc.Live.then`, `Desc.Live.iter`,
  `relDesc_live` (on a tape whose bits are all equal).
* `Inv3`: a word between two calls of a gadget that writes up to three registers and consecutive
  record slots.  It agrees with the first word off the three registers and the records, holds
  three values, has the records from the next free wire clear, and its records are a change `Fc`
  of the first word's.  `Inv3.wrA`, `Inv3.wrT`, `Inv3.wrV`: a call that writes one register and
  the next record slot; `Inv3.final`: when the two other registers hold again what they held,
  the word is the first one with the target written over the records; `Inv3.normal`: the word
  in any case, the three registers written over the changed records.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder

/-- An index expression of the program evaluated: by `simp`, with `omega` for what is left. -/
scoped macro "eval_index" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

variable (tape : Nat → Bool)

/-! ## Descriptions -/

/-- **The description of a run**, apart from the data: the tapes on which it is live, its count
of releases, the tape positions it reads, the records it uses and the change it makes to
them. -/
structure Desc where
  L : Prop
  r : Nat
  n : Nat
  k : Nat
  F : Word → Word

/-- **A run with the description `D`** that leaves no sign and ends in the word `f`. -/
def Shaped (run : WRun) (s : WState) (D : Desc) (f : Word) : Prop :=
  run.Is s D.L ((Real.sqrt 2 / 2 : ℂ) ^ D.r) f D.n

/-- Descriptions one after the other, the second from the tape position and the record wire
where the first ends. -/
def Desc.then (A B : Nat → Nat → Desc) : Nat → Nat → Desc := fun p cb ↦
  ⟨(A p cb).L ∧ (B (p + (A p cb).n) (cb + (A p cb).k)).L,
    (A p cb).r + (B (p + (A p cb).n) (cb + (A p cb).k)).r,
    (A p cb).n + (B (p + (A p cb).n) (cb + (A p cb).k)).n,
    (A p cb).k + (B (p + (A p cb).n) (cb + (A p cb).k)).k,
    fun R ↦ (B (p + (A p cb).n) (cb + (A p cb).k)).F ((A p cb).F R)⟩

/-- The change of records stays in the description's slot. -/
def Desc.Fits (D : Nat → Nat → Desc) : Prop := ∀ p cb, RecT cb (D p cb).k (D p cb).F

theorem Desc.Fits.then {A B : Nat → Nat → Desc} (hA : Desc.Fits A) (hB : Desc.Fits B) :
    Desc.Fits (Desc.then A B) := fun p cb ↦ by
  show RecT cb ((A p cb).k + (B (p + (A p cb).n) (cb + (A p cb).k)).k)
    (fun R ↦ (B (p + (A p cb).n) (cb + (A p cb).k)).F ((A p cb).F R))
  exact RecT.comp ((hB _ _).mono (by omega) (by omega))
    ((hA p cb).mono (Nat.le_refl _) (by omega))

/-- `r` releases, their outcomes in `r` records. -/
def relDesc (r : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨relLive tape p r, r, 2 * r, r, seg cb r (relOut tape p)⟩

theorem relDesc_fits (r : Nat) : Desc.Fits (relDesc tape r) := fun _ _ ↦
  RecT.ofSeg _ (Nat.le_refl _) (Nat.le_refl _)

/-- `r` releases in a slot of `w` records: the first `r` take the outcomes. -/
def slotDesc (r w : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨relLive tape p r, r, 2 * r, w, seg cb r (relOut tape p)⟩

theorem slotDesc_fits {r w : Nat} (h : r ≤ w) : Desc.Fits (slotDesc tape r w) := fun _ cb ↦
  RecT.ofSeg _ (Nat.le_refl _) (Nat.add_le_add_left h cb)

/-- The wrap addition. -/
def wrapDesc (w kap del : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨wrapLive w kap del tape p, w + kap + del - 1, 2 * (w + kap + del) - 1, w + kap + del - 1,
    seg cb (w + kap + del - 1) (wrapRec w kap (fun j ↦ tape (p + j)))⟩

theorem wrapDesc_fits (w kap del : Nat) : Desc.Fits (wrapDesc tape w kap del) := fun _ _ ↦
  RecT.ofSeg _ (Nat.le_refl _) (Nat.le_refl _)

/-- **The wrap addition leaves no sign**: the truncated comparison is the carry. -/
def wrapOk (w kap del t K X T : Nat) : Prop := wrapCarry w t X T = wrapCmp w kap del t K X T

theorem sgn_wrapOk {w kap del t K X T : Nat} (h : wrapOk w kap del t K X T) (b : Bool) :
    sgn (b && xor (wrapCarry w t X T) (wrapCmp w kap del t K X T)) = 1 := by
  rw [show wrapCarry w t X T = wrapCmp w kap del t K X T from h]
  simp

section Shaped

variable {run : WRun} {s : WState}

/-- **Shaped runs one after the other.** -/
theorem Shaped.bind {A B : Nat → Nat → Desc} {cb : Nat} {f1 f2 : Word} {e : WState → WRun}
    (h1 : Shaped run s (A s.pos cb) f1)
    (h2 : Shaped (e ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A s.pos cb).r, f1, none,
        s.pos + (A s.pos cb).n⟩)
      ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A s.pos cb).r, f1, none, s.pos + (A s.pos cb).n⟩
      (B (s.pos + (A s.pos cb).n) (cb + (A s.pos cb).k)) f2) :
    Shaped (run.bind e) s (Desc.then A B s.pos cb) f2 :=
  (WRun.Is.bind h1 (fun _ ↦ h2)).congr Iff.rfl (fun _ ↦ (pow_add _ _ _).symm) (fun _ ↦ rfl) rfl

/-- A run of releases is a shaped run. -/
theorem Rel.shaped {r cb : Nat} {f : Word} (h : Rel tape run s r f) :
    Shaped run s (relDesc tape r s.pos cb) f :=
  h

/-- A run of releases is a shaped run in a slot of `w` records. -/
theorem Rel.slot {r cb : Nat} (w : Nat) {f : Word} (h : Rel tape run s r f) :
    Shaped run s (slotDesc tape r w s.pos cb) f :=
  h

/-- A described run whose coefficient is a power of `√2/2` is a shaped run. -/
theorem Shaped.of_is {L : Prop} {c : ℂ} {f : Word} {n : Nat} (h : run.Is s L c f n) (D : Desc)
    (hL : L ↔ D.L) (hc : c = (Real.sqrt 2 / 2 : ℂ) ^ D.r) (hn : n = D.n) : Shaped run s D f :=
  h.congr hL (fun _ ↦ hc) (fun _ ↦ rfl) hn

/-- The same shaped run, its word written otherwise. -/
theorem Shaped.word {D : Desc} {f f' : Word} (h : Shaped run s D f) (hf : f = f') :
    Shaped run s D f' :=
  hf ▸ h

/-- **A shaped run after a step that only changes the word.** -/
theorem Shaped.after_word {e : WState → WRun} {g f : Word} {D : Desc}
    (hr : run = .st (s.setWord g)) (h : Shaped (e (s.setWord g)) (s.setWord g) D f) :
    Shaped (run.bind e) s D f :=
  WRun.Is.after_word hr h

/-- **A shaped run, then a step that only changes the word.** -/
theorem Shaped.then_word {e : WState → WRun} {f f' : Word} {D : Desc} (h : Shaped run s D f)
    (he : e ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ D.r, f, none, s.pos + D.n⟩ =
      .st (WState.setWord ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ D.r, f, none, s.pos + D.n⟩ f')) :
    Shaped (run.bind e) s D f' :=
  WRun.Is.then_word h he

end Shaped

/-! ## Changes off the records -/

/-- **A change of the word off the records `[cb, cb + tot)`**: the records are kept, and off
them the result does not read them. -/
structure OffRec (cb tot : Nat) (X : Word → Word) : Prop where
  keep : ∀ (R : Word) (u : Nat), cb ≤ u → u < cb + tot → X R u = R u
  blind : ∀ (R R' : Word), (∀ v, v < cb ∨ cb + tot ≤ v → R v = R' v) →
    ∀ u, u < cb ∨ cb + tot ≤ u → X R u = X R' u

theorem OffRec.id (cb tot : Nat) : OffRec cb tot (fun R ↦ R) :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ h u hu ↦ h u hu⟩

theorem OffRec.comp {cb tot : Nat} {X Y : Word → Word} (hX : OffRec cb tot X)
    (hY : OffRec cb tot Y) : OffRec cb tot (fun R ↦ X (Y R)) :=
  ⟨fun R u h1 h2 ↦ (hX.keep (Y R) u h1 h2).trans (hY.keep R u h1 h2), fun R R' h u hu ↦
    hX.blind (Y R) (Y R') (fun v hv ↦ hY.blind R R' h v hv) u hu⟩

/-- **A change of the records passes a change off them.** -/
theorem OffRec.comm {cb tot : Nat} {X F : Word → Word} (hX : OffRec cb tot X)
    (hF : RecT cb tot F) (R : Word) : F (X R) = X (F R) := by
  funext u
  by_cases hin : cb ≤ u ∧ u < cb + tot
  · rw [hX.keep _ u hin.1 hin.2]
    exact hF.on _ _ (fun v hv1 hv2 ↦ hX.keep R v hv1 hv2) u hin.1 hin.2
  · rw [hF.off _ u (by omega)]
    exact hX.blind _ _ (fun v hv ↦ (hF.off R v hv).symm) u (by omega)

/-- **A read through a change of the records**: off the records, a change off them gives what it
gives on the word before. -/
theorem OffRec.read {cb tot : Nat} {X F : Word → Word} (hX : OffRec cb tot X)
    (hF : RecT cb tot F) (R : Word) {u : Nat} (hu : u < cb ∨ cb + tot ≤ u) :
    X (F R) u = X R u :=
  hX.blind _ _ (fun v hv ↦ hF.off R v hv) u hu

/-- **A segment written off the records** from values that do not read them. -/
theorem offRec_seg {b n cb tot : Nat} {a : Word → Nat → Bool} (hd : b + n ≤ cb ∨ cb + tot ≤ b)
    (ha : ∀ R R' : Word, (∀ v, v < cb ∨ cb + tot ≤ v → R v = R' v) → ∀ k < n, a R k = a R' k) :
    OffRec cb tot (fun R ↦ seg b n (a R) R) := by
  refine ⟨fun R u h1 h2 ↦ seg_out (by omega), fun R R' h u hu ↦ ?_⟩
  by_cases hin : b ≤ u ∧ u < b + n
  · show seg b n (a R) R u = seg b n (a R') R' u
    rw [seg_in hin.1 hin.2, seg_in hin.1 hin.2]
    exact ha R R' h _ (by omega)
  · show seg b n (a R) R u = seg b n (a R') R' u
    rw [seg_out (by omega), seg_out (by omega)]
    exact h u hu

section ShapedOff

variable {run : WRun} {s : WState}

/-- **Shaped runs one after the other, their words changes off the records.**  The first ends in
the change `X1` of its records' change; the second, from that word, in `X2` of its own.  The two
together end in `X2` after `X1` of the two changes of the records. -/
theorem Shaped.bindOff {A B : Nat → Nat → Desc} {cb c0 tot : Nat} {X1 X2 : Word → Word}
    {e : WState → WRun} (h1 : Shaped run s (A s.pos cb) (X1 ((A s.pos cb).F s.word)))
    (h2 : Shaped (e ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A s.pos cb).r,
          X1 ((A s.pos cb).F s.word), none, s.pos + (A s.pos cb).n⟩)
      ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A s.pos cb).r, X1 ((A s.pos cb).F s.word), none,
        s.pos + (A s.pos cb).n⟩
      (B (s.pos + (A s.pos cb).n) (cb + (A s.pos cb).k))
      (X2 ((B (s.pos + (A s.pos cb).n) (cb + (A s.pos cb).k)).F (X1 ((A s.pos cb).F s.word)))))
    (hX : OffRec c0 tot X1)
    (hF : RecT c0 tot (B (s.pos + (A s.pos cb).n) (cb + (A s.pos cb).k)).F) :
    Shaped (run.bind e) s (Desc.then A B s.pos cb)
      (X2 (X1 ((Desc.then A B s.pos cb).F s.word))) :=
  (Shaped.bind h1 h2).word (congrArg X2 (hX.comm hF _))

/-- **A shaped run after a change off the records.** -/
theorem Shaped.afterOff {e : WState → WRun} {X Y : Word → Word} {D : Desc} {c0 tot : Nat}
    (hr : run = .st (s.setWord (Y s.word)))
    (h : Shaped (e (s.setWord (Y s.word))) (s.setWord (Y s.word)) D (X (D.F (Y s.word))))
    (hY : OffRec c0 tot Y) (hF : RecT c0 tot D.F) :
    Shaped (run.bind e) s D (X (Y (D.F s.word))) :=
  (Shaped.after_word hr h).word (congrArg X (hY.comm hF _))

end ShapedOff

/-! ## Loops of shaped runs -/

/-- The description of no run. -/
def Desc.unit : Nat → Nat → Desc := fun _ _ ↦ ⟨True, 0, 0, 0, fun R ↦ R⟩

/-- The descriptions `G 0`, …, `G (m − 1)` one after the other. -/
def Desc.iter (G : Nat → Nat → Nat → Desc) : Nat → Nat → Nat → Desc
  | 0 => Desc.unit
  | m + 1 => Desc.then (Desc.iter G m) (G m)

theorem Desc.iter_fits {G : Nat → Nat → Nat → Desc} :
    ∀ m, (∀ k < m, Desc.Fits (G k)) → Desc.Fits (Desc.iter G m)
  | 0, _ => fun _ cb ↦ RecT.id cb 0
  | m + 1, h => (Desc.iter_fits m fun k hk ↦ h k (by omega)).then (h m (Nat.lt_succ_self m))

/-- **Every run of the description is live**, from every tape position and record wire. -/
def Desc.Live (D : Nat → Nat → Desc) : Prop := ∀ p cb, (D p cb).L

theorem Desc.Live.then {A B : Nat → Nat → Desc} (hA : Desc.Live A) (hB : Desc.Live B) :
    Desc.Live (Desc.then A B) := fun p cb ↦ ⟨hA p cb, hB _ _⟩

theorem Desc.Live.iter {G : Nat → Nat → Nat → Desc} (h : ∀ k, Desc.Live (G k)) :
    ∀ m, Desc.Live (Desc.iter G m)
  | 0 => fun _ _ ↦ trivial
  | m + 1 => (Desc.Live.iter h m).then (h m)

/-- On a tape whose bits are all equal, every run of releases is live. -/
theorem relDesc_live (h : ∀ i j, tape i = tape j) (r : Nat) : Desc.Live (relDesc tape r) :=
  fun _ _ _ _ ↦ h _ _

/-- Descriptions of one slot width use as many slots as there are. -/
theorem Desc.iter_k {G : Nat → Nat → Nat → Desc} {w : Nat} (h : ∀ j p c, (G j p c).k = w) :
    ∀ m p c, (Desc.iter G m p c).k = m * w
  | 0, _, _ => (Nat.zero_mul w).symm
  | m + 1, p, c => by
      show (Desc.iter G m p c).k + (G m _ _).k = _
      rw [Desc.iter_k h m p c, h, Nat.succ_mul]

/-- The slot of index `k` among `m` slots of width `w` ends within them. -/
theorem slot_le {k m : Nat} (h : k < m) (w : Nat) : k * w + w ≤ m * w := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right w h

/-- The changes `X 0`, …, `X (m − 1)` of a word one after the other. -/
def iterW (X : Nat → Word → Word) : Nat → Word → Word
  | 0 => fun R ↦ R
  | m + 1 => fun R ↦ X m (iterW X m R)

theorem iterW_offRec {cb tot : Nat} {X : Nat → Word → Word} :
    ∀ m, (∀ k < m, OffRec cb tot (X k)) → OffRec cb tot (iterW X m)
  | 0, _ => OffRec.id cb tot
  | m + 1, h => (h m (Nat.lt_succ_self m)).comp (iterW_offRec m fun k hk ↦ h k (by omega))

/-- A wire that every change keeps is kept. -/
theorem iterW_keep {X : Nat → Word → Word} {u : Nat} :
    ∀ m, (∀ k < m, ∀ R, X k R u = R u) → ∀ R, iterW X m R u = R u
  | 0, _, _ => rfl
  | m + 1, h, R =>
      (h m (Nat.lt_succ_self m) _).trans (iterW_keep m (fun k hk ↦ h k (by omega)) R)

/-- **A loop of shaped runs, their words changes off the records.**  Step `k` has the
description `G k` from where the steps before it end, and ends in the change `X k` of its
records' change; the loop has the description `Desc.iter G m` and ends in `iterW X m` of its
records' change. -/
theorem Shaped.loop {e : Nat → WState → WRun} (G : Nat → Nat → Nat → Desc)
    (X : Nat → Word → Word) {c0 tot cb : Nat} (s : WState) (hs : s.pend = none) :
    ∀ m : Nat, (∀ k < m, OffRec c0 tot (X k)) →
      (∀ k < m, RecT c0 tot (G k (s.pos + (Desc.iter G k s.pos cb).n)
        (cb + (Desc.iter G k s.pos cb).k)).F) →
      (∀ k < m, ∀ t : WState, t.pend = none →
        t.word = iterW X k ((Desc.iter G k s.pos cb).F s.word) →
        t.pos = s.pos + (Desc.iter G k s.pos cb).n →
        Shaped (e k t) t (G k t.pos (cb + (Desc.iter G k s.pos cb).k))
          (X k ((G k t.pos (cb + (Desc.iter G k s.pos cb).k)).F t.word))) →
      Shaped (runList (List.range m) e s) s (Desc.iter G m s.pos cb)
        (iterW X m ((Desc.iter G m s.pos cb).F s.word))
  | 0, _, _, _ =>
      (WRun.Is.st hs).congr Iff.rfl (fun _ ↦ (pow_zero _).symm) (fun _ ↦ rfl) rfl
  | m + 1, hX, hF, h => by
      rw [List.range_succ, runList_append]
      refine Shaped.bindOff (A := Desc.iter G m) (B := G m) (X1 := iterW X m) (X2 := X m)
        (Shaped.loop G X s hs m (fun k hk ↦ hX k (by omega)) (fun k hk ↦ hF k (by omega))
          (fun k hk ↦ h k (by omega))) ?_ (iterW_offRec m fun k hk ↦ hX k (by omega))
        (hF m (Nat.lt_succ_self m))
      rw [runList_singleton]
      exact h m (Nat.lt_succ_self m) _ rfl rfl rfl

section ForRange

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (pl : Bool) (d : Nat) (env : VarEnv)
  (W : Nat → Nat)

/-- **A `for` loop of shaped runs** in slots of `w` records each, the loop variable from `l0`:
step `k` runs in the slot from `cb + k * w`. -/
theorem Shaped.forRange (v : String) (lo top : GExpr) (b : Circ) (m l0 : Nat)
    (hlo : lo.eval env ae = l0) (htop : top.eval env ae = l0 + m)
    (G : Nat → Nat → Nat → Desc) (X : Nat → Word → Word) (w : Nat)
    (hw : ∀ j p c, (G j p c).k = w) {c0 tot cb : Nat} (s : WState) (hs : s.pend = none)
    (hX : ∀ k < m, OffRec c0 tot (X k)) (hF : ∀ k < m, ∀ p, RecT c0 tot (G k p (cb + k * w)).F)
    (h : ∀ k < m, ∀ t : WState, t.pend = none →
      t.word = iterW X k ((Desc.iter G k s.pos cb).F s.word) →
      t.pos = s.pos + (Desc.iter G k s.pos cb).n →
      Shaped (exec gs ae dim pl tape (d + 1) b ((v, l0 + k) :: env) W t) t
        (G k t.pos (cb + k * w)) (X k ((G k t.pos (cb + k * w)).F t.word))) :
    Shaped (exec gs ae dim pl tape (d + 1) (.forRange v lo top b) env W s) s
      (Desc.iter G m s.pos cb) (iterW X m ((Desc.iter G m s.pos cb).F s.word)) := by
  rw [exec_forRange, hlo, htop, Nat.add_sub_cancel_left]
  refine Shaped.loop G X s hs m hX (fun k hk ↦ ?_) (fun k hk t ht hword hpos ↦ ?_)
  · rw [Desc.iter_k hw]
    exact hF k hk _
  · rw [Desc.iter_k hw]
    exact h k hk t ht hword hpos

end ForRange

#verify_clean OffRec.comm
#verify_clean Shaped.bindOff
#verify_clean Shaped.afterOff
#verify_clean Shaped.loop
#verify_clean Shaped.forRange
#verify_clean Desc.Live.then
#verify_clean Desc.Live.iter
#verify_clean relDesc_live

/-! ## Registers apart -/

/-- Two registers on disjoint wires. -/
abbrev Disj (a wa b wb : Nat) : Prop := a + wa ≤ b ∨ b + wb ≤ a

/-- Three data registers `A`, `T`, `V` and a block of records, pairwise apart. -/
structure Lay3 (aB aw tB tw vB vw cb tot : Nat) : Prop where
  aT : Disj aB aw tB tw
  aV : Disj aB aw vB vw
  aR : Disj aB aw cb tot
  tV : Disj tB tw vB vw
  tR : Disj tB tw cb tot
  vR : Disj vB vw cb tot

/-! ## A word between two calls -/

/-- **A word between two calls** of a gadget that writes the registers `A`, `T`, `V` and
consecutive record slots, `g` the word before the gadget and `sb` the next free record wire:
off the registers and the records it is `g`; it holds the three values; the records from `sb`
are clear; and its records are the change `Fc` of `g`'s. -/
structure Inv3 (aB aw tB tw vB vw cb tot sb : Nat) (g w : Word) (A T V : Nat)
    (Fc : Word → Word) : Prop where
  le : cb ≤ sb
  off : ∀ u, (u < aB ∨ aB + aw ≤ u) → (u < tB ∨ tB + tw ≤ u) → (u < vB ∨ vB + vw ≤ u) →
    (u < cb ∨ cb + tot ≤ u) → w u = g u
  clr : ∀ v, sb ≤ v → v < cb + tot → w v = false
  a : ∀ i < aw, w (aB + i) = A.testBit i
  t : ∀ i < tw, w (tB + i) = T.testBit i
  v : ∀ i < vw, w (vB + i) = V.testBit i
  recs : ∀ u, cb ≤ u → u < cb + tot → w u = Fc g u
  recT : RecT cb tot Fc

section Inv3

variable {aB aw tB tw vB vw cb tot sb : Nat} {g w : Word} {A T V : Nat} {Fc : Word → Word}

/-- The word before the gadget. -/
theorem Inv3.init (hA : ∀ i < aw, g (aB + i) = A.testBit i)
    (hT : ∀ i < tw, g (tB + i) = T.testBit i) (hV : ∀ i < vw, g (vB + i) = V.testBit i)
    (hR : ∀ k < tot, g (cb + k) = false) :
    Inv3 aB aw tB tw vB vw cb tot cb g g A T V (fun R ↦ R) :=
  { le := Nat.le_refl cb
    off := fun _ _ _ _ _ ↦ rfl
    clr := fun v h1 h2 ↦ by
      have h := hR (v - cb) (by omega)
      rwa [show cb + (v - cb) = v by omega] at h
    a := hA
    t := hT
    v := hV
    recs := fun _ _ _ ↦ rfl
    recT := RecT.id cb tot }

/-- **A call that writes `T`** and the next `r` records. -/
theorem Inv3.wrT (L : Lay3 aB aw tB tw vB vw cb tot)
    (h : Inv3 aB aw tB tw vB vw cb tot sb g w A T V Fc) {F : Word → Word} {r : Nat}
    (hF : RecT sb r F) (hr : sb + r ≤ cb + tot) (T' : Nat) :
    Inv3 aB aw tB tw vB vw cb tot (sb + r) g (seg tB tw T'.testBit (F w)) A T' V
      (fun R ↦ F (Fc R)) := by
  have hle := h.le
  have hF' : RecT cb tot F := hF.mono hle hr
  have tR := L.tR
  refine ⟨by omega, fun u ha ht hv hr' ↦ ?_, fun v h1 h2 ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_, fun u h1 h2 ↦ ?_, RecT.comp hF' h.recT⟩
  · rw [seg_out ht, hF'.off w u hr']
    exact h.off u ha ht hv hr'
  · rw [seg_out (by omega), hF.off w v (by omega)]
    exact h.clr v (by omega) h2
  · have := L.aT
    have := L.aR
    rw [seg_out (by omega), hF'.off w _ (by omega)]
    exact h.a i hi
  · rw [seg_at hi]
  · have := L.tV
    have := L.vR
    rw [seg_out (by omega), hF'.off w _ (by omega)]
    exact h.v i hi
  · rw [seg_out (by omega)]
    exact hF'.on w (Fc g) h.recs u h1 h2

/-- **A call that writes `V`** and the next `r` records. -/
theorem Inv3.wrV (L : Lay3 aB aw tB tw vB vw cb tot)
    (h : Inv3 aB aw tB tw vB vw cb tot sb g w A T V Fc) {F : Word → Word} {r : Nat}
    (hF : RecT sb r F) (hr : sb + r ≤ cb + tot) (V' : Nat) :
    Inv3 aB aw tB tw vB vw cb tot (sb + r) g (seg vB vw V'.testBit (F w)) A T V'
      (fun R ↦ F (Fc R)) := by
  have hle := h.le
  have hF' : RecT cb tot F := hF.mono hle hr
  have vR := L.vR
  refine ⟨by omega, fun u ha ht hv hr' ↦ ?_, fun v h1 h2 ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_, fun u h1 h2 ↦ ?_, RecT.comp hF' h.recT⟩
  · rw [seg_out hv, hF'.off w u hr']
    exact h.off u ha ht hv hr'
  · rw [seg_out (by omega), hF.off w v (by omega)]
    exact h.clr v (by omega) h2
  · have := L.aV
    have := L.aR
    rw [seg_out (by omega), hF'.off w _ (by omega)]
    exact h.a i hi
  · have := L.tV
    have := L.tR
    rw [seg_out (by omega), hF'.off w _ (by omega)]
    exact h.t i hi
  · rw [seg_at hi]
  · rw [seg_out (by omega)]
    exact hF'.on w (Fc g) h.recs u h1 h2

/-- **A call that writes `A`** and the next `r` records. -/
theorem Inv3.wrA (L : Lay3 aB aw tB tw vB vw cb tot)
    (h : Inv3 aB aw tB tw vB vw cb tot sb g w A T V Fc) {F : Word → Word} {r : Nat}
    (hF : RecT sb r F) (hr : sb + r ≤ cb + tot) (A' : Nat) :
    Inv3 aB aw tB tw vB vw cb tot (sb + r) g (seg aB aw A'.testBit (F w)) A' T V
      (fun R ↦ F (Fc R)) := by
  have hle := h.le
  have hF' : RecT cb tot F := hF.mono hle hr
  have aR := L.aR
  refine ⟨by omega, fun u ha ht hv hr' ↦ ?_, fun v h1 h2 ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_, fun u h1 h2 ↦ ?_, RecT.comp hF' h.recT⟩
  · rw [seg_out ha, hF'.off w u hr']
    exact h.off u ha ht hv hr'
  · rw [seg_out (by omega), hF.off w v (by omega)]
    exact h.clr v (by omega) h2
  · rw [seg_at hi]
  · have := L.aT
    have := L.tR
    rw [seg_out (by omega), hF'.off w _ (by omega)]
    exact h.t i hi
  · have := L.aV
    have := L.vR
    rw [seg_out (by omega), hF'.off w _ (by omega)]
    exact h.v i hi
  · rw [seg_out (by omega)]
    exact hF'.on w (Fc g) h.recs u h1 h2

/-- **The word after the gadget**, when `A` and `V` hold again what they held: the first word
with the target written over the records. -/
theorem Inv3.final (L : Lay3 aB aw tB tw vB vw cb tot)
    (h : Inv3 aB aw tB tw vB vw cb tot sb g w A T V Fc)
    (hA : ∀ i < aw, g (aB + i) = A.testBit i) (hV : ∀ i < vw, g (vB + i) = V.testBit i) :
    w = seg tB tw T.testBit (Fc g) := by
  funext u
  by_cases hr : cb ≤ u ∧ u < cb + tot
  · have := L.tR
    rw [seg_out (by omega)]
    exact h.recs u hr.1 hr.2
  · have hro : u < cb ∨ cb + tot ≤ u := by omega
    by_cases ht : tB ≤ u ∧ u < tB + tw
    · rw [seg_in ht.1 ht.2]
      have h1 := h.t (u - tB) (by omega)
      rwa [show tB + (u - tB) = u by omega] at h1
    · rw [seg_out (by omega), h.recT.off g u hro]
      by_cases ha : aB ≤ u ∧ u < aB + aw
      · have h1 := h.a (u - aB) (by omega)
        have h2 := hA (u - aB) (by omega)
        rw [show aB + (u - aB) = u by omega] at h1 h2
        rw [h1, h2]
      · by_cases hv : vB ≤ u ∧ u < vB + vw
        · have h1 := h.v (u - vB) (by omega)
          have h2 := hV (u - vB) (by omega)
          rw [show vB + (u - vB) = u by omega] at h1 h2
          rw [h1, h2]
        · exact h.off u (by omega) (by omega) (by omega) hro

/-- **The word in normal form**: the three registers written over the changed records. -/
theorem Inv3.normal (h : Inv3 aB aw tB tw vB vw cb tot sb g w A T V Fc) :
    w = seg aB aw A.testBit (seg tB tw T.testBit (seg vB vw V.testBit (Fc g))) := by
  funext u
  by_cases ha : aB ≤ u ∧ u < aB + aw
  · rw [seg_in ha.1 ha.2]
    have h1 := h.a (u - aB) (by omega)
    rwa [show aB + (u - aB) = u by omega] at h1
  · rw [seg_out (by omega)]
    by_cases ht : tB ≤ u ∧ u < tB + tw
    · rw [seg_in ht.1 ht.2]
      have h1 := h.t (u - tB) (by omega)
      rwa [show tB + (u - tB) = u by omega] at h1
    · rw [seg_out (by omega)]
      by_cases hv : vB ≤ u ∧ u < vB + vw
      · rw [seg_in hv.1 hv.2]
        have h1 := h.v (u - vB) (by omega)
        rwa [show vB + (u - vB) = u by omega] at h1
      · rw [seg_out (by omega)]
        by_cases hr : cb ≤ u ∧ u < cb + tot
        · exact h.recs u hr.1 hr.2
        · rw [h.recT.off g u (by omega)]
          exact h.off u (by omega) (by omega) (by omega) (by omega)

end Inv3

end FormalRV.Audit.IonQ.Compilation.Run
