import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Frame

/-!
# Parts of a gadget, and their runs in consecutive record slots

A gadget made of many calls, each on the same registers and on the next slot of records, is
described part by part.  What a call asks of the word before it (carries clear, its records
clear, no sign from its wrap addition) is stated once, on the word that the parts before it
leave, and the composition lemmas carry it through.

* `Desc.inSlot`: a description in a slot of more records than it writes.
* `Trk`: the word between two parts.  It agrees off the records with the word `T` that the
  changes of the data alone give, its carries are clear, and its records from the next free
  wire are clear.
* `Part`: a part's description, its change of the word off the records, the words on which it
  leaves no sign, and the records it uses.  `Part.then`, `Part.after`, `Part.thenW`,
  `Part.iter`: parts one after the other, a part after or before a step that only changes the
  word, a loop of parts.
* `Runs cB cw cb tot lo e A`: the program `e` is the part `A` from the record wire `lo`, on
  every word tracked by `Trk`.  `Runs.seq`, `Runs.after`, `Runs.thenW`, `Runs.loop`, and their
  forms for the interpreter (`Runs.execSeq`, `Runs.execAfter`, `Runs.execThenW`,
  `Runs.forRange`); `Runs.shaped`: the run from a word with the carries and the records clear;
  `Runs.widen`: more carries, when the part keeps the added ones; `Runs.trkAfter`,
  `Runs.keepFar`, `Runs.bindAt`: a part followed by any run, the word after it tracked and the
  records outside its slot kept; `Part.inSlot`, `Runs.inSlot`: a part in a wider slot.
* `WordStep`: a program that only changes the word; `WordStep.seq`, `WordStep.execSeq`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder

variable (tape : Nat → Bool)

/-! ## A description in a wider slot -/

/-- The description `D` in a slot of `w` records. -/
def Desc.inSlot (D : Nat → Nat → Desc) (w : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨(D p cb).L, (D p cb).r, (D p cb).n, w, (D p cb).F⟩

theorem Desc.Live.inSlot {D : Nat → Nat → Desc} (h : Desc.Live D) (w : Nat) :
    Desc.Live (Desc.inSlot D w) := h

theorem Desc.Fits.inSlot {D : Nat → Nat → Desc} {w : Nat} (hD : Desc.Fits D)
    (h : ∀ p cb, (D p cb).k ≤ w) : Desc.Fits (Desc.inSlot D w) := fun p cb ↦
  (hD p cb).mono (Nat.le_refl _) (Nat.add_le_add_left (h p cb) cb)

/-! ## The word between two parts -/

/-- **The word `R` between two parts** of a gadget with carries on `[cB, cB + cw)` and records
on `[cb, cb + tot)`, the records `[lo, hi)` still to be used: off the records it is the word
`T`, the carries are clear, and the records `[lo, hi)` are clear. -/
structure Trk (cB cw cb tot lo hi : Nat) (R T : Word) : Prop where
  le : cb ≤ lo
  hi_le : hi ≤ cb + tot
  dis : Disj cB cw cb tot
  eq : ∀ v, v < cb ∨ cb + tot ≤ v → R v = T v
  car : ∀ i < cw, R (cB + i) = false
  clr : ∀ u, lo ≤ u → u < hi → R u = false

section Trk

variable {cB cw cb tot lo hi : Nat} {R T : Word}

/-- A change off the records that keeps the carries, on both words. -/
theorem Trk.step (h : Trk cB cw cb tot lo hi R T) {X : Word → Word} (hX : OffRec cb tot X)
    (hXc : ∀ (R : Word) (u : Nat), cB ≤ u → u < cB + cw → X R u = R u) :
    Trk cB cw cb tot lo hi (X R) (X T) :=
  { le := h.le
    hi_le := h.hi_le
    dis := h.dis
    eq := fun v hv ↦ hX.blind R T h.eq v hv
    car := fun i hi' ↦ (hXc R _ (Nat.le_add_right _ _) (by omega)).trans (h.car i hi')
    clr := fun u hu1 hu2 ↦
      (hX.keep R u (by have := h.le; omega) (by have := h.hi_le; omega)).trans
        (h.clr u hu1 hu2) }

/-- A change of the next `k` records. -/
theorem Trk.recs (h : Trk cB cw cb tot lo hi R T) {F : Word → Word} {k : Nat}
    (hF : RecT lo k F) (hk : lo + k ≤ hi) : Trk cB cw cb tot (lo + k) hi (F R) T :=
  { le := by have := h.le; omega
    hi_le := h.hi_le
    dis := h.dis
    eq := fun v hv ↦
      (hF.off R v (by have := h.le; have := h.hi_le; omega)).trans (h.eq v hv)
    car := fun i hi' ↦
      (hF.off R _ (by have := h.le; have := h.hi_le; have := h.dis; omega)).trans (h.car i hi')
    clr := fun u hu1 hu2 ↦ (hF.off R u (by omega)).trans (h.clr u (by omega) hu2) }

end Trk

/-! ## Parts -/

/-- **A part of a gadget**: its description, its change of the word off the records, the words
on which it leaves no sign, and the records it uses. -/
structure Part where
  G : Nat → Nat → Desc
  X : Word → Word
  P : Word → Prop
  w : Nat

/-- No part. -/
def Part.unit : Part := ⟨Desc.unit, fun R ↦ R, fun _ ↦ True, 0⟩

/-- Two parts one after the other. -/
def Part.then (A B : Part) : Part :=
  ⟨Desc.then A.G B.G, fun R ↦ B.X (A.X R), fun T ↦ A.P T ∧ B.P (A.X T), A.w + B.w⟩

/-- A part after a step that only changes the word. -/
def Part.after (Y : Word → Word) (A : Part) : Part :=
  ⟨A.G, fun R ↦ A.X (Y R), fun T ↦ A.P (Y T), A.w⟩

/-- A part, then a step that only changes the word. -/
def Part.thenW (A : Part) (Y : Word → Word) : Part := ⟨A.G, fun R ↦ Y (A.X R), A.P, A.w⟩

/-- A part in a slot of `w` records, wider than it uses. -/
def Part.inSlot (A : Part) (w : Nat) : Part := ⟨Desc.inSlot A.G w, A.X, A.P, w⟩

/-- The parts `S 0`, …, `S (m − 1)` one after the other. -/
def Part.iter (S : Nat → Part) : Nat → Part
  | 0 => Part.unit
  | m + 1 => (Part.iter S m).then (S m)

/-- Loops of parts with the same changes and conditions have the same change and condition. -/
theorem Part.iter_shape {S S' : Nat → Part} (h : ∀ k, (S k).X = (S' k).X ∧ (S k).P = (S' k).P) :
    ∀ m, (Part.iter S m).X = (Part.iter S' m).X ∧ (Part.iter S m).P = (Part.iter S' m).P
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
      obtain ⟨h1, h2⟩ := Part.iter_shape h m
      obtain ⟨h3, h4⟩ := h m
      show (fun R ↦ (S m).X ((Part.iter S m).X R)) = (fun R ↦ (S' m).X ((Part.iter S' m).X R)) ∧
        (fun T ↦ (Part.iter S m).P T ∧ (S m).P ((Part.iter S m).X T)) =
          (fun T ↦ (Part.iter S' m).P T ∧ (S' m).P ((Part.iter S' m).X T))
      rw [h1, h2, h3, h4]
      exact ⟨rfl, rfl⟩

theorem Part.iter_live {S : Nat → Part} (h : ∀ k, Desc.Live (S k).G) :
    ∀ m, Desc.Live (Part.iter S m).G
  | 0 => fun _ _ ↦ trivial
  | m + 1 => (Part.iter_live h m).then (h m)

/-- Parts of one slot width use as many slots as there are. -/
theorem Part.iter_w {S : Nat → Part} {w : Nat} :
    ∀ m, (∀ k < m, (S k).w = w) → (Part.iter S m).w = m * w
  | 0, _ => (Nat.zero_mul w).symm
  | m + 1, h => by
      show (Part.iter S m).w + (S m).w = _
      rw [Part.iter_w m fun k hk ↦ h k (by omega), h m (Nat.lt_succ_self m), Nat.succ_mul]

/-- A loop leaves no sign when each of its parts leaves none on the word the parts before it
give. -/
theorem Part.iter_P {S : Nat → Part} {T : Word} :
    ∀ m, (∀ k < m, (S k).P ((Part.iter S k).X T)) → (Part.iter S m).P T
  | 0, _ => trivial
  | m + 1, h => ⟨Part.iter_P m fun k hk ↦ h k (by omega), h m (Nat.lt_succ_self m)⟩

/-! ## The combinators' changes and conditions, unfolded -/

theorem Part.after_X (Y : Word → Word) (A : Part) (R : Word) :
    (Part.after Y A).X R = A.X (Y R) := rfl

theorem Part.after_P (Y : Word → Word) (A : Part) (R : Word) :
    (Part.after Y A).P R = A.P (Y R) := rfl

theorem Part.then_X (A B : Part) (R : Word) : (Part.then A B).X R = B.X (A.X R) := rfl

theorem Part.then_P (A B : Part) (R : Word) : (Part.then A B).P R = (A.P R ∧ B.P (A.X R)) := rfl

theorem Part.thenW_X (A : Part) (Y : Word → Word) (R : Word) :
    (Part.thenW A Y).X R = Y (A.X R) := rfl

theorem Part.thenW_P (A : Part) (Y : Word → Word) (R : Word) : (Part.thenW A Y).P R = A.P R := rfl

theorem Part.iter_X_zero (S : Nat → Part) (R : Word) : (Part.iter S 0).X R = R := rfl

theorem Part.iter_X_succ (S : Nat → Part) (m : Nat) (R : Word) :
    (Part.iter S (m + 1)).X R = (S m).X ((Part.iter S m).X R) := rfl

theorem Part.iter_P_zero (S : Nat → Part) (R : Word) : (Part.iter S 0).P R = True := rfl

theorem Part.iter_P_succ (S : Nat → Part) (m : Nat) (R : Word) :
    (Part.iter S (m + 1)).P R = ((Part.iter S m).P R ∧ (S m).P ((Part.iter S m).X R)) := rfl

/-! ## Programs that only change the word -/

/-- **A program that only changes the word**, by `Y`. -/
def WordStep (e : WState → WRun) (Y : Word → Word) : Prop :=
  ∀ t : WState, t.pend = none → e t = .st (t.setWord (Y t.word))

theorem WordStep.seq {e1 e2 : WState → WRun} {Y1 Y2 : Word → Word} (h1 : WordStep e1 Y1)
    (h2 : WordStep e2 Y2) : WordStep (fun t ↦ (e1 t).bind e2) (fun R ↦ Y2 (Y1 R)) :=
  fun t ht ↦ by
    show (e1 t).bind e2 = _
    rw [h1 t ht]
    exact h2 (t.setWord (Y1 t.word)) ht

/-! ## Runs of parts -/

/-- **The program `e` is the part `A` from the record wire `lo`**, in a gadget with carries on
`[cB, cB + cw)` and records on `[cb, cb + tot)`: the part uses `A.w` records, its change of the
records stays in them, its change of the word is off the records and keeps the carries, and on
every tracked word on which it leaves no sign the run has the part's description and ends in
the part's change of the word. -/
structure Runs (cB cw cb tot lo : Nat) (e : WState → WRun) (A : Part) : Prop where
  wid : ∀ p c, (A.G p c).k = A.w
  fits : Desc.Fits A.G
  offR : OffRec cb tot A.X
  keepC : ∀ (R : Word) (u : Nat), cB ≤ u → u < cB + cw → A.X R u = R u
  run : ∀ (t : WState) (T : Word) (hi : Nat), t.pend = none →
    Trk cB cw cb tot lo hi t.word T → lo + A.w ≤ hi → A.P T →
    Shaped (e t) t (A.G t.pos lo) (A.X ((A.G t.pos lo).F t.word))

section Runs

variable {cB cw cb tot lo : Nat}

/-- The same part, the program written otherwise. -/
theorem Runs.congr {e e' : WState → WRun} {A : Part} (h : Runs cB cw cb tot lo e A)
    (he : ∀ t, e' t = e t) : Runs cB cw cb tot lo e' A := by
  obtain rfl : e' = e := funext he
  exact h

/-- The same part, the record wire written otherwise. -/
theorem Runs.at {e : WState → WRun} {A : Part} {lo' : Nat} (h : Runs cB cw cb tot lo e A)
    (hlo : lo = lo') : Runs cB cw cb tot lo' e A :=
  hlo ▸ h

/-- No program is no part. -/
theorem Runs.unit : Runs cB cw cb tot lo (fun t ↦ .st t) Part.unit :=
  { wid := fun _ _ ↦ rfl
    fits := fun _ c ↦ RecT.id c 0
    offR := OffRec.id cb tot
    keepC := fun _ _ _ _ ↦ rfl
    run := fun _ _ _ ht _ _ _ ↦
      (WRun.Is.st ht).congr Iff.rfl (fun _ ↦ (pow_zero _).symm) (fun _ ↦ rfl) rfl }

/-- **Two parts one after the other**, the second from the record wire where the first ends. -/
theorem Runs.seq {e1 e2 : WState → WRun} {A B : Part} (h1 : Runs cB cw cb tot lo e1 A)
    (h2 : Runs cB cw cb tot (lo + A.w) e2 B) :
    Runs cB cw cb tot lo (fun t ↦ (e1 t).bind e2) (A.then B) :=
  { wid := fun p c ↦ by
      show (A.G p c).k + (B.G _ _).k = A.w + B.w
      rw [h1.wid, h2.wid]
    fits := h1.fits.then h2.fits
    offR := h2.offR.comp h1.offR
    keepC := fun R u hu1 hu2 ↦ (h2.keepC _ u hu1 hu2).trans (h1.keepC R u hu1 hu2)
    run := fun t T hi ht hT hhi hP ↦ by
      have hk : (A.G t.pos lo).k = A.w := h1.wid _ _
      have hhi' : lo + (A.w + B.w) ≤ hi := hhi
      have hP' : A.P T ∧ B.P (A.X T) := hP
      have hF1 : RecT lo A.w (A.G t.pos lo).F := by
        have := h1.fits t.pos lo
        rwa [hk] at this
      have hT' := (hT.recs hF1 (by omega)).step h1.offR h1.keepC
      have h2' := h2.run ⟨t.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A.G t.pos lo).r,
        A.X ((A.G t.pos lo).F t.word), none, t.pos + (A.G t.pos lo).n⟩ (A.X T) hi rfl hT'
        (by omega) hP'.2
      refine Shaped.bindOff (A := A.G) (B := B.G) (cb := lo) (c0 := cb) (tot := tot)
        (X1 := A.X) (X2 := B.X) (h1.run t T hi ht hT (by omega) hP'.1) ?_ h1.offR ?_
      · rw [hk]
        exact h2'
      · rw [hk]
        exact (h2.fits _ _).mono (by have := hT.le; omega)
          (by rw [h2.wid]; have := hT.hi_le; omega) }

/-- **A part after a step that only changes the word.** -/
theorem Runs.after {e1 e2 : WState → WRun} {Y : Word → Word} {A : Part}
    (hY : OffRec cb tot Y) (hYc : ∀ (R : Word) (u : Nat), cB ≤ u → u < cB + cw → Y R u = R u)
    (he : WordStep e1 Y) (h : Runs cB cw cb tot lo e2 A) :
    Runs cB cw cb tot lo (fun t ↦ (e1 t).bind e2) (A.after Y) :=
  { wid := h.wid
    fits := h.fits
    offR := h.offR.comp hY
    keepC := fun R u hu1 hu2 ↦ (h.keepC _ u hu1 hu2).trans (hYc R u hu1 hu2)
    run := fun t T hi ht hT hhi hP ↦
      Shaped.afterOff (X := A.X) (Y := Y) (D := A.G t.pos lo) (he t ht)
        (h.run (t.setWord (Y t.word)) (Y T) hi ht (hT.step hY hYc) hhi hP) hY
        ((h.fits _ _).mono hT.le
          (by rw [h.wid]; have := hT.hi_le; have : lo + A.w ≤ hi := hhi; omega)) }

/-- **A part, then a step that only changes the word.** -/
theorem Runs.thenW {e1 e2 : WState → WRun} {Y : Word → Word} {A : Part}
    (h : Runs cB cw cb tot lo e1 A) (hY : OffRec cb tot Y)
    (hYc : ∀ (R : Word) (u : Nat), cB ≤ u → u < cB + cw → Y R u = R u) (he : WordStep e2 Y) :
    Runs cB cw cb tot lo (fun t ↦ (e1 t).bind e2) (A.thenW Y) :=
  { wid := h.wid
    fits := h.fits
    offR := hY.comp h.offR
    keepC := fun R u hu1 hu2 ↦ (hYc _ u hu1 hu2).trans (h.keepC R u hu1 hu2)
    run := fun t T hi ht hT hhi hP ↦
      Shaped.then_word (f' := Y (A.X ((A.G t.pos lo).F t.word))) (h.run t T hi ht hT hhi hP)
        (he _ rfl) }

/-- **A loop of parts** in slots of `w` records each: part `k` runs from `lo + k * w`. -/
theorem Runs.loop {e : Nat → WState → WRun} {S : Nat → Part} {w : Nat} :
    ∀ m, (∀ k < m, (S k).w = w) → (∀ k < m, Runs cB cw cb tot (lo + k * w) (e k) (S k)) →
      Runs cB cw cb tot lo (runList (List.range m) e) (Part.iter S m)
  | 0, _, _ => Runs.unit.congr fun _ ↦ rfl
  | m + 1, hw, h => by
      have hm : Runs cB cw cb tot (lo + (Part.iter S m).w) (e m) (S m) := by
        rw [Part.iter_w m fun k hk ↦ hw k (by omega)]
        exact h m (Nat.lt_succ_self m)
      exact ((Runs.loop m (fun k hk ↦ hw k (by omega)) fun k hk ↦ h k (by omega)).seq
        hm).congr fun t ↦ by
          rw [List.range_succ, runList_append]
          exact congrArg _ (funext fun s ↦ by rw [runList_singleton])

/-- **The run of a part from a word with the carries and its records clear.** -/
theorem Runs.shaped {e : WState → WRun} {A : Part} (h : Runs cB cw cb tot lo e A) (s : WState)
    (hs : s.pend = none) (dis : Disj cB cw cb tot) (h1 : cb ≤ lo) (h2 : lo + A.w ≤ cb + tot)
    (hC : ∀ i < cw, s.word (cB + i) = false) (hR : ∀ k < A.w, s.word (lo + k) = false)
    (hP : A.P s.word) : Shaped (e s) s (A.G s.pos lo) (A.X ((A.G s.pos lo).F s.word)) :=
  h.run s s.word (lo + A.w) hs
    { le := h1
      hi_le := h2
      dis := dis
      eq := fun _ _ ↦ rfl
      car := hC
      clr := fun u hu1 hu2 ↦ by
        have := hR (u - lo) (by omega)
        rwa [show lo + (u - lo) = u by omega] at this }
    (Nat.le_refl _) hP

/-- **The word after a part** is tracked from the record wire where the part ends. -/
theorem Runs.trkAfter {e : WState → WRun} {A : Part} (h : Runs cB cw cb tot lo e A) (p : Nat)
    {hi : Nat} {R T : Word} (hT : Trk cB cw cb tot lo hi R T) (hhi : lo + A.w ≤ hi) :
    Trk cB cw cb tot (lo + A.w) hi (A.X ((A.G p lo).F R)) (A.X T) := by
  have hF : RecT lo A.w (A.G p lo).F := by
    have := h.fits p lo
    rwa [h.wid] at this
  exact (hT.recs hF hhi).step h.offR h.keepC

/-- **A part keeps the records outside its slot.** -/
theorem Runs.keepFar {e : WState → WRun} {A : Part} (h : Runs cB cw cb tot lo e A) (p : Nat)
    (R : Word) {u : Nat} (h1 : cb ≤ u) (h2 : u < cb + tot) (hu : u < lo ∨ lo + A.w ≤ u) :
    A.X ((A.G p lo).F R) u = R u := by
  have hF : RecT lo A.w (A.G p lo).F := by
    have := h.fits p lo
    rwa [h.wid] at this
  rw [h.offR.keep _ u h1 h2, hF.off R u hu]

/-- **A part, then any run** from the state the part leaves. -/
theorem Runs.bindAt {e : WState → WRun} {A : Part} (h : Runs cB cw cb tot lo e A) (t : WState)
    (T : Word) (hi : Nat) (ht : t.pend = none) (hT : Trk cB cw cb tot lo hi t.word T)
    (hhi : lo + A.w ≤ hi) (hP : A.P T) {k : WState → WRun} {L : Prop} {c : ℂ} {f : Word}
    {n : Nat}
    (hk : (k ⟨t.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A.G t.pos lo).r, A.X ((A.G t.pos lo).F t.word),
        none, t.pos + (A.G t.pos lo).n⟩).Is
      ⟨t.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A.G t.pos lo).r, A.X ((A.G t.pos lo).F t.word), none,
        t.pos + (A.G t.pos lo).n⟩ L c f n) :
    ((e t).bind k).Is t ((A.G t.pos lo).L ∧ L) ((Real.sqrt 2 / 2 : ℂ) ^ (A.G t.pos lo).r * c) f
      ((A.G t.pos lo).n + n) :=
  WRun.Is.bind (h.run t T hi ht hT hhi hP) (fun _ ↦ hk)

/-- **A part in a wider slot.** -/
theorem Runs.inSlot {e : WState → WRun} {A : Part} (h : Runs cB cw cb tot lo e A) {w : Nat}
    (hw : A.w ≤ w) : Runs cB cw cb tot lo e (A.inSlot w) :=
  { wid := fun _ _ ↦ rfl
    fits := h.fits.inSlot fun p c ↦ by rw [h.wid]; exact hw
    offR := h.offR
    keepC := h.keepC
    run := fun t T hi ht hT hhi hP ↦ h.run t T hi ht hT
      (Nat.le_trans (Nat.add_le_add_left hw lo) hhi) hP }

/-- **More carries**: a part that keeps the carries `[cB + cw, cB + cw')` runs on the words
whose carries `[cB, cB + cw')` are clear. -/
theorem Runs.widen {e : WState → WRun} {A : Part} {cw' : Nat} (h : Runs cB cw cb tot lo e A)
    (hw : cw ≤ cw') (hk : ∀ (R : Word) (u : Nat), cB + cw ≤ u → u < cB + cw' → A.X R u = R u) :
    Runs cB cw' cb tot lo e A :=
  { wid := h.wid
    fits := h.fits
    offR := h.offR
    keepC := fun R u h1 h2 ↦ by
      rcases Nat.lt_or_ge u (cB + cw) with hu | hu
      · exact h.keepC R u h1 hu
      · exact hk R u hu h2
    run := fun t T hi ht hT hhi hP ↦ h.run t T hi ht
      { le := hT.le
        hi_le := hT.hi_le
        dis := by have := hT.dis; unfold Disj at this ⊢; omega
        eq := hT.eq
        car := fun i hi' ↦ hT.car i (by omega)
        clr := hT.clr } hhi hP }

end Runs

/-! ## Parts of a program -/

section Exec

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (pl : Bool) (d : Nat) (env : VarEnv)
  (W : Nat → Nat)
variable {cB cw cb tot lo : Nat}

/-- Two statements that only change the word. -/
theorem WordStep.execSeq (a b : Circ) {Y1 Y2 : Word → Word}
    (h1 : WordStep (exec gs ae dim pl tape (d + 1) a env W) Y1)
    (h2 : WordStep (exec gs ae dim pl tape (d + 1) b env W) Y2) :
    WordStep (exec gs ae dim pl tape (d + 1) (.seq a b) env W) (fun R ↦ Y2 (Y1 R)) :=
  h1.seq h2

/-- **Two statements, two parts.** -/
theorem Runs.execSeq (a b : Circ) {A B : Part}
    (h1 : Runs cB cw cb tot lo (exec gs ae dim pl tape (d + 1) a env W) A)
    (h2 : Runs cB cw cb tot (lo + A.w) (exec gs ae dim pl tape (d + 1) b env W) B) :
    Runs cB cw cb tot lo (exec gs ae dim pl tape (d + 1) (.seq a b) env W) (A.then B) :=
  h1.seq h2

/-- **A statement that only changes the word, then a part.** -/
theorem Runs.execAfter (a b : Circ) {Y : Word → Word} {A : Part} (hY : OffRec cb tot Y)
    (hYc : ∀ (R : Word) (u : Nat), cB ≤ u → u < cB + cw → Y R u = R u)
    (he : WordStep (exec gs ae dim pl tape (d + 1) a env W) Y)
    (h : Runs cB cw cb tot lo (exec gs ae dim pl tape (d + 1) b env W) A) :
    Runs cB cw cb tot lo (exec gs ae dim pl tape (d + 1) (.seq a b) env W) (A.after Y) :=
  Runs.after hY hYc he h

/-- **A part, then a statement that only changes the word.** -/
theorem Runs.execThenW (a b : Circ) {Y : Word → Word} {A : Part}
    (h : Runs cB cw cb tot lo (exec gs ae dim pl tape (d + 1) a env W) A)
    (hY : OffRec cb tot Y)
    (hYc : ∀ (R : Word) (u : Nat), cB ≤ u → u < cB + cw → Y R u = R u)
    (he : WordStep (exec gs ae dim pl tape (d + 1) b env W) Y) :
    Runs cB cw cb tot lo (exec gs ae dim pl tape (d + 1) (.seq a b) env W) (A.thenW Y) :=
  h.thenW hY hYc he

/-- **A `for` loop of parts** in slots of `w` records each, the loop variable from `l0`: part
`k` runs from `lo + k * w`. -/
theorem Runs.forRange (v : String) (lo' top : GExpr) (b : Circ) (m l0 : Nat)
    (hlo : lo'.eval env ae = l0) (htop : top.eval env ae = l0 + m) {S : Nat → Part} {w : Nat}
    (hw : ∀ k < m, (S k).w = w)
    (h : ∀ k < m, Runs cB cw cb tot (lo + k * w)
      (exec gs ae dim pl tape (d + 1) b ((v, l0 + k) :: env) W) (S k)) :
    Runs cB cw cb tot lo (exec gs ae dim pl tape (d + 1) (.forRange v lo' top b) env W)
      (Part.iter S m) :=
  (Runs.loop m hw h).congr fun t ↦ by rw [exec_forRange, hlo, htop, Nat.add_sub_cancel_left]

end Exec

#verify_clean Trk.step
#verify_clean Trk.recs
#verify_clean Runs.seq
#verify_clean Runs.widen
#verify_clean Runs.trkAfter
#verify_clean Runs.keepFar
#verify_clean Runs.bindAt
#verify_clean Runs.inSlot
#verify_clean Runs.after
#verify_clean Runs.thenW
#verify_clean Runs.loop
#verify_clean Runs.shaped
#verify_clean Runs.forRange
#verify_clean Desc.Live.inSlot
#verify_clean Part.iter_live
#verify_clean Part.iter_shape

end FormalRV.Audit.IonQ.Compilation.Run
