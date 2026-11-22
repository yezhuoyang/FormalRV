import FormalRV.Descent.Passes.Ground.GroundRun
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Segments

/-!
# Runs made of releases

Most gadgets of the arithmetic measure only to release a wire: a Hadamard, a measurement into a
record, and a correction under the record that reads the record's tag.  Such a run reads two
tape positions a release, is live when every tag is its outcome, and multiplies the coefficient
by `√2/2` a release.  So its description depends on one number, the count `r` of releases.

* `relLive tape p r`, `relOut tape p`: the tapes on which `r` releases from the position `p`
  are live, and their outcomes; `relLive_add`, `seg_relOut_append`: releases one after the
  other, and their records on adjacent wires, are counted together.
* `Rel tape run s r f`: the run is `r` releases and ends in the word `f`; `Rel.bind`: one after
  the other.
* `SRel run s L r B f n`, `SRel.bind`: a run of `r` releases with a sign `(−1)^B`, as the wrap
  addition's; the signs of runs one after the other multiply (`B` is their XOR); `xorUpTo`,
  `SRel.loop`, `SRel.forRange`: a loop of them.
* `seg_absorb`: a register written, records written under it, and the register written again.
* `chainPos`, `relChain5`: five runs of releases one after the other, through stage words;
  `relSum`, `Rel.loop`: a loop of them; `Rel.after_word`, `Rel.then_word`: a step that only
  changes the word before or after.
* `RecT cb tot F`: `F` changes the records `[cb, cb + tot)` only; such changes compose
  (`RecT.comp`) and pass a register written off the records (`RecT.comm`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder

variable (tape : Nat → Bool)

/-- The tapes on which `r` releases from the position `p` are live: every tag is its outcome. -/
def relLive (p r : Nat) : Prop := ∀ k < r, tape (p + 2 * k + 1) = tape (p + 2 * k)

/-- The outcomes of the releases from the position `p`. -/
def relOut (p : Nat) : Nat → Bool := fun k ↦ tape (p + 2 * k)

/-- Releases one after the other. -/
theorem relLive_add (p r1 r2 : Nat) :
    relLive tape p (r1 + r2) ↔ relLive tape p r1 ∧ relLive tape (p + 2 * r1) r2 := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ h k (by omega), fun k hk ↦ ?_⟩
    have := h (r1 + k) (by omega)
    rw [show p + 2 * (r1 + k) = p + 2 * r1 + 2 * k by omega] at this
    exact this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hk1 : k < r1
    · exact h1 k hk1
    · have := h2 (k - r1) (by omega)
      rw [show p + 2 * r1 + 2 * (k - r1) = p + 2 * k by omega] at this
      exact this

/-- The records of releases one after the other, on adjacent wires. -/
theorem seg_relOut_append (cb r1 r2 p : Nat) (f : Word) :
    seg (cb + r1) r2 (relOut tape (p + 2 * r1)) (seg cb r1 (relOut tape p) f) =
      seg cb (r1 + r2) (relOut tape p) f := by
  funext u
  simp only [seg, relOut]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- A register written, records written under it, and the register written again. -/
theorem seg_absorb {b n cb r : Nat} {a a' o : Nat → Bool} {R : Word}
    (h : cb + r ≤ b ∨ b + n ≤ cb) :
    seg b n a (seg cb r o (seg b n a' R)) = seg b n a (seg cb r o R) := by
  rw [seg_comm h, seg_idem]

/-- **A run of `r` releases** from the state `s`, ending in the word `f`: live when every tag
is its outcome, the coefficient `(√2/2)^r`, two tape positions a release. -/
def Rel (run : WRun) (s : WState) (r : Nat) (f : Word) : Prop :=
  run.Is s (relLive tape s.pos r) ((Real.sqrt 2 / 2 : ℂ) ^ r) f (2 * r)

/-- **Runs of releases one after the other.** -/
theorem Rel.bind {run : WRun} {s : WState} {r1 r2 : Nat} {f1 f2 : Word} {e : WState → WRun}
    (h1 : Rel tape run s r1 f1)
    (h2 : Rel tape (e ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ r1, f1, none, s.pos + 2 * r1⟩)
      ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ r1, f1, none, s.pos + 2 * r1⟩ r2 f2) :
    Rel tape (run.bind e) s (r1 + r2) f2 :=
  (WRun.Is.bind h1 (fun _ ↦ h2)).congr (relLive_add tape s.pos r1 r2).symm
    (fun _ ↦ (pow_add _ _ _).symm) (fun _ ↦ rfl) (by omega)

/-- **A run of `r` releases with a sign**: live on `L`, the coefficient `(√2/2)^r·(−1)^B`, the
word `f`, `n` tape positions.  The gadgets that repair a released carry by a truncated
comparison leave such a sign; `B` is clear when the comparison is the carry. -/
def SRel (run : WRun) (s : WState) (L : Prop) (r : Nat) (B : Bool) (f : Word) (n : Nat) : Prop :=
  run.Is s L ((Real.sqrt 2 / 2 : ℂ) ^ r * sgn B) f n

/-- **Signed runs one after the other**: the counts add, the signs multiply. -/
theorem SRel.bind {run : WRun} {s : WState} {L1 L2 : Prop} {r1 r2 : Nat} {B1 B2 : Bool}
    {f1 f2 : Word} {n1 n2 : Nat} {e : WState → WRun} (h1 : SRel run s L1 r1 B1 f1 n1)
    (h2 : L1 → SRel (e ⟨s.coef * ((Real.sqrt 2 / 2 : ℂ) ^ r1 * sgn B1), f1, none, s.pos + n1⟩)
      ⟨s.coef * ((Real.sqrt 2 / 2 : ℂ) ^ r1 * sgn B1), f1, none, s.pos + n1⟩ L2 r2 B2 f2 n2) :
    SRel (run.bind e) s (L1 ∧ L2) (r1 + r2) (xor B1 B2) f2 (n1 + n2) :=
  (WRun.Is.bind h1 h2).congr Iff.rfl
    (fun _ ↦ by
      rw [pow_add, ← sgn_mul]
      ring)
    (fun _ ↦ rfl) rfl

/-- A run of releases is a signed run with no sign. -/
theorem Rel.srel {run : WRun} {s : WState} {r : Nat} {f : Word} (h : Rel tape run s r f) :
    SRel run s (relLive tape s.pos r) r false f (2 * r) :=
  WRun.Is.congr h Iff.rfl (fun _ ↦ by simp [sgn]) (fun _ ↦ rfl) rfl

/-- The same run of releases, its word written otherwise. -/
theorem Rel.word {run : WRun} {s : WState} {r : Nat} {f f' : Word} (h : Rel tape run s r f)
    (hf : f = f') : Rel tape run s r f' :=
  hf ▸ h

/-- A run that does nothing is no release. -/
theorem Rel.skip {s : WState} {f : Word} (hs : s.pend = none) (hf : f = s.word) :
    Rel tape (WRun.st s) s 0 f :=
  (WRun.Is.st hs).congr
    ⟨fun _ k hk ↦ absurd hk (Nat.not_lt_zero k), fun _ ↦ trivial⟩ (fun _ ↦ (pow_zero _).symm)
    (fun _ ↦ hf.symm) rfl

/-- A step that only changes the word is a run of no release. -/
theorem Rel.of_word {run : WRun} {s : WState} {g : Word} (hs : s.pend = none)
    (hr : run = .st (s.setWord g)) : Rel tape run s 0 g := by
  rw [hr]
  exact (WRun.Is.word hs).congr
    ⟨fun _ k hk ↦ absurd hk (Nat.not_lt_zero k), fun _ ↦ trivial⟩ (fun _ ↦ (pow_zero _).symm)
    (fun _ ↦ rfl) rfl

/-- The tape position after `k` steps of `cnt i` releases each from `p`. -/
def chainPos (cnt : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => p
  | k + 1 => chainPos cnt p k + 2 * cnt k

/-- The releases of the first `k` steps of `cnt i` releases each. -/
def relSum (cnt : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => relSum cnt k + cnt k

theorem chainPos_eq (cnt : Nat → Nat) (p : Nat) : ∀ k, chainPos cnt p k = p + 2 * relSum cnt k
  | 0 => rfl
  | k + 1 => by
      rw [chainPos, chainPos_eq cnt p k, relSum]
      omega

/-- A run of releases, its count and its word restated. -/
theorem Rel.cast {run : WRun} {s : WState} {r r' : Nat} {f f' : Word} (h : Rel tape run s r f)
    (hr : r = r') (hf : f = f') : Rel tape run s r' f' :=
  hr ▸ hf ▸ h

/-- **A run of releases after a step that only changes the word.** -/
theorem Rel.after_word {r : WRun} {e : WState → WRun} {s : WState} {g f : Word} {k : Nat}
    (hr : r = .st (s.setWord g)) (h : Rel tape (e (s.setWord g)) (s.setWord g) k f) :
    Rel tape (r.bind e) s k f :=
  WRun.Is.after_word hr h

/-- **A run of releases, then a step that only changes the word.** -/
theorem Rel.then_word {r : WRun} {e : WState → WRun} {s : WState} {f f' : Word} {k : Nat}
    (h : Rel tape r s k f)
    (he : e ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ k, f, none, s.pos + 2 * k⟩ =
      .st (WState.setWord ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ k, f, none, s.pos + 2 * k⟩ f')) :
    Rel tape (r.bind e) s k f' :=
  WRun.Is.then_word h he

/-- **A loop of runs of releases**, through the stage words `stg`: step `k` is `cnt k`
releases from the word `stg k` to the word `stg (k + 1)`. -/
theorem Rel.loop {e : Nat → WState → WRun} (cnt : Nat → Nat) (stg : Nat → Word) (p0 : Nat) :
    ∀ (m : Nat), (∀ k < m, ∀ s : WState, s.pend = none → s.word = stg k →
        s.pos = chainPos cnt p0 k → Rel tape (e k s) s (cnt k) (stg (k + 1))) →
      ∀ s : WState, s.pend = none → s.word = stg 0 → s.pos = p0 →
        Rel tape (runList (List.range m) e s) s (relSum cnt m) (stg m)
  | 0, _, _, hs, hw, _ => Rel.skip tape hs hw.symm
  | m + 1, h, s, hs, hw, hp => by
      rw [List.range_succ, runList_append]
      refine Rel.bind tape (Rel.loop cnt stg p0 m (fun k hk ↦ h k (by omega)) s hs hw hp) ?_
      rw [runList_singleton]
      refine h m (Nat.lt_succ_self m) _ rfl rfl ?_
      show s.pos + 2 * relSum cnt m = _
      rw [chainPos_eq, hp]

/-- The XOR of `B 0, …, B (m − 1)`. -/
def xorUpTo (B : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => xor (xorUpTo B m) (B m)

/-- **A loop of signed runs**, through the stage words `stg`: step `k` starts at the position
`p0 + relSum cn k`, is live on `Lv k` there, has `cr k` releases, the sign `B k` and `cn k` tape
positions. -/
theorem SRel.loop {e : Nat → WState → WRun} (Lv : Nat → Nat → Prop) (cr cn : Nat → Nat)
    (B : Nat → Bool) (stg : Nat → Word) (p0 : Nat) :
    ∀ m : Nat, (∀ k < m, ∀ s : WState, s.pend = none → s.word = stg k →
        s.pos = p0 + relSum cn k →
        SRel (e k s) s (Lv k s.pos) (cr k) (B k) (stg (k + 1)) (cn k)) →
      ∀ s : WState, s.pend = none → s.word = stg 0 → s.pos = p0 →
        SRel (runList (List.range m) e s) s (∀ k < m, Lv k (p0 + relSum cn k)) (relSum cr m)
          (xorUpTo B m) (stg m) (relSum cn m)
  | 0, _, s, hs, hw, _ =>
      (WRun.Is.st hs).congr ⟨fun _ k hk ↦ absurd hk (Nat.not_lt_zero k), fun _ ↦ trivial⟩
        (fun _ ↦ by simp [xorUpTo, relSum, sgn]) (fun _ ↦ hw) rfl
  | m + 1, h, s, hs, hw, hp => by
      rw [List.range_succ, runList_append]
      refine (SRel.bind (L2 := Lv m (s.pos + relSum cn m))
        (SRel.loop Lv cr cn B stg p0 m (fun k hk ↦ h k (by omega)) s hs hw hp)
        (fun _ ↦ by
          rw [runList_singleton]
          exact h m (Nat.lt_succ_self m) _ rfl rfl
            (by show s.pos + relSum cn m = _; rw [hp]))).congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact h1 k hk
        · rw [← hp]
          exact h2
      · intro h'
        refine ⟨fun k hk ↦ h' k (by omega), ?_⟩
        rw [hp]
        exact h' m (Nat.lt_succ_self m)

theorem relSum_mono (cnt : Nat → Nat) {a b : Nat} (h : a ≤ b) : relSum cnt a ≤ relSum cnt b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  induction c with
  | zero => exact Nat.le_refl _
  | succ c ih => exact Nat.le_trans (ih (Nat.le_add_right a c)) (Nat.le_add_right _ _)

section Chain5

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (pl : Bool) (d : Nat) (env : VarEnv)
  (W : Nat → Nat)

/-- **A `for` loop of signed runs**, the loop variable from `l0`, through the stage words
`stg`. -/
theorem SRel.forRange (v : String) (lo top : GExpr) (b : Circ) (m l0 : Nat)
    (hlo : lo.eval env ae = l0) (htop : top.eval env ae = l0 + m) (Lv : Nat → Nat → Prop)
    (cr cn : Nat → Nat) (B : Nat → Bool) (stg : Nat → Word) (p0 : Nat)
    (h : ∀ k < m, ∀ s : WState, s.pend = none → s.word = stg k → s.pos = p0 + relSum cn k →
      SRel (exec gs ae dim pl tape (d + 1) b ((v, l0 + k) :: env) W s) s (Lv k s.pos) (cr k)
        (B k) (stg (k + 1)) (cn k))
    (s : WState) (hs : s.pend = none) (hword : s.word = stg 0) (hpos : s.pos = p0) :
    SRel (exec gs ae dim pl tape (d + 1) (.forRange v lo top b) env W s) s
      (∀ k < m, Lv k (p0 + relSum cn k)) (relSum cr m) (xorUpTo B m) (stg m) (relSum cn m) := by
  rw [exec_forRange, hlo, htop, Nat.add_sub_cancel_left]
  exact SRel.loop Lv cr cn B stg p0 m h s hs hword hpos

/-- **A `for` loop of runs of releases**, the loop variable from `l0`, through the stage words
`stg`. -/
theorem Rel.forRange (v : String) (lo top : GExpr) (b : Circ) (m l0 : Nat)
    (hlo : lo.eval env ae = l0) (htop : top.eval env ae = l0 + m) (cnt : Nat → Nat)
    (stg : Nat → Word) (p0 : Nat)
    (h : ∀ k < m, ∀ s : WState, s.pend = none → s.word = stg k → s.pos = chainPos cnt p0 k →
      Rel tape (exec gs ae dim pl tape (d + 1) b ((v, l0 + k) :: env) W s) s (cnt k)
        (stg (k + 1)))
    (s : WState) (hs : s.pend = none) (hword : s.word = stg 0) (hpos : s.pos = p0) :
    Rel tape (exec gs ae dim pl tape (d + 1) (.forRange v lo top b) env W s) s (relSum cnt m)
      (stg m) := by
  rw [exec_forRange, hlo, htop, Nat.add_sub_cancel_left]
  exact Rel.loop tape cnt stg p0 m h s hs hword hpos

/-- **Five runs of releases one after the other**, through the stage words `stg`. -/
theorem relChain5 (c0 c1 c2 c3 c4 : Circ) (cnt : Nat → Nat) (stg : Nat → Word) (p0 : Nat)
    (h0 : ∀ s : WState, s.pend = none → s.word = stg 0 → s.pos = chainPos cnt p0 0 →
      Rel tape (exec gs ae dim pl tape (d + 1) c0 env W s) s (cnt 0) (stg 1))
    (h1 : ∀ s : WState, s.pend = none → s.word = stg 1 → s.pos = chainPos cnt p0 1 →
      Rel tape (exec gs ae dim pl tape (d + 1) c1 env W s) s (cnt 1) (stg 2))
    (h2 : ∀ s : WState, s.pend = none → s.word = stg 2 → s.pos = chainPos cnt p0 2 →
      Rel tape (exec gs ae dim pl tape (d + 1) c2 env W s) s (cnt 2) (stg 3))
    (h3 : ∀ s : WState, s.pend = none → s.word = stg 3 → s.pos = chainPos cnt p0 3 →
      Rel tape (exec gs ae dim pl tape (d + 1) c3 env W s) s (cnt 3) (stg 4))
    (h4 : ∀ s : WState, s.pend = none → s.word = stg 4 → s.pos = chainPos cnt p0 4 →
      Rel tape (exec gs ae dim pl tape (d + 1) c4 env W s) s (cnt 4) (stg 5))
    (s : WState) (hs : s.pend = none) (hword : s.word = stg 0) (hpos : s.pos = p0) :
    Rel tape (exec gs ae dim pl tape (d + 1) (.seq c0 (.seq c1 (.seq c2 (.seq c3 c4)))) env W s)
      s (cnt 0 + (cnt 1 + (cnt 2 + (cnt 3 + cnt 4)))) (stg 5) := by
  subst hpos
  rw [exec_seq]
  refine Rel.bind tape (h0 s hs hword rfl) ?_
  rw [exec_seq]
  refine Rel.bind tape (h1 _ rfl rfl rfl) ?_
  rw [exec_seq]
  refine Rel.bind tape (h2 _ rfl rfl rfl) ?_
  rw [exec_seq]
  refine Rel.bind tape (h3 _ rfl rfl rfl) ?_
  exact h4 _ rfl rfl rfl

end Chain5

/-! ## Words that differ in records only -/

/-- **A change of the records `[cb, cb + tot)` only**: off them the word is kept, and on them
the result reads the word's records only. -/
structure RecT (cb tot : Nat) (F : Word → Word) : Prop where
  off : ∀ (R : Word) (u : Nat), (u < cb ∨ cb + tot ≤ u) → F R u = R u
  on : ∀ (R R' : Word), (∀ v, cb ≤ v → v < cb + tot → R v = R' v) →
    ∀ u, cb ≤ u → u < cb + tot → F R u = F R' u

theorem RecT.id (cb tot : Nat) : RecT cb tot (fun R ↦ R) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ h u h1 h2 ↦ h u h1 h2⟩

theorem RecT.ofSeg {cb tot b m : Nat} (o : Nat → Bool) (hb : cb ≤ b) (hm : b + m ≤ cb + tot) :
    RecT cb tot (seg b m o) :=
  ⟨fun R u hu ↦ seg_out (by omega), fun R R' h u h1 h2 ↦ by
    unfold seg
    split_ifs
    · rfl
    · exact h u h1 h2⟩

theorem RecT.comp {cb tot : Nat} {F G : Word → Word} (hF : RecT cb tot F) (hG : RecT cb tot G) :
    RecT cb tot (fun R ↦ F (G R)) :=
  ⟨fun R u hu ↦ (hF.off (G R) u hu).trans (hG.off R u hu), fun R R' h u h1 h2 ↦
    hF.on (G R) (G R') (fun v hv1 hv2 ↦ hG.on R R' h v hv1 hv2) u h1 h2⟩

theorem RecT.mono {cb tot cb' tot' : Nat} {F : Word → Word} (h : RecT cb' tot' F) (h1 : cb ≤ cb')
    (h2 : cb' + tot' ≤ cb + tot) : RecT cb tot F :=
  ⟨fun R u hu ↦ h.off R u (by omega), fun R R' hR u hu1 hu2 ↦ by
    by_cases hin : cb' ≤ u ∧ u < cb' + tot'
    · exact h.on R R' (fun v hv1 hv2 ↦ hR v (by omega) (by omega)) u hin.1 hin.2
    · rw [h.off R u (by omega), h.off R' u (by omega)]
      exact hR u hu1 hu2⟩

/-- A change of records passes a register written off the records. -/
theorem RecT.comm {cb tot b n : Nat} {F : Word → Word} (hF : RecT cb tot F) (a : Nat → Bool)
    (R : Word) (hd : b + n ≤ cb ∨ cb + tot ≤ b) : F (seg b n a R) = seg b n a (F R) := by
  funext u
  by_cases hin : cb ≤ u ∧ u < cb + tot
  · rw [seg_out (by omega)]
    exact hF.on _ _ (fun v hv1 hv2 ↦ seg_out (by omega)) u hin.1 hin.2
  · rw [hF.off _ u (by omega)]
    unfold seg
    split_ifs
    · rfl
    · exact (hF.off R u (by omega)).symm

#verify_clean relLive_add
#verify_clean relChain5
#verify_clean RecT.comm
#verify_clean SRel.bind
#verify_clean SRel.loop
#verify_clean SRel.forRange
#verify_clean Rel.srel
#verify_clean seg_relOut_append
#verify_clean Rel.bind

end FormalRV.Audit.IonQ.Compilation.Run
