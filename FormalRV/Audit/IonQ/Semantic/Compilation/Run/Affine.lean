import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModParts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdParts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.PhaseFix

/-!
# The point addition on words: the clearings between its parts

`iqAffineAdd` is a chain of parts (`Run/ModParts`, `Run/GcdParts`, the lookups) on shared
carries and consecutive slots of records, cut by five `iqXClear` statements that clear the
lookups' output registers.  A clearing leaves a sign and writes its records far, in the block
after the parts' slots, so it is no part: it is a step on the word tracked between parts
(`Parts.Trk`).

* `clrX`: the data after a register is cleared; `clearWord_reg`, `clearWord_rec`,
  `clearSign_congr`: the clearing's word and sign on its own wires;
* `Trk.clear`: the tracked word after a clearing; `xClear_trk`: the clearing's run on a tracked
  word, its sign read from the data;
* `AStep`, `stepsCirc`: a chain of steps (a part on its slot, or a clearing into the far records)
  and its program; `stepsL`, `stepsR`, `stepsN`, `stepsB`, `stepsT`, `stepsP`, `stepsW`: its
  description, the clearings' signs on the data, the data, the parts' conditions and the word;
  `ClearStep`, `StepsOk`: what each step runs as; `steps_run`: the run of the chain, then any
  run, by induction on the steps; `steps_trk`: the word after it, tracked, its far records
  after the clearings clear; `steps_keep`, `steps_far`: the far records before the block kept,
  those of the block the clearings' outcomes (`stepsO`); `steps_run_trk`: the run with the
  continuation needed only from that word;
* `stepsHold`, `stepsPar`, `steps_sign`: when each cleared register holds a control AND an entry,
  the clearings' signs are the parities of their records against the entries.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## A register cleared -/

/-- The data after the register of `n` wires from `base` is cleared. -/
def clrX (base n : Nat) (R : Word) : Word := seg base n (fun _ ↦ false) R

/-- A cleared wire of the register is clear. -/
theorem clearWord_reg {base cb : Nat} (o : Nat → Bool) (f : Word) :
    ∀ m i, i < m → base + m ≤ cb → clearWord (fun u ↦ u) base cb o f m (base + i) = false
  | 0, i, h, _ => absurd h (Nat.not_lt_zero i)
  | m + 1, i, h, hb => by
      show update (update (clearWord (fun u ↦ u) base cb o f m) (base + m) false) (cb + m) (o m)
        (base + i) = false
      rw [update_neq _ _ _ _ (by omega)]
      by_cases hi : i = m
      · subst hi
        rw [update_eq]
      · rw [update_neq _ _ _ _ (by omega)]
        exact clearWord_reg o f m i (by omega) (by omega)

/-- The clearing's record `j` is its outcome `j`. -/
theorem clearWord_rec {base cb : Nat} (o : Nat → Bool) (f : Word) :
    ∀ m j, j < m → base + m ≤ cb → clearWord (fun u ↦ u) base cb o f m (cb + j) = o j
  | 0, j, h, _ => absurd h (Nat.not_lt_zero j)
  | m + 1, j, h, hb => by
      show update (update (clearWord (fun u ↦ u) base cb o f m) (base + m) false) (cb + m) (o m)
        (cb + j) = o j
      by_cases hj : j = m
      · subst hj
        rw [update_eq]
      · rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
        exact clearWord_rec o f m j (by omega) (by omega)

/-- The clearing's sign reads the register alone. -/
theorem clearSign_congr {V : Nat → Nat} {base : Nat} {o : Nat → Bool} {f g : Word} :
    ∀ n, (∀ m < n, f (V (base + m)) = g (V (base + m))) →
      clearSign V base o f n = clearSign V base o g n
  | 0, _ => rfl
  | n + 1, h => by
      rw [clearSign, clearSign, clearSign_congr n (fun m hm ↦ h m (by omega)),
        h n (Nat.lt_succ_self n)]

/-- **The tracked word after a clearing**: the register cleared in the data, its records
written far from the parts' slots. -/
theorem Trk.clear {cB cw cb tot lo hi : Nat} {R T : Word} (hT : Trk cB cw cb tot lo hi R T)
    {base n cbX : Nat} (o : Nat → Bool) (hreg : base + n ≤ cb) (hcar : Disj base n cB cw)
    (hX0 : cb ≤ cbX) (hX1 : hi ≤ cbX) (hX2 : cbX + n ≤ cb + tot) :
    Trk cB cw cb tot lo hi (clearWord (fun u ↦ u) base cbX o R n) (clrX base n T) := by
  have hle := hT.le
  have hdis := hT.dis
  unfold Disj at hcar hdis
  refine ⟨hT.le, hT.hi_le, hT.dis, fun v hv ↦ ?_, fun i hi' ↦ ?_, fun u hu1 hu2 ↦ ?_⟩
  · by_cases hin : base ≤ v ∧ v < base + n
    · have := clearWord_reg (base := base) (cb := cbX) o R n (v - base) (by omega) (by omega)
      rw [show base + (v - base) = v by omega] at this
      rw [this, clrX, seg_in hin.1 hin.2]
    · rw [clearWord_off (fun u ↦ u) base cbX o R n v (fun i hi' ↦ by show v ≠ base + i; omega)
        (fun j hj ↦ by omega), clrX, seg_out (by omega)]
      exact hT.eq v hv
  · rw [clearWord_off (fun u ↦ u) base cbX o R n _ (fun k hk ↦ by show cB + i ≠ base + k; omega)
      (fun j hj ↦ by omega)]
    exact hT.car i hi'
  · rw [clearWord_off (fun u ↦ u) base cbX o R n u (fun i hi' ↦ by show u ≠ base + i; omega)
      (fun j hj ↦ by omega)]
    exact hT.clr u hu1 hu2

/-- **A clearing on a tracked word**: the register of `n` wires from `base`, below the records
and apart from the carries, measured in the `X` basis into the far records from `cbX`.  Its
sign is the outcomes' inner product with the register as the data holds it. -/
theorem xClear_trk (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n base cbX : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, base, cbX])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) {cB cw cb tot lo hi : Nat}
    (hreg : base + n ≤ cb) (hX0 : cb ≤ cbX) (hX2 : cbX + n ≤ cb + tot) (hdim : cb + tot ≤ dim)
    (t : WState) (ht : t.pend = none) (T : Word) (hT : Trk cB cw cb tot lo hi t.word T)
    (hfar : ∀ j < n, t.word (cbX + j) = false) :
    (exec iqGadgets ae dim true tape (d + 2) (.call "iqXClear" args (.gen x)) env W t).Is t
      (∀ i < n, tape (t.pos + 2 * i + 1) = tape (t.pos + 2 * i))
      ((Real.sqrt 2 / 2 : ℂ) ^ n *
        sgn (clearSign (fun u ↦ u) base (fun i ↦ tape (t.pos + 2 * i)) T n))
      (clearWord (fun u ↦ u) base cbX (fun i ↦ tape (t.pos + 2 * i)) t.word n) (2 * n) := by
  have hle := hT.le
  have hhl := hT.hi_le
  refine (xClear_run ae dim tape d env W args x n base cbX hargs (fun u ↦ u)
    (funext fun w ↦ (hW w).symm) (fun i hi' ↦ by show base + i < dim; omega) (by omega)
    (fun i j hi' hj e ↦ by have : base + i = base + j := e; omega)
    (fun i j hi' hj ↦ by show base + i ≠ cbX + j; omega) t ht hfar).congr Iff.rfl
    (fun _ ↦ ?_) (fun _ ↦ rfl) rfl
  rw [clearSign_congr n (fun m hm ↦ hT.eq _ (Or.inl (by show base + m < cb; omega)))]

/-! ## A chain of parts and clearings -/

/-- **A step of a chain**: a part on its slot of records, or the clearing of the register of
`n` wires from `base` into the far records. -/
inductive AStep
  | part (c : Circ) (A : Part)
  | clear (c : Circ) (base n : Nat)

/-- The statement of a step. -/
def AStep.circ : AStep → Circ
  | .part c _ => c
  | .clear c _ _ => c

/-- The program of the steps, then `rest`. -/
def stepsCirc : List AStep → Circ → Circ
  | [], r => r
  | s :: ss, r => .seq s.circ (stepsCirc ss r)

/-- The tapes on which the steps are live, from the tape position `p` and the record wire
`lo`. -/
def stepsL : List AStep → Nat → Nat → Prop
  | [], _, _ => True
  | .part _ A :: ss, p, lo => (A.G p lo).L ∧ stepsL ss (p + (A.G p lo).n) (lo + A.w)
  | .clear _ _ n :: ss, p, lo =>
      (∀ i < n, tape (p + 2 * i + 1) = tape (p + 2 * i)) ∧ stepsL ss (p + 2 * n) lo

/-- The releases of the steps. -/
def stepsR : List AStep → Nat → Nat → Nat
  | [], _, _ => 0
  | .part _ A :: ss, p, lo => (A.G p lo).r + stepsR ss (p + (A.G p lo).n) (lo + A.w)
  | .clear _ _ n :: ss, p, lo => n + stepsR ss (p + 2 * n) lo

/-- The tape positions the steps read. -/
def stepsN : List AStep → Nat → Nat → Nat
  | [], _, _ => 0
  | .part _ A :: ss, p, lo => (A.G p lo).n + stepsN ss (p + (A.G p lo).n) (lo + A.w)
  | .clear _ _ n :: ss, p, lo => 2 * n + stepsN ss (p + 2 * n) lo

/-- The data after the steps. -/
def stepsT : List AStep → Word → Word
  | [], T => T
  | .part _ A :: ss, T => stepsT ss (A.X T)
  | .clear _ base n :: ss, T => stepsT ss (clrX base n T)

/-- The parts' conditions for no sign, on the data before each. -/
def stepsP : List AStep → Word → Prop
  | [], _ => True
  | .part _ A :: ss, T => A.P T ∧ stepsP ss (A.X T)
  | .clear _ base n :: ss, T => stepsP ss (clrX base n T)

/-- The signs of the clearings: the outcomes' inner products with the cleared registers. -/
def stepsB : List AStep → Nat → Nat → Word → Bool
  | [], _, _, _ => false
  | .part _ A :: ss, p, lo, T => stepsB ss (p + (A.G p lo).n) (lo + A.w) (A.X T)
  | .clear _ base n :: ss, p, lo, T =>
      xor (clearSign (fun u ↦ u) base (fun i ↦ tape (p + 2 * i)) T n)
        (stepsB ss (p + 2 * n) lo (clrX base n T))

/-- The word after the steps, the clearings' records from `cx`. -/
def stepsW : List AStep → Nat → Nat → Nat → Word → Word
  | [], _, _, _, R => R
  | .part _ A :: ss, p, lo, cx, R =>
      stepsW ss (p + (A.G p lo).n) (lo + A.w) cx (A.X ((A.G p lo).F R))
  | .clear _ base n :: ss, p, lo, cx, R =>
      stepsW ss (p + 2 * n) lo (cx + n)
        (clearWord (fun u ↦ u) base cx (fun i ↦ tape (p + 2 * i)) R n)

/-- The record wire after the steps. -/
def stepsLo : List AStep → Nat → Nat
  | [], lo => lo
  | .part _ A :: ss, lo => stepsLo ss (lo + A.w)
  | .clear _ _ _ :: ss, lo => stepsLo ss lo

/-- The far record wire after the steps. -/
def stepsCx : List AStep → Nat → Nat
  | [], cx => cx
  | .part _ _ :: ss, cx => stepsCx ss cx
  | .clear _ _ n :: ss, cx => stepsCx ss (cx + n)

/-- The clearings' outcomes in the far records: record `u` of the block from `cx`. -/
def stepsO : List AStep → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => false
  | .part _ A :: ss, p, lo, cx, u => stepsO ss (p + (A.G p lo).n) (lo + A.w) cx u
  | .clear _ _ n :: ss, p, lo, cx, u =>
      if u < cx + n then tape (p + 2 * (u - cx)) else stepsO ss (p + 2 * n) lo (cx + n) u

/-- Each cleared register holds `c` AND the entry `ent cx` of its far block `cx`, on the data
before the clearing. -/
def stepsHold (c : Bool) (ent : Nat → Nat) : List AStep → Nat → Word → Prop
  | [], _, _ => True
  | .part _ A :: ss, cx, T => stepsHold c ent ss cx (A.X T)
  | .clear _ base n :: ss, cx, T =>
      (∀ m < n, T (base + m) = (c && (ent cx).testBit m)) ∧
        stepsHold c ent ss (cx + n) (clrX base n T)

/-- The parities of the far records of `R` against the entries, each AND `c`. -/
def stepsPar (R : Word) (c : Bool) (ent : Nat → Nat) : List AStep → Nat → Bool
  | [], _ => false
  | .part _ _ :: ss, cx => stepsPar R c ent ss cx
  | .clear _ _ n :: ss, cx => xor (c && recPar R cx (ent cx) n) (stepsPar R c ent ss (cx + n))

/-- The far block grows with the clearings. -/
theorem stepsCx_le : ∀ (ss : List AStep) (cx : Nat), cx ≤ stepsCx ss cx
  | [], _ => Nat.le_refl _
  | .part _ _ :: ss, cx => stepsCx_le ss cx
  | .clear _ _ n :: ss, cx => Nat.le_trans (Nat.le_add_right cx n) (stepsCx_le ss (cx + n))

/-- **The clearings' signs are parities of their records**: when each cleared register holds
`c` AND an entry, and the far records of `R` are the clearings' outcomes. -/
theorem steps_sign {R : Word} {c : Bool} {ent : Nat → Nat} :
    ∀ (ss : List AStep) (p lo cx : Nat) (T : Word), stepsHold c ent ss cx T →
      (∀ u, cx ≤ u → u < stepsCx ss cx → R u = stepsO tape ss p lo cx u) →
      stepsB tape ss p lo T = stepsPar R c ent ss cx
  | [], _, _, _, _, _, _ => rfl
  | .part _ A :: ss, p, lo, cx, T, hh, hR =>
      steps_sign ss (p + (A.G p lo).n) (lo + A.w) cx (A.X T) hh hR
  | .clear s base n :: ss, p, lo, cx, T, ⟨hm, hh⟩, hR => by
      have hcx : cx + n ≤ stepsCx (.clear s base n :: ss) cx := stepsCx_le ss (cx + n)
      show xor (clearSign (fun u ↦ u) base (fun i ↦ tape (p + 2 * i)) T n)
          (stepsB tape ss (p + 2 * n) lo (clrX base n T)) =
        xor (c && recPar R cx (ent cx) n) (stepsPar R c ent ss (cx + n))
      have ho : ∀ m < n, (fun i ↦ tape (p + 2 * i)) m = R (cx + m) := fun m hm' ↦ by
        rw [hR (cx + m) (by omega) (by omega)]
        simp only [stepsO, if_pos (show cx + m < cx + n by omega), show cx + m - cx = m by omega]
      have hR' : ∀ u, cx + n ≤ u → u < stepsCx ss (cx + n) →
          R u = stepsO tape ss (p + 2 * n) lo (cx + n) u := fun u h1 h2 ↦ by
        rw [hR u (by omega) h2]
        simp only [stepsO, if_neg (show ¬ u < cx + n by omega)]
      rw [clearSign_recPar (V := fun u ↦ u) n hm ho, steps_sign ss (p + 2 * n) lo (cx + n) _ hh hR']

section Steps

variable (gs : GadgetEnv) (d : Nat) (E : VarEnv)

/-- **A clearing on tracked words**, in a gadget with carries `[cB, cB + cw)` and records
`[cb, cb + tot)`: its run from every tracked word whose far records from `cx` are clear. -/
def ClearStep (e : WState → WRun) (cB cw cb tot hi base n cx : Nat) : Prop :=
  ∀ (lo : Nat) (t : WState) (T : Word), t.pend = none → Trk cB cw cb tot lo hi t.word T →
    (∀ j < n, t.word (cx + j) = false) →
    (e t).Is t (∀ i < n, tape (t.pos + 2 * i + 1) = tape (t.pos + 2 * i))
      ((Real.sqrt 2 / 2 : ℂ) ^ n *
        sgn (clearSign (fun u ↦ u) base (fun i ↦ tape (t.pos + 2 * i)) T n))
      (clearWord (fun u ↦ u) base cx (fun i ↦ tape (t.pos + 2 * i)) t.word n) (2 * n)

/-- **Each step runs**: each part from its record wire, each clearing into its far records,
apart from the carries and below the far block. -/
def StepsOk (cB cw cb tot hi : Nat) : List AStep → Nat → Nat → Prop
  | [], _, _ => True
  | .part c A :: ss, lo, cx =>
      Runs cB cw cb tot lo (exec gs ae dim true tape (d + 1) c E (fun w ↦ w)) A ∧
        lo + A.w ≤ hi ∧ StepsOk cB cw cb tot hi ss (lo + A.w) cx
  | .clear c base n :: ss, lo, cx =>
      ClearStep tape (exec gs ae dim true tape (d + 1) c E (fun w ↦ w)) cB cw cb tot hi base n
          cx ∧ base + n ≤ cb ∧ Disj base n cB cw ∧ cx + n ≤ cb + tot ∧
        StepsOk cB cw cb tot hi ss lo (cx + n)

set_option maxHeartbeats 1000000 in
/-- **The run of a chain of steps**, then `rest`: from a tracked word whose far records are
clear and whose data meets the parts' conditions, the steps' description with the clearings'
signs, the word `stepsW`, then the run of `rest` from it. -/
theorem steps_run {cB cw cb tot hi : Nat} {rest : Circ} {L : Prop} {c : ℂ} {f : Word} {n : Nat}
    (hcb : cb ≤ hi) : ∀ (ss : List AStep) (p lo cx : Nat) (st : WState) (T : Word),
      StepsOk ae dim tape gs d E cB cw cb tot hi ss lo cx → st.pend = none → st.pos = p →
      Trk cB cw cb tot lo hi st.word T → hi ≤ cx →
      (∀ u, cx ≤ u → u < cb + tot → st.word u = false) → stepsP ss T →
      (∀ c0 : ℂ, (exec gs ae dim true tape (d + 1) rest E (fun w ↦ w)
          ⟨c0, stepsW tape ss p lo cx st.word, none, p + stepsN ss p lo⟩).Is
        ⟨c0, stepsW tape ss p lo cx st.word, none, p + stepsN ss p lo⟩ L c f n) →
      (exec gs ae dim true tape (d + 1) (stepsCirc ss rest) E (fun w ↦ w) st).Is st
        (stepsL tape ss p lo ∧ L)
        ((Real.sqrt 2 / 2 : ℂ) ^ stepsR ss p lo * sgn (stepsB tape ss p lo T) * c) f
        (stepsN ss p lo + n)
  | [], p, lo, cx, st, T, _, hs, hp, _, _, _, _, hk => by
      obtain ⟨c0, w, pe, pos⟩ := st
      cases hs
      simp only at hp
      subst hp
      have := hk c0
      simp only [stepsW, stepsN, Nat.add_zero] at this
      refine this.congr ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩ (fun _ ↦ ?_) (fun _ ↦ rfl) ?_
      · simp [stepsR, stepsB]
      · simp [stepsN]
  | .part s A :: ss, p, lo, cx, st, T, ⟨hA, hw, hok⟩, hs, hp, hT, hx, hfar, ⟨hP, hPs⟩, hk => by
      show (exec gs ae dim true tape (d + 1) (.seq s (stepsCirc ss rest)) E (fun w ↦ w) st).Is
        _ _ _ _ _
      rw [exec_seq]
      subst hp
      have ih := steps_run hcb ss (st.pos + (A.G st.pos lo).n) (lo + A.w) cx
        ⟨st.coef * (Real.sqrt 2 / 2 : ℂ) ^ (A.G st.pos lo).r, A.X ((A.G st.pos lo).F st.word),
          none, st.pos + (A.G st.pos lo).n⟩ (A.X T) hok rfl rfl (hA.trkAfter st.pos hT hw) hx
        (fun u h1 h2 ↦ (hA.keepFar st.pos st.word (by have := hT.le; omega) h2
          (Or.inr (by omega))).trans (hfar u h1 h2)) hPs
        (fun c0 ↦ by
          have := hk c0
          simp only [stepsW, stepsN] at this
          rw [Nat.add_assoc]
          exact this)
      refine (hA.bindAt st T hi hs hT hw hP ih).congr ?_ (fun _ ↦ ?_) (fun _ ↦ rfl) ?_
      · simp only [stepsL]
        exact and_assoc.symm
      · simp only [stepsR, stepsB, pow_add]
        ring
      · simp only [stepsN]
        omega
  | .clear s base m :: ss, p, lo, cx, st, T, ⟨hC, hreg, hcar, hx2, hok⟩, hs, hp, hT, hx, hfar,
      hP, hk => by
      show (exec gs ae dim true tape (d + 1) (.seq s (stepsCirc ss rest)) E (fun w ↦ w) st).Is
        _ _ _ _ _
      rw [exec_seq]
      subst hp
      have hle := hT.le
      have ih := steps_run hcb ss (st.pos + 2 * m) lo (cx + m)
        ⟨st.coef * ((Real.sqrt 2 / 2 : ℂ) ^ m *
            sgn (clearSign (fun u ↦ u) base (fun i ↦ tape (st.pos + 2 * i)) T m)),
          clearWord (fun u ↦ u) base cx (fun i ↦ tape (st.pos + 2 * i)) st.word m, none,
          st.pos + 2 * m⟩ (clrX base m T) hok rfl rfl
        (hT.clear _ hreg hcar (by omega) hx hx2) (by omega)
        (fun u h1 h2 ↦ by
          show clearWord (fun u ↦ u) base cx _ st.word m u = false
          rw [clearWord_off (fun u ↦ u) base cx _ st.word m u
            (fun i hi' ↦ by show u ≠ base + i; omega) (fun j hj ↦ by omega)]
          exact hfar u (by omega) h2) hP
        (fun c0 ↦ by
          have := hk c0
          simp only [stepsW, stepsN] at this
          rw [Nat.add_assoc]
          exact this)
      refine (WRun.Is.bind (hC lo st T hs hT fun j hj ↦ hfar _ (by omega) (by omega))
        (fun _ ↦ ih)).congr ?_ (fun _ ↦ ?_) (fun _ ↦ rfl) ?_
      · simp only [stepsL]
        exact and_assoc.symm
      · simp only [stepsR, stepsB, pow_add, ← sgn_mul]
        ring
      · simp only [stepsN]
        omega

/-- **The word after a chain of steps** is tracked from the record wire after the parts, its data
the chain's, and its far records after the clearings' are clear. -/
theorem steps_trk {cB cw cb tot hi : Nat} (hcb : cb ≤ hi) :
    ∀ (ss : List AStep) (p lo cx : Nat) (R T : Word),
      StepsOk ae dim tape gs d E cB cw cb tot hi ss lo cx → Trk cB cw cb tot lo hi R T →
      hi ≤ cx → (∀ u, cx ≤ u → u < cb + tot → R u = false) →
      Trk cB cw cb tot (stepsLo ss lo) hi (stepsW tape ss p lo cx R) (stepsT ss T) ∧
        ∀ u, stepsCx ss cx ≤ u → u < cb + tot → stepsW tape ss p lo cx R u = false
  | [], _, _, _, _, _, _, hT, _, hfar => ⟨hT, hfar⟩
  | .part _ A :: ss, p, lo, cx, R, T, ⟨hA, hw, hok⟩, hT, hx, hfar =>
      steps_trk hcb ss (p + (A.G p lo).n) (lo + A.w) cx _ _ hok (hA.trkAfter p hT hw) hx
        fun u h1 h2 ↦ (hA.keepFar p R (by have := hT.le; omega) h2 (Or.inr (by omega))).trans
          (hfar u h1 h2)
  | .clear _ base m :: ss, p, lo, cx, R, T, ⟨_, hreg, hcar, hx2, hok⟩, hT, hx, hfar =>
      steps_trk hcb ss (p + 2 * m) lo (cx + m) _ _ hok (hT.clear _ hreg hcar (by omega) hx hx2)
        (by omega) fun u h1 h2 ↦ by
          rw [clearWord_off (fun u ↦ u) base cx _ R m u
            (fun i hi' ↦ by show u ≠ base + i; have := hT.le; omega) (fun j hj ↦ by omega)]
          exact hfar u (by omega) h2

/-- **The steps keep the far records before their block**, those after the parts' slots. -/
theorem steps_keep {cB cw cb tot hi : Nat} (hcb : cb ≤ hi) :
    ∀ (ss : List AStep) (p lo cx : Nat) (R T : Word),
      StepsOk ae dim tape gs d E cB cw cb tot hi ss lo cx → Trk cB cw cb tot lo hi R T →
      ∀ u, hi ≤ u → u < cx → u < cb + tot → stepsW tape ss p lo cx R u = R u
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .part _ A :: ss, p, lo, cx, R, T, ⟨hA, hw, hok⟩, hT, u, h1, h2, h3 => by
      have hle := hT.le
      exact (steps_keep hcb ss (p + (A.G p lo).n) (lo + A.w) cx _ _ hok (hA.trkAfter p hT hw) u
        h1 h2 h3).trans (hA.keepFar p R (by omega) h3 (Or.inr (by omega)))
  | .clear _ base m :: ss, p, lo, cx, R, T, ⟨_, hreg, hcar, hx2, hok⟩, hT, u, h1, h2, h3 => by
      have hle := hT.le
      have hhi := hT.hi_le
      refine (steps_keep hcb ss (p + 2 * m) lo (cx + m) _ _ hok
        (hT.clear _ hreg hcar (by omega) (by omega) hx2) u h1 (by omega) h3).trans ?_
      exact clearWord_off (fun u ↦ u) base cx _ R m u (fun i _ ↦ by show u ≠ base + i; omega)
        (fun j _ ↦ by omega)

/-- **The far records after the steps are the clearings' outcomes.** -/
theorem steps_far {cB cw cb tot hi : Nat} (hcb : cb ≤ hi) :
    ∀ (ss : List AStep) (p lo cx : Nat) (R T : Word),
      StepsOk ae dim tape gs d E cB cw cb tot hi ss lo cx → Trk cB cw cb tot lo hi R T →
      hi ≤ cx → ∀ u, cx ≤ u → u < stepsCx ss cx →
        stepsW tape ss p lo cx R u = stepsO tape ss p lo cx u
  | [], _, _, _, _, _, _, _, _, _, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | .part _ A :: ss, p, lo, cx, R, T, ⟨hA, hw, hok⟩, hT, hx, u, h1, h2 =>
      steps_far hcb ss (p + (A.G p lo).n) (lo + A.w) cx _ _ hok (hA.trkAfter p hT hw) hx u h1 h2
  | .clear s base m :: ss, p, lo, cx, R, T, ⟨_, hreg, hcar, hx2, hok⟩, hT, hx, u, h1, h2 => by
      have hle := hT.le
      have hT' := hT.clear (fun i ↦ tape (p + 2 * i)) hreg hcar (by omega) hx hx2
      show stepsW tape ss (p + 2 * m) lo (cx + m) _ u =
        if u < cx + m then tape (p + 2 * (u - cx)) else stepsO tape ss (p + 2 * m) lo (cx + m) u
      by_cases hu : u < cx + m
      · rw [if_pos hu, steps_keep ae dim tape gs d E hcb ss (p + 2 * m) lo (cx + m) _ _ hok hT' u
          (by omega) hu
          (by omega), show u = cx + (u - cx) by omega,
          clearWord_rec _ R m (u - cx) (by omega) (by omega)]
        simp only [show cx + (u - cx) - cx = u - cx by omega]
      · rw [if_neg hu]
        exact steps_far hcb ss (p + 2 * m) lo (cx + m) _ _ hok hT' (by omega) u (by omega) h2

/-- **The run of a chain of steps, then `rest`, from the word it leaves**: `steps_run` with the
run of `rest` needed only from a word tracked as `steps_trk` says, whose far records are the
clearings' outcomes (`steps_far`). -/
theorem steps_run_trk {cB cw cb tot hi : Nat} {rest : Circ} {L : Prop} {c : ℂ} {f : Word}
    {n : Nat} (hcb : cb ≤ hi) (ss : List AStep) (p lo cx : Nat) (st : WState) (T : Word)
    (hok : StepsOk ae dim tape gs d E cB cw cb tot hi ss lo cx) (hs : st.pend = none)
    (hp : st.pos = p) (hT : Trk cB cw cb tot lo hi st.word T) (hx : hi ≤ cx)
    (hfar : ∀ u, cx ≤ u → u < cb + tot → st.word u = false) (hP : stepsP ss T)
    (hk : Trk cB cw cb tot (stepsLo ss lo) hi (stepsW tape ss p lo cx st.word) (stepsT ss T) →
      (∀ u, stepsCx ss cx ≤ u → u < cb + tot → stepsW tape ss p lo cx st.word u = false) →
      (∀ u, cx ≤ u → u < stepsCx ss cx →
        stepsW tape ss p lo cx st.word u = stepsO tape ss p lo cx u) →
      ∀ c0 : ℂ, (exec gs ae dim true tape (d + 1) rest E (fun w ↦ w)
          ⟨c0, stepsW tape ss p lo cx st.word, none, p + stepsN ss p lo⟩).Is
        ⟨c0, stepsW tape ss p lo cx st.word, none, p + stepsN ss p lo⟩ L c f n) :
    (exec gs ae dim true tape (d + 1) (stepsCirc ss rest) E (fun w ↦ w) st).Is st
      (stepsL tape ss p lo ∧ L)
      ((Real.sqrt 2 / 2 : ℂ) ^ stepsR ss p lo * sgn (stepsB tape ss p lo T) * c) f
      (stepsN ss p lo + n) :=
  have h := steps_trk ae dim tape gs d E hcb ss p lo cx st.word T hok hT hx hfar
  steps_run ae dim tape gs d E hcb ss p lo cx st T hok hs hp hT hx hfar hP
    (hk h.1 h.2 (steps_far ae dim tape gs d E hcb ss p lo cx st.word T hok hT hx))

end Steps

#verify_clean clearWord_reg
#verify_clean clearWord_rec
#verify_clean Trk.clear
#verify_clean xClear_trk
#verify_clean steps_run
#verify_clean steps_trk
#verify_clean stepsCx_le
#verify_clean steps_sign
#verify_clean steps_keep
#verify_clean steps_far
#verify_clean steps_run_trk

end FormalRV.Audit.IonQ.Compilation.Run
