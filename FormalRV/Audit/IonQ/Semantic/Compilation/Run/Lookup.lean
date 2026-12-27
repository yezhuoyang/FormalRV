import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.LookupWords
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Parts

/-!
# The table lookups on words

The lookups of `IonQ.prog` are recursive on the number of address wires: `iqQrom2(d, …)` writes
the entries of the tables `Tx` and `Ty` at the address into two registers, `iqQrom1(d, …)` the
entry of `T3` into one.  A level computes the AND of the control and the top address wire into
an ancilla, runs the half of the table above under it, flips the ancilla to the AND with the
negated wire, runs the half below, restores the AND and releases the ancilla by measurement,
with a controlled `Z` under the record.  This module is their run by the reference interpreter
(`GroundExec.exec`); the words are those of `Exact/LookupWords`.

* `lookRelease_run`: the release of the ancilla, one release that leaves no sign;
* `lookLevel_run`: one level, the two halves any two programs that are lookups of one address
  wire less;
* `lookLeaf2_run`, `lookLeaf1_run`: no address wire, the entries' bits by `CX` from the control;
* `LookLay`: the layout of a lookup (`Admission.preQrom`, the outputs off the address wires);
* `qrom2_run`, `qrom1_run`: the two gadgets, by induction on the number of address wires.  A
  lookup of `d` address wires is a run of `2^d − 1` releases to the word `lookWord`, the
  records the outcomes in the order of the tape.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.IonQ.Compilation.Exact
open FormalRV.Symbolic (tableOf)
open FormalRV.Audit.Shared.MeasAdder (seg seg_out regVal regVal_congr)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

local macro "ev" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

/-! ## The release of a level's ancilla -/

/-- **The ancilla released.**  The wire `anc` holds the AND of the wires `ctl` and `top`; it is
measured in the `X` basis into the record `rc`, and under the record a controlled `Z` on the
two wires repairs the sign.  One release, no sign left. -/
theorem lookRelease_run (gs : GadgetEnv) (d : Nat) (env : VarEnv) (a b t k z : GExpr)
    {ctl top anc rc : Nat} (ha : a.eval env ae = ctl) (hb : b.eval env ae = top)
    (ht : t.eval env ae = anc) (hk : k.eval env ae = rc) (hz : z.eval env ae = 0)
    (wa : ctl < dim) (wb : top < dim) (wt : anc < dim) (wk : rc < dim) (hab : ctl ≠ top)
    (hat : ctl ≠ anc) (hbt : top ≠ anc) (hak : ctl ≠ rc) (hbk : top ≠ rc) (htk : anc ≠ rc)
    (s : WState) (hs : s.pend = none) (hrec : s.word rc = false)
    (hand : s.word anc = (s.word ctl && s.word top)) :
    Rel tape (exec gs ae dim true tape (d + 1)
        (.seq (.H t) (.seq (.measure t k) (.cif k (.seq (.ctrl a (.Rz b z)) (.X t))))) env
        (fun w ↦ w) s) s 1 (update (update s.word anc false) rc (tape s.pos)) := by
  have key := exec_release gs ae dim true tape d env (fun w ↦ w) hs t k (.ctrl a (.Rz b z))
    (by show t.eval env ae < dim; rw [ht]; exact wt) (by rw [hk]; exact wk)
    (by show t.eval env ae ≠ k.eval env ae; rw [ht, hk]; exact htk)
    (by rw [hk]; exact hrec) (fun F ↦ sgn (F ctl && F top))
    (fun s' hs' ↦ by
      rw [exec_CZ gs ae dim true tape d env (fun w ↦ w) hs' a b z hz
        (by show a.eval env ae < dim; rw [ha]; exact wa)
        (by show b.eval env ae < dim; rw [hb]; exact wb)
        (by show a.eval env ae ≠ b.eval env ae; rw [ha, hb]; exact hab)]
      show WRun.st (s'.scale (sgn (s'.word (a.eval env ae) && s'.word (b.eval env ae)))) = _
      rw [ha, hb])
  unfold Rel relLive
  refine key.congr ⟨fun h j hj ↦ ?_, fun h ↦ h 0 Nat.one_pos⟩ (fun _ ↦ ?_) (fun _ ↦ ?_) rfl
  · obtain rfl : j = 0 := by omega
    exact h
  · show (Real.sqrt 2 / 2 : ℂ) * sgn (tape s.pos && s.word (t.eval env ae)) *
        (if tape s.pos = true then
          sgn (update (update s.word (t.eval env ae) true) (k.eval env ae) true ctl &&
            update (update s.word (t.eval env ae) true) (k.eval env ae) true top) else 1) = _
    rw [ht, hk, update_neq _ _ _ _ hak, update_neq _ _ _ _ hat, update_neq _ _ _ _ hbk,
      update_neq _ _ _ _ hbt, hand, pow_one, mul_assoc]
    cases s.word ctl <;> cases s.word top <;> cases tape s.pos <;> simp [sgn]
  · show update (update s.word (t.eval env ae) false) (k.eval env ae) (tape s.pos) = _
    rw [ht, hk]

/-! ## The layout of a lookup -/

/-- **The layout of a lookup** of `dd` address wires: the address, the ancillas, the two
outputs and the control are below `Q` and apart from one another, the records are from `cb`,
at or above `Q`, and inside the word. -/
structure LookLay (Q dim dd n1 n2 addrB ancB o1 o2 ctl cb : Nat) : Prop where
  ha : addrB + dd ≤ Q
  hn : ancB + dd ≤ Q
  hq1 : o1 + n1 ≤ Q
  hq2 : o2 + n2 ≤ Q
  hc : ctl < Q
  han : addrB + dd ≤ ancB ∨ ancB + dd ≤ addrB
  hca : ctl < addrB ∨ addrB + dd ≤ ctl
  hcn : ctl < ancB ∨ ancB + dd ≤ ctl
  hc1 : ctl < o1 ∨ o1 + n1 ≤ ctl
  hc2 : ctl < o2 ∨ o2 + n2 ≤ ctl
  hn1 : ancB + dd ≤ o1 ∨ o1 + n1 ≤ ancB
  hn2 : ancB + dd ≤ o2 ∨ o2 + n2 ≤ ancB
  hcb : Q ≤ cb
  h1 : addrB + dd ≤ o1 ∨ o1 + n1 ≤ addrB
  h2 : addrB + dd ≤ o2 ∨ o2 + n2 ≤ addrB
  h12 : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1
  hD : cb + (2 ^ dd - 1) ≤ dim

/-! ## One level -/

set_option maxHeartbeats 1000000 in
/-- **One level of a lookup.**  The two halves `c1` and `c2` are lookups of one address wire
less, under the ancilla: the half above the top address wire, then the half below. -/
theorem lookLevel_run (gs : GadgetEnv) (d : Nat) (env : VarEnv) (c1 c2 : Circ)
    (a b t k z : GExpr) {tx ty txH tyH : Nat → Nat}
    {e n1 n2 addrB ancB o1 o2 ctl cb Q : Nat}
    (ha' : a.eval env ae = ctl) (hb' : b.eval env ae = addrB + e)
    (ht' : t.eval env ae = ancB + e) (hk' : k.eval env ae = cb + 2 ^ (e + 1) - 2)
    (hz : z.eval env ae = 0)
    (hxH : ∀ x, txH x = tx (x + 2 ^ e)) (hyH : ∀ x, tyH x = ty (x + 2 ^ e))
    (lay : LookLay Q dim (e + 1) n1 n2 addrB ancB o1 o2 ctl cb)
    (h1 : ∀ t' : WState, t'.pend = none → QromPre e ancB cb t'.word →
      Rel tape (exec gs ae dim true tape (d + 1) c1 env (fun w ↦ w) t') t' (2 ^ e - 1)
        (lookWord txH tyH e n1 n2 addrB o1 o2 (ancB + e) cb (relOut tape t'.pos) t'.word))
    (h2 : ∀ t' : WState, t'.pend = none → QromPre e ancB (cb + 2 ^ e - 1) t'.word →
      Rel tape (exec gs ae dim true tape (d + 1) c2 env (fun w ↦ w) t') t' (2 ^ e - 1)
        (lookWord tx ty e n1 n2 addrB o1 o2 (ancB + e) (cb + 2 ^ e - 1) (relOut tape t'.pos)
          t'.word))
    (s : WState) (hs : s.pend = none) (hpre : QromPre (e + 1) ancB cb s.word) :
    Rel tape (exec gs ae dim true tape (d + 1)
        (.seq (.CCX a b t) (.seq c1 (.seq (.CX a t) (.seq c2 (.seq (.CX a t)
          (.seq (.H t) (.seq (.measure t k) (.cif k (.seq (.ctrl a (.Rz b z)) (.X t))))))))))
        env (fun w ↦ w) s) s (2 ^ (e + 1) - 1)
      (lookWord tx ty (e + 1) n1 n2 addrB o1 o2 ctl cb (relOut tape s.pos) s.word) := by
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  have hpw : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, Nat.mul_comm]
  have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have la := lay.ha
  have ln := lay.hn
  have lq1 := lay.hq1
  have lq2 := lay.hq2
  have lc := lay.hc
  have lcb := lay.hcb
  have lD := lay.hD
  have nab : ctl ≠ addrB + e := by have := lay.hca; omega
  have nat : ctl ≠ ancB + e := by have := lay.hcn; omega
  have nbt : addrB + e ≠ ancB + e := by have := lay.han; omega
  have no1 : ∀ i < e + 1, ¬ (o1 ≤ ancB + i ∧ ancB + i < o1 + n1) := fun i hi ↦ by
    have := lay.hn1
    omega
  have no2 : ∀ i < e + 1, ¬ (o2 ≤ ancB + i ∧ ancB + i < o2 + n2) := fun i hi ↦ by
    have := lay.hn2
    omega
  have hanc : ∀ i < e + 1, f (ancB + i) = false := hpre.1
  have hrecs : ∀ j < 2 ^ (e + 1) - 1, f (cb + j) = false := hpre.2
  -- the words of the level
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word,
      g1 = update f (ancB + e) (xor (f (ancB + e)) (f ctl && f (addrB + e))) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word,
      g2 = lookWord txH tyH e n1 n2 addrB o1 o2 (ancB + e) cb (relOut tape pos) g1 := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word,
      g3 = update g2 (ancB + e) (xor (g2 (ancB + e)) (g2 ctl)) := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ g4 : Word,
      g4 = lookWord tx ty e n1 n2 addrB o1 o2 (ancB + e) (cb + 2 ^ e - 1)
        (relOut tape (pos + 2 * (2 ^ e - 1))) g3 := ⟨_, rfl⟩
  obtain ⟨g5, hg5⟩ : ∃ g5 : Word,
      g5 = update g4 (ancB + e) (xor (g4 (ancB + e)) (g4 ctl)) := ⟨_, rfl⟩
  obtain ⟨k5a, k5c, k5t, kw⟩ := look_step_word hxH hyH la ln lq1 lq2 lc lay.han lay.hca
    lay.hcn lay.hc1 lay.hc2 lay.hn1 lay.hn2 lcb lay.h1 lay.h2 lay.h12 f (hanc e (by omega))
    (relOut tape pos)
    (relOut tape (pos + 2 * (2 ^ e - 1))) (tape (pos + 2 * (2 ^ e - 1) + 2 * (2 ^ e - 1)))
    g1 g2 g3 g4 g5 hg1 hg2 hg3 hg4 hg5
  have e1 : ∀ w, w ≠ ancB + e → g1 w = f w := fun w hw ↦ by rw [hg1, update_neq _ _ _ _ hw]
  have e2 : ∀ w, ¬ (cb ≤ w ∧ w < cb + (2 ^ e - 1)) → ¬ (o1 ≤ w ∧ w < o1 + n1) →
      ¬ (o2 ≤ w ∧ w < o2 + n2) → g2 w = g1 w := fun w x y z ↦ by
    rw [hg2]
    exact lookWord_frame _ _ x y z
  have e3 : ∀ w, w ≠ ancB + e → g3 w = g2 w := fun w hw ↦ by rw [hg3, update_neq _ _ _ _ hw]
  have e4 : ∀ w, ¬ (cb + 2 ^ e - 1 ≤ w ∧ w < cb + 2 ^ e - 1 + (2 ^ e - 1)) →
      ¬ (o1 ≤ w ∧ w < o1 + n1) → ¬ (o2 ≤ w ∧ w < o2 + n2) → g4 w = g3 w := fun w x y z ↦ by
    rw [hg4]
    exact lookWord_frame _ _ x y z
  have e5 : ∀ w, w ≠ ancB + e → g5 w = g4 w := fun w hw ↦ by rw [hg5, update_neq _ _ _ _ hw]
  -- what the two halves and the release ask
  have pre1 : QromPre e ancB cb g1 :=
    And.intro (fun i hi ↦ (e1 _ (by omega)).trans (hanc i (by omega)))
      (fun j hj ↦ (e1 _ (by omega)).trans (hrecs j (by omega)))
  have pre3 : QromPre e ancB (cb + 2 ^ e - 1) g3 :=
    And.intro
      (fun i hi ↦ (e3 _ (by omega)).trans
        ((e2 _ (by omega) (no1 i (by omega)) (no2 i (by omega))).trans
          ((e1 _ (by omega)).trans (hanc i (by omega)))))
      (fun j hj ↦ (e3 _ (by omega)).trans ((e2 _ (by omega) (by omega) (by omega)).trans
        ((e1 _ (by omega)).trans (by
          have := hrecs (2 ^ e - 1 + j) (by omega)
          rwa [show cb + (2 ^ e - 1 + j) = cb + 2 ^ e - 1 + j by omega] at this))))
  have rec5 : g5 (cb + 2 ^ (e + 1) - 2) = false :=
    (e5 _ (by omega)).trans ((e4 _ (by omega) (by omega) (by omega)).trans
      ((e3 _ (by omega)).trans ((e2 _ (by omega) (by omega) (by omega)).trans
        ((e1 _ (by omega)).trans (by
          have := hrecs (2 ^ (e + 1) - 2) (by omega)
          rwa [show cb + (2 ^ (e + 1) - 2) = cb + 2 ^ (e + 1) - 2 by omega] at this)))))
  -- the gates' wires
  have wa : a.eval env ae < dim := by rw [ha']; omega
  have wb : b.eval env ae < dim := by rw [hb']; omega
  have wt : t.eval env ae < dim := by rw [ht']; omega
  have wab : a.eval env ae ≠ b.eval env ae := by rw [ha', hb']; exact nab
  have wat : a.eval env ae ≠ t.eval env ae := by rw [ha', ht']; exact nat
  have wbt : b.eval env ae ≠ t.eval env ae := by rw [hb', ht']; exact nbt
  have conv1 : update f (t.eval env ae)
      (xor (f (t.eval env ae)) (f (a.eval env ae) && f (b.eval env ae))) = g1 := by
    rw [ha', hb', ht', hg1]
  have conv3 : update g2 (t.eval env ae) (xor (g2 (t.eval env ae)) (g2 (a.eval env ae))) =
      g3 := by
    rw [ha', ht', hg3]
  have conv5 : update g4 (t.eval env ae) (xor (g4 (t.eval env ae)) (g4 (a.eval env ae))) =
      g5 := by
    rw [ha', ht', hg5]
  -- the run
  refine Rel.cast tape (r := (2 ^ e - 1) + ((2 ^ e - 1) + 1))
    (f := update (update g5 (ancB + e) false) (cb + 2 ^ (e + 1) - 2)
      (tape (pos + 2 * (2 ^ e - 1) + 2 * (2 ^ e - 1)))) ?_ (by omega)
    (funext fun w ↦ (kw w).trans (congrFun (lookWord_congr (fun j hj ↦ ?_) f) w))
  swap
  · simp only [relOut]
    split_ifs with x y
    · rfl
    · congr 1
      omega
    · congr 1
      omega
  rw [exec_seq]
  refine Rel.after_word tape ((exec_CCX gs ae dim true tape d env (fun w ↦ w)
    (s := ⟨c, f, none, pos⟩) rfl a b t wa wb wt wab wat wbt).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, f, none, pos⟩ G)) conv1)) ?_
  rw [exec_seq]
  refine Rel.bind tape (Rel.word tape (h1 ⟨c, g1, none, pos⟩ rfl pre1) hg2.symm) ?_
  rw [exec_seq]
  refine Rel.after_word tape ((exec_CX gs ae dim true tape d env (fun w ↦ w)
    (s := ⟨_, g2, none, _⟩) rfl a t wa wt wat).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, g2, none, _⟩ G)) conv3)) ?_
  rw [exec_seq]
  refine Rel.bind tape (Rel.word tape (h2 ⟨_, g3, none, pos + 2 * (2 ^ e - 1)⟩ rfl pre3)
    hg4.symm) ?_
  rw [exec_seq]
  refine Rel.after_word tape ((exec_CX gs ae dim true tape d env (fun w ↦ w)
    (s := ⟨_, g4, none, _⟩) rfl a t wa wt wat).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, g4, none, _⟩ G)) conv5)) ?_
  exact lookRelease_run ae dim tape gs d env a b t k z ha' hb' ht' hk' hz (by omega)
    (by omega) (by omega) (by omega) nab nat nbt (by omega) (by omega) (by omega)
    ⟨_, g5, none, pos + 2 * (2 ^ e - 1) + 2 * (2 ^ e - 1)⟩ rfl rec5
    (show g5 (ancB + e) = (g5 ctl && g5 (addrB + e)) by rw [k5a, k5c, k5t])

/-! ## No address wire -/

/-- A `CX` under a predicate. -/
theorem iteCX_run (gs : GadgetEnv) (d : Nat) (env : VarEnv) (p : GPred) (a t : GExpr)
    {ctl tgt : Nat} (ha : a.eval env ae = ctl) (ht : t.eval env ae = tgt) (hc : ctl < dim)
    (htd : tgt < dim) (hne : ctl ≠ tgt) (s : WState) (hs : s.pend = none) :
    exec gs ae dim true tape (d + 1) (.ite p (.CX a t) .skip) env (fun w ↦ w) s =
      .st (s.setWord (if p.eval env ae = true then
        update s.word tgt (xor (s.word tgt) (s.word ctl)) else s.word)) := by
  rw [exec_ite]
  split_ifs with h
  · rw [exec_CX gs ae dim true tape d env (fun w ↦ w) hs a t
      (by show a.eval env ae < dim; rw [ha]; exact hc)
      (by show t.eval env ae < dim; rw [ht]; exact htd)
      (by show a.eval env ae ≠ t.eval env ae; rw [ha, ht]; exact hne)]
    show WRun.st (s.setWord (update s.word (t.eval env ae)
      (xor (s.word (t.eval env ae)) (s.word (a.eval env ae))))) = _
    rw [ha, ht]
  · rfl

/-- **The lookup of no address wire, two tables**: bit by bit, a `CX` from the control into
each output under the bit of its entry. -/
theorem lookLeaf2_run (gs : GadgetEnv) (d : Nat) (env : VarEnv) (v : String)
    (lo top a : GExpr) (p1 p2 : GPred) (t1 t2 : GExpr) {n o1 o2 ctl tx ty : Nat}
    (hlo : lo.eval env ae = 0) (htop : top.eval env ae = n)
    (ha : ∀ k, a.eval ((v, k) :: env) ae = ctl)
    (ht1 : ∀ k, t1.eval ((v, k) :: env) ae = o1 + k)
    (ht2 : ∀ k, t2.eval ((v, k) :: env) ae = o2 + k)
    (hp1 : ∀ k, p1.eval ((v, k) :: env) ae = tx.testBit k)
    (hp2 : ∀ k, p2.eval ((v, k) :: env) ae = ty.testBit k)
    (hc : ctl < dim) (hq1 : o1 + n ≤ dim) (hq2 : o2 + n ≤ dim)
    (hc1 : ctl < o1 ∨ o1 + n ≤ ctl) (hc2 : ctl < o2 ∨ o2 + n ≤ ctl)
    (h12 : o1 + n ≤ o2 ∨ o2 + n ≤ o1) (s : WState) (hs : s.pend = none) :
    exec gs ae dim true tape (d + 1)
        (.forRange v lo top (.seq (.ite p1 (.CX a t1) .skip) (.ite p2 (.CX a t2) .skip))) env
        (fun w ↦ w) s =
      .st (s.setWord (xorWord (s.word ctl) o1 o2 n n tx ty s.word)) := by
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  refine forRange_word gs ae dim true tape d env (fun w ↦ w) ⟨c, f, none, pos⟩ v lo top _ n 0
    hlo (by rw [htop, Nat.zero_add]) (fun k ↦ xorWord (f ctl) o1 o2 k k tx ty f)
    (fun k hk s' hs' hw' ↦ ?_) rfl (xorWord_zero _ _ _ _ _ _).symm
  obtain ⟨c', f', p', pos'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  rw [Nat.zero_add, exec_seq,
    iteCX_run ae dim tape gs d _ p1 a t1 (ha k) (ht1 k) hc (by omega) (by omega) _ rfl,
    WRun.bind_st,
    iteCX_run ae dim tape gs d _ p2 a t2 (ha k) (ht2 k) hc (by omega) (by omega) _ rfl,
    hp1 k, hp2 k]
  have b1 := xorWord_bit1 (tx := tx) (ty := ty) (m1 := k) (m2 := k) (ctl := ctl) (o1 := o1)
    (o2 := o2) f (by omega) (by omega) (by omega)
  have b2 := xorWord_bit2 (tx := tx) (ty := ty) (m1 := k + 1) (m2 := k) (ctl := ctl)
    (o1 := o1) (o2 := o2) f (by omega) (by omega) (by omega)
  simp only [WState.setWord]
  rw [b1, b2]

/-- **The lookup of no address wire, one table.** -/
theorem lookLeaf1_run (gs : GadgetEnv) (d : Nat) (env : VarEnv) (v : String)
    (lo top a : GExpr) (p1 : GPred) (t1 : GExpr) {n o1 ctl tx : Nat}
    (hlo : lo.eval env ae = 0) (htop : top.eval env ae = n)
    (ha : ∀ k, a.eval ((v, k) :: env) ae = ctl)
    (ht1 : ∀ k, t1.eval ((v, k) :: env) ae = o1 + k)
    (hp1 : ∀ k, p1.eval ((v, k) :: env) ae = tx.testBit k)
    (hc : ctl < dim) (hq1 : o1 + n ≤ dim) (hc1 : ctl < o1 ∨ o1 + n ≤ ctl) (s : WState)
    (hs : s.pend = none) :
    exec gs ae dim true tape (d + 1) (.forRange v lo top (.ite p1 (.CX a t1) .skip)) env
        (fun w ↦ w) s =
      .st (s.setWord (xorWord (s.word ctl) o1 0 n 0 tx 0 s.word)) := by
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  refine forRange_word gs ae dim true tape d env (fun w ↦ w) ⟨c, f, none, pos⟩ v lo top _ n 0
    hlo (by rw [htop, Nat.zero_add]) (fun k ↦ xorWord (f ctl) o1 0 k 0 tx 0 f)
    (fun k hk s' hs' hw' ↦ ?_) rfl (xorWord_zero _ _ _ _ _ _).symm
  obtain ⟨c', f', p', pos'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  rw [Nat.zero_add,
    iteCX_run ae dim tape gs d _ p1 a t1 (ha k) (ht1 k) hc (by omega) (by omega) _ rfl, hp1 k]
  have b1 := xorWord_bit1 (tx := tx) (ty := 0) (m1 := k) (m2 := 0) (ctl := ctl) (o1 := o1)
    (o2 := 0) f (by omega) (by omega) (by omega)
  simp only [WState.setWord]
  rw [b1]

/-! ## The two gadgets -/

/-- The layout of a level's half: one address wire less, the level's ancilla the control. -/
theorem LookLay.half {Q dim e n1 n2 addrB ancB o1 o2 ctl cb : Nat}
    (h : LookLay Q dim (e + 1) n1 n2 addrB ancB o1 o2 ctl cb) (cb' : Nat) (h1 : cb ≤ cb')
    (h2 : cb' + (2 ^ e - 1) ≤ cb + (2 ^ (e + 1) - 1)) :
    LookLay Q dim e n1 n2 addrB ancB o1 o2 (ancB + e) cb' := by
  obtain ⟨la, ln, lq1, lq2, lc, lan, lca, lcn, lc1, lc2, ln1, ln2, lcb, l1, l2, l12, lD⟩ := h
  exact ⟨by omega, by omega, lq1, lq2, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, l12, by omega⟩

set_option maxHeartbeats 4000000 in
/-- **`iqQrom2` on words**: a lookup of `e` address wires in the tables `Tx` and `Ty` from the
entry `tOff + base` is a run of `2^e − 1` releases to the word `lookWord`. -/
theorem qrom2_run (Q e : Nat) : ∀ (dd : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n addrB ancB o1 o2 ctl base tOff cb : Nat),
    args.map (fun y ↦ y.eval env ae) = [e, n, addrB, ancB, o1, o2, ctl, base, tOff, cb] →
    (∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) →
    LookLay Q dim e n n addrB ancB o1 o2 ctl cb →
    ∀ s : WState, s.pend = none → QromPre e ancB cb s.word →
      Rel tape (exec iqGadgets ae dim true tape (dd + e + 2) (.call "iqQrom2" args (.gen x))
        env W s) s (2 ^ e - 1)
        (lookWord (fun a ↦ tableOf ae "Tx" (tOff + base + a))
          (fun a ↦ tableOf ae "Ty" (tOff + base + a)) e n n addrB o1 o2 ctl cb
          (relOut tape s.pos) s.word) := by
  induction e with
  | zero =>
      intro dd env W args x n addrB ancB o1 o2 ctl base tOff cb hargs hW lay s hs _
      have hV : (fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) = fun w ↦ w := funext hW
      obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqQrom2" = some d0 := ⟨_, rfl⟩
      show Rel tape (exec iqGadgets ae dim true tape ((dd + 1) + 1) _ env W s) s _ _
      rw [exec_call iqGadgets ae dim true tape (dd + 1) env W s hd0 (by decide) args x
        (Or.inl rfl), hV]
      simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
      simp at hd0
      subst hd0
      simp only [hargs]
      rw [exec_ite, ite_eq_right (by simp [GPred.eval, nexpr_eval])]
      obtain ⟨la, ln, lq1, lq2, lc, lan, lca, lcn, lc1, lc2, ln1, ln2, lcb, l1, l2, l12, lD⟩ :=
        lay
      refine Rel.cast tape (Rel.of_word tape hs (lookLeaf2_run ae dim tape iqGadgets dd _ "j"
        _ _ _ _ _ _ _ (n := n) (o1 := o1) (o2 := o2) (ctl := ctl)
        (tx := tableOf ae "Tx" (tOff + base)) (ty := tableOf ae "Ty" (tOff + base))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) lc1 lc2 l12 s hs)) rfl
        (lookWord_zero (fun a ↦ tableOf ae "Tx" (tOff + base + a))
          (fun a ↦ tableOf ae "Ty" (tOff + base + a)) n n addrB o1 o2 ctl cb (relOut tape s.pos)
          s.word).symm
      · ev
      · ev
      · intro k
        ev
      · intro k
        ev
      · intro k
        ev
      · intro k
        simp only [GPred.eval, FormalRV.Symbolic.NExpr.eval_idx]
        simp [nexpr_eval]
      · intro k
        simp only [GPred.eval, FormalRV.Symbolic.NExpr.eval_idx]
        simp [nexpr_eval]
  | succ e ih =>
      intro dd env W args x n addrB ancB o1 o2 ctl base tOff cb hargs hW lay s hs hpre
      have hV : (fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) = fun w ↦ w := funext hW
      have hpw : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, Nat.mul_comm]
      have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqQrom2" = some d0 := ⟨_, rfl⟩
      show Rel tape (exec iqGadgets ae dim true tape ((dd + e + 2) + 1) _ env W s) s _ _
      rw [exec_call iqGadgets ae dim true tape (dd + e + 2) env W s hd0 (by decide) args x
        (Or.inl rfl), hV]
      simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
      simp at hd0
      subst hd0
      simp only [hargs]
      rw [exec_ite, ite_eq_left (by simp [GPred.eval, nexpr_eval])]
      refine lookLevel_run ae dim tape iqGadgets (dd + e + 1) _ _ _ _ _ _ _ _
        (tx := fun a ↦ tableOf ae "Tx" (tOff + base + a))
        (ty := fun a ↦ tableOf ae "Ty" (tOff + base + a))
        (txH := fun a ↦ tableOf ae "Tx" (tOff + (base + 2 ^ e) + a))
        (tyH := fun a ↦ tableOf ae "Ty" (tOff + (base + 2 ^ e) + a))
        (e := e) (n1 := n) (n2 := n) (addrB := addrB) (ancB := ancB) (o1 := o1) (o2 := o2)
        (ctl := ctl) (cb := cb) (Q := Q) ?_ ?_ ?_ ?_ ?_
        (fun a ↦ by
          show tableOf ae "Tx" (tOff + (base + 2 ^ e) + a) =
            tableOf ae "Tx" (tOff + base + (a + 2 ^ e))
          rw [show tOff + (base + 2 ^ e) + a = tOff + base + (a + 2 ^ e) by omega])
        (fun a ↦ by
          show tableOf ae "Ty" (tOff + (base + 2 ^ e) + a) =
            tableOf ae "Ty" (tOff + base + (a + 2 ^ e))
          rw [show tOff + (base + 2 ^ e) + a = tOff + base + (a + 2 ^ e) by omega])
        lay
        (fun t' ht' hp' ↦ ih dd _ _ _ _ n addrB ancB o1 o2 (ancB + e)
          (base + 2 ^ e) tOff cb ?_ (fun u ↦ idxVar_eval ae u _)
          (lay.half cb (Nat.le_refl _) (by omega)) t' ht' hp')
        (fun t' ht' hp' ↦ ih dd _ _ _ _ n addrB ancB o1 o2 (ancB + e) base tOff
          (cb + 2 ^ e - 1) ?_ (fun u ↦ idxVar_eval ae u _)
          (lay.half (cb + 2 ^ e - 1) (by omega) (by omega)) t' ht' hp')
        s hs hpre
      · ev
      · ev
      · ev
      · ev
      · ev
      · ev
      · ev

set_option maxHeartbeats 4000000 in
/-- **`iqQrom1` on words**: a lookup of `e` address wires in the table `T3` from the entry
`tOff + base` is a run of `2^e − 1` releases to the word `lookWord` of one register. -/
theorem qrom1_run (Q e : Nat) : ∀ (dd : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n addrB ancB o1 ctl base tOff cb : Nat),
    args.map (fun y ↦ y.eval env ae) = [e, n, addrB, ancB, o1, ctl, base, tOff, cb] →
    (∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) →
    LookLay Q dim e n 0 addrB ancB o1 0 ctl cb →
    ∀ s : WState, s.pend = none → QromPre e ancB cb s.word →
      Rel tape (exec iqGadgets ae dim true tape (dd + e + 2) (.call "iqQrom1" args (.gen x))
        env W s) s (2 ^ e - 1)
        (lookWord (fun a ↦ tableOf ae "T3" (tOff + base + a)) (fun _ ↦ 0) e n 0 addrB o1 0 ctl
          cb (relOut tape s.pos) s.word) := by
  induction e with
  | zero =>
      intro dd env W args x n addrB ancB o1 ctl base tOff cb hargs hW lay s hs _
      have hV : (fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) = fun w ↦ w := funext hW
      obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqQrom1" = some d0 := ⟨_, rfl⟩
      show Rel tape (exec iqGadgets ae dim true tape ((dd + 1) + 1) _ env W s) s _ _
      rw [exec_call iqGadgets ae dim true tape (dd + 1) env W s hd0 (by decide) args x
        (Or.inl rfl), hV]
      simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
      simp at hd0
      subst hd0
      simp only [hargs]
      rw [exec_ite, ite_eq_right (by simp [GPred.eval, nexpr_eval])]
      have lq1 := lay.hq1
      have lc := lay.hc
      have lc1 := lay.hc1
      have lcb := lay.hcb
      have lD := lay.hD
      refine Rel.cast tape (Rel.of_word tape hs (lookLeaf1_run ae dim tape iqGadgets dd _ "j"
        _ _ _ _ _ (n := n) (o1 := o1) (ctl := ctl) (tx := tableOf ae "T3" (tOff + base))
        ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) lc1 s hs)) rfl
        (lookWord_zero (fun a ↦ tableOf ae "T3" (tOff + base + a)) (fun _ ↦ 0) n 0 addrB o1 0
          ctl cb (relOut tape s.pos) s.word).symm
      · ev
      · ev
      · intro k
        ev
      · intro k
        ev
      · intro k
        simp only [GPred.eval, FormalRV.Symbolic.NExpr.eval_idx]
        simp [nexpr_eval]
  | succ e ih =>
      intro dd env W args x n addrB ancB o1 ctl base tOff cb hargs hW lay s hs hpre
      have hV : (fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) = fun w ↦ w := funext hW
      have hpw : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, Nat.mul_comm]
      have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqQrom1" = some d0 := ⟨_, rfl⟩
      show Rel tape (exec iqGadgets ae dim true tape ((dd + e + 2) + 1) _ env W s) s _ _
      rw [exec_call iqGadgets ae dim true tape (dd + e + 2) env W s hd0 (by decide) args x
        (Or.inl rfl), hV]
      simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
      simp at hd0
      subst hd0
      simp only [hargs]
      rw [exec_ite, ite_eq_left (by simp [GPred.eval, nexpr_eval])]
      refine lookLevel_run ae dim tape iqGadgets (dd + e + 1) _ _ _ _ _ _ _ _
        (tx := fun a ↦ tableOf ae "T3" (tOff + base + a)) (ty := fun _ ↦ 0)
        (txH := fun a ↦ tableOf ae "T3" (tOff + (base + 2 ^ e) + a)) (tyH := fun _ ↦ 0)
        (e := e) (n1 := n) (n2 := 0) (addrB := addrB) (ancB := ancB) (o1 := o1) (o2 := 0)
        (ctl := ctl) (cb := cb) (Q := Q) ?_ ?_ ?_ ?_ ?_
        (fun a ↦ by
          show tableOf ae "T3" (tOff + (base + 2 ^ e) + a) =
            tableOf ae "T3" (tOff + base + (a + 2 ^ e))
          rw [show tOff + (base + 2 ^ e) + a = tOff + base + (a + 2 ^ e) by omega])
        (fun _ ↦ rfl) lay
        (fun t' ht' hp' ↦ ih dd _ _ _ _ n addrB ancB o1 (ancB + e) (base + 2 ^ e) tOff cb ?_
          (fun u ↦ idxVar_eval ae u _) (lay.half cb (Nat.le_refl _) (by omega)) t' ht' hp')
        (fun t' ht' hp' ↦ ih dd _ _ _ _ n addrB ancB o1 (ancB + e) base tOff (cb + 2 ^ e - 1) ?_
          (fun u ↦ idxVar_eval ae u _) (lay.half (cb + 2 ^ e - 1) (by omega) (by omega)) t' ht'
          hp')
        s hs hpre
      · ev
      · ev
      · ev
      · ev
      · ev
      · ev
      · ev

/-! ## The lookups as parts -/

/-- **The change of the data by a lookup**: the outputs XORed by the tables' entries at the
address under the control. -/
def lookX (tx ty : Nat → Nat) (d n1 n2 addrB o1 o2 ctl : Nat) (R : Word) : Word :=
  xorWord (R ctl) o1 o2 n1 n2 (tx (regVal addrB d R)) (ty (regVal addrB d R)) R

/-- **A lookup as a part**: `2^d − 1` releases, the change `lookX`, on words with the ancillas
clear. -/
def lookPart (tx ty : Nat → Nat) (d n1 n2 addrB ancB o1 o2 ctl : Nat) : Part :=
  ⟨relDesc tape (2 ^ d - 1), lookX tx ty d n1 n2 addrB o1 o2 ctl,
    fun T ↦ ∀ i < d, T (ancB + i) = false, 2 ^ d - 1⟩

/-- A lookup below the records changes the data only. -/
theorem lookX_offRec {tx ty : Nat → Nat} {d n1 n2 addrB o1 o2 ctl cb0 rw : Nat}
    (h1 : o1 + n1 ≤ cb0) (h2 : o2 + n2 ≤ cb0) (hc : ctl < cb0) (ha : addrB + d ≤ cb0) :
    OffRec cb0 rw (lookX tx ty d n1 n2 addrB o1 o2 ctl) := by
  refine ⟨fun R u hu1 _ ↦ xorWord_off R (by omega) (by omega), fun R R' h u hu ↦ ?_⟩
  have ec : R ctl = R' ctl := h ctl (Or.inl hc)
  have ea : regVal addrB d R = regVal addrB d R' := regVal_congr fun i hi ↦ h _ (by omega)
  unfold lookX xorWord
  rw [ec, ea, h u hu]

set_option maxHeartbeats 1000000 in
/-- **`iqQrom2` is the part `lookPart`** from its record wire, on registers below the records
and apart from the carries. -/
theorem qrom2_runs (Q e dd : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n addrB ancB o1 o2 ctl base tOff cb cB cw cb0 rw : Nat)
    (hargs : args.map (fun y ↦ y.eval env ae) = [e, n, addrB, ancB, o1, o2, ctl, base, tOff, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (lay : LookLay Q dim e n n addrB ancB o1 o2 ctl cb) (hQ : Q ≤ cb0) (hc1 : Disj o1 n cB cw)
    (hc2 : Disj o2 n cB cw) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (dd + e + 2) (.call "iqQrom2" args (.gen x)) env W)
      (lookPart tape (fun a ↦ tableOf ae "Tx" (tOff + base + a))
        (fun a ↦ tableOf ae "Ty" (tOff + base + a)) e n n addrB ancB o1 o2 ctl) := by
  have lq1 := lay.hq1
  have lq2 := lay.hq2
  have lc := lay.hc
  have la := lay.ha
  have ln := lay.hn
  have lcb := lay.hcb
  refine ⟨fun _ _ ↦ rfl, relDesc_fits tape _, ?_, ?_, ?_⟩
  · exact (lookX_offRec (by omega) (by omega) (by omega) (by omega) :
      OffRec cb0 rw (lookX (fun a ↦ tableOf ae "Tx" (tOff + base + a))
        (fun a ↦ tableOf ae "Ty" (tOff + base + a)) e n n addrB o1 o2 ctl))
  · intro R u h1 h2
    exact xorWord_off R (by unfold Disj at hc1; omega) (by unfold Disj at hc2; omega)
  · intro t T hi ht hT hhi hP
    have hhi' : cb + (2 ^ e - 1) ≤ hi := hhi
    have hP' : ∀ i < e, T (ancB + i) = false := hP
    have pre : QromPre e ancB cb t.word := And.intro
      (fun i hi' ↦ (hT.eq _ (Or.inl (by omega))).trans (hP' i hi'))
      (fun j hj ↦ hT.clr _ (by omega) (by omega))
    have h := Rel.shaped tape (cb := cb) (qrom2_run ae dim tape Q e dd env W args x n addrB ancB
      o1 o2 ctl base tOff cb hargs hW lay t ht pre)
    refine Shaped.word h ?_
    show _ = lookX (fun a ↦ tableOf ae "Tx" (tOff + base + a))
      (fun a ↦ tableOf ae "Ty" (tOff + base + a)) e n n addrB o1 o2 ctl
      (seg cb (2 ^ e - 1) (relOut tape t.pos) t.word)
    rw [lookWord_seg _ _ (by omega) (by omega)]
    unfold lookX
    rw [seg_out (by omega), regVal_congr (g' := t.word) fun i hi' ↦ seg_out (by omega)]

set_option maxHeartbeats 1000000 in
/-- **`iqQrom1` is the part `lookPart`** of one table from its record wire. -/
theorem qrom1_runs (Q e dd : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n addrB ancB o1 ctl base tOff cb cB cw cb0 rw : Nat)
    (hargs : args.map (fun y ↦ y.eval env ae) = [e, n, addrB, ancB, o1, ctl, base, tOff, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (lay : LookLay Q dim e n 0 addrB ancB o1 0 ctl cb) (hQ : Q ≤ cb0) (hc1 : Disj o1 n cB cw) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (dd + e + 2) (.call "iqQrom1" args (.gen x)) env W)
      (lookPart tape (fun a ↦ tableOf ae "T3" (tOff + base + a)) (fun _ ↦ 0) e n 0 addrB ancB
        o1 0 ctl) := by
  have lq1 := lay.hq1
  have lc := lay.hc
  have la := lay.ha
  have ln := lay.hn
  have lcb := lay.hcb
  refine ⟨fun _ _ ↦ rfl, relDesc_fits tape _, ?_, ?_, ?_⟩
  · exact (lookX_offRec (by omega) (by omega) (by omega) (by omega) :
      OffRec cb0 rw (lookX (fun a ↦ tableOf ae "T3" (tOff + base + a)) (fun _ ↦ 0) e n 0 addrB
        o1 0 ctl))
  · intro R u h1 h2
    exact xorWord_off R (by unfold Disj at hc1; omega) (by omega)
  · intro t T hi ht hT hhi hP
    have hhi' : cb + (2 ^ e - 1) ≤ hi := hhi
    have hP' : ∀ i < e, T (ancB + i) = false := hP
    have pre : QromPre e ancB cb t.word := And.intro
      (fun i hi' ↦ (hT.eq _ (Or.inl (by omega))).trans (hP' i hi'))
      (fun j hj ↦ hT.clr _ (by omega) (by omega))
    have h := Rel.shaped tape (cb := cb) (qrom1_run ae dim tape Q e dd env W args x n addrB ancB
      o1 ctl base tOff cb hargs hW lay t ht pre)
    refine Shaped.word h ?_
    show _ = lookX (fun a ↦ tableOf ae "T3" (tOff + base + a)) (fun _ ↦ 0) e n 0 addrB o1 0 ctl
      (seg cb (2 ^ e - 1) (relOut tape t.pos) t.word)
    rw [lookWord_seg _ _ (by omega) (by omega)]
    unfold lookX
    rw [seg_out (by omega), regVal_congr (g' := t.word) fun i hi' ↦ seg_out (by omega)]

#verify_clean lookRelease_run
#verify_clean lookLevel_run
#verify_clean lookLeaf2_run
#verify_clean lookLeaf1_run
#verify_clean qrom2_run
#verify_clean qrom1_run
#verify_clean lookX_offRec
#verify_clean qrom2_runs
#verify_clean qrom1_runs

end FormalRV.Audit.IonQ.Compilation.Run
