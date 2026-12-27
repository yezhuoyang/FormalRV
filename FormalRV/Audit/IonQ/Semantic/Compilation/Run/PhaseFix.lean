import FormalRV.Audit.IonQ.Semantic.Compilation.Run.PfChain
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.LookupWords

/-!
# The phase repair of a point addition, on words

After a point addition the registers that held the lookups' outputs are cleared by `X`
measurements (`iqXClear`), each leaving the sign of the outcomes' inner product with the table
entry it held.  `iqAffineAdd` repairs these signs at the end: for each counter value `s` of the
unary iteration (`Run/PfChain`), with the low address bit selected by an `X` before and after,
five parities of the clearing records against the entries of the tables at the address
`2·(2^L − 1 − s)` (then `+ 1`) put a phase on the last level of the chain, a `CZ` with the low
address bit under each record whose table bit is set.

* `recPar R cbX T n`: the parity of the records `[cbX, cbX + n)` against the low bits of `T`;
  `popc T n`: the set bits among them, the records a parity reads; `parLive`: the reads' tags
  are the records;
* `parStep_run`, `cifParCZ_run`: one parity, a loop of `CZ` under records, multiplies the
  coefficient by `(−1)^(c ∧ t ∧ recPar …)`, `c` and `t` the `CZ`'s wires;
* `czThen_run`: a parity, then the rest of the run;
* `pfFixStep_run`: a step of the repair, the chain moved to the counter (`Run/PfChain`), then
  five parities (`par5`, `live5`, `coef5`, `num5`) with the low address bit flipped and five
  with the bit as it is;
* `phaseFix_run`: the loop over the counter and `iqPfFinish`, a signed run (`SRel`) whose sign is
  the XOR of the steps' (`pfSign`), the ancillas clear at the end, the steps' records `pfRecs`;
* `phaseFix_sign`: that sign is the control's AND with the five parities at the tables' entries
  of the address, the only counter whose chain matches it (`pfLast_true`);
* `clearSign_recPar`: the sign a register clearing leaves is the same parity, so the two cancel.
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

/-! ## A parity of records -/

/-- The parity of the records `[cbX, cbX + n)` of `R` against the low `n` bits of `T`. -/
def recPar (R : Word) (cbX T : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => xor (recPar R cbX T n) (R (cbX + n) && T.testBit n)

/-- The set bits among the low `n` bits of `T`: the records a parity reads. -/
def popc (T : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => popc T n + (if T.testBit n = true then 1 else 0)

/-- The tapes on which a parity's reads from the position `p` are live: the tag of each read
is the record it reads. -/
def parLive (p : Nat) (R : Word) (cbX T : Nat) : Nat → Prop
  | 0 => True
  | n + 1 => parLive p R cbX T n ∧ (T.testBit n = true → tape (p + popc T n) = R (cbX + n))

theorem recPar_congr {R R' : Word} {cbX T : Nat} :
    ∀ n, (∀ i < n, R (cbX + i) = R' (cbX + i)) → recPar R cbX T n = recPar R' cbX T n
  | 0, _ => rfl
  | n + 1, h => by
      rw [recPar, recPar, recPar_congr n (fun i hi ↦ h i (by omega)), h n (Nat.lt_succ_self n)]

theorem parLive_congr {R R' : Word} {p cbX T : Nat} :
    ∀ n, (∀ i < n, R (cbX + i) = R' (cbX + i)) →
      parLive tape p R cbX T n = parLive tape p R' cbX T n
  | 0, _ => rfl
  | n + 1, h => by
      rw [parLive, parLive, parLive_congr n (fun i hi ↦ h i (by omega)), h n (Nat.lt_succ_self n)]

/-! ## One parity under a phase -/

/-- **One read of a parity**: under record `cbX + j`, when bit `j` of `T` is set, the `CZ`
of the wires `ca` and `ta`. -/
theorem parStep_run (gs : GadgetEnv) (d : Nat) (E : VarEnv) (v : String) (k : GExpr) (q : GPred)
    (a t : GExpr) {cbX T ca ta j : Nat} (hk : k.eval ((v, j) :: E) ae = cbX + j)
    (hq : q.eval ((v, j) :: E) ae = T.testBit j) (ha : a.eval ((v, j) :: E) ae = ca)
    (ht : t.eval ((v, j) :: E) ae = ta) (wa : ca < dim) (wt : ta < dim) (hat : ca ≠ ta)
    (wk : cbX + j < dim) (s : WState) (hs : s.pend = none) :
    (if q.eval ((v, j) :: E) ae = true then
        guardStep dim tape (k.eval ((v, j) :: E) ae)
          (exec gs ae dim true tape (d + 1) (.ctrl a (.Rz t (.lit 0))) ((v, j) :: E)
            (fun w ↦ w)) s
      else .st s).Is s (T.testBit j = true → tape s.pos = s.word (cbX + j))
      (sgn (T.testBit j && s.word (cbX + j) && s.word ca && s.word ta)) s.word
      (if T.testBit j = true then 1 else 0) := by
  rw [hq]
  by_cases hb : T.testBit j = true
  · rw [ite_eq_left hb]
    have g := exec_guardPhase gs ae dim true tape d ((v, j) :: E) (fun w ↦ w) hs k
      (.ctrl a (.Rz t (.lit 0))) (by rw [hk]; exact wk) (fun f ↦ sgn (f ca && f ta))
      (fun s' hs' ↦ by
        rw [exec_CZ gs ae dim true tape d _ (fun w ↦ w) hs' a t (.lit 0) rfl
          (by rw [ha]; exact wa) (by rw [ht]; exact wt) (by rw [ha, ht]; exact hat), ha, ht])
    rw [hk] at g
    refine g.congr ⟨fun h _ ↦ h, fun h ↦ h hb⟩ (fun _ ↦ ?_) (fun _ ↦ rfl) (by rw [ite_eq_left hb])
    rw [hb]
    cases s.word (cbX + j) <;> simp
  · rw [ite_eq_right hb]
    have hb' : T.testBit j = false := by simpa using! hb
    refine (WRun.Is.st hs).congr ⟨fun _ h ↦ absurd h hb, fun _ ↦ trivial⟩
      (fun _ ↦ by rw [hb']; simp) (fun _ ↦ rfl) (by rw [hb']; rfl)

/-- **One parity under a phase**: the loop `when ⊕ j < n . (c[cbX + j] ∧ T bit j): CZ(ca, ta)`
leaves the word and multiplies the coefficient by `(−1)^(ca ∧ ta ∧ recPar …)`, reading
`popc T n` tags; the records and the two wires are read from any word `R` and values `cv`, `tv`
that the state's word agrees with. -/
theorem cifParCZ_run (gs : GadgetEnv) (d : Nat) (E : VarEnv) (v : String) (n k : GExpr)
    (q : GPred) (a t : GExpr) {N cbX T ca ta : Nat} (hn : n.eval E ae = N)
    (hk : ∀ j, k.eval ((v, j) :: E) ae = cbX + j)
    (hq : ∀ j, q.eval ((v, j) :: E) ae = T.testBit j) (ha : ∀ j, a.eval ((v, j) :: E) ae = ca)
    (ht : ∀ j, t.eval ((v, j) :: E) ae = ta) (wa : ca < dim) (wt : ta < dim) (hat : ca ≠ ta)
    (wk : cbX + N ≤ dim) (R : Word) (cv tv : Bool) (s : WState) (hs : s.pend = none)
    (hR : ∀ i < N, s.word (cbX + i) = R (cbX + i)) (hcv : s.word ca = cv)
    (htv : s.word ta = tv) :
    (exec gs ae dim true tape (d + 1) (.cifPar v n k q (.ctrl a (.Rz t (.lit 0)))) E
        (fun w ↦ w) s).Is s (parLive tape s.pos R cbX T N)
      (sgn (cv && tv && recPar R cbX T N)) s.word (popc T N) := by
  rw [← parLive_congr tape N hR, ← recPar_congr N hR, ← hcv, ← htv]
  rw [exec_cifPar, hn]
  suffices key : ∀ m ≤ N, (runList (List.range m) (fun j s' ↦
      if q.eval ((v, j) :: E) ae = true then
        guardStep dim tape (k.eval ((v, j) :: E) ae)
          (exec gs ae dim true tape (d + 1) (.ctrl a (.Rz t (.lit 0))) ((v, j) :: E)
            (fun w ↦ w)) s'
      else .st s') s).Is s (parLive tape s.pos s.word cbX T m)
        (sgn (s.word ca && s.word ta && recPar s.word cbX T m)) s.word (popc T m) from
    key N (Nat.le_refl N)
  intro m
  induction m with
  | zero =>
      intro _
      exact (WRun.Is.st hs).congr Iff.rfl (fun _ ↦ by simp [recPar]) (fun _ ↦ rfl) rfl
  | succ m ih =>
      intro hm
      rw [List.range_succ, runList_append]
      refine ((ih (by omega)).bind
        (c₂ := sgn (T.testBit m && s.word (cbX + m) && s.word ca && s.word ta))
        (fun _ ↦ ?_)).congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ rfl) rfl
      · rw [runList_singleton]
        exact parStep_run ae dim tape gs d E v k q a t (hk m) (hq m) (ha m) (ht m) wa wt hat
          (by omega) _ rfl
      · show _ = sgn (s.word ca && s.word ta &&
          xor (recPar s.word cbX T m) (s.word (cbX + m) && T.testBit m))
        rw [sgn_mul]
        congr 1
        cases s.word ca <;> cases s.word ta <;> cases recPar s.word cbX T m <;>
          cases s.word (cbX + m) <;> cases T.testBit m <;> rfl

/-- **A parity, then the rest of the run** from the state the parity leaves. -/
theorem czThen_run (gs : GadgetEnv) (d : Nat) (E : VarEnv) (n k : GExpr) (q : GPred) (a t : GExpr)
    (rest : Circ) {N cbX T ca ta : Nat} (hn : n.eval E ae = N)
    (hk : ∀ j, k.eval (("i", j) :: E) ae = cbX + j)
    (hq : ∀ j, q.eval (("i", j) :: E) ae = T.testBit j)
    (ha : ∀ j, a.eval (("i", j) :: E) ae = ca) (ht : ∀ j, t.eval (("i", j) :: E) ae = ta)
    (wa : ca < dim) (wt : ta < dim) (hat : ca ≠ ta) (wk : cbX + N ≤ dim) (R : Word)
    (cv tv : Bool) {L' : Prop} {c' : ℂ} {f' : Word} {n' : Nat} (s : WState) (hs : s.pend = none)
    (hR : ∀ i < N, s.word (cbX + i) = R (cbX + i)) (hcv : s.word ca = cv)
    (htv : s.word ta = tv)
    (hr : (exec gs ae dim true tape (d + 1) rest E (fun w ↦ w)
        ⟨s.coef * sgn (cv && tv && recPar R cbX T N), s.word, none, s.pos + popc T N⟩).Is
      ⟨s.coef * sgn (cv && tv && recPar R cbX T N), s.word, none, s.pos + popc T N⟩ L' c' f' n') :
    (exec gs ae dim true tape (d + 1) (.seq (.cifPar "i" n k q (.ctrl a (.Rz t (.lit 0)))) rest)
        E (fun w ↦ w) s).Is s (parLive tape s.pos R cbX T N ∧ L')
      (sgn (cv && tv && recPar R cbX T N) * c') f' (popc T N + n') := by
  rw [exec_seq]
  exact (cifParCZ_run ae dim tape gs d E "i" n k q a t hn hk hq ha ht wa wt hat wk R cv tv s hs hR
    hcv htv).bind (fun _ ↦ hr)

/-! ## A step of the repair -/

/-- The five parities of a repair step: the clearing records `[cbC + g·nb, cbC + (g + 1)·nb)`,
`g < 5`, against `tx`, `ty`, `t3`, `tx`, `ty`. -/
def par5 (R : Word) (cbC nb tx ty t3 : Nat) : Bool :=
  xor (recPar R cbC tx nb) (xor (recPar R (cbC + nb) ty nb) (xor (recPar R (cbC + 2 * nb) t3 nb)
    (xor (recPar R (cbC + 3 * nb) tx nb) (recPar R (cbC + 4 * nb) ty nb))))

/-- The tags the five parities read from the position `p`, then `Q`. -/
def live5 (p : Nat) (R : Word) (cbC nb tx ty t3 : Nat) (Q : Prop) : Prop :=
  parLive tape p R cbC tx nb ∧
  (parLive tape (p + popc tx nb) R (cbC + nb) ty nb ∧
  (parLive tape (p + popc tx nb + popc ty nb) R (cbC + 2 * nb) t3 nb ∧
  (parLive tape (p + popc tx nb + popc ty nb + popc t3 nb) R (cbC + 3 * nb) tx nb ∧
  (parLive tape (p + popc tx nb + popc ty nb + popc t3 nb + popc tx nb) R (cbC + 4 * nb) ty nb ∧
    Q))))

/-- The position after the five parities' reads from `p`. -/
def off5 (p nb tx ty t3 : Nat) : Nat :=
  p + popc tx nb + popc ty nb + popc t3 nb + popc tx nb + popc ty nb

/-- The signs of the five parities under the phase `c`, then `k`. -/
def coef5 (c : Bool) (R : Word) (cbC nb tx ty t3 : Nat) (k : ℂ) : ℂ :=
  sgn (c && recPar R cbC tx nb) * (sgn (c && recPar R (cbC + nb) ty nb) *
    (sgn (c && recPar R (cbC + 2 * nb) t3 nb) * (sgn (c && recPar R (cbC + 3 * nb) tx nb) *
      (sgn (c && recPar R (cbC + 4 * nb) ty nb) * k))))

/-- The reads of the five parities, then `m`. -/
def num5 (nb tx ty t3 m : Nat) : Nat :=
  popc tx nb + (popc ty nb + (popc t3 nb + (popc tx nb + (popc ty nb + m))))

theorem coef5_eq (c : Bool) (R : Word) (cbC nb tx ty t3 : Nat) (k : ℂ) :
    coef5 c R cbC nb tx ty t3 k = sgn (c && par5 R cbC nb tx ty t3) * k := by
  unfold coef5 par5
  simp only [← mul_assoc, sgn_mul]
  cases c <;> simp

set_option maxHeartbeats 4000000 in
/-- **A step of the repair** at the counter `s`: the chain moved to `s` (`iqPfStep`); then,
under the last level `ancB + L − 1`, the five parities with the low address bit `a0` flipped,
and again with the bit as it is.  The coefficient is `(√2/2)^(pfT s L)` with the sign of the
parities at the two entries when the chain's last level is set. -/
theorem pfFixStep_run (d : Nat) (E : VarEnv) (args : List GExpr) (x xa ne ce te : GExpr)
    (k0 k1 k2 k3 k4 : GExpr) (q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 : GPred)
    {L s aTop ancB ctl cb a0 cbC nb tx ty t3 ux uy u3 : Nat} {f : Word}
    (hargs : args.map (fun e ↦ e.eval E ae) = [L, s, aTop, ancB, ctl, cb])
    (hx : ∀ u, x.eval ((idxVar, u) :: E) ae = u) (lay : PfLay dim L aTop ancB ctl cb)
    (hsL : s < 2 ^ L) (hxa : xa.eval E ae = a0) (hne : ne.eval E ae = nb)
    (hce : ∀ j, ce.eval (("i", j) :: E) ae = ancB + L - 1)
    (hte : ∀ j, te.eval (("i", j) :: E) ae = a0)
    (hk0 : ∀ j, k0.eval (("i", j) :: E) ae = cbC + j)
    (hk1 : ∀ j, k1.eval (("i", j) :: E) ae = cbC + nb + j)
    (hk2 : ∀ j, k2.eval (("i", j) :: E) ae = cbC + 2 * nb + j)
    (hk3 : ∀ j, k3.eval (("i", j) :: E) ae = cbC + 3 * nb + j)
    (hk4 : ∀ j, k4.eval (("i", j) :: E) ae = cbC + 4 * nb + j)
    (hq0 : ∀ j, q0.eval (("i", j) :: E) ae = tx.testBit j)
    (hq1 : ∀ j, q1.eval (("i", j) :: E) ae = ty.testBit j)
    (hq2 : ∀ j, q2.eval (("i", j) :: E) ae = t3.testBit j)
    (hq3 : ∀ j, q3.eval (("i", j) :: E) ae = tx.testBit j)
    (hq4 : ∀ j, q4.eval (("i", j) :: E) ae = ty.testBit j)
    (hr0 : ∀ j, r0.eval (("i", j) :: E) ae = ux.testBit j)
    (hr1 : ∀ j, r1.eval (("i", j) :: E) ae = uy.testBit j)
    (hr2 : ∀ j, r2.eval (("i", j) :: E) ae = u3.testBit j)
    (hr3 : ∀ j, r3.eval (("i", j) :: E) ae = ux.testBit j)
    (hr4 : ∀ j, r4.eval (("i", j) :: E) ae = uy.testBit j)
    (wa0 : a0 < dim) (wC : cbC + 5 * nb ≤ dim) (han : a0 < ancB ∨ ancB + L ≤ a0)
    (har : a0 < cb ∨ cb + L ≤ a0) (hCa : cbC + 5 * nb ≤ a0 ∨ a0 < cbC)
    (hCn : cbC + 5 * nb ≤ ancB ∨ ancB + L ≤ cbC) (hCr : cbC + 5 * nb ≤ cb ∨ cb + L ≤ cbC)
    (hrec : ∀ i < L, f (cb + i) = false) (st : WState) (hst : st.pend = none)
    (hw : st.word = seg ancB L (pfBefore f aTop ctl L s) f) :
    (exec iqGadgets ae dim true tape (d + 4)
        (.seq (.call "iqPfStep" args (.gen x)) (.seq (.X xa)
          (.seq (.cifPar "i" ne k0 q0 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.cifPar "i" ne k1 q1 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.cifPar "i" ne k2 q2 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.cifPar "i" ne k3 q3 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.cifPar "i" ne k4 q4 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.X xa)
          (.seq (.cifPar "i" ne k0 r0 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.cifPar "i" ne k1 r1 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.cifPar "i" ne k2 r2 (.ctrl ce (.Rz te (.lit 0))))
          (.seq (.cifPar "i" ne k3 r3 (.ctrl ce (.Rz te (.lit 0))))
            (.cifPar "i" ne k4 r4 (.ctrl ce (.Rz te (.lit 0))))))))))))))))
        E (fun w ↦ w) st).Is st
      (relLive tape st.pos (pfT s L) ∧
        live5 tape (st.pos + 2 * pfT s L) f cbC nb tx ty t3
          (live5 tape (off5 (st.pos + 2 * pfT s L) nb tx ty t3) f cbC nb ux uy u3 True))
      ((Real.sqrt 2 / 2 : ℂ) ^ pfT s L *
        sgn (xor (pfLv f aTop ctl L s (L - 1) && !f a0 && par5 f cbC nb tx ty t3)
          (pfLv f aTop ctl L s (L - 1) && f a0 && par5 f cbC nb ux uy u3)))
      (seg cb (pfT s L) (relOut tape st.pos) (seg ancB L (pfLv f aTop ctl L s) f))
      (2 * pfT s L + num5 nb tx ty t3 (num5 nb ux uy u3 0)) := by
  have hL := lay.hL
  have ln := lay.nLt
  have lrn := lay.rn
  have htL : pfT s L ≤ L := relSum_le_pfCnt s L
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word,
      w1 = seg cb (pfT s L) (relOut tape st.pos) (seg ancB L (pfLv f aTop ctl L s) f) := ⟨_, rfl⟩
  have hstep := pfStep_run ae dim tape d E (fun w ↦ w) args x L s aTop ancB ctl cb hargs hx lay
    hsL f hrec st hst hw
  rw [← hw1] at hstep
  have e_a : w1 a0 = f a0 := by
    rw [hw1]
    exact pfw_off (by omega) han
  have e_c : w1 (ancB + L - 1) = pfLv f aTop ctl L s (L - 1) := by
    rw [hw1, show ancB + L - 1 = ancB + (L - 1) by omega]
    exact pfw_lvl (by omega) (by omega)
  have e_r : ∀ i < 5 * nb, w1 (cbC + i) = f (cbC + i) := fun i hi ↦ by
    rw [hw1]
    exact pfw_off (by omega) (by omega)
  have e2_a : update w1 a0 (!w1 a0) a0 = !f a0 := by rw [update_eq, e_a]
  have e2_c : update w1 a0 (!w1 a0) (ancB + L - 1) = pfLv f aTop ctl L s (L - 1) := by
    rw [update_neq _ _ _ _ (by omega), e_c]
  have e2_r : ∀ i < 5 * nb, update w1 a0 (!w1 a0) (cbC + i) = f (cbC + i) := fun i hi ↦ by
    rw [update_neq _ _ _ _ (by omega), e_r i hi]
  have e3 : update (update w1 a0 (!w1 a0)) a0 (!update w1 a0 (!w1 a0) a0) = w1 := by
    funext w
    by_cases hw' : w = a0
    · subst hw'
      rw [update_eq, update_eq, Bool.not_not]
    · rw [update_neq _ _ _ _ hw', update_neq _ _ _ _ hw']
  have wc : ancB + L - 1 < dim := by omega
  have hca : ancB + L - 1 ≠ a0 := by omega
  rw [exec_seq]
  refine WRun.Is.congr (WRun.Is.bind
    (L₂ := live5 tape (st.pos + 2 * pfT s L) f cbC nb tx ty t3
      (live5 tape (off5 (st.pos + 2 * pfT s L) nb tx ty t3) f cbC nb ux uy u3 True))
    (c₂ := coef5 (pfLv f aTop ctl L s (L - 1) && !f a0) f cbC nb tx ty t3
      (coef5 (pfLv f aTop ctl L s (L - 1) && f a0) f cbC nb ux uy u3 1))
    (f₂ := w1) (n₂ := num5 nb tx ty t3 (num5 nb ux uy u3 0)) hstep (fun _ ↦ ?_)) Iff.rfl
    (fun _ ↦ ?_) (fun _ ↦ hw1) rfl
  · rw [exec_seq]
    refine WRun.Is.after_word (exec_X iqGadgets ae dim true tape (d + 3) E (fun w ↦ w) rfl xa
      (by rw [hxa]; exact wa0)) ?_
    rw [hxa]
    show (exec iqGadgets ae dim true tape (d + 3 + 1) _ E (fun w ↦ w)
      ⟨_, update w1 a0 (!w1 a0), none, _⟩).Is ⟨_, update w1 a0 (!w1 a0), none, _⟩ _ _ _ _
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k0 q0 ce te _ hne hk0 hq0 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl (fun i hi ↦ e2_r i (by omega)) e2_c e2_a ?_
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k1 q1 ce te _ hne hk1 hq1 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + nb + i = cbC + (nb + i) by omega]
        exact e2_r (nb + i) (by omega)) e2_c e2_a ?_
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k2 q2 ce te _ hne hk2 hq2 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + 2 * nb + i = cbC + (2 * nb + i) by omega]
        exact e2_r (2 * nb + i) (by omega)) e2_c e2_a ?_
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k3 q3 ce te _ hne hk3 hq3 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + 3 * nb + i = cbC + (3 * nb + i) by omega]
        exact e2_r (3 * nb + i) (by omega)) e2_c e2_a ?_
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k4 q4 ce te _ hne hk4 hq4 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + 4 * nb + i = cbC + (4 * nb + i) by omega]
        exact e2_r (4 * nb + i) (by omega)) e2_c e2_a ?_
    rw [exec_seq]
    refine WRun.Is.after_word (exec_X iqGadgets ae dim true tape (d + 3) E (fun w ↦ w) rfl xa
      (by rw [hxa]; exact wa0)) ?_
    rw [hxa]
    show (exec iqGadgets ae dim true tape (d + 3 + 1) _ E (fun w ↦ w)
      ⟨_, update (update w1 a0 (!w1 a0)) a0 (!update w1 a0 (!w1 a0) a0), none, _⟩).Is
      ⟨_, update (update w1 a0 (!w1 a0)) a0 (!update w1 a0 (!w1 a0) a0), none, _⟩ _ _ _ _
    rw [e3]
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k0 r0 ce te _ hne hk0 hr0 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl (fun i hi ↦ e_r i (by omega)) e_c e_a ?_
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k1 r1 ce te _ hne hk1 hr1 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + nb + i = cbC + (nb + i) by omega]
        exact e_r (nb + i) (by omega)) e_c e_a ?_
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k2 r2 ce te _ hne hk2 hr2 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + 2 * nb + i = cbC + (2 * nb + i) by omega]
        exact e_r (2 * nb + i) (by omega)) e_c e_a ?_
    refine czThen_run ae dim tape iqGadgets (d + 3) E ne k3 r3 ce te _ hne hk3 hr3 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + 3 * nb + i = cbC + (3 * nb + i) by omega]
        exact e_r (3 * nb + i) (by omega)) e_c e_a ?_
    exact (cifParCZ_run ae dim tape iqGadgets (d + 3) E "i" ne k4 r4 ce te hne hk4 hr4 hce hte wc
      wa0 hca (by omega) f _ _ _ rfl
      (fun i hi ↦ by
        rw [show cbC + 4 * nb + i = cbC + (4 * nb + i) by omega]
        exact e_r (4 * nb + i) (by omega)) e_c e_a).congr
      ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩ (fun _ ↦ (mul_one _).symm) (fun _ ↦ rfl)
      (Nat.add_zero _).symm
  · rw [coef5_eq, coef5_eq, mul_one, sgn_mul]

/-! ## The loop of the repair -/

theorem live5_congr {R R' : Word} {p cbC nb tx ty t3 : Nat} {Q : Prop}
    (h : ∀ i < 5 * nb, R (cbC + i) = R' (cbC + i)) :
    live5 tape p R cbC nb tx ty t3 Q = live5 tape p R' cbC nb tx ty t3 Q := by
  have h0 : ∀ i < nb, R (cbC + i) = R' (cbC + i) := fun i hi ↦ h i (by omega)
  have h1 : ∀ i < nb, R (cbC + nb + i) = R' (cbC + nb + i) := fun i hi ↦ by
    rw [show cbC + nb + i = cbC + (nb + i) by omega]; exact h (nb + i) (by omega)
  have h2 : ∀ i < nb, R (cbC + 2 * nb + i) = R' (cbC + 2 * nb + i) := fun i hi ↦ by
    rw [show cbC + 2 * nb + i = cbC + (2 * nb + i) by omega]; exact h (2 * nb + i) (by omega)
  have h3 : ∀ i < nb, R (cbC + 3 * nb + i) = R' (cbC + 3 * nb + i) := fun i hi ↦ by
    rw [show cbC + 3 * nb + i = cbC + (3 * nb + i) by omega]; exact h (3 * nb + i) (by omega)
  have h4 : ∀ i < nb, R (cbC + 4 * nb + i) = R' (cbC + 4 * nb + i) := fun i hi ↦ by
    rw [show cbC + 4 * nb + i = cbC + (4 * nb + i) by omega]; exact h (4 * nb + i) (by omega)
  unfold live5
  rw [parLive_congr tape nb h0, parLive_congr tape nb h1, parLive_congr tape nb h2,
    parLive_congr tape nb h3, parLive_congr tape nb h4]

theorem par5_congr {R R' : Word} {cbC nb tx ty t3 : Nat}
    (h : ∀ i < 5 * nb, R (cbC + i) = R' (cbC + i)) :
    par5 R cbC nb tx ty t3 = par5 R' cbC nb tx ty t3 := by
  have h0 : ∀ i < nb, R (cbC + i) = R' (cbC + i) := fun i hi ↦ h i (by omega)
  have h1 : ∀ i < nb, R (cbC + nb + i) = R' (cbC + nb + i) := fun i hi ↦ by
    rw [show cbC + nb + i = cbC + (nb + i) by omega]; exact h (nb + i) (by omega)
  have h2 : ∀ i < nb, R (cbC + 2 * nb + i) = R' (cbC + 2 * nb + i) := fun i hi ↦ by
    rw [show cbC + 2 * nb + i = cbC + (2 * nb + i) by omega]; exact h (2 * nb + i) (by omega)
  have h3 : ∀ i < nb, R (cbC + 3 * nb + i) = R' (cbC + 3 * nb + i) := fun i hi ↦ by
    rw [show cbC + 3 * nb + i = cbC + (3 * nb + i) by omega]; exact h (3 * nb + i) (by omega)
  have h4 : ∀ i < nb, R (cbC + 4 * nb + i) = R' (cbC + 4 * nb + i) := fun i hi ↦ by
    rw [show cbC + 4 * nb + i = cbC + (4 * nb + i) by omega]; exact h (4 * nb + i) (by omega)
  unfold par5
  rw [recPar_congr nb h0, recPar_congr nb h1, recPar_congr nb h2, recPar_congr nb h3,
    recPar_congr nb h4]

theorem pfLv_congr_lt {f g : Word} {aTop ctl L s l : Nat} (hc : g ctl = f ctl)
    (ha : ∀ l' < L, g (aTop - l') = f (aTop - l')) (hl : l < L) :
    pfLv g aTop ctl L s l = pfLv f aTop ctl L s l :=
  pfPre_congr hc (l + 1) (fun l' hl' ↦ ha l' (by omega))

/-- The records of the repair's steps before the counter `m`: step `k` writes `pfT k L`
outcomes into its slot `cbS + k·L`, read from the position `p0 + relSum cn k`. -/
def pfRecs (cbS L p0 : Nat) (cn : Nat → Nat) : Nat → Word → Word
  | 0, f => f
  | m + 1, f => seg (cbS + m * L) (pfT m L) (relOut tape (p0 + relSum cn m))
      (pfRecs cbS L p0 cn m f)

/-- The records of the steps change a word wire by wire. -/
theorem pfRecs_point {cbS L p0 : Nat} {cn : Nat → Nat} {f f' : Word} {w : Nat} (h : f w = f' w) :
    ∀ m, pfRecs tape cbS L p0 cn m f w = pfRecs tape cbS L p0 cn m f' w
  | 0 => h
  | m + 1 => by
      simp only [pfRecs]
      by_cases hin : cbS + m * L ≤ w ∧ w < cbS + m * L + pfT m L
      · rw [seg_in hin.1 hin.2, seg_in hin.1 hin.2]
      · rw [seg_out (by omega), seg_out (by omega), pfRecs_point h m]

/-- Off the slots of the steps before `m` the records leave the word. -/
theorem pfRecs_off {cbS L p0 : Nat} {cn : Nat → Nat} {f : Word} :
    ∀ m w, (w < cbS ∨ cbS + m * L ≤ w) → pfRecs tape cbS L p0 cn m f w = f w
  | 0, _, _ => rfl
  | m + 1, w, h => by
      have hm : (m + 1) * L = m * L + L := Nat.succ_mul m L
      have ht : pfT m L ≤ L := relSum_le_pfCnt m L
      rw [pfRecs, seg_out (by omega), pfRecs_off m w (by omega)]

/-- **The registers of the repair**: the `L` address bits `[aTop + 1 − L, aTop]` and the low
bit `a0`, the `L` ancillas from `ancB`, the control, all below the records; the clearing
records `[cbC, cbC + 5·nb)`, then the steps' slots and the last `L` records. -/
structure PhLay (dim L aTop ancB ctl a0 cbC nb : Nat) : Prop where
  hL : 1 ≤ L
  hA : L ≤ aTop
  an : aTop < ancB ∨ ancB + L + L ≤ aTop + 1
  cn : ctl < ancB ∨ ancB + L ≤ ctl
  ca : ctl + L < aTop + 1 ∨ aTop < ctl
  a0n : a0 < ancB ∨ ancB + L ≤ a0
  qa : aTop < cbC
  qn : ancB + L ≤ cbC
  qc : ctl < cbC
  q0 : a0 < cbC
  rLt : cbC + 5 * nb + 2 ^ L * L + L ≤ dim

/-- The chain's registers with the slot `cb` of records at or above `cbC + 5·nb`. -/
theorem PhLay.pf {dim L aTop ancB ctl a0 cbC nb cb : Nat} (h : PhLay dim L aTop ancB ctl a0 cbC nb)
    (h1 : cbC + 5 * nb ≤ cb) (h2 : cb + L ≤ cbC + 5 * nb + 2 ^ L * L + L) :
    PfLay dim L aTop ancB ctl cb :=
  { hL := h.hL, hA := h.hA, aLt := by have := h.qa; have := h.rLt; omega
    nLt := by have := h.qn; have := h.rLt; omega
    cLt := by have := h.qc; have := h.rLt; omega
    rLt := by have := h.rLt; omega
    an := h.an, cn := h.cn, ca := h.ca
    ra := Or.inr (by have := h.qa; omega)
    rn := Or.inr (by have := h.qn; omega)
    rc := Or.inl (by have := h.qc; omega) }

/-- The tags a step of the repair at the counter `k` reads from the position `p`. -/
def pfLive (L cbC nb : Nat) (f : Word) (TX TY T3 UX UY U3 : Nat → Nat) (k p : Nat) :
    Prop :=
  relLive tape p (pfT k L) ∧
    live5 tape (p + 2 * pfT k L) f cbC nb (TX k) (TY k) (T3 k)
      (live5 tape (off5 (p + 2 * pfT k L) nb (TX k) (TY k) (T3 k)) f cbC nb (UX k) (UY k) (U3 k)
        True)

/-- A step's tags are read against the clearings' records alone. -/
theorem pfLive_congr {L cbC nb : Nat} {f f' : Word} (h : ∀ i < 5 * nb, f (cbC + i) = f' (cbC + i))
    (TX TY T3 UX UY U3 : Nat → Nat) (k p : Nat) :
    pfLive tape L cbC nb f TX TY T3 UX UY U3 k p ↔ pfLive tape L cbC nb f' TX TY T3 UX UY U3 k p := by
  unfold pfLive
  rw [live5_congr tape h, live5_congr tape h]

/-- The tape positions a step of the repair at the counter `k` reads. -/
def pfCn (L nb : Nat) (TX TY T3 UX UY U3 : Nat → Nat) (k : Nat) : Nat :=
  2 * pfT k L + num5 nb (TX k) (TY k) (T3 k) (num5 nb (UX k) (UY k) (U3 k) 0)

/-- The sign a step of the repair at the counter `k` leaves. -/
def pfSign (L aTop ctl a0 cbC nb : Nat) (f : Word) (TX TY T3 UX UY U3 : Nat → Nat) (k : Nat) :
    Bool :=
  xor (pfLv f aTop ctl L k (L - 1) && !f a0 && par5 f cbC nb (TX k) (TY k) (T3 k))
    (pfLv f aTop ctl L k (L - 1) && f a0 && par5 f cbC nb (UX k) (UY k) (U3 k))

set_option maxHeartbeats 4000000 in
/-- **The phase repair** (`iqAffineAdd`'s loop over the counter and `iqPfFinish`): from clear
ancillas and clear records, the steps at `0, …, 2^L − 1` and the release of the chain.  The
sign is the XOR of the steps' signs; the ancillas end clear and the records hold outcomes of
the tape. -/
theorem phaseFix_run (d : Nat) (E : VarEnv) (lo top : GExpr) (args : List GExpr)
    (x xa ne ce te k0 k1 k2 k3 k4 : GExpr) (q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 : GPred)
    (fargs : List GExpr) (fx : GExpr) {L aTop ancB ctl a0 cbC nb : Nat}
    {TX TY T3 UX UY U3 : Nat → Nat} {f : Word} (lay : PhLay dim L aTop ancB ctl a0 cbC nb)
    (hlo : lo.eval E ae = 0) (htop : top.eval E ae = 0 + 2 ^ L)
    (hargs : ∀ k, args.map (fun e ↦ e.eval (("s", 0 + k) :: E) ae) =
      [L, k, aTop, ancB, ctl, cbC + 5 * nb + k * L])
    (hx : ∀ k u, x.eval ((idxVar, u) :: ("s", 0 + k) :: E) ae = u)
    (hxa : ∀ k, xa.eval (("s", 0 + k) :: E) ae = a0)
    (hne : ∀ k, ne.eval (("s", 0 + k) :: E) ae = nb)
    (hce : ∀ k j, ce.eval (("i", j) :: ("s", 0 + k) :: E) ae = ancB + L - 1)
    (hte : ∀ k j, te.eval (("i", j) :: ("s", 0 + k) :: E) ae = a0)
    (hk0 : ∀ k j, k0.eval (("i", j) :: ("s", 0 + k) :: E) ae = cbC + j)
    (hk1 : ∀ k j, k1.eval (("i", j) :: ("s", 0 + k) :: E) ae = cbC + nb + j)
    (hk2 : ∀ k j, k2.eval (("i", j) :: ("s", 0 + k) :: E) ae = cbC + 2 * nb + j)
    (hk3 : ∀ k j, k3.eval (("i", j) :: ("s", 0 + k) :: E) ae = cbC + 3 * nb + j)
    (hk4 : ∀ k j, k4.eval (("i", j) :: ("s", 0 + k) :: E) ae = cbC + 4 * nb + j)
    (hq0 : ∀ k j, q0.eval (("i", j) :: ("s", 0 + k) :: E) ae = (TX k).testBit j)
    (hq1 : ∀ k j, q1.eval (("i", j) :: ("s", 0 + k) :: E) ae = (TY k).testBit j)
    (hq2 : ∀ k j, q2.eval (("i", j) :: ("s", 0 + k) :: E) ae = (T3 k).testBit j)
    (hq3 : ∀ k j, q3.eval (("i", j) :: ("s", 0 + k) :: E) ae = (TX k).testBit j)
    (hq4 : ∀ k j, q4.eval (("i", j) :: ("s", 0 + k) :: E) ae = (TY k).testBit j)
    (hr0 : ∀ k j, r0.eval (("i", j) :: ("s", 0 + k) :: E) ae = (UX k).testBit j)
    (hr1 : ∀ k j, r1.eval (("i", j) :: ("s", 0 + k) :: E) ae = (UY k).testBit j)
    (hr2 : ∀ k j, r2.eval (("i", j) :: ("s", 0 + k) :: E) ae = (U3 k).testBit j)
    (hr3 : ∀ k j, r3.eval (("i", j) :: ("s", 0 + k) :: E) ae = (UX k).testBit j)
    (hr4 : ∀ k j, r4.eval (("i", j) :: ("s", 0 + k) :: E) ae = (UY k).testBit j)
    (hfargs : fargs.map (fun e ↦ e.eval E ae) = [L, aTop, ancB, ctl, cbC + 5 * nb + 2 ^ L * L])
    (hfx : ∀ u, fx.eval ((idxVar, u) :: E) ae = u)
    (hrec : ∀ i < 2 ^ L * L + L, f (cbC + 5 * nb + i) = false) (st : WState)
    (hst : st.pend = none) (hw : st.word = seg ancB L (fun _ ↦ false) f) :
    SRel (exec iqGadgets ae dim true tape (d + 5)
        (.seq (.forRange "s" lo top
          (.seq (.call "iqPfStep" args (.gen x)) (.seq (.X xa)
            (.seq (.cifPar "i" ne k0 q0 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.cifPar "i" ne k1 q1 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.cifPar "i" ne k2 q2 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.cifPar "i" ne k3 q3 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.cifPar "i" ne k4 q4 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.X xa)
            (.seq (.cifPar "i" ne k0 r0 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.cifPar "i" ne k1 r1 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.cifPar "i" ne k2 r2 (.ctrl ce (.Rz te (.lit 0))))
            (.seq (.cifPar "i" ne k3 r3 (.ctrl ce (.Rz te (.lit 0))))
              (.cifPar "i" ne k4 r4 (.ctrl ce (.Rz te (.lit 0)))))))))))))))))
          (.call "iqPfFinish" fargs (.gen fx)))
        E (fun w ↦ w) st) st
      ((∀ k < 2 ^ L, pfLive tape L cbC nb f TX TY T3 UX UY U3 k
          (st.pos + relSum (pfCn L nb TX TY T3 UX UY U3) k)) ∧
        relLive tape (st.pos + relSum (pfCn L nb TX TY T3 UX UY U3) (2 ^ L)) L)
      (relSum (fun k ↦ pfT k L) (2 ^ L) + L)
      (xorUpTo (pfSign L aTop ctl a0 cbC nb f TX TY T3 UX UY U3) (2 ^ L))
      (seg (cbC + 5 * nb + 2 ^ L * L) L
        (relOut tape (st.pos + relSum (pfCn L nb TX TY T3 UX UY U3) (2 ^ L)))
        (seg ancB L (fun _ ↦ false)
          (pfRecs tape (cbC + 5 * nb) L st.pos (pfCn L nb TX TY T3 UX UY U3) (2 ^ L) f)))
      (relSum (pfCn L nb TX TY T3 UX UY U3) (2 ^ L) + 2 * L) := by
  have hL := lay.hL
  have lr := lay.rLt
  have lqa := lay.qa
  have lqn := lay.qn
  have lqc := lay.qc
  have lq0 := lay.q0
  -- the records of the steps leave the control, the address bits and the clearing records
  have offR : ∀ m w, w < cbC + 5 * nb →
      pfRecs tape (cbC + 5 * nb) L st.pos (pfCn L nb TX TY T3 UX UY U3) m f w = f w :=
    fun m w hw' ↦ pfRecs_off tape m w (Or.inl hw')
  rw [exec_seq]
  refine (SRel.bind (SRel.forRange tape iqGadgets ae dim true (d + 4) E (fun w ↦ w) "s" lo top _
    (2 ^ L) 0 hlo htop (pfLive tape L cbC nb f TX TY T3 UX UY U3) (fun k ↦ pfT k L)
    (pfCn L nb TX TY T3 UX UY U3) (pfSign L aTop ctl a0 cbC nb f TX TY T3 UX UY U3)
    (fun m ↦ seg ancB L (pfBefore f aTop ctl L m)
      (pfRecs tape (cbC + 5 * nb) L st.pos (pfCn L nb TX TY T3 UX UY U3) m f))
    st.pos (fun k hk s' hs' hws hps ↦ ?_) st hst ?_ rfl)
    (fun _ ↦ Rel.srel tape (pfFinish_run ae dim tape (d + 1) E (fun w ↦ w) fargs fx L aTop ancB ctl
      (cbC + 5 * nb + 2 ^ L * L) hfargs hfx (lay.pf (by omega) (by omega))
      (pfRecs tape (cbC + 5 * nb) L st.pos (pfCn L nb TX TY T3 UX UY U3) (2 ^ L) f) ?_ _ rfl
      ?_))).congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ rfl) rfl
  · -- one step
    beta_reduce at hws ⊢
    set f' := pfRecs tape (cbC + 5 * nb) L st.pos (pfCn L nb TX TY T3 UX UY U3) k f with hf'
    have hsl := slot_le hk L
    have hc : f' ctl = f ctl := offR k ctl (by omega)
    have ha : ∀ l' < L, f' (aTop - l') = f (aTop - l') := fun l' _ ↦ offR k _ (by omega)
    have hr5 : ∀ i < 5 * nb, f' (cbC + i) = f (cbC + i) := fun i hi ↦ offR k _ (by omega)
    have ha0 : f' a0 = f a0 := offR k a0 (by omega)
    have hbef : seg ancB L (pfBefore f aTop ctl L k) f' =
        seg ancB L (pfBefore f' aTop ctl L k) f' := by
      apply seg_congr
      intro l hl
      unfold pfBefore
      split_ifs
      · rfl
      · exact (pfLv_congr_lt hc ha hl).symm
    have step := pfFixStep_run ae dim tape (d + 1) (("s", 0 + k) :: E) args x xa ne ce te k0 k1 k2
      k3 k4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 (hargs k) (hx k)
      (lay.pf (by omega) (by omega)) hk (hxa k) (hne k) (hce k) (hte k) (hk0 k) (hk1 k) (hk2 k)
      (hk3 k) (hk4 k) (hq0 k) (hq1 k) (hq2 k) (hq3 k) (hq4 k) (hr0 k) (hr1 k) (hr2 k) (hr3 k)
      (hr4 k) (by omega) (by omega) lay.a0n (Or.inl (by omega)) (Or.inr lq0) (Or.inr lqn)
      (Or.inl (by omega))
      (fun i hi ↦ by
        rw [hf', pfRecs_off tape k _ (Or.inr (by omega)),
          show cbC + 5 * nb + k * L + i = cbC + 5 * nb + (k * L + i) by omega]
        exact hrec (k * L + i) (by omega)) s' hs' (hws.trans hbef)
    refine step.congr ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) rfl
    · unfold pfLive
      rw [live5_congr tape hr5, live5_congr tape hr5]
    · show _ = _ * sgn (pfSign L aTop ctl a0 cbC nb f TX TY T3 UX UY U3 k)
      unfold pfSign
      rw [par5_congr hr5, par5_congr hr5, ha0, pfLv_congr_lt hc ha (by omega)]
    · show _ = seg ancB L (pfBefore f aTop ctl L (k + 1))
        (seg (cbC + 5 * nb + k * L) (pfT k L)
          (relOut tape (st.pos + relSum (pfCn L nb TX TY T3 UX UY U3) k)) f')
      rw [hps, seg_comm (Or.inr (by omega))]
      apply seg_congr
      intro l hl
      unfold pfBefore
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      exact pfLv_congr_lt hc ha hl
  · -- the start
    rw [hw]
    show _ = seg ancB L (pfBefore f aTop ctl L 0) f
    unfold pfBefore
    rw [ite_eq_left rfl]
  · -- the records of the release are clear
    intro i hi
    rw [pfRecs_off tape (2 ^ L) _ (Or.inr (by omega)),
      show cbC + 5 * nb + 2 ^ L * L + i = cbC + 5 * nb + (2 ^ L * L + i) by omega]
    exact hrec (2 ^ L * L + i) (by omega)
  · -- the chain of the last counter
    show seg ancB L (pfBefore f aTop ctl L (2 ^ L)) _ = _
    apply seg_congr
    intro l hl
    unfold pfBefore
    rw [ite_eq_right (by have := Nat.one_le_two_pow (n := L); omega)]
    exact pfLv_congr_lt (offR _ ctl (by omega)).symm (fun l' _ ↦ (offR _ _ (by omega)).symm) hl
  · -- the sign
    rw [Bool.xor_false]

/-! ## The sign of the repair -/

/-- The chain's prefix is set exactly when the control is set and each address bit is unlike
the counter's bit. -/
theorem pfPre_true {f : Word} {aTop ctl L s : Nat} : ∀ m,
    pfPre f aTop ctl L s m = true ↔
      f ctl = true ∧ ∀ l < m, f (aTop - l) = !s.testBit (L - 1 - l)
  | 0 => by simp [pfPre]
  | m + 1 => by
      rw [pfPre, Bool.and_eq_true, pfPre_true m]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun l hl ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · exact h2 l hl
        · revert h3
          cases f (aTop - l) <;> cases s.testBit (L - 1 - l) <;> simp
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun l hl ↦ h2 l (by omega)⟩, ?_⟩
        rw [h2 m (Nat.lt_succ_self m)]
        cases s.testBit (L - 1 - m) <;> rfl

/-- **The last level of the chain** is set exactly when the control is set and the counter is
`2^L − 1` less the value of the `L` address bits. -/
theorem pfLast_true {f : Word} {aTop ctl L s : Nat} (hL : 1 ≤ L) (hA : L ≤ aTop + 1)
    (hs : s < 2 ^ L) :
    pfLv f aTop ctl L s (L - 1) = true ↔
      f ctl = true ∧ s = 2 ^ L - 1 - regVal (aTop + 1 - L) L f := by
  unfold pfLv
  rw [show L - 1 + 1 = L by omega, pfPre_true L]
  have hv := regVal_lt (aTop + 1 - L) L f
  have hc : 2 ^ L - 1 - s = cmplN L s := by unfold cmplN; rw [Nat.mod_eq_of_lt hs]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h l hl ↦ ?_⟩
  · suffices e : regVal (aTop + 1 - L) L f = 2 ^ L - 1 - s by omega
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < L
    · rw [regVal_testBit _ f hi, hc, testBit_cmplN hi,
        show aTop + 1 - L + i = aTop - (L - 1 - i) by omega, h (L - 1 - i) (by omega),
        show L - 1 - (L - 1 - i) = i by omega]
    · have h2 : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  · have e : regVal (aTop + 1 - L) L f = cmplN L s := by rw [← hc]; omega
    have := regVal_testBit (aTop + 1 - L) (D := L) f (show L - 1 - l < L by omega)
    rw [e, testBit_cmplN (by omega), show aTop + 1 - L + (L - 1 - l) = aTop - l by omega] at this
    exact this.symm

/-- A XOR over a range in which one term at most is set. -/
theorem xorUpTo_single {B : Nat → Bool} {k0 : Nat} :
    ∀ m, (∀ k < m, k ≠ k0 → B k = false) → xorUpTo B m = (decide (k0 < m) && B k0)
  | 0, _ => by simp [xorUpTo]
  | m + 1, h => by
      rw [xorUpTo, xorUpTo_single m (fun k hk hne ↦ h k (by omega) hne)]
      by_cases hm : m = k0
      · subst hm
        simp
      · rw [h m (Nat.lt_succ_self m) hm, Bool.xor_false]
        by_cases hk : k0 < m
        · simp [hk, show k0 < m + 1 by omega]
        · simp [hk, show ¬ k0 < m + 1 by omega]

theorem xorUpTo_false {B : Nat → Bool} : ∀ m, (∀ k < m, B k = false) → xorUpTo B m = false
  | 0, _ => rfl
  | m + 1, h => by
      rw [xorUpTo, xorUpTo_false m (fun k hk ↦ h k (by omega)), h m (Nat.lt_succ_self m)]
      rfl

/-- **The sign of the repair**: over the counter, only the value whose chain matches the address
contributes, so the repair's sign is the control's AND with the five parities of the tables'
entries at the address `regVal a0 (L + 1) f`, its low bit `a0` and its `L` bits above. -/
theorem phaseFix_sign {L aTop ctl a0 cbC nb : Nat} {f : Word} (gx gy g3 : Nat → Nat)
    (hL : 1 ≤ L) (hA : aTop = a0 + L) :
    xorUpTo (pfSign L aTop ctl a0 cbC nb f (fun k ↦ gx (2 * (2 ^ L - 1 - k)))
        (fun k ↦ gy (2 * (2 ^ L - 1 - k))) (fun k ↦ g3 (2 * (2 ^ L - 1 - k)))
        (fun k ↦ gx (2 * (2 ^ L - 1 - k) + 1)) (fun k ↦ gy (2 * (2 ^ L - 1 - k) + 1))
        (fun k ↦ g3 (2 * (2 ^ L - 1 - k) + 1))) (2 ^ L) =
      (f ctl && par5 f cbC nb (gx (regVal a0 (L + 1) f)) (gy (regVal a0 (L + 1) f))
        (g3 (regVal a0 (L + 1) f))) := by
  have hv := regVal_lt (a0 + 1) L f
  have hb : aTop + 1 - L = a0 + 1 := by omega
  have hlast : ∀ k < 2 ^ L, pfLv f aTop ctl L k (L - 1) = true ↔
      f ctl = true ∧ k = 2 ^ L - 1 - regVal (a0 + 1) L f := fun k hk ↦ by
    rw [pfLast_true hL (by omega) hk, hb]
  by_cases hc : f ctl = true
  · rw [xorUpTo_single (k0 := 2 ^ L - 1 - regVal (a0 + 1) L f) (2 ^ L) (fun k hk hne ↦ ?_)]
    · have hk0 : 2 ^ L - 1 - regVal (a0 + 1) L f < 2 ^ L := by
        have := Nat.one_le_two_pow (n := L)
        omega
      have hA0 := (hlast _ hk0).mpr ⟨hc, rfl⟩
      rw [decide_eq_true hk0, Bool.true_and, pfSign, hA0, hc, regVal_low,
        show 2 ^ L - 1 - (2 ^ L - 1 - regVal (a0 + 1) L f) = regVal (a0 + 1) L f by omega]
      cases f a0
      · simp
      · simp [Nat.add_comm 1]
    · have h0 : pfLv f aTop ctl L k (L - 1) = false := by
        cases h : pfLv f aTop ctl L k (L - 1)
        · rfl
        · exact absurd ((hlast k hk).mp h).2 hne
      rw [pfSign, h0]
      rfl
  · have hc' : f ctl = false := by simpa using! hc
    rw [hc', Bool.false_and]
    refine xorUpTo_false (2 ^ L) (fun k hk ↦ ?_)
    have h0 : pfLv f aTop ctl L k (L - 1) = false := by
      cases h : pfLv f aTop ctl L k (L - 1)
      · rfl
      · exact absurd ((hlast k hk).mp h).1 hc
    rw [pfSign, h0]
    rfl

/-- **A cleared register leaves the repair's parity**: when wire `m` of the register holds bit
`m` of `T` under the control `c` and the outcomes are the records from `cbX`, the sign of the
clearing (`Leaves.clearSign`) is `c ∧ recPar …`, the sign the repair applies again. -/
theorem clearSign_recPar {V : Nat → Nat} {base cbX T : Nat} {c : Bool} {o : Nat → Bool}
    {f R : Word} : ∀ n, (∀ m < n, f (V (base + m)) = (c && T.testBit m)) →
      (∀ m < n, o m = R (cbX + m)) → clearSign V base o f n = (c && recPar R cbX T n)
  | 0, _, _ => by simp [clearSign, recPar]
  | n + 1, h1, h2 => by
      rw [clearSign, recPar, clearSign_recPar n (fun m hm ↦ h1 m (by omega))
        (fun m hm ↦ h2 m (by omega)), h1 n (by omega), h2 n (by omega)]
      cases c <;> cases T.testBit n <;> cases R (cbX + n) <;> cases recPar R cbX T n <;> rfl

#verify_clean recPar_congr
#verify_clean parLive_congr
#verify_clean parStep_run
#verify_clean cifParCZ_run
#verify_clean czThen_run
#verify_clean coef5_eq
#verify_clean pfFixStep_run
#verify_clean live5_congr
#verify_clean par5_congr
#verify_clean pfRecs_off
#verify_clean phaseFix_run
#verify_clean pfRecs_point
#verify_clean pfLive_congr
#verify_clean pfPre_true
#verify_clean pfLast_true
#verify_clean xorUpTo_single
#verify_clean phaseFix_sign
#verify_clean clearSign_recPar

end FormalRV.Audit.IonQ.Compilation.Run
