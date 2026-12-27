import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModAdd

/-!
# The masks added to a coordinate, on words

`iqAddMask(neg, wi, cb)` adds the mask of window `wi` (`Rp[wi]`, or `Rn[wi]` when `neg ≠ 0`)
modulo `2^n − K` into the register `[nb + 1, 2·nb + 1)`: the mask is written into the clear
register `[2·nb + 9 + 2·gM, …)` by `X` gates under its bits, added by `iqModAddAt`, and cleared
by the same `X` gates.  The register sizes `nb`, `gM`, `kappa`, `delta` and the modulus' `cc`
are program constants, read from the caller's environment.

* `maskLoop_word`: the `X` gates under the bits of a number `K`, one branch of an `if` on a
  program value: the register `[M, M + n)` XORed by the low bits of `K`;
* `maskVal`: the mask; `addMask_run`: the mask added by the wrap addition, with its sign and
  records; the mask register clear again.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.Symbolic (tableOf)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-- **`X` gates under the bits of `K`**: for `k < n`, `X(M + k)` when bit `k` of `K` is set, the
gate chosen in one branch of an `if`; the register `[M, M + n)` is XORed by the low bits of
`K`. -/
theorem maskLoop_word (d : Nat) (E : VarEnv) (v : String) (top : GExpr) (z p0 p1 : GPred)
    (q0 q1 : GExpr) {n M K : Nat} (hn : top.eval E ae = n)
    (hb : ∀ k, (if z.eval ((v, 0 + k) :: E) ae = true then p0.eval ((v, 0 + k) :: E) ae
      else p1.eval ((v, 0 + k) :: E) ae) = K.testBit k)
    (hq0 : ∀ k, q0.eval ((v, 0 + k) :: E) ae = M + k)
    (hq1 : ∀ k, q1.eval ((v, 0 + k) :: E) ae = M + k) (hM : M + n ≤ dim) (s : WState)
    (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1)
        (.forRange v (.lit 0) top (.ite z (.ite p0 (.X q0) .skip) (.ite p1 (.X q1) .skip))) E
        (fun w ↦ w) s =
      .st (s.setWord (seg M n (fun i ↦ xor (s.word (M + i)) (K.testBit i)) s.word)) := by
  refine forRange_word iqGadgets ae dim true tape d E (fun w ↦ w) s v (.lit 0) top _ n 0 rfl
    (by rw [hn, Nat.zero_add])
    (fun k ↦ seg M k (fun i ↦ xor (s.word (M + i)) (K.testBit i)) s.word)
    (fun k hk s' hs' hw' ↦ ?_) hs (by beta_reduce; rw [seg_zero])
  beta_reduce at hw' ⊢
  have hout : seg M k (fun i ↦ xor (s.word (M + i)) (K.testBit i)) s.word (M + k) =
      s.word (M + k) := seg_out (by omega)
  have hstep : ∀ q : GExpr, q.eval ((v, 0 + k) :: E) ae = M + k →
      (if K.testBit k = true then
        exec iqGadgets ae dim true tape (d + 1) (.X q) ((v, 0 + k) :: E) (fun w ↦ w) s'
        else exec iqGadgets ae dim true tape (d + 1) .skip ((v, 0 + k) :: E) (fun w ↦ w) s') =
        .st (s'.setWord (seg M (k + 1) (fun i ↦ xor (s.word (M + i)) (K.testBit i)) s.word)) := by
    intro q hq
    by_cases hbk : K.testBit k = true
    · rw [ite_eq_left hbk, exec_X iqGadgets ae dim true tape d _ (fun w ↦ w) hs' q
        (by rw [hq]; beta_reduce; omega), hq, hw', hout, ← seg_grow_up, hbk, Bool.xor_true]
    · have hb0 : K.testBit k = false := by simpa using! hbk
      rw [ite_eq_right hbk, exec_skip]
      obtain ⟨c', f', p', pos'⟩ := s'
      cases hs'
      simp only at hw'
      subst hw'
      show WRun.st ⟨c', _, none, pos'⟩ = WRun.st ⟨c', _, none, pos'⟩
      rw [← seg_grow_up, hb0, Bool.xor_false, ← hout, update_self]
  rw [exec_ite]
  by_cases hz : z.eval ((v, 0 + k) :: E) ae = true
  · have hp := hb k
    rw [ite_eq_left hz] at hp
    rw [ite_eq_left hz, exec_ite, hp]
    exact hstep q0 (hq0 k)
  · have hp := hb k
    rw [ite_eq_right hz] at hp
    rw [ite_eq_right hz, exec_ite, hp]
    exact hstep q1 (hq1 k)

/-- The mask of window `wi`: `Rp[wi]`, or `Rn[wi]` when `neg ≠ 0`. -/
noncomputable def maskVal (neg wi : Nat) : Nat :=
  if neg = 0 then tableOf ae "Rp" wi else tableOf ae "Rn" wi

set_option maxHeartbeats 1000000 in
/-- **`iqAddMask(neg, wi, cb)` on words**: on a word with the mask register
`[2·nb + 9 + 2·gM, …)`, the carries and the records clear, the coordinate `T` on
`[nb + 1, 2·nb + 1)` becomes `wrapVal nb kap 0 K (maskVal neg wi) T` with the wrap addition's
sign and records; the mask register is clear again. -/
theorem addMask_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (neg wi cb nb gM kap del K : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [neg, wi, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hnb : (GExpr.var "nb").eval env ae = nb) (hgM : (GExpr.var "gM").eval env ae = gM)
    (hka : (GExpr.var "kappa").eval env ae = kap) (hde : (GExpr.var "delta").eval env ae = del)
    (hcc : (GExpr.var "cc").eval env ae = K) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ nb)
    (hdel : 2 ≤ del) (hdw : del ≤ nb)
    (lay : ModLay nb (nb + kap + del - 1) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) cb dim)
    (T : Nat) (s : WState) (hs : s.pend = none)
    (hM : ∀ i < nb, s.word (2 * nb + 9 + 2 * gM + i) = false)
    (hT : ∀ i < nb, s.word (nb + 1 + i) = T.testBit i)
    (hC : ∀ j < nb, s.word (nb + 7 + 2 * gM + j) = false)
    (hR : ∀ k < nb + kap + del - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 9) (.call "iqAddMask" args (.gen x)) env W s).Is s
      (wrapLive nb kap del tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) ^ (nb + kap + del - 1) *
        sgn (tape (s.pos + 2 * (nb + kap - 2)) &&
          xor (wrapCarry nb 0 (maskVal ae neg wi) T)
            (wrapCmp nb kap del 0 K (maskVal ae neg wi) T)))
      (seg cb (nb + kap + del - 1) (wrapRec nb kap (fun j ↦ tape (s.pos + j)))
        (seg (nb + 1) nb (wrapVal nb kap 0 K (maskVal ae neg wi) T).testBit s.word))
      (2 * (nb + kap + del) - 1) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAddMask" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 8) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  simp [nexpr_eval] at hnb hgM hka hde hcc
  have la := lay.aLt
  have lb := lay.ab
  have lr := lay.ar
  -- the mask written
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word,
      w1 = seg (2 * nb + 9 + 2 * gM) nb (maskVal ae neg wi).testBit s.word := ⟨_, rfl⟩
  have hmask : ∀ k, (if (GPred.isZero (.var "neg")).eval (("k", 0 + k) ::
      (List.zip ["neg", "wi", "cb"] [neg, wi, cb] ++ env)) ae = true then
      (GPred.testBit (.idx "Rp" (.var "wi")) (.var "k")).eval (("k", 0 + k) ::
        (List.zip ["neg", "wi", "cb"] [neg, wi, cb] ++ env)) ae
    else (GPred.testBit (.idx "Rn" (.var "wi")) (.var "k")).eval (("k", 0 + k) ::
        (List.zip ["neg", "wi", "cb"] [neg, wi, cb] ++ env)) ae) =
      (maskVal ae neg wi).testBit k := by
    intro k
    unfold maskVal
    by_cases h0 : neg = 0
    · simp [GPred.eval, nexpr_eval, h0, FormalRV.Symbolic.NExpr.eval_idx]
    · simp [GPred.eval, nexpr_eval, h0, FormalRV.Symbolic.NExpr.eval_idx]
  rw [exec_seq]
  refine WRun.Is.after_word (maskLoop_word ae dim tape (d + 7) _ "k" _ _ _ _ _ _
    (n := nb) (M := 2 * nb + 9 + 2 * gM) (K := maskVal ae neg wi) (by simp [nexpr_eval, hnb])
    hmask (fun k ↦ by simp [nexpr_eval, hnb, hgM]) (fun k ↦ by simp [nexpr_eval, hnb, hgM])
    (by omega) s hs) ?_
  have e1 : seg (2 * nb + 9 + 2 * gM) nb
      (fun i ↦ xor (s.word (2 * nb + 9 + 2 * gM + i)) ((maskVal ae neg wi).testBit i)) s.word =
      w1 := by
    rw [hw1]
    apply seg_congr
    intro i hi
    rw [hM i hi, Bool.false_xor]
  rw [e1]
  -- the addition
  have r1 : ∀ i < nb, w1 (2 * nb + 9 + 2 * gM + i) = (maskVal ae neg wi).testBit i :=
    fun i hi ↦ by rw [hw1, seg_at hi]
  have r2 : ∀ i < nb, w1 (nb + 1 + i) = T.testBit i := fun i hi ↦ by
    rw [hw1, seg_out (by omega)]
    exact hT i hi
  have r3 : ∀ j < nb, w1 (nb + 7 + 2 * gM + j) = false := fun j hj ↦ by
    rw [hw1, seg_out (by have := lay.ac; omega)]
    exact hC j hj
  have r4 : ∀ k < nb + kap + del - 1, w1 (cb + k) = false := fun k hk ↦ by
    rw [hw1, seg_out (by omega)]
    exact hR k hk
  rw [exec_seq]
  refine WRun.Is.then_word (modAddAt_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ nb kap del K cb
    (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) ?_ (fun u ↦ idxVar_eval ae u _) hkap hk hdel
    hdw lay (maskVal ae neg wi) T (s.setWord w1) hs r1 r2 r3 r4) ?_
  · simp [nexpr_eval, hnb, hgM, hka, hde, hcc]
  -- the mask cleared
  rw [maskLoop_word ae dim tape (d + 7) _ "k" _ _ _ _ _ _ (n := nb) (M := 2 * nb + 9 + 2 * gM)
    (K := maskVal ae neg wi) (by simp [nexpr_eval, hnb]) hmask
    (fun k ↦ by simp [nexpr_eval, hnb, hgM]) (fun k ↦ by simp [nexpr_eval, hnb, hgM])
    (by omega) _ rfl]
  congr 2
  show seg (2 * nb + 9 + 2 * gM) nb (fun i ↦ xor (seg cb (nb + kap + del - 1)
      (wrapRec nb kap (fun j ↦ tape (s.pos + j)))
      (seg (nb + 1) nb (wrapVal nb kap 0 K (maskVal ae neg wi) T).testBit w1)
      (2 * nb + 9 + 2 * gM + i)) ((maskVal ae neg wi).testBit i))
    (seg cb (nb + kap + del - 1) (wrapRec nb kap (fun j ↦ tape (s.pos + j)))
      (seg (nb + 1) nb (wrapVal nb kap 0 K (maskVal ae neg wi) T).testBit w1)) = _
  subst hw1
  rw [seg_comm lr, seg_comm lb, seg_idem]
  have h1 : seg (2 * nb + 9 + 2 * gM) nb (fun i ↦ xor (seg cb (nb + kap + del - 1)
      (wrapRec nb kap (fun j ↦ tape (s.pos + j)))
      (seg (nb + 1) nb (wrapVal nb kap 0 K (maskVal ae neg wi) T).testBit
        (seg (2 * nb + 9 + 2 * gM) nb (maskVal ae neg wi).testBit s.word))
      (2 * nb + 9 + 2 * gM + i)) ((maskVal ae neg wi).testBit i)) s.word = s.word := by
    apply seg_self
    intro i hi
    rw [seg_out (by omega), seg_out (by omega), seg_at hi, Bool.xor_self, hM i hi]
  rw [h1]

#verify_clean maskLoop_word
#verify_clean addMask_run

end FormalRV.Audit.IonQ.Compilation.Run
