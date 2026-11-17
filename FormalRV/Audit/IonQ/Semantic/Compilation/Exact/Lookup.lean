import FormalRV.Audit.IonQ.Semantic.Compilation.Callees
import FormalRV.Descent.Passes.Ground.GroundKraus
import FormalRV.QParamSpec.Hoare.KrausWords

/-!
# The lookup on basis words

`iqQrom2(d, n, addrB, ancB, o1, o2, ctl, base, tOff, cb)` writes, under the control `ctl`, the
entries `Tx[tOff + base + a]` and `Ty[tOff + base + a]` into the registers `o1` and `o2`, `a` the
value of the `d` address wires.  At depth `d + 1` it runs the two halves of the table under the
AND of the control and the top address wire, held in an ancilla, then clears the ancilla by an
`X` measurement and repairs the phase at once by a controlled `Z`.

`qrom2_computes`: the command a call of `iqQrom2` lowers to, in the inlined library, computes on
basis words (`Hoare.Computes`): each of its Kraus operators is zero on the words with clear
ancillas and records (`QromPre`), or sends each of them to `(√2/2)^(2^d − 1)` times the word with
the outputs XORed by the entries and the records set to the operator's outcomes (`qromWord`).
The coefficient and the outcomes do not depend on the word: the lookup is exact on every input.

The proof is by induction on the depth, on the callee's regrouped IR:

* `call_body`: the Kraus operators of a lowered call are those of the callee's regrouped IR
  (`GroundKraus.GAt.call_kraus`);
* `leaf_computes`: at depth `0`, the loop over the entries' bits (`ite_cx_inv`: a `CNOT` under a
  compile-time condition);
* at depth `d + 1` the body's leaves lower to known gates, the Hadamard is regrouped with the
  measurement that follows it (`krausList_regroup4`), the uncomputation is `Computes.mbu`, the
  two halves are the induction hypothesis, and `qrom_step_word` is the bookkeeping of the words:
  the ancilla holds the AND when it is measured, so the two signs cancel.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList Computes Word)
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Compilation.Admission
open FormalRV.Symbolic (tableOf)

variable {dim : Nat} (ae : ArrEnv)

/-- **The Kraus operators of a lowered call of the inlined library are those of the callee's
regrouped IR**, lowered at the bound parameter point. -/
theorem call_body {g : String} {as : List GExpr} {env : VarEnv} {C : BaseCom dim}
    (hC : GAt iqInlinedGadgets ae dim env 0 (.call g as MapExpr.idM) C) (hg : isRev g = false)
    {d0 : GadgetDef} (hd : GadgetEnv.find iqInlinedLit g = some d0) :
    ∃ R, dict d0.body = some R ∧ ∃ C' : BaseCom dim,
      GAt iqInlinedGadgets ae dim (d0.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) 0
        (srcL R) C' ∧ krausList C = krausList C' := by
  have hd' : iqInlinedGadgets.find g = some d0 := by rw [inlined_lit]; exact hd
  obtain ⟨⟨R, hR⟩, hshift⟩ := inlined_lib_dicts g d0 hd'
  exact ⟨R, hR, GAt.call_kraus (gadgetsOK_of_b inlined_gadgets_ok) hd' hg hR hshift hC⟩

/-- A `CNOT` under a compile-time condition lowers to the `CNOT`, or to `skip`. -/
theorem ite_cx_inv {gs : GadgetEnv} {env : VarEnv} {p : GPred} {a t : GExpr} {A : BaseCom dim}
    (h : GAt gs ae dim env 0 (.ite p (.CX a t) .skip) A) (ha : a.eval env ae < dim)
    (ht : t.eval env ae < dim) (hat : a.eval env ae ≠ t.eval env ae) :
    A = if p.eval env ae = true then
      Com.embedU (BaseUCom.CNOT (a.eval env ae) (t.eval env ae)) else Com.cskip := by
  have h' := GAt.ite_iff.mp h
  by_cases hp : p.eval env ae = true
  · rw [hp] at h'
    simp only [if_true] at h'
    have e := GAt.toBaseCom_of_check (by simp [check, ha, ht, hat]) h'
    simp [Circ.toBaseCom] at e
    rw [if_pos hp, ← e]
  · have hp' : p.eval env ae = false := by simpa using hp
    rw [hp'] at h'
    simp only [Bool.false_eq_true, if_false] at h'
    rw [if_neg hp, h'.skip_inv]

/-! ## Words -/

/-- The value of the `d` wires from `b` of a word. -/
def bitsVal (f : Word) (b : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => bitsVal f b d + (if f (b + d) = true then 2 ^ d else 0)

/-- Two registers of `n` wires XORed by the low bits of `tx` and `ty` when `c` is set. -/
def xorWord (c : Bool) (o1 o2 n tx ty : Nat) (f : Word) : Word := fun w ↦
  if o1 ≤ w ∧ w < o1 + n then xor (f w) (c && tx.testBit (w - o1))
  else if o2 ≤ w ∧ w < o2 + n then xor (f w) (c && ty.testBit (w - o2))
  else f w

/-- **The lookup on words**: the two output registers XORed by the tables' entries at the address
when the control is set, the lookup's records set to the outcomes `o`. -/
def qromWord (d n addrB o1 o2 ctl base tOff cb : Nat) (o : Nat → Bool) (f : Word) : Word :=
  fun w ↦
    if cb ≤ w ∧ w < cb + (2 ^ d - 1) then o (w - cb)
    else xorWord (f ctl) o1 o2 n (tableOf ae "Tx" (tOff + base + bitsVal f addrB d))
      (tableOf ae "Ty" (tOff + base + bitsVal f addrB d)) f w

/-- The lookup's precondition: its ancillas and its records are clear. -/
def QromPre (d ancB cb : Nat) (f : Word) : Prop :=
  (∀ i < d, f (ancB + i) = false) ∧ ∀ j < 2 ^ d - 1, f (cb + j) = false

/-- The lookup's word off its records and its outputs. -/
theorem qromWord_frame {d n addrB o1 o2 ctl base tOff cb : Nat} (o : Nat → Bool) (f : Word)
    {w : Nat} (hr : ¬ (cb ≤ w ∧ w < cb + (2 ^ d - 1))) (h1 : ¬ (o1 ≤ w ∧ w < o1 + n))
    (h2 : ¬ (o2 ≤ w ∧ w < o2 + n)) :
    qromWord ae d n addrB o1 o2 ctl base tOff cb o f w = f w := by
  simp only [qromWord, xorWord]
  rw [if_neg hr, if_neg h1, if_neg h2]

/-- The value of a register depends on its wires only. -/
theorem bitsVal_congr {f g : Word} {b : Nat} :
    ∀ d, (∀ i < d, f (b + i) = g (b + i)) → bitsVal f b d = bitsVal g b d
  | 0, _ => rfl
  | d + 1, h => by
      simp only [bitsVal]
      rw [bitsVal_congr d (fun i hi ↦ h i (by omega)), h d (by omega)]

/-- **One level of the lookup, on words.**  `g1`: the AND of the control and the top address
wire in the ancilla; `g2`: the half of the table above; `g3`: the ancilla holds the control and
the top wire clear; `g4`: the half below; `g5`: the ancilla holds the AND again.  Then the
ancilla is cleared and its outcome `b` recorded: the word is the lookup's of one more address
wire, the two halves' outcomes and `b` its records. -/
theorem qrom_step_word {e n addrB ancB o1 o2 ctl base tOff cb Q : Nat}
    (ha : addrB + (e + 1) ≤ Q) (hn : ancB + (e + 1) ≤ Q) (hq1 : o1 + n ≤ Q) (hq2 : o2 + n ≤ Q)
    (hc : ctl < Q) (han : addrB + (e + 1) ≤ ancB ∨ ancB + (e + 1) ≤ addrB)
    (hca : ctl < addrB ∨ addrB + (e + 1) ≤ ctl) (hcn : ctl < ancB ∨ ancB + (e + 1) ≤ ctl)
    (hc1 : ctl < o1 ∨ o1 + n ≤ ctl) (hc2 : ctl < o2 ∨ o2 + n ≤ ctl)
    (hn1 : ancB + (e + 1) ≤ o1 ∨ o1 + n ≤ ancB) (hn2 : ancB + (e + 1) ≤ o2 ∨ o2 + n ≤ ancB)
    (hcb : Q ≤ cb) (h1 : addrB + (e + 1) ≤ o1 ∨ o1 + n ≤ addrB)
    (h2 : addrB + (e + 1) ≤ o2 ∨ o2 + n ≤ addrB) (h12 : o1 + n ≤ o2 ∨ o2 + n ≤ o1)
    (f : Word) (fanc : f (ancB + e) = false) (oa ob : Nat → Bool) (b : Bool)
    (g1 g2 g3 g4 g5 : Word)
    (hg1 : g1 = update f (ancB + e) (xor (f (ancB + e)) (f ctl && f (addrB + e))))
    (hg2 : g2 = qromWord ae e n addrB o1 o2 (ancB + e) (base + 2 ^ e) tOff cb oa g1)
    (hg3 : g3 = update g2 (ancB + e) (xor (g2 (ancB + e)) (g2 ctl)))
    (hg4 : g4 = qromWord ae e n addrB o1 o2 (ancB + e) base tOff (cb + 2 ^ e - 1) ob g3)
    (hg5 : g5 = update g4 (ancB + e) (xor (g4 (ancB + e)) (g4 ctl))) :
    g5 (ancB + e) = (f ctl && f (addrB + e)) ∧ g5 ctl = f ctl ∧
      g5 (addrB + e) = f (addrB + e) ∧
      ∀ w, update (update g5 (ancB + e) false) (cb + 2 ^ (e + 1) - 2) b w =
        qromWord ae (e + 1) n addrB o1 o2 ctl base tOff cb
          (fun j ↦ if j < 2 ^ e - 1 then oa j
            else if j < 2 ^ (e + 1) - 2 then ob (j - (2 ^ e - 1)) else b) f w := by
  have hpw : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, Nat.mul_comm]
  have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have a1 : g1 (ancB + e) = (f ctl && f (addrB + e)) := by
    rw [hg1, update_eq, fanc, Bool.false_xor]
  have n1 : ∀ w, w ≠ ancB + e → g1 w = f w := fun w hw ↦ by rw [hg1, update_neq _ _ _ _ hw]
  have n2 : ∀ w, ¬ (cb ≤ w ∧ w < cb + (2 ^ e - 1)) → ¬ (o1 ≤ w ∧ w < o1 + n) →
      ¬ (o2 ≤ w ∧ w < o2 + n) → g2 w = g1 w := fun w x y z ↦ by
    rw [hg2]
    exact qromWord_frame ae _ _ x y z
  have n3 : ∀ w, w ≠ ancB + e → g3 w = g2 w := fun w hw ↦ by rw [hg3, update_neq _ _ _ _ hw]
  have n4 : ∀ w, ¬ (cb + 2 ^ e - 1 ≤ w ∧ w < cb + 2 ^ e - 1 + (2 ^ e - 1)) →
      ¬ (o1 ≤ w ∧ w < o1 + n) → ¬ (o2 ≤ w ∧ w < o2 + n) → g4 w = g3 w := fun w x y z ↦ by
    rw [hg4]
    exact qromWord_frame ae _ _ x y z
  have n5 : ∀ w, w ≠ ancB + e → g5 w = g4 w := fun w hw ↦ by rw [hg5, update_neq _ _ _ _ hw]
  -- a wire below the records, not the ancilla and off the outputs, is kept
  have keep : ∀ w, w < Q → w ≠ ancB + e → ¬ (o1 ≤ w ∧ w < o1 + n) → ¬ (o2 ≤ w ∧ w < o2 + n) →
      g1 w = f w ∧ g2 w = f w ∧ g3 w = f w ∧ g4 w = f w ∧ g5 w = f w := by
    intro w hw hwa x y
    have r1 := n1 w hwa
    have r2 := (n2 w (by omega) x y).trans r1
    have r3 := (n3 w hwa).trans r2
    have r4 := (n4 w (by omega) x y).trans r3
    exact ⟨r1, r2, r3, r4, (n5 w hwa).trans r4⟩
  have kc := keep ctl hc (by omega) (by omega) (by omega)
  have kt := keep (addrB + e) (by omega) (by omega) (by omega) (by omega)
  have a2 : g2 (ancB + e) = (f ctl && f (addrB + e)) :=
    (n2 _ (by omega) (by omega) (by omega)).trans a1
  have a3 : g3 (ancB + e) = xor (f ctl && f (addrB + e)) (f ctl) := by
    rw [hg3, update_eq, a2, kc.2.1]
  have a4 : g4 (ancB + e) = xor (f ctl && f (addrB + e)) (f ctl) :=
    (n4 _ (by omega) (by omega) (by omega)).trans a3
  have a5 : g5 (ancB + e) = (f ctl && f (addrB + e)) := by
    rw [hg5, update_eq, a4, kc.2.2.2.1]
    cases f ctl <;> cases f (addrB + e) <;> rfl
  have bv1 : bitsVal g1 addrB e = bitsVal f addrB e := bitsVal_congr e fun i hi ↦
    (keep (addrB + i) (by omega) (by omega) (by omega) (by omega)).1
  have bv3 : bitsVal g3 addrB e = bitsVal f addrB e := bitsVal_congr e fun i hi ↦
    (keep (addrB + i) (by omega) (by omega) (by omega) (by omega)).2.2.1
  have idx : tOff + (base + 2 ^ e) + bitsVal f addrB e =
      tOff + base + (bitsVal f addrB e + 2 ^ e) := by omega
  refine ⟨a5, kc.2.2.2.2, kt.2.2.2.2, fun w ↦ ?_⟩
  by_cases hwr : w = cb + 2 ^ (e + 1) - 2
  · subst hwr
    rw [update_eq]
    simp only [qromWord]
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [update_neq _ _ _ _ hwr]
    by_cases hwa : w = ancB + e
    · subst hwa
      rw [update_eq, qromWord_frame ae _ _ (by omega) (by omega) (by omega)]
      exact fanc.symm
    · rw [update_neq _ _ _ _ hwa, n5 w hwa]
      by_cases hb1 : cb ≤ w ∧ w < cb + (2 ^ e - 1)
      · rw [n4 w (by omega) (by omega) (by omega), n3 w hwa, hg2]
        simp only [qromWord]
        rw [if_pos hb1, if_pos (by omega), if_pos (by omega)]
      · by_cases hb2 : cb + 2 ^ e - 1 ≤ w ∧ w < cb + 2 ^ e - 1 + (2 ^ e - 1)
        · rw [hg4]
          simp only [qromWord]
          rw [if_pos hb2, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
          congr 1
          omega
        · by_cases ho1 : o1 ≤ w ∧ w < o1 + n
          · have e4 : g4 w = xor (g3 w) (g3 (ancB + e) &&
                (tableOf ae "Tx" (tOff + base + bitsVal g3 addrB e)).testBit (w - o1)) := by
              rw [hg4]
              simp only [qromWord, xorWord]
              rw [if_neg hb2, if_pos ho1]
            have e2 : g2 w = xor (g1 w) (g1 (ancB + e) &&
                (tableOf ae "Tx" (tOff + (base + 2 ^ e) + bitsVal g1 addrB e)).testBit
                  (w - o1)) := by
              rw [hg2]
              simp only [qromWord, xorWord]
              rw [if_neg hb1, if_pos ho1]
            rw [e4, n3 w hwa, e2, n1 w hwa, a3, a1, bv3, bv1, idx]
            simp only [qromWord, xorWord, bitsVal]
            rw [if_neg (by omega), if_pos ho1]
            cases f ctl <;> cases f (addrB + e) <;> simp
          · by_cases ho2 : o2 ≤ w ∧ w < o2 + n
            · have e4 : g4 w = xor (g3 w) (g3 (ancB + e) &&
                  (tableOf ae "Ty" (tOff + base + bitsVal g3 addrB e)).testBit (w - o2)) := by
                rw [hg4]
                simp only [qromWord, xorWord]
                rw [if_neg hb2, if_neg ho1, if_pos ho2]
              have e2 : g2 w = xor (g1 w) (g1 (ancB + e) &&
                  (tableOf ae "Ty" (tOff + (base + 2 ^ e) + bitsVal g1 addrB e)).testBit
                    (w - o2)) := by
                rw [hg2]
                simp only [qromWord, xorWord]
                rw [if_neg hb1, if_neg ho1, if_pos ho2]
              rw [e4, n3 w hwa, e2, n1 w hwa, a3, a1, bv3, bv1, idx]
              simp only [qromWord, xorWord, bitsVal]
              rw [if_neg (by omega), if_neg ho1, if_pos ho2]
              cases f ctl <;> cases f (addrB + e) <;> simp
            · rw [n4 w hb2 ho1 ho2, n3 w hwa, n2 w hb1 ho1 ho2, n1 w hwa,
                qromWord_frame ae _ _ (by omega) ho1 ho2]

/-! ## The leaves: the table's entry written under the control -/

/-- The loop of the lookup's leaf: bit `k` of the two entries, each a `CNOT` from the control
when the bit is set. -/
theorem leaf_computes {n o1 o2 ctl : Nat} (hctl : ctl < dim) (ho1 : o1 + n ≤ dim)
    (ho2 : o2 + n ≤ dim) (hc1 : Off ctl o1 n) (hc2 : Off ctl o2 n) (h12 : Disj o1 n o2 n)
    (tx ty : Nat) (X : Nat → BaseCom dim)
    (hX : ∀ k < n, X k =
      Com.useq (if tx.testBit k = true then Com.embedU (BaseUCom.CNOT ctl (o1 + k)) else Com.cskip)
        (if ty.testBit k = true then Com.embedU (BaseUCom.CNOT ctl (o2 + k)) else Com.cskip)) :
    ∀ m ≤ n, Computes ((List.range m).foldl (fun acc k ↦ Com.useq acc (X k)) Com.cskip)
      (fun _ ↦ True) Unit (fun _ _ ↦ 1) (fun _ f ↦ xorWord (f ctl) o1 o2 m tx ty f) := by
  unfold Off at hc1 hc2
  unfold Disj at h12
  intro m
  induction m with
  | zero =>
      intro _
      refine Computes.skip.relabel (fun _ h ↦ h) fun _ ↦ Or.inr ⟨(), fun f _ ↦ ⟨rfl, fun w _ ↦ ?_⟩⟩
      simp only [xorWord]
      rw [if_neg (by omega), if_neg (by omega)]
  | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hX m (by omega)]
      have hXm := Computes.useq (P := fun _ ↦ True) (Q := fun _ ↦ True)
        (Computes.condCNOT (tx.testBit m) hctl (by omega : o1 + m < dim) (by omega))
        (Computes.condCNOT (ty.testBit m) hctl (by omega : o2 + m < dim) (by omega))
        (fun _ _ _ _ ↦ trivial)
      refine (Computes.useq (ih (by omega)) hXm (fun _ _ _ _ ↦ trivial)).relabel (fun _ h ↦ h)
        fun _ ↦ Or.inr ⟨(), fun f _ ↦ ⟨by simp, fun w _ ↦ ?_⟩⟩
      have g_ctl : xorWord (f ctl) o1 o2 m tx ty f ctl = f ctl := by
        simp only [xorWord]
        rw [if_neg (by omega), if_neg (by omega)]
      have g_1 : xorWord (f ctl) o1 o2 m tx ty f (o1 + m) = f (o1 + m) := by
        simp only [xorWord]
        rw [if_neg (by omega), if_neg (by omega)]
      have g_2 : xorWord (f ctl) o1 o2 m tx ty f (o2 + m) = f (o2 + m) := by
        simp only [xorWord]
        rw [if_neg (by omega), if_neg (by omega)]
      show update (update (xorWord (f ctl) o1 o2 m tx ty f) (o1 + m) _) (o2 + m) _ w = _
      rw [g_1, g_ctl, update_neq _ _ _ _ (by omega : o2 + m ≠ o1 + m),
        update_neq _ _ _ _ (by omega : ctl ≠ o1 + m), g_2, g_ctl]
      by_cases hw2 : w = o2 + m
      · subst hw2
        rw [update_eq]
        simp only [xorWord]
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      · rw [update_neq _ _ _ _ hw2]
        by_cases hw1 : w = o1 + m
        · subst hw1
          rw [update_eq]
          simp only [xorWord]
          rw [if_pos (by omega), Nat.add_sub_cancel_left]
        · rw [update_neq _ _ _ _ hw1]
          simp only [xorWord]
          split_ifs <;> first | rfl | omega

/-! ## The lookup -/

set_option maxHeartbeats 4000000 in
/-- **The lookup computes on words**: each Kraus operator of the command a call of `iqQrom2`
lowers to is zero on the words with clear ancillas and records, or sends each of them to
`(√2/2)^(2^d − 1)` times the word with the outputs XORed by the tables' entries at the address
under the control and the records set to the operator's outcomes. -/
theorem qrom2_computes (Q D : Nat) (hD : D ≤ dim) :
    ∀ (d : Nat) (env : VarEnv) (as : List GExpr) (n addrB ancB o1 o2 ctl base tOff cb : Nat),
      as.map (fun e ↦ e.eval env ae) = [d, n, addrB, ancB, o1, o2, ctl, base, tOff, cb] →
      preQrom Q D d n addrB ancB o1 o2 ctl cb → Disj addrB d o1 n → Disj addrB d o2 n →
      Disj o1 n o2 n →
      ∀ C : BaseCom dim, GAt iqInlinedGadgets ae dim env 0 (.call "iqQrom2" as MapExpr.idM) C →
        Computes C (QromPre d ancB cb) (Nat → Bool)
          (fun _ _ ↦ (Real.sqrt 2 / 2 : ℂ) ^ (2 ^ d - 1))
          (qromWord ae d n addrB o1 o2 ctl base tOff cb) := by
  intro d
  induction d with
  | zero =>
    intro env as n addrB ancB o1 o2 ctl base tOff cb has hpre h1 h2 h12 C hC
    obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqInlinedLit "iqQrom2" = some d0 := ⟨_, rfl⟩
    obtain ⟨R, hR, C', hC', hk⟩ := call_body ae hC (by decide) hd0
    simp only [iqInlinedLit, GadgetEnv.find, List.find?] at hd0
    simp at hd0
    subst hd0
    simp [dict, fuse] at hR
    subst hR
    refine Computes.of_kraus hk ?_
    simp only [has] at hC'
    simp only [srcL, srcI, callSrc, shiftOf] at hC'
    have hC1 := GAt.ite_iff.mp hC'
    simp only [preQrom, Disj, Off] at hpre h1 h2 h12
    obtain ⟨ha, hn, hq1, hq2, hc, han, hca, hcn, hc1, hc2, hn1, hn2, hcb, hcD⟩ := hpre
    have hp : GPred.eval (["d", "n", "addrB", "ancB", "o1", "o2", "ctl", "base", "tOff", "cb"].zip
        [0, n, addrB, ancB, o1, o2, ctl, base, tOff, cb] ++ env) ae
        (GPred.nonzero (Symbolic.NExpr.var "d")) = false := by
      simp [GPred.eval, nexpr_eval]
    rw [hp] at hC1
    simp only [Bool.false_eq_true, if_false] at hC1
    obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp hC1
    have hn0 : (Symbolic.NExpr.var "n").eval
        (["d", "n", "addrB", "ancB", "o1", "o2", "ctl", "base", "tOff", "cb"].zip
          [0, n, addrB, ancB, o1, o2, ctl, base, tOff, cb] ++ env) ae -
        (Symbolic.NExpr.lit 0).eval
          (["d", "n", "addrB", "ancB", "o1", "o2", "ctl", "base", "tOff", "cb"].zip
            [0, n, addrB, ancB, o1, o2, ctl, base, tOff, cb] ++ env) ae = n := by
      simp [nexpr_eval]
    rw [hn0] at hX ⊢
    have hXk : ∀ k < n, X k =
        Com.useq (if (tableOf ae "Tx" (tOff + base)).testBit k = true then
            Com.embedU (BaseUCom.CNOT ctl (o1 + k)) else Com.cskip)
          (if (tableOf ae "Ty" (tOff + base)).testBit k = true then
            Com.embedU (BaseUCom.CNOT ctl (o2 + k)) else Com.cskip) := by
      intro k hk
      obtain ⟨A, B, hA, hB, e⟩ := (hX k hk).seq_inv
      have eA := ite_cx_inv ae hA (by simp [nexpr_eval]; omega) (by simp [nexpr_eval]; omega)
        (by simp [nexpr_eval]; omega)
      have eB := ite_cx_inv ae hB (by simp [nexpr_eval]; omega) (by simp [nexpr_eval]; omega)
        (by simp [nexpr_eval]; omega)
      rw [e, eA, eB]
      simp only [GPred.eval, Symbolic.NExpr.eval_idx]
      simp [nexpr_eval]
    have hpow : 1 ≤ 2 ^ 0 := Nat.one_le_two_pow
    refine (leaf_computes (by omega) (by omega) (by omega) hc1 hc2 h12 _ _ X hXk n le_rfl).relabel
      (fun _ _ ↦ trivial) fun _ ↦ Or.inr ⟨fun _ ↦ false, fun f _ ↦ ⟨by simp, fun w _ ↦ ?_⟩⟩
    simp only [qromWord, bitsVal]
    rw [if_neg (by simp)]
    rfl
  | succ e ih =>
    intro env as n addrB ancB o1 o2 ctl base tOff cb has hpre h1 h2 h12 C hC
    obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqInlinedLit "iqQrom2" = some d0 := ⟨_, rfl⟩
    obtain ⟨R, hR, C', hC', hk⟩ := call_body ae hC (by decide) hd0
    simp only [iqInlinedLit, GadgetEnv.find, List.find?] at hd0
    simp at hd0
    subst hd0
    simp [dict, fuse] at hR
    subst hR
    refine Computes.of_kraus hk ?_
    simp only [has] at hC'
    simp only [srcL, srcI, callSrc, shiftOf] at hC'
    have hC1 := GAt.ite_iff.mp hC'
    simp only [preQrom, Disj, Off] at hpre h1 h2 h12
    obtain ⟨ha, hn, hq1, hq2, hc, han, hca, hcn, hc1, hc2, hn1, hn2, hcb, hcD⟩ := hpre
    have hpw : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, Nat.mul_comm]
    have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hp : GPred.eval (["d", "n", "addrB", "ancB", "o1", "o2", "ctl", "base", "tOff", "cb"].zip
        [e + 1, n, addrB, ancB, o1, o2, ctl, base, tOff, cb] ++ env) ae
        (GPred.nonzero (Symbolic.NExpr.var "d")) = true := by
      simp [GPred.eval, nexpr_eval]
    rw [hp] at hC1
    simp only [if_true] at hC1
    obtain ⟨A1, T1, hA1, hT1, rfl⟩ := hC1.seq_inv
    obtain ⟨A2, T2, hA2, hT2, rfl⟩ := hT1.seq_inv
    obtain ⟨A3, T3, hA3, hT3, rfl⟩ := hT2.seq_inv
    obtain ⟨A4, T4, hA4, hT4, rfl⟩ := hT3.seq_inv
    obtain ⟨A5, T5, hA5, hT5, rfl⟩ := hT4.seq_inv
    obtain ⟨A6, A7, hA6, hA7, rfl⟩ := hT5.seq_inv
    obtain ⟨A5a, A5b, hA5a, hA5b, rfl⟩ := hA5.seq_inv
    obtain ⟨B7, hB7, e7⟩ := GAt.cif_iff.mp hA7
    obtain ⟨B7a, B7b, hB7a, hB7b, rfl⟩ := hB7.seq_inv
    have e1 := GAt.toBaseCom_of_check (by simp [check, nexpr_eval]; omega) hA1
    have e3 := GAt.toBaseCom_of_check (by simp [check, nexpr_eval]; omega) hA3
    have e5a := GAt.toBaseCom_of_check (by simp [check, nexpr_eval]; omega) hA5a
    have e5b := GAt.toBaseCom_of_check (by simp [check, nexpr_eval]; omega) hA5b
    have e6 := GAt.measure_inv hA6
    have e7a := GAt.unique hB7a (GAt_leaf _ rfl)
    have e7b := GAt.toBaseCom_of_check (by simp [check, nexpr_eval]; omega) hB7b
    simp [Circ.toBaseCom, nexpr_eval] at e1 e3 e5a e5b e7b
    simp [nexpr_eval] at e6 e7
    simp [leafCom, nexpr_eval] at e7a
    subst e1 e3 e5a e5b e7b
    subst e6 e7a e7
    -- the Hadamard goes with the measurement
    refine Computes.of_kraus (kEq_congr.seq (kEq_congr.refl _) (kEq_congr.seq (kEq_congr.refl _)
      (kEq_congr.seq (kEq_congr.refl _) (kEq_congr.seq (kEq_congr.refl _)
        (krausList_regroup4 _ _ _ _))))) ?_
    -- the two halves
    have I2 := ih _ _ n addrB ancB o1 o2 (ancB + e) (base + 2 ^ e) tOff cb (by simp [nexpr_eval])
      (by simp only [preQrom, Disj, Off]; omega) (by simp only [Disj]; omega)
      (by simp only [Disj]; omega) (by simp only [Disj]; omega) A2 hA2
    have I4 := ih _ _ n addrB ancB o1 o2 (ancB + e) base tOff (cb + 2 ^ e - 1)
      (by simp [nexpr_eval]) (by simp only [preQrom, Disj, Off]; omega)
      (by simp only [Disj]; omega) (by simp only [Disj]; omega) (by simp only [Disj]; omega)
      A4 hA4
    -- the body, from its end
    have S6 := Computes.mbu (dim := dim) (q := ancB + e)
      (k := cb + 2 ^ (e + 1) - 2) (a := ctl) (t := addrB + e) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have S5 := Computes.useq
      (Computes.CNOT (P := fun f : Word ↦ f (cb + 2 ^ (e + 1) - 2) = false) (a := ctl)
        (t := ancB + e) (by omega) (by omega) (by omega)) S6
      (fun _ f hf _ ↦ by
        beta_reduce
        rw [update_neq _ _ _ _ (by omega)]
        exact hf)
    have S4 := Computes.useq
      (I4.mono (P' := fun f : Word ↦ QromPre e ancB (cb + 2 ^ e - 1) f ∧
        f (cb + 2 ^ (e + 1) - 2) = false) (fun _ h ↦ h.1)) S5
      (fun o f hf _ ↦ by
        beta_reduce
        rw [qromWord_frame ae _ _ (by omega) (by omega) (by omega)]
        exact hf.2)
    have S3 := Computes.useq
      (Computes.CNOT (P := fun f : Word ↦ QromPre e ancB (cb + 2 ^ e - 1) f ∧
        f (cb + 2 ^ (e + 1) - 2) = false) (a := ctl) (t := ancB + e) (by omega) (by omega)
        (by omega)) S4
      (fun _ f hf _ ↦ by
        beta_reduce
        unfold QromPre at hf ⊢
        refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
        · rw [update_neq _ _ _ _ (by omega)]
          exact hf.1.1 i hi
        · rw [update_neq _ _ _ _ (by omega)]
          exact hf.1.2 j hj
        · rw [update_neq _ _ _ _ (by omega)]
          exact hf.2)
    have S2 := Computes.useq
      (I2.mono (P' := fun f : Word ↦ QromPre e ancB cb f ∧ QromPre e ancB (cb + 2 ^ e - 1) f ∧
        f (cb + 2 ^ (e + 1) - 2) = false) (fun _ h ↦ h.1)) S3
      (fun o f hf _ ↦ by
        beta_reduce
        unfold QromPre at hf ⊢
        refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
        · rw [qromWord_frame ae _ _ (by omega) (by omega) (by omega)]
          exact hf.2.1.1 i hi
        · rw [qromWord_frame ae _ _ (by omega) (by omega) (by omega)]
          exact hf.2.1.2 j hj
        · rw [qromWord_frame ae _ _ (by omega) (by omega) (by omega)]
          exact hf.2.2)
    have S1 := Computes.useq
      (Computes.CCX (P := QromPre (e + 1) ancB cb) (a := ctl) (b := addrB + e) (t := ancB + e)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) S2
      (fun _ f hf _ ↦ by
        beta_reduce
        unfold QromPre at hf ⊢
        refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
        · rw [update_neq _ _ _ _ (by omega)]
          exact hf.1 i (by omega)
        · rw [update_neq _ _ _ _ (by omega)]
          exact hf.2 j (by omega)
        · rw [update_neq _ _ _ _ (by omega)]
          exact hf.1 i (by omega)
        · rw [update_neq _ _ _ _ (by omega)]
          have h := hf.2 (2 ^ e - 1 + j) (by omega)
          rwa [show cb + (2 ^ e - 1 + j) = cb + 2 ^ e - 1 + j by omega] at h
        · rw [update_neq _ _ _ _ (by omega)]
          have h := hf.2 (2 ^ (e + 1) - 2) (by omega)
          rwa [show cb + (2 ^ (e + 1) - 2) = cb + 2 ^ (e + 1) - 2 by omega] at h)
    refine S1.relabel (fun _ h ↦ h) fun o ↦ ?_
    obtain ⟨⟨⟩, oa, ⟨⟩, ob, ⟨⟩, b⟩ := o
    refine Or.inr ⟨fun j ↦ if j < 2 ^ e - 1 then oa j
      else if j < 2 ^ (e + 1) - 2 then ob (j - (2 ^ e - 1)) else b, fun f hf ↦ ?_⟩
    obtain ⟨k5a, k5c, k5t, kw⟩ := qrom_step_word ae (Q := Q) (base := base) (tOff := tOff) ha hn
      hq1 hq2 hc han hca hcn hc1 hc2 hn1 hn2 hcb h1 h2 h12 f (hf.1 e (by omega)) oa ob b
      _ _ _ _ _ rfl rfl rfl rfl rfl
    refine ⟨?_, fun w _ ↦ kw w⟩
    beta_reduce
    rw [k5a, k5c, k5t]
    have hk : 2 ^ (e + 1) - 1 = (2 ^ e - 1) + (2 ^ e - 1) + 1 := by omega
    rw [hk, pow_add, pow_add, pow_one]
    cases b <;> cases f ctl <;> cases f (addrB + e) <;> simp <;> ring

#verify_clean call_body
#verify_clean leaf_computes
#verify_clean qrom_step_word
#verify_clean qrom2_computes

end FormalRV.Audit.IonQ.Compilation.Exact
