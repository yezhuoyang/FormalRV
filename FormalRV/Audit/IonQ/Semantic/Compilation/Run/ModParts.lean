import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Parts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareSub
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.AddMask

/-!
# The modular gadgets of the point addition, as parts

The point addition `iqAffineAdd` is a chain of calls on shared carries and one region of
records, each call on its own slot.  This module states each modular call of the chain as a
part (`Run/Parts`): its description, its change of the data (a register written from the
registers it reads), the words on which it leaves no sign, and its records.

* `regVal_off`: a register off the records reads alike on words that agree off the records, so
  a register written from registers is a change off the records (`Frame.offRec_seg`);
* `addAtPart`, `modAddAt_runs`: `iqModAddAt`, no sign when the wrap addition's comparison is
  its carry;
* `subAtDesc`, `subAtPart`, `subAt_runs`: `iqModSubAt`, the complement, the wrap addition and
  the complement;
* `negDesc`, `negPart`, `negAt_runs`: `iqModNegAt`, no sign;
* `maskPart`, `addMask_runs`: `iqAddMask`, on words with the mask register clear;
* `sqSubPart`, `squareSub_runs`: `iqSquareSub`, on words with its scratch registers clear.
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

/-! ## A register written from registers -/

/-- A register off the records reads alike on words that agree off the records. -/
theorem regVal_off {aB n cb0 rw : Nat} (ha : Disj aB n cb0 rw) {R R' : Word}
    (h : ∀ v, v < cb0 ∨ cb0 + rw ≤ v → R v = R' v) : regVal aB n R = regVal aB n R' :=
  regVal_congr fun i hi ↦ h _ (by unfold Disj at ha; omega)

/-! ## The modular addition -/

/-- The change of the data by `iqModAddAt`: the target `[bB, bB + n)` becomes `wrapVal` of the
two registers. -/
def addAtX (n kap K aB bB : Nat) (R : Word) : Word :=
  seg bB n (wrapVal n kap 0 K (regVal aB n R) (regVal bB n R)).testBit R

/-- **`iqModAddAt` as a part**: no sign when the wrap addition's comparison is its carry. -/
def addAtPart (n kap del K aB bB : Nat) : Part :=
  ⟨wrapDesc tape n kap del, addAtX n kap K aB bB,
    fun T ↦ wrapOk n kap del 0 K (regVal aB n T) (regVal bB n T), n + kap + del - 1⟩

set_option maxHeartbeats 1000000 in
/-- **`iqModAddAt` is the part `addAtPart`** from its record wire. -/
theorem modAddAt_runs (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del K cb aB bB cB cw cb0 rw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, del, K, cb, aB, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (lay : ModLay n (n + kap + del - 1) aB bB cB cb dim)
    (hcw : n ≤ cw) (hbc : Disj bB n cB cw) (har : Disj aB n cb0 rw) (hbr : Disj bB n cb0 rw) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (d + 7) (.call "iqModAddAt" args (.gen x)) env W)
      (addAtPart tape n kap del K aB bB) := by
  have lar := lay.ar
  have lbr := lay.br
  refine ⟨fun _ _ ↦ rfl, wrapDesc_fits tape n kap del, ?_, ?_, ?_⟩
  · exact (offRec_seg (a := fun R ↦ (wrapVal n kap 0 K (regVal aB n R) (regVal bB n R)).testBit)
      hbr fun R R' h _ _ ↦ by beta_reduce; rw [regVal_off har h, regVal_off hbr h] :
      OffRec cb0 rw (addAtX n kap K aB bB))
  · intro R u h1 h2
    exact seg_out (by unfold Disj at hbc; omega)
  · intro t T hi ht hT hhi hP
    have hhi' : cb + (n + kap + del - 1) ≤ hi := hhi
    have hle := hT.le
    have e1 : regVal aB n t.word = regVal aB n T := regVal_off har hT.eq
    have e2 : regVal bB n t.word = regVal bB n T := regVal_off hbr hT.eq
    have hP' : wrapOk n kap del 0 K (regVal aB n t.word) (regVal bB n t.word) := by
      rw [e1, e2]
      exact hP
    have h := modAddAt_run ae dim tape d env W args x n kap del K cb aB bB cB hargs hW hkap hk
      hdel hdw lay (regVal aB n t.word) (regVal bB n t.word) t ht
      (fun i hi' ↦ (regVal_testBit _ t.word hi').symm)
      (fun i hi' ↦ (regVal_testBit _ t.word hi').symm) (fun j hj ↦ hT.car j (by omega))
      (fun k hk' ↦ hT.clr _ (by omega) (by omega))
    refine Shaped.word (Shaped.of_is h (wrapDesc tape n kap del t.pos cb) Iff.rfl
      (by rw [sgn_wrapOk hP', mul_one]; rfl) rfl) ?_
    show _ = addAtX n kap K aB bB
      (seg cb (n + kap + del - 1) (wrapRec n kap (fun j ↦ tape (t.pos + j))) t.word)
    unfold addAtX
    rw [regVal_congr (b := aB) (g' := t.word) fun i hi' ↦ seg_out (by omega),
      regVal_congr (b := bB) (g' := t.word) fun i hi' ↦ seg_out (by omega), seg_comm lbr]

/-! ## The modular subtraction -/

/-- The description of `iqModSubAt`: the complement's `kap − 1` releases, the wrap addition,
the complement's `kap − 1` releases again. -/
def subAtDesc (n kap del : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨(∀ k < kap - 1, tape (p + 2 * k + 1) = tape (p + 2 * k)) ∧
      wrapLive n kap del tape (p + 2 * (kap - 1)) ∧
      ∀ k < kap - 1, tape (p + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k + 1) =
        tape (p + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k),
    n + 3 * kap + del - 3, 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * (kap - 1),
    n + 3 * kap + del - 3,
    fun R ↦ seg (cb + n + 2 * kap + del - 2) (kap - 1)
      (fun k ↦ tape (p + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k))
      (seg (cb + kap - 1) (n + kap + del - 1)
        (wrapRec n kap (fun j ↦ tape (p + 2 * (kap - 1) + j)))
        (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R))⟩

theorem subAtDesc_fits (n kap del : Nat) (hkap : 1 ≤ kap) :
    Desc.Fits (subAtDesc tape n kap del) := fun p cb ↦ by
  show RecT cb (n + 3 * kap + del - 3) (fun R ↦ seg (cb + n + 2 * kap + del - 2) (kap - 1)
    (fun k ↦ tape (p + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k))
    (seg (cb + kap - 1) (n + kap + del - 1)
      (wrapRec n kap (fun j ↦ tape (p + 2 * (kap - 1) + j)))
      (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R)))
  exact RecT.comp (RecT.ofSeg (cb := cb) (tot := n + 3 * kap + del - 3)
      (b := cb + n + 2 * kap + del - 2) (m := kap - 1) _ (by omega) (by omega))
    (RecT.comp (RecT.ofSeg (cb := cb) (tot := n + 3 * kap + del - 3) (b := cb + kap - 1)
        (m := n + kap + del - 1) _ (by omega) (by omega))
      (RecT.ofSeg (cb := cb) (tot := n + 3 * kap + del - 3) (b := cb) (m := kap - 1) _
        (Nat.le_refl _) (by omega)))

/-- The change of the data by `iqModSubAt`: the target becomes `subVal` of the two registers. -/
def subAtX (n kap K aB bB : Nat) (R : Word) : Word :=
  seg bB n (subVal n kap K (regVal aB n R) (regVal bB n R)).testBit R

/-- **`iqModSubAt` as a part**: no sign when the wrap addition's comparison is its carry. -/
def subAtPart (n kap del K aB bB : Nat) : Part :=
  ⟨subAtDesc tape n kap del, subAtX n kap K aB bB,
    fun T ↦ wrapOk n kap del 0 K (regVal aB n T) (complVal n kap K (regVal bB n T)),
    n + 3 * kap + del - 3⟩

set_option maxHeartbeats 1000000 in
/-- **`iqModSubAt` is the part `subAtPart`** from its record wire. -/
theorem subAt_runs (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del K cb aB bB cB cw cb0 rw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, del, K, cb, aB, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (lay : ModLay n (n + 3 * kap + del - 3) aB bB cB cb dim)
    (hcw : n ≤ cw) (hbc : Disj bB n cB cw) (har : Disj aB n cb0 rw) (hbr : Disj bB n cb0 rw) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (d + 7) (.call "iqModSubAt" args (.gen x)) env W)
      (subAtPart tape n kap del K aB bB) := by
  have lar := lay.ar
  have lbr := lay.br
  refine ⟨fun _ _ ↦ rfl, subAtDesc_fits tape n kap del (by omega), ?_, ?_, ?_⟩
  · exact (offRec_seg (a := fun R ↦ (subVal n kap K (regVal aB n R) (regVal bB n R)).testBit)
      hbr fun R R' h _ _ ↦ by beta_reduce; rw [regVal_off har h, regVal_off hbr h] :
      OffRec cb0 rw (subAtX n kap K aB bB))
  · intro R u h1 h2
    exact seg_out (by unfold Disj at hbc; omega)
  · intro t T hi ht hT hhi hP
    have hhi' : cb + (n + 3 * kap + del - 3) ≤ hi := hhi
    have hle := hT.le
    have e1 : regVal aB n t.word = regVal aB n T := regVal_off har hT.eq
    have e2 : regVal bB n t.word = regVal bB n T := regVal_off hbr hT.eq
    have hP' : wrapOk n kap del 0 K (regVal aB n t.word)
        (complVal n kap K (regVal bB n t.word)) := by
      rw [e1, e2]
      exact hP
    have h := subAt_run ae dim tape d env W args x n kap del K cb aB bB cB hargs hW hkap hk
      hdel hdw lay (regVal aB n t.word) (regVal bB n t.word) t ht
      (fun i hi' ↦ (regVal_testBit _ t.word hi').symm)
      (fun i hi' ↦ (regVal_testBit _ t.word hi').symm) (fun j hj ↦ hT.car j (by omega))
      (fun k hk' ↦ hT.clr _ (by omega) (by omega))
    refine Shaped.word (Shaped.of_is h (subAtDesc tape n kap del t.pos cb) Iff.rfl
      (by rw [sgn_wrapOk hP', mul_one]; rfl) rfl) ?_
    obtain ⟨F, hF⟩ : ∃ F : Word, F = (subAtDesc tape n kap del t.pos cb).F t.word := ⟨_, rfl⟩
    have hFo : ∀ u, u < cb ∨ cb + (n + 3 * kap + del - 3) ≤ u → F u = t.word u := fun u hu ↦ by
      rw [hF]
      exact ((subAtDesc_fits tape n kap del (by omega)) t.pos cb).off t.word u hu
    have r1 : regVal aB n F = regVal aB n t.word := regVal_congr fun i hi' ↦ hFo _ (by omega)
    have r2 : regVal bB n F = regVal bB n t.word := regVal_congr fun i hi' ↦ hFo _ (by omega)
    show _ = subAtX n kap K aB bB ((subAtDesc tape n kap del t.pos cb).F t.word)
    rw [← hF]
    unfold subAtX
    rw [r1, r2, hF]
    unfold subAtDesc
    dsimp only
    rw [seg_comm (show cb + (kap - 1) ≤ bB ∨ bB + n ≤ cb by omega),
      seg_comm (show cb + kap - 1 + (n + kap + del - 1) ≤ bB ∨ bB + n ≤ cb + kap - 1 by omega),
      seg_comm (show cb + n + 2 * kap + del - 2 + (kap - 1) ≤ bB ∨
        bB + n ≤ cb + n + 2 * kap + del - 2 by omega)]

/-! ## The modular negation -/

/-- The description of `iqModNegAt`: the complement's `kap − 1` releases, then the ladder's
`tau − 1`. -/
def negDesc (kap tau : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨(∀ k < kap - 1, tape (p + 2 * k + 1) = tape (p + 2 * k)) ∧
      ∀ k < tau - 1, tape (p + 2 * (kap - 1) + 2 * k + 1) = tape (p + 2 * (kap - 1) + 2 * k),
    kap + tau - 2, 2 * (kap - 1) + 2 * (tau - 1), kap + tau - 2,
    fun R ↦ seg (cb + kap - 1) (tau - 1) (fun k ↦ tape (p + 2 * (kap - 1) + 2 * k))
      (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R)⟩

theorem negDesc_fits (kap tau : Nat) (hkap : 1 ≤ kap) (htau : 1 ≤ tau) :
    Desc.Fits (negDesc tape kap tau) :=
  fun p cb ↦ by
    show RecT cb (kap + tau - 2) (fun R ↦ seg (cb + kap - 1) (tau - 1)
      (fun k ↦ tape (p + 2 * (kap - 1) + 2 * k)) (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R))
    exact RecT.comp (RecT.ofSeg (cb := cb) (tot := kap + tau - 2) (b := cb + kap - 1)
        (m := tau - 1) _ (by omega) (by omega))
      (RecT.ofSeg (cb := cb) (tot := kap + tau - 2) (b := cb) (m := kap - 1) _ (Nat.le_refl _)
        (by omega))

/-- The change of the data by `iqModNegAt`: the register becomes `negVal` of itself. -/
def negX (n kap tau K bB : Nat) (R : Word) : Word :=
  seg bB n (negVal n kap tau K (regVal bB n R)).testBit R

/-- **`iqModNegAt` as a part**: it never leaves a sign. -/
def negPart (n kap tau K bB : Nat) : Part :=
  ⟨negDesc tape kap tau, negX n kap tau K bB, fun _ ↦ True, kap + tau - 2⟩

set_option maxHeartbeats 1000000 in
/-- **`iqModNegAt` is the part `negPart`** from its record wire. -/
theorem negAt_runs (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap tau K cb aB bB cB cw cb0 rw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, tau, K, cb, aB, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : 2 * kap ≤ n)
    (htau : 3 ≤ tau) (htn : tau + 1 ≤ n) (hb : bB + n ≤ dim) (hc : cB + n ≤ dim)
    (hr : cb + (kap + tau - 2) ≤ dim) (hbcn : bB + n ≤ cB ∨ cB + n ≤ bB)
    (hbrl : bB + n ≤ cb ∨ cb + (kap + tau - 2) ≤ bB)
    (hcrl : cB + n ≤ cb ∨ cb + (kap + tau - 2) ≤ cB)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0)
    (hcw : n ≤ cw) (hbc : Disj bB n cB cw) (hbr : Disj bB n cb0 rw) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (d + 6) (.call "iqModNegAt" args (.gen x)) env W)
      (negPart tape n kap tau K bB) := by
  refine ⟨fun _ _ ↦ rfl, negDesc_fits tape kap tau (by omega) (by omega), ?_, ?_, ?_⟩
  · exact (offRec_seg (a := fun R ↦ (negVal n kap tau K (regVal bB n R)).testBit) hbr
      fun R R' h _ _ ↦ by beta_reduce; rw [regVal_off hbr h] : OffRec cb0 rw (negX n kap tau K bB))
  · intro R u h1 h2
    exact seg_out (by unfold Disj at hbc; omega)
  · intro t T hi ht hT hhi _
    have hhi' : cb + (kap + tau - 2) ≤ hi := hhi
    have hle := hT.le
    have h := negAt_run ae dim tape d env W args x n kap tau K cb aB bB cB hargs hW hkap hkn htau
      htn hb hc hr hbcn hbrl hcrl hP (regVal bB n t.word) t ht
      (fun i hi' ↦ (regVal_testBit _ t.word hi').symm) (fun j hj ↦ hT.car j (by omega))
      (fun k hk' ↦ hT.clr _ (by omega) (by omega))
    refine Shaped.word (Shaped.of_is h (negDesc tape kap tau t.pos cb) Iff.rfl rfl rfl) ?_
    obtain ⟨F, hF⟩ : ∃ F : Word, F = (negDesc tape kap tau t.pos cb).F t.word := ⟨_, rfl⟩
    have hFo : ∀ u, u < cb ∨ cb + (kap + tau - 2) ≤ u → F u = t.word u := fun u hu ↦ by
      rw [hF]
      exact ((negDesc_fits tape kap tau (by omega) (by omega)) t.pos cb).off t.word u hu
    have r1 : regVal bB n F = regVal bB n t.word := regVal_congr fun i hi' ↦ hFo _ (by omega)
    show _ = negX n kap tau K bB ((negDesc tape kap tau t.pos cb).F t.word)
    rw [← hF]
    unfold negX
    rw [r1, hF]
    unfold negDesc
    dsimp only
    rw [seg_comm (show cb + (kap - 1) ≤ bB ∨ bB + n ≤ cb by omega),
      seg_comm (show cb + kap - 1 + (tau - 1) ≤ bB ∨ bB + n ≤ cb + kap - 1 by omega)]

/-! ## The masks -/

/-- The change of the data by `iqAddMask(neg, wi, cb)`: the coordinate on `[nb + 1, 2·nb + 1)`
becomes `wrapVal` of the mask and the coordinate. -/
def maskX (nb kap K M : Nat) (R : Word) : Word :=
  seg (nb + 1) nb (wrapVal nb kap 0 K M (regVal (nb + 1) nb R)).testBit R

/-- **`iqAddMask` as a part**: on words with the mask register clear, no sign when the wrap
addition's comparison is its carry. -/
noncomputable def maskPart (neg wi nb gM kap del K : Nat) : Part :=
  ⟨wrapDesc tape nb kap del, maskX nb kap K (maskVal ae neg wi),
    fun T ↦ (∀ i < nb, T (2 * nb + 9 + 2 * gM + i) = false) ∧
      wrapOk nb kap del 0 K (maskVal ae neg wi) (regVal (nb + 1) nb T), nb + kap + del - 1⟩

set_option maxHeartbeats 1000000 in
/-- **`iqAddMask` is the part `maskPart`** from its record wire. -/
theorem addMask_runs (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (neg wi cb nb gM kap del K cB cw cb0 rw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [neg, wi, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hnb : (GExpr.var "nb").eval env ae = nb) (hgM : (GExpr.var "gM").eval env ae = gM)
    (hka : (GExpr.var "kappa").eval env ae = kap) (hde : (GExpr.var "delta").eval env ae = del)
    (hcc : (GExpr.var "cc").eval env ae = K) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ nb)
    (hdel : 2 ≤ del) (hdw : del ≤ nb) (hcB : cB = nb + 7 + 2 * gM)
    (lay : ModLay nb (nb + kap + del - 1) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) cb dim)
    (hcw : nb ≤ cw) (hbc : Disj (nb + 1) nb cB cw) (hMr : Disj (2 * nb + 9 + 2 * gM) nb cb0 rw)
    (hbr : Disj (nb + 1) nb cb0 rw) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (d + 9) (.call "iqAddMask" args (.gen x)) env W)
      (maskPart ae tape neg wi nb gM kap del K) := by
  subst hcB
  have lbr := lay.br
  refine ⟨fun _ _ ↦ rfl, wrapDesc_fits tape nb kap del, ?_, ?_, ?_⟩
  · exact (offRec_seg (a := fun R ↦
      (wrapVal nb kap 0 K (maskVal ae neg wi) (regVal (nb + 1) nb R)).testBit) hbr
      fun R R' h _ _ ↦ by beta_reduce; rw [regVal_off hbr h] :
      OffRec cb0 rw (maskX nb kap K (maskVal ae neg wi)))
  · intro R u h1 h2
    exact seg_out (by unfold Disj at hbc; omega)
  · intro t T hi ht hT hhi hP
    have hhi' : cb + (nb + kap + del - 1) ≤ hi := hhi
    have hle := hT.le
    obtain ⟨hM, hok⟩ := hP
    have e2 : regVal (nb + 1) nb t.word = regVal (nb + 1) nb T := regVal_off hbr hT.eq
    have hok' : wrapOk nb kap del 0 K (maskVal ae neg wi) (regVal (nb + 1) nb t.word) := by
      rw [e2]
      exact hok
    have h := addMask_run ae dim tape d env W args x neg wi cb nb gM kap del K hargs hW hnb hgM
      hka hde hcc hkap hk hdel hdw lay (regVal (nb + 1) nb t.word) t ht
      (fun i hi' ↦ (hT.eq _ (by unfold Disj at hMr; omega)).trans (hM i hi'))
      (fun i hi' ↦ (regVal_testBit _ t.word hi').symm) (fun j hj ↦ hT.car j (by omega))
      (fun k hk' ↦ hT.clr _ (by omega) (by omega))
    refine Shaped.word (Shaped.of_is h (wrapDesc tape nb kap del t.pos cb) Iff.rfl
      (by rw [sgn_wrapOk hok', mul_one]; rfl) rfl) ?_
    show _ = maskX nb kap K (maskVal ae neg wi)
      (seg cb (nb + kap + del - 1) (wrapRec nb kap (fun j ↦ tape (t.pos + j))) t.word)
    unfold maskX
    rw [regVal_congr (b := nb + 1) (g := seg cb (nb + kap + del - 1)
        (wrapRec nb kap (fun j ↦ tape (t.pos + j))) t.word) (g' := t.word)
        fun i hi' ↦ seg_out (by omega), seg_comm lbr]

/-! ## The square-subtract -/

/-- The change of the data by `iqSquareSub`: the target becomes `squareSubVal` of the argument
on `n + 1` wires and the target. -/
def sqSubX (sg t : Nat → Nat) (n kap K gw hw rr xB tB : Nat) (R : Word) : Word :=
  seg tB n (squareSubVal sg t n kap K gw hw rr (regVal xB (n + 1) R) (regVal tB n R)).testBit R

/-- **`iqSquareSub` as a part**: on words with its scratch registers clear, no sign when every
wrap addition's comparison is its carry. -/
def sqSubPart (sg t : Nat → Nat) (n kap del K gw hw rr xB pB vB tB zB gB hB vw zw : Nat) :
    Part :=
  ⟨squareSubDesc tape sg t n kap del gw hw rr, sqSubX sg t n kap K gw hw rr xB tB,
    fun T ↦ (∀ j < 2, T (pB + j) = false) ∧ (∀ i < vw, T (vB + i) = false) ∧
      (∀ k < zw, T (zB + k) = false) ∧ (∀ i < gw, T (gB + i) = false) ∧
      (∀ i < hw, T (hB + i) = false) ∧
      squareSubOk sg t n kap del K gw hw rr (regVal xB (n + 1) T) (regVal tB n T),
    squareSubK n kap del gw hw rr⟩

set_option maxHeartbeats 2000000 in
/-- **`iqSquareSub` is the part `sqSubPart`** from its record wire. -/
theorem squareSub_runs (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n kap del rr K gw hw xB pB vB tB cB zB gB hB cb vw cw zw cb0 rw : Nat)
    (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, rr, K, gw, hw, xB, pB, vB, tB, cB, zB, gB, hB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hn : n / 2 + n / 2 = n) (hh : 2 ≤ n / 2) (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2)
    (hdel : 2 ≤ del) (hdh : del ≤ n / 2) (htn : ∀ k < 5, t k + (n + 2 - n / 2 + rr) ≤ n)
    (hkw : ∀ k < 5, kap ≤ n - t k) (hdw : ∀ k < 5, del ≤ n - t k) (hth : ∀ k < 5, t k ≤ hw)
    (hhw : 2 ≤ hw) (hdg : ∀ k < 5, hw + t k ≤ gw) (hgw : ∀ k < 5, 2 ≤ gw - t k)
    (hgr : gw + rr ≤ n) (hvw : n + 2 ≤ vw) (hcw : n ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (hzw3 : gw ≤ zw)
    (L : SSLay n vw cw zw gw hw (squareSubK n kap del gw hw rr) xB pB vB tB cB zB gB hB cb dim)
    (hxr : Disj xB (n + 1) cb0 rw) (hpr : Disj pB 2 cb0 rw) (hvr : Disj vB vw cb0 rw)
    (htr : Disj tB n cb0 rw) (hzr : Disj zB zw cb0 rw) (hgr' : Disj gB gw cb0 rw)
    (hhr : Disj hB hw cb0 rw) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 11) (.call "iqSquareSub" args (.gen x)) env W)
      (sqSubPart tape sg t n kap del K gw hw rr xB pB vB tB zB gB hB vw zw) := by
  have hgw0 := hgw 0 (by omega)
  have lxR := L.xR
  have ltR := L.tR
  refine ⟨fun _ _ ↦ rfl, squareSubDesc_fits tape sg t n kap del gw hw rr hkap (by omega), ?_, ?_,
    ?_⟩
  · exact (offRec_seg (a := fun R ↦ (squareSubVal sg t n kap K gw hw rr (regVal xB (n + 1) R)
      (regVal tB n R)).testBit) htr fun R R' h _ _ ↦ by
        beta_reduce
        rw [regVal_off hxr h, regVal_off htr h] :
      OffRec cb0 rw (sqSubX sg t n kap K gw hw rr xB tB))
  · intro R u h1 h2
    exact seg_out (by have := L.tC; unfold Disj at this; omega)
  · intro t' T hi ht hT hhi hP
    have hhi' : cb + squareSubK n kap del gw hw rr ≤ hi := hhi
    have hle := hT.le
    obtain ⟨hp, hv, hz, hg, hh', hok⟩ := hP
    have e1 : regVal xB (n + 1) t'.word = regVal xB (n + 1) T := regVal_off hxr hT.eq
    have e2 : regVal tB n t'.word = regVal tB n T := regVal_off htr hT.eq
    have hok' : squareSubOk sg t n kap del K gw hw rr (regVal xB (n + 1) t'.word)
        (regVal tB n t'.word) := by
      rw [e1, e2]
      exact hok
    have h := squareSub_run ae dim tape dp env W args x n kap del rr K gw hw xB pB vB tB cB zB gB
      hB cb vw cw zw (squareSubK n kap del gw hw rr) sg t hargs hW hE0 hE1 hE2 hE3 hE4 hD0 hD1
      hD2 hD3 hD4 hn hh hkap hkh hdel hdh htn hkw hdw hth hhw hdg hgw hgr hvw hcw hzw1 hzw2 hzw3
      (Nat.le_refl _) L (regVal xB (n + 1) t'.word) (regVal tB n t'.word) t' ht
      (fun i hi' ↦ (regVal_testBit _ t'.word hi').symm)
      (fun j hj ↦ (hT.eq _ (by unfold Disj at hpr; omega)).trans (hp j hj))
      (fun i hi' ↦ (hT.eq _ (by unfold Disj at hvr; omega)).trans (hv i hi'))
      (fun i hi' ↦ (regVal_testBit _ t'.word hi').symm) (fun j hj ↦ hT.car j hj)
      (fun k hk ↦ (hT.eq _ (by unfold Disj at hzr; omega)).trans (hz k hk))
      (fun i hi' ↦ (hT.eq _ (by unfold Disj at hgr'; omega)).trans (hg i hi'))
      (fun i hi' ↦ (hT.eq _ (by unfold Disj at hhr; omega)).trans (hh' i hi'))
      (fun k hk ↦ hT.clr _ (by omega) (by omega)) hok'
    refine Shaped.word h ?_
    obtain ⟨F, hF⟩ : ∃ F : Word,
        F = (squareSubDesc tape sg t n kap del gw hw rr t'.pos cb).F t'.word := ⟨_, rfl⟩
    have hFo : ∀ u, u < cb ∨ cb + squareSubK n kap del gw hw rr ≤ u → F u = t'.word u :=
      fun u hu ↦ by
        rw [hF]
        exact ((squareSubDesc_fits tape sg t n kap del gw hw rr hkap (by omega)) t'.pos cb).off
          t'.word u hu
    have r1 : regVal xB (n + 1) F = regVal xB (n + 1) t'.word :=
      regVal_congr fun i hi' ↦ hFo _ (by unfold Disj at lxR; omega)
    have r2 : regVal tB n F = regVal tB n t'.word :=
      regVal_congr fun i hi' ↦ hFo _ (by unfold Disj at ltR; omega)
    show _ = sqSubX sg t n kap K gw hw rr xB tB
      ((squareSubDesc tape sg t n kap del gw hw rr t'.pos cb).F t'.word)
    rw [← hF]
    unfold sqSubX
    rw [r1, r2]

#verify_clean modAddAt_runs
#verify_clean subAtDesc_fits
#verify_clean subAt_runs
#verify_clean negDesc_fits
#verify_clean negAt_runs
#verify_clean addMask_runs
#verify_clean squareSub_runs

end FormalRV.Audit.IonQ.Compilation.Run
