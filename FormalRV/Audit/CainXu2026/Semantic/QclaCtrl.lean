/-
  FormalRV.Audit.CainXu2026.Semantic.QclaCtrl — the CONTROLLED in-place adder.

      gadget qclaCtrlInPlace[…](n, lg, qc, qa, qb, st, qz, qx, qm, qcat):
        qclaFanout(n, qc, qcat)              qcat ⟵ n copies of the control bit `d`
        qclaMask(n, qcat, qa, st, qm)        qm   ⟵ d · u
        qclaInPlace(n, lg, qm, qb, st, qz, qx)    qb ⟵ (v + d·u) mod 2ⁿ
        qclaMask(n, qcat, qa, st, qm)        qm   ⟵ 0   (the mask is an involution)
        qclaFanoutInv(n, qc, qcat)           qcat ⟵ 0

  ★★ THIS IS THE ROW THE BASE GENERALISATION WAS FOR.  `qclaInPlace` runs on `qm`/`qb`/`qz`/`qx`
  while THREE more bands stand by — `qc`, `qcat` and the original `qa` — so `inPlaceGate_action`
  is usable here only because `cmpEnc0`/`cmpEnc1` now sit on an arbitrary base.

  ⚠ THE FAN-OUT IS A **TREE**, NOT A CASCADE: `CX(qc, qcat)` then `CX(qcat + (k−1)/2, qcat + k)`.
  Each cell READS AN EARLIER TARGET, so it is not a `cxLevel` (whose controls are disjoint from
  its targets) and its `_at` is not pointwise — it is a filled-prefix invariant.

  ⚠ `Semantic/Fanout.lean` ALREADY PROVES `qclaFanout`'s OWN ROW, at the `Com`-fold level.  That
  form cannot be composed into a bigger gadget (it is stated about the fanout row's own encoding),
  so this file adds the `Gate`-level twin.  ★ When `Fanout.lean` is next touched, its
  `qclaFanout_lower` should be DERIVED from `qclaFanout_lower_gate` rather than kept in parallel —
  the same note `QclaBands`'s `qclaInitP_lower` carries.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaCarry

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusCarryTree
open FormalRV.QParamSpec.CorpusCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.BQAlgo

/-! ## §1 THE FAN-OUT TREE, AS A `Gate`

⚠ THE CELL READS AN EARLIER TARGET.  `cxLevel`'s five facts all assume controls and targets are
disjoint families; here cell `j` drives `qcat + (j+1)` from `qcat + j/2`, which an earlier cell
wrote.  So the invariant is not "each target is xored" but **"after `m` trips the prefix
`0 … m` is filled"**, and it is proved by an induction whose step needs `j/2 ≤ j`. -/

def fanCell (qcat : Nat) (j : Nat) : Gate := Gate.CX (qcat + j / 2) (qcat + (j + 1))

def fanTree (qcat : Nat) (m : Nat) : Gate := ascGate (fanCell qcat) m

theorem fanTree_succ (qcat m : Nat) :
    fanTree qcat (m + 1) = Gate.seq (fanTree qcat m) (fanCell qcat m) := rfl

theorem fanTree_off (qcat : Nat) (f : BasisFn) (w : Nat) :
    ∀ m, (∀ j, j < m → w ≠ qcat + (j + 1)) →
      Gate.applyNat (fanTree qcat m) f w = f w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hw
      rw [fanTree_succ]
      show update (Gate.applyNat (fanTree qcat M) f) (qcat + (M + 1)) _ w = _
      rw [update_neq _ _ _ _ (hw M (by omega)), ih (fun j hj => hw j (by omega))]

/-- ★★★★★★ **THE TREE INVARIANT: `m` TRIPS FILL THE PREFIX `0 … m`.**

⚠ The step reads cell `M/2`, which is inside the prefix precisely because `M/2 ≤ M` — that is the
whole reason a `(k−1)/2` tree works at all, and it is the one arithmetic fact here. -/
theorem fanTree_fill (qcat : Nat) (d : Bool) (f : BasisFn) (hf0 : f (qcat + 0) = d) :
    ∀ m, (∀ j, j < m → f (qcat + (j + 1)) = false) →
      ∀ i, i ≤ m → Gate.applyNat (fanTree qcat m) f (qcat + i) = d := by
  intro m
  induction m with
  | zero => intro _ i hi; rw [show i = 0 from by omega]; exact hf0
  | succ M ih =>
      intro hzero i hi
      rw [fanTree_succ]
      show update (Gate.applyNat (fanTree qcat M) f) (qcat + (M + 1)) _ _ = _
      by_cases hiM : i = M + 1
      · subst hiM
        rw [update_eq,
          fanTree_off qcat f (qcat + (M + 1)) M (fun j hj => by omega),
          hzero M (by omega), Bool.false_xor,
          show qcat + M / 2 = qcat + (M / 2) from rfl,
          ih (fun j hj => hzero j (by omega)) (M / 2) (by omega)]
      · rw [update_neq _ _ _ _ (by omega),
          ih (fun j hj => hzero j (by omega)) i (by omega)]

/-- ★ A SINGLE `CX` IS AN INVOLUTION as long as its control is not its target.  ⚠ The corpus had
    this only at the LEVEL (`cxLevel_involutive`), which carries a cross-index disjointness
    hypothesis a lone gate does not need. -/
theorem cx_involutive (c tt : Nat) (hct : c ≠ tt) (f : BasisFn) :
    Gate.applyNat (Gate.CX c tt) (Gate.applyNat (Gate.CX c tt) f) = f := by
  funext w
  show update (update f tt (xor (f tt) (f c))) tt
      (xor (update f tt (xor (f tt) (f c)) tt) (update f tt (xor (f tt) (f c)) c)) w = f w
  rw [update_eq, update_neq _ _ _ _ hct]
  by_cases hw : w = tt
  · subst hw
    rw [update_eq]
    cases f w <;> cases f c <;> rfl
  · rw [update_neq _ _ _ _ hw, update_neq _ _ _ _ hw]

/-- ★ …and for the tree the side condition is `j/2 ≠ j + 1`, which is free. -/
theorem fanCell_involutive (qcat j : Nat) (f : BasisFn) :
    Gate.applyNat (fanCell qcat j) (Gate.applyNat (fanCell qcat j) f) = f :=
  cx_involutive _ _ (by have : j / 2 ≤ j := Nat.div_le_self j 2; omega) f

/-- ⚠ the artifact's `if k ≠ 0` guard: cell `0` of the INVERSE loop contributes nothing, so the
    inverse family is the forward family SHIFTED. -/
noncomputable def fanInvCell (qcat : Nat) : Nat → Gate
  | 0     => Gate.I
  | k + 1 => fanCell qcat k

noncomputable def fanoutGate (n qc qcat : Nat) : Gate :=
  Gate.seq (Gate.CX qc qcat) (fanTree qcat (n - 1))

noncomputable def fanoutInvGate (n qc qcat : Nat) : Gate :=
  Gate.seq (downGate (fanInvCell qcat) Gate.I n) (Gate.CX qc qcat)

theorem applyNat_fanInv_eq (qcat m : Nat) (f : BasisFn) :
    Gate.applyNat (downGate (fanInvCell qcat) Gate.I (m + 1)) f
      = Gate.applyNat (downGate (fanCell qcat) Gate.I m) f := by
  have hfam : (fun k => fanInvCell qcat (k + 1)) = fanCell qcat := by funext k; rfl
  rw [downGate_succ_outer (fanInvCell qcat) m Gate.I, hfam]
  rfl

/-- ★★★★★★ **`qclaFanoutInv` UNDOES `qclaFanout`, ON EVERY STATE** — and says nothing about `d`.

⚠⚠ `qc ≠ qcat` IS LOAD-BEARING AND IS EASY TO MISS.  `CX q q` is NOT an involution in this model:
`applyNat` writes `update f q (xor (f q) (f q))`, i.e. it CLEARS the wire, and clearing twice is
still cleared.  The block's `requires` supplies it as the `i = 0` instance of
`∀ i < n . qc ≠ qcat + i`. -/
theorem fanoutInv_cancels (n qc qcat : Nat) (hn : 0 < n) (hqc : qc ≠ qcat) (f : BasisFn) :
    Gate.applyNat (fanoutInvGate n qc qcat) (Gate.applyNat (fanoutGate n qc qcat) f) = f := by
  show Gate.applyNat (Gate.CX qc qcat)
      (Gate.applyNat (downGate (fanInvCell qcat) Gate.I n)
        (Gate.applyNat (fanTree qcat (n - 1)) (Gate.applyNat (Gate.CX qc qcat) f))) = f
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m from rfl, applyNat_fanInv_eq qcat m _, fanTree,
    downGate_ascGate_cancel (fanCell qcat) (fun k g => fanCell_involutive qcat k g) m _]
  exact cx_involutive qc qcat hqc f


/-! ## §2 WHAT THE TREE DOES TO A BAND — fill, and clear

⚠⚠ THE TWO DIRECTIONS PEEL AT OPPOSITE ENDS, AND ONLY ONE PEEL RULE IS USABLE FOR EACH.
`ascGate` peels its LAST cell (`fanTree_succ`), which is what "fills the prefix" wants.  The
descending loop must peel its FIRST-APPLIED cell, index `m` — and `downGate_succ_outer` peels the
LAST-applied one, index `0`, which is the wrong end.  `applyNat_downGate_seed` is what gives the
other peel: `downGate gt I (m+1)` IS `downGate gt I m` after `gt m`. -/

theorem downFan_off (qcat : Nat) :
    ∀ m (f : BasisFn) (w : Nat), (∀ j, j < m → w ≠ qcat + (j + 1)) →
      Gate.applyNat (downGate (fanCell qcat) Gate.I m) f w = f w := by
  intro m
  induction m with
  | zero => intro f w _; rfl
  | succ M ih =>
      intro f w hw
      show Gate.applyNat (downGate (fanCell qcat) (Gate.seq Gate.I (fanCell qcat M)) M) f w = _
      rw [applyNat_downGate_seed (fanCell qcat) M _ f,
        ih (Gate.applyNat (Gate.seq Gate.I (fanCell qcat M)) f) w
          (fun j hj => hw j (by omega))]
      show update f (qcat + (M + 1)) _ w = _
      exact update_neq _ _ _ _ (hw M (by omega))

/-- ★★★★★★ **THE DESCENDING TREE CLEARS A BAND THAT IS UNIFORMLY `d`** — every cell but the root.

★ It never mentions `d` twice: cell `j` reads `qcat + j/2`, which is still `d` because the loop
runs DOWNWARD and `j/2 ≤ j`, so `d ⊕ d = false`. -/
theorem downFan_clear (qcat : Nat) (d : Bool) :
    ∀ m (f : BasisFn), (∀ i, i ≤ m → f (qcat + i) = d) →
      ∀ i, i ≤ m → Gate.applyNat (downGate (fanCell qcat) Gate.I m) f (qcat + i)
        = (if i = 0 then d else false) := by
  intro m
  induction m with
  | zero =>
      intro f hf i hi
      rw [show i = 0 from by omega, if_pos rfl]
      exact hf 0 (by omega)
  | succ M ih =>
      intro f hf i hi
      show Gate.applyNat (downGate (fanCell qcat) (Gate.seq Gate.I (fanCell qcat M)) M) f _ = _
      rw [applyNat_downGate_seed (fanCell qcat) M _ f]
      set g : BasisFn := Gate.applyNat (Gate.seq Gate.I (fanCell qcat M)) f with hg
      have hgval : g = update f (qcat + (M + 1)) false := by
        rw [hg]
        show update f (qcat + (M + 1)) (xor (f (qcat + (M + 1))) (f (qcat + M / 2))) = _
        rw [hf (M + 1) (by omega), hf (M / 2) (by have := Nat.div_le_self M 2; omega)]
        cases d <;> rfl
      have hglow : ∀ k, k ≤ M → g (qcat + k) = d := by
        intro k hk
        rw [hgval, update_neq _ _ _ _ (by omega)]
        exact hf k (by omega)
      rcases Nat.lt_or_ge i (M + 1) with hi' | hi'
      · exact ih g hglow i (by omega)
      · rw [show i = M + 1 from by omega,
          downFan_off qcat M g (qcat + (M + 1)) (fun j hj => by omega),
          hgval, update_eq, if_neg (by omega)]

/-! ### §2a THE TWO WHOLE GADGETS, ON A BAND -/

theorem fanoutGate_off (n qc qcat : Nat) (hn : 0 < n) (f : BasisFn) (w : Nat)
    (hw : ∀ i, i < n → w ≠ qcat + i) :
    Gate.applyNat (fanoutGate n qc qcat) f w = f w := by
  show Gate.applyNat (fanTree qcat (n - 1)) (Gate.applyNat (Gate.CX qc qcat) f) w = _
  rw [fanTree_off qcat _ w (n - 1) (fun j hj => hw (j + 1) (by omega))]
  show update f qcat _ w = _
  exact update_neq _ _ _ _ (by have := hw 0 (by omega); omega)

/-- ★★★★★★ **THE FAN-OUT FILLS ITS BAND WITH THE CONTROL BIT.** -/
theorem fanoutGate_fill (n qc qcat : Nat) (hn : 0 < n) (f : BasisFn)
    (hqc : ∀ i, i < n → qc ≠ qcat + i)
    (hz : ∀ i, i < n → f (qcat + i) = false) :
    ∀ i, i < n → Gate.applyNat (fanoutGate n qc qcat) f (qcat + i) = f qc := by
  intro i hi
  show Gate.applyNat (fanTree qcat (n - 1)) (Gate.applyNat (Gate.CX qc qcat) f) _ = _
  set g : BasisFn := Gate.applyNat (Gate.CX qc qcat) f with hg
  have hgval : g = update f qcat (f qc) := by
    rw [hg]
    show update f qcat (xor (f qcat) (f qc)) = _
    rw [show f qcat = f (qcat + 0) from by rw [Nat.add_zero], hz 0 hn, Bool.false_xor]
  have hg0 : g (qcat + 0) = f qc := by rw [hgval, Nat.add_zero, update_eq]
  have hgz : ∀ j, j < n - 1 → g (qcat + (j + 1)) = false := by
    intro j hj
    rw [hgval, update_neq _ _ _ _ (by omega)]
    exact hz (j + 1) (by omega)
  exact fanTree_fill qcat (f qc) g hg0 (n - 1) hgz i (by omega)

theorem fanoutInvGate_off (n qc qcat : Nat) (hn : 0 < n) (f : BasisFn) (w : Nat)
    (hw : ∀ i, i < n → w ≠ qcat + i) :
    Gate.applyNat (fanoutInvGate n qc qcat) f w = f w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show Gate.applyNat (Gate.CX qc qcat)
      (Gate.applyNat (downGate (fanInvCell qcat) Gate.I (m + 1)) f) w = _
  rw [applyNat_fanInv_eq qcat m f]
  show update (Gate.applyNat (downGate (fanCell qcat) Gate.I m) f) qcat _ w = _
  rw [update_neq _ _ _ _ (by have := hw 0 (by omega); omega),
    downFan_off qcat m f w (fun j hj => hw (j + 1) (by omega))]

/-- ★★★★★★ **THE INVERSE CLEARS ITS BAND** — given only that the band is uniformly the control
bit, which is what the forward pass leaves.  ⚠ NOT stated as a cancellation: by the time the
inverse runs, three other gadgets have gone by, so `fanoutInv_cancels`'s `applyNat inv (applyNat
fwd f)` shape does not fit.  THIS is the composable form. -/
theorem fanoutInvGate_clear (n qc qcat : Nat) (hn : 0 < n) (f : BasisFn) (d : Bool)
    (hqc : ∀ i, i < n → qc ≠ qcat + i) (hcd : f qc = d)
    (hband : ∀ i, i < n → f (qcat + i) = d) :
    (∀ i, i < n → Gate.applyNat (fanoutInvGate n qc qcat) f (qcat + i) = false)
      ∧ Gate.applyNat (fanoutInvGate n qc qcat) f qc = d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hstep : ∀ w, Gate.applyNat (fanoutInvGate (m + 1) qc qcat) f w
      = update (Gate.applyNat (downGate (fanCell qcat) Gate.I m) f) qcat
          (xor (Gate.applyNat (downGate (fanCell qcat) Gate.I m) f qcat)
               (Gate.applyNat (downGate (fanCell qcat) Gate.I m) f qc)) w := by
    intro w
    show Gate.applyNat (Gate.CX qc qcat)
      (Gate.applyNat (downGate (fanInvCell qcat) Gate.I (m + 1)) f) w = _
    rw [applyNat_fanInv_eq qcat m f]
    rfl
  have hqcd : Gate.applyNat (downGate (fanCell qcat) Gate.I m) f qc = d := by
    rw [downFan_off qcat m f qc (fun j hj => fun he => hqc (j + 1) (by omega) he)]
    exact hcd
  have hroot : Gate.applyNat (downGate (fanCell qcat) Gate.I m) f qcat = d := by
    have h0 := downFan_clear qcat d m f (fun i hi => hband i (by omega)) 0 (by omega)
    rw [Nat.add_zero, if_pos rfl] at h0
    exact h0
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hstep, hqcd, hroot]
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [Nat.add_zero, update_eq]
      cases d <;> rfl
    · rw [update_neq _ _ _ _ (by omega),
        downFan_clear qcat d m f (fun k hk => hband k (by omega)) i (by omega),
        if_neg (by omega)]
  · rw [hstep, hqcd, hroot, update_neq _ _ _ _ (by have := hqc 0 (by omega); omega), hqcd]


/-! ## §3 THE FIVE STAGES, LOWERED

⚠ The mask is an ordinary `ccxLevel` (controls `qcat`/`qa`, target `qm` — three DISJOINT families,
unlike the tree), so it needs nothing new. -/

noncomputable def maskGate (n qcat qa st qm : Nat) : Gate := ccxLevel qcat 1 qa st qm st n

theorem qclaMask_lower_gate (dim n qcat qa st qm F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaMask"
          [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st, GExpr.lit qm]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (maskGate n qcat qa st qm)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaMask"
        [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st, GExpr.lit qm]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qcat + (0 + k))) (GExpr.lit (qa + st * (0 + k)))
            (GExpr.lit (qm + st * (0 + k)))) (n - 0) := rfl
  rw [hel, Nat.sub_zero, maskGate, ccxLevel]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (ccxCell qcat 1 qa st qm st) (fun k => ?_) n
  show some (Com.embedU (BaseUCom.CCX (0 + (qcat + (0 + k))) (0 + (qa + st * (0 + k)))
    (0 + (qm + st * (0 + k))))) = _
  simp only [Nat.zero_add, ccxCell, gateCom, Nat.one_mul]

theorem qclaFanout_lower_gate (dim n qc qcat F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env
        (Circ.call "qclaFanout" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (fanoutGate n qc qcat)) := by
  have hel : elabAt cxGadgets [] (F + 4) env
      (Circ.call "qclaFanout" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq (Circ.CX (GExpr.lit qc) (GExpr.lit qcat))
          (FormalRV.QParam.unrollAsc (fun k =>
            Circ.CX (GExpr.lit (qcat + (1 + k - 1) / 2)) (GExpr.lit (qcat + (1 + k))))
            (n - 1)) := rfl
  rw [hel, fanoutGate, fanTree]
  refine toBaseCom_seq [] venv 0 _ _ _ _ ?_ ?_
  · show some (Com.embedU (BaseUCom.CNOT (0 + qc) (0 + qcat))) = _
    simp only [Nat.zero_add, gateCom]
  · refine toBaseCom_unrollAsc_gate [] venv 0 _ (fanCell qcat) (fun k => ?_) (n - 1)
    show some (Com.embedU (BaseUCom.CNOT (0 + (qcat + (1 + k - 1) / 2))
      (0 + (qcat + (1 + k))))) = _
    simp only [Nat.zero_add, fanCell, gateCom]
    congr 3 <;> omega

/-- ⚠⚠⚠ **FUEL `F + 5`, NOT `F + 4` — AND THE ONE-SHORT VERSION IS NOT AN ERROR, IT IS A WRONG
CIRCUIT.**  The levels are call, seq, forRangeDown, **ite**, leaf; the forward twin has no `ite`
and so runs at `F + 4`.  At `F + 4` this call elaborates to a body in which the loop variable `k`
is STILL FREE (`GExpr.var k`), `toBaseCom` reads a free name as `0`, and every cell becomes
`CX(qcat + (0-1)/2, qcat + 0)` = `CX(qcat, qcat)` — which in this model CLEARS the wire instead of
copying it.  Measured: at fuel 4 the lowered inverse leaves the band SET where it should clear it.
★ IT TYPE-CHECKS AND IT RUNS.  Only EXECUTING the lowered circuit finds it. -/
theorem qclaFanoutInv_lower_gate (dim n qc qcat F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 5) env
        (Circ.call "qclaFanoutInv" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (fanoutInvGate n qc qcat)) := by
  have hcell : ∀ k, (elabAt cxGadgets [] (F + 2) (("k", k) :: env)
        (Circ.ite (GPred.nonzero (GExpr.var "k"))
          (Circ.CX (GExpr.add (GExpr.lit qcat)
              (GExpr.div (GExpr.sub (GExpr.var "k") (GExpr.lit 1)) (GExpr.lit 2)))
            (GExpr.add (GExpr.lit qcat) (GExpr.var "k")))
          Circ.skip)).toBaseCom [] dim venv 0
      = some (gateCom dim (fanInvCell qcat k)) := by
    intro k
    cases k with
    | zero =>
        have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", 0) :: env) [] = false := by
          simp [GPred.eval, GExpr.eval]
        rw [FormalRV.QParam.elab_ite, hp]
        rfl
    | succ j =>
        have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", j + 1) :: env) [] = true := by
          simp [GPred.eval, GExpr.eval]
        rw [FormalRV.QParam.elab_ite, hp]
        show some (Com.embedU (BaseUCom.CNOT (0 + (qcat + (j + 1 - 1) / 2))
          (0 + (qcat + (j + 1))))) = _
        simp only [Nat.zero_add, fanInvCell, fanCell, gateCom]
        congr 3 <;> omega
  have hel : elabAt cxGadgets [] (F + 5) env
      (Circ.call "qclaFanoutInv" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (FormalRV.QParam.unrollDown (fun k =>
            elabAt cxGadgets [] (F + 2) (("k", k) :: env)
              (Circ.ite (GPred.nonzero (GExpr.var "k"))
                (Circ.CX (GExpr.add (GExpr.lit qcat)
                    (GExpr.div (GExpr.sub (GExpr.var "k") (GExpr.lit 1)) (GExpr.lit 2)))
                  (GExpr.add (GExpr.lit qcat) (GExpr.var "k")))
                Circ.skip)) n)
          (Circ.CX (GExpr.lit qc) (GExpr.lit qcat)) := rfl
  rw [hel, fanoutInvGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (toBaseCom_downFrom_gate [] venv 0 _ (fanInvCell qcat) hcell n Circ.skip Gate.I rfl) ?_
  show some (Com.embedU (BaseUCom.CNOT (0 + qc) (0 + qcat))) = _
  simp only [Nat.zero_add, gateCom]

noncomputable def ctrlInPlaceGate (n lg qc qa qb st qz qx qm qcat : Nat) : Gate :=
  Gate.seq (fanoutGate n qc qcat)
    (Gate.seq (maskGate n qcat qa st qm)
      (Gate.seq (inPlaceGate n lg qm qb st qz qx)
        (Gate.seq (maskGate n qcat qa st qm) (fanoutInvGate n qc qcat))))

set_option maxHeartbeats 8000000 in
theorem qclaCtrlInPlace_lower (dim n lg qc qa qb st qz qx qm qcat F : Nat)
    (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 26) env
        (Circ.call "qclaCtrlInPlace"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qc, GExpr.lit qa, GExpr.lit qb, GExpr.lit st,
           GExpr.lit qz, GExpr.lit qx, GExpr.lit qm, GExpr.lit qcat]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ctrlInPlaceGate n lg qc qa qb st qz qx qm qcat)) := by
  have hel : elabAt cxGadgets [] (F + 26) env
      (Circ.call "qclaCtrlInPlace"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qc, GExpr.lit qa, GExpr.lit qb, GExpr.lit st,
         GExpr.lit qz, GExpr.lit qx, GExpr.lit qm, GExpr.lit qcat]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 24) env
            (Circ.call "qclaFanout" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 23) env
              (Circ.call "qclaMask"
                [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st, GExpr.lit qm]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (elabAt cxGadgets [] (F + 22) env
                (Circ.call "qclaInPlace"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qm, GExpr.lit qb, GExpr.lit st,
                   GExpr.lit qz, GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i"))))
              (Circ.seq
                (elabAt cxGadgets [] (F + 21) env
                  (Circ.call "qclaMask"
                    [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st, GExpr.lit qm]
                    (MapExpr.gen (GExpr.var "#i"))))
                (elabAt cxGadgets [] (F + 21) env
                  (Circ.call "qclaFanoutInv" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
                    (MapExpr.gen (GExpr.var "#i"))))))) := rfl
  rw [hel, ctrlInPlaceGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaFanout_lower_gate dim n qc qcat (F + 20) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaMask_lower_gate dim n qcat qa st qm (F + 20) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInPlace_lower dim n lg qm qb st qz qx F env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (qclaMask_lower_gate dim n qcat qa st qm (F + 18) env venv)
    (qclaFanoutInv_lower_gate dim n qc qcat (F + 16) env venv)


/-! ## §4 THE SEVEN-BAND ENCODING

★ SEVEN BANDS, BUT ONLY THREE ARE NEW.  `qm`/`qb`/`qz`/`qx` are exactly the inner adder's four, so
the state is `cmpEnc0` **sitting on a base** that carries `qc`, `qa` and `qcat`.  That is what the
base generalisation bought, and it is why no new encoding lemma is needed for the inner four. -/

/-- the three OUTER bands: the control wire, the surviving operand, and the fan-out scratch. -/
def ctrlB (qc qa qcat st n : Nat) (d : Bool) (u cv : Nat) : BasisFn :=
  writeBits (strideWires qcat 1 n) cv
    (writeBits (strideWires qa st n) u (update (fun _ => false) qc d))

theorem ctrlB_qcat (qc qa qcat st n : Nat) (d : Bool) (u cv j : Nat) (hj : j < n) :
    ctrlB qc qa qcat st n d u cv (qcat + j) = Nat.testBit cv j := by
  rw [ctrlB, show qcat + j = qcat + 1 * j from by ring,
    writeBits_stride_at qcat 1 cv (by omega) n _ j hj]

theorem ctrlB_qa (qc qa qcat st n : Nat) (d : Bool) (u cv i : Nat) (hst : 0 < st) (hi : i < n)
    (hcata : ∀ b, b < n → ∀ a, a < n → qa + st * a ≠ qcat + b) :
    ctrlB qc qa qcat st n d u cv (qa + st * i) = Nat.testBit u i := by
  rw [ctrlB, writeBits_stride_off qcat 1 cv n _ (qa + st * i)
      (fun b hb he => hcata b hb i hi (by omega)),
    writeBits_stride_at qa st u hst n _ i hi]

theorem ctrlB_qc (qc qa qcat st n : Nat) (d : Bool) (u cv : Nat)
    (hca : ∀ i, i < n → qc ≠ qa + st * i) (hccat : ∀ j, j < n → qc ≠ qcat + j) :
    ctrlB qc qa qcat st n d u cv qc = d := by
  rw [ctrlB, writeBits_stride_off qcat 1 cv n _ qc (fun b hb he => hccat b hb (by omega)),
    writeBits_stride_off qa st u n _ qc (fun i hi he => hca i hi he), update_eq]

theorem ctrlB_off (qc qa qcat st n : Nat) (d : Bool) (u cv w : Nat)
    (ha : ∀ i, i < n → w ≠ qa + st * i) (hcat : ∀ j, j < n → w ≠ qcat + j) (hc : w ≠ qc) :
    ctrlB qc qa qcat st n d u cv w = false := by
  rw [ctrlB, writeBits_stride_off qcat 1 cv n _ w (fun b hb he => hcat b hb (by omega)),
    writeBits_stride_off qa st u n _ w (fun i hi he => ha i hi he), update_neq _ _ _ _ hc]

/-- ★ `cmpEnc1` with a ZERO target word IS `cmpEnc0`.  ⚠ The two write the `qz` band differently —
`writeBits … 0` against `foldl setAt false` — so this is a `funext`, not a `rfl`, and it is what
lets the whole chain be stated in ONE encoding. -/
theorem cmpEnc1_zero_eq_cmpEnc0 (n qa qb st qz qx uv pv : Nat) (B : BasisFn) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    cmpEnc1 n qa qb st qz qx uv pv 0 B = cmpEnc0 n qa qb st qz qx uv pv B := by
  funext w
  by_cases hxc : ∃ y, y < n ∧ w = qx + y
  · obtain ⟨y, hy, rfl⟩ := hxc
    rw [cmpEnc1_qx n qa qb st qz qx uv pv 0 y hy, cmpEnc0_qx n qa qb st qz qx uv pv y hy]
  by_cases hzc : ∃ j, j ≤ n ∧ w = qz + j
  · obtain ⟨j, hj, rfl⟩ := hzc
    rw [cmpEnc1_qz n qa qb st qz qx uv pv 0 j hj hzx,
      cmpEnc0_qz n qa qb st qz qx uv pv j hj hzx]
    simp
  by_cases hbc : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hbc
    rw [cmpEnc1_qb n qa qb st qz qx uv pv 0 i hst hi hbz hbx,
      cmpEnc0_qb n qa qb st qz qx uv pv i hst hi hbz hbx]
  by_cases hac : ∃ i, i < n ∧ w = qa + st * i
  · obtain ⟨i, hi, rfl⟩ := hac
    rw [cmpEnc1_qa n qa qb st qz qx uv pv 0 i hst hi hab haz hax,
      cmpEnc0_qa n qa qb st qz qx uv pv i hst hi hab haz hax]
  · simp only [not_exists, not_and] at hxc hzc hbc hac
    rw [cmpEnc1_off n qa qb st qz qx uv pv 0 w (fun i hi => hac i hi) (fun i hi => hbc i hi)
        (fun j hj => hzc j hj) (fun y hy => hxc y hy),
      cmpEnc0_off n qa qb st qz qx uv pv w (fun i hi => hac i hi) (fun i hi => hbc i hi)
        (fun j hj => hzc j hj) (fun y hy => hxc y hy)]

/-- the whole seven-band state.  `mv` is the mask register's word, `cv` the fan-out band's. -/
def ctrlEnc (n qc qa qb st qz qx qm qcat : Nat) (d : Bool) (u v mv cv : Nat) : BasisFn :=
  cmpEnc0 n qm qb st qz qx mv v (ctrlB qc qa qcat st n d u cv)

end FormalRV.Audit.CainXu2026.SemanticProof
