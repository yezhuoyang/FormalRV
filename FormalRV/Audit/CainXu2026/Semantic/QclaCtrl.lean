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


/-! ## §5 THE SEVEN-WAY CASE SPLIT, WRITTEN ONCE

★ Five stages each need "these two states agree everywhere", and every one of them would otherwise
repeat the same `by_cases` tower over seven bands.  `band7_ext` is that tower, once. -/

theorem band7_ext (n qc qa qb st qz qx qm qcat : Nat) (f g : BasisFn)
    (hc : f qc = g qc)
    (ha : ∀ i, i < n → f (qa + st * i) = g (qa + st * i))
    (hb : ∀ i, i < n → f (qb + st * i) = g (qb + st * i))
    (hm : ∀ i, i < n → f (qm + st * i) = g (qm + st * i))
    (hz : ∀ j, j ≤ n → f (qz + j) = g (qz + j))
    (hx : ∀ y, y < n → f (qx + y) = g (qx + y))
    (hcat : ∀ j, j < n → f (qcat + j) = g (qcat + j))
    (hoff : ∀ w, w ≠ qc → (∀ i, i < n → w ≠ qa + st * i) → (∀ i, i < n → w ≠ qb + st * i) →
      (∀ i, i < n → w ≠ qm + st * i) → (∀ j, j ≤ n → w ≠ qz + j) →
      (∀ y, y < n → w ≠ qx + y) → (∀ j, j < n → w ≠ qcat + j) → f w = g w) :
    f = g := by
  funext w
  by_cases h1 : ∃ y, y < n ∧ w = qx + y
  · obtain ⟨y, hy, rfl⟩ := h1; exact hx y hy
  by_cases h2 : ∃ j, j ≤ n ∧ w = qz + j
  · obtain ⟨j, hj, rfl⟩ := h2; exact hz j hj
  by_cases h3 : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := h3; exact hb i hi
  by_cases h4 : ∃ i, i < n ∧ w = qm + st * i
  · obtain ⟨i, hi, rfl⟩ := h4; exact hm i hi
  by_cases h5 : ∃ i, i < n ∧ w = qa + st * i
  · obtain ⟨i, hi, rfl⟩ := h5; exact ha i hi
  by_cases h6 : ∃ j, j < n ∧ w = qcat + j
  · obtain ⟨j, hj, rfl⟩ := h6; exact hcat j hj
  by_cases h7 : w = qc
  · subst h7; exact hc
  · simp only [not_exists, not_and] at h1 h2 h3 h4 h5 h6
    exact hoff w h7 (fun i hi => h5 i hi) (fun i hi => h3 i hi) (fun i hi => h4 i hi)
      (fun j hj => h2 j hj) (fun y hy => h1 y hy) (fun j hj => h6 j hj)

/-! ### §5a THE SEVEN READS OF `ctrlEnc` -/

section CtrlReads
variable (n qc qa qb st qz qx qm qcat : Nat) (d : Bool) (u v mv cv : Nat)

theorem ctrlEnc_qx (y : Nat) (hy : y < n) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv (qx + y) = false :=
  cmpEnc0_qx n qm qb st qz qx mv v y hy

theorem ctrlEnc_qz (j : Nat) (hj : j ≤ n)
    (hzx : ∀ y, y < n → ∀ i, i ≤ n → qx + y ≠ qz + i) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv (qz + j) = false :=
  cmpEnc0_qz n qm qb st qz qx mv v j hj hzx

theorem ctrlEnc_qb (i : Nat) (hst : 0 < st) (hi : i < n)
    (hbz : ∀ a, a < n → ∀ b, b ≤ n → qb + st * a ≠ qz + b)
    (hbx : ∀ a, a < n → ∀ y, y < n → qb + st * a ≠ qx + y) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv (qb + st * i) = Nat.testBit v i :=
  cmpEnc0_qb n qm qb st qz qx mv v i hst hi hbz hbx

theorem ctrlEnc_qm (i : Nat) (hst : 0 < st) (hi : i < n)
    (hmb : ∀ a, a < n → ∀ b, b < n → qm + st * a ≠ qb + st * b)
    (hmz : ∀ a, a < n → ∀ b, b ≤ n → qm + st * a ≠ qz + b)
    (hmx : ∀ a, a < n → ∀ y, y < n → qm + st * a ≠ qx + y) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv (qm + st * i) = Nat.testBit mv i :=
  cmpEnc0_qa n qm qb st qz qx mv v i hst hi hmb hmz hmx

end CtrlReads

/-- ★ the three OUTER bands are read through the base, so each needs the inner four to miss it. -/
theorem ctrlEnc_outer (n qc qa qb st qz qx qm qcat : Nat) (d : Bool) (u v mv cv w : Nat)
    (hwm : ∀ i, i < n → w ≠ qm + st * i) (hwb : ∀ i, i < n → w ≠ qb + st * i)
    (hwz : ∀ j, j ≤ n → w ≠ qz + j) (hwx : ∀ y, y < n → w ≠ qx + y) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv w
      = ctrlB qc qa qcat st n d u cv w :=
  cmpEnc0_off n qm qb st qz qx mv v w hwm hwb hwz hwx


/-! ## §6 WHAT `qclaCtrlInPlace` COMPUTES

★ FIVE STAGES, AND ONLY THE MIDDLE ONE DOES ARITHMETIC.  Stages 1/5 move the control bit into and
out of the fan-out band; stages 2/4 write and unwrite `d·u` on the mask register; stage 3 is
`qclaInPlace` verbatim, on a base that carries the other three bands.

⚠ THE HYPOTHESIS LIST IS 21 SEPARATIONS AND THAT IS NOT PADDING — seven bands is 21 pairs, and
the artifact stated eleven of them until this row was written. -/

/-- ★ a control bit below 2 multiplies bitwise. -/
theorem testBit_mul_ctrl (dn u k : Nat) (hd : dn < 2) :
    Nat.testBit (dn * u) k = (Nat.testBit dn 0 && Nat.testBit u k) := by
  interval_cases dn <;> simp

theorem mul_ctrl_lt (dn u n : Nat) (hd : dn < 2) (hu : u < 2 ^ n) : dn * u < 2 ^ n := by
  interval_cases dn
  · simpa using Nat.two_pow_pos n
  · simpa using hu


/-- ★ the three OUTER reads, hoisted so BOTH the action and the row can use them. -/
theorem ctrlEnc_qa (n qc qa qb st qz qx qm qcat : Nat) (d : Bool) (u v mv cv i : Nat)
    (hst : 0 < st) (hi : i < n)
    (hma : ∀ a, a < n → ∀ b, b < n → qm + st * a ≠ qa + st * b)
    (hab : ∀ a, a < n → ∀ b, b < n → qa + st * a ≠ qb + st * b)
    (haz : ∀ a, a < n → ∀ j, j ≤ n → qa + st * a ≠ qz + j)
    (hax : ∀ a, a < n → ∀ y, y < n → qa + st * a ≠ qx + y)
    (hcata : ∀ j, j < n → ∀ a, a < n → qcat + j ≠ qa + st * a) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv (qa + st * i) = Nat.testBit u i := by
  rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u v mv cv _
      (fun k hk => (hma k hk i hi).symm) (fun k hk => hab i hi k hk)
      (fun j hj => haz i hi j hj) (fun y hy => hax i hi y hy),
    ctrlB_qa qc qa qcat st n d u cv i hst hi (fun b hb a ha => (hcata b hb a ha).symm)]

theorem ctrlEnc_qcat (n qc qa qb st qz qx qm qcat : Nat) (d : Bool) (u v mv cv j : Nat)
    (hj : j < n)
    (hcatm : ∀ a, a < n → ∀ b, b < n → qcat + a ≠ qm + st * b)
    (hcatb : ∀ a, a < n → ∀ b, b < n → qcat + a ≠ qb + st * b)
    (hcatz : ∀ a, a < n → ∀ b, b ≤ n → qcat + a ≠ qz + b)
    (hcatx : ∀ a, a < n → ∀ y, y < n → qcat + a ≠ qx + y) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv (qcat + j) = Nat.testBit cv j := by
  rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u v mv cv _
      (fun k hk => hcatm j hj k hk) (fun k hk => hcatb j hj k hk)
      (fun i hi => hcatz j hj i hi) (fun y hy => hcatx j hj y hy),
    ctrlB_qcat qc qa qcat st n d u cv j hj]

theorem ctrlEnc_qc (n qc qa qb st qz qx qm qcat : Nat) (d : Bool) (u v mv cv : Nat)
    (hcm : ∀ i, i < n → qc ≠ qm + st * i) (hcb : ∀ i, i < n → qc ≠ qb + st * i)
    (hcz : ∀ j, j ≤ n → qc ≠ qz + j) (hcx : ∀ y, y < n → qc ≠ qx + y)
    (hca : ∀ i, i < n → qc ≠ qa + st * i) (hccat : ∀ i, i < n → qc ≠ qcat + i) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv qc = d := by
  rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u v mv cv _ hcm hcb hcz hcx,
    ctrlB_qc qc qa qcat st n d u cv hca hccat]

theorem ctrlEnc_off (n qc qa qb st qz qx qm qcat : Nat) (d : Bool) (u v mv cv w : Nat)
    (hc : w ≠ qc) (ha : ∀ i, i < n → w ≠ qa + st * i) (hb : ∀ i, i < n → w ≠ qb + st * i)
    (hm : ∀ i, i < n → w ≠ qm + st * i) (hz : ∀ j, j ≤ n → w ≠ qz + j)
    (hx : ∀ y, y < n → w ≠ qx + y) (hcat : ∀ j, j < n → w ≠ qcat + j) :
    ctrlEnc n qc qa qb st qz qx qm qcat d u v mv cv w = false := by
  rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u v mv cv w hm hb hz hx,
    ctrlB_off qc qa qcat st n d u cv w ha hcat hc]

/-! ### §5b WELL-TYPEDNESS -/

theorem fanTree_wellTyped (dim qcat : Nat) (h0 : 0 < dim) (m : Nat)
    (hfit : ∀ j, j < m → qcat + (j + 1) < dim) :
    Gate.WellTyped dim (fanTree qcat m) :=
  ascGate_wellTyped (fanCell qcat) h0 m (fun j hj =>
    ⟨by have := hfit j hj; have : j / 2 ≤ j := Nat.div_le_self j 2; omega,
     hfit j hj,
     by have : j / 2 ≤ j := Nat.div_le_self j 2; omega⟩)

theorem ctrlInPlaceGate_wellTyped (dim n lg qc qa qb st qz qx qm qcat : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hcd : qc < dim) (hcatd : qcat + n ≤ dim) (hmd : qm + st * n ≤ dim)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim)
    (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim)
    (hmb : ∀ i, i < n → ∀ j, j < n → qm + st * i ≠ qb + st * j)
    (hma : ∀ i, i < n → ∀ j, j < n → qm + st * i ≠ qa + st * j)
    (hmz : ∀ i, i < n → ∀ j, j ≤ n → qm + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hmx : ∀ i, i < n → ∀ y, y < n → qm + st * i ≠ qx + y)
    (hbx : ∀ i, i < n → ∀ y, y < n → qb + st * i ≠ qx + y)
    (hzx : ∀ y, y < n → ∀ j, j ≤ n → qx + y ≠ qz + j)
    (hcata : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qa + st * j)
    (hcatm : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qm + st * j)
    (hccat : ∀ i, i < n → qc ≠ qcat + i) :
    Gate.WellTyped dim (ctrlInPlaceGate n lg qc qa qb st qz qx qm qcat) := by
  have h0d : 0 < dim := by omega
  have hcatf : ∀ j, j < n → qcat + j < dim := by intro j hj; omega
  have hmf : ∀ i, i < n → qm + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have haf : ∀ i, i < n → qa + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hip := inPlaceGate_wellTyped dim n lg qm qb st qz qx hst h2n hlo hhi hmd hbd hzd hxd
    hmb hmz hbz hbx hzx
  have hmask : Gate.WellTyped dim (maskGate n qcat qa st qm) := by
    refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
    refine ⟨by rw [Nat.one_mul]; exact hcatf k hk, haf k hk, hmf k hk, ?_, ?_, ?_⟩
    · rw [Nat.one_mul]; exact hcata k hk k hk
    · rw [Nat.one_mul]; exact hcatm k hk k hk
    · exact (hma k hk k hk).symm
  have hcx : Gate.WellTyped dim (Gate.CX qc qcat) :=
    ⟨hcd, hcatf 0 (by omega), by have := hccat 0 (by omega); omega⟩
  have htree : Gate.WellTyped dim (fanTree qcat (n - 1)) :=
    fanTree_wellTyped dim qcat h0d (n - 1) (fun j hj => hcatf (j + 1) (by omega))
  refine ⟨⟨hcx, htree⟩, hmask, hip, hmask, ?_, hcx⟩
  refine downGate_wellTyped (fanInvCell qcat) n Gate.I h0d (fun k hk => ?_)
  cases k with
  | zero => exact h0d
  | succ j =>
      have hdiv : j / 2 ≤ j := Nat.div_le_self j 2
      exact ⟨by have := hcatf (j + 1) hk; omega, hcatf (j + 1) hk, by omega⟩

/-- ★ a word is DETERMINED by its bits below its width. -/
theorem bitWord_eq_of_testBit (x n : Nat) (f : Nat → Bool) (hx : x < 2 ^ n)
    (h : ∀ i, i < n → f i = Nat.testBit x i) : bitWord f n = x := by
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [testBit_bitWord f n i hi, h i hi]
  · rw [testBit_bitWord_high f n i hi,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))]

set_option maxHeartbeats 16000000 in
theorem ctrlInPlaceGate_action (n lg qc qa qb st qz qx qm qcat dn u v : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hd : dn < 2) (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (hmb : ∀ i, i < n → ∀ j, j < n → qm + st * i ≠ qb + st * j)
    (hma : ∀ i, i < n → ∀ j, j < n → qm + st * i ≠ qa + st * j)
    (hmz : ∀ i, i < n → ∀ j, j ≤ n → qm + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hmx : ∀ i, i < n → ∀ y, y < n → qm + st * i ≠ qx + y)
    (hbx : ∀ i, i < n → ∀ y, y < n → qb + st * i ≠ qx + y)
    (hzx : ∀ y, y < n → ∀ j, j ≤ n → qx + y ≠ qz + j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ y, y < n → qa + st * i ≠ qx + y)
    (hcata : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qa + st * j)
    (hcatm : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qm + st * j)
    (hccat : ∀ i, i < n → qc ≠ qcat + i)
    (hcatb : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qb + st * j)
    (hcatz : ∀ i, i < n → ∀ j, j ≤ n → qcat + i ≠ qz + j)
    (hcatx : ∀ i, i < n → ∀ y, y < n → qcat + i ≠ qx + y)
    (hca : ∀ i, i < n → qc ≠ qa + st * i)
    (hcb : ∀ i, i < n → qc ≠ qb + st * i)
    (hcm : ∀ i, i < n → qc ≠ qm + st * i)
    (hcz : ∀ j, j ≤ n → qc ≠ qz + j)
    (hcx : ∀ y, y < n → qc ≠ qx + y) :
    Gate.applyNat (ctrlInPlaceGate n lg qc qa qb st qz qx qm qcat)
        (ctrlEnc n qc qa qb st qz qx qm qcat (Nat.testBit dn 0) u v 0 0)
      = ctrlEnc n qc qa qb st qz qx qm qcat (Nat.testBit dn 0) u ((v + dn * u) % 2 ^ n) 0 0 := by
  set d : Bool := Nat.testBit dn 0 with hdd
  set D : Nat := bitWord (fun _ => d) n with hD
  have hDb : ∀ j, j < n → Nat.testBit D j = d := fun j hj => testBit_bitWord _ n j hj
  -- ═══ the seven reads, once ═══
  have rqx : ∀ (vv mv cv y : Nat), y < n →
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv (qx + y) = false :=
    fun vv mv cv y hy => ctrlEnc_qx n qc qa qb st qz qx qm qcat d u vv mv cv y hy
  have rqz : ∀ (vv mv cv j : Nat), j ≤ n →
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv (qz + j) = false :=
    fun vv mv cv j hj => ctrlEnc_qz n qc qa qb st qz qx qm qcat d u vv mv cv j hj hzx
  have rqb : ∀ (vv mv cv i : Nat), i < n →
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv (qb + st * i) = Nat.testBit vv i :=
    fun vv mv cv i hi => ctrlEnc_qb n qc qa qb st qz qx qm qcat d u vv mv cv i hst hi hbz hbx
  have rqm : ∀ (vv mv cv i : Nat), i < n →
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv (qm + st * i) = Nat.testBit mv i :=
    fun vv mv cv i hi => ctrlEnc_qm n qc qa qb st qz qx qm qcat d u vv mv cv i hst hi hmb hmz hmx
  have rqa : ∀ (vv mv cv i : Nat), i < n →
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv (qa + st * i) = Nat.testBit u i := by
    intro vv mv cv i hi
    rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u vv mv cv _
        (fun k hk => (hma k hk i hi).symm) (fun k hk => hab i hi k hk)
        (fun j hj => haz i hi j hj) (fun y hy => hax i hi y hy),
      ctrlB_qa qc qa qcat st n d u cv i hst hi (fun b hb a ha => (hcata b hb a ha).symm)]
  have rqcat : ∀ (vv mv cv j : Nat), j < n →
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv (qcat + j) = Nat.testBit cv j := by
    intro vv mv cv j hj
    rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u vv mv cv _
        (fun k hk => hcatm j hj k hk) (fun k hk => hcatb j hj k hk)
        (fun i hi => hcatz j hj i hi) (fun y hy => hcatx j hj y hy),
      ctrlB_qcat qc qa qcat st n d u cv j hj]
  have rqc : ∀ (vv mv cv : Nat),
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv qc = d := by
    intro vv mv cv
    rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u vv mv cv _
        (fun k hk => hcm k hk) (fun k hk => hcb k hk) (fun j hj => hcz j hj)
        (fun y hy => hcx y hy),
      ctrlB_qc qc qa qcat st n d u cv hca hccat]
  have roff : ∀ (vv mv cv w : Nat), w ≠ qc → (∀ i, i < n → w ≠ qa + st * i) →
      (∀ i, i < n → w ≠ qb + st * i) → (∀ i, i < n → w ≠ qm + st * i) →
      (∀ j, j ≤ n → w ≠ qz + j) → (∀ y, y < n → w ≠ qx + y) →
      (∀ j, j < n → w ≠ qcat + j) →
      ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv cv w = false := by
    intro vv mv cv w hc ha hb hm hz hx hcat
    rw [ctrlEnc_outer n qc qa qb st qz qx qm qcat d u vv mv cv w hm hb hz hx,
      ctrlB_off qc qa qcat st n d u cv w ha hcat hc]
  -- ═══ STAGE 1: the fan-out fills `qcat` with `d` ═══
  have h1 : Gate.applyNat (fanoutGate n qc qcat)
      (ctrlEnc n qc qa qb st qz qx qm qcat d u v 0 0)
      = ctrlEnc n qc qa qb st qz qx qm qcat d u v 0 D := by
    refine band7_ext n qc qa qb st qz qx qm qcat _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fanoutGate_off n qc qcat (by omega) _ qc hccat, rqc v 0 0, rqc v 0 D]
    · intro i hi
      rw [fanoutGate_off n qc qcat (by omega) _ _ (fun j hj => (hcata j hj i hi).symm),
        rqa v 0 0 i hi, rqa v 0 D i hi]
    · intro i hi
      rw [fanoutGate_off n qc qcat (by omega) _ _ (fun j hj => (hcatb j hj i hi).symm),
        rqb v 0 0 i hi, rqb v 0 D i hi]
    · intro i hi
      rw [fanoutGate_off n qc qcat (by omega) _ _ (fun j hj => (hcatm j hj i hi).symm),
        rqm v 0 0 i hi, rqm v 0 D i hi]
    · intro j hj
      rw [fanoutGate_off n qc qcat (by omega) _ _ (fun i hi => (hcatz i hi j hj).symm),
        rqz v 0 0 j hj, rqz v 0 D j hj]
    · intro y hy
      rw [fanoutGate_off n qc qcat (by omega) _ _ (fun i hi => (hcatx i hi y hy).symm),
        rqx v 0 0 y hy, rqx v 0 D y hy]
    · intro j hj
      rw [fanoutGate_fill n qc qcat (by omega) _ hccat
          (fun i hi => by rw [rqcat v 0 0 i hi]; simp) j hj,
        rqc v 0 0, rqcat v 0 D j hj, hDb j hj]
    · intro w hc ha hb hm hz hx hcat
      rw [fanoutGate_off n qc qcat (by omega) _ w hcat,
        roff v 0 0 w hc ha hb hm hz hx hcat, roff v 0 D w hc ha hb hm hz hx hcat]
  -- ═══ STAGES 2 and 4: the mask writes, then unwrites, `d·u` ═══
  have hmask : ∀ (vv mv : Nat), Gate.applyNat (maskGate n qcat qa st qm)
      (ctrlEnc n qc qa qb st qz qx qm qcat d u vv mv D)
      = ctrlEnc n qc qa qb st qz qx qm qcat d u vv
          (bitWord (fun i => xor (Nat.testBit mv i) (d && Nat.testBit u i)) n) D := by
    intro vv mv
    have hct : ∀ i, i < n → ∀ j, j < n → qcat + 1 * i ≠ qm + st * j := by
      intro i hi j hj; rw [Nat.one_mul]; exact hcatm i hi j hj
    have hdt : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qm + st * j := by
      intro i hi j hj; exact (hma j hj i hi).symm
    set MW : Nat := bitWord (fun i => xor (Nat.testBit mv i) (d && Nat.testBit u i)) n with hMW
    refine band7_ext n qc qa qb st qz qx qm qcat _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [maskGate, ccxLevel_off _ _ _ _ _ _ _ qc n (fun k hk => hcm k hk),
        rqc vv mv D, rqc vv MW D]
    · intro i hi
      rw [maskGate, ccxLevel_off _ _ _ _ _ _ _ _ n (fun k hk => (hma k hk i hi).symm),
        rqa vv mv D i hi, rqa vv MW D i hi]
    · intro i hi
      rw [maskGate, ccxLevel_off _ _ _ _ _ _ _ _ n (fun k hk => (hmb k hk i hi).symm),
        rqb vv mv D i hi, rqb vv MW D i hi]
    · intro i hi
      rw [maskGate, ccxLevel_at qcat 1 qa st qm st hst _ n hct hdt i hi,
        rqm vv mv D i hi, rqa vv mv D i hi,
        show qcat + 1 * i = qcat + i from by ring, rqcat vv mv D i hi, hDb i hi,
        rqm vv MW D i hi, hMW, testBit_bitWord _ n i hi]
    · intro j hj
      rw [maskGate, ccxLevel_off _ _ _ _ _ _ _ _ n (fun k hk => (hmz k hk j hj).symm),
        rqz vv mv D j hj, rqz vv MW D j hj]
    · intro y hy
      rw [maskGate, ccxLevel_off _ _ _ _ _ _ _ _ n (fun k hk => (hmx k hk y hy).symm),
        rqx vv mv D y hy, rqx vv MW D y hy]
    · intro j hj
      rw [maskGate, ccxLevel_off _ _ _ _ _ _ _ _ n (fun k hk => hcatm j hj k hk),
        rqcat vv mv D j hj, rqcat vv MW D j hj]
    · intro w hc ha hb hm hz hx hcat
      rw [maskGate, ccxLevel_off _ _ _ _ _ _ _ w n (fun k hk => hm k hk),
        roff vv mv D w hc ha hb hm hz hx hcat, roff vv MW D w hc ha hb hm hz hx hcat]
  -- ★ the mask's two words: `d·u` on the way in, `0` on the way out
  have hMon : bitWord (fun i => xor (Nat.testBit 0 i) (d && Nat.testBit u i)) n = dn * u := by
    refine bitWord_eq_of_testBit (dn * u) n _ (mul_ctrl_lt dn u n hd hu) (fun i hi => ?_)
    rw [Nat.zero_testBit, Bool.false_xor, testBit_mul_ctrl dn u i hd]
  have hMoff : bitWord (fun i => xor (Nat.testBit (dn * u) i) (d && Nat.testBit u i)) n = 0 := by
    refine bitWord_eq_of_testBit 0 n _ (Nat.two_pow_pos n) (fun i hi => ?_)
    rw [testBit_mul_ctrl dn u i hd, Nat.zero_testBit]
    cases (d && Nat.testBit u i) <;> rfl
  -- ═══ STAGE 3: the inner adder, on a base carrying the other three bands ═══
  have h3 : Gate.applyNat (inPlaceGate n lg qm qb st qz qx)
      (ctrlEnc n qc qa qb st qz qx qm qcat d u v (dn * u) D)
      = ctrlEnc n qc qa qb st qz qx qm qcat d u ((dn * u + v) % 2 ^ n) (dn * u) D := by
    show Gate.applyNat (inPlaceGate n lg qm qb st qz qx)
      (cmpEnc0 n qm qb st qz qx (dn * u) v (ctrlB qc qa qcat st n d u D)) = _
    rw [inPlaceGate_action n lg qm qb st qz qx (dn * u) v hst h2n hlo hhi
      (mul_ctrl_lt dn u n hd hu) hv hmb hmz hbz hmx hbx hzx]
    exact cmpEnc1_zero_eq_cmpEnc0 n qm qb st qz qx (dn * u) _ _ hst hmb hmz hbz hmx hbx hzx
  -- ═══ STAGE 5: the inverse tree clears `qcat` ═══
  have h5 : ∀ vv, Gate.applyNat (fanoutInvGate n qc qcat)
      (ctrlEnc n qc qa qb st qz qx qm qcat d u vv 0 D)
      = ctrlEnc n qc qa qb st qz qx qm qcat d u vv 0 0 := by
    intro vv
    have hclear := fanoutInvGate_clear n qc qcat (by omega)
      (ctrlEnc n qc qa qb st qz qx qm qcat d u vv 0 D) d hccat (rqc vv 0 D)
      (fun i hi => by rw [rqcat vv 0 D i hi, hDb i hi])
    refine band7_ext n qc qa qb st qz qx qm qcat _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hclear.2, rqc vv 0 0]
    · intro i hi
      rw [fanoutInvGate_off n qc qcat (by omega) _ _ (fun j hj => (hcata j hj i hi).symm),
        rqa vv 0 D i hi, rqa vv 0 0 i hi]
    · intro i hi
      rw [fanoutInvGate_off n qc qcat (by omega) _ _ (fun j hj => (hcatb j hj i hi).symm),
        rqb vv 0 D i hi, rqb vv 0 0 i hi]
    · intro i hi
      rw [fanoutInvGate_off n qc qcat (by omega) _ _ (fun j hj => (hcatm j hj i hi).symm),
        rqm vv 0 D i hi, rqm vv 0 0 i hi]
    · intro j hj
      rw [fanoutInvGate_off n qc qcat (by omega) _ _ (fun i hi => (hcatz i hi j hj).symm),
        rqz vv 0 D j hj, rqz vv 0 0 j hj]
    · intro y hy
      rw [fanoutInvGate_off n qc qcat (by omega) _ _ (fun i hi => (hcatx i hi y hy).symm),
        rqx vv 0 D y hy, rqx vv 0 0 y hy]
    · intro j hj
      rw [hclear.1 j hj, rqcat vv 0 0 j hj]
      simp
    · intro w hc ha hb hm hz hx hcat
      rw [fanoutInvGate_off n qc qcat (by omega) _ w hcat,
        roff vv 0 D w hc ha hb hm hz hx hcat, roff vv 0 0 w hc ha hb hm hz hx hcat]
  -- ═══ the five, joined ═══
  show Gate.applyNat (fanoutInvGate n qc qcat)
      (Gate.applyNat (maskGate n qcat qa st qm)
        (Gate.applyNat (inPlaceGate n lg qm qb st qz qx)
          (Gate.applyNat (maskGate n qcat qa st qm)
            (Gate.applyNat (fanoutGate n qc qcat)
              (ctrlEnc n qc qa qb st qz qx qm qcat d u v 0 0))))) = _
  rw [h1, hmask v 0, hMon, h3, hmask ((dn * u + v) % 2 ^ n) (dn * u), hMoff,
    h5 ((dn * u + v) % 2 ^ n), Nat.add_comm (dn * u) v]


/-! ## §7 **THE `qclaCtrlInPlace` ROW** -/

def qcMBand : Band :=
  .strided .q (.var "qm") ((SExpr.var "qm").add ((SExpr.var "st").mul (.var "n"))) (.var "st")

def qcCatBand : Band := .range .q (.var "qcat") ((SExpr.var "qcat").add (.var "n"))

def qcCBand : Band := .one .q (.var "qc")

def ctrlPre : Writer :=
  .tensor (.tensor (.tensor (.tensor (.tensor (.tensor
    (.ketE (.var "d") qcCBand) (.ketE (.var "u") qcABand)) (.ketE (.var "v") qcPBand))
    (.ketConst false qcZBand)) (.ketConst false qcXBand)) (.ketConst false qcMBand))
    (.ketConst false qcCatBand)

def ctrlPost : Writer :=
  .tensor (.tensor (.tensor (.tensor (.tensor (.tensor
    (.ketE (.var "d") qcCBand) (.ketE (.var "u") qcABand))
    (.ketE (SExpr.mod ((SExpr.var "v").add ((SExpr.var "d").mul (.var "u")))
      ((SExpr.lit 2).pow (.var "n"))) qcPBand))
    (.ketConst false qcZBand)) (.ketConst false qcXBand)) (.ketConst false qcMBand))
    (.ketConst false qcCatBand)

qparmspec_def cxCtrlReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaCtrlInPlace"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxCtrlReq_is_a_full_triple :
    (cxCtrlReq.assumes.isSome && cxCtrlReq.ensures.isSome) = true := rfl

theorem ctrl_assumes : cxCtrlReq.assumes = some { ket := .w ctrlPre } := rfl

theorem ctrl_ensures : cxCtrlReq.ensures = some { ket := .w ctrlPost } := rfl

theorem ctrl_binders : cxCtrlReq.binders
    = [("d", some (SExpr.lit 2)),
       ("u", some ((SExpr.lit 2).pow (.var "n"))),
       ("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

end FormalRV.Audit.CainXu2026.SemanticProof
