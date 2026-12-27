import FormalRV.Examples.MeasAdder.Proof.ForwardRows

/-!
# MeasAdder rows: the measuring driver and the gidneyMeasLastRev row

This part holds what the four measuring release rows share: the release `define` `relV` read as a
value (`relNat`, `ma_relV_value`) and the support driver `specTriple_of_basis_support`, which asks
for one-sided support on the `ensures` band instead of a pure output. It then proves the first
measuring row, `gidneyMeasLastRev_correct`, with `vMLastNat` as its arithmetic half and the inert
fixup `mlrFix_fixes`, and the controls `gidneyMeasLastRev_row_is_satisfiable` and
`gidneyMeasLastRev_release_is_load_bearing`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt



namespace FormalRV.Examples.MeasAdder



open FormalRV.QParamSpec.QParamSpec

open FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Shor.Program.GateLang

open FormalRV.Framework

open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §12 The shared half of the four measuring rows

§6–§11 are all `pureOf → pureOf` relabels.  The four rows below (§13–§16) are the lane's release
cells: each one measures a carry wire into a record slot and feeds the outcome back through
`X; CZ; X; X`.  Their output is an honest two-term mixture — `MeasAdderState.StL_release_refuted`
proves that no basis-function ledger entry exists for a release cell — so
`BasisRail.specTriple_of_basis_relabel`, whose last hypothesis is `c_eval C ρin = pureOf …`,
cannot carry any of them.

**And the rows are still true, because `specTriple`'s `ensures` is a *writer*.**  A bare writer
names a band and constrains that band only; the two mixture legs differ exactly at the record slot,
which every one of these blocks keeps off its band by a `requires`.  So what a released row owes is
one-sided support on the band, and that is what the driver below asks for.

Exactly two things are common to all four and both live here: the `relV` `define` (§12a), which
is the arithmetic of a release, and the support driver (§12b).  Each row still refines the driver
its own way — §13a takes a bare `satisfiesWriter`, §16f takes an explicit `∃ σ` mixture — so §12b
is the common denominator, not the only one. -/

open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.Examples.MeasAdder.Ancilla (OneAt projAt_conj_comm projAt_conj_proj
  zeroAt_release_cell zeroAt_X_of_oneAt)
open FormalRV.Examples.MeasAdder.Spec (maFix maFix_toBaseCom maFix_fixes_smul_pureOf
  mxInto_chan_mixture)

/-! ### §12a `relV` — the release `define`, pinned and read as a value

`relV(w,x) = if bit(x,w) = 1 then x - 2^w else x` clears bit `w`; that is the `define` every
release cell realises, and `BasisRail.flip_eq_xor` is again the bridge from the corpus's
arithmetic spelling to the bitwise one.  One copy — §13, §14, §15 and §16 all read it, and four
copies of the same `_lookup`/`_unfold`/`_value` chain would be four chances to drift. -/

abbrev relVBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (SExpr.app "bit" [.var "x", .var "w"]) (.lit 1)
    (SExpr.sub (.var "x") (SExpr.pow (.lit 2) (.var "w"))) (.var "x")

theorem relV_lookup : maDefs.find? (fun p => p.1 == "relV")
    = some ("relV", { params := ["w","x"], body := relVBody }) := rfl

/-- the Nat reading of `relV` — clearing one bit.  It is `cxNat w w`, so §4b's `testBit_cxNat`
    is the only bit lemma needed. -/
def relNat (w x : Nat) : Nat := if Nat.testBit x w then x ^^^ 2 ^ w else x

theorem relNat_eq_cxNat (w x : Nat) : relNat w x = cxNat w w x := rfl

theorem testBit_relNat (w x j : Nat) :
    Nat.testBit (relNat w x) j = if j = w then false else Nat.testBit x j := by
  rw [relNat_eq_cxNat, testBit_cxNat]
  by_cases h : j = w
  · subst h; simp
  · rw [ite_eq_right h, decide_eq_false (fun hh => h hh.symm)]; simp

/-- a release clears its own wire — the half of `testBit_relNat` the `ensures` cells read at the
    measured wire. -/
theorem relNat_bit_self (w x : Nat) : Nat.testBit (relNat w x) w = false := by
  rw [testBit_relNat]; simp

/-- …and leaves every other wire exactly as it found it — the half the rest of the band reads. -/
theorem relNat_bit_other (w x j : Nat) (h : j ≠ w) :
    Nat.testBit (relNat w x) j = Nat.testBit x j := by
  rw [testBit_relNat, ite_eq_right h]


theorem ma_relV_unfold (F : Nat) (c : Ctx) (W X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "relV" [W, X])
      = SExpr.evalF maDefs F
          { c with vars := [("w", SExpr.evalF maDefs F c W),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          relVBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [relV_lookup]
  rfl

/-- the corpus's arithmetic release is a bit clear — same `flip_eq_xor` bridge as `flip`, and
    the `true` branch is where `valN_sub`'s `2^w ≤ x` is discharged. -/
theorem ma_relV_value (F : Nat) (c : Ctx) (W X : SExpr) (w x : Nat)
    (hw : SExpr.evalF maDefs (F+1) c W = (w : ℂ))
    (hx : SExpr.evalF maDefs (F+1) c X = (x : ℂ)) :
    SExpr.evalF maDefs (F+2) c (SExpr.app "relV" [W, X]) = ((relNat w x : Nat) : ℂ) := by
  rw [ma_relV_unfold (F+1) c W X, hw, hx]
  set c' : Ctx := { c with vars := [("w", (w:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvw : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "w") = (w : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpow : SExpr.evalF maDefs (F+1) c' (SExpr.pow (.lit 2) (.var "w")) = ((2 ^ w : Nat) : ℂ) :=
    valN_pow maDefs (F+1) c' _ _ 2 w (evalF_lit_any _ _ _ _) (hvw (F+1))
  refine valN_iteCmp_eq maDefs (F+1) c' _ _ _ _
    (if Nat.testBit x w then 1 else 0) 1 (relNat w x)
    (ma_bit_value F c' (.var "x") (.var "w") x w (hvx F) (hvw F))
    (evalF_lit_any _ _ _ _) ?_ ?_
  · intro hcond
    have hb : Nat.testBit x w = true := by
      by_cases h : Nat.testBit x w
      · exact h
      · simp [h] at hcond
    rw [valN_sub maDefs (F+1) c' _ _ x (2 ^ w) (hvx (F+1)) hpow
          (two_pow_le_of_testBit x w hb)]
    have hfx := flip_eq_xor x w
    rw [hb, ite_eq_left rfl] at hfx
    rw [show relNat w x = x ^^^ 2 ^ w by unfold relNat; rw [hb]; simp, ← hfx]
  · intro hcond
    have hb : Nat.testBit x w = false := by
      by_cases h : Nat.testBit x w
      · simp [h] at hcond
      · simpa using! h
    rw [show relNat w x = x by unfold relNat; rw [hb]; simp]
    exact hvx (F+1)

/-! ### §12b The measuring driver — a released row is a per-wire support claim

`BasisRail.specTriple_of_basis_relabel` does not reach this row, and that is not a gap in the
rail: it demands `c_eval C (pureOf …) = pureOf …`, i.e. a pure output, and this gadget's output is
a two-term mixture — the record wire `c[cb]` carries the measurement outcome, so the two branches
differ at that wire.  What survives is `satisfiesWriter`, which constrains only the band the
`ensures` names; the mixture lives entirely off that band.

So the driver here asks for exactly the fact `satisfiesWriter_of_support` consumes, and it is the
same one-sided per-wire statement (`proj w dim b * σ = σ`) the release calculus already produces. -/
theorem specTriple_of_basis_support
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        Writer.proj de fuel c' dim post
            * c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false)))
          = c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false))))) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ hpre]
  show satisfiesWriter de fuel c' dim post (c_eval C (pureOf dim _))
  exact satisfiesWriter_of_support _ _ _ _ _ _
    (c_eval_conjTranspose C _ (outer_conjTranspose _)) hc'


/-! ## §13 `gidneyMeasLastRev` — the lane's first measuring row

```
gadget gidneyMeasLastRev[q: 3*i+3, c: cb+1](i, cb):
  if i ≠ 0: CX(3*(i-1)+2, 3*i+2)
  H(3*i+2)
  measure 3*i+2 ↦ c[cb]
  when c[cb]: X(3*i+1); CZ(3*i, 3*i+1); X(3*i+1); X(3*i+2)
ensures {{ |vMLast(i, x)⟩_q[0, 3*i+3) }}
```

Every row in §6–§11 is a `pureOf → pureOf` relabel.  **This one is not, and cannot be**:
`MeasAdderState.StL_release_refuted` proves that no basis-function ledger entry exists for the
release cell — `H` makes the outcome genuinely 50/50, the outcome is written to slot `cb`, and no
later gate clears it, so the output is an honest two-term mixture.  ⇒ `specTriple_of_basis_relabel`
is unavailable here and §13a supplies the weaker driver the row actually needs.

**And the row is still true, because `specTriple`'s `ensures` is a *writer*.**  A bare writer
names a band and constrains that band only.  The two mixture legs differ exactly at wire `cb`,
which lies outside `q[0, 3*i+3)`; on the band they are the same assignment.  So the obligation is
one-sided support at each leg, and `satisfiesWriter_of_support` + `writer_proj_support` close it.

**The block's `requires 3*i + 3 ≤ cb` is load-bearing twice**, and both are places where the row
would be false without it:
  1. `mxInto_chan_mixture` demands `f s = false` — a record write is `s := s XOR outcome`, so on a
     slot that is already set the two cancel, the guard reads `false`, and the reset never fires.
     `hg1cb` is that fact, and it holds because `cb` is above the band the `assumes` writes.
  2. the `ensures` cells all have `p.1 < 3*i+3 ≤ cb`, which is what makes the `update … cb true`
     leg agree with the band — i.e. what makes the outcome bit invisible to the writer.

`i` is written `J+1`, which is the block's `requires 1 ≤ i` — the same device `gidneyLast` (§8)
uses, and what makes the compile-time `if i ≠ 0` reduce structurally so the lowering stays a `rfl`.
At `i = 0` the prefix would be `CX(2,2)`, a self-loop, and `c_eval_cx_basis`'s `c ≠ t` is exactly
what rules it out. -/

/-! ### §13a The driver for a non-relabelling row — now on the rail

`specTriple_of_writer_support` moved to `FormalRV/QParamSpec/Basis/MeasChainBasis.lean` §6
(namespace `FormalRV.QParamSpec.BasisMeasChain`) and is exported back to this namespace below, so
every use site in this file and in the lanes is unchanged and there is exactly one definition.

`specTriple_of_basis_relabel` bakes in `c_eval C (pureOf …) = pureOf (act …)`, which a mixture can
never meet.  This is the same theorem with that conjunct removed: it does the `underBinders` /
`asWriter` / `toVec_of_isBasis` plumbing and hands the row a bare `satisfiesWriter` goal, which a
mixture can meet.  It belongs on the rail because nothing in it mentions this lane: it is the
entry point every measuring row needs. -/

export FormalRV.QParamSpec.BasisMeasChain (specTriple_of_writer_support)

/-! ### §13b `vMLast` — the arithmetic half

`vMLast(i,x) = relV(3*i+2, cxV(3*(i-1)+2, 3*i+2, x))`: the prefix `CX`, and then the release of
the carry wire.  `relV` — the arithmetic of that release — is read once in §12a and reused here;
what is left below is the outer `vMLast` layer and the fuel that carries it. -/

abbrev vMLastBody : SExpr :=
  SExpr.app "relV"
    [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.app "cxV"
       [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        .var "x"]]

theorem vMLast_lookup : maDefs.find? (fun p => p.1 == "vMLast")
    = some ("vMLast", { params := ["i","x"], body := vMLastBody }) := rfl

theorem ma_vMLast_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vMLast" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vMLastBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vMLast_lookup]
  rfl

/-- the Nat reading of the file's `vMLast` — pinned to the parse by `ma_vMLast_value`. -/
def vMLastNat (I x : Nat) : Nat :=
  relNat (3*I+2) (cxNat (3*(I-1)+2) (3*I+2) x)

/-- `vMLast` is the body of `gidneyMeasLastRev`, as arithmetic.  Six `.app` levels deep —
    the same depth as `vLast` (§8), because `relV`'s two levels replace `ccxV`'s two. -/
theorem ma_vMLast_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+5) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+5) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+6) c (SExpr.app "vMLast" [Ie, Xe]) = ((vMLastNat I x : Nat) : ℂ) := by
  rw [ma_vMLast_unfold (F+5) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 2 (e3i f) (evalF_lit_any _ _ _ _)
  -- `3*(i-1)+2` is monus at `i = 0`; `valN_sub` cannot fire without the block's `requires 1 ≤ i`.
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*(I-1)) 2
      (evalF_mul_nat _ _ _ _ _ 3 (I-1) (evalF_lit_any _ _ _ _)
        (valN_sub _ _ _ _ _ I 1 (hvi f) (evalF_lit_any _ _ _ _) hI1)) (evalF_lit_any _ _ _ _)
  have h1 := ma_cxV_value F c' _ _ _ (3*(I-1)+2) (3*I+2) x (eC (F+3)) (eA (F+3)) (hvx (F+3))
  exact ma_relV_value (F+3) c' _ _ (3*I+2) (cxNat (3*(I-1)+2) (3*I+2) x) (eA (F+4)) h1

/-! ### §13c the spec pins -/

theorem gidneyMeasLastRev_binders : maGidneyMeasLastRevReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))] := rfl

theorem gidneyMeasLastRev_assumes : maGidneyMeasLastRevReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

theorem gidneyMeasLastRev_ensures : maGidneyMeasLastRevReq.ensures
    = some { ket := .w (.ketE (.app "vMLast" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

/-! ### §13d The lowering, with the compile-time branch resolved

Note the asymmetry, which is `toBaseCom`'s: the qubit indices carry `off`, the record slot `cb`
does not.  Same shape `mz_lower` records in the Primer lane, and it is why a gadget's `c[cb]` is a
bare wire in the caller's classical space. -/

theorem gidneyMeasLastRev_lower (dim off J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1), ("cb", CB)]
        (Circ.call "gidneyMeasLastRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("i", J+1), ("cb", CB)] off
      = some (Com.useq
          (Com.embedU (BaseUCom.CNOT (off+(3*J+2)) (off+(3*(J+1)+2))))
          (Com.useq (Com.embedU (BaseUCom.H (off+(3*(J+1)+2))))
            (Com.useq (Com.meas (off+(3*(J+1)+2)) (Com.embedU (BaseUCom.X CB)) Com.cskip)
              (Com.meas CB
                (Com.useq (Com.embedU (BaseUCom.X (off+(3*(J+1)+1))))
                  (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                      (off+(3*(J+1))) (off+(3*(J+1)+1)) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                    (Com.useq (Com.embedU (BaseUCom.X (off+(3*(J+1)+1))))
                              (Com.embedU (BaseUCom.X (off+(3*(J+1)+2)))))))
                Com.cskip)))) := rfl

/-! ### §13e The fixup is inert — borrowed, not re-derived

`CZ(a,b)` parses to `Circ.ctrl a (Circ.Rz b (.lit 0))` (`Parser.lean:1281`), so the corpus's
`X(3i+1); CZ(3i,3i+1); X(3i+1)` is `MeasAdderState.maFix (3i) (3i+1)` — the same `Circ`, and
`maFix_fixes_smul_pureOf` is the same theorem.  Nothing about the phase is re-proved here. -/

/-- the lowered `X t ; CZ r t ; X t` — the corpus's `when` body minus the reset. -/
noncomputable def mlrFix (dim I : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
    (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz (3*I) (3*I+1)
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (Com.embedU (BaseUCom.X (3*I+1))))

theorem mlrFix_fixes (dim I : Nat) (hd : 3*I+1 < dim) (z : ℂ) (g : Nat → Bool) :
    c_eval (mlrFix dim I) (z • pureOf dim g) = z • pureOf dim g := by
  have h : c_eval
      (Com.useq (Com.embedU (BaseUCom.X (0 + (3*I+1))))
        (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
            (0 + 3*I) (0 + (3*I+1)) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
          (Com.embedU (BaseUCom.X (0 + (3*I+1)))))) (z • pureOf dim g) = z • pureOf dim g :=
    maFix_fixes_smul_pureOf dim [] ([] : VarEnv) 0 (GExpr.lit (3*I)) (GExpr.lit (3*I+1))
      (by show 0 + 3*I < dim; omega) (by show 0 + (3*I+1) < dim; omega)
      (by show 3*I ≠ 3*I+1; omega) _
      (maFix_toBaseCom dim [] ([] : VarEnv) 0 (GExpr.lit (3*I)) (GExpr.lit (3*I+1))) z g
  simp only [Nat.zero_add] at h
  exact h

/-! ### §13f The row

Three steps and nothing else: the prefix `CX` relabels (§2 + §4c), `mxInto_chan_mixture` runs the
release exactly (it is stated on the lowered term, so it is genv-free and citable here), and the
released assignment is the band write of the `ensures` value (§9c's `update_writeBits_range`, whose
`hO` comes from `testBit_relNat`).

`mxInto_chan_mixture` wants the `when` body as `Com.useq Pc (X q)`; the parser right-nests, so
the lowered body is `A ⨾ (B ⨾ (C ⨾ D))`.  The two `Com`s are not equal — but `c_eval` of both
reduces to `c_eval D ∘ c_eval C ∘ c_eval B ∘ c_eval A`, so the `have hmix : … := …` below is a
defeq re-association and no `c_useq_assoc` rewriting is needed. -/

set_option maxHeartbeats 4000000 in
theorem gidneyMeasLastRev_correct (F : Nat) (c : Ctx) (dim I CB : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I)
    (hdim : 3*I+3 ≤ dim) (hcbd : CB + 1 ≤ dim) (hcb : 3*I+3 ≤ CB) :
    specTriple maGidneyMeasLastRevReq maDefs (F+6) c dim
      (Com.useq
        (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (Com.useq (Com.embedU (BaseUCom.H (3*I+2)))
          (Com.useq (Com.meas (3*I+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
            (Com.meas CB
              (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                    (3*I) (3*I+1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                  (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                            (Com.embedU (BaseUCom.X (3*I+2))))))
              Com.cskip)))) := by
  refine specTriple_of_writer_support maGidneyMeasLastRevReq maDefs (F+6) c dim _ _ _
    gidneyMeasLastRev_assumes gidneyMeasLastRev_ensures rfl ?_
  rw [gidneyMeasLastRev_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  -- `i` and `cb` are gadget parameters, not spec binders: they survive `withVar "x"` untouched.
  have hli : cc.lookupVar "i" = (I : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using! hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)) = ((3*I+3 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 3
      (evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)) (evalF_lit_any _ _ _ _)
  have hvalue : SExpr.evalF maDefs (F+6) cc (SExpr.app "vMLast" [SExpr.var "i", SExpr.var "x"])
      = ((vMLastNat I jx : Nat) : ℂ) :=
    ma_vMLast_value F cc (SExpr.var "i") (SExpr.var "x") I jx (hvi (F+5)) (hvx (F+5)) hI1
  -- the three basis assignments: in, after the prefix CX, and after the release
  set g0 := writeBits (List.range (3*I+3)) jx (fun _ => false) with hg0
  set V := cxNat (3*(I-1)+2) (3*I+2) jx with hVdef
  set g1 := writeBits (List.range (3*I+3)) V (fun _ => false) with hg1
  set h0 := writeBits (List.range (3*I+3)) (vMLastNat I jx) (fun _ => false) with hh0
  have hin : basisOf maDefs (F+6) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))
      (fun _ => false) = g0 := by
    simp only [basisOf, wires_range_zero maDefs (F+6) cc _ (3*I+3) (hN (F+6)),
               valN_toN (hvx (F+6)), hg0]
  -- `3*(I-1)+2 ≠ 3*I+2` is `requires 1 ≤ i`: at `i = 0` the monus aliases control onto target.
  have hcx : c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)) : BaseCom dim)
      (pureOf dim g0) = pureOf dim g1 := by
    rw [show pureOf dim g0 = f_to_vec dim g0 * (f_to_vec dim g0)ᴴ from rfl,
        c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) g0]
    exact congrArg (pureOf dim) (cxAct_band (3*I+3) (3*(I-1)+2) (3*I+2) jx (by omega) (by omega))
  -- The record slot starts clear.  This is `requires 3*i+3 ≤ cb`.
  have hg1cb : g1 CB = false := by rw [hg1, writeBits_range, ite_eq_right (by omega)]
  -- the release, exactly — a two-term mixture, not a `pureOf`
  have hmix : c_eval
      (Com.useq (Com.embedU (BaseUCom.H (3*I+2)))
        (Com.useq (Com.meas (3*I+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
          (Com.meas CB
            (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
              (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                  (3*I) (3*I+1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                          (Com.embedU (BaseUCom.X (3*I+2))))))
            Com.cskip)) : BaseCom dim) (pureOf dim g1)
      = ((1 : ℂ)/2) • pureOf dim (update (update g1 (3*I+2) false) CB true)
        + ((1 : ℂ)/2) • pureOf dim (update g1 (3*I+2) false) :=
    mxInto_chan_mixture dim (3*I+2) CB (by omega) (by omega) (by omega) (mlrFix dim I)
      (fun z g => mlrFix_fixes dim I (by omega) z g) g1 hg1cb
  -- …and the released assignment is the band write of the `ensures` value
  have hclear : update g1 (3*I+2) false = h0 := by
    have hO : ∀ j, j ≠ 3*I+2 → Nat.testBit (vMLastNat I jx) j = Nat.testBit V j := by
      intro j hj
      show Nat.testBit (relNat (3*I+2) V) j = _
      rw [testBit_relNat, ite_eq_right hj]
    have hb : Nat.testBit (vMLastNat I jx) (3*I+2) = false := relNat_bit_self (3*I+2) V
    have hu := update_writeBits_range (3*I+3) (3*I+2) V (vMLastNat I jx) (by omega) hO
    rw [hb] at hu
    rw [hg1, hh0]
    exact hu
  have hchan : c_eval
      (Com.useq
        (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (Com.useq (Com.embedU (BaseUCom.H (3*I+2)))
          (Com.useq (Com.meas (3*I+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
            (Com.meas CB
              (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                    (3*I) (3*I+1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                  (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                            (Com.embedU (BaseUCom.X (3*I+2))))))
              Com.cskip))) : BaseCom dim) (pureOf dim g0)
      = ((1 : ℂ)/2) • pureOf dim (update h0 CB true) + ((1 : ℂ)/2) • pureOf dim h0 := by
    show c_eval _ (c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)) : BaseCom dim)
      (pureOf dim g0)) = _
    rw [hcx, hmix, hclear]
  -- the residual `underBinders … []` is definitionally the body but `rw` cannot see through it.
  show satisfiesWriter maDefs (F+6) cc dim _ _
  rw [hin, hchan]
  have hcells : ∀ p ∈ writerCells maDefs (F+6) cc
      (Writer.ketE (SExpr.app "vMLast" [SExpr.var "i", SExpr.var "x"])
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))),
      p.1 < 3*I+3 ∧ p.2 = Nat.testBit (vMLastNat I jx) p.1 :=
    writerCells_range_mem maDefs (F+6) cc _ _ (3*I+3) (vMLastNat I jx) (hN (F+6)) hvalue
  refine satisfiesWriter_of_support maDefs (F+6) cc dim _ _ ?_ ?_
  · -- Hermiticity: each leg is an outer product and `1/2` is real
    simp [pureOf, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  · -- one-sided support, leg by leg.  the `cb`-leg agrees because `p.1 < 3*i+3 ≤ cb`.
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        writer_proj_support maDefs (F+6) cc dim _ rfl (update h0 CB true) (by
          intro p hp
          obtain ⟨hlt, hval⟩ := hcells p hp
          refine ⟨by omega, ?_⟩
          simp only [update]
          rw [ite_eq_right (by omega : ¬ (p.1 = CB)), hh0, writeBits_range, ite_eq_left hlt]
          exact hval.symm),
        writer_proj_support maDefs (F+6) cc dim _ rfl h0 (by
          intro p hp
          obtain ⟨hlt, hval⟩ := hcells p hp
          refine ⟨by omega, ?_⟩
          rw [hh0, writeBits_range, ite_eq_left hlt]
          exact hval.symm)]

/-! ### §13g The two halves meet -/

theorem gidneyMeasLastRev_meets_its_spec (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hIc : c.lookupVar "i" = ((J+1 : Nat) : ℂ))
    (hdim : 3*(J+1)+3 ≤ dim) (hcbd : CB + 1 ≤ dim) (hcb : 3*(J+1)+3 ≤ CB)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1), ("cb", CB)]
            (Circ.call "gidneyMeasLastRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("i", J+1), ("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasLastRevReq maDefs (F+6) c dim C := by
  rw [gidneyMeasLastRev_lower] at hC
  simp only [Nat.zero_add] at hC
  cases hC
  exact gidneyMeasLastRev_correct F c dim (J+1) CB hIc (by omega) hdim hcbd hcb

/-- **The anti-vacuity witness.**  `1 ≤ i`, `3*i+3 ≤ dim`, `cb+1 ≤ dim`, `3*i+3 ≤ cb`, the
    `Ctx` binding for `i` and `hC` are all discharged together at a concrete point, and `hC` is
    supplied by the corpus's own lowering rather than assumed — so no circuit hypothesis and no
    context hypothesis survives.  `i = 1`, `cb = 6`, `dim = 7`. -/
theorem gidneyMeasLastRev_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 7,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("i", 0+1), ("cb", 6)]
          (Circ.call "gidneyMeasLastRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 7 [("i", 0+1), ("cb", 6)] 0 = some C
      ∧ specTriple maGidneyMeasLastRevReq maDefs (F+6)
          { vars := [("i", ((1 : Nat) : ℂ))] } 7 C :=
  ⟨_, gidneyMeasLastRev_lower 7 0 0 6,
    gidneyMeasLastRev_meets_its_spec F { vars := [("i", ((1 : Nat) : ℂ))] } 7 0 6
      rfl (by omega) (by omega) (by omega) _ (gidneyMeasLastRev_lower 7 0 0 6)⟩

/-- **And the witness is not at a degenerate parameter.**  A witness whose loop range is empty
    or whose cell aliases itself proves nothing; each clause below rules one of those out.

  * `i = 1` is the smallest value `requires 1 ≤ i` admits, and it is exactly where the prefix
    `CX(3*(i-1)+2, 3*i+2)` stops being a self-loop: at `i = 0` the monus makes control `= 2 =`
    target and `c_eval_cx_basis`'s `c ≠ t` is unavailable.  At `i = 1` it is `CX(2,5)` — two
    distinct wires, both inside the band `q[0,6)`, so the prefix really runs.
  * `cb = 6` is the smallest slot `requires 3*i+3 ≤ cb` admits — the first slot strictly above the
    data band — and it is distinct from the measured wire `5`, which is `mxInto_chan_mixture`'s
    `j ≠ s`.  `dim = 7` is then the smallest width carrying both `3*i+3 ≤ dim` and `cb+1 ≤ dim`.
  * `vMLast` moves the value there: `32 ↦ 0` (the release clears wire 5) and `36 ↦ 4` (the prefix
    CX fires and the release clears).  A parameter where `vMLast` were the identity would exercise
    neither cell — `4 ↦ 4` is that case, and it is a fixed point only because the two cells cancel
    on wire 5, which is itself evidence that both ran. -/
theorem gidneyMeasLastRev_witness_is_not_degenerate :
    (3*(1-1)+2 : Nat) ≠ 3*1+2
    ∧ (3*1+3 : Nat) ≤ 6 ∧ (6 : Nat) + 1 ≤ 7 ∧ (3*1+3 : Nat) ≤ 7 ∧ (6 : Nat) ≠ 3*1+2
    ∧ vMLastNat 1 32 = 0 ∧ vMLastNat 1 36 = 4 ∧ vMLastNat 1 4 = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    · show relNat _ (cxNat _ _ _) = _
      decide

/-- **The release is load-bearing in the `ensures`, not decoration.**  A proof that stopped after
    the prefix `CX` would be about `cxNat`, and `cxNat` disagrees with `vMLast` on the released
    wire — so it would not meet this block's cells. -/
theorem gidneyMeasLastRev_release_is_load_bearing :
    Nat.testBit (vMLastNat 1 4) 5 ≠ Nat.testBit (cxNat 2 5 4) 5 := by decide


/-- **The `requires` this row leans on, pinned to the parse.**  `hcb : 3*i+3 ≤ cb` is not an
    assumption the row invented: `6605c469` put the record-band separation into the `.prog` and the
    fourth conjunct below is it.  A `rfl`, so it goes red if the conjunct is ever dropped — which
    matters because `specTriple` does not read `requires` at all, so nothing else in this file
    would notice (`the-obligation-must-BE-the-parse-not-a-lean-def`). -/
theorem gidneyMeasLastRev_requires_pinned : maGidneyMeasLastRevReq.requires
    = (SProp'.cmp CmpOp.le (SExpr.lit 1) (SExpr.var "i")).and
        ((SProp'.cmp CmpOp.le
            (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 3))
            (SExpr.var "dim")).and
          ((SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.var "cb") (SExpr.lit 1)) (SExpr.var "dim")).and
            (SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 3))
              (SExpr.var "cb")))) := rfl

end FormalRV.Examples.MeasAdder
