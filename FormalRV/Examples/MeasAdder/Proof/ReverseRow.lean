import FormalRV.Examples.MeasAdder.Proof.FirstRevAndReleaseRows

/-!
# MeasAdder rows: vRevSeg and the gidneyMeasReverse row

This part gives `vRevSeg` its value chain (`vRevSegNat`, `ma_vRevSeg_value`, `vRevSegNat_foldl`) and
proves row (a), the composite `gidneyMeasReverse`. The Nat and `BasisFn` models of the reverse cells
agree on a band (`vMLast_band`, `vMInt_band`, `vMFirst_band`, `vRevSeg_band`), the release cell's
channel is stated once in `bandMix` form (`ma_release_chan`), the three corpus reverse cells become
`MxLC` entries (`MxLC_maLastRev`, `MxLC_maIntRev`, `MxLC_maFirstRev`), and the composite lowering
`maRev_lower` with `MxLC_maRev` gives `gidneyMeasReverse_correct`.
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
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.Examples.MeasAdder.Ancilla (OneAt projAt_conj_comm projAt_conj_proj
  zeroAt_release_cell zeroAt_X_of_oneAt)
open FormalRV.Examples.MeasAdder.Spec (maFix maFix_toBaseCom maFix_fixes_smul_pureOf
  mxInto_chan_mixture)

/-! ## §17 `vRevSeg` as a value

Every other `v*` define here has a `*Nat` companion and a fuel-bounded `ma_*_value` lemma;
`vRevSeg` and `vAll` are the two that the rows `gidneyMeasReverse` and `gidneyAddMeasured` name in
their `ensures`, and this section gives `vRevSeg` its value chain, which §18 consumes.

These rows take the writer arm of `specTriple` (`(Req.ensures.bind Assertion.asWriter).isSome` is
`true`; `asWriter` returns `none` only when the ket is a Σ-sum), and no frame rule is needed: the
writer's projector distributes over the mixture (`bandMix_support`) because every branch differs
only on record slots, which sit above the data band by the block's own `3*n ≤ cb`.  The
composition goes through `MxL` / `MxL_push'` / `MxL_seq'` (`State.lean`, `Basis/MeasChainBasis.lean`),
`bandMix` / `bandMix_succ_low`, and `specTriple_of_basis_mixture` (§16f), with
`measANDNRelease_correct` (§16h) as its worked example. -/

/-- the Nat reading of the file's `vRevSeg`.  `vRevSeg(m+1,j,x) = vMInt(j - m, vRevSeg(m,j,x))`,
    so the recursion applies `vMInt` at a DESCENDING index and the innermost application is at
    `j`, not at `j - m`. -/
def vRevSegNat : Nat → Nat → Nat → Nat
  | 0,     _, x => x
  | m + 1, j, x => vMIntNat (j - m) (vRevSegNat m j x)

abbrev vRevSegBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "m") (.lit 0) (.var "x")
    (SExpr.app "vMInt"
      [SExpr.sub (.var "j") (SExpr.sub (.var "m") (.lit 1)),
       SExpr.app "vRevSeg" [SExpr.sub (.var "m") (.lit 1), .var "j", .var "x"]])

theorem vRevSeg_lookup : maDefs.find? (fun p => p.1 == "vRevSeg")
    = some ("vRevSeg", { params := ["m","j","x"], body := vRevSegBody }) := rfl

theorem ma_vRevSeg_unfold (F : Nat) (c : Ctx) (M J X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vRevSeg" [M, J, X])
      = SExpr.evalF maDefs F
          { c with vars := [("m", SExpr.evalF maDefs F c M),
                            ("j", SExpr.evalF maDefs F c J),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vRevSegBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vRevSeg_lookup]
  rfl

/-- **`vRevSeg` AS A VALUE.**

**THE FUEL GROWS BY TWO PER LEVEL AND THE CONSTANT IS `ma_vMInt_value`'s, NOT MINE.**  That
lemma puts its call at `F+8` with its arguments at `F+7`; the recursive `vRevSeg` sits in an
ARGUMENT, so one level costs 1 to enter `vRevSeg` plus the gap `vMInt` opens.  The bound is
`F + 2*m + 9`, and at level `m+1` the inner call lands at exactly `F + 2*m + 9` — the IH.

`hmj : m ≤ j` IS LOAD-BEARING, NOT HOUSEKEEPING.  `ma_vMInt_value` demands `1 ≤ I`, and the
index here is `j - m`; at `m = j` the innermost application is `vMInt 1` and one step further
would be `vMInt 0`, which that lemma refuses.  The corpus meets it exactly: the row instantiates
at `m = j = n-2`. -/
theorem ma_vRevSeg_value (j x : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Je Xe : SExpr), m ≤ j →
      (∀ f, SExpr.evalF maDefs f c Me = (m : ℂ)) →
      (∀ f, SExpr.evalF maDefs f c Je = (j : ℂ)) →
      -- ONE FUEL, NOT `∀ f`, AND THE DIFFERENCE IS THE WHOLE LEMMA'S REACHABILITY.
      --   `SExpr.evalF`'s zero-fuel arm is `| 0, _, .app _ _ => 0` (QParamExpr.lean:443), so a
      --   `∀ f` hypothesis on `Xe` FORCES `x = 0` the moment `Xe` is an application — and the row
      --   this lemma exists for puts `vMLast[n-1, x]` in exactly that slot.  Stated with `∀ f`
      --   the lemma is UNSATISFIABLE at its own use site: green, clean, and unusable.
      SExpr.evalF maDefs (F + 2*m + 8) c Xe = (x : ℂ) →
      SExpr.evalF maDefs (F + 2*m + 9) c (SExpr.app "vRevSeg" [Me, Je, Xe])
        = ((vRevSegNat m j x : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Je Xe _ hM hJ hX
      have hf : F + 2*0 + 9 = (F+8) + 1 := by omega
      rw [hf, ma_vRevSeg_unfold (F+8) c Me Je Xe, hM (F+8), hJ (F+8),
          show SExpr.evalF maDefs (F+8) c Xe = ((x : Nat) : ℂ) by simpa using hX]
      set c' : Ctx := { c with vars := [("m", ((0:Nat):ℂ)), ("j", ((j:Nat):ℂ)),
                                        ("x", ((x:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq maDefs (F+8) c' _ _ _ _ 0 0 (vRevSegNat 0 j x)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) (fun _ => ?_) (fun h => absurd rfl h)
      show SExpr.evalF maDefs (F+8) c' (SExpr.var "x") = _
      exact valN_var _ _ _ _ _ rfl
  | succ M ih =>
      intro F c Me Je Xe hmj hM hJ hX
      have hf : F + 2*(M+1) + 9 = (F + 2*M + 10) + 1 := by omega
      rw [hf, ma_vRevSeg_unfold (F + 2*M + 10) c Me Je Xe,
          hM (F + 2*M + 10), hJ (F + 2*M + 10),
          show SExpr.evalF maDefs (F + 2*M + 10) c Xe = ((x : Nat) : ℂ) by simpa using hX]
      set c' : Ctx := { c with vars := [("m", (((M+1):Nat):ℂ)), ("j", ((j:Nat):ℂ)),
                                        ("x", ((x:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq maDefs (F + 2*M + 10) c' _ _ _ _ (M+1) 0 (vRevSegNat (M+1) j x)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) (fun h => absurd h (by omega)) (fun _ => ?_)
      -- the index `j - (m-1)` and the recursive call, both at `F + 2*M + 9`
      have hidx : ∀ f, SExpr.evalF maDefs f c'
          (SExpr.sub (.var "j") (SExpr.sub (.var "m") (.lit 1))) = (((j - M : Nat)) : ℂ) := by
        intro f
        have h1 : SExpr.evalF maDefs f c' (SExpr.sub (.var "m") (.lit 1))
            = ((M : Nat) : ℂ) := by
          have := valN_sub maDefs f c' (.var "m") (.lit 1) (M+1) 1
            (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _)
          simpa using this
        exact valN_sub maDefs f c' (.var "j") (SExpr.sub (.var "m") (.lit 1)) j M
          (valN_var maDefs f c' "j" j rfl) h1 (by omega)
      have hrec : SExpr.evalF maDefs (F + 2*M + 9) c'
          (SExpr.app "vRevSeg" [SExpr.sub (.var "m") (.lit 1), .var "j", .var "x"])
          = ((vRevSegNat M j x : Nat) : ℂ) := by
        refine ih F c' (SExpr.sub (.var "m") (.lit 1)) (.var "j") (.var "x") (by omega)
          (fun f => ?_)
          (fun f => valN_var maDefs f c' "j" j rfl)
          (valN_var maDefs _ c' "x" x rfl)
        have := valN_sub maDefs f c' (.var "m") (.lit 1) (M+1) 1
          (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _)
        simpa using this
      have hfm : F + 2*M + 10 = (F + 2*M + 2) + 8 := by omega
      rw [hfm]
      show SExpr.evalF maDefs ((F + 2*M + 2) + 8) c' (SExpr.app "vMInt" [_, _]) = _
      refine ma_vMInt_value (F + 2*M + 2) c' _ _ (j - M) (vRevSegNat M j x) ?_ ?_ (by omega)
      · have : F + 2*M + 2 + 7 = F + 2*M + 9 := by omega
        rw [this]; exact hidx _
      · have : F + 2*M + 2 + 7 = F + 2*M + 9 := by omega
        rw [this]; exact hrec

/-- ANTI-VACUITY — reachable over the corpus's own `maDefs` at `m = j = 2`: two real levels of
the `vMInt` nesting, indices `2` then `1` (the tightest `1 ≤ I` allows), AT A VALUE THAT MOVES.

**THE FIRST VERSION OF THIS WITNESS WAS ITSELF VACUOUS, TWICE OVER.**  It used `x = 7`, and
`vRevSegNat 2 2 7 = 7` — the IDENTITY, so the lemma would have stayed green if `vRevSeg` were
`fun _ _ x => x`.  `x = 292 ↦ 1732` is a genuine three-stage move; 3072 of the first 4096 inputs
move, so hitting a fixed point was luck, not scarcity. -/
theorem ma_vRevSeg_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF maDefs (F + 2*2 + 9) c
        (SExpr.app "vRevSeg" [.lit 2, .lit 2, .lit 292])
      = ((vRevSegNat 2 2 292 : Nat) : ℂ) :=
  ma_vRevSeg_value 2 292 2 F c _ _ _ (by omega)
    (fun _ => evalF_lit_any _ _ _ _) (fun _ => evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

/-- and the witness really is non-degenerate — the value MOVES. -/
theorem ma_vRevSeg_witness_is_not_the_identity : vRevSegNat 2 2 292 ≠ 292 := by decide

/-! ### the loop ⟷ define bridge

The gadget body is `for 0 ≤ k < n-2: gidneyMeasInteriorRev(n-2-k, …)`, i.e. a `foldl` applying
`vMInt` at a DESCENDING index; the `define` is a right-nested recursion.  This says they are the
same function — the same shape `majWordN_foldl` and `bandWordN_foldl` carry for their words.

THE DIRECTIONS AGREE, AND THAT IS CHECKED HERE RATHER THAN ASSUMED.  `(List.range m).foldl`
applies `k = 0` FIRST, and `vRevSegNat (m+1)` applies `vMIntNat (j-m)` OUTERMOST — i.e. LAST.  So
the loop's first trip is the recursion's innermost application.  Had they disagreed the row would
need a `List.reverse`, which is what `inverse-folds-peel-opposite-ends` records going wrong. -/
theorem vRevSegNat_foldl (j x : Nat) : ∀ m : Nat,
    (List.range m).foldl (fun v k => vMIntNat (j - k) v) x = vRevSegNat m j x := by
  intro m
  induction m with
  | zero => rfl
  | succ M ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-- and the loop's own index spelling — trip `k` of `for k < n-2` calls `gidneyMeasInteriorRev`
    at `n-2-k`, which is `j - k` at `j := n-2`.  Stated so the row does not have to re-derive it. -/
theorem vRevSegNat_foldl_at (n x : Nat) :
    (List.range (n-2)).foldl (fun v k => vMIntNat ((n-2) - k) v) x
      = vRevSegNat (n-2) (n-2) x :=
  vRevSegNat_foldl (n-2) x (n-2)

#print axioms ma_vRevSeg_value
#print axioms ma_vRevSeg_value_is_satisfiable
#print axioms vRevSegNat_foldl

end FormalRV.Examples.MeasAdder

/-! # §18  The three program/composite rows — `gidneyMeasReverse`, `gidneyAddMeasured`, `measAdder`.

§17's blocker paragraph is RETRACTED IN PLACE (see the note there): the composition calculus
it called missing already EXISTS, this lane already imports it, and these rows were never on the
`none` arm.  Nothing in `QParamMeaning.lean` changed. -/


namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

/-! ## P1 `bandMix` is Hermitian and lives under any projector that only reads below the band

BOTH MOVED to `FormalRV/QParamSpec/Basis/MeasChainBasis.lean` §2 and exported back here.
Neither mentions a gadget, a program or an artifact — they are facts about `bandMix`, which is
itself on the rail now. -/

export FormalRV.QParamSpec.BasisMeasChain (bandMix_conjT bandMix_support)

/-! ## P2 the Nat model and the BasisFn model of the reverse cells agree on a band -/

theorem cxA_eq_cxAct (a b : Nat) : cxA a b = cxAct a b := rfl

theorem relA_eq_cxAct (w : Nat) : relA w = cxAct w w := by
  funext f k
  show update f w false k = update f w (xor (f w) (f w)) k
  rw [Bool.xor_self]

theorem relA_band (W w v : Nat) (hw : w < W) :
    relA w (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (relNat w v) (fun _ => false) := by
  rw [relA_eq_cxAct, cxAct_band W w w v hw hw, relNat_eq_cxNat]

theorem vMLast_band (W I v : Nat) (h : 3*I+3 ≤ W) :
    vMLast I (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vMLastNat I v) (fun _ => false) := by
  show relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) _) = _
  rw [cxA_eq_cxAct, cxAct_band W (3*(I-1)+2) (3*I+2) v (by omega) (by omega),
    relA_band W (3*I+2) _ (by omega)]
  rfl

theorem vMInt_band (W I v : Nat) (h : 3*I+5 ≤ W) :
    vMInt I (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vMIntNat I v) (fun _ => false) := by
  show relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) (cxA (3*I+2) (3*(I+1))
        (cxA (3*I+2) (3*(I+1)+1) _))) = _
  rw [cxA_eq_cxAct, cxA_eq_cxAct, cxA_eq_cxAct,
    cxAct_band W (3*I+2) (3*(I+1)+1) v (by omega) (by omega),
    cxAct_band W (3*I+2) (3*(I+1)) _ (by omega) (by omega),
    cxAct_band W (3*(I-1)+2) (3*I+2) _ (by omega) (by omega),
    relA_band W (3*I+2) _ (by omega)]
  rfl

theorem vMFirst_band (W v : Nat) (h : 5 ≤ W) :
    vMFirst (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vMFirstNat v) (fun _ => false) := by
  show relA 2 (cxA 2 3 (cxA 2 4 _)) = _
  rw [cxA_eq_cxAct, cxA_eq_cxAct,
    cxAct_band W 2 4 v (by omega) (by omega),
    cxAct_band W 2 3 _ (by omega) (by omega),
    relA_band W 2 _ (by omega)]
  rfl

theorem vRevSeg_band (W J : Nat) (h : 3*J+5 ≤ W) : ∀ (m v : Nat),
    vRevSeg J m (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vRevSegNat m J v) (fun _ => false) := by
  intro m
  induction m with
  | zero => intro v; rfl
  | succ m ih =>
      intro v
      show vMInt (J - m) (vRevSeg J m _) = _
      rw [ih v, vMInt_band W (J - m) _ (by omega)]
      rfl

end FormalRV.Examples.MeasAdder

/-! ## P3 the release cell's channel, once, in `bandMix` form -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix
open FormalRV.Framework.BaseCom

theorem ma_release_chan (dim I CB : Nat) (hd : 3*I+2 < dim) (hsd : CB < dim)
    (hne : CB ≠ 3*I+2) (h : BasisFn) (hh : h CB = false) :
    c_eval (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))) (pureOf dim h)
      = bandMix dim CB 1 (relA (3*I+2) h) := by
  have hm := mxInto_chan_mixture dim (3*I+2) CB hd hsd (Ne.symm hne) (mlrFix dim I)
    (fun z g => mlrFix_fixes dim I (by omega) z g) h hh
  refine Eq.trans hm ?_
  show _ = ((1:ℂ)/2) • (pureOf dim (relA (3*I+2) h)
      + pureOf dim (update (relA (3*I+2) h) (CB+0) true))
  rw [Nat.add_zero, smul_add]
  exact add_comm _ _

/-! ## P4 the BaseCom-level mixture ledger

`MxLC`, `MxLC_seq'` and `MxLC_pure_seq` MOVED to
`FormalRV/QParamSpec/Basis/MeasChainBasis.lean` §5 and are exported back here.

**THIS IS THE RULE THE `IsPairChannel` TABLE CANNOT STATE.**  Every canonical composition
rule in `FormalRV/QParamSpec/Triple/SpecTripleCallFrame.lean` takes `hpair : IsPairChannel`, and a pair channel
maps a coherence to a coherence while a MEASUREMENT maps it to a MIXTURE.  `MxLC` is what a
measuring callee DOES satisfy, `MxLC_seq'` composes two of them, and `MxLC_pure_seq` composes a
unitary prefix with a measuring tail.  Keeping them in this example-named file is what kept them
out of reach of `FormalRV/QParamSpec/Basis/Arithmetic/MxLCFold.lean` and `Basis/ForgetMix.lean`, which had to import THIS file —
an upward edge from the rail into `Examples/`.  `MxLC_revLoop` below stays: it names this lane's
`vMInt` / `vRevSeg`. -/

export FormalRV.QParamSpec.BasisMeasChain (MxLC MxLC_seq' MxLC_pure_seq)

theorem MxLC_revLoop {dim : Nat} (cell : Nat → BaseCom dim) (cb J : Nat) (hcbn : 3*J+4 < cb)
    (hcell : ∀ k, k < J → MxLC dim (cb+1+k) 1 (cell k) (vMInt (J-k))) :
    ∀ m, m ≤ J → MxLC dim (cb+1) m
        ((List.range m).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (vRevSeg J m) := by
  intro m
  induction m with
  | zero => intro _ f _; rfl
  | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact MxLC_seq' (dim := dim) cb (cb+1) m 1 (m+1) _ _ (vRevSeg J m) (vMInt (J-m))
        (by omega) rfl (ih (by omega)) (hcell m (by omega))
        (Frames_vRevSeg cb J (by omega) m) (Frames_vMInt cb (J-m) (by omega))

end FormalRV.Examples.MeasAdder

/-! ## P5 the three corpus reverse cells, as `MxLC` entries -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

noncomputable def maLastRevCom (dim I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
    (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))

noncomputable def maIntRevCom (dim I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))

noncomputable def maFirstRevCom (dim CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
    (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
      (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat)))))

/-- one `CX` relabels a basis state. -/
theorem ma_cx_chan (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CNOT a b) : BaseCom dim) (pureOf dim f)
      = pureOf dim (cxA a b f) := by
  show c_eval (Com.embedU (BaseUCom.CNOT a b)) (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [c_eval_cx_basis dim a b ha hb hab f]
  rfl

theorem MxLC_maLastRev (dim I CB : Nat) (hI : 1 ≤ I) (hd : 3*I+2 < dim) (hsd : CB < dim)
    (hcb : 3*I+2 < CB) :
    MxLC dim CB 1 (maLastRevCom dim I CB) (vMLast I) :=
  MxLC_pure_seq (dim := dim) CB CB 1 _ _
    (cxA (3*(I-1)+2) (3*I+2)) (relA (3*I+2)) (le_refl CB)
    (fun f => ma_cx_chan dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f)
    (fun h hh => ma_release_chan dim I CB hd hsd (by omega) h
      (by have := hh 0 (by omega); simpa using this))
    (Frames_cxA CB (3*(I-1)+2) (3*I+2) (by omega) (by omega))

set_option maxHeartbeats 1000000 in
theorem MxLC_maIntRev (dim I CB : Nat) (hI : 1 ≤ I) (hd : 3*I+4 < dim) (hsd : CB < dim)
    (hcb : 3*I+4 < CB) :
    MxLC dim CB 1 (maIntRevCom dim I CB) (vMInt I) := by
  have h3 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) f)) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
      (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))
      (cxA (3*(I-1)+2) (3*I+2)) (relA (3*I+2)) (le_refl CB)
      (fun f => ma_cx_chan dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f)
      (fun h hh => ma_release_chan dim I CB (by omega) hsd (by omega) h
        (by have := hh 0 (by omega); simpa using this))
      (Frames_cxA CB (3*(I-1)+2) (3*I+2) (by omega) (by omega))
  have h2 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
          (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))
      (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) (cxA (3*I+2) (3*(I+1)) f))) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (cxA (3*I+2) (3*(I+1)))
      (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) f)) (le_refl CB)
      (fun f => ma_cx_chan dim (3*I+2) (3*(I+1)) (by omega) (by omega) (by omega) f)
      h3 (Frames_cxA CB (3*I+2) (3*(I+1)) (by omega) (by omega))
  exact MxLC_pure_seq (dim := dim) CB CB 1
    (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))
    (cxA (3*I+2) (3*(I+1)+1))
    (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) (cxA (3*I+2) (3*(I+1)) f))) (le_refl CB)
    (fun f => ma_cx_chan dim (3*I+2) (3*(I+1)+1) (by omega) (by omega) (by omega) f)
    h2 (Frames_cxA CB (3*I+2) (3*(I+1)+1) (by omega) (by omega))

set_option maxHeartbeats 1000000 in
theorem MxLC_maFirstRev (dim CB : Nat) (hd : 4 < dim) (hsd : CB < dim) (hcb : 4 < CB) :
    MxLC dim CB 1 (maFirstRevCom dim CB) vMFirst := by
  have h2 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
        (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (fun f => relA 2 (cxA 2 3 f)) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT 2 3))
      (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat))))
      (cxA 2 3) (relA 2) (le_refl CB)
      (fun f => ma_cx_chan dim 2 3 (by omega) (by omega) (by omega) f)
      (fun h hh => ma_release_chan dim 0 CB (by omega) hsd (by omega) h
        (by have := hh 0 (by omega); simpa using this))
      (Frames_cxA CB 2 3 (by omega) (by omega))
  exact MxLC_pure_seq (dim := dim) CB CB 1
    (Com.embedU (BaseUCom.CNOT 2 4))
    (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
      (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
    (cxA 2 4) (fun f => relA 2 (cxA 2 3 f)) (le_refl CB)
    (fun f => ma_cx_chan dim 2 4 (by omega) (by omega) (by omega) f)
    h2 (Frames_cxA CB 2 4 (by omega) (by omega))

end FormalRV.Examples.MeasAdder

/-! ## P6 the composite lowering of `gidneyMeasReverse`, and its `MxLC` -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

noncomputable def maLastRevComAt (dim off I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
    (relCom dim (off+(3*I)) (off+(3*I+1)) (off+(3*I+2)) CB (-(Real.pi / (2:ℝ)^(0:Nat))))

noncomputable def maIntRevComAt (dim off I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)+1))))
    (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
        (relCom dim (off+(3*I)) (off+(3*I+1)) (off+(3*I+2)) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))

noncomputable def maFirstRevComAt (dim off CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+4)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+3)))
      (relCom dim (off+0) (off+1) (off+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))))

theorem maLastRevComAt_zero (dim I CB : Nat) :
    maLastRevComAt dim 0 I CB = maLastRevCom dim I CB := by
  simp only [maLastRevComAt, maLastRevCom, Nat.zero_add]

theorem maIntRevComAt_zero (dim I CB : Nat) :
    maIntRevComAt dim 0 I CB = maIntRevCom dim I CB := by
  simp only [maIntRevComAt, maIntRevCom, Nat.zero_add]

theorem maFirstRevComAt_zero (dim CB : Nat) :
    maFirstRevComAt dim 0 CB = maFirstRevCom dim CB := rfl

/-- the whole reverse sweep, lowered — a leaf, a `for` at a SYMBOLIC trip count, a leaf. -/
theorem maRev_lower (dim off J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 20 [("n", J+2), ("cb", CB)]
        (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J+2), ("cb", CB)] off
      = some (Com.useq (maLastRevComAt dim off (J+1) CB)
          (Com.useq ((List.range J).foldl
              (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip)
            (maFirstRevComAt dim off (CB+J+1)))) := by
  have hA : (FormalRV.QParam.elabAt maGadgets [] 18 [("n", J+2), ("cb", CB)]
      (Circ.call "gidneyMeasLastRev"
        [(GExpr.var "n").sub (GExpr.lit 1), GExpr.var "cb"]
        (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim [("n", J+2), ("cb", CB)] off
      = some (maLastRevComAt dim off (J+1) CB) := rfl
  have hC : (FormalRV.QParam.elabAt maGadgets [] 17 [("n", J+2), ("cb", CB)]
      (Circ.call "gidneyMeasFirstRev"
        [((GExpr.var "cb").add (GExpr.var "n")).sub (GExpr.lit 1)]
        (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim [("n", J+2), ("cb", CB)] off
      = some (maFirstRevComAt dim off (CB+J+1)) := rfl
  have hB : (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt maGadgets [] 16 (("k", 0+k) :: [("n", J+2), ("cb", CB)])
          (Circ.call "gidneyMeasInteriorRev"
            [((GExpr.var "n").sub (GExpr.lit 2)).sub (GExpr.var "k"),
             ((GExpr.var "cb").add (GExpr.lit 1)).add (GExpr.var "k")]
            (MapExpr.gen (GExpr.var "#i")))) J).toBaseCom [] dim [("n", J+2), ("cb", CB)] off
      = some ((List.range J).foldl
          (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip) := by
    refine toBaseCom_unrollAsc [] dim [("n", J+2), ("cb", CB)] off _ _ ?_ J
    intro k
    rw [Nat.zero_add]
    rfl
  show (match (FormalRV.QParam.elabAt maGadgets [] 18 [("n", J+2), ("cb", CB)]
                 (Circ.call "gidneyMeasLastRev"
                   [(GExpr.var "n").sub (GExpr.lit 1), GExpr.var "cb"]
                   (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim [("n", J+2), ("cb", CB)] off,
              (match (FormalRV.QParam.unrollAsc
                        (fun k => FormalRV.QParam.elabAt maGadgets [] 16
                          (("k", 0+k) :: [("n", J+2), ("cb", CB)])
                          (Circ.call "gidneyMeasInteriorRev"
                            [((GExpr.var "n").sub (GExpr.lit 2)).sub (GExpr.var "k"),
                             ((GExpr.var "cb").add (GExpr.lit 1)).add (GExpr.var "k")]
                            (MapExpr.gen (GExpr.var "#i")))) J).toBaseCom
                        [] dim [("n", J+2), ("cb", CB)] off,
                     (FormalRV.QParam.elabAt maGadgets [] 17 [("n", J+2), ("cb", CB)]
                       (Circ.call "gidneyMeasFirstRev"
                         [((GExpr.var "cb").add (GExpr.var "n")).sub (GExpr.lit 1)]
                         (MapExpr.gen (GExpr.var "#i")))).toBaseCom
                         [] dim [("n", J+2), ("cb", CB)] off with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [hA, hB, hC]

end FormalRV.Examples.MeasAdder

/-! ## P7 the reverse sweep's mixture, composed -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

noncomputable def maRevCom (dim J CB : Nat) : BaseCom dim :=
  Com.useq (maLastRevComAt dim 0 (J+1) CB)
    (Com.useq ((List.range J).foldl
        (fun acc k => Com.useq acc (maIntRevComAt dim 0 (J-k) (CB+1+k))) Com.cskip)
      (maFirstRevComAt dim 0 (CB+J+1)))

theorem maRev_lower_zero (dim J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 20 [("n", J+2), ("cb", CB)]
        (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J+2), ("cb", CB)] 0
      = some (maRevCom dim J CB) :=
  maRev_lower dim 0 J CB

theorem maRevCom_eq (dim J CB : Nat) :
    maRevCom dim J CB
      = Com.useq (maLastRevCom dim (J+1) CB)
          (Com.useq ((List.range J).foldl
              (fun acc k => Com.useq acc (maIntRevCom dim (J-k) (CB+1+k))) Com.cskip)
            (maFirstRevCom dim (CB+J+1))) := by
  simp only [maRevCom, maLastRevComAt_zero, maIntRevComAt_zero, maFirstRevComAt_zero]

set_option maxHeartbeats 1000000 in
theorem MxLC_maRev (dim J CB : Nat) (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB)
    (hcbd : CB + (J+2) ≤ dim) :
    MxLC dim CB (J+2) (maRevCom dim J CB) (vRev J) := by
  rw [maRevCom_eq]
  have hloop : MxLC dim (CB+1) J
      ((List.range J).foldl
        (fun acc k => Com.useq acc (maIntRevCom dim (J-k) (CB+1+k))) Com.cskip)
      (vRevSeg J J) :=
    MxLC_revLoop (dim := dim) (fun k => maIntRevCom dim (J-k) (CB+1+k)) CB J (by omega)
      (fun k hk => MxLC_maIntRev dim (J-k) (CB+1+k) (by omega) (by omega) (by omega) (by omega))
      J (le_refl J)
  have hfr : MxLC dim (CB+1+J) 1 (maFirstRevCom dim (CB+J+1)) vMFirst := by
    rw [show CB+J+1 = CB+1+J from by omega]
    exact MxLC_maFirstRev dim (CB+1+J) (by omega) (by omega) (by omega)
  have htail : MxLC dim (CB+1) (J+1)
      (Com.useq ((List.range J).foldl
          (fun acc k => Com.useq acc (maIntRevCom dim (J-k) (CB+1+k))) Com.cskip)
        (maFirstRevCom dim (CB+J+1)))
      (fun f => vMFirst (vRevSeg J J f)) :=
    MxLC_seq' (dim := dim) CB (CB+1) J 1 (J+1) _ _ (vRevSeg J J) vMFirst
      (by omega) rfl hloop hfr
      (Frames_vRevSeg CB J (by omega) J) (Frames_vMFirst CB (by omega))
  exact MxLC_seq' (dim := dim) CB CB 1 (J+1) (J+2) _ _
    (vMLast (J+1)) (fun f => vMFirst (vRevSeg J J f)) (le_refl CB) (by omega)
    (MxLC_maLastRev dim (J+1) CB (by omega) (by omega) (by omega) (by omega))
    htail
    (Frames_vMLast CB (J+1) (by omega))
    (Frames_comp CB (vRevSeg J J) vMFirst
      (Frames_vRevSeg CB J (by omega) J) (Frames_vMFirst CB (by omega)))

end FormalRV.Examples.MeasAdder

/-! ## P8 row (a) — `gidneyMeasReverse` -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

theorem gidneyMeasReverse_binders : maGidneyMeasReverseReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.mul (.lit 3) (.var "n"))))] := rfl

theorem gidneyMeasReverse_assumes : maGidneyMeasReverseReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

theorem gidneyMeasReverse_ensures : maGidneyMeasReverseReq.ensures
    = some { ket := .w (.ketE
        (.app "vMFirst"
          [.app "vRevSeg"
            [SExpr.sub (.var "n") (.lit 2), SExpr.sub (.var "n") (.lit 2),
             .app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"]]])
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

set_option maxHeartbeats 2000000 in
theorem gidneyMeasReverse_correct (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim) :
    specTriple maGidneyMeasReverseReq maDefs (F + 2*J + 10) c dim (maRevCom dim J CB) := by
  refine specTriple_of_basis_mixture maGidneyMeasReverseReq maDefs (F + 2*J + 10) c dim _ _ _
    gidneyMeasReverse_assumes gidneyMeasReverse_ensures rfl ?_
  rw [gidneyMeasReverse_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hln : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((J+2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.mul (.lit 3) (.var "n"))
      = ((3*(J+2) : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 (J+2) (evalF_lit_any _ _ _ _) (hvn f)
  have hn1 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (.var "n") (.lit 1))
      = ((J+1 : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 1 (hvn f) (evalF_lit_any _ _ _ _) (by omega)
    simpa using h
  have hn2 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (.var "n") (.lit 2))
      = ((J : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 2 (hvn f) (evalF_lit_any _ _ _ _) (by omega)
    simpa using h
  -- the `ensures` VALUE, three `define` levels deep
  have hlast : SExpr.evalF maDefs (F+2*J+8) cc
      (SExpr.app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"])
      = ((vMLastNat (J+1) jx : Nat) : ℂ) := by
    have e : F+2*J+8 = (F+2*J+2) + 6 := by omega
    rw [e]
    exact ma_vMLast_value (F+2*J+2) cc _ _ (J+1) jx (hn1 _) (hvx _) (by omega)
  have hseg : SExpr.evalF maDefs (F+2*J+9) cc
      (SExpr.app "vRevSeg" [SExpr.sub (.var "n") (.lit 2), SExpr.sub (.var "n") (.lit 2),
        SExpr.app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"]])
      = ((vRevSegNat J J (vMLastNat (J+1) jx) : Nat) : ℂ) :=
    ma_vRevSeg_value J (vMLastNat (J+1) jx) J F cc _ _ _ (le_refl J) hn2 hn2 hlast
  have hvalue : SExpr.evalF maDefs (F+2*J+10) cc
      (SExpr.app "vMFirst"
        [SExpr.app "vRevSeg" [SExpr.sub (.var "n") (.lit 2), SExpr.sub (.var "n") (.lit 2),
          SExpr.app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"]]])
      = ((vMFirstNat (vRevSegNat J J (vMLastNat (J+1) jx)) : Nat) : ℂ) := by
    have e : F+2*J+10 = (F+2*J+3) + 7 := by omega
    rw [e]
    refine ma_vMFirst_value (F+2*J+3) cc _ _ ?_
    have e2 : F+2*J+3+6 = F+2*J+9 := by omega
    rw [e2]; exact hseg
  -- the input band write, and the composite action ON it
  have hbasis : basisOf maDefs (F+2*J+10) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.mul (.lit 3) (.var "n"))))
      (fun _ => false) = writeBits (List.range (3*(J+2))) jx (fun _ => false) := by
    simp only [basisOf, wires_range_zero maDefs (F+2*J+10) cc _ (3*(J+2)) (hW _),
      valN_toN (hvx _)]
  have hband : vRev J (writeBits (List.range (3*(J+2))) jx (fun _ => false))
      = writeBits (List.range (3*(J+2)))
          (vMFirstNat (vRevSegNat J J (vMLastNat (J+1) jx))) (fun _ => false) := by
    show vMFirst (vRevSeg J J (vMLast (J+1) _)) = _
    rw [vMLast_band (3*(J+2)) (J+1) jx (by omega),
      vRevSeg_band (3*(J+2)) J (by omega) J _,
      vMFirst_band (3*(J+2)) _ (by omega)]
  refine ⟨bandMix dim CB (J+2) (vRev J (writeBits (List.range (3*(J+2))) jx (fun _ => false))),
    bandMix_conjT dim CB (J+2) _, ?_, ?_⟩
  · refine bandMix_support dim CB _ (J+2) _ ?_
    intro h hh
    refine writer_proj_support maDefs (F+2*J+10) cc dim _ rfl h ?_
    intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+2*J+10) cc _ _ (3*(J+2))
      (vMFirstNat (vRevSegNat J J (vMLastNat (J+1) jx))) (hW _) hvalue p hp
    refine ⟨by omega, ?_⟩
    rw [hh p.1 (by omega), hband, writeBits_range, if_pos hlt]
    exact hval.symm
  · rw [hbasis]
    exact MxLC_maRev dim J CB (by omega) (by omega) (by omega) _
      (fun i hi => by rw [writeBits_range, if_neg (by omega)])

/-- **THE TWO HALVES MEET** — the circuit is the CORPUS's own lowering. -/
theorem gidneyMeasReverse_meets_its_spec (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 20 [("n", J+2), ("cb", CB)]
            (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("n", J+2), ("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasReverseReq maDefs (F + 2*J + 10) c dim C := by
  rw [maRev_lower_zero] at hC
  cases hC
  exact gidneyMeasReverse_correct F c dim J CB hNc hdim hcbn hcbd

/-- **ANTI-VACUITY.**  `2 ≤ n`, `3*n ≤ dim`, `cb + n ≤ dim`, `3*n ≤ cb` and `hC` are ALL
    discharged together at the SMALLEST point the `requires` admits — `n = 2`, `cb = 6`,
    `dim = 8` — and `hC` is SUPPLIED by the corpus's own lowering, not assumed. -/
theorem gidneyMeasReverse_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt maGadgets [] 20 [("n", 0+2), ("cb", 6)]
          (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 8 [("n", 0+2), ("cb", 6)] 0 = some C
      ∧ specTriple maGidneyMeasReverseReq maDefs (F + 2*0 + 10)
          { vars := [("n", ((2 : Nat) : ℂ))] } 8 C :=
  ⟨_, maRev_lower_zero 8 0 6,
    gidneyMeasReverse_meets_its_spec F { vars := [("n", ((2 : Nat) : ℂ))] } 8 0 6
      rfl (by omega) (by omega) (by omega) _ (maRev_lower_zero 8 0 6)⟩

/-- …AND THE WITNESS POINT IS ADMITTED BY THE PARSED `requires` ITSELF. -/
theorem gidneyMeasReverse_requires_is_satisfiable (F : Nat) :
    maGidneyMeasReverseReq.pre maDefs (F + 2*0 + 10)
      { vars := [("dim", ((8:Nat) : ℂ)), ("n", ((2:Nat) : ℂ)), ("cb", ((6:Nat) : ℂ))] } := by
  intro j _hj
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI] <;>
    norm_num

#print axioms gidneyMeasReverse_correct
#print axioms gidneyMeasReverse_meets_its_spec
#print axioms gidneyMeasReverse_row_is_satisfiable

end FormalRV.Examples.MeasAdder
