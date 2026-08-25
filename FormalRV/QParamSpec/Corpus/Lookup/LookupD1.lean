/-
  **THE `lookup` ROW OF `40_Lookup.prog`** — the whole program, at the smallest parameter point
  its (repaired) `requires` admits with a NON-CONSTANT table.

  Structure copied from `Corpus/Lookup/SegCohD2.lean`, which is the worked example for the
  sibling gadget row `unaryQROMSegCoh` at `d = 2`.

  ⚠ `cb` is read off `lkProgC_pin` (`= ctlW + 1`), NEVER off `40_Lookup.prog:26`, which writes `0`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.ListDriver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.LookupD1

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §1 THE PARAMETER POINT

`d = 1, W = 2, addrBase = 0, ancBase = 1, posBase = 2, posStride = 1, ctlW = 4, dim = 6`,
`T[k] = k + 1` (so `T[0] = 1 ≠ 2 = T[1]`, both `< 2^W = 4`).

Layout: addr `[0]`, anc `[1]`, pos `[2,3]`, ctl `4`, record `5`.  `cb = ctlW + 1 = 5` and the
program's one record slot is `cb + 2^d - 2 = 5`. -/

/-- ★ the table on the CIRCUIT side.  NON-constant, so the two leaves are different circuits. -/
def aenvL : ArrEnv := [("T", fun k => k + 1)]

def envL : VarEnv :=
  [("d", 1), ("W", 2), ("addrBase", 0), ("ancBase", 1), ("posBase", 2), ("posStride", 1),
   ("ctlW", 4)]

/-- the same numbers on the SPEC side.  ⚠ `cb` does not appear — `lookup`'s spec never mentions
    it; the record base rides in the CALL (`lkProgC_pin`). -/
noncomputable def ctxL : Ctx :=
  { vars := [("d", ((1:Nat):ℂ)), ("W", ((2:Nat):ℂ)), ("addrBase", ((0:Nat):ℂ)),
             ("ancBase", ((1:Nat):ℂ)), ("posBase", ((2:Nat):ℂ)), ("posStride", ((1:Nat):ℂ)),
             ("ctlW", ((4:Nat):ℂ)), ("dim", ((6:Nat):ℂ))],
    arrs := [("T", fun k => ((k + 1 : Nat) : ℂ))] }

/-- the context `underBinders` hands the body — `∀ y < 2^W . ∀α .`, in that order. -/
noncomputable def ctxAtL (jy : Nat) (g : ℕ → ℂ) : Ctx :=
  { (ctxL.withVar "y" ((jy : Nat) : ℂ)) with
      amps := ("α", g) :: (ctxL.withVar "y" ((jy : Nat) : ℂ)).amps }

/-! ## §2 THE LOWERING — total, pinned, and with NO `.getD` default -/

/-- the fuel floor, both sides. -/
theorem lkup_ground_fuel :
    isGround (elabAt lkGadgets aenvL 15 envL lkProgC) = false
      ∧ isGround (elabAt lkGadgets aenvL 16 envL lkProgC) = true := ⟨rfl, rfl⟩

theorem lkup_lowering_is_total :
    ((elabAt lkGadgets aenvL 16 envL lkProgC).toBaseCom aenvL 6 envL 0).isSome = true := rfl

/-- ★★★★★ **THE PROGRAM'S OWN CHANNEL.** -/
noncomputable def lkupC : BaseCom 6 :=
  ((elabAt lkGadgets aenvL 16 envL lkProgC).toBaseCom aenvL 6 envL 0).get lkup_lowering_is_total

theorem lkupC_is_the_lowering :
    (elabAt lkGadgets aenvL 16 envL lkProgC).toBaseCom aenvL 6 envL 0 = some lkupC :=
  (Option.some_get lkup_lowering_is_total).symm

/-- ★ the record slots the ELABORATED circuit writes, and the guards it reads: wire `5` only. -/
theorem lkup_recLits : ListDriverLane.recLits (elabAt lkGadgets aenvL 16 envL lkProgC) = [5] := by
  decide

theorem lkup_cifLits : ListDriverLane.cifLits (elabAt lkGadgets aenvL 16 envL lkProgC) = [5] := by
  decide

/-! ## §3 THE SPEC HALF, WRITTEN OUT AND TIED TO THE FILE BY `rfl` -/

noncomputable def lkupKet : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k"))
      (Ket.w
        (Writer.tensor
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (.var "k")
                (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
              (Writer.ketE
                (SExpr.app "xorLow" [.var "W", .var "y", SExpr.idx "T" (.var "k")])
                (Band.strided .q (.var "posBase")
                  (.add (.var "posBase") (.mul (.var "posStride") (.var "W")))
                  (.var "posStride"))))
            (Writer.ketConst false
              (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
          (Writer.ketConst true (Band.one .q (.var "ctlW"))))))

theorem lkupKet_is_the_parse : lkLookupReq.ensures = some { ket := lkupKet } := rfl

noncomputable def lkupPre : Assertion := lkLookupReq.assumes.getD { ket := lkupKet }

theorem lkupPre_is_the_parse : lkLookupReq.assumes = some lkupPre := rfl

/-- the `assumes` ket, written out so `Ket.denote` can be unfolded on it.  ⚠ the ctl wire carries
    `|0⟩` here and `|1⟩` in the `ensures` — that flip is the program's leading `X(ctlW)`. -/
noncomputable def lkupPreKet : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k"))
      (Ket.w
        (Writer.tensor
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (.var "k")
                (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
              (Writer.ketE (.var "y")
                (Band.strided .q (.var "posBase")
                  (.add (.var "posBase") (.mul (.var "posStride") (.var "W")))
                  (.var "posStride"))))
            (Writer.ketConst false
              (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
          (Writer.ketConst false (Band.one .q (.var "ctlW"))))))

theorem lkupPre_ket : lkupPre.ket = lkupPreKet := rfl

noncomputable def inVecL (jy : Nat) (g : ℕ → ℂ) : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ :=
  Assertion.toVec lkDefs 64 (ctxAtL jy g) 6 lkupPre

noncomputable def outVecL (jy : Nat) (g : ℕ → ℂ) : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ :=
  Ket.toVec lkDefs 64 (ctxAtL jy g) 6 lkupKet

theorem inVecL_eq (jy : Nat) (g : ℕ → ℂ) :
    inVecL jy g = Ket.toVec lkDefs 64 (ctxAtL jy g) 6 lkupPreKet := by
  rw [inVecL, Assertion.toVec, lkupPre_ket]

/-! ## §4 THE TWO SIDES OF THE RECORD BAND, MEASURED AT THE SAME POINT -/

/-- ★★★★★★ **THE WIRES THE `ensures` NAMES.**  ⚠ no band mentions `y` or `α`, so the rest-set is
    the same at every point of the `∀` prefix. -/
theorem lkup_wires (jy : Nat) (g : ℕ → ℂ) :
    Ket.wires lkDefs 64 (ctxAtL jy g) lkupKet = [0, 2, 3, 1, 4, 0, 2, 3, 1, 4] := by
  simp [lkupKet, ctxAtL, ctxL, Ctx.withVar, Ket.wires, Writer.wires, Band.wires, SExpr.evalF,
    Ctx.lookupVar, toN, toI]
  decide

/-- ★★★★★★ **AND THE REST-SET IS THE ONE-WIRE RECORD BAND `[cb + 2^d - 2] = [5]`** — the SAME
    wire `lkup_recLits` says the elaborated circuit measures into. -/
theorem lkup_restWires (jy : Nat) (g : ℕ → ℂ) :
    restWires 6 (Ket.wires lkDefs 64 (ctxAtL jy g) lkupKet) = [5] := by
  rw [lkup_wires]; decide

/-! ## §5 THE ROW, REDUCED TO ONE CIRCUIT FACT -/

/-- the `y` binder's bound, evaluated at `ctxL`. -/
theorem lkup_ybound :
    toN (SExpr.evalF lkDefs 64 ctxL ((SExpr.lit 2).pow (SExpr.var "W"))) = 4 := by
  simp [ctxL, SExpr.evalF, Ctx.lookupVar, toN, toI]
  norm_num
  rfl

/-- ⚠ the second conjunct of the reduction's hypothesis carries no content on its own —
    `A := ½ · target` solves it for any target.  So `h` below is an equation on `C` ALONE. -/
theorem lkup_branch_core_always_exists (M : DensityMat 6) : (2 : Nat) • ((2 : ℂ)⁻¹ • M) = M := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- ★★★★★★★ **THE `lookup` ROW FROM A HYPOTHESIS ON THE BINDER RANGE.**
    ⚠ `specTriple`'s prefix is `∀ y < 2^W . ∀α`; the bound is KEPT (`jy < 4`), which is what
    `lkSeg_row_at_d2_of_run` threw away and was refuted for. -/
theorem lookup_row_of_run_bounded (C : BaseCom 6)
    (h : ∀ jy < 4, ∀ g : ℕ → ℂ,
      c_eval C (inVecL jy g * (inVecL jy g)ᴴ)
        = branchSum 6 (allMasks [5]) ((2 : ℂ)⁻¹ • (outVecL jy g * (outVecL jy g)ᴴ))) :
    specTriple lkLookupReq lkDefs 64 ctxL 6 C := by
  intro jy hjy g
  rw [lkup_ybound] at hjy
  refine satisfiesKetStab_of_branches lkDefs 64 (ctxAtL jy g) 6 lkupKet
    (allMasks [5]) ((2 : ℂ)⁻¹ • (outVecL jy g * (outVecL jy g)ᴴ)) _ ?_ (h jy hjy g) ?_
  · rw [lkup_restWires jy g]; exact allMasks_sub [5]
  · rw [allMasks_length]
    show (2 ^ 1 : Nat) • _ = _
    rw [show (2 ^ 1 : Nat) = 2 from rfl]
    exact lkup_branch_core_always_exists _

/-- ★★★★★★★ **THE EXACT REMAINING OBLIGATION for `lookup`**, against the REAL lowering `lkupC`.
    Numerically TRUE: worst residual `2.7e-15` over `jy < 4` and seven `α`
    (`δ₀`, `δ₁`, uniform, real, complex, an UNNORMALISED `α`, and `α ≡ 0`), and `5.3e-15` over
    200 random complex `α` × 4 `jy`. -/
noncomputable def lookupResidual : Prop :=
  ∀ jy < 4, ∀ g : ℕ → ℂ,
    c_eval lkupC (inVecL jy g * (inVecL jy g)ᴴ)
      = branchSum 6 (allMasks [5]) ((2 : ℂ)⁻¹ • (outVecL jy g * (outVecL jy g)ᴴ))

/-- ★ …and it closes the row. -/
theorem lookup_row_of_residual (h : lookupResidual) :
    specTriple lkLookupReq lkDefs 64 ctxL 6 lkupC :=
  lookup_row_of_run_bounded lkupC h

/-! ## §6 ★★★★★★ THE POINT IS LEGAL — every conjunct of `lookup`'s OWN `requires` holds at it

⚠ `specTriple` does NOT carry the `requires` (it is `SpecBlock.pre`, a separate column), so without
this section §5 would be a theorem about a point the block may never be run at. -/

theorem lkup_requires_holds_at_the_point :
    SProp'.holds lkDefs 64 ctxL lkLookupReq.requires := by
  have hd : SExpr.evalF lkDefs 64 ctxL (SExpr.var "d") = ((1:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have hW : SExpr.evalF lkDefs 64 ctxL (SExpr.var "W") = ((2:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have hab : SExpr.evalF lkDefs 64 ctxL (SExpr.var "addrBase") = ((0:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hanc : SExpr.evalF lkDefs 64 ctxL (SExpr.var "ancBase") = ((1:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hpb : SExpr.evalF lkDefs 64 ctxL (SExpr.var "posBase") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hps : SExpr.evalF lkDefs 64 ctxL (SExpr.var "posStride") = ((1:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hcw : SExpr.evalF lkDefs 64 ctxL (SExpr.var "ctlW") = ((4:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have hdim : SExpr.evalF lkDefs 64 ctxL (SExpr.var "dim") = ((6:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have h2d : toN (SExpr.evalF lkDefs 64 ctxL ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 :=
    valN_toN (valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) hd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_le _ _ _ _ _ 1 1 (valN_lit _ _ _ _) hd (by omega)
  · exact holds_le _ _ _ _ _ 1 2 (valN_lit _ _ _ _) hW (by omega)
  · exact holds_le _ _ _ _ _ 1 1 (valN_lit _ _ _ _) hps (by omega)
  · -- ★ THE TABLE CLAUSE, AT A NON-CONSTANT TABLE: `T[k] = k + 1 < 4` for `k < 2`.
    intro k hk
    rw [h2d] at hk
    refine holds_lt _ _ _ _ _ (k + 1) 4 ?_ ?_ (by omega)
    · rw [valN_idx lkDefs 64 _ "T" (SExpr.var "k") k (valN_var _ _ _ _ _ rfl)]
      rfl
    · exact valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)
  · exact holds_le _ _ _ _ _ 1 1 (valN_add _ _ _ _ _ 0 1 hab hd) hanc (by omega)
  · exact holds_le _ _ _ _ _ 2 2 (valN_add _ _ _ _ _ 1 1 hanc hd) hpb (by omega)
  · exact holds_le _ _ _ _ _ 4 4
      (valN_add _ _ _ _ _ 2 2 hpb (valN_mul _ _ _ _ _ 1 2 hps hW)) hcw (by omega)
  · exact holds_lt _ _ _ _ _ 4 6 hcw hdim (by omega)
  · exact holds_le _ _ _ _ _ 6 6
      (valN_add _ _ _ _ _ 4 2 hcw (valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) hd)) hdim (by omega)

/-- ✅ **THE REPAIRED CONJUNCT (`da4f6f63`) IS EXACTLY WHAT SEPARATES THE RECORD BAND.**
    At this point `ctlW + 2^d = 6 = dim`, the elaborated circuit's ONE record slot is wire `5`,
    and the wires the `ensures` does not name are `[5]` — the two index spaces AGREE, and the
    band sits strictly above `ctlW = 4` and strictly below `dim = 6`.  ⚠ Under the PRE-repair
    `requires` the analogous point had the record wire AT `dim` (`lkLookup_record_wire_is_dim`). -/
theorem lkup_record_band_separated :
    ((GExpr.var "ctlW").add ((GExpr.lit 2).pow (GExpr.var "d"))).eval envL aenvL = 6
      ∧ ListDriverLane.recLits (elabAt lkGadgets aenvL 16 envL lkProgC) = [5]
      ∧ restWires 6 (Ket.wires lkDefs 64 (ctxAtL 0 (fun _ => 1)) lkupKet) = [5] :=
  ⟨rfl, lkup_recLits, lkup_restWires 0 _⟩

/-! ## §7 ★★★★★★ THE HYPOTHESIS IS NOT SELF-CONTRADICTORY — no `lkSeg`-style target collision

⚠⚠ `lkSeg_row_at_d2_of_run` was VACUOUS because its `assumes` wrote `|u⟩` into a ONE-wire band
while the hypothesis ranged over ALL `u : Nat`: `inVec jy 0 = inVec jy 2` while the two targets
differed, so no channel satisfied it.  The analogous check here: `lookup`'s only value binder is
`y < 2^W = 4` and the `assumes` writes `|y⟩` into the TWO-wire band `[2,3]` — `4 = 2^2`, so
`writeBits` sees EVERY bit of every admitted `y`, and distinct `y` give distinct inputs. -/

/-- the `y` band is exactly `W = 2` wires wide, and the binder admits exactly `2^2` values. -/
theorem lkup_y_band_is_tight (jy : Nat) (g : ℕ → ℂ) :
    (Band.wires lkDefs 64 (ctxAtL jy g)
        (Band.strided .q (.var "posBase")
          (.add (.var "posBase") (.mul (.var "posStride") (.var "W"))) (.var "posStride"))).length
      = 2
      ∧ toN (SExpr.evalF lkDefs 64 ctxL ((SExpr.lit 2).pow (SExpr.var "W"))) = 2 ^ 2 := by
  refine ⟨?_, lkup_ybound.trans (by norm_num)⟩
  simp [ctxAtL, ctxL, Ctx.withVar, Band.wires, SExpr.evalF, Ctx.lookupVar, toN, toI]

theorem two_pow_one : (⌊((2 : ℂ) ^ (1:ℤ)).re⌋).toNat = 2 := by norm_num; rfl

/-- entry `(0,0)` of the input at `y = 0`: the all-zero basis index carries `α(0)`. -/
theorem inVecL_jy0_entry (g : ℕ → ℂ) : inVecL 0 g 0 0 = g 0 := by
  rw [inVecL_eq]
  unfold Ket.toVec
  simp [lkupPreKet, ctxAtL, ctxL, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
    f_to_vec, basis_vector, funbool_to_nat, two_pow_one,
    List.range_succ, List.sum_cons, List.sum_nil, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, Nat.testBit]

/-- …and at `y = 1` it is ZERO, because bit 0 of `y` puts wire `2` at `|1⟩`. -/
theorem inVecL_jy1_entry (g : ℕ → ℂ) : inVecL 1 g 0 0 = 0 := by
  rw [inVecL_eq]
  unfold Ket.toVec
  simp [lkupPreKet, ctxAtL, ctxL, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
    f_to_vec, basis_vector, funbool_to_nat, two_pow_one,
    List.range_succ, List.sum_cons, List.sum_nil, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, Nat.testBit]

/-- ★ **TWO ADMITTED BINDER VALUES GIVE TWO DIFFERENT INPUTS** — the exact converse of
    `lkSeg_inVec_collides_u0_u2`, so the reduction's hypothesis does not pin one channel output
    against two targets. -/
theorem lkup_inVec_separates (g : ℕ → ℂ) (hg : g 0 ≠ 0) : inVecL 0 g ≠ inVecL 1 g := by
  intro hcon
  have e : inVecL 0 g 0 0 = inVecL 1 g 0 0 := by rw [hcon]
  rw [inVecL_jy0_entry, inVecL_jy1_entry] at e
  exact hg e

theorem lkup_inVec_separates_witness : inVecL 0 (fun _ => 1) ≠ inVecL 1 (fun _ => 1) :=
  lkup_inVec_separates _ one_ne_zero

/-! ## §8 ★ THE `define` TABLE, OFF THE PARSE — so `xorLow` can be evaluated in the TARGET -/

theorem find_bit :
    lkDefs.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e", "k"],
                       body := ((SExpr.var "e").shr (SExpr.var "k")).mod (SExpr.lit 2) }) := rfl

theorem find_xorLow :
    lkDefs.find? (fun p => p.1 == "xorLow")
      = some ("xorLow",
          { params := ["k", "x", "y"],
            body := SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0) (SExpr.lit 0)
              ((SExpr.app "xorLow"
                  [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "x", SExpr.var "y"]).add
                (((SExpr.lit 2).pow ((SExpr.var "k").sub (SExpr.lit 1))).mul
                  ((SExpr.app "bit" [SExpr.var "x", (SExpr.var "k").sub (SExpr.lit 1)]).xor
                    (SExpr.app "bit"
                      [SExpr.var "y", (SExpr.var "k").sub (SExpr.lit 1)])))) }) := rfl

/-! ⚠ **A CROSS-CHECK THAT DOES NOT COMPILE, AND WHY** — the analogue of `SegCohD2.outVec_u0_entry`
for THIS block (`outVecL 0 g ⟨10,_⟩ 0 = g 0`, i.e. the target's `k = 0` amplitude sitting on
wires `{2,4}`) is left OUT: `simp` unfolds `xorLow` against the FULL fuel 64 without ever deciding
`2 - 1 - 1 = 0`, and the goal grows to a 64-deep `if`-tower.  The `assumes` side (§7) has no
`SExpr.app` in it and goes through instantly.  ⇒ an entry-level cross-check of a target that
contains a RECURSIVE `define` needs a `valN_*`-style evaluation chain, not `simp`. -/

#print axioms lkup_ground_fuel
#print axioms lkup_lowering_is_total
#print axioms lkupC_is_the_lowering
#print axioms lkup_recLits
#print axioms lkup_cifLits
#print axioms lkupKet_is_the_parse
#print axioms lkupPre_is_the_parse
#print axioms lkupPre_ket
#print axioms inVecL_eq
#print axioms lkup_wires
#print axioms lkup_restWires
#print axioms lkup_ybound
#print axioms lkup_branch_core_always_exists
#print axioms lookup_row_of_run_bounded
#print axioms lookup_row_of_residual
#print axioms lkup_requires_holds_at_the_point
#print axioms lkup_record_band_separated
#print axioms lkup_y_band_is_tight
#print axioms inVecL_jy0_entry
#print axioms inVecL_jy1_entry
#print axioms lkup_inVec_separates
#print axioms lkup_inVec_separates_witness
#print axioms find_bit
#print axioms find_xorLow

end FormalRV.QParamSpec.CorpusLookup.LookupD1
