import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent

/-! # `gidneyCompare` as a coherent leaf row at its placement

The measured comparator on the register placed at `base`: `spec gidneyCompare` is
`∀ base < dim . ∀α .` over `Σ z < 2^dim . Σ x < 2^(2*n) . α(z + 2^dim*x)` in absolute
coordinates — every wire named on entry (the register word `z` on the slice below the record band
and on the slice above it, the two operand rails, the carry rail, the flag and the clean record
band), the record band — measured by the release — unnamed on exit, the comparison sign
`(-1)^cmpCarry(n, x%2^n, x>>n)` on the coefficient.  The row is proved from the lowered body
(`HoareCompareSweep.compare_family`): this unit is an arithmetic primitive and the boundary of the
coherent chain.

§1 the row;  §2 the label;  §3 the channel;  §4 the family as a density;  §5 the row at its
placement (`placed`, `placed_row`, `parsed_at`);  §6 the cells reading the per-basis consumers
take (`cells_of_placed`; the sign is a unit and the projector does not see it).  The shape and
the recipe are `HoareModAddSubCoherent`'s. -/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareCompareCoherent

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf outerOf_self)
open FormalRV.QParamSpec.Basis (mix cEval_mix)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.QParamSpec.BasisMixedEventDistance (forgetRest_normalized_mix)
open FormalRV.QParamSpec.BasisForget (mem_restWires restWires_lt)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ResourceProof (gDefs gGadgets gCmpReq)
open HoareCompareSweep (comparisonPhase compare_family records_as_source_band)
open HoareCompareSource (sourceCommand source_command_agrees)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareConstAddCoherent
  (PlacedRow writeBits_ite1 writeBits_ite3 clear_ite1 clear_ite3 testBit_div_pow)

/-! ## §1 The row -/

def baseE : SExpr := .var "base"
def railEnd : SExpr := .add baseE (.mul (.lit 3) (.var "n"))
def flagAt : SExpr := .add railEnd (.lit 2)
def recStart : SExpr := .var "cb"
def recEnd : SExpr := .add (.var "cb") (.var "n")
def readValue : SExpr := .mod (.var "x") (.pow (.lit 2) (.var "n"))
def targetValue : SExpr := .shr (.var "x") (.var "n")
def phase : SExpr := .pow (.neg (.lit 1)) (.app "cmpCarry" [.var "n", readValue, targetValue])

/-- rail `r` of the placed register, `|·⟩_q[base+r, base+3*n+r : 3)` -/
def rail (r : Nat) : Band :=
  .strided .q (if r = 0 then baseE else .add baseE (.lit r))
    (if r = 0 then railEnd else .add railEnd (.lit r)) (.lit 3)

/-- the register word below the record band (written first; the rails and the flag overwrite
the wires they name) and above it -/
def spectLow : Writer := .ketE (.var "z") (.range .q (.lit 0) recStart)
def spectHigh : Writer := .ketE ((SExpr.var "z").shr recEnd) (.range .q recEnd (.var "dim"))

/-- the writers common to both sides -/
def core : Writer :=
  (((spectLow.tensor (.ketE readValue (rail 0))).tensor (.ketE targetValue (rail 1))).tensor
    (.ketConst false (rail 2))).tensor (.ketConst false (.one .q flagAt))

def input : Writer :=
  (core.tensor (.ketConst false (.range .q recStart recEnd))).tensor spectHigh
def output : Writer := core.tensor spectHigh

def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.var "x"))
def bound : SExpr := .pow (.lit 2) (.mul (.lit 2) (.var "n"))

def family (phased : Bool) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "x" bound (.smul (.amp "α" ampIdx)
      (if phased then .smul phase (.w output) else .w input)))

theorem source_fields :
    gCmpReq.assumes = some { ket := family false } ∧
    gCmpReq.ensures = some { ket := family true } :=
  ⟨rfl, rfl⟩

theorem binders_shape : gCmpReq.binders = [("base", some (.var "dim")), ("α", none)] := rfl

theorem outcomes_shape : gCmpReq.outcomes = Outcomes.none := rfl

/-- the row's geometry at its placement -/
structure LayoutAt (dim off n cb : Nat) : Prop where
  width : 2 ≤ n
  records_after : off + (3 * n + 3) ≤ cb
  records_fit : cb + n ≤ dim

/-- the values a context carries; `z`, `x` are the family's own binders -/
structure Values (c : Ctx) (dim off n cb : Nat) : Prop where
  hdim : c.lookupVar "dim" = (dim : ℂ)
  hn : c.lookupVar "n" = (n : ℂ)
  hcb : c.lookupVar "cb" = (cb : ℂ)
  hbase : c.lookupVar "base" = (off : ℂ)

theorem layout_of_requires (F dim off n cb : Nat) (c : Ctx) (hv : Values c dim off n cb)
    (hr : SProp'.holds gDefs F c gCmpReq.requires) : LayoutAt dim off n cb := by
  have hn := le_of_holds _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn) hr.1
  have hs := le_of_holds _ _ _ _ _ (off + 3 * n + 3) cb
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
      (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn)))
      (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ hv.hcb) hr.2.1
  have hfit := le_of_holds _ _ _ _ _ (cb + n) dim
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb) (valN_var _ _ _ _ _ hv.hn))
    (valN_var _ _ _ _ _ hv.hdim) hr.2.2
  exact ⟨hn, by omega, hfit⟩

/-- the row's `requires` from the geometry, at any context carrying the values -/
theorem requires_of_layout (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) : SProp'.holds gDefs F c gCmpReq.requires := by
  have vn := valN_var gDefs F c "n" n hv.hn
  have vc := valN_var gDefs F c "cb" cb hv.hcb
  have vd := valN_var gDefs F c "dim" dim hv.hdim
  have vbase := valN_var gDefs F c "base" off hv.hbase
  have vend := evalF_add_nat gDefs F c railEnd (.lit 3) (off + 3 * n) 3
    (evalF_add_nat gDefs F c baseE _ off (3 * n) vbase
      (evalF_mul_nat gDefs F c (.lit 3) (.var "n") 3 n (evalF_lit_any _ _ _ _) vn))
      (evalF_lit_any _ _ _ _)
  have vrec := evalF_add_nat gDefs F c (.var "cb") (.var "n") cb n vc vn
  exact ⟨holds_le _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) vn h.width,
    holds_le _ _ _ _ _ _ _ vend vc (by have := h.records_after; omega),
    holds_le _ _ _ _ _ _ _ vrec vd h.records_fit⟩

/-- the three caller values with the placement binder added -/
theorem values_of_three (c : Ctx) (off n cb dim : Nat)
    (hv : HoareCompareWriters.Values c n cb dim) :
    Values (c.withVar "base" (off : ℂ)) dim off n cb :=
  ⟨by simpa [Ctx.withVar, Ctx.lookupVar] using hv.2.2,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.1,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.2.1,
    by simp [Ctx.withVar, Ctx.lookupVar]⟩

/-! ## §2 The label -/

/-- the family's label, on both sides: the two operand rails at the placement, the carry rail,
the flag and the records clean, the register word everywhere else -/
def lab (off n cb z x : Nat) (q : Nat) : Bool :=
  if off ≤ q ∧ q < off + 3 * n then
    (if (q - off) % 3 = 0 then (x % 2 ^ n).testBit ((q - off) / 3)
     else if (q - off) % 3 = 1 then (x >>> n).testBit ((q - off) / 3) else false)
  else if q = off + 3 * n + 2 then false
  else if cb ≤ q ∧ q < cb + n then false
  else z.testBit q

theorem lab_read (off n cb z x i : Nat) (hi : i < n) :
    lab off n cb z x (off + 3 * i) = (x % 2 ^ n).testBit i := by
  unfold lab
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega), show (off + 3 * i - off) / 3 =
    i by omega]

theorem lab_target (off n cb z x i : Nat) (hi : i < n) :
    lab off n cb z x (off + (3 * i + 1)) = (x >>> n).testBit i := by
  unfold lab
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega),
    show (off + (3 * i + 1) - off) / 3 = i by omega]

theorem lab_carry (off n cb z x i : Nat) (hi : i < n) :
    lab off n cb z x (off + (3 * i + 2)) = false := by
  unfold lab
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lab_flag (off n cb z x : Nat) : lab off n cb z x (off + (3 * n + 2)) = false := by
  unfold lab
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem lab_rec (off n cb z x k : Nat) (hk : k < n) (hsep : off + (3 * n + 3) ≤ cb) :
    lab off n cb z x (cb + k) = false := by
  unfold lab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]

/-! ### two operand words packed into one family index -/

theorem pack_mod (n a b : Nat) (ha : a < 2 ^ n) : (a + 2 ^ n * b) % 2 ^ n = a := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt ha]

theorem pack_shr (n a b : Nat) (ha : a < 2 ^ n) : (a + 2 ^ n * b) >>> n = b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem phase_unit (n a b : Nat) :
    comparisonPhase n a b * star (comparisonPhase n a b) = 1 := by
  unfold comparisonPhase
  split_ifs <;> simp

theorem lab_rail0 (off n cb z a b : Nat) (ha : a < 2 ^ n) (i : Nat) (hi : i < n) :
    lab off n cb z (a + 2 ^ n * b) (off + 3 * i) = a.testBit i := by
  rw [lab_read off n cb z _ i hi, pack_mod n a b ha]

theorem lab_rail1 (off n cb z a b : Nat) (ha : a < 2 ^ n) (i : Nat) (hi : i < n) :
    lab off n cb z (a + 2 ^ n * b) (off + (3 * i + 1)) = b.testBit i := by
  rw [lab_target off n cb z _ i hi, pack_shr n a b ha]

/-! ## §3 The channel -/

theorem channel {ι : Type} (dim off n cb : Nat) (h : LayoutAt dim off n cb)
    (S : Finset ι) (α : ι → ℂ) (z x : ι → Nat) (hx : ∀ i ∈ S, x i < 2 ^ (2 * n)) :
    c_eval (sourceCommand dim off n cb) (superOf dim S α (fun i ↦ lab off n cb (z i) (x i))) =
      (1 / 2 : ℂ) ^ n • mix dim (recs cb n)
        (superOf dim S (fun i ↦ α i * comparisonPhase n (x i % 2 ^ n) (x i >>> n))
          (fun i ↦ lab off n cb (z i) (x i))) := by
  have hra := h.records_after
  rw [source_command_agrees dim off n cb]
  have hc := compare_family dim off n cb h.width h.records_after h.records_fit S α
    (fun i ↦ x i % 2 ^ n) (fun i ↦ x i >>> n) (fun i ↦ lab off n cb (z i) (x i))
    (fun i hi ↦ ⟨Nat.mod_lt _ (Nat.two_pow_pos _),
      FormalRV.Audit.Gidney2025.HoareCascadeCells.shr_lt n (x i) (hx i hi),
      fun i hi ↦ ⟨lab_read off n cb _ _ i hi, lab_target off n cb _ _ i hi,
        lab_carry off n cb _ _ i hi⟩,
      fun k hk ↦ lab_rec off n cb _ _ k hk hra, lab_flag off n cb _ _⟩)
  simpa only [records_as_source_band, recs] using hc

/-! ## §4 The family as a density -/

abbrev Index := Nat × Nat

def indices (dim n : Nat) : Finset Index :=
  Finset.range (2 ^ dim) ×ˢ Finset.range (2 ^ (2 * n))

def encode (dim : Nat) (p : Index) : Nat := p.1 + 2 ^ dim * p.2

noncomputable def amplitude (c : Ctx) (dim : Nat) (p : Index) : ℂ :=
  c.lookupAmp "α" (encode dim p)

/-- the family's coefficient: the amplitude, with the comparison sign on the exit side -/
noncomputable def coeff (c : Ctx) (dim n : Nat) (phased : Bool) (p : Index) : ℂ :=
  amplitude c dim p * if phased then comparisonPhase n (p.2 % 2 ^ n) (p.2 >>> n) else 1

/-- the member context: the binders the family opens, in its own order -/
def contextI (c : Ctx) (p : Index) : Ctx := (c.withVar "z" (p.1 : ℂ)).withVar "x" (p.2 : ℂ)

theorem mem_indices (dim n : Nat) (p : Index) :
    p ∈ indices dim n ↔ p.1 < 2 ^ dim ∧ p.2 < 2 ^ (2 * n) := by
  simp [indices, Finset.mem_product]

theorem encode_injective (dim n : Nat) (p q : Index) (hp : p ∈ indices dim n)
    (hq : q ∈ indices dim n) (h : encode dim p = encode dim q) : p = q := by
  rw [mem_indices] at hp hq
  have h1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ dim) h
    simpa [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1]
      using this
  have h2 : p.2 = q.2 := by
    have := congrArg (· / 2 ^ dim) h
    simpa [encode, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp.1,
      Nat.div_eq_of_lt hq.1] using this
  exact Prod.ext h1 h2

theorem values_withVar (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (s : String) (h : s ≠ "dim" ∧ s ≠ "n" ∧ s ≠ "cb" ∧ s ≠ "base") (v : ℂ) :
    Values (c.withVar s v) dim off n cb := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by simpa [Ctx.withVar, Ctx.lookupVar, h1, Ne.symm h1] using hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar, h2, Ne.symm h2] using hv.hn,
    by simpa [Ctx.withVar, Ctx.lookupVar, h3, Ne.symm h3] using hv.hcb,
    by simpa [Ctx.withVar, Ctx.lookupVar, h4, Ne.symm h4] using hv.hbase⟩

theorem contextI_values (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (p : Index) : Values (contextI c p) dim off n cb :=
  values_withVar _ _ _ _ _ (values_withVar _ _ _ _ _ hv "z" (by decide) _) "x" (by decide) _

theorem contextI_z (c : Ctx) (p : Index) : (contextI c p).lookupVar "z" = (p.1 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem contextI_x (c : Ctx) (p : Index) : (contextI c p).lookupVar "x" = (p.2 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem bound_value (F : Nat) (c : Ctx) (n : Nat) (hn : c.lookupVar "n" = (n : ℂ)) :
    SExpr.evalF gDefs F c bound = ((2 ^ (2 * n) : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 (2 * n) (evalF_lit_any _ _ _ _)
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))

theorem operand_values (F : Nat) (c : Ctx) (n x : Nat) (hn : c.lookupVar "n" = (n : ℂ))
    (hx : c.lookupVar "x" = (x : ℂ)) :
    SExpr.evalF gDefs F c readValue = ((x % 2 ^ n : Nat) : ℂ) ∧
      SExpr.evalF gDefs F c targetValue = ((x >>> n : Nat) : ℂ) := by
  have vn := valN_var gDefs F c "n" n hn
  have vx := valN_var gDefs F c "x" x hx
  exact ⟨valN_mod _ _ _ _ _ _ _ vx
    (valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) vn) (Nat.two_pow_pos _),
    by simpa only [Nat.shiftRight_eq_div_pow] using! valN_shr _ _ _ _ _ _ _ vx vn⟩

def carryBody : SExpr :=
  .iteCmp .le (.pow (.lit 2) (.var "n")) (.add (.var "a") (.var "b")) (.lit 1) (.lit 0)

theorem carry_definition : gDefs.find? (fun p ↦ p.1 == "cmpCarry") =
    some ("cmpCarry", { params := ["n", "a", "b"], body := carryBody }) := rfl

/-- the parsed sign `(-1)^cmpCarry(n, x%2^n, x>>n)` is the comparison phase -/
theorem phase_value (F : Nat) (c : Ctx) (n x : Nat) (hn : c.lookupVar "n" = (n : ℂ))
    (hx : c.lookupVar "x" = (x : ℂ)) :
    SExpr.evalF gDefs (F + 1) c phase = comparisonPhase n (x % 2 ^ n) (x >>> n) := by
  obtain ⟨ha, hb⟩ := operand_values F c n x hn hx
  have hc : SExpr.evalF gDefs (F + 1) c
      (.app "cmpCarry" [.var "n", readValue, targetValue]) =
        if 2 ^ n ≤ x % 2 ^ n + (x >>> n) then (1 : ℂ) else 0 := by
    conv_lhs => rw [SExpr.evalF]
    rw [carry_definition]
    simp only [List.map_cons, List.map_nil, evalF_var_any, hn, ha, hb]
    let cc : Ctx := { c with vars :=
      [("n", (n : ℂ)), ("a", ((x % 2 ^ n : Nat) : ℂ)),
        ("b", ((x >>> n : Nat) : ℂ))] ++ c.vars }
    change SExpr.evalF gDefs F cc
      (.iteCmp .le (.pow (.lit 2) (.var "n")) (.add (.var "a") (.var "b"))
        (.lit 1) (.lit 0)) = _
    have hp := valN_pow gDefs F cc (.lit 2) (.var "n") 2 n (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar]))
    rw [SExpr.evalF, hp]
    simp only [cmpHolds, evalF_add_any, evalF_var_any, evalF_lit_any, cc, Ctx.lookupVar,
      List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
      Option.map_some, Option.getD_some, ← Nat.cast_add, Complex.natCast_re,
      Nat.cast_le, decide_eq_true_eq, Nat.cast_one, Nat.cast_zero]
  rw [phase, evalF_pow_any, evalF_neg_any, evalF_lit_any]
  rw [hc]
  by_cases h : 2 ^ n ≤ x % 2 ^ n + (x >>> n) <;> simp [h, comparisonPhase, toI]

theorem family_vector (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (phased : Bool) :
    Ket.toVec gDefs (F + 1) c dim (family phased) =
      ∑ p ∈ indices dim n, coeff c dim n phased p •
        f_to_vec dim (basisOf gDefs (F + 1) (contextI c p) (if phased then output else input)
          (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hdim))]
  simp only [indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hv1 := values_withVar c dim off n cb hv "z" (by decide) (z : ℂ)
  rw [sum_toVec _ _ _ _ _ _ _ _ (bound_value (F + 1) _ n hv1.hn)]
  apply Finset.sum_congr rfl
  intro x _
  have hv2 := values_withVar _ dim off n cb hv1 "x" (by decide) (x : ℂ)
  have hindex : SExpr.evalF gDefs (F + 1) ((c.withVar "z" (z : ℂ)).withVar "x" (x : ℂ)) ampIdx =
      ((z + 2 ^ dim * x : Nat) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv2.hdim)
      · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  have hamp : SExpr.evalF gDefs (F + 1) ((c.withVar "z" (z : ℂ)).withVar "x" (x : ℂ))
      (.amp "α" ampIdx) = amplitude c dim (z, x) := by
    rw [SExpr.evalF, hindex, toN_natCast]
    rfl
  have hph := phase_value F ((c.withVar "z" (z : ℂ)).withVar "x" (x : ℂ)) n x hv2.hn
    (by simp [Ctx.withVar, Ctx.lookupVar])
  cases phased
  · simp only [Bool.false_eq_true, ite_false, toVec_smul, hamp,
      toVec_of_isBasis _ _ _ _ _ (show isBasisWriter input = true from rfl), coeff, mul_one]
    rfl
  · simp only [ite_true, toVec_smul, hamp, hph,
      toVec_of_isBasis _ _ _ _ _ (show isBasisWriter output = true from rfl), coeff, smul_smul]
    rfl

theorem family_density (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (phased : Bool) :
    PreparedState gDefs (F + 1) c dim { ket := family phased } =
      superOf dim (indices dim n) (coeff c dim n phased)
        (fun p ↦ basisOf gDefs (F + 1) (contextI c p) (if phased then output else input)
          (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c dim off n cb hv phased]
  exact (superOf_eq_ket _ _ _ _).symm

/-! ### the writers' wires -/

theorem rail_wires (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (r : Nat) : Band.wires gDefs F c (rail r) = strideWires (off + r) 3 n := by
  have hlo : SExpr.evalF gDefs F c (if r = 0 then baseE else .add baseE (.lit r)) =
      ((off + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using! valN_var gDefs F c "base" off hv.hbase
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
        (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c (if r = 0 then railEnd else .add railEnd (.lit r)) =
      ((off + 3 * n + r : Nat) : ℂ) := by
    have he : SExpr.evalF gDefs F c railEnd = ((off + 3 * n : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
        (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn))
    by_cases hr : r = 0
    · subst hr; simpa using he
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ he (evalF_lit_any _ _ _ _)
  rw [rail, wires_strided_q _ _ _ _ _ _ (off + r) (off + 3 * n + r) 3 hlo hhi
    (evalF_lit_any _ _ _ _) (by decide),
    show off + 3 * n + r - (off + r) + 3 - 1 = 3 * n + 3 - 1 by omega,
    stride_cells n 3 (by decide)]

theorem ends_value (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb) :
    SExpr.evalF gDefs F c flagAt = ((off + 3 * n + 2 : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c recStart = (cb : ℂ) ∧
    SExpr.evalF gDefs F c recEnd = ((cb + n : Nat) : ℂ) := by
  have he : SExpr.evalF gDefs F c railEnd = ((off + 3 * n : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
      (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn))
  exact ⟨evalF_add_nat _ _ _ _ _ _ _ he (evalF_lit_any _ _ _ _), valN_var _ _ _ _ _ hv.hcb,
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb) (valN_var _ _ _ _ _ hv.hn)⟩

/-- the input writer's wires, in tensor order -/
def inputList (dim off n cb : Nat) : List Nat :=
  (((((strideWires 0 1 (cb - 0) ++ strideWires (off + 0) 3 n) ++ strideWires (off + 1) 3 n) ++
    strideWires (off + 2) 3 n) ++ [off + 3 * n + 2]) ++ strideWires cb 1 (cb + n - cb)) ++
    strideWires (cb + n) 1 (dim - (cb + n))

/-- the output writer's wires: the same without the record band -/
def outputList (dim off n cb : Nat) : List Nat :=
  ((((strideWires 0 1 (cb - 0) ++ strideWires (off + 0) 3 n) ++ strideWires (off + 1) 3 n) ++
    strideWires (off + 2) 3 n) ++ [off + 3 * n + 2]) ++
    strideWires (cb + n) 1 (dim - (cb + n))

theorem core_wires (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb) :
    Writer.wires gDefs F c core =
      (((strideWires 0 1 (cb - 0) ++ strideWires (off + 0) 3 n) ++ strideWires (off + 1) 3 n) ++
        strideWires (off + 2) 3 n) ++ [off + 3 * n + 2] := by
  obtain ⟨hfl, hc, _⟩ := ends_value F c dim off n cb hv
  have s0 := wires_range_q gDefs F c (.lit 0) recStart 0 cb (evalF_lit_any _ _ _ _) hc
  have sf := wires_one_q gDefs F c flagAt _ hfl
  simp only [core, spectLow, Writer.wires, rail_wires F c dim off n cb hv, s0, sf,
    List.append_assoc]

theorem input_wires (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb) :
    Writer.wires gDefs F c input = inputList dim off n cb := by
  obtain ⟨_, hc, hce⟩ := ends_value F c dim off n cb hv
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + n) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + n) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [input, spectHigh, Writer.wires, core_wires F c dim off n cb hv, sr, st, inputList,
    List.append_assoc]

theorem output_wires (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb) :
    Writer.wires gDefs F c output = outputList dim off n cb := by
  obtain ⟨_, _, hce⟩ := ends_value F c dim off n cb hv
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + n) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [output, spectHigh, Writer.wires, core_wires F c dim off n cb hv, st, outputList,
    List.append_assoc]

/-- the `assumes` names every wire -/
theorem input_covers (dim off n cb : Nat) (h : LayoutAt dim off n cb) (q : Nat)
    (hq : q < dim) : q ∈ inputList dim off n cb := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [inputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3,
    List.mem_singleton]
  omega

/-- the `ensures` names every wire but the record band … -/
theorem output_covers (dim off n cb : Nat) (h : LayoutAt dim off n cb) (q : Nat)
    (hq : q < dim) (hrec : ¬ (cb ≤ q ∧ q < cb + n)) : q ∈ outputList dim off n cb := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3,
    List.mem_singleton]
  omega

/-- … and no record wire -/
theorem output_no_record (dim off n cb : Nat) (h : LayoutAt dim off n cb) (q : Nat)
    (hq : q ∈ outputList dim off n cb) : ¬ (cb ≤ q ∧ q < cb + n) := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3,
    List.mem_singleton] at hq
  omega

/-! ### the writers, pointwise -/

theorem clear_one_ite (w : Nat) (g : Nat → Bool) (q : Nat) :
    [w].foldl (fun g w ↦ setAt g w false) g q = if q = w then false else g q := by
  simp only [List.foldl_cons, List.foldl_nil, setAt]
  by_cases hq : q = w <;> simp [hq]

/-- the `assumes` writer on a clean background writes the channel's label -/
theorem input_basis (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (hx : c.lookupVar "x" = (x : ℂ)) (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c input (fun _ ↦ false) = lab off n cb z x := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hfl, hc, hce⟩ := ends_value F c dim off n cb hv
  have hR0 := rail_wires F c dim off n cb hv 0
  have hR1 := rail_wires F c dim off n cb hv 1
  have hR2 := rail_wires F c dim off n cb hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) recStart 0 cb (evalF_lit_any _ _ _ _) hc
  have sf := wires_one_q gDefs F c flagAt _ hfl
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + n) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + n) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  obtain ⟨ha, hb⟩ := operand_values F c n x hv.hn hx
  have va : toN (SExpr.evalF gDefs F c readValue) = x % 2 ^ n := valN_toN ha
  have vb : toN (SExpr.evalF gDefs F c targetValue) = x >>> n := valN_toN hb
  have vs : toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr recEnd)) = z / 2 ^ (cb + n) :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hce)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [input, core, spectLow, spectHigh, basisOf]
  simp only [hR0, hR1, hR2, s0, sf, sr, st, vz, va, vb, vs]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite1, clear_ite3, clear_one_ite,
    testBit_div_pow]
  simp only [lab]
  rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 0) ∨
      (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 1) ∨
      (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 2) ∨
      (off + 3 * n ≤ q ∧ q < off + 3 * n + 2) ∨ q = off + 3 * n + 2 ∨
      (off + 3 * n + 3 ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + n) ∨
      (cb + n ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-- the `ensures` writer on a clean background writes the same label (the record band is not
named and stays clean on the background) -/
theorem output_basis (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (hx : c.lookupVar "x" = (x : ℂ)) (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c output (fun _ ↦ false) = lab off n cb z x := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hfl, hc, hce⟩ := ends_value F c dim off n cb hv
  have hR0 := rail_wires F c dim off n cb hv 0
  have hR1 := rail_wires F c dim off n cb hv 1
  have hR2 := rail_wires F c dim off n cb hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) recStart 0 cb (evalF_lit_any _ _ _ _) hc
  have sf := wires_one_q gDefs F c flagAt _ hfl
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + n) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  obtain ⟨ha, hb⟩ := operand_values F c n x hv.hn hx
  have va : toN (SExpr.evalF gDefs F c readValue) = x % 2 ^ n := valN_toN ha
  have vb : toN (SExpr.evalF gDefs F c targetValue) = x >>> n := valN_toN hb
  have vs : toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr recEnd)) = z / 2 ^ (cb + n) :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hce)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [output, core, spectLow, spectHigh, basisOf]
  simp only [hR0, hR1, hR2, s0, sf, st, vz, va, vb, vs]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite3, clear_one_ite, testBit_div_pow]
  simp only [lab]
  rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 0) ∨
      (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 1) ∨
      (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 2) ∨
      (off + 3 * n ≤ q ∧ q < off + 3 * n + 2) ∨ q = off + 3 * n + 2 ∨
      (off + 3 * n + 3 ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + n) ∨
      (cb + n ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-! ## §5 The row at its placement -/

/-- the member context at complex binder values (the family's sums iterate `↑j`) -/
def ctxC (c : Ctx) (a b : ℂ) : Ctx := (c.withVar "z" a).withVar "x" b

theorem ctxC_values (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb) (a b : ℂ) :
    Values (ctxC c a b) dim off n cb :=
  values_withVar _ _ _ _ _ (values_withVar _ _ _ _ _ hv "z" (by decide) _) "x" (by decide) _

theorem family_mem (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (phased : Bool) (L : List Nat)
    (hL : ∀ a b : ℂ, Writer.wires gDefs F (ctxC c a b) (if phased then output else input) = L)
    (q : Nat) : q ∈ Ket.wires gDefs F c (family phased) ↔ q ∈ L := by
  have hdim := valN_pow gDefs F c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hv.hdim)
  have hb : ∀ a : ℂ, SExpr.evalF gDefs F (c.withVar "z" a) bound = ((2 ^ (2 * n) : Nat) : ℂ) :=
    fun a ↦ bound_value F _ n (values_withVar c dim off n cb hv "z" (by decide) a).hn
  have hw : ∀ a b : ℂ, Ket.wires gDefs F (ctxC c a b)
      (if phased then Ket.smul phase (.w output) else .w input) = L := by
    intro a b
    cases phased
    · simpa only [Bool.false_eq_true, ite_false, Ket.wires] using hL a b
    · simpa only [ite_true, Ket.wires] using hL a b
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, b, _, hq⟩
    rwa [show (c.withVar "z" a).withVar "x" b = ctxC c a b from rfl, hw] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, ?_⟩
    · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simp only [valN_toN (hb 0), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · rwa [show (c.withVar "z" (0 : ℂ)).withVar "x" (0 : ℂ) = ctxC c 0 0 from rfl, hw]

theorem input_mem (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (q : Nat) : q ∈ Ket.wires gDefs F c (family false) ↔ q ∈ inputList dim off n cb :=
  family_mem F c dim off n cb hv false _ (fun a b ↦ by
    simpa only [Bool.false_eq_true, ite_false] using
      input_wires F _ dim off n cb (ctxC_values c dim off n cb hv a b)) q

theorem output_mem (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (q : Nat) : q ∈ Ket.wires gDefs F c (family true) ↔ q ∈ outputList dim off n cb :=
  family_mem F c dim off n cb hv true _ (fun a b ↦ by
    simpa only [ite_true] using output_wires F _ dim off n cb (ctxC_values c dim off n cb hv a b))
    q

/-- the `assumes` names every wire: nothing is forgotten on the input side -/
theorem input_names_all (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) : restWires dim (Ket.wires gDefs F c (family false)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  apply hno
  rw [input_mem F c dim off n cb hv]
  exact input_covers dim off n cb h q hlt

/-- the row's `ensures` names no record wire -/
theorem records_rest (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) :
    ∀ q ∈ recs cb n, q ∈ restWires dim (Ket.wires gDefs F c (family true)) := by
  have := h.width; have := h.records_after; have := h.records_fit
  intro q hq
  obtain ⟨k, hk, rfl⟩ := (mem_recs cb n q).mp hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, fun hw ↦ ?_⟩
  rw [output_mem F c dim off n cb hv] at hw
  exact output_no_record dim off n cb h _ hw ⟨by omega, by omega⟩

/-- a wire the `ensures` forgets is a record wire -/
theorem rest_is_record (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) (w : Nat)
    (hw : w ∈ restWires dim (Ket.wires gDefs F c (family true))) : cb ≤ w ∧ w < cb + n := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ w hw
  by_contra hc
  apply hno
  rw [output_mem F c dim off n cb hv]
  exact output_covers dim off n cb h w hlt hc

/-- the channel on the parsed family: the prepared `assumes` goes to the prepared `ensures`
with the record band in the uniform mixture -/
theorem source_channel (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) :
    c_eval (sourceCommand dim off n cb)
        (PreparedState gDefs (F + 1) c dim { ket := family false }) =
      (1 / 2 : ℂ) ^ n • mix dim (recs cb n)
        (PreparedState gDefs (F + 1) c dim { ket := family true }) := by
  rw [family_density F c dim off n cb hv false, family_density F c dim off n cb hv true]
  have hin : ∀ p ∈ indices dim n,
      basisOf gDefs (F + 1) (contextI c p) (if false then output else input) (fun _ ↦ false) =
        lab off n cb p.1 p.2 := by
    intro p hp
    rw [mem_indices] at hp
    simp only [Bool.false_eq_true, ite_false]
    exact input_basis (F + 1) (contextI c p) dim off n cb (contextI_values c dim off n cb hv p)
      h p.1 p.2 (contextI_z c p) (contextI_x c p) hp.1
  have hout : ∀ p ∈ indices dim n,
      basisOf gDefs (F + 1) (contextI c p) (if true then output else input) (fun _ ↦ false) =
        lab off n cb p.1 p.2 := by
    intro p hp
    rw [mem_indices] at hp
    simp only [ite_true]
    exact output_basis (F + 1) (contextI c p) dim off n cb (contextI_values c dim off n cb hv p)
      h p.1 p.2 (contextI_z c p) (contextI_x c p) hp.1
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hin,
    FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hout]
  have hc := channel dim off n cb h (indices dim n) (coeff c dim n false)
    (fun p ↦ p.1) (fun p ↦ p.2) (fun p hp ↦ ((mem_indices dim n p).mp hp).2)
  rw [hc]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp only [coeff, Bool.false_eq_true, ite_false, ite_true, mul_one]

theorem prepared (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (h : LayoutAt dim off n cb) :
    PreparedAt gCmpReq gDefs (F + 1) c dim (sourceCommand dim off n cb) := by
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := hρ
  rw [source_fields.1] at ha
  cases Option.some.inj ha
  rw [source_fields.1, source_fields.2]
  change satisfiesKetStab gDefs (F + 1) c dim (family true) _
  unfold satisfiesKetStab
  rw [source_channel F c dim off n cb hv h]
  have key := forgetRest_normalized_mix dim (recs cb n) _
    (records_rest (F + 1) c dim off n cb hv h)
    (PreparedState gDefs (F + 1) c dim { ket := family true })
  rw [FormalRV.Audit.Gidney2025.HoareAddNoCarryCoherent.recs_length] at key
  exact key

/-- the amplitude binder does not touch the numeric values -/
theorem values_amps (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb) (α : ℕ → ℂ) :
    Values { c with amps := ("α", α) :: c.amps } dim off n cb :=
  ⟨hv.hdim, hv.hn, hv.hcb, hv.hbase⟩

/-- the placement binder overrides `base` -/
theorem values_withBase (c : Ctx) (dim off0 n cb : Nat) (hv : Values c dim off0 n cb)
    (off : Nat) : Values (c.withVar "base" (off : ℂ)) dim off n cb :=
  ⟨by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hn,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hcb,
    by simp [Ctx.withVar, Ctx.lookupVar]⟩

/-- The row's clause at one amplitude, proved from the lowered body -/
theorem block_clause (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (α : ℕ → ℂ)
    (hr : SProp'.holds gDefs (F + 1) { c with amps := ("α", α) :: c.amps } gCmpReq.requires) :
    BlockAt gCmpReq gDefs (F + 1) { c with amps := ("α", α) :: c.amps } dim
      (sourceCommand dim off n cb) := by
  set cc : Ctx := { c with amps := ("α", α) :: c.amps } with hcc
  have hvc : Values cc dim off n cb := values_amps c dim off n cb hv α
  have h := layout_of_requires (F + 1) dim off n cb cc hvc hr
  refine PreparedAt.block_of_avoids gCmpReq gDefs (F + 1) cc _ { ket := family false }
    { ket := family true } source_fields.1 source_fields.2 rfl rfl (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) (prepared F cc dim off n cb hvc h)
  · rw [output_mem (F + 1) cc dim off n cb hvc] at hq
    rw [input_mem (F + 1) cc dim off n cb hvc]
    simp only [inputList, outputList, List.mem_append] at hq ⊢
    tauto
  · rw [input_names_all (F + 1) cc dim off n cb hvc h] at hq
    exact (List.not_mem_nil hq).elim

/-- the row's body at its placement binder: `∀α . requires → BlockAt` at `base := off` -/
theorem placed (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb) :
    underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc dim (sourceCommand dim off n cb)) := by
  rw [binders_shape]
  intro α hr
  exact block_clause F c dim off n cb hv α hr

/-- The row at every placement -/
theorem placed_row (F : Nat) (c : Ctx) (dim off0 n cb : Nat) (hv : Values c dim off0 n cb) :
    PlacedRow gCmpReq gDefs (F + 1) c dim (fun off ↦ sourceCommand dim off n cb) :=
  fun off _ ↦ placed F _ dim off n cb (values_withBase c dim off0 n cb hv off)

/-- the discharged row is bound to the parsed call at offset `off` (the lowering of the placed
call `gidneyCompare(n, cb) @ shift(off)`) -/
theorem parsed_at (F G : Nat) (c : Ctx) (dim off n cb : Nat) (hn : 2 ≤ n)
    (eenv lenv : VarEnv) (aenv : ArrEnv) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval eenv aenv) = [n, cb]) (hv : Values c dim off n cb) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets aenv (G + 16) eenv (.call "gidneyCompare" args .idM)).toBaseCom
        aenv dim lenv off = some C ∧
      underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
        SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
          BlockAt gCmpReq gDefs (F + 1) cc dim C) ∧
      gCmpReq.outcomes = Outcomes.none :=
  ⟨sourceCommand dim off n cb,
    HoareCompareSource.call_lower G dim off n cb hn eenv lenv aenv args he,
    placed F c dim off n cb hv, rfl⟩

/-! ## §6 The placed row consumed at one label — the cells triple from the row alone -/

def ampCtx (c : Ctx) (g : ℕ → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

def delta (dim : Nat) (p0 : Index) : ℕ → ℂ := fun k ↦ if k = encode dim p0 then 1 else 0

theorem delta_amplitude (c : Ctx) (dim n : Nat) (p0 : Index) (hm : p0 ∈ indices dim n)
    (p : Index) (hp : p ∈ indices dim n) :
    amplitude (ampCtx c (delta dim p0)) dim p = if p = p0 then 1 else 0 := by
  have hamp : amplitude (ampCtx c (delta dim p0)) dim p = delta dim p0 (encode dim p) := by
    simp [amplitude, ampCtx, Ctx.lookupAmp]
  rw [hamp, delta]
  by_cases h : p = p0
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (fun e ↦ h (encode_injective dim n p _ hp hm e)), ite_eq_right h]

/-- the family at the one-label amplitude is that label's basis vector, with the sign -/
theorem family_delta (F : Nat) (c : Ctx) (dim off n cb : Nat) (hv : Values c dim off n cb)
    (phased : Bool) (p0 : Index) (hm : p0 ∈ indices dim n) :
    Ket.toVec gDefs (F + 1) (ampCtx c (delta dim p0)) dim (family phased) =
      (if phased then comparisonPhase n (p0.2 % 2 ^ n) (p0.2 >>> n) else 1) •
        f_to_vec dim (basisOf gDefs (F + 1) (contextI (ampCtx c (delta dim p0)) p0)
          (if phased then output else input) (fun _ ↦ false)) := by
  rw [family_vector F (ampCtx c (delta dim p0)) dim off n cb (values_amps c dim off n cb hv _)
    phased, Finset.sum_eq_single p0]
  · rw [coeff, delta_amplitude c dim n p0 hm _ hm, ite_eq_left rfl, one_mul]
  · intro p hp hne
    rw [coeff, delta_amplitude c dim n p0 hm p hp, ite_eq_right hne, zero_mul, zero_smul]
  · intro h; exact absurd hm h

/-- The cells triple from the placed row alone: the row read at the Dirac amplitude of one
basis input; the `ensures`' sign is a unit and the projector does not see it -/
theorem cells_of_placed (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb)
    (a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (L M : List (Nat × Bool)) (hLd : ∀ p ∈ L, p.1 < dim)
    (hL : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ q, q < dim → f q = lab off n cb (bitWord f dim) (a + 2 ^ n * b) q)
    (hMd : ∀ p ∈ M, p.1 < dim) (hMrec : ∀ p ∈ M, ¬ (cb ≤ p.1 ∧ p.1 < cb + n))
    (hM : ∀ z, z < 2 ^ dim → ∀ p ∈ M, lab off n cb z (a + 2 ^ n * b) p.1 = p.2)
    (C : BaseCom dim)
    (hB : underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc dim C)) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support _ _ _ hLd
  intro f hf
  set z := bitWord f dim with hz
  have hzlt : z < 2 ^ dim := bitWord_lt f dim
  set x := a + 2 ^ n * b with hx
  have hxlt : x < 2 ^ (2 * n) := FormalRV.Audit.Gidney2025.HoareCascadeCells.packed_lt n a b ha hb
  have hm : (z, x) ∈ indices dim n := (mem_indices dim n _).mpr ⟨hzlt, hxlt⟩
  set cc : Ctx := ampCtx c (delta dim (z, x)) with hcc
  have hvc : Values cc dim off n cb := values_amps c dim off n cb hv _
  have hBA : BlockAt gCmpReq gDefs (F + 1) cc dim C := by
    rw [binders_shape] at hB
    simp only [List.tail_cons, underBinders] at hB
    exact hB _ (requires_of_layout (F + 1) cc dim off n cb hvc h)
  have hin : Ket.toVec gDefs (F + 1) cc dim (family false) = f_to_vec dim f := by
    rw [family_delta F c dim off n cb hv false (z, x) hm]
    simp only [Bool.false_eq_true, ite_false, one_smul]
    rw [input_basis (F + 1) _ dim off n cb (contextI_values cc dim off n cb hvc (z, x)) h z x
      (contextI_z _ _) (contextI_x _ _) hzlt]
    exact (f_to_vec_congr dim _ _ (hL f hf)).symm
  have hout : Ket.toVec gDefs (F + 1) cc dim (family true) =
      comparisonPhase n (x % 2 ^ n) (x >>> n) • f_to_vec dim (lab off n cb z x) := by
    rw [family_delta F c dim off n cb hv true (z, x) hm]
    simp only [ite_true]
    rw [output_basis (F + 1) _ dim off n cb (contextI_values cc dim off n cb hvc (z, x)) h z x
      (contextI_z _ _) (contextI_x _ _) hzlt]
  have hA : AssertionHolds gDefs (F + 1) cc dim gCmpReq.assumes (outerOf dim f f) := by
    rw [source_fields.1]
    show satisfiesKetStab gDefs (F + 1) cc dim (family false) (outerOf dim f f)
    unfold satisfiesKetStab
    rw [input_names_all (F + 1) cc dim off n cb hvc h, hin]
    rfl
  have hE := hBA _ hA
  rw [source_fields.2] at hE
  change satisfiesKetStab gDefs (F + 1) cc dim (family true) _ at hE
  unfold satisfiesKetStab at hE
  rw [hout, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    phase_unit, one_smul] at hE
  have hnamed : ∀ p ∈ M, ∀ w ∈ restWires dim (Ket.wires gDefs (F + 1) cc (family true)),
      p.1 ≠ w := by
    intro p hp w hw e
    exact hMrec p hp (e ▸ rest_is_record (F + 1) cc dim off n cb hvc h w hw)
  have hpsd : (c_eval C (outerOf dim f f)).PosSemidef :=
    c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)
  refine satCells_of_forgetRest _ _ hMd (restWires_lt _ _) hnamed _ hpsd ?_
  rw [hE]
  refine satCells_forgetRest _ _ hnamed _ ?_
  exact satCells_outerOf _ hMd _ _ (hM z hzlt) (hM z hzlt)

/-- a basis input pinned on the three rails, the flag and the record band is the row's label at
its own register bits -/
theorem lab_of_facts (dim off n cb a b : Nat) (ha : a < 2 ^ n) (f : Nat → Bool)
    (h0 : ∀ i, i < n → f (off + 3 * i) = a.testBit i)
    (h1 : ∀ i, i < n → f (off + (3 * i + 1)) = b.testBit i)
    (h2 : ∀ i, i < n → f (off + (3 * i + 2)) = false)
    (hflag : f (off + (3 * n + 2)) = false)
    (hrec : ∀ k, k < n → f (cb + k) = false) :
    ∀ q, q < dim → f q = lab off n cb (bitWord f dim) (a + 2 ^ n * b) q := by
  intro q hq
  unfold lab
  rw [pack_mod n a b ha, pack_shr n a b ha]
  by_cases hr : off ≤ q ∧ q < off + 3 * n
  · rw [ite_eq_left hr]
    rcases (show (q - off) % 3 = 0 ∨ (q - off) % 3 = 1 ∨ (q - off) % 3 = 2 by omega) with
      h | h | h
    · rw [ite_eq_left h]
      have := h0 ((q - off) / 3) (by omega)
      rwa [show off + 3 * ((q - off) / 3) = q by omega] at this
    · rw [ite_eq_right (by omega), ite_eq_left h]
      have := h1 ((q - off) / 3) (by omega)
      rwa [show off + (3 * ((q - off) / 3) + 1) = q by omega] at this
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := h2 ((q - off) / 3) (by omega)
      rwa [show off + (3 * ((q - off) / 3) + 2) = q by omega] at this
  · rw [ite_eq_right hr]
    by_cases hfl : q = off + 3 * n + 2
    · rw [ite_eq_left hfl, hfl, show off + 3 * n + 2 = off + (3 * n + 2) by omega]
      exact hflag
    · rw [ite_eq_right hfl]
      by_cases hrc : cb ≤ q ∧ q < cb + n
      · rw [ite_eq_left hrc]
        have := hrec (q - cb) (by omega)
        rwa [show cb + (q - cb) = q by omega] at this
      · rw [ite_eq_right hrc]
        exact (testBit_bitWord f dim q hq).symm

#verify_clean channel
#verify_clean source_channel
#verify_clean prepared
#verify_clean block_clause
#verify_clean placed
#verify_clean placed_row
#verify_clean parsed_at
#verify_clean cells_of_placed

end FormalRV.Audit.Gidney2025.HoareCompareCoherent
