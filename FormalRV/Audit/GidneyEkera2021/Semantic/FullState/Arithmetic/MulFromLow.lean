import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Cascade

/-!
# Full-state row of `mulFromLowConst` from its callees' rows

This module parses the `mulFromLowConst` gadget of `GE2021.prog` and proves its row from its three
callees' rows only. With `x = getReg(z, regBase, low)`, the low multiply-accumulate writes `cst*x` into
the cleared accumulator, the swap exchanges the two registers, and a second multiply-accumulate by
`-cstInv` clears the accumulator again. The composite is register arithmetic (`mfl_word`,
`mul_inplace_tail`) plus the modular fact `inv_cancel`; the row is `mfl_parsedCall` and `mfl_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `mulFromLowConst` from its three callees' rows only

`x = getReg(z, regBase, low)`. The low multiply-accumulate writes `cst*x` into the cleared
accumulator, the swap exchanges the two registers, and the second multiply-accumulate by
`-cstInv` clears the accumulator again. The composite is register arithmetic plus one modular
fact, `inv_cancel`. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)
open GEWordContract

qparmspec_def newMFL from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "mulFromLowConst"

/-! ### Words -/

/-- the admitted input: the register holds its low part, accumulator and work band clear -/
def mulPrepN (bits low reg acc add z : Nat) : Nat :=
  setRegN (setRegN (setRegN z reg bits (getRegN z reg low)) acc bits 0) add (bits + 1) 0

theorem getRegN_setRegN_prefix {z b n v m : Nat} (hm : m ≤ n) :
    getRegN (setRegN z b n v) b m = v % 2 ^ m := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_getRegN, testBit_setRegN, Nat.testBit_mod_two_pow]
  by_cases hj : j < m
  · rw [if_pos (show b ≤ b + j ∧ b + j < b + n by omega), Nat.add_sub_cancel_left]
  · simp [hj]

/-- the stride-one swap is the exchange of two contiguous registers -/
theorem swap_one {w r a n : Nat} (hra : r + n ≤ a) :
    swapRegSN w r 1 a 1 n = setRegN (setRegN w r n (getRegN w a n)) a n (getRegN w r n) := by
  unfold swapRegSN
  rw [getRegSN_one, getRegSN_one, xorRegSN_one, xorRegSN_one]
  unfold xorRegN
  rw [getRegN_setRegN_off (Or.inr hra)]
  apply Nat.eq_of_testBit_eq; intro q
  simp only [testBit_setRegN, testBit_natXor, testBit_getRegN]
  by_cases h1 : a ≤ q ∧ q < a + n
  · have hr : ¬(r ≤ q ∧ q < r + n) := by omega
    simp only [if_pos h1, decide_eq_true (show q - a < n by omega), Bool.true_and]
    cases w.testBit (a + (q - a)) <;> cases w.testBit (r + (q - a)) <;> rfl
  · by_cases h2 : r ≤ q ∧ q < r + n
    · simp only [if_neg h1, if_pos h2, decide_eq_true (show q - r < n by omega), Bool.true_and]
      cases w.testBit (r + (q - r)) <;> cases w.testBit (a + (q - r)) <;> rfl
    · simp only [if_neg h1, if_neg h2]

/-- `x + (-cstInv)·(cst·x) ≡ 0` when `cst·cstInv ≡ 1` -/
theorem inv_cancel {M cst cstInv : Nat} (hinv : cst * cstInv % M = 1) (hci : cstInv ≤ M)
    (x : Nat) : (x + (M - cstInv) % M * (cst * x % M)) % M = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  apply (CharP.cast_eq_zero_iff (ZMod M) M _).mp
  have h1 : ((cst * cstInv : Nat) : ZMod M) = 1 := by
    rw [← ZMod.natCast_mod, hinv, Nat.cast_one]
  push_cast [ZMod.natCast_mod, Nat.cast_sub hci, ZMod.natCast_self] at h1 ⊢
  linear_combination (-(x : ZMod M)) * h1

theorem mulPrep_facts {bits low reg acc add : Nat} (hra : reg + bits ≤ acc) (had : acc + bits ≤ add)
    (hlow : low ≤ bits) (z : Nat) :
    getRegN (mulPrepN bits low reg acc add z) reg bits = getRegN z reg low ∧
      getRegN (mulPrepN bits low reg acc add z) acc bits = 0 ∧
      getRegN (mulPrepN bits low reg acc add z) add (bits + 1) = 0 := by
  unfold mulPrepN
  have hx := getRegN_lt z reg low
  refine ⟨?_, ?_, getRegN_setRegN_zero_sub ⟨le_rfl, le_rfl⟩⟩
  · rw [getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_off (Or.inl hra),
      getRegN_setRegN_same, Nat.mod_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hlow))]
  · rw [getRegN_setRegN_off (Or.inl had), getRegN_setRegN_zero_sub ⟨le_rfl, le_rfl⟩]

/-- the three rows' composite, as register arithmetic -/
theorem mfl_word {bits low reg acc add cst cstInv : Nat} (hra : reg + bits ≤ acc)
    (had : acc + bits ≤ add) (hlow : low ≤ bits) (hinv : cst * cstInv % 2 ^ bits = 1)
    (hci : cstInv < 2 ^ bits) (z : Nat) :
    addConstN bits ((2 ^ bits - cstInv) % 2 ^ bits *
        getRegN (swapRegSN (addConstN bits (cst * getRegN z reg low) acc
          (mulPrepN bits low reg acc add z)) reg 1 acc 1 bits) reg bits) acc
      (swapRegSN (addConstN bits (cst * getRegN z reg low) acc (mulPrepN bits low reg acc add z))
        reg 1 acc 1 bits) =
      setRegN (mulPrepN bits low reg acc add z) reg bits (cst * getRegN z reg low) := by
  obtain ⟨hPr, hPa, _⟩ := mulPrep_facts hra had hlow z
  have hx := getRegN_lt z reg low
  have hxM : getRegN z reg low < 2 ^ bits := hx.trans_le (Nat.pow_le_pow_right (by decide) hlow)
  generalize hP : mulPrepN bits low reg acc add z = P at hPr hPa ⊢
  generalize hxg : getRegN z reg low = x at hPr hxM ⊢
  have hW1r : getRegN (addConstN bits (cst * x) acc P) reg bits = x := by
    unfold addConstN; rw [getRegN_setRegN_off (Or.inl hra), hPr]
  have hW1a : getRegN (addConstN bits (cst * x) acc P) acc bits = (cst * x) % 2 ^ bits := by
    unfold addConstN; rw [getRegN_setRegN_same, hPa, Nat.zero_add]
  rw [swap_one hra, hW1r, hW1a]
  unfold addConstN
  rw [getRegN_setRegN_same, getRegN_setRegN_off (Or.inl hra), getRegN_setRegN_same,
    Nat.mod_mod, Nat.mod_eq_of_lt hxM, setRegN_setRegN_same, hPa, Nat.zero_add,
    setRegN_comm (Or.inr hra), setRegN_setRegN_same]
  have hz : (x + (2 ^ bits - cstInv) % 2 ^ bits * (cst * x % 2 ^ bits)) % 2 ^ bits =
      0 % 2 ^ bits := by rw [inv_cancel hinv hci.le x, Nat.zero_mod]
  rw [setRegN_bits_eq hz]
  have hself : getRegN (setRegN P reg bits (cst * x % 2 ^ bits)) acc bits = 0 % 2 ^ bits := by
    rw [getRegN_setRegN_off (Or.inr hra), hPa, Nat.zero_mod]
  rw [setRegN_eq_self hself]
  exact setRegN_bits_eq (Nat.mod_mod _ _)

/-- the swap and the clearing multiply-accumulate, after any first row that writes `cst·x` into
the cleared accumulator (`x = getReg(z, regBase, low)`): the three rows' composite. Shared by
`mulFromLowConst` and `mulInPlaceConst`. -/
theorem mul_inplace_tail {dim bits low cst cstInv reg acc add : Nat}
    (L : Layout dim bits acc add) (hra : reg + bits ≤ acc) (hlow : low ≤ bits)
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits) (C₁ C₂ C₃ : BaseCom dim)
    (q1 : PairAction C₁ (fun z ↦ mulPrepN bits low reg acc add z)
      (fun z ↦ word dim (addConstN bits (cst * getRegN z reg low) acc
        (mulPrepN bits low reg acc add z))))
    (p2 : PairAction C₂ id (fun z ↦ word dim (swapRegSN z reg 1 acc 1 bits)))
    (p3 : PairAction C₃ (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits ((2 ^ bits - cstInv) % 2 ^ bits * getRegN z reg bits)
        acc (setRegN z add (bits + 1) 0)))) :
    PairAction (Com.useq C₁ (Com.useq C₂ C₃)) (fun z ↦ mulPrepN bits low reg acc add z)
      (fun z ↦ word dim (setRegN (mulPrepN bits low reg acc add z) reg bits
        (cst * getRegN z reg low))) := by
  have hsep := L.sep; have hfit := L.fits
  have hW1 : ∀ z, z < 2 ^ dim →
      addConstN bits (cst * getRegN z reg low) acc (mulPrepN bits low reg acc add z) < 2 ^ dim :=
    fun z hz ↦ by
      unfold addConstN mulPrepN
      exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega))
        (by omega)) (by omega)
  have q12 := PairAction.seq (inp₂ := id)
    (fun z ↦ addConstN bits (cst * getRegN z reg low) acc (mulPrepN bits low reg acc add z))
    q1 p2 hW1
  have hclear : ∀ z, setRegN (swapRegSN (addConstN bits (cst * getRegN z reg low) acc
      (mulPrepN bits low reg acc add z)) reg 1 acc 1 bits) add (bits + 1) 0 =
      swapRegSN (addConstN bits (cst * getRegN z reg low) acc
        (mulPrepN bits low reg acc add z)) reg 1 acc 1 bits := fun z ↦ by
    apply setRegN_eq_self
    rw [swap_one hra, getRegN_setRegN_off (Or.inr (by omega)),
      getRegN_setRegN_off (Or.inr (by omega))]
    unfold addConstN
    rw [getRegN_setRegN_off (Or.inr hsep), (mulPrep_facts hra hsep hlow z).2.2,
      Nat.zero_mod]
  have hW2 : ∀ z, z < 2 ^ dim → swapRegSN (addConstN bits (cst * getRegN z reg low) acc
      (mulPrepN bits low reg acc add z)) reg 1 acc 1 bits < 2 ^ dim := fun z hz ↦ by
    rw [swap_one hra]
    exact setRegN_lt (setRegN_lt (hW1 z hz) (by omega)) (by omega)
  have q12' := q12.congr (out' := fun z ↦ word dim (setRegN (swapRegSN (addConstN bits
      (cst * getRegN z reg low) acc (mulPrepN bits low reg acc add z)) reg 1 acc 1 bits)
      add (bits + 1) 0)) (fun z _ ↦ by beta_reduce; rw [hclear])
  have q := PairAction.seq (inp₂ := fun w ↦ setRegN w add (bits + 1) 0)
    (fun z ↦ swapRegSN (addConstN bits (cst * getRegN z reg low) acc
      (mulPrepN bits low reg acc add z)) reg 1 acc 1 bits) q12' p3 hW2
  refine q.congr (fun z _ ↦ ?_)
  beta_reduce
  rw [hclear, mfl_word hra hsep hlow hinv hci]

/-! ### The row -/

def mulPrepBody : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg"
      [.var "z", .var "regBase", .var "bits", .app "getReg" [.var "z", .var "regBase", .var "low"]],
    .var "accBase", .var "bits", .lit 0], .var "addBase", (SExpr.var "bits").add (.lit 1), .lit 0]

def mulPrepParams : List String := ["bits", "low", "regBase", "accBase", "addBase", "z"]

theorem new_mulPrep_lookup : newDefs.find? (fun p => p.1 == "mulPrepWord") =
    some ("mulPrepWord", { params := mulPrepParams, body := mulPrepBody }) := rfl

theorem mulPrepBody_value (F : Nat) (c' : Ctx) {bits low reg acc add z : Nat}
    (hb : c'.lookupVar "bits" = (bits : ℂ)) (hl : c'.lookupVar "low" = (low : ℂ))
    (hr : c'.lookupVar "regBase" = (reg : ℂ)) (ha : c'.lookupVar "accBase" = (acc : ℂ))
    (hd : c'.lookupVar "addBase" = (add : ℂ)) (hz : c'.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) c' mulPrepBody = (mulPrepN bits low reg acc add z : ℂ) := by
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x h
  have s1 := setReg_value newDefs new_setReg_lookup (F + 1) c' _ _ _ _ z reg bits _
    (v _ _ hz _) (v _ _ hr _) (v _ _ hb _)
    (getReg_value newDefs new_getReg_lookup F c' _ _ _ z reg low (v _ _ hz _) (v _ _ hr _)
      (v _ _ hl _))
  have s2 := setReg_value newDefs new_setReg_lookup (F + 2) c' _ _ _ _ _ acc bits 0 s1
    (v _ _ ha _) (v _ _ hb _) (evalF_lit_any _ _ _ _)
  exact setReg_value newDefs new_setReg_lookup (F + 3) c' _ _ _ _ _ add (bits + 1) 0 s2
    (v _ _ hd _) (evalF_add_nat _ _ _ _ _ _ _ (v _ _ hb _) (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

def mflP : SExpr :=
  .app "mulPrepWord" [.var "bits", .var "low", .var "regBase", .var "accBase", .var "addBase",
    .var "z"]

def mflQ : SExpr :=
  .app "setReg" [mflP, .var "regBase", .var "bits",
    SExpr.mul (.var "cst") (.app "getReg" [.var "z", .var "regBase", .var "low"])]

theorem mfl_binders : newMFL.binders = [("α", none)] := rfl
theorem mfl_assumes : newMFL.assumes = some { ket := fullKet mflP } := rfl
theorem mfl_ensures : newMFL.ensures = some { ket := fullKet mflQ } := rfl

abbrev mflBinds (dim bits low cst cstInv reg acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("low", low), ("cst", cst), ("cstInv", cstInv),
    ("regBase", reg), ("accBase", acc), ("addBase", add)]

theorem mflP_value (F : Nat) (c : Ctx) {dim bits low cst cstInv reg acc add : Nat}
    (hc : Binds c (mflBinds dim bits low cst cstInv reg acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 5) ((ampCtx c g).withVar "z" (z : ℂ)) mflP =
      (mulPrepN bits low reg acc add z : ℂ) := by
  have h := hc.word (by simp) g z
  rw [mflP, evalF_app_any newDefs (F + 4) _ "mulPrepWord" "mulPrepWord" _ _ new_mulPrep_lookup]
  apply mulPrepBody_value <;>
    simp [Ctx.lookupVar, mulPrepParams, valN_var _ _ _ _ _ (wordVar c g z),
      valN_var _ _ _ _ _ (h.get "bits" bits), valN_var _ _ _ _ _ (h.get "low" low),
      valN_var _ _ _ _ _ (h.get "regBase" reg), valN_var _ _ _ _ _ (h.get "accBase" acc),
      valN_var _ _ _ _ _ (h.get "addBase" add)]

theorem mflQ_value (F : Nat) (c : Ctx) {dim bits low cst cstInv reg acc add : Nat}
    (hc : Binds c (mflBinds dim bits low cst cstInv reg acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 6) ((ampCtx c g).withVar "z" (z : ℂ)) mflQ =
      (setRegN (mulPrepN bits low reg acc add z) reg bits (cst * getRegN z reg low) : ℂ) := by
  have h := hc.word (by simp) g z
  have v := fun (s : String) (x : Nat) (hs : ((ampCtx c g).withVar "z" (z : ℂ)).lookupVar s =
    (x : ℂ)) (fu : Nat) ↦ valN_var newDefs fu _ s x hs
  exact setReg_value newDefs new_setReg_lookup (F + 5) _ _ _ _ _ _ reg bits _
    (mflP_value F c hc g z) (v _ _ (h.get "regBase" reg) _) (v _ _ (h.get "bits" bits) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ (h.get "cst" cst) _)
      (getReg_value newDefs new_getReg_lookup (F + 4) _ _ _ _ z reg low (v _ _ (wordVar c g z) _)
        (v _ _ (h.get "regBase" reg) _) (v _ _ (h.get "low" low) _)))

structure MflGeom (dim bits low cst cstInv reg acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hlow0 : 0 < low
  hlow : low ≤ bits
  hinv : cst * cstInv % 2 ^ bits = 1
  hci : cstInv < 2 ^ bits
  hcst : cst < 2 ^ bits
  hra : reg + bits ≤ acc

theorem mfl_geom (F : Nat) (c : Ctx) {dim bits low cst cstInv reg acc add : Nat}
    (hc : Binds c (mflBinds dim bits low cst cstInv reg acc add))
    (hr : SProp'.holds newDefs F c newMFL.requires) :
    MflGeom dim bits low cst cstInv reg acc add := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vl := v _ _ (hc.get "low" low)
  have vc := v _ _ (hc.get "cst" cst)
  have vi := v _ _ (hc.get "cstInv" cstInv)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  exact ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb h1,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h8,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
        (evalF_lit_any _ _ _ _)) vm h9⟩,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vl h2,
    le_of_holds _ _ _ _ _ _ _ vl vb h3,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vc vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) h4,
    lt_of_holds _ _ _ _ _ _ _ vi vM h5,
    lt_of_holds _ _ _ _ _ _ _ vc vM h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va h7⟩

theorem mfl_req (F : Nat) (c : Ctx) {dim bits low cst cstInv reg acc add : Nat}
    (hc : Binds c (mflBinds dim bits low cst cstInv reg acc add))
    (G : MflGeom dim bits low cst cstInv reg acc add) :
    SProp'.holds newDefs F c newMFL.requires := by
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vl := v _ _ (hc.get "low" low)
  have vc := v _ _ (hc.get "cst" cst)
  have vi := v _ _ (hc.get "cstInv" cstInv)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb G.L.positive,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vl G.hlow0,
    holds_le _ _ _ _ _ _ _ vl vb G.hlow,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vc vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) G.hinv,
    holds_lt _ _ _ _ _ _ _ vi vM G.hci,
    holds_lt _ _ _ _ _ _ _ vc vM G.hcst,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va G.hra,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd G.L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm G.L.fits⟩

/-- **`mulFromLowConst` FROM ITS THREE CALLS' ROWS.** -/
theorem mfl_parsedCall (F dim bits low cst cstInv reg acc add : Nat) (c : Ctx)
    (hc : Binds c (mflBinds dim bits low cst cstInv reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 17) env
        (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
          GExpr.lit cstInv, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newMFL newDefs (F + 6) c dim C := by
  have h1 : Binds (bindCtx c (maclBinds dim bits low cst reg acc add))
      (maclBinds dim bits low cst reg acc add) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase"
      dim bits 1 reg 1 acc)) (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase"
      dim bits 1 reg 1 acc) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h3 : Binds (bindCtx c (macBinds dim bits ((2 ^ bits - cstInv) % 2 ^ bits) reg acc add))
      (macBinds dim bits ((2 ^ bits - cstInv) % 2 ^ bits) reg acc add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := macl_parsedCall (F + 1) dim bits low cst reg acc add _ h1 aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := sw_parsedCall (F + 8) dim bits reg 1 acc 1 _ h2 aenv env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := mac_parsedCall F dim bits ((2 ^ bits - cstInv) % 2 ^ bits) reg acc add
    _ h3 aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 17) env
        (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
          GExpr.lit cstInv, GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 15) env
            (Circ.call "mulAccConstLow" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
              GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 14) env
              (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit reg, GExpr.lit 1,
                GExpr.lit acc, GExpr.lit 1] MapExpr.idM))
            (elabAt geGadgets aenv (F + 14) env
              (Circ.call "mulAccConst"
                [GExpr.lit bits, GExpr.lit ((2 ^ bits - cstInv) % 2 ^ bits),
                 GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairAction newMFL newDefs (F + 6) dim c _ mflP mflQ
      (fun z ↦ mulPrepN bits low reg acc add z)
      (fun z ↦ setRegN (mulPrepN bits low reg acc add z) reg bits (cst * getRegN z reg low))
      mfl_binders mfl_assumes mfl_ensures (hc.get "dim" dim)
      (fun g z ↦ by
        have := mflP_value (F + 1) c hc g z
        rwa [show F + 1 + 5 = F + 6 by omega] at this)
      (mflQ_value F c hc)
    intro g hreq
    have G := mfl_geom _ _ (hc.amp g) hreq
    have hsep := G.L.sep; have hfit := G.L.fits; have hra := G.hra; have hlw := G.hlow
    have SG : StridedGeom dim bits reg 1 acc 1 :=
      ⟨Nat.one_pos, Nat.one_pos, fun i hi ↦ ⟨by omega, by omega⟩, fun i j hi hj ↦ by omega⟩
    have p1 := macl_rowAction (F + 1) dim bits low cst reg acc add _ h1
      ⟨⟨G.L, by omega⟩, G.hlow⟩ C₁ hr₁
    have p2 := sw_rowAction (F + 8) dim bits reg 1 acc 1 _ h2 SG C₂ hr₂
    have p3 := mac_rowAction F dim bits _ reg acc add _ h3 ⟨G.L, by omega⟩ C₃ hr₃
    have hQ : ∀ z, z < 2 ^ dim →
        setRegN (setRegN z reg bits (getRegN z reg low)) acc bits 0 < 2 ^ dim :=
      fun z hz ↦ setRegN_lt (setRegN_lt hz (by omega)) (by omega)
    have q1 := (p1.precomp (fun z ↦ setRegN (setRegN z reg bits (getRegN z reg low)) acc bits 0)
      hQ).congr (out' := fun z ↦ word dim (addConstN bits (cst * getRegN z reg low) acc
        (mulPrepN bits low reg acc add z))) (fun z _ ↦ by
          beta_reduce
          rw [getRegN_setRegN_off (show reg + low ≤ acc ∨ acc + bits ≤ reg by omega),
            getRegN_setRegN_prefix G.hlow,
            Nat.mod_eq_of_lt (getRegN_lt z reg low)]
          rfl)
    exact mul_inplace_tail G.L hra G.hlow G.hinv G.hci C₁ C₂ C₃ q1 p2 p3

/-- the `mulFromLowConst` row's action, read from the row alone -/
theorem mfl_rowAction (F dim bits low cst cstInv reg acc add : Nat) (c : Ctx)
    (hc : Binds c (mflBinds dim bits low cst cstInv reg acc add))
    (G : MflGeom dim bits low cst cstInv reg acc add)
    (C : BaseCom dim) (hrow : Block newMFL newDefs (F + 6) c dim C) :
    PairAction C (fun z ↦ mulPrepN bits low reg acc add z)
      (fun z ↦ word dim (setRegN (mulPrepN bits low reg acc add z) reg bits
        (cst * getRegN z reg low))) :=
  pairAction_of_block newMFL newDefs (F + 6) dim c C mflP mflQ _ _ mfl_binders mfl_assumes
    mfl_ensures (hc.get "dim" dim)
    (fun g z ↦ by
      have := mflP_value (F + 1) c hc g z
      rwa [show F + 1 + 5 = F + 6 by omega] at this)
    (mflQ_value F c hc) (fun g ↦ mfl_req _ _ (hc.amp g) G) hrow

#verify_clean inv_cancel
#verify_clean mfl_word
#verify_clean mul_inplace_tail
#verify_clean mfl_parsedCall
#verify_clean mfl_rowAction

end GEFullStatePilot
