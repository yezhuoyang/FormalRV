import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Hadamards

/-!
# Full-state row of `cosetPrepFromZero` from its callees' rows

This module parses the `cosetPrepFromZero` gadget of `GE2021.prog` and proves its row from its three
callees' rows only. The `hadamards` row turns the clear register into a uniform superposition, and the
`mulFromLowConst` and `addConstInto` rows act on each branch (`PairAction.seqSum`), giving `k + x*N`
(`coset_branch`, `coset_action`). The output column holds the register `k + j*N` in every branch `j`
(`coset_Q`), and `coset_parsedCall` is the parsed call with its row.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `cosetPrepFromZero` from its three callees' rows only

The `hadamards` row turns the clear register into `Σ x<2^cm |x⟩/√2^cm`; the `mulFromLowConst`
and `addConstInto` rows act on each branch (`PairAction.seqSum`), giving `k + x*N`. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows (amplitudeOver)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)
open GEWordContract

qparmspec_def newCoset from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "cosetPrepFromZero"

/-! ### Words -/

/-- the admitted input: register, accumulator and work band clear -/
def prepZeroN (bits reg acc add z : Nat) : Nat :=
  setRegN (setRegN (setRegN z reg bits 0) acc bits 0) add (bits + 1) 0

theorem prepZero_facts {bits reg acc add : Nat} (hra : reg + bits ≤ acc) (had : acc + bits ≤ add)
    (z m : Nat) (hm : m ≤ bits) :
    getRegN (prepZeroN bits reg acc add z) reg m = 0 ∧
      getRegN (prepZeroN bits reg acc add z) acc bits = 0 ∧
      getRegN (prepZeroN bits reg acc add z) add (bits + 1) = 0 := by
  unfold prepZeroN
  refine ⟨?_, ?_, getRegN_setRegN_zero_sub ⟨le_rfl, le_rfl⟩⟩
  · rw [getRegN_setRegN_off (show reg + m ≤ add ∨ add + (bits + 1) ≤ reg by omega),
      getRegN_setRegN_off (show reg + m ≤ acc ∨ acc + bits ≤ reg by omega),
      getRegN_setRegN_zero_sub ⟨le_rfl, by omega⟩]
  · rw [getRegN_setRegN_off (Or.inl had), getRegN_setRegN_zero_sub ⟨le_rfl, le_rfl⟩]

theorem coset_branch {bits cm reg acc add : Nat} (hra : reg + bits ≤ acc)
    (had : acc + bits ≤ add) (hcm : cm ≤ bits) (z x : Nat) (hx : x < 2 ^ cm) :
    mulPrepN bits cm reg acc add (setRegN (prepZeroN bits reg acc add z) reg cm x) =
      setRegN (prepZeroN bits reg acc add z) reg cm x := by
  obtain ⟨hr, ha, hd⟩ := prepZero_facts hra had z bits le_rfl
  generalize prepZeroN bits reg acc add z = P at hr ha hd ⊢
  unfold mulPrepN
  rw [getRegN_setRegN_prefix le_rfl, Nat.mod_eq_of_lt hx]
  have h1 : setRegN (setRegN P reg cm x) reg bits x = setRegN P reg cm x := by
    apply setRegN_eq_self
    apply Nat.eq_of_testBit_eq; intro j
    simp only [testBit_getRegN, testBit_setRegN, Nat.testBit_mod_two_pow]
    by_cases hj : j < bits
    · by_cases hjc : j < cm
      · rw [if_pos (show reg ≤ reg + j ∧ reg + j < reg + cm by omega), Nat.add_sub_cancel_left]
      · rw [if_neg (show ¬(reg ≤ reg + j ∧ reg + j < reg + cm) by omega)]
        have hP0 : P.testBit (reg + j) = false := by
          have := congrArg (fun w ↦ Nat.testBit w j) hr
          simp only [testBit_getRegN, decide_eq_true hj, Bool.true_and, Nat.zero_testBit] at this
          exact this
        rw [hP0, Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide)
          (by omega)))]
    · simp [hj]
  rw [h1]
  have h2 : setRegN (setRegN P reg cm x) acc bits 0 = setRegN P reg cm x :=
    setRegN_eq_self (by
      rw [getRegN_setRegN_off (show acc + bits ≤ reg ∨ reg + cm ≤ acc by omega), ha,
        Nat.zero_mod])
  rw [h2]
  exact setRegN_eq_self (by
    rw [getRegN_setRegN_off (show add + (bits + 1) ≤ reg ∨ reg + cm ≤ add by omega), hd,
      Nat.zero_mod])

theorem coset_out {bits cm reg acc add N k : Nat} (hra : reg + bits ≤ acc)
    (had : acc + bits ≤ add) (hcm : cm ≤ bits) (z x : Nat) (hx : x < 2 ^ cm) :
    addConstN bits k reg (setRegN (mulPrepN bits cm reg acc add
        (setRegN (prepZeroN bits reg acc add z) reg cm x)) reg bits
        (N * getRegN (setRegN (prepZeroN bits reg acc add z) reg cm x) reg cm)) =
      setRegN (prepZeroN bits reg acc add z) reg bits (k + x * N) := by
  rw [coset_branch hra had hcm z x hx, getRegN_setRegN_prefix le_rfl, Nat.mod_eq_of_lt hx,
    setRegN_setRegN_sub hcm]
  unfold addConstN
  rw [getRegN_setRegN_same, setRegN_setRegN_same]
  exact setRegN_bits_eq (by rw [Nat.mod_add_mod]; congr 1; ring)

/-! ### The row -/

def prepZeroBody : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [.var "z", .var "regBase", .var "bits", .lit 0],
    .var "accBase", .var "bits", .lit 0], .var "addBase", (SExpr.var "bits").add (.lit 1), .lit 0]

def prepZeroParams : List String := ["bits", "regBase", "accBase", "addBase", "z"]

theorem new_prepZero_lookup : newDefs.find? (fun p => p.1 == "prepZeroWord") =
    some ("prepZeroWord", { params := prepZeroParams, body := prepZeroBody }) := rfl

theorem prepZeroBody_value (F : Nat) (c' : Ctx) {bits reg acc add z : Nat}
    (hb : c'.lookupVar "bits" = (bits : ℂ)) (hr : c'.lookupVar "regBase" = (reg : ℂ))
    (ha : c'.lookupVar "accBase" = (acc : ℂ)) (hd : c'.lookupVar "addBase" = (add : ℂ))
    (hz : c'.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3) c' prepZeroBody = (prepZeroN bits reg acc add z : ℂ) := by
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x h
  have s1 := setReg_value newDefs new_setReg_lookup F c' _ _ _ _ z reg bits 0
    (v _ _ hz _) (v _ _ hr _) (v _ _ hb _) (evalF_lit_any _ _ _ _)
  have s2 := setReg_value newDefs new_setReg_lookup (F + 1) c' _ _ _ _ _ acc bits 0 s1
    (v _ _ ha _) (v _ _ hb _) (evalF_lit_any _ _ _ _)
  exact setReg_value newDefs new_setReg_lookup (F + 2) c' _ _ _ _ _ add (bits + 1) 0 s2
    (v _ _ hd _) (evalF_add_nat _ _ _ _ _ _ _ (v _ _ hb _) (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

def cosetP : SExpr :=
  .app "prepZeroWord" [.var "bits", .var "regBase", .var "accBase", .var "addBase", .var "z"]

def cosetE : SExpr :=
  .app "setReg" [cosetP, .var "regBase", .var "bits",
    (SExpr.var "k").add ((SExpr.var "j").mul (.var "N"))]

def cosetQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (fullKet2Body "j" (.var "cm") (amplitudeOver "cm") cosetE)

theorem coset_binders : newCoset.binders = [("α", none)] := rfl
theorem coset_assumes : newCoset.assumes = some { ket := fullKet cosetP } := rfl
theorem coset_ensures : newCoset.ensures = some { ket := cosetQk } := rfl

abbrev cosetBinds (dim bits cm N Ninv k reg acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), ("k", k),
    ("regBase", reg), ("accBase", acc), ("addBase", add)]

theorem cosetP_value (F : Nat) (cc : Ctx) {bits reg acc add z : Nat}
    (hb : cc.lookupVar "bits" = (bits : ℂ)) (hr : cc.lookupVar "regBase" = (reg : ℂ))
    (ha : cc.lookupVar "accBase" = (acc : ℂ)) (hd : cc.lookupVar "addBase" = (add : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc cosetP = (prepZeroN bits reg acc add z : ℂ) := by
  rw [cosetP, evalF_app_any newDefs (F + 3) _ "prepZeroWord" "prepZeroWord" _ _
    new_prepZero_lookup]
  apply prepZeroBody_value <;>
    simp [Ctx.lookupVar, prepZeroParams, valN_var _ _ _ _ _ hb, valN_var _ _ _ _ _ hr,
      valN_var _ _ _ _ _ ha, valN_var _ _ _ _ _ hd, valN_var _ _ _ _ _ hz]

/-- the value of the output column: every branch `j`, the register `k + j*N` -/
theorem coset_Q (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add)) (g : Nat → ℂ) :
    Ket.toVec newDefs (F + 5) (ampCtx c g) dim cosetQk =
      outKet dim (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) g := by
  have ha := hc.amp g
  have hw := fun z ↦ ha.word (by simp) g z
  rw [cosetQk, fullKet2_toVec newDefs (F + 5) dim _ "j" (.var "cm") (amplitudeOver "cm") cosetE
    cm (hadS cm) (fun z j ↦ setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))
    (by decide) (ha.get "dim" dim)
    (fun z ↦ valN_var _ _ _ _ _ ((hw z).get "cm" cm))
    (fun z j ↦ amp_value _ _ "cm" cm z (lk_ne _ (by decide) ((hw z).get "cm" cm))
      (lk_ne _ (by decide) (wordVar c g z)))
    (fun z j ↦ setReg_value newDefs new_setReg_lookup (F + 4) _ _ _ _ _ _ reg bits _
      (cosetP_value F _ (lk_ne _ (by decide) ((hw z).get "bits" bits))
        (lk_ne _ (by decide) ((hw z).get "regBase" reg))
        (lk_ne _ (by decide) ((hw z).get "accBase" acc))
        (lk_ne _ (by decide) ((hw z).get "addBase" add))
        (lk_ne _ (by decide) (wordVar c g z)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "regBase" reg)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "bits" bits)))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "k" k)))
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
          (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "N" N))))))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

structure CosetGeom (dim bits cm N Ninv k reg acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hcm0 : 0 < cm
  hcm : cm ≤ bits
  hk : k < N
  hodd : N % 2 = 1
  hinv : N * Ninv % 2 ^ bits = 1
  hNi : Ninv < 2 ^ bits
  hN : N < 2 ^ bits
  hra : reg + bits ≤ acc

theorem coset_geom (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add))
    (hr : SProp'.holds newDefs F c newCoset.requires) :
    CosetGeom dim bits cm N Ninv k reg acc add := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cm" cm)
  have vN := v _ _ (hc.get "N" N)
  have vi := v _ _ (hc.get "Ninv" Ninv)
  have vk := v _ _ (hc.get "k" k)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  have hcm0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc h1
  have hcm := le_of_holds _ _ _ _ _ _ _ vc vb h2
  exact ⟨⟨by omega,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h9,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
        (evalF_lit_any _ _ _ _)) vm h10⟩,
    hcm0, hcm, lt_of_holds _ _ _ _ _ _ _ vk vN h3,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ vN (evalF_lit_any _ _ _ _) (by decide))
      (evalF_lit_any _ _ _ _) h4,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vN vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) h5,
    lt_of_holds _ _ _ _ _ _ _ vi vM h6, lt_of_holds _ _ _ _ _ _ _ vN vM h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va h8⟩

theorem coset_req (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add))
    (G : CosetGeom dim bits cm N Ninv k reg acc add) :
    SProp'.holds newDefs F c newCoset.requires := by
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cm" cm)
  have vN := v _ _ (hc.get "N" N)
  have vi := v _ _ (hc.get "Ninv" Ninv)
  have vk := v _ _ (hc.get "k" k)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc G.hcm0,
    holds_le _ _ _ _ _ _ _ vc vb G.hcm, holds_lt _ _ _ _ _ _ _ vk vN G.hk,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ vN (evalF_lit_any _ _ _ _) (by decide))
      (evalF_lit_any _ _ _ _) G.hodd,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vN vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) G.hinv,
    holds_lt _ _ _ _ _ _ _ vi vM G.hNi, holds_lt _ _ _ _ _ _ _ vN vM G.hN,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va G.hra,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd G.L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm G.L.fits⟩

theorem coset_Qw (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add)) (g : Nat → ℂ) :
    restWires dim (Ket.wires newDefs (F + 5) (ampCtx c g) cosetQk) = [] :=
  fullKet2_wires newDefs (F + 5) dim _ "j" _ _ _ cm (by decide) ((hc.amp g).get "dim" dim)
    (valN_var _ _ _ _ _ (((hc.amp g).word (by simp) g 0).get "cm" cm))

/-- the three rows' composite: prepare, multiply, offset, branch by branch -/
theorem coset_action {dim bits cm N Ninv k reg acc add : Nat}
    (G : CosetGeom dim bits cm N Ninv k reg acc add) {C₁ C₂ C₃ : BaseCom dim}
    (p1 : PairAction C₁ (fun w ↦ setRegN w reg cm 0)
      (fun w ↦ hadS cm • ∑ x ∈ Finset.range (2 ^ cm), word dim (setRegN w reg cm x)))
    (p2 : PairAction C₂ (fun w ↦ mulPrepN bits cm reg acc add w)
      (fun w ↦ word dim (setRegN (mulPrepN bits cm reg acc add w) reg bits
        (N * getRegN w reg cm))))
    (p3 : PairAction C₃ (fun w ↦ setRegN w add (bits + 1) 0)
      (fun w ↦ word dim (addConstN bits k reg (setRegN w add (bits + 1) 0)))) :
    PairAction (Com.useq C₁ (Com.useq C₂ C₃)) (fun z ↦ prepZeroN bits reg acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) := by
  have hsep := G.L.sep; have hfit := G.L.fits; have hra := G.hra; have hcm := G.hcm
  have hP : ∀ z, z < 2 ^ dim → prepZeroN bits reg acc add z < 2 ^ dim := fun z hz ↦ by
    unfold prepZeroN
    exact setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega)) (by omega)
  have q1 := ((p1.precomp (fun z ↦ prepZeroN bits reg acc add z) hP).congr_inp
    (inp' := fun z ↦ prepZeroN bits reg acc add z) (fun z _ ↦ by
      beta_reduce
      exact setRegN_eq_self (by
        rw [(prepZero_facts hra hsep z cm hcm).1, Nat.zero_mod]))).congr
    (out' := fun z ↦ hadS cm • ∑ x ∈ Finset.range (2 ^ cm),
      word dim (mulPrepN bits cm reg acc add (setRegN (prepZeroN bits reg acc add z) reg cm x)))
    (fun z _ ↦ by
      beta_reduce
      congr 1
      exact Finset.sum_congr rfl (fun x hx ↦ by
        rw [coset_branch hra hsep hcm z x (Finset.mem_range.mp hx)]))
  have hclear : ∀ w V, setRegN (setRegN (mulPrepN bits cm reg acc add w) reg bits V) add
      (bits + 1) 0 = setRegN (mulPrepN bits cm reg acc add w) reg bits V := fun w V ↦ by
    apply setRegN_eq_self
    rw [getRegN_setRegN_off (show add + (bits + 1) ≤ reg ∨ reg + bits ≤ add by omega)]
    unfold mulPrepN
    rw [getRegN_setRegN_same, Nat.zero_mod]
  have p2' := p2.congr (out' := fun w ↦ word dim (setRegN (setRegN (mulPrepN bits cm reg acc add w)
      reg bits (N * getRegN w reg cm)) add (bits + 1) 0))
      (fun w _ ↦ by beta_reduce; rw [hclear])
  have p23 := PairAction.seq (inp₂ := fun w ↦ setRegN w add (bits + 1) 0)
    (fun w ↦ setRegN (mulPrepN bits cm reg acc add w) reg bits (N * getRegN w reg cm)) p2' p3
    (fun w hw ↦ by
      unfold mulPrepN
      exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hw (by omega)) (by omega))
        (by omega)) (by omega))
  have q := PairAction.seqSum (hadS cm) (2 ^ cm)
    (fun z x ↦ setRegN (prepZeroN bits reg acc add z) reg cm x) q1 p23
    (fun z x hz _ ↦ setRegN_lt (hP z hz) (by omega))
  refine q.congr (fun z _ ↦ ?_)
  beta_reduce
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [hclear, coset_out hra hsep hcm z x (Finset.mem_range.mp hx)]

/-- **`cosetPrepFromZero` FROM ITS THREE CALLS' ROWS.** -/
theorem coset_parsedCall (F dim bits cm N Ninv k reg acc add : Nat) (c : Ctx)
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newCoset newDefs (F + 5) c dim C := by
  have h1 : Binds (bindCtx c (hadBinds dim reg cm)) (hadBinds dim reg cm) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (mflBinds dim bits cm N Ninv reg acc add))
      (mflBinds dim bits cm N Ninv reg acc add) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h3 : Binds (bindCtx c (aciBinds dim bits k reg add)) (aciBinds dim bits k reg add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := had_parsedCall F (F + 15) dim reg cm _ h1 aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := mfl_parsedCall F dim bits cm N Ninv reg acc add _ h2 aenv env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := aci_parsedCall (F + 5) dim bits k reg add _ h3 aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 18) env
            (Circ.call "hadamards" [GExpr.lit reg, GExpr.lit cm] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 17) env
              (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
                GExpr.lit Ninv, GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM))
            (elabAt geGadgets aenv (F + 17) env
              (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit k, GExpr.lit reg,
                GExpr.lit add] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairActionK newCoset newDefs (F + 5) dim c _ cosetP _
      (fun z ↦ prepZeroN bits reg acc add z) _ coset_binders coset_assumes coset_ensures
      (hc.get "dim" dim)
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        have := cosetP_value (F + 1) _ (h.get "bits" bits) (h.get "regBase" reg)
          (h.get "accBase" acc) (h.get "addBase" add) (wordVar c g z)
        rwa [show F + 1 + 4 = F + 5 by omega] at this)
      (coset_Q F c hc) (coset_Qw F c hc)
    intro g hreq
    have G := coset_geom _ _ (hc.amp g) hreq
    have hsep := G.L.sep; have hfit := G.L.fits; have hra := G.hra; have hcm := G.hcm
    exact coset_action G
      (had_rowAction F dim reg cm _ h1 G.hcm0 (by omega) C₁ hr₁)
      (mfl_rowAction F dim bits cm N Ninv reg acc add _ h2
        ⟨G.L, G.hcm0, G.hcm, G.hinv, G.hNi, G.hN, G.hra⟩ C₂ hr₂)
      (aci_rowAction (F + 5) dim bits k reg add _ h3 ⟨G.L.positive, by omega, by omega⟩ C₃ hr₃)

#verify_clean coset_action
#verify_clean coset_parsedCall

end GEFullStatePilot
