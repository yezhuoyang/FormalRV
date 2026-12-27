import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpec

/-!
# Parsed table laws, reverse-step requires and gUnloop3HalfA requires

This module reads the parsed table laws in both directions (`TabNum`, `VentNum`, `ventLaw_iff`), rebuilds the
reverse step's parsed `requires` from numeric facts (`step_requires_of`), and reads the coherent
`gUnloop3HalfA` `requires` trip by trip (`TripFacts`, `half_facts`). Only parsed `requires` text is read; no
gadget body.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values allLt_iff)
open HoareUnloop3StepCells (Layout bandWidth rowFuel VentLaw width_value cb_width_value)
open HoareUnloop3HalfCells (StepReq withK2 k2_values block_req blockBody)

/-! ### Numeric table laws -/

/-- One table pair's lookup law at base `T`. -/
def TabNum (w : String → Nat) (tanf : Nat → Nat) (T : Nat) : Prop :=
  ∀ addr < 2 ^ (2 * w "w3"),
    AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) (T + 2 ^ (2 * w "w3")) addr
        (2 ^ (2 * w "w3")) < w "modulus" ∧
      AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) T addr (2 ^ (2 * w "w3")) =
        (2 ^ (w "ell" + 1) - (w "modulus" - AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1)
          (T + 2 ^ (2 * w "w3")) addr (2 ^ (2 * w "w3")))) % 2 ^ (w "ell" + 1)

/-- One table pair's vent law at base `T`. -/
def VentNum (w : String → Nat) (tanf tb : Nat → Nat) (T : Nat) : Prop :=
  ∀ k < 2, VentLaw w tanf tb (T + k * 2 ^ (2 * w "w3"))

theorem pow2E_value (de : DefEnv) (f : Nat) (c : Ctx) (w3 : Nat)
    (h : SExpr.evalF de f c (.var "w3") = (w3 : ℂ)) :
    SExpr.evalF de f c pow2E = ((2 ^ (2 * w3) : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) h)

/-- The parsed lookup law at any table-base expression, as its numeric law. -/
theorem tabAddr_iff (F : Nat) (c : Ctx) (w : String → Nat) (tanf : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ)) (hmod : w "modulus" ≤ 2 ^ w "ell")
    (te : SExpr) (T : Nat)
    (hte : ∀ f (a : Nat), SExpr.evalF gDefs f (c.withVar "addr" (a : ℂ)) te = (T : ℂ)) :
    SProp'.holds gDefs (rowFuel F w) c (tabAddr te) ↔ TabNum w tanf T := by
  have hp2 := pow2E_value gDefs (rowFuel F w) c (w "w3") (valN_var _ _ _ _ _ (hv "w3"))
  rw [tabAddr, allLt_iff _ _ _ _ _ (2 ^ (2 * w "w3")) hp2]
  apply forall_congr'
  intro addr
  apply imp_congr_right
  intro ha
  let ca := c.withVar "addr" (addr : ℂ)
  have hva := bind_values c w hv "addr" addr
  have lv (fl : Nat) (s : String) (n : Nat) (hs : Symbolic.Env.update w "addr" addr s = n) :
      SExpr.evalF gDefs fl ca (.var s) = (n : ℂ) :=
    valN_var gDefs fl ca s n ((hva s).trans (by rw [hs]))
  have hta : ∀ n, ca.lookupArr "Tanf" n = (tanf n : ℂ) := fun n ↦ by
    simpa [ca, Ctx.withVar, Ctx.lookupArr] using! ht n
  have hw (fl : Nat) : SExpr.evalF gDefs fl ca (.mul (.lit 2) (.var "w3")) =
      ((2 * w "w3" : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (lv fl "w3" _ (by simp [Symbolic.Env.update]))
  have hW (fl : Nat) : SExpr.evalF gDefs fl ca (.add (.var "ell") (.lit 1)) =
      ((w "ell" + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (lv fl "ell" _ (by simp [Symbolic.Env.update])) (evalF_lit_any _ _ _ 1)
  have hl1 := AnfFold.lookupVal_value_at tanf (2 * w "w3") (w "ell" + 1) T addr (F + 1) ca hta
    _ _ _ _ hw hW (fun fl ↦ hte fl addr) (fun fl ↦ lv fl "addr" _ (by simp [Symbolic.Env.update]))
  have hl2 := AnfFold.lookupVal_value_at tanf (2 * w "w3") (w "ell" + 1)
    (T + 2 ^ (2 * w "w3")) addr (F + 1) ca hta _ _ _ _ hw hW
    (fun fl ↦ evalF_add_nat _ _ _ _ _ _ _ (hte fl addr)
      (pow2E_value gDefs fl ca (w "w3") (lv fl "w3" _ (by simp [Symbolic.Env.update]))))
    (fun fl ↦ lv fl "addr" _ (by simp [Symbolic.Env.update]))
  have hfuel : F + 1 + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1) (2 ^ (2 * w "w3")) + 2 =
      rowFuel F w := by unfold rowFuel; omega
  rw [hfuel] at hl1 hl2
  have hmv := lv (rowFuel F w) "modulus" (w "modulus") (by simp [Symbolic.Env.update])
  have hpw := valN_pow gDefs (rowFuel F w) ca (.lit 2) (.add (.var "ell") (.lit 1)) 2
    (w "ell" + 1) (evalF_lit_any _ _ _ 2) (hW _)
  constructor
  · rintro ⟨h1, h2⟩
    have hlt := lt_of_holds _ _ _ _ _ _ _ hl2 hmv h1
    refine ⟨hlt, ?_⟩
    have hsub := valN_sub gDefs (rowFuel F w) ca _ _ _ _ hmv hl2 (le_of_lt hlt)
    have hle : w "modulus" - AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1)
        (T + 2 ^ (2 * w "w3")) addr (2 ^ (2 * w "w3")) ≤ 2 ^ (w "ell" + 1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (w "ell"))
      omega
    have hrhs := valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpw hsub hle) hpw
      (Nat.two_pow_pos _)
    exact eq_of_holds _ _ _ _ _ _ _ hl1 hrhs h2
  · rintro ⟨hlt, heq⟩
    refine ⟨holds_lt _ _ _ _ _ _ _ hl2 hmv hlt, ?_⟩
    have hsub := valN_sub gDefs (rowFuel F w) ca _ _ _ _ hmv hl2 (le_of_lt hlt)
    have hle : w "modulus" - AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1)
        (T + 2 ^ (2 * w "w3")) addr (2 ^ (2 * w "w3")) ≤ 2 ^ (w "ell" + 1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (w "ell"))
      omega
    have hrhs := valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpw hsub hle) hpw
      (Nat.two_pow_pos _)
    exact holds_eq _ _ _ _ _ _ _ hl1 hrhs heq

/-- One vent atom, both directions. -/
theorem vent_atom_iff (F : Nat) (c : Ctx) (w off b lo hi : Nat) (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (te bE lE hE wE : SExpr)
    (hte : SExpr.evalF gDefs F c te = (off : ℂ))
    (hw : SExpr.evalF gDefs F c wE = (w : ℂ))
    (vb : SExpr.evalF gDefs F c bE = (b : ℂ))
    (vl : SExpr.evalF gDefs F c lE = (lo : ℂ))
    (vh : SExpr.evalF gDefs F c hE = (hi : ℂ)) :
    SProp'.holds gDefs (F + 1) c (.cmp .eq
      (.app "bit" [.idx "Tbar" (.add (.add (.mul te (.lit 4096))
        (.mul bE (.pow (.lit 2) wE))) lE), hE])
      (.app "bit" [.idx "Tanf" (.add (.add te lE) (.mul (.pow (.lit 2) wE) hE)), bE])) ↔
      (tb (off * 4096 + b * 2 ^ w + lo)).testBit hi =
        (tanf (off + lo + 2 ^ w * hi)).testBit b := by
  have vph := valN_pow gDefs F c (.lit 2) wE 2 w (evalF_lit_any _ _ _ _) hw
  have viB := evalF_add_nat gDefs F c _ _ (off * 4096 + b * 2 ^ w) lo
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hte (evalF_lit_any _ _ _ _))
      (evalF_mul_nat _ _ _ _ _ _ _ vb vph)) vl
  have viA := evalF_add_nat gDefs F c _ _ (off + lo) (2 ^ w * hi)
    (evalF_add_nat _ _ _ _ _ _ _ hte vl) (evalF_mul_nat _ _ _ _ _ _ _ vph vh)
  have vB := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c
    (.idx "Tbar" _) hE (tb (off * 4096 + b * 2 ^ w + lo)) hi
    (by rw [evalF_idx_any, viB, toN_natCast]; exact hb _) vh
  have vA := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c
    (.idx "Tanf" _) bE (tanf (off + lo + 2 ^ w * hi)) b
    (by rw [evalF_idx_any, viA, toN_natCast]; exact ht _) vb
  constructor
  · intro h
    have e := eq_of_holds _ _ _ _ _ _ _ vB vA h
    unfold bitN at e
    cases hB : (tb (off * 4096 + b * 2 ^ w + lo)).testBit hi <;>
      cases hA : (tanf (off + lo + 2 ^ w * hi)).testBit b <;> simp_all
  · intro h
    apply holds_eq _ _ _ _ _ _ _ vB vA
    unfold bitN
    rw [h]

/-- The parsed vent law at any table-base expression, as its numeric law. -/
theorem ventLaw_iff (F : Nat) (c : Ctx) (w : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (te : SExpr) (T : Nat)
    (hte : ∀ f (k b lo hi : Nat), SExpr.evalF gDefs f ((((c.withVar "cube" (k : ℂ)).withVar "b"
      (b : ℂ)).withVar "mL" (lo : ℂ)).withVar "mH" (hi : ℂ)) te = (T : ℂ)) :
    SProp'.holds gDefs (F + 1) c (ventLaw te) ↔ VentNum w tanf tb T := by
  rw [ventLaw, allLt_iff _ _ _ _ _ 2 (evalF_lit_any _ _ _ _)]
  unfold VentNum VentLaw
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  have hvk := bind_values c w hv "cube" k
  rw [allLt_iff _ _ _ _ _ (w "ell" + 1)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvk "ell")) (evalF_lit_any _ _ _ _))]
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro hb'
  have hvb := bind_values _ _ hvk "b" b
  rw [allLt_iff _ _ _ _ _ (2 ^ w "w3")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hvb "w3")))]
  apply forall_congr'
  intro lo
  apply imp_congr_right
  intro hlo
  have hvl := bind_values _ _ hvb "mL" lo
  rw [allLt_iff _ _ _ _ _ (2 ^ w "w3")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hvl "w3")))]
  apply forall_congr'
  intro hi
  apply imp_congr_right
  intro hhi
  let cc := (((c.withVar "cube" (k : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (lo : ℂ)).withVar
    "mH" (hi : ℂ)
  have hvc := bind_values _ _ hvl "mH" hi
  have lv (s : String) (n : Nat)
      (hs : Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update w "cube" k) "b" b) "mL" lo) "mH" hi
        s = n) : SExpr.evalF gDefs F cc (.var s) = (n : ℂ) :=
    valN_var gDefs F cc s n ((hvc s).trans (by rw [hs]))
  have htc : ∀ n, cc.lookupArr "Tanf" n = (tanf n : ℂ) := fun n ↦ by
    simpa [cc, Ctx.withVar, Ctx.lookupArr] using! ht n
  have hbc : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ) := fun n ↦ by
    simpa [cc, Ctx.withVar, Ctx.lookupArr] using! hb n
  have vo : SExpr.evalF gDefs F cc (te.add ((SExpr.var "cube").mul pow2E)) =
      ((T + k * 2 ^ (2 * w "w3") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (hte F k b lo hi)
      (evalF_mul_nat _ _ _ _ _ _ _ (lv "cube" _ (by simp [Symbolic.Env.update]))
        (pow2E_value gDefs F cc (w "w3") (lv "w3" _ (by simp [Symbolic.Env.update]))))
  exact vent_atom_iff F cc (w "w3") _ b lo hi tanf tb htc hbc _ _ _ _ _ vo
    (lv "w3" _ (by simp [Symbolic.Env.update])) (lv "b" _ (by simp [Symbolic.Env.update]))
    (lv "mL" _ (by simp [Symbolic.Env.update])) (lv "mH" _ (by simp [Symbolic.Env.update]))

/-! ### The step's parsed `requires` from numeric facts -/

/-- The reverse step's `requires` holds at any context reading `w`, from its layout, its
modulus bound and its two numeric table laws. -/
theorem step_requires_of (F : Nat) (c : Ctx) (w : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (h : StepReq w) (hmod : w "modulus" ≤ 2 ^ w "ell") (htab : TabNum w tanf (w "tOff"))
    (hvent : VentNum w tanf tb (w "tOff")) :
    SProp'.holds gDefs (rowFuel F w) c ResourceProof.gU3SReq.requires := by
  rw [step_requires]
  have vv (s : String) := valN_var gDefs (rowFuel F w) c s (w s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs (rowFuel F w) c n
  have hp2 := pow2E_value gDefs (rowFuel F w) c (w "w3") (vv "w3")
  unfold stepReqE leS
  refine ⟨holds_le _ _ _ _ _ _ _ (lit 2) (vv "ell") h.ell2,
    holds_lt _ _ _ _ _ _ _ (lit 0) (vv "w3") h.w_pos,
    holds_le _ _ _ _ _ _ _ (lit 2) (vv "modulus") h.mod2,
    holds_le _ _ _ _ _ _ _ (lit 2) (vv "j") h.j2,
    holds_lt _ _ _ _ _ _ _ (vv "k") (vv "W3b") h.k_lt,
    holds_le _ _ _ _ _ _ _ (width_value _ c w hv) (vv "rOff") h.slot_above,
    holds_le _ _ _ _ _ _ _ (vv "dlogBase") (vv "helpBase") h.dlog_help0,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2))))
      (vv "addrBase") h.help_addr,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h.addr_pp,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h.pp_dim,
    holds_le _ _ _ _ _ _ _ (cb_width_value _ c w hv) (vv "recTop") h.band_top,
    holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (vv "rOff")) (vv "recTop")
      h.slot_top,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3)
        (evalF_add_nat _ _ _ _ _ _ _ (vv "j") (lit 1))) (vv "w3"))) (vv "resBase") h.dlog_res,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3)
        (evalF_add_nat _ _ _ _ _ _ _ (vv "k") (lit 1))) (vv "w3"))) (vv "helpBase") h.res_help,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h.pp_top,
    holds_le _ _ _ _ _ _ _ (vv "top") (vv "cb") h.top_cb,
    holds_le _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h.rec_dim,
    holds_le _ _ _ _ _ _ _ (vv "modulus") (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "ell")) hmod,
    (tabAddr_iff F c w tanf hv ht hmod (.var "tOff") (w "tOff") (fun f a ↦ valN_var _ _ _ _ _ (by
      simpa [Ctx.withVar, Ctx.lookupVar] using! hv "tOff"))).mpr htab, ?_⟩
  have hf : rowFuel F w = (F + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1)
      (2 ^ (2 * w "w3")) + 2) + 1 := by unfold rowFuel; omega
  rw [hf]
  exact (ventLaw_iff _ c w tanf tb hv ht hb (.var "tOff") (w "tOff")
    (fun f k b lo hi ↦ valN_var _ _ _ _ _ (by
      simpa [Ctx.withVar, Ctx.lookupVar] using! hv "tOff"))).mpr hvent

/-! ### The coherent `gUnloop3HalfA` `requires`, trip by trip -/

def tabNames : List String := ["lookupVal", "anfFold", "bitXor", "isSubmask", "bit"]

theorem tab_agree : DefAgreeOn gDefs l3Defs tabNames := by
  intro nm hnm
  simp only [tabNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem tab_closed : DefClosedOn gDefs tabNames := by
  intro nm hnm d hd
  simp only [tabNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;>
    (conv at hd => lhs; whnf) <;> cases hd <;> simp [SExpr.appsOf, tabNames]

theorem blockBody_calls :
    ∀ name ∈ SProp'.appsOf (blockBody false (.var "cb")), name ∈ tabNames := by
  simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
    HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
    HoareUnloop3HalfCells.slotAS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
    HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, HoareUnloop3HalfCells.pow2E]

theorem tripTables_calls : ∀ name ∈ SProp'.appsOf tripTables, name ∈ tabNames := by
  simp [SProp'.appsOf, tripTables, tabAddr, ventLaw, lkApp, modLe, tripTEA, tripTEB, pow2E,
    pow2L, SExpr.appsOf, HoareUnloop3HalfCells.jS, tabNames]

theorem allLt_iff_de (de : DefEnv) (F : Nat) (c : Ctx) (s : String) (bd : SExpr)
    (body : SProp') (n : Nat) (hn : SExpr.evalF de F c bd = (n : ℂ)) :
    SProp'.holds de F c (.allLt s bd body) ↔
      ∀ x < n, SProp'.holds de F (c.withVar s (x : ℂ)) body := by
  change (∀ x < toN (SExpr.evalF de F c bd), _) ↔ _
  rw [hn, toN_natCast]

/-- The half's value map at trip `k2` (its loop variable bound). -/
theorem trip_tOff_false (v : String → Nat) (k2 : Nat) :
    HoareUnloop3HalfLowering.trip v false k2 "tOff" =
      v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" - 1 - k2) *
        2 ^ (2 * v "w3") := rfl

/-- The facts the half's `requires` gives at each trip. -/
structure TripFacts (v : String → Nat) (tanf tb : Nat → Nat) (k2 : Nat) : Prop where
  req : StepReq (HoareUnloop3HalfLowering.trip v false k2)
  mod_le : v "modulus" ≤ 2 ^ v "ell"
  tabA : TabNum v tanf (HoareUnloop3HalfLowering.trip v false k2 "tOff")
  ventA : VentNum v tanf tb (HoareUnloop3HalfLowering.trip v false k2 "tOff")

theorem jS_value (de : DefEnv) (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : 2 ≤ v "W3a" - 1 - v "u2") :
    SExpr.evalF de f c HoareUnloop3HalfCells.jS = ((v "W3a" - 1 - v "u2" : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W3a"))
    (evalF_lit_any _ _ _ _) (by omega)) (valN_var _ _ _ _ _ (hv "u2")) (by omega)

/-- The coherent half's `requires`, read at every trip: the step's layout at the trip values and
the trip's first table pair (lookup and vent laws). -/
theorem half_facts (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : SProp'.holds l3Defs (rowFuel F v) c draftHA.requires) :
    0 < v "W3b" ∧ ∀ k2 < v "W3b", TripFacts v tanf tb k2 := by
  rw [ha_requires] at hr
  obtain ⟨h0, hblk, htab⟩ := hr
  have vW := valN_var l3Defs (rowFuel F v) c "W3b" (v "W3b") (hv "W3b")
  have hW : 0 < v "W3b" := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vW h0
  refine ⟨hW, fun k2 hk2 ↦ ?_⟩
  rw [allLt_iff_de _ _ _ _ _ _ _ vW] at hblk htab
  have hvk := k2_values c v hv k2
  have hblk' := (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed (rowFuel F v)
    _ blockBody_calls _).mpr (hblk k2 hk2)
  have htab' := (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed (rowFuel F v)
    _ tripTables_calls _).mpr (htab k2 hk2)
  have hreq := block_req (rowFuel F v) (c.withVar "k2" (k2 : ℂ)) (withK2 v k2) hvk false
    (.var "cb") (v "cb") (valN_var _ _ _ _ _ (by simpa [withK2] using! hvk "cb")) k2
    (by simpa [withK2] using! hk2) (by simp [withK2]) v rfl
    (fun s h1 h2 ↦ by simp [withK2]) hblk'
  have hj := hreq.j2
  have hjv : 2 ≤ v "W3a" - 1 - v "u2" := hj
  obtain ⟨hm, htA, hvA, -⟩ := htab'
  have hmod : v "modulus" ≤ 2 ^ v "ell" :=
    le_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (by simpa [withK2] using! hvk "modulus"))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [withK2] using! hvk "ell"))) hm
  -- the trip's first table base, at any context extending the trip's
  have hte (cc : Ctx) (hcc : ∀ s, s ∈ ["tOff", "W3a", "u2", "W3b", "k2", "w3"] →
      cc.lookupVar s = (withK2 v k2 s : ℂ)) (f : Nat) :
      SExpr.evalF gDefs f cc tripTEA =
        (HoareUnloop3HalfLowering.trip v false k2 "tOff" : ℂ) := by
    have e (s : String) (hs : s ∈ ["tOff", "W3a", "u2", "W3b", "k2", "w3"]) :=
      valN_var gDefs f cc s _ (hcc s hs)
    rw [trip_tOff_false]
    have hk : k2 < v "W3b" := hk2
    unfold tripTEA
    refine evalF_add_nat _ _ _ _ _ _ _ (by simpa [withK2] using! e "tOff" (by simp)) ?_
    refine evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) ?_) ?_
    · refine valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ ?_ (evalF_lit_any _ _ _ 1) ?_)
        (by simpa [withK2] using! e "k2" (by simp)) ?_
      · exact evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ (by simpa [withK2] using! e "W3a" (by simp))
            (evalF_lit_any _ _ _ _) (by omega)) (by simpa [withK2] using! e "u2" (by simp))
            (by omega)) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
              (by simpa [withK2] using! e "W3b" (by simp))))
          (by simpa [withK2] using! e "W3b" (by simp))
      · omega
      · omega
    · exact pow2E_value gDefs f cc (v "w3") (by simpa [withK2] using! e "w3" (by simp))
  refine ⟨hreq, hmod, ?_, ?_⟩
  · have hi := (tabAddr_iff F (c.withVar "k2" (k2 : ℂ)) (withK2 v k2) tanf hvk
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n) (by simpa [withK2] using! hmod)
      tripTEA _
      (fun f a ↦ hte _ (fun s hs ↦ by
        have := bind_values _ _ hvk "addr" a s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Symbolic.Env.update] using! this) f)).mp
      (by
        have hf : rowFuel F v = rowFuel F (withK2 v k2) := rfl
        rw [← hf]; exact htA)
    intro addr ha
    simpa [withK2] using! hi addr (by simpa [withK2] using! ha)
  · have hf : rowFuel F v = (F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
        (2 ^ (2 * v "w3")) + 2) + 1 := by unfold rowFuel; omega
    rw [hf] at hvA
    have hi := (ventLaw_iff _ (c.withVar "k2" (k2 : ℂ)) (withK2 v k2) tanf tb hvk
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n)
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb n) tripTEA _
      (fun f k b lo hi ↦ hte _ (fun s hs ↦ by
        have := bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values _ _ hvk "cube" k)
          "b" b) "mL" lo) "mH" hi s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Symbolic.Env.update] using! this) f)).mp
      hvA
    intro k hk b hb' lo hlo hi' hhi
    simpa [withK2, VentLaw] using! hi k hk b (by simpa [withK2] using! hb') lo
      (by simpa [withK2] using! hlo) hi' (by simpa [withK2] using! hhi)

#verify_clean tabAddr_iff
#verify_clean vent_atom_iff
#verify_clean ventLaw_iff
#verify_clean step_requires_of
#verify_clean tab_agree
#verify_clean tab_closed
#verify_clean blockBody_calls
#verify_clean tripTables_calls
#verify_clean half_facts

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
