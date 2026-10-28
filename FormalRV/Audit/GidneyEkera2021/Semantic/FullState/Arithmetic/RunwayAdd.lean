import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.CopyWindow

/-!
# Full-state row of `gRunwayAdd` from its `relocAdder` rows

This module parses the `gRunwayAdd` gadget of `GE2021.prog` and proves its row from `relocAdder` rows
only. Piece `k` adds the addend slot `[outBase + k*(pieceLen+1), +pieceLen)` of the shared lookup-output
area into its accumulator band through one `relocAdder` call; the row clears every slot's carry and ends
with the runway prefix holding every piece's sum (`rw_loop`). The size defines are pinned to the
canonical table's text, and the row is `rwa_parsedCall`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gRunwayAdd` from its `relocAdder` rows only

Piece `k` adds the addend slot `[outBase + k*(pieceLen+1), +pieceLen)` of the shared lookup-output
area into its accumulator band through one `relocAdder` call. The row clears every slot's carry
(`setRegS` at stride `pieceLen + 1`) and ends with the whole runway prefix holding every piece's
sum. The size defines are the canonical table's text. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geSlotWidthBody gePieceCountBody
  geCeilDivBody)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)
open GEWordContract

qparmspec_def newRWA from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gRunwayAdd"

/-! ### Size defines -/

theorem new_regWidth_lookup : newDefs.find? (fun p => p.1 == "regWidth") =
    some ("regWidth", { params := ["bits", "gSep", "pieceLen"], body := geSlotWidthBody }) := rfl

theorem new_outWidth_lookup : newDefs.find? (fun p => p.1 == "outWidth") =
    some ("outWidth", { params := ["bits", "gSep", "pieceLen"], body := geSlotWidthBody }) := rfl

theorem new_pieceCount_lookup : newDefs.find? (fun p => p.1 == "pieceCount") =
    some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }) := rfl

theorem new_ceilDiv_lookup : newDefs.find? (fun p => p.1 == "ceilDiv") =
    some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }) := rfl

/-! ### Runway words -/

/-- every addend slot's carry cleared -/
def rwClearN (P L ob z : Nat) : Nat := setRegSN z (ob + L) (L + 1) P 0

theorem rw_carry {P L ob k : Nat} (hk : k < P) (z : Nat) :
    setRegN (rwClearN P L ob z) (ob + k * (L + 1) + L) 1 0 = rwClearN P L ob z := by
  apply setRegN_eq_self
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getRegN, Nat.zero_mod, Nat.zero_testBit]
  by_cases hj : j < 1
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [show ob + k * (L + 1) + L + 0 = ob + L + (L + 1) * k by ring, rwClearN,
      setRegSN_at (Nat.succ_pos L) hk, Nat.zero_testBit]
    all_goals decide
  · simp [hj]

theorem rw_clean {P L rb ob k w : Nat} (hob : rb + P * L ≤ ob) (hk : k < P)
    (hw : rwClearN P L ob w = w) :
    rwClearN P L ob (rwStepO L rb ob k w) = rwStepO L rb ob k w := by
  have hkP : k * L + L ≤ P * L := by
    have := Nat.mul_le_mul_right L (show k + 1 ≤ P by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  unfold rwStepO addN
  unfold rwClearN at hw ⊢
  rw [setRegSN_setRegN_comm (Nat.succ_pos L) (fun i _ ↦ Or.inr (by omega)), hw]

theorem rwClear_lt {dim P L ob z : Nat} (hz : z < 2 ^ dim) (hfit : ob + P * (L + 1) ≤ dim) :
    rwClearN P L ob z < 2 ^ dim :=
  xorRegSN_lt (Nat.succ_pos L) hz (fun i hi ↦ by
    have e1 : (L + 1) * i + (L + 1) ≤ (L + 1) * P := by
      have := Nat.mul_le_mul_left (L + 1) (show i + 1 ≤ P by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have e2 : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
    omega)

/-- the piece loop over the `relocAdder` rows -/
theorem rw_loop {dim P L rb ob : Nat} (hL : 0 < L) (hob : rb + P * L ≤ ob)
    (hfit : ob + P * (L + 1) ≤ dim) (Cm : Nat → BaseCom dim)
    (hcells : ∀ k, k < P → PairAction (Cm k)
      (fun w ↦ setRegN w (ob + k * (L + 1) + L) 1 0)
      (fun w ↦ word dim (addN L (rb + k * L) (ob + k * (L + 1))
        (setRegN w (ob + k * (L + 1) + L) 1 0)))) :
    PairAction ((List.range P).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
      (fun z ↦ rwClearN P L ob z)
      (fun z ↦ word dim (rwSumNO P L rb ob (rwClearN P L ob z))) := by
  have hloop := PairAction.rangeOn Cm (rwStepO L rb ob) (rwClearN P L ob) P
    (fun k hk ↦ (((hcells k hk).precomp (rwClearN P L ob)
      (fun z hz ↦ rwClear_lt hz hfit)).congr_inp (inp' := rwClearN P L ob)
        (fun z _ ↦ by beta_reduce; rw [rw_carry hk])).congr
      (fun z _ ↦ by beta_reduce; rw [rw_carry hk]; rfl))
    (fun z hz ↦ rwClear_lt hz hfit)
    (fun z ↦ setRegSN_idem _ _ _ _ _ (Nat.succ_pos L))
    (fun k z hk hz ↦ by
      unfold rwStepO addN
      have e3 : k * L + L ≤ P * L := by
        have := Nat.mul_le_mul_right L (show k + 1 ≤ P by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      exact setRegN_lt hz (by omega))
    (fun k w hk hw ↦ rw_clean hob hk hw)
  exact hloop.congr (fun z _ ↦ by rw [rw_foldO hob _ P le_rfl]; rfl)

/-! ### The row -/

def rwClearParams : List String := ["bits", "gSep", "pieceLen", "outBase", "z"]

def rwClearBody : SExpr :=
  .app "setRegS" [.var "z", (SExpr.var "outBase").add (.var "pieceLen"),
    (SExpr.var "pieceLen").add (.lit 1), pieceCountE, .lit 0]

theorem new_setRegS_lookup : newDefs.find? (fun p => p.1 == "setRegS") =
    some ("setRegS", { params := ["z", "base", "stride", "n", "v"], body := setRegSBody }) := rfl

theorem new_rwClear_lookup : newDefs.find? (fun p => p.1 == "runwayClearWord") =
    some ("runwayClearWord", { params := rwClearParams, body := rwClearBody }) := rfl

theorem new_rwSum_lookup : newDefs.find? (fun p => p.1 == "runwaySumWord") =
    some ("runwaySumWord", { params := runwaySumOParams, body := runwaySumOBody }) := rfl

structure RwLk (c : Ctx) (bits gSep L rb ob : Nat) : Prop where
  bits : c.lookupVar "bits" = (bits : ℂ)
  gSep : c.lookupVar "gSep" = (gSep : ℂ)
  len : c.lookupVar "pieceLen" = (L : ℂ)
  run : c.lookupVar "runBase" = (rb : ℂ)
  out : c.lookupVar "outBase" = (ob : ℂ)

theorem RwLk.bind {c : Ctx} {bits gSep L rb ob : Nat} (h : RwLk c bits gSep L rb ob)
    (v : String) (hv : v ∉ ["bits", "gSep", "pieceLen", "runBase", "outBase"]) (x : ℂ) :
    RwLk (c.withVar v x) bits gSep L rb ob := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact ⟨lk_ne _ hv.1 h.bits, lk_ne _ hv.2.1 h.gSep, lk_ne _ hv.2.2.1 h.len,
    lk_ne _ hv.2.2.2.1 h.run, lk_ne _ hv.2.2.2.2 h.out⟩

theorem rwClearBody_value (F : Nat) (c' : Ctx) {bits gSep L ob z : Nat}
    (hb : c'.lookupVar "bits" = (bits : ℂ)) (hg : c'.lookupVar "gSep" = (gSep : ℂ))
    (hl : c'.lookupVar "pieceLen" = (L : ℂ)) (ho : c'.lookupVar "outBase" = (ob : ℂ))
    (hz : c'.lookupVar "z" = (z : ℂ)) (hpos : 0 < gSep) :
    SExpr.evalF newDefs (F + 4) c' rwClearBody =
      (rwClearN ((bits + gSep - 1) / gSep) L ob z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have pc := pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 1) c' _ _
    bits gSep (v _ _ hb _) (v _ _ hg _) hpos
  exact setRegS_value newDefs new_bit_lookup new_xorRegS_lookup new_getRegS_lookup
    new_setRegS_lookup F c' _ _ _ _ _ z _ (L + 1) _ 0 (v _ _ hz _)
    (evalF_add_nat _ _ _ _ _ _ _ (v _ _ ho _) (v _ _ hl _))
    (evalF_add_nat _ _ _ _ _ _ _ (v _ _ hl _) (evalF_lit_any _ _ _ _)) pc (evalF_lit_any _ _ _ _)

def rwP : SExpr :=
  .app "runwayClearWord" [.var "bits", .var "gSep", .var "pieceLen", .var "outBase", .var "z"]

def rwQ : SExpr :=
  .app "runwaySumWord" [.var "bits", .var "gSep", .var "pieceLen", .var "runBase",
    .var "outBase", rwP]

theorem rwa_binders : newRWA.binders = [("α", none)] := rfl
theorem rwa_assumes : newRWA.assumes = some { ket := fullKet rwP } := rfl
theorem rwa_ensures : newRWA.ensures = some { ket := fullKet rwQ } := rfl

theorem rwP_value (F : Nat) (cc : Ctx) {bits gSep L rb ob z : Nat}
    (h : RwLk cc bits gSep L rb ob) (hz : cc.lookupVar "z" = (z : ℂ)) (hpos : 0 < gSep) :
    SExpr.evalF newDefs (F + 5) cc rwP = (rwClearN ((bits + gSep - 1) / gSep) L ob z : ℂ) := by
  rw [rwP, evalF_app_any newDefs (F + 4) _ "runwayClearWord" "runwayClearWord" _ _
    new_rwClear_lookup]
  refine rwClearBody_value _ _ ?_ ?_ ?_ ?_ ?_ hpos
  · simp [Ctx.lookupVar, rwClearParams, valN_var _ _ _ _ _ h.bits]
  · simp [Ctx.lookupVar, rwClearParams, valN_var _ _ _ _ _ h.gSep]
  · simp [Ctx.lookupVar, rwClearParams, valN_var _ _ _ _ _ h.len]
  · simp [Ctx.lookupVar, rwClearParams, valN_var _ _ _ _ _ h.out]
  · simp [Ctx.lookupVar, rwClearParams, valN_var _ _ _ _ _ hz]

theorem rwQ_value (F : Nat) (cc : Ctx) {bits gSep L rb ob z : Nat}
    (h : RwLk cc bits gSep L rb ob) (hz : cc.lookupVar "z" = (z : ℂ)) (hpos : 0 < gSep) :
    SExpr.evalF newDefs (F + 10) cc rwQ =
      (rwSumNO ((bits + gSep - 1) / gSep) L rb ob
        (rwClearN ((bits + gSep - 1) / gSep) L ob z) : ℂ) :=
  runwaySumO_value newDefs new_rwSum_lookup new_setReg_lookup new_getReg_lookup
    new_pieceCount_lookup new_ceilDiv_lookup (F + 5) cc _ _ _ _ _ _ bits gSep L rb ob _
    (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.len)
    (valN_var _ _ _ _ _ h.run) (valN_var _ _ _ _ _ h.out) (rwP_value (F + 4) cc h hz hpos) hpos

abbrev rwaBinds (dim bits gSep L rb ob : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("gSep", gSep), ("pieceLen", L), ("runBase", rb),
    ("outBase", ob)]

theorem rwLk_of (c : Ctx) {dim bits gSep L rb ob : Nat}
    (hc : Binds c (rwaBinds dim bits gSep L rb ob)) : RwLk c bits gSep L rb ob :=
  ⟨hc.get "bits" bits, hc.get "gSep" gSep, hc.get "pieceLen" L, hc.get "runBase" rb,
    hc.get "outBase" ob⟩

structure RwaGeom (dim bits gSep L rb ob : Nat) : Prop where
  hg : 0 < gSep
  hb : 0 < bits
  hL : 0 < L
  hob : rb + (bits + gSep - 1) / gSep * L ≤ ob
  hfit : ob + (bits + gSep - 1) / gSep * (L + 1) ≤ dim

theorem rwa_geom (F : Nat) (c : Ctx) {dim bits gSep L rb ob : Nat}
    (hc : Binds c (rwaBinds dim bits gSep L rb ob))
    (hr : SProp'.holds newDefs (F + 3) c newRWA.requires) : RwaGeom dim bits gSep L rb ob := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have h := rwLk_of c hc
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.gSep) h1
  exact ⟨hg, lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.bits) h2,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.len) h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.run)
      (evalF_mul_nat _ _ _ _ _ _ _
        (pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 1) c _ _
          bits gSep (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) hg)
        (valN_var _ _ _ _ _ h.len))) (valN_var _ _ _ _ _ h.out) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.out)
      (slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup F c _ _ _ bits gSep L (valN_var _ _ _ _ _ h.bits)
        (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.len) hg))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) h5⟩

theorem rwa_req (F : Nat) (c : Ctx) {dim bits gSep L rb ob : Nat}
    (hc : Binds c (rwaBinds dim bits gSep L rb ob)) (G : RwaGeom dim bits gSep L rb ob) :
    SProp'.holds newDefs (F + 3) c newRWA.requires := by
  have h := rwLk_of c hc
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.gSep) G.hg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.bits) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.len) G.hL,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.run)
      (evalF_mul_nat _ _ _ _ _ _ _
        (pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 1) c _ _
          bits gSep (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) G.hg)
        (valN_var _ _ _ _ _ h.len))) (valN_var _ _ _ _ _ h.out) G.hob,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.out)
      (slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup F c _ _ _ bits gSep L (valN_var _ _ _ _ _ h.bits)
        (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.len) G.hg))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.hfit⟩

/-- **`gRunwayAdd` FROM ITS `relocAdder` ROWS.** -/
theorem rwa_parsedCall (F dim bits gSep L rb ob : Nat) (c : Ctx)
    (hc : Binds c (rwaBinds dim bits gSep L rb ob)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 11) env
        (Circ.call "gRunwayAdd"
          [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit rb, GExpr.lit ob]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newRWA newDefs (F + 10) c dim C := by
  have hcall := fun k ↦ adder_parsedCall F dim L (rb + k * L) (ob + k * (L + 1)) _
    (chainCtx_bind c dim L (rb + k * L) (ob + k * (L + 1))) aenv (("p", k) :: env) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range ((bits + gSep - 1) / gSep)).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip,
    ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 11) env
        (Circ.call "gRunwayAdd"
          [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit rb, GExpr.lit ob]
          MapExpr.idM) =
        unrollAsc (fun s ↦ elabAt geGadgets aenv (F + 9) (("p", 0 + s) :: env)
          (Circ.call "relocAdder"
            [GExpr.lit L,
             GExpr.add (GExpr.lit rb) (GExpr.mul (GExpr.var "p") (GExpr.lit L)),
             GExpr.add (GExpr.lit ob)
               (GExpr.mul (GExpr.var "p") (GExpr.add (GExpr.lit L) (GExpr.lit 1)))]
            MapExpr.idM)) ((bits + gSep - 1) / gSep - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro s
    have hb : elabAt geGadgets aenv (F + 9) (("p", 0 + s) :: env)
        (Circ.call "relocAdder"
          [GExpr.lit L,
           GExpr.add (GExpr.lit rb) (GExpr.mul (GExpr.var "p") (GExpr.lit L)),
           GExpr.add (GExpr.lit ob)
             (GExpr.mul (GExpr.var "p") (GExpr.add (GExpr.lit L) (GExpr.lit 1)))]
          MapExpr.idM) =
        elabAt geGadgets aenv (F + 9) (("p", 0 + s) :: env)
          (Circ.call "relocAdder"
            [GExpr.lit L, GExpr.lit (rb + (0 + s) * L), GExpr.lit (ob + (0 + s) * (L + 1))]
            MapExpr.idM) :=
      rfl
    rw [hb]
    simp only [Nat.zero_add]
    exact hlow s
  · apply block_of_pairActionR newRWA newDefs (F + 10) dim c _ rwP _
      (fun z ↦ rwClearN ((bits + gSep - 1) / gSep) L ob z)
      (fun z ↦ word dim (rwSumNO ((bits + gSep - 1) / gSep) L rb ob
        (rwClearN ((bits + gSep - 1) / gSep) L ob z)))
      rwa_binders rwa_assumes rwa_ensures (hc.get "dim" dim)
      (fun g hr z ↦ by
        have G := rwa_geom (F + 7) _ (hc.amp g) hr
        have h := hc.word (by simp) g z
        exact rwP_value (F + 5) _ (rwLk_of _ h) (wordVar c g z) G.hg)
      (fun g hr ↦ by
        have G := rwa_geom (F + 7) _ (hc.amp g) hr
        exact fullKet_out1 newDefs (F + 10) dim c rwQ _ (hc.get "dim" dim) g (fun z ↦
          rwQ_value F _ (rwLk_of _ (hc.word (by simp) g z)) (wordVar c g z) G.hg))
      (fun g _ ↦ fullKet_wires newDefs (F + 10) dim _ rwQ (hc.get "dim" dim))
    intro g hreq
    have G := rwa_geom (F + 7) _ (hc.amp g) hreq
    have hob := G.hob
    have hfit := G.hfit
    refine rw_loop G.hL hob hfit Cm (fun k hk ↦ ?_)
    have e1 : (L + 1) * k + (L + 1) ≤ (L + 1) * ((bits + gSep - 1) / gSep) := by
      have := Nat.mul_le_mul_left (L + 1) (show k + 1 ≤ (bits + gSep - 1) / gSep by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have e2 : (bits + gSep - 1) / gSep * (L + 1) = (L + 1) * ((bits + gSep - 1) / gSep) :=
      Nat.mul_comm _ _
    have e3 : k * L + L ≤ (bits + gSep - 1) / gSep * L := by
      have := Nat.mul_le_mul_right L (show k + 1 ≤ (bits + gSep - 1) / gSep by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have e4 : k * (L + 1) = (L + 1) * k := Nat.mul_comm _ _
    exact adder_rowAction F dim L (rb + k * L) (ob + k * (L + 1))
      _ (chainCtx_bind c dim L _ _) ⟨G.hL, by omega, by omega⟩ (Cm k) (hrow k)

#verify_clean rwa_parsedCall

end GEFullStatePilot
