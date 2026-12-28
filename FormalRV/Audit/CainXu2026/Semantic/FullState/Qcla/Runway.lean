import FormalRV.Audit.CainXu2026.Semantic.FullState.Qcla.InPlace

/-!
# Cain–Xu `qclaRunwayAddC` from the `qclaPieceAddC` row

This module proves the full-state row of `qclaRunwayAddC` from the `qclaPieceAddC` row. It evaluates
the runway defines (`new_runwaySum_lookup`, `new_pieceCount_lookup`, ...), defines the row's words
(`runInE`, `runOutE`), places piece `k` inside the runway (`cell_bounds`, `setRegN_zero_in`) and
proves `runway_parsedCall`. It then gives the row's pair action read from the row alone
(`runway_rowAction`, with `run_req`) and the call as a parent writes it (`runway_parsedCallId`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `qclaRunwayAddC`, from the `qclaPieceAddC` row

    for 0 ≤ p < P:  qclaPieceAddC(L, lg, runBase + p*L, runBase + P*L + p*(L+1),
                                  ancBase + p*(2*L + 1))

with `P = pieceCount(bits, gSep)`.  Every piece row is read on the word whose whole ancilla
region is clear; its `addWord` is the shared `rwStep`, and the shared `rw_fold` turns the
`P` steps into `runwaySumWord` — the output word GE2021's `gRunwayAdd` states too. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (gePieceCountBody geCeilDivBody geRegWidthBody)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sRunway from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaRunwayAddC"

theorem new_runwaySum_lookup : cxNewDefs.find? (fun p => p.1 == "runwaySumWord")
    = some ("runwaySumWord", { params := runwaySumParams, body := runwaySumBody }) := rfl
theorem new_pieceCount_lookup : cxNewDefs.find? (fun p => p.1 == "pieceCount")
    = some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }) := rfl
theorem new_ceilDiv_lookup : cxNewDefs.find? (fun p => p.1 == "ceilDiv")
    = some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }) := rfl
theorem new_regWidth_lookup : cxNewDefs.find? (fun p => p.1 == "regWidth")
    = some ("regWidth", { params := ["bits", "gSep", "pieceLen"], body := geRegWidthBody }) := rfl

/-- the piece row's action — its only use -/
theorem piece_rowAction {F dim n lg accBase addBase qanc : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : PieceLk cc dim n lg accBase addBase qanc) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n)
    (hhi : n < 2 * 2 ^ lg) (hs1 : accBase + n ≤ addBase) (hs2 : addBase + n + 1 ≤ qanc)
    (hs3 : qanc + 2 * n + 1 ≤ dim) (hrow : Block sPiece cxNewDefs (F + 3) cc dim C) :
    PairAction C (fun z ↦ setRegN z qanc (2 * n + 1) 0)
      (fun z ↦ word dim (addN n accBase addBase (setRegN z qanc (2 * n + 1) 0))) := by
  refine pairAction_of_block sPiece cxNewDefs (F + 3) dim cc C pieceInE pieceOutE _ _ rfl rfl rfl
    h.dim (fun a z ↦ fuel_cast
    (pieceInE_value (F + 2) (h.word a z) z (lookupVar_withVar_shadows _ _ _)) rfl)
    (fun a z ↦ pieceOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)) (fun a ↦ ?_) hrow
  have ha := h.amp a
  have vn := valN_var cxNewDefs (F + 3) (ampCtx cc a) "n" n ha.n
  have vp := valN_pow cxNewDefs (F + 3) (ampCtx cc a) _ _ 2 lg (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ ha.lg)
  exact ⟨holds_lt _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) vn h2n, holds_le _ _ _ _ _ _ n vp vn hlo,
    holds_lt _ _ _ _ _ n _ vn (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) hhi,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha.acc) vn)
      (valN_var _ _ _ _ _ ha.add) hs1,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ ha.add) vn) (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ ha.anc) hs2,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ ha.anc) (evalF_mul_nat _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) vn))
      (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ ha.dim) hs3⟩

/-! ### The row's words -/

structure RunLk (c : Ctx) (dim bits gSep L lg runBase ancBase : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  bits : c.lookupVar "bits" = (bits : ℂ)
  gSep : c.lookupVar "gSep" = (gSep : ℂ)
  len : c.lookupVar "pieceLen" = (L : ℂ)
  lg : c.lookupVar "lg" = (lg : ℂ)
  run : c.lookupVar "runBase" = (runBase : ℂ)
  anc : c.lookupVar "ancBase" = (ancBase : ℂ)

theorem RunLk.amp {c : Ctx} {dim bits gSep L lg runBase ancBase : Nat}
    (h : RunLk c dim bits gSep L lg runBase ancBase) (a : Nat → ℂ) :
    RunLk (ampCtx c a) dim bits gSep L lg runBase ancBase :=
  ⟨lk_amp a h.dim, lk_amp a h.bits, lk_amp a h.gSep, lk_amp a h.len, lk_amp a h.lg,
    lk_amp a h.run, lk_amp a h.anc⟩

theorem RunLk.word {c : Ctx} {dim bits gSep L lg runBase ancBase : Nat}
    (h : RunLk c dim bits gSep L lg runBase ancBase) (a : Nat → ℂ) (z : Nat) :
    RunLk ((ampCtx c a).withVar "z" (z : ℂ)) dim bits gSep L lg runBase ancBase :=
  ⟨lk_ne _ (by decide) (lk_amp a h.dim), lk_ne _ (by decide) (lk_amp a h.bits),
    lk_ne _ (by decide) (lk_amp a h.gSep), lk_ne _ (by decide) (lk_amp a h.len),
    lk_ne _ (by decide) (lk_amp a h.lg), lk_ne _ (by decide) (lk_amp a h.run),
    lk_ne _ (by decide) (lk_amp a h.anc)⟩

def rwRegWE : SExpr := .app "regWidth" [V "bits", V "gSep", V "pieceLen"]
def runInE : SExpr := .app "setReg" [V "z", V "ancBase", rwRegWE, L 0]
def runOutE : SExpr :=
  .app "runwaySumWord" [V "bits", V "gSep", V "pieceLen", V "runBase", runInE]

theorem regW_val (F : Nat) {c : Ctx} {dim bits gSep L lg runBase ancBase : Nat}
    (h : RunLk c dim bits gSep L lg runBase ancBase) (hg : 0 < gSep) :
    SExpr.evalF cxNewDefs (F + 3) c rwRegWE
      = (((bits + gSep - 1) / gSep * (2 * L + 1) : Nat) : ℂ) :=
  regWidth_value cxNewDefs new_regWidth_lookup new_pieceCount_lookup new_ceilDiv_lookup F c _ _ _
    bits gSep L (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep)
    (valN_var _ _ _ _ _ h.len) hg

theorem runInE_value (F : Nat) {c : Ctx} {dim bits gSep L lg runBase ancBase : Nat}
    (h : RunLk c dim bits gSep L lg runBase ancBase) (hg : 0 < gSep) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 4) c runInE
      = (setRegN z ancBase ((bits + gSep - 1) / gSep * (2 * L + 1)) 0 : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + 3) c _ _ _ _ z ancBase _ 0
    (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.anc) (regW_val F h hg) (evalF_lit_any _ _ _ _)

theorem runOutE_value (F : Nat) {c : Ctx} {dim bits gSep L lg runBase ancBase : Nat}
    (h : RunLk c dim bits gSep L lg runBase ancBase) (hg : 0 < gSep) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 5) c runOutE
      = (rwSumN ((bits + gSep - 1) / gSep) L runBase
          (setRegN z ancBase ((bits + gSep - 1) / gSep * (2 * L + 1)) 0) : ℂ) :=
  runwaySum_value cxNewDefs new_runwaySum_lookup new_setReg_lookup new_getReg_lookup
    new_pieceCount_lookup new_ceilDiv_lookup F c _ _ _ _ _ bits gSep L runBase _
    (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.len)
    (valN_var _ _ _ _ _ h.run) (runInE_value F h hg z hz) hg

theorem runReq {fu : Nat} {c : Ctx} {dim bits gSep L lg runBase ancBase : Nat}
    (h : RunLk c dim bits gSep L lg runBase ancBase)
    (hr : SProp'.holds cxNewDefs (fu + 3) c sRunway.requires) :
    0 < gSep ∧ 2 < L ∧ 2 ^ lg ≤ L ∧ L < 2 * 2 ^ lg
      ∧ runBase + (bits + gSep - 1) / gSep * (2 * L + 1) ≤ ancBase
      ∧ ancBase + (bits + gSep - 1) / gSep * (2 * L + 1) ≤ dim := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := hr
  have hg : 0 < gSep := lt_of_holds _ _ _ _ _ 0 gSep (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ h.gSep) h2
  have vL := valN_var cxNewDefs (fu + 3) c "pieceLen" L h.len
  have vp := valN_pow cxNewDefs (fu + 3) c _ _ 2 lg (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ h.lg)
  exact ⟨hg, lt_of_holds _ _ _ _ _ 2 L (evalF_lit_any _ _ _ _) vL h3,
    le_of_holds _ _ _ _ _ _ L vp vL h4,
    lt_of_holds _ _ _ _ _ L _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.run)
      (regW_val fu h hg)) (valN_var _ _ _ _ _ h.anc) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.anc)
      (regW_val fu h hg)) (valN_var _ _ _ _ _ h.dim) h7⟩

/-! ### Piece `k` inside the runway -/

/-- the bounds piece `k` needs, from the runway's -/
theorem cell_bounds {P L runBase ancBase dim k : Nat} (hk : k < P)
    (hr : runBase + P * (2 * L + 1) ≤ ancBase) (hd : ancBase + P * (2 * L + 1) ≤ dim) :
    runBase + k * L + L ≤ runBase + P * L + k * (L + 1)
      ∧ runBase + P * L + k * (L + 1) + L + 1 ≤ ancBase + k * (2 * L + 1)
      ∧ ancBase + k * (2 * L + 1) + (2 * L + 1) ≤ ancBase + P * (2 * L + 1)
      ∧ runBase + k * L + L ≤ ancBase := by
  have e1 : P * (2 * L + 1) = 2 * (P * L) + P := by ring
  have e2 : k * (2 * L + 1) = 2 * (k * L) + k := by ring
  have e3 : k * (L + 1) = k * L + k := by ring
  have e4 : k * L + L ≤ P * L := by
    have := Nat.mul_le_mul_right L (show k + 1 ≤ P by omega)
    rw [Nat.succ_mul] at this
    exact this
  omega

/-- clearing a band inside a cleared region changes nothing -/
theorem setRegN_zero_in {z a W b w : Nat} (hin : a ≤ b ∧ b + w ≤ a + W) :
    setRegN (setRegN z a W 0) b w 0 = setRegN z a W 0 := by
  apply Nat.eq_of_testBit_eq; intro q
  simp only [testBit_setRegN]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

/-! ### The row -/

def callRunway (bits gSep L lg runBase ancBase : Nat) : Circ := Circ.call "qclaRunwayAddC"
  [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit runBase,
    GExpr.lit ancBase] (MapExpr.gen (GExpr.var "#i"))

/-- **`qclaRunwayAddC` from the `qclaPieceAddC` row.** -/
theorem runway_parsedCall (F G dim bits gSep L lg runBase ancBase : Nat) (c : Ctx)
    (h : RunLk c dim bits gSep L lg runBase ancBase) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 25) env (callRunway bits gSep L lg runBase ancBase)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sRunway cxNewDefs (F + 5) c dim C := by
  set P := (bits + gSep - 1) / gSep with hP
  let fa := fun k ↦ runBase + (0 + k) * L
  let fb := fun k ↦ runBase + P * L + (0 + k) * (L + 1)
  let fz := fun k ↦ ancBase + (0 + k) * (2 * L + 1)
  let pc := fun k ↦ bandCtx c [("dim", dim), ("n", L), ("lg", lg), ("accBase", fa k),
    ("addBase", fb k), ("qanc", fz k)]
  have hpc : ∀ k, PieceLk (pc k) dim L lg (fa k) (fb k) (fz k) := fun k ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [pc, bandCtx, bindCtx, Ctx.lookupVar]
  let penv := fun k ↦ ("p", 0 + k) :: ("bits", bits) :: ("gSep", gSep) :: ("pieceLen", L)
    :: ("lg", lg) :: ("runBase", runBase) :: ("ancBase", ancBase) :: env
  have hcall := fun k ↦ piece_parsedCall F G dim L lg (fa k) (fb k) (fz k) (pc k) (hpc k)
    (penv k) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range P).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 25) env (callRunway bits gSep L lg runBase ancBase)
        = unrollAsc (fun k ↦ elabAt cxGadgets [] (G + 23) (penv k)
            (callPiece L lg (fa k) (fb k) (fz k))) (P - 0) := rfl
    rw [hel, Nat.sub_zero]
    exact toBaseCom_unrollAsc [] dim venv 0 _ Cm hlow P
  · let p := fun z ↦ setRegN z ancBase (P * (2 * L + 1)) 0
    refine block_of_pairActionR sRunway cxNewDefs (F + 5) dim c _ runInE _ p
      (fun z ↦ word dim (rwSumN P L runBase (p z))) rfl rfl rfl h.dim ?_ ?_ ?_ ?_
    · intro a hr z
      exact fuel_cast (runInE_value (F + 1) (h.word a z) (runReq (fu := F + 2) (h.amp a) hr).1 z
        (lookupVar_withVar_shadows _ _ _)) rfl
    · intro a hr
      exact fullKet_out1 cxNewDefs (F + 5) dim c runOutE _ h.dim a
        (fun z ↦ runOutE_value F (h.word a z) (runReq (fu := F + 2) (h.amp a) hr).1 z
          (lookupVar_withVar_shadows _ _ _))
    · intro a _
      exact fullKet_wires cxNewDefs (F + 5) dim _ runOutE h.dim
    · intro a hr
      obtain ⟨_, h2L, hlo, hhi, hrb, hdim⟩ := runReq (fu := F + 2) (h.amp a) hr
      rw [← hP] at hrb hdim
      have hp : ∀ z, z < 2 ^ dim → p z < 2 ^ dim := fun z hz ↦ setRegN_lt hz hdim
      have hcell : ∀ k, k < P →
          PairAction (Cm k) p (fun z ↦ word dim (rwStep P L runBase k (p z))) := by
        intro k hk
        obtain ⟨b1, b2, b3, _⟩ := cell_bounds hk hrb hdim
        have hin : ∀ z, setRegN (p z) (fz k) (2 * L + 1) 0 = p z := fun z ↦
          setRegN_zero_in (z := z) (a := ancBase) (W := P * (2 * L + 1))
            (show ancBase ≤ ancBase + (0 + k) * (2 * L + 1)
              ∧ ancBase + (0 + k) * (2 * L + 1) + (2 * L + 1) ≤ ancBase + P * (2 * L + 1) by
              simp only [Nat.zero_add]; omega)
        have a1 := PairAction.precomp (piece_rowAction (hpc k) h2L hlo hhi
          (show runBase + (0 + k) * L + L ≤ runBase + P * L + (0 + k) * (L + 1) by
            simp only [Nat.zero_add]; omega)
          (show runBase + P * L + (0 + k) * (L + 1) + L + 1 ≤ ancBase + (0 + k) * (2 * L + 1) by
            simp only [Nat.zero_add]; omega)
          (show ancBase + (0 + k) * (2 * L + 1) + 2 * L + 1 ≤ dim by
            simp only [Nat.zero_add]; omega) (hrow k)) p hp
        refine PairAction.congr (PairAction.congr_inp a1 (fun z _ ↦ hin z)) (fun z _ ↦ ?_)
        show word dim (addN L (fa k) (fb k) (setRegN (p z) (fz k) (2 * L + 1) 0)) = _
        rw [hin z]
        show word dim (addN L (runBase + (0 + k) * L) (runBase + P * L + (0 + k) * (L + 1)) (p z))
          = word dim (addN L (runBase + k * L) (runBase + P * L + k * (L + 1)) (p z))
        simp only [Nat.zero_add]
      have a2 := PairAction.rangeOn Cm (rwStep P L runBase) p P hcell hp
        (fun z ↦ setRegN_setRegN_same _ _ _ _ _)
        (fun k z hk hz ↦ by
          obtain ⟨_, _, _, b4⟩ := cell_bounds hk hrb hdim
          unfold rwStep addN
          exact setRegN_lt hz (by omega))
        (fun k z hk hz ↦ by
          obtain ⟨_, _, _, b4⟩ := cell_bounds hk hrb hdim
          have hz' : setRegN z ancBase (P * (2 * L + 1)) 0 = z := hz
          show setRegN (rwStep P L runBase k z) ancBase (P * (2 * L + 1)) 0 = rwStep P L runBase k z
          unfold rwStep addN
          rw [setRegN_comm (b := runBase + k * L) (n := L) (b' := ancBase)
            (n' := P * (2 * L + 1)) (Or.inl b4), hz'])
      refine PairAction.congr a2 (fun z _ ↦ ?_)
      rw [rw_fold (P := P) (L := L) (rb := runBase) (p z) P le_rfl]
      rfl

#verify_clean runway_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## `qclaRunwayAddC`: the row's action, and the call as a parent writes it

A parent calls the runway with `@ id()` under its own lookup tables. That call lowers to the
same command as `runway_parsedCall`'s, so the same row describes it. Callers read the runway
only through `runway_rowAction`. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the requires, from the layout -/
theorem run_req {fu : Nat} {c : Ctx} {dim bits gSep L lg runBase ancBase : Nat}
    (h : RunLk c dim bits gSep L lg runBase ancBase) (hb : 0 < bits) (hg : 0 < gSep)
    (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hrb : runBase + (bits + gSep - 1) / gSep * (2 * L + 1) ≤ ancBase)
    (hdim : ancBase + (bits + gSep - 1) / gSep * (2 * L + 1) ≤ dim) :
    SProp'.holds cxNewDefs (fu + 3) c sRunway.requires := by
  have vL := valN_var cxNewDefs (fu + 3) c "pieceLen" L h.len
  have vp := valN_pow cxNewDefs (fu + 3) c _ _ 2 lg (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ h.lg)
  exact ⟨holds_lt _ _ _ _ _ 0 bits (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.bits) hb,
    holds_lt _ _ _ _ _ 0 gSep (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.gSep) hg,
    holds_lt _ _ _ _ _ 2 L (evalF_lit_any _ _ _ _) vL h2L,
    holds_le _ _ _ _ _ _ L vp vL hlo,
    holds_lt _ _ _ _ _ L _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) hhi,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.run)
      (regW_val fu h hg)) (valN_var _ _ _ _ _ h.anc) hrb,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.anc)
      (regW_val fu h hg)) (valN_var _ _ _ _ _ h.dim) hdim⟩

/-- the runway row's pair action, read from the row alone -/
theorem runway_rowAction (F dim bits gSep L lg runBase ancBase : Nat) (c : Ctx)
    (h : RunLk c dim bits gSep L lg runBase ancBase) (hb : 0 < bits) (hg : 0 < gSep)
    (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hrb : runBase + (bits + gSep - 1) / gSep * (2 * L + 1) ≤ ancBase)
    (hdim : ancBase + (bits + gSep - 1) / gSep * (2 * L + 1) ≤ dim)
    (C : BaseCom dim) (hrow : Block sRunway cxNewDefs (F + 5) c dim C) :
    PairAction C (fun z ↦ setRegN z ancBase ((bits + gSep - 1) / gSep * (2 * L + 1)) 0)
      (fun z ↦ word dim (rwSumN ((bits + gSep - 1) / gSep) L runBase
        (setRegN z ancBase ((bits + gSep - 1) / gSep * (2 * L + 1)) 0))) :=
  pairAction_of_blockR sRunway cxNewDefs (F + 5) dim c C runInE _ _ _ rfl rfl rfl h.dim
    (fun a _ z ↦ fuel_cast (runInE_value (F + 1) (h.word a z) hg z
    (lookupVar_withVar_shadows _ _ _)) rfl)
    (fun a _ ↦ fullKet_out1 cxNewDefs (F + 5) dim c runOutE _ h.dim a
      (fun z ↦ runOutE_value F (h.word a z) hg z (lookupVar_withVar_shadows _ _ _)))
    (fun _a _ ↦ fullKet_wires cxNewDefs (F + 5) dim _ runOutE h.dim)
    (fun a ↦ run_req (fu := F + 2) (h.amp a) hb hg h2L hlo hhi hrb hdim) hrow

/-- **the runway call as a parent writes it**, with the same row -/
theorem runway_parsedCallId (F G dim bits gSep L lg runBase ancBase : Nat) (c : Ctx)
    (h : RunLk c dim bits gSep L lg runBase ancBase) (aenv : ArrEnv) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 25) env
        (FormalRV.Audit.CainXu2026.HoareRunwayLowering.call bits gSep L lg runBase
          ancBase)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sRunway cxNewDefs (F + 5) c dim C := by
  obtain ⟨C, hl, hB⟩ := runway_parsedCall F G dim bits gSep L lg runBase ancBase c h env venv
  refine ⟨C, ?_, hB⟩
  rw [FormalRV.Audit.CainXu2026.HoareRunwayLowering.parsed_runway aenv dim bits gSep L lg
    runBase ancBase G env venv]
  exact (FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_lower dim bits gSep L lg
    runBase ancBase G env venv).symm.trans hl

#verify_clean run_req
#verify_clean runway_rowAction
#verify_clean runway_parsedCallId

end FormalRV.Audit.CainXu2026.CxFullLeaves
