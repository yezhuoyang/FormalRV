import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3RoundLowering

/-! # `gUnloop3Round`: THE CELLS

`HalfA ⨾ ventCorrectAt ⨾ accYSwapG ⨾ HalfB`.  The two halves are their parsed ROWS
(`HoareUnloop3HalfCells.half_cells_of_req`, the trip facts read from this row's own two
`∀ k2 < W3b` blocks by `block_req`); the vent and the swap touch only wires this row leaves
unnamed (the helper's accumulator rail, the residue rail), so they are frames: the swap by
`ComAvoids` of its three cascades (§3), the vent by the basis-measurement frame (§2 — a
computational-basis measurement of ANY wire and a diagonal gate on an unnamed wire preserve
every cell support, so the vent's record address need not be located).

★ SOURCE (2026-09-14): this row's `requires` carries `resBase + 3*(ell+2) ≤ helpBase` (the
residue rail the swap moves lies below the helper) and `cb + 2*W3b*S ≤ recBase` (every trip's
fixup slot lies above the round's record band); both are `gUnloop3`'s own conjuncts.

RETIRED 2026-09-29: the basis row this file proved, and its `requires` readers, went with the
old spec (the approved coherent loop-3 pair). The coherent row is
`Loops/Unloop3/Coherent/HoareUnloop3RoundRow`; it reads its geometry through `geometry_of_pieces`
and the frames kept here. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3RoundCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_nil cellsProj_cons)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gGadgets)
open HoareUnloop3RoundLowering
open HoareUnloop3HalfLowering (trip trip_cb trip_rOff_false trip_rOff_true)
open HoareUnloop3HalfCells (StepReq block_req withK2 k2_values withK2_ne blockBody cbK
  bandWidth_trip width_at rec_cells)
open HoareUnloop3StepCells (bandWidth Layout addrC ppZ carryZ flagC widthE geo mem_zeroBand_add
  fit_of_zeroBand addrC_fit ppZ_fit carryZ_fit flagC_fit addrBand ppBand carryBand flagBand
  rowOutput withAddr addr_values)
open HoareTailRow (triple_lists fit_app satCells_append_iff triple_of_blockAt mem_wordCells)
open HoareLoop1CopyCells (wordCells)
open Matrix

qparmspec_def gU3RReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3Round"

/-! ## §1 THE BASIS-MEASUREMENT FRAME

A computational-basis projector on any wire commutes with the projector onto any list of cells,
so a `Com.meas` whose branches preserve a cell support preserves it too — whatever wire it
measures, named or not, in range or not. -/

theorem proj_comm (dim n q : Nat) (b b' : Bool) :
    BaseUCom.proj n dim b * BaseUCom.proj q dim b' =
      BaseUCom.proj q dim b' * BaseUCom.proj n dim b := by
  by_cases hnq : n = q
  · subst hnq
    unfold BaseUCom.proj
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    cases b <;> cases b' <;> simp only [BaseUCom.bool_to_matrix_false,
      BaseUCom.bool_to_matrix_true, proj0_mul_proj1, proj1_mul_proj0]
  · exact PadComm.proj (w := q) hnq b (BaseUCom.bool_to_matrix b')

theorem cellsProj_comm_proj (dim : Nat) (L : List (Nat × Bool)) (n : Nat) (b : Bool) :
    cellsProj dim L * BaseUCom.proj n dim b = BaseUCom.proj n dim b * cellsProj dim L := by
  induction L with
  | nil => rw [cellsProj_nil, Matrix.one_mul, Matrix.mul_one]
  | cons p L ih =>
    rw [cellsProj_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, proj_comm, Matrix.mul_assoc]

theorem satCells_proj_conj {dim : Nat} (L : List (Nat × Bool)) (n : Nat) (b : Bool)
    (ρ : DensityMat dim) (h : satCells dim L ρ) :
    satCells dim L (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ) := by
  unfold satCells at h ⊢
  have hc := cellsProj_comm_proj dim L n b
  have hcT : (BaseUCom.proj n dim b)ᴴ * (cellsProj dim L)ᴴ =
      (cellsProj dim L)ᴴ * (BaseUCom.proj n dim b)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hc, Matrix.conjTranspose_mul]
  calc cellsProj dim L * (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ) *
        (cellsProj dim L)ᴴ
      = (cellsProj dim L * BaseUCom.proj n dim b) * ρ *
        ((BaseUCom.proj n dim b)ᴴ * (cellsProj dim L)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = BaseUCom.proj n dim b * (cellsProj dim L * ρ * (cellsProj dim L)ᴴ) *
        (BaseUCom.proj n dim b)ᴴ := by
        rw [hc, hcT]; simp only [Matrix.mul_assoc]
    _ = BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ := by rw [h]

theorem satCells_add {dim : Nat} {L : List (Nat × Bool)} {ρ σ : DensityMat dim}
    (hρ : satCells dim L ρ) (hσ : satCells dim L σ) : satCells dim L (ρ + σ) := by
  unfold satCells at hρ hσ ⊢
  rw [Matrix.mul_add, Matrix.add_mul, hρ, hσ]

/-- ★ a basis measurement of ANY wire, with branches that keep the cells, keeps the cells -/
theorem satCells_meas_frame {dim : Nat} (L : List (Nat × Bool)) (n : Nat) (c₁ c₂ : BaseCom dim)
    (h₁ : Triple (satCells dim L) c₁ (satCells dim L))
    (h₂ : Triple (satCells dim L) c₂ (satCells dim L)) :
    Triple (satCells dim L) (Com.meas n c₁ c₂) (satCells dim L) := by
  intro ρ hρ
  show satCells dim L (c_eval c₁ (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ) +
    c_eval c₂ (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))
  exact satCells_add (h₁ _ (satCells_proj_conj L n true ρ hρ))
    (h₂ _ (satCells_proj_conj L n false ρ hρ))

/-! ## §2 THE VENT IS A FRAME FOR EVERY CELL LIST OFF ITS TARGETS -/

theorem vent_frame (dim mB st tB tS N : Nat) (L : List (Nat × Bool))
    (havoid : ∀ p ∈ L, ∀ k, k < N → p.1 ≠ tB + tS * k) :
    Triple (satCells dim L) (FormalRV.Audit.Gidney2025.SemanticProof.vcChain dim mB st tB tS N)
      (satCells dim L) := by
  show Triple (satCells dim L) (ExE.comAsc (FormalRV.Audit.Gidney2025.SemanticProof.vcCell dim mB
    st tB tS) N) (satCells dim L)
  rw [HoarePrimeLoopLowering.comAsc_eq_fold]
  apply Triple.range _ (fun _ ↦ satCells dim L) N
  intro k hk
  show Triple (satCells dim L) (Com.meas (mB + st * k)
    (Com.embedU (BaseUCom.Rz FormalRV.Audit.Gidney2025.SemanticProof.vcAngle (tB + tS * k)))
    Com.cskip) (satCells dim L)
  refine satCells_meas_frame L _ _ _ ?_ (Triple.skip _)
  apply satCells_frame_of_avoids
  intro p hp
  exact .embedU _ (havoid p hp k hk)

/-! ## §3 THE ROW'S GEOMETRY AND THE TWO HALVES' TRIP FACTS -/

/-- HalfB's record base above a round's base `cbE` -/
def cbB (cbE : SExpr) : SExpr := cbE.add ((SExpr.var "W3b").mul widthE)
/-- the round's band width `2*W3b*S` -/
def bandE : SExpr := ((SExpr.lit 2).mul (.var "W3b")).mul widthE
/-- the swap's rail conjunct -/
def railsS : SProp' :=
  .allLt "i" ((SExpr.var "ell").add (.lit 1))
    (.and (.cmp .lt (((SExpr.var "resBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "i")))
      (.var "dim"))
      (.cmp .lt (((SExpr.var "helpBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "i")))
        (.var "dim")))
def resHelpS : SProp' :=
  .cmp .le ((SExpr.var "resBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 2))))
    (.var "helpBase")

structure Geometry (v : String → Nat) : Prop where
  pos : 0 < v "W3b"
  reqA : ∀ k2, k2 < v "W3b" → StepReq (trip v false k2)
  reqB : ∀ k2, k2 < v "W3b" → StepReq (trip (halfBValues v) true k2)
  rails_dim : ∀ i, i < v "ell" + 1 → v "resBase" + 1 + 3 * i < v "dim" ∧
    v "helpBase" + 1 + 3 * i < v "dim"
  res_help : v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase"
  band_rec : v "cb" + 2 * v "W3b" * bandWidth v ≤ v "recBase"

def withI (v : String → Nat) (i : Nat) : String → Nat
  | "i" => i
  | s => v s
theorem i_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (i : Nat) :
    ∀ s, (c.withVar "i" (i : ℂ)).lookupVar s = (withI v i s : ℂ) := by
  intro s
  by_cases hs : s = "i"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withI]
  · simpa [Ctx.withVar, Ctx.lookupVar, withI, hs, Ne.symm hs] using hv s
theorem withI_ne (v : String → Nat) (i : Nat) (s : String) (hs : s ≠ "i") : withI v i s = v s := by
  simp [withI, hs]

/-- ★ a round's geometry from the six pieces of a round-shaped `requires`, read at a context `c`
whose values are `w`; `w'` is the round's own value map (`w' "cb" = cb0`, the base the pieces
spell as `cbE`).  `gUnloop3Round` reads this at `cbE = cb`; `gUnloop3Rounds` at
`cbE = cb + u2*(2*W3b*S)` under its loop binder. -/
theorem geometry_of_pieces (F : Nat) (c : Ctx) (w : String → Nat)
    (hw : ∀ s, c.lookupVar s = (w s : ℂ)) (cbE : SExpr) (cb0 : Nat)
    (hcbE : ∀ k2 : Nat, SExpr.evalF gDefs F (c.withVar "k2" (k2 : ℂ)) cbE = (cb0 : ℂ))
    (hcb0 : SExpr.evalF gDefs F c cbE = (cb0 : ℂ)) (w' : String → Nat) (hw'cb : w' "cb" = cb0)
    (hw' : ∀ s, s ≠ "cb" → w' s = w s)
    (h1 : SProp'.holds gDefs F c (.cmp .lt (.lit 0) (.var "W3b")))
    (hA : SProp'.holds gDefs F c (.allLt "k2" (.var "W3b") (blockBody false cbE)))
    (h5 : SProp'.holds gDefs F c railsS)
    (hB : SProp'.holds gDefs F c (.allLt "k2" (.var "W3b") (blockBody true (cbB cbE))))
    (h8 : SProp'.holds gDefs F c resHelpS)
    (h9 : SProp'.holds gDefs F c (.cmp .le (cbE.add bandE) (.var "recBase"))) :
    Geometry w' := by
  have vv (s : String) := valN_var gDefs F c s (w s) (hw s)
  have lit (n : Nat) := valN_lit gDefs F c n
  have hW3b : toN (SExpr.evalF gDefs F c (.var "W3b")) = w "W3b" := valN_toN (vv "W3b")
  have hell : toN (SExpr.evalF gDefs F c ((SExpr.var "ell").add (.lit 1))) = w "ell" + 1 :=
    valN_toN (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 1))
  have hw3 := hw' "w3" (by decide)
  have hell' := hw' "ell" (by decide)
  have hW3b' := hw' "W3b" (by decide)
  have hbw : bandWidth w' = bandWidth w :=
    HoareUnloop3HalfCells.bandWidth_congr w w' hw3 hell'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "W3b") h1
    rw [hW3b']; exact this
  · intro k2 hk2
    exact block_req F _ (withK2 w k2) (k2_values c w hw k2) false cbE cb0 (hcbE k2) k2
      (by rw [withK2_ne w k2 "W3b" (by decide), ← hW3b']; exact hk2) rfl w' hw'cb
      (fun s hs hs2 ↦ by rw [hw' s hs, withK2_ne w k2 s hs2])
      (hA k2 (by rw [hW3b, ← hW3b']; exact hk2))
  · intro k2 hk2
    have vk (s : String) (hs : s ≠ "k2") :
        SExpr.evalF gDefs F (c.withVar "k2" (k2 : ℂ)) (.var s) = (w s : ℂ) :=
      valN_var _ _ _ _ _ (by rw [k2_values c w hw k2 s, withK2_ne w k2 s hs])
    exact block_req F _ (withK2 w k2) (k2_values c w hw k2) true (cbB cbE)
      (cb0 + w' "W3b" * bandWidth w')
      (by
        rw [hW3b', hbw]
        exact valN_add _ _ _ _ _ _ _ (hcbE k2) (valN_mul _ _ _ _ _ _ _ (vk "W3b" (by decide))
          (width_at F _ w (vk "w3" (by decide)) (vk "ell" (by decide))))) k2
      (by rw [withK2_ne w k2 "W3b" (by decide), ← hW3b']; exact hk2) rfl (halfBValues w')
      (by rw [halfBValues, withCb_cb, hw'cb])
      (fun s hs hs2 ↦ by rw [halfBValues, withCb_ne w' _ s hs, hw' s hs, withK2_ne w k2 s hs2])
      (hB k2 (by rw [hW3b, ← hW3b']; exact hk2))
  · intro i hi
    have hi' := h5 i (by rw [hell, ← hell']; exact hi)
    have hvi := i_values c w hw i
    have vi (s : String) (hs : s ≠ "i") :
        SExpr.evalF gDefs F (c.withVar "i" (i : ℂ)) (.var s) = (w s : ℂ) :=
      valN_var _ _ _ _ _ (by rw [hvi s, withI_ne w i s hs])
    have vii : SExpr.evalF gDefs F (c.withVar "i" (i : ℂ)) (.var "i") = (i : ℂ) :=
      valN_var _ _ _ _ _ (hvi "i")
    obtain ⟨ha, hb⟩ := hi'
    have lit' (n : Nat) := valN_lit gDefs F (c.withVar "i" (i : ℂ)) n
    rw [hw' "resBase" (by decide), hw' "helpBase" (by decide), hw' "dim" (by decide)]
    exact ⟨lt_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
        (vi "resBase" (by decide)) (lit' 1)) (valN_mul _ _ _ _ _ _ _ (lit' 3) vii))
        (vi "dim" (by decide)) ha,
      lt_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
        (vi "helpBase" (by decide)) (lit' 1)) (valN_mul _ _ _ _ _ _ _ (lit' 3) vii))
        (vi "dim" (by decide)) hb⟩
  · rw [hw' "resBase" (by decide), hw' "helpBase" (by decide), hell']
    exact le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "resBase")
      (valN_mul _ _ _ _ _ _ _ (lit 3) (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 2))))
      (vv "helpBase") h8
  · rw [hw'cb, hW3b', hbw, hw' "recBase" (by decide)]
    exact le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ hcb0
      (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "W3b"))
        (HoareUnloop3StepCells.width_value F c w hw))) (vv "recBase") h9

/-! ## §3c THE ROUND'S OWN GEOMETRY, AT THE ROUND'S VALUES -/

/-- the step's geometry at trip `(HalfA, 0)`, spelled at the round's own values -/
structure RoundLayout (v : String → Nat) : Prop where
  ell2 : 2 ≤ v "ell"
  w_pos : 0 < v "w3"
  w_lt : v "w3" < 2 ^ v "w3"
  w2_lt : 2 * v "w3" < 2 ^ (2 * v "w3")
  halves : 2 ^ v "w3" + 2 ^ v "w3" ≤ 2 ^ (2 * v "w3")
  help_addr : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  pp_dim : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim"
  pp_top : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top"
  top_cb : v "top" ≤ v "cb"
  band_top : v "cb" + bandWidth v ≤ v "recTop"
  slot : bandWidth v ≤ v "recBase" + (v "W3a" - 2) * v "W3b" - v "cb"
  rec_dim : v "recTop" ≤ v "dim"
  j2 : 2 ≤ v "W3a" - 1 - v "u2"
  dlog_res : v "dlogBase" + 3 * (v "W3a" - 1 - v "u2" + 1) * v "w3" ≤ v "resBase"
  res_help : v "resBase" + 3 * (v "W3b" - 1 - 0 + 1) * v "w3" ≤ v "helpBase"

theorem round_layout (v : String → Nat) (h : Geometry v) : RoundLayout v := by
  have hr := h.reqA 0 h.pos
  have e1 := hr.ell2; have e2 := hr.w_pos; have e3 := hr.help_addr; have e4 := hr.addr_pp
  have e5 := hr.pp_dim; have e6 := hr.pp_top; have e7 := hr.top_cb; have e8 := hr.band_top
  have e9 := hr.slot_above; have e10 := hr.rec_dim; have e11 := hr.j2; have e12 := hr.dlog_res
  have e13 := hr.res_help
  simp only [HoareUnloop3HalfLowering.trip_cb, HoareUnloop3HalfLowering.trip_rOff_false,
    bandWidth_trip, Nat.zero_mul, Nat.add_zero] at e7 e8 e9
  have hg := geo _ hr.layout
  exact ⟨e1, e2, hg.1, hg.2.1, hg.2.2.1, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩

/-! ## §4 THE FRAMES OF THE FOUR STATEMENTS -/

/-- the cells the round names, minus its record band -/
def core (v : String → Nat) (addr : Nat) : List (Nat × Bool) :=
  addrC v addr ++ ppZ v ++ carryZ v ++ flagC v
/-- HalfA's band -/
def bandA (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "cb") (v "W3b" * bandWidth v)
/-- HalfB's band -/
def bandB (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "cb" + v "W3b" * bandWidth v) (v "W3b" * bandWidth v)
/-- the state between the halves -/
def mid (v : String → Nat) (addr : Nat) : List (Nat × Bool) := core v addr ++ bandB v

theorem two_mul_band (v : String → Nat) :
    2 * v "W3b" * bandWidth v = v "W3b" * bandWidth v + v "W3b" * bandWidth v := by
  rw [Nat.mul_assoc, Nat.two_mul]

theorem core_fit (v : String → Nat) (h : Geometry v) (addr : Nat) :
    ∀ p ∈ core v addr, p.1 < v "dim" := by
  have hL := (h.reqA 0 h.pos).layout
  have hA : ∀ p ∈ addrC v addr, p.1 < v "dim" := addrC_fit (trip v false 0) hL addr
  have hP : ∀ p ∈ ppZ v, p.1 < v "dim" := ppZ_fit (trip v false 0) hL
  have hC : ∀ p ∈ carryZ v, p.1 < v "dim" := carryZ_fit (trip v false 0) hL
  have hF : ∀ p ∈ flagC v, p.1 < v "dim" := flagC_fit (trip v false 0) hL
  exact fit_app (fit_app (fit_app hA hP) hC) hF

/-- the record base lies below `dim` -/
theorem rec_dim (v : String → Nat) (h : Geometry v) : v "recBase" ≤ v "dim" := by
  have hl := round_layout v h
  have hs := (h.reqA 0 h.pos).slot_top
  simp only [HoareUnloop3HalfLowering.trip_cb, HoareUnloop3HalfLowering.trip_rOff_false,
    Nat.zero_mul, Nat.add_zero, HoareUnloop3HalfCells.trip_recTop] at hs
  have h1 := hl.slot; have h2 := hl.rec_dim
  have h3 := HoareUnloop3HalfCells.bandWidth_pos v hl.ell2
  generalize (v "W3a" - 2) * v "W3b" = G at hs h1
  omega

theorem bands_fit (v : String → Nat) (h : Geometry v) :
    (∀ p ∈ bandA v, p.1 < v "dim") ∧ ∀ p ∈ bandB v, p.1 < v "dim" := by
  have hrt := rec_dim v h
  have := h.band_rec
  rw [two_mul_band] at this
  exact ⟨fit_of_zeroBand v _ _ (by omega), fit_of_zeroBand v _ _ (by omega)⟩

/-- the wires the round names all lie off the two rails the vent and the swap touch -/
theorem core_off_rails (v : String → Nat) (h : Geometry v) (addr : Nat) :
    ∀ p ∈ mid v addr, ∀ i, i < v "ell" + 1 →
      p.1 ≠ v "resBase" + 1 + 3 * i ∧ p.1 ≠ v "helpBase" + 1 + 3 * i := by
  have hl := round_layout v h
  have := hl.help_addr; have := hl.addr_pp; have := hl.pp_top; have := hl.top_cb
  have := hl.w2_lt; have := hl.halves; have := h.res_help
  intro p hp i hi
  simp only [mid, core, bandB, List.mem_append, mem_wordCells, mem_zeroBandCells, addrC, ppZ,
    carryZ, flagC, List.mem_singleton] at hp
  rcases hp with (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩ <;>
    dsimp only <;> (try simp only [HoareUnloop3StepLowering.flag]) <;> constructor <;> omega

theorem swap_avoids (v : String → Nat) (q : Nat)
    (h1 : ∀ i, i < v "ell" + 1 → q ≠ v "resBase" + 1 + 3 * i)
    (h2 : ∀ i, i < v "ell" + 1 → q ≠ v "helpBase" + 1 + 3 * i) : ComAvoids q (swapCmd v) := by
  unfold swapCmd FormalRV.Audit.HoareSwapContracts.command
  have hf : ComAvoids q (HoareCascadeContract.command
      (FormalRV.Audit.HoareSwapContracts.forward (swapValues v))) := by
    apply HoareCascadeContract.command_avoids <;> intro i hi <;>
      simp only [FormalRV.Audit.HoareSwapContracts.forward, swapValues] at hi ⊢
    · have := h1 i hi; omega
    · have := h2 i hi; omega
  have hr : ComAvoids q (HoareCascadeContract.command
      (FormalRV.Audit.HoareSwapContracts.reverse (swapValues v))) := by
    apply HoareCascadeContract.command_avoids <;> intro i hi <;>
      simp only [FormalRV.Audit.HoareSwapContracts.reverse, swapValues] at hi ⊢
    · have := h2 i hi; omega
    · have := h1 i hi; omega
  exact .useq hf (.useq hr hf)


/-- the vent's record base lies below the round's own record base: the source's provenance
expression subtracts the whole loop-3/loop-4 allocation back out (ℕ, monus, so at worst 0) -/
theorem ventBase_lt (v : String → Nat) (h : Geometry v) : ventBase v + v "ell" < v "cb" := by
  have hl := round_layout v h
  have hj := hl.j2
  have hha := hl.help_addr; have hap := hl.addr_pp; have hpt := hl.pp_top; have htc := hl.top_cb
  have := hl.w2_lt; have := hl.halves
  unfold ventBase
  set OW := v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1 with hOW
  have hsplit : (v "W3a" - 2) * OW = (v "W3a" - 3 - v "u2") * OW + (v "u2" + 1) * OW := by
    rw [← Nat.add_mul]; congr 1; omega
  have hOW1 : OW ≤ (v "u2" + 1) * OW := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- the vent avoids every wire at or above the round's record base -/
theorem vent_avoids (v : String → Nat) (h : Geometry v) (q : Nat) (hq : v "cb" ≤ q) :
    ComAvoids q (ventCmd v) := by
  have hl := round_layout v h
  have hha := hl.help_addr; have hap := hl.addr_pp; have hpt := hl.pp_top; have htc := hl.top_cb
  have := hl.w2_lt; have := hl.halves
  have hvb := ventBase_lt v h
  unfold ventCmd HoareVent.command
  show ComAvoids q (ExE.comAsc (FormalRV.Audit.Gidney2025.SemanticProof.vcCell (v "dim")
    (ventBase v) 1 (v "helpBase" + 1) 3) (v "ell" + 1))
  rw [HoarePrimeLoopLowering.comAsc_eq_fold]
  apply ComAvoids.foldl_range
  intro k hk
  show ComAvoids q (Com.meas (ventBase v + 1 * k) (Com.embedU (BaseUCom.Rz
    FormalRV.Audit.Gidney2025.SemanticProof.vcAngle (v "helpBase" + 1 + 3 * k))) Com.cskip)
  refine .meas _ (by omega) (.embedU _ ?_) .cskip
  show q ≠ v "helpBase" + 1 + 3 * k
  omega


/-! ## §5 THE ROUND ON THE CELLS RAIL -/

theorem halfB_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (c.withVar "cb" ((v "cb" + v "W3b" * bandWidth v : Nat) : ℂ)).lookupVar s =
      (halfBValues v s : ℂ) := by
  intro s
  by_cases hs : s = "cb"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, halfBValues, withCb]
  · rw [halfBValues, withCb_ne v _ s hs]
    simpa [Ctx.withVar, Ctx.lookupVar, hs, Ne.symm hs] using hv s


/-! ## §6 THE PARSED ROW -/

def recBand : Band :=
  .range .q (.var "cb") ((SExpr.var "cb").add (((SExpr.lit 2).mul (.var "W3b")).mul widthE))
def rowInput : Writer :=
  ((((Writer.ketE (.var "addr") addrBand).tensor (.ketConst false ppBand)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor (.ketConst false recBand)

section writers
variable (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
include hv

theorem rec_cells' : writerCells gDefs f c (.ketConst false recBand) =
    zeroBandCells (v "cb") (2 * v "W3b" * bandWidth v) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  unfold recBand
  rw [HoareLoop1Contract.range_zero f c _ _ (v "cb") (v "cb" + 2 * v "W3b" * bandWidth v) (vv "cb")
    (valN_add _ _ _ _ _ _ _ (vv "cb") (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (lit 2)
      (vv "W3b")) (HoareUnloop3StepCells.width_value f c v hv))), Nat.add_sub_cancel_left]

theorem input_cells : writerCells gDefs f c rowInput =
    core v (v "addr") ++ zeroBandCells (v "cb") (2 * v "W3b" * bandWidth v) := by
  simp only [rowInput, core, writerCells_tensor, HoareUnloop3StepCells.addr_cells f c v hv,
    HoareUnloop3StepCells.pp_cells f c v hv, HoareUnloop3StepCells.carry_cells f c v hv,
    HoareUnloop3StepCells.flag_cells f c v hv, rec_cells' f c v hv]

end writers


#verify_clean satCells_meas_frame
#verify_clean vent_frame
#verify_clean geometry_of_pieces

end FormalRV.Audit.Gidney2025.HoareUnloop3RoundCells
