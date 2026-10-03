import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3RoundsLowering

/-! # `gUnloop3Rounds`: THE CELLS

`for 0 ≤ u2 < W3a - 2` over the round.  Each trip is the round's parsed ROW
(`HoareUnloop3RoundCells.round_cells`), its geometry read from this row's own `∀ u2` block by
`geometry_of_pieces` at the round's record base `cb + u2*(2*W3b*S)`; the trips fold by
`Triple.range` over "address, products, flag, carry clean; the rounds not yet run have their bands
clean", the later bands riding through a round by `round_avoids`.

RETIRED 2026-09-29: the basis row this file proved, and its `requires` reader, went with the old
spec (the approved coherent loop-3 pair). The coherent row is
`Loops/Unloop3/Coherent/HoareUnloop3RoundsRow`; the trip values `withU2` and the geometry
`Geometry'` kept here serve it and `HoareUnloop3TopCells`. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3RoundsCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_nil cellsProj_cons cellsProj_append)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gGadgets)
open HoareUnloop3RoundsLowering
open HoareUnloop3RoundCells (Geometry geometry_of_pieces core core_fit bandE cbB railsS resHelpS
  two_mul_band rec_dim cellsProj_comm_proj)
open HoareUnloop3HalfCells (StepReq blockBody withK2 k2_values withK2_ne width_at)
open HoareUnloop3StepCells (bandWidth Layout addrC ppZ carryZ flagC widthE geo mem_zeroBand_add
  fit_of_zeroBand addrC_fit ppZ_fit carryZ_fit flagC_fit addrBand ppBand carryBand flagBand
  rowOutput withAddr addr_values)
open HoareTailRow (triple_lists fit_app satCells_append_iff triple_of_blockAt mem_wordCells)
open HoareLoop1CopyCells (wordCells)

qparmspec_def gU3RsReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3Rounds"

/-! ## §1 THE ROW'S `requires`: ONE ROUND-SHAPED BLOCK PER TRIP -/

/-- the round's record base at trip `u2` -/
def cbU : SExpr := (SExpr.var "cb").add ((SExpr.var "u2").mul bandE)

def withU2 (v : String → Nat) (u2 : Nat) : String → Nat
  | "u2" => u2
  | s => v s
theorem u2_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (u2 : Nat) :
    ∀ s, (c.withVar "u2" (u2 : ℂ)).lookupVar s = (withU2 v u2 s : ℂ) := by
  intro s
  by_cases hs : s = "u2"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withU2]
  · simpa [Ctx.withVar, Ctx.lookupVar, withU2, hs, Ne.symm hs] using hv s
theorem withU2_ne (v : String → Nat) (u2 : Nat) (s : String) (hs : s ≠ "u2") :
    withU2 v u2 s = v s := by
  simp [withU2, hs]

/-- the round's record consumption -/
def roundWidth (v : String → Nat) : Nat := 2 * v "W3b" * bandWidth v

theorem bandWidth_trip (v : String → Nat) (u2 : Nat) : bandWidth (trip v u2) = bandWidth v := rfl

/-- the cells projector is a product of pairwise commuting projectors: two lists commute -/
theorem cellsProj_comm (dim : Nat) (L M : List (Nat × Bool)) :
    cellsProj dim L * cellsProj dim M = cellsProj dim M * cellsProj dim L := by
  induction M with
  | nil => rw [cellsProj_nil, Matrix.one_mul, Matrix.mul_one]
  | cons p M ih =>
    rw [cellsProj_cons, ← Matrix.mul_assoc, cellsProj_comm_proj, Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

/-- a cell list may be read with its last two blocks swapped -/
theorem satCells_swap {dim : Nat} (A B C : List (Nat × Bool)) (ρ : DensityMat dim)
    (h : satCells dim (A ++ B ++ C) ρ) : satCells dim (A ++ C ++ B) ρ := by
  unfold satCells at h ⊢
  have e : cellsProj dim (A ++ C ++ B) = cellsProj dim (A ++ B ++ C) := by
    simp only [cellsProj_append, Matrix.mul_assoc]
    rw [cellsProj_comm dim C B]
  rw [e]; exact h

structure Geometry' (v : String → Nat) : Prop where
  W3a2 : 2 ≤ v "W3a"
  rounds : ∀ u2, u2 < v "W3a" - 2 → Geometry (trip v u2)

/-! ## §2 THE FOLD -/

/-- the record bands of the rounds not yet run -/
def rest (v : String → Nat) (u2 : Nat) : List (Nat × Bool) :=
  zeroBandCells (v "cb" + u2 * roundWidth v) ((v "W3a" - 2 - u2) * roundWidth v)
def state (v : String → Nat) (addr u2 : Nat) : List (Nat × Bool) :=
  addrC v addr ++ ppZ v ++ flagC v ++ carryZ v ++ rest v u2

theorem rest_split (v : String → Nat) (u2 : Nat) (hu2 : u2 < v "W3a" - 2) (p : Nat × Bool) :
    p ∈ rest v u2 ↔ p ∈ zeroBandCells (v "cb" + u2 * roundWidth v) (roundWidth v) ∨
      p ∈ rest v (u2 + 1) := by
  unfold rest
  have h1 : (v "W3a" - 2 - u2) * roundWidth v =
      roundWidth v + (v "W3a" - 2 - (u2 + 1)) * roundWidth v := by
    rw [show v "W3a" - 2 - u2 = (v "W3a" - 2 - (u2 + 1)) + 1 by omega, Nat.succ_mul]; omega
  have h2 : v "cb" + u2 * roundWidth v + roundWidth v = v "cb" + (u2 + 1) * roundWidth v := by
    rw [Nat.succ_mul]; omega
  rw [h1, mem_zeroBand_add, h2]

theorem rest_lt (v : String → Nat) (u2 : Nat) (hu2 : u2 ≤ v "W3a" - 2) (p : Nat × Bool)
    (hp : p ∈ rest v u2) : v "cb" + u2 * roundWidth v ≤ p.1 ∧
      p.1 < v "cb" + (v "W3a" - 2) * roundWidth v := by
  obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  have : u2 * roundWidth v + (v "W3a" - 2 - u2) * roundWidth v = (v "W3a" - 2) * roundWidth v := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hu2]
  dsimp only
  omega

/-- the whole band lies below `recBase` (from the last round's slot conjunct) -/
theorem band_rec (v : String → Nat) (h : Geometry' v) (hne : 0 < v "W3a" - 2) :
    v "cb" + (v "W3a" - 2) * roundWidth v ≤ v "recBase" := by
  obtain ⟨n, hn⟩ : ∃ n, v "W3a" - 2 = n + 1 := ⟨v "W3a" - 3, by omega⟩
  have hb : v "cb" + n * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v ≤
      v "recBase" := (h.rounds n (by omega)).band_rec
  rw [hn, Nat.succ_mul]
  unfold roundWidth
  omega

/-- the trip's context: the loop variable and the round's record base bound -/
def tripCtx (c : Ctx) (v : String → Nat) (u2 : Nat) : Ctx :=
  (c.withVar "u2" (u2 : ℂ)).withVar "cb" ((v "cb" + u2 * (2 * v "W3b" * bandWidth v) : Nat) : ℂ)

theorem trip_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (u2 : Nat) : ∀ s, (tripCtx c v u2).lookupVar s = (trip v u2 s : ℂ) := by
  intro s
  unfold tripCtx
  by_cases h2 : s = "cb"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, trip]
  by_cases h1 : s = "u2"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, trip]
  rw [trip_ne v u2 s h1 h2]
  simpa [Ctx.withVar, Ctx.lookupVar, h1, h2, Ne.symm h1, Ne.symm h2] using hv s


/-! ## §3 THE PARSED ROW -/

def recBand : Band :=
  .range .q (.var "cb") ((SExpr.var "cb").add (((SExpr.var "W3a").sub (.lit 2)).mul bandE))
def rowInput : Writer :=
  ((((Writer.ketE (.var "addr") addrBand).tensor (.ketConst false ppBand)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor (.ketConst false recBand)

section writers
variable (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (hW : 2 ≤ v "W3a")
include hv hW

theorem rec_cells : writerCells gDefs f c (.ketConst false recBand) =
    zeroBandCells (v "cb") ((v "W3a" - 2) * (2 * v "W3b" * bandWidth v)) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  unfold recBand HoareUnloop3RoundCells.bandE
  rw [HoareLoop1Contract.range_zero f c _ _ (v "cb")
    (v "cb" + (v "W3a" - 2) * (2 * v "W3b" * bandWidth v)) (vv "cb")
    (valN_add _ _ _ _ _ _ _ (vv "cb") (valN_mul _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW)
      (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "W3b"))
        (HoareUnloop3StepCells.width_value f c v hv)))), Nat.add_sub_cancel_left]

theorem input_cells : writerCells gDefs f c rowInput =
    core v (v "addr") ++ zeroBandCells (v "cb") ((v "W3a" - 2) * (2 * v "W3b" * bandWidth v)) := by
  simp only [rowInput, core, writerCells_tensor, HoareUnloop3StepCells.addr_cells f c v hv,
    HoareUnloop3StepCells.pp_cells f c v hv, HoareUnloop3StepCells.carry_cells f c v hv,
    HoareUnloop3StepCells.flag_cells f c v hv, rec_cells f c v hv hW]

end writers

/-- with no round to run the unit is the empty fold: the row's cells are untouched -/
theorem no_rounds (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (hz : v "W3a" - 2 = 0)
    (L : List (Nat × Bool)) :
    Triple (satCells (v "dim") L) (command v aenv tb) (satCells (v "dim") L) := by
  unfold command
  rw [hz]
  exact Triple.skip _


#verify_clean satCells_swap

end FormalRV.Audit.Gidney2025.HoareUnloop3RoundsCells
