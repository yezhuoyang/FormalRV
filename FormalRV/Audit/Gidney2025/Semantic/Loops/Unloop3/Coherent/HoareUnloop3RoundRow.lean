import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundKets
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3RoundLowering

/-!
# Coherent gUnloop3Round row from its callees' parsed rows

This module proves the coherent `gUnloop3Round` row at the lowered round, from its callees' parsed rows:
HalfA's and HalfB's coherent rows (`rowA_members`, `rowB_members`), the vent's full-register row
(`rowV_members`) and the swap's full-register row (its pair action and bit facts, `hS`/`hT`, supplied by the
installed `HoareSwapFullRow`). The prime and generator are the context's tables (`T.At c`); `2 ≤ pAt(i)` and
Fermat come from the row's `requires` (`round_num`). `rd_blockAt`, `rd_block` and `rd_source_row` are the row
at one binder context, over its parsed binders, and at the lowered round.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareUnloop3RoundLowering (halfBValues ventValues ventBase)

/-- The round row's evaluation fuel. -/
def rdFuel (F : Nat) (v : String → Nat) : Nat :=
  roundFuel (F + 2 * v "W3a" + 2 * v "W3b" + 31) v

/-- The swap's word map as a caller reads it from the swap's full-register row. -/
def SwapRow (w : String → Nat) : Prop :=
  GEWordContract.PairAction (HoareUnloop3RoundLowering.swapCmd w) id
    (fun z ↦ GEWordContract.word (w "dim") (swT w z)) ∧ SwapT w

/-- The vent's call context. -/
def ventCtx (c : Ctx) (vv : String → Nat) : Ctx :=
  { c with vars := HoareVent.names.map (fun n ↦ (n, ((vv n : Nat) : ℂ))) ++ c.vars }

theorem ventCtx_values (c : Ctx) (vv : String → Nat) : HoareVent.Values (ventCtx c vv) vv := by
  intro name hn
  simp only [HoareVent.names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ventCtx, Ctx.lookupVar,
    HoareVent.names]

/-- HalfB's call context. -/
def halfBCtx (c : Ctx) (w : String → Nat) (ms : Nat) : Ctx :=
  (c.withVar "cb" ((hEnd w : Nat) : ℂ)).withVar "ms" ((ms : Nat) : ℂ)

theorem halfBCtx_values (c : Ctx) (w : String → Nat) (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (ms : Nat) : ∀ s, (halfBCtx c w ms).lookupVar s = (vbOf w ms s : ℂ) := by
  intro s
  by_cases h1 : s = "ms"
  · subst s; simp [halfBCtx, Ctx.withVar, Ctx.lookupVar, vb_ms]
  by_cases h2 : s = "cb"
  · subst s; simp [halfBCtx, Ctx.withVar, Ctx.lookupVar, vb_cb]
  rw [vb_ne w ms s h2 h1]
  simpa [halfBCtx, Ctx.withVar, Ctx.lookupVar, h1, h2, Ne.symm h1, Ne.symm h2] using hv s

/-- The coherent `gUnloop3Round` row at one binder context. -/
theorem rd_blockAt (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cc)
    (hS : RdGeo w → SwapRow w)
    (hr : SProp'.holds l3Defs (rdFuel F w) cc draftRound.requires) :
    BlockAt draftRound l3Defs (rdFuel F w) cc (w "dim")
      (HoareUnloop3RoundLowering.command w aenv tb) := by
  set tanf := arrAt aenv "Tanf"
  have hN := round_num (F + 2 * w "W3a" + 2 * w "W3b" + 31) cc w tanf tb hv ht hb T hT hr
  have geo := round_old _ cc w hv hr
  have g := rdGeo_of _ cc w tanf tb hv hr hN
  have hh := g.hl.all
  have hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") :=
    le_trans hN.p_le (Nat.pow_le_pow_right (by norm_num) hN.ell_le)
  have hp1 : 1 < T.pr (w "i") := hN.p_two
  have hp0 : 0 < T.pr (w "i") := by omega
  set ms := w "rec" / 2 ^ (uR w * w "W3b") % 2 ^ w "W3b"
  set R := w "rec" / 2 ^ ((w "W3a" - 2) * w "W3b" + uR w * (w "ell" + 1)) % 2 ^ (w "ell" + 1)
  have hB := hlayB_of_round w ms tanf tb geo hN
  have L := rlink_of w g
  have hlv := L.vent_lo
  have hhv := L.vent_hi
  set G := rdFuel F w - 1 with hGdef
  have hG : rdFuel F w = G + 1 := by
    rw [hGdef]; unfold rdFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  have hGF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ G := by
    rw [hGdef]; unfold rdFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  -- the callees' pair actions, from their parsed rows
  have rA := rowA_members F cc w aenv tb hv ht hb (fun g' ↦
    halfReq_of false (F + 2 * w "W3b" + 7) (ampCtxA cc g') w tanf tb
      (ampCtxA_values cc w hv g') ht hb geo.pos geo.reqA hN.tabs hN.mod_le) g.hl
  have hvB := halfBCtx_values cc w hv ms
  have rB := rowB_members F (halfBCtx cc w ms) (vbOf w ms) aenv tb hvB ht hb (fun g' ↦
    halfReq_of true (F + 2 * w "W3b" + 9) (ampCtxA (halfBCtx cc w ms) g') (vbOf w ms) tanf tb
      (ampCtxA_values _ _ hvB g') ht hb
      (by rw [vb_ne w ms "W3b" (by decide) (by decide)]; exact geo.pos)
      (fun k2 hk2 ↦ stepReq_vb w ms k2 (geo.reqB k2 (by
        rw [vb_ne w ms "W3b" (by decide) (by decide)] at hk2; exact hk2)))
      (fun k2 hk2 ↦ tabsAt_vb w ms tanf tb k2 (hN.tabs k2 (by
        rw [vb_ne w ms "W3b" (by decide) (by decide)] at hk2; exact hk2)))
      (by rw [vb_ne w ms "modulus" (by decide) (by decide),
        vb_ne w ms "ell" (by decide) (by decide)]; exact hN.mod_le)) hB
    (by rw [vb_ne w ms "modulus" (by decide) (by decide)]; omega)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := vv_fields w R
  have geoV : HoareVent.Geometry (vvOf w R) := by
    refine ⟨by rw [f2]; norm_num, by rw [f5]; norm_num, fun k hk ↦ ?_, fun i j hi hj ↦ ?_⟩
    · rw [f3] at hk; rw [f1, f2, f4, f5, f7]; omega
    · rw [f3] at hi hj; rw [f1, f2, f4, f5]; omega
  have rV : ∀ z z', z < 2 ^ w "dim" → z' < 2 ^ w "dim" →
      c_eval (HoareUnloop3RoundLowering.ventCmd w)
        (outerOf (w "dim") (HoareVentFull.lab (vvOf w R) z) (HoareVentFull.lab (vvOf w R) z')) =
      ((-1 : ℂ) ^ HoareVentFull.cnt (vvOf w R) z (w "ell" + 1) *
        star ((-1 : ℂ) ^ HoareVentFull.cnt (vvOf w R) z' (w "ell" + 1))) •
        outerOf (w "dim") (HoareVentFull.lab (vvOf w R) z) (HoareVentFull.lab (vvOf w R) z') := by
    intro z z' hz hz'
    have := rowV_members F (ventCtx cc (vvOf w R)) (vvOf w R) (ventCtx_values cc (vvOf w R))
      geoV z z' (by rw [f7]; exact hz) (by rw [f7]; exact hz')
    rw [f3] at this
    exact this
  -- the round's family
  have hM : ∀ p ∈ S0R w, Member T w ms R (inLab T w p.1 p.2)
      (p.2 / 2 ^ ((w "W3a" - 1 - w "u2") * w "w3") % 2 ^ w "w3")
      (oldN T (w "w3") (w "i") p.2 (uR w)) := fun p _ ↦ inLab_member T w g p.1 p.2 hp0 hcap
  have hS' := hS g
  have hfam := round_family w ms R tanf tb hN g.hl hB L hS'.2
    (HoareUnloop3HalfLowering.command w false aenv tb) (HoareUnloop3RoundLowering.ventCmd w)
    (HoareUnloop3RoundLowering.swapCmd w)
    (HoareUnloop3HalfLowering.command (halfBValues w) true aenv tb)
    (fun p hp q hq ↦ rA p q hp hq) rV hS'.1 (fun p hp q hq ↦ rB p q hp hq) (S0R w)
    (fun p ↦ cc.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2)) (fun p ↦ inLab T w p.1 p.2)
    (fun p ↦ p.2 / 2 ^ ((w "W3a" - 1 - w "u2") * w "w3") % 2 ^ w "w3")
    (fun p ↦ oldN T (w "w3") (w "i") p.2 (uR w)) hM
  -- the parsed assertions
  intro ρ hρ
  rw [rd_assumes] at hρ
  rw [rd_ensures]
  change satisfiesKetStab l3Defs _ cc _ rdInKet ρ at hρ
  change satisfiesKetStab l3Defs _ cc _ rdOutKet
    (c_eval (HoareUnloop3RoundLowering.command w aenv tb) ρ)
  rw [hG] at hρ ⊢
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (rd_in_rest G cc w hv g T hT hp1 hcap hGF),
    rd_in_vector G cc w hv g T hT hp1 hcap hGF, ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [rd_out_rest G cc w hv g T hT hp1 hcap hGF, rd_out_vector G cc w hv g T hT hp1 hcap hGF, ← superOf_eq_ket,
    hρ]
  dsimp only
  have hK : ∀ q ∈ bandB w ms ++ bandA w, q ∈ recs (w "cb") (2 * w "W3b" * bandWidth w) := by
    intro q hq
    rw [mem_recs]
    rcases List.mem_append.mp hq with hq | hq
    · have := (mem_bandB w ms q).mp hq
      refine ⟨q - w "cb", ?_, by omega⟩
      unfold hEnd at this
      have : 2 * w "W3b" * bandWidth w = w "W3b" * bandWidth w + w "W3b" * bandWidth w := by ring
      omega
    · have := (mem_bandA w q).mp hq
      refine ⟨q - w "cb", ?_, by omega⟩
      have : 2 * w "W3b" * bandWidth w = w "W3b" * bandWidth w + w "W3b" * bandWidth w := by ring
      omega
  have hfit : ∀ q ∈ bandB w ms ++ bandA w, q < w "dim" := by
    intro q hq
    have := hK q hq
    rw [mem_recs] at this
    obtain ⟨k, hk, rfl⟩ := this
    have hbr := g.band_rec
    unfold slotA at hh; omega
  have hcmd : HoareUnloop3RoundLowering.command w aenv tb =
      Com.useq (HoareUnloop3HalfLowering.command w false aenv tb)
        (Com.useq (HoareUnloop3RoundLowering.ventCmd w) (Com.useq
          (HoareUnloop3RoundLowering.swapCmd w)
          (HoareUnloop3HalfLowering.command (halfBValues w) true aenv tb))) := rfl
  rw [← forgetRest_absorb_subset _ _ _ hK hfit, hcmd, hfam,
    forgetRest_absorb_subset _ _ _ hK hfit]
  congr 1
  apply superOf_congr2
  · intro p _
    have hj : jR w = uR w + 2 := by unfold jR uR; omega
    have hx : w "W3a" - 1 - w "u2" = uR w + 2 := by unfold uR; omega
    rw [sign_total T w ms R (w "rec") p.2 (uR w)
      (p.2 / 2 ^ ((w "W3a" - 1 - w "u2") * w "w3") % 2 ^ w "w3")
      (oldN T (w "w3") (w "i") p.2 (uR w)) rfl
      (Nat.mod_lt _ hp0) hj (by rw [hx])
      (fun k hk ↦ by unfold bitN; rw [testBit_window _ _ _ _ hk])
      (fun b hb ↦ by unfold bitN; rw [testBit_window _ _ _ _ hb])]
    rfl
  · intro p _ q hq
    exact updRes_eq T w g p.1 p.2 q hq

/-- The coherent `gUnloop3Round` row over its parsed binders `∀ i ∀ rec ∀α`. -/
theorem rd_block (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c)
    (hS : ∀ w : String → Nat, RdGeo w → SwapRow w) :
    Block draftRound l3Defs (rdFuel F v) c (v "dim")
      (HoareUnloop3RoundLowering.command v aenv tb) := by
  unfold Block
  rw [rd_binders]
  intro i _ rec _ g hr
  exact rd_blockAt F _ (bindValues (bindValues v "i" i) "rec" rec) aenv tb
    (fun s ↦ bind_values _ _ (bind_values c v hv "i" i) "rec" rec s) ht hb T (by exact hT)
    (hS _) hr

/-- The coherent `gUnloop3Round` source row at the lowered round, from its callees'
parsed rows (the swap's through `hS`). -/
theorem rd_source_row (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c)
    (hS : ∀ w : String → Nat, RdGeo w → SwapRow w) :
    SourceRow draftRound l3Defs (rdFuel F v) c (v "dim")
      (HoareUnloop3RoundLowering.command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ rd_given).mpr (rd_block F c v aenv tb hv ht hb T hT hS)

#verify_clean rd_blockAt
#verify_clean rd_block
#verify_clean rd_source_row

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
