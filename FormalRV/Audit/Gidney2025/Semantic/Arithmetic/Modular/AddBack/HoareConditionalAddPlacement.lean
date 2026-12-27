import FormalRV.Audit.Gidney2025.Semantic.Preparation.HoarePrepPlacement
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCaller

/-!
# Shifted conditional-adder chain

This module composes the conditional adder at a caller offset from both placed preparation contracts and the
placed measured-adder source contract, with physical records absolute. It states the `Layout`, the records
and intermediate states (`records`, `tail`, `state`), the steps `prep_step`, `adder_source` and
`adder_step`, and the composite `command` with `sequence`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareConditionalAddPlacement

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open HoarePrepCallCells (flags prepGate)
open HoarePrepContracts (readCells)
open HoarePrepPlacement (shiftCells)
open HoareAddNoCarry
open ResourceProof (gDefs)

structure Layout (dim off W cb flag : Nat) : Prop where
  width : 2 ≤ W
  data_before : off+3*W ≤ cb
  flag_after : 3*W ≤ flag
  flag_before : off+flag < cb
  records_fit : cb+(W-1) ≤ dim

theorem Layout.local {dim off W cb flag : Nat} (h : Layout dim off W cb flag) :
    HoareConstAddChain.Layout true dim W cb flag := by
  obtain ⟨hw,hd,ha,hb,hf⟩ := h
  exact ⟨hw,by omega,hf,fun _ ↦ ⟨ha,by omega,Or.inl (by omega)⟩⟩

def records (W cb : Nat) (fresh : Bool) := if fresh then zeroBandCells cb (W-1) else []
def tail (off W cb x : Nat) (fresh : Bool) :=
  shiftCells off (rail W 1 x ++ rail W 2 0) ++ records W cb fresh
def state (off W cb flag s a x : Nat) (fresh : Bool) :=
  shiftCells off (flags true flag s ++ readCells W a) ++ tail off W cb x fresh

theorem state_data (off W cb flag s a x : Nat) (fresh : Bool) :
    state off W cb flag s a x fresh =
      ((off+flag,s.testBit 0)::dataCellsAt off W a x) ++ records W cb fresh := by
  simp only [state, tail, shiftCells, flags, ite_true, List.map_append,
    List.map_cons, List.map_nil, List.nil_append, HoareConstAddChain.read_rail,
    dataCellsAt, dataCells, List.cons_append, List.append_assoc]

theorem state_fit (dim off W cb flag s a x : Nat) (fresh : Bool)
    (h : Layout dim off W cb flag) :
    ∀ p ∈ state off W cb flag s a x fresh, p.1 < dim := by
  have hd := h.data_before; have hb := h.flag_before; have hf := h.records_fit
  rw [state_data]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · dsimp; omega
    · have := dataCellsAt_bound _ _ _ _ p hp; omega
  · cases fresh with
    | false => simp [records] at hp
    | true =>
      obtain ⟨i,hi,rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      dsimp; omega

theorem prep_step (dim off W cb d flag s a x : Nat) (fresh : Bool) (c : Ctx)
    (h : Layout dim off W cb flag) (hs : s < 2) (ha : a < 2^W) :
    CellStep dim (gateCom dim (shiftGate off (prepareMaskedConstRead W d flag)))
      (state off W cb flag s a x fresh)
      (state off W cb flag s (xorNN W a (s*d)) x fresh) := by
  have hd := h.data_before; have hb := h.flag_before; have hf := h.records_fit
  have haff := h.flag_after; have hw := h.width
  have hflag : true = true → off+flag < dim ∧ ∀ i < W, flag ≠ 3*i := by
    intro _; exact ⟨by omega,by intro i hi; omega⟩
  have hc := HoarePrepPlacement.source_cells true dim off W d flag s a c hs ha
    (by omega) (by omega) hflag
  have hfit := state_fit dim off W cb flag s a x fresh h
  have htail : ∀ p ∈ tail off W cb x fresh, p.1 < dim :=
    fun p hp ↦ hfit p (List.mem_append_right _ hp)
  have hframe := HoarePrepPlacement.frame true dim off W d flag (tail off W cb x fresh)
    (by omega) (by omega) hflag htail (by
      intro p hp i hi
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        rcases List.mem_append.mp hq with hq | hq <;>
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq <;> dsimp <;> omega
      · cases fresh with
        | false => simp [records] at hp
        | true =>
          obtain ⟨j,hj,rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
          dsimp; omega)
  intro ρ hρ
  exact satCells_append
    (hc ρ (satCells_of_sub _ _ _ hfit (fun p hp ↦ List.mem_append_left _ hp) ρ hρ))
    (hframe ρ (satCells_of_sub _ _ _ hfit (fun p hp ↦ List.mem_append_right _ hp) ρ hρ))

theorem adder_source (dim off W cb a x : Nat) (c : Ctx)
    (hw : 2 ≤ W) (hsep : off+3*W ≤ cb) (hfit : cb+(W-1) ≤ dim)
    (ha : a < 2^W) (hx : x < 2^W) :
    CellStep dim (ConstAdders.addNoCarryComAt dim off W cb)
      (inputCellsAt off W cb a x) (dataCellsAt off W a ((a+x)%2^W)) := by
  let cc : Ctx := { c with vars := [("n",(W : ℂ)),("cb",(cb : ℂ)),
    ("dim",(dim : ℂ)),("a",(a : ℂ)),("b",(x : ℂ))] ++ c.vars }
  have hn : cc.lookupVar "n" = (W : ℂ) := by simp [cc,Ctx.lookupVar]
  have hb : cc.lookupVar "cb" = (cb : ℂ) := by simp [cc,Ctx.lookupVar]
  have ha' : cc.lookupVar "a" = (a : ℂ) := by simp [cc,Ctx.lookupVar]
  have hx' : cc.lookupVar "b" = (x : ℂ) := by simp [cc,Ctx.lookupVar]
  have ht := (HoareAddNoCarryPlacement.source_contract 0 dim off W cb a x cc hn hb
    (by simp [cc,Ctx.lookupVar]) ha' hx' hw hsep hfit ha hx).2
  rw [input_cells 0 W cb a x cc hn hb ha' hx' (by omega),
    output_cells 0 W a x cc hn ha' hx',
    HoareAddNoCarryPlacement.input_placement off W cb a x (by omega),
    HoareAddNoCarryPlacement.data_placement] at ht
  exact ht

theorem adder_step (dim off W cb flag s a x : Nat) (c : Ctx)
    (h : Layout dim off W cb flag) (ha : a < 2^W) (hx : x < 2^W) :
    CellStep dim (ConstAdders.addNoCarryComAt dim off W cb)
      (state off W cb flag s a x true)
      (state off W cb flag s a ((a+x)%2^W) false) := by
  have hc := adder_source dim off W cb a x c h.width h.data_before h.records_fit ha hx
  have hw := h.width; have hd := h.data_before; have hb := h.flag_before
  have hf := h.records_fit; have haff := h.flag_after
  have hn : W-2+2 = W := by omega
  have hn1 : W-2+1 = W-1 := by omega
  have hframe := frame_contract_at dim off (W-2) cb [(off+flag,s.testBit 0)]
    (by simpa only [hn] using! hd) (by simpa only [hn1] using! hf)
    (by simpa using! (show off+flag < dim by omega))
    (by intro p hp; have he : p = (off+flag,s.testBit 0) := by simpa using! hp
        subst p; exact Or.inr (by dsimp; omega))
    (by intro p hp i hi; have he : p = (off+flag,s.testBit 0) := by simpa using! hp
        subst p; dsimp; omega)
  rw [hn,hn1] at hframe
  rw [state_data,state_data]
  simp only [records,ite_true,Bool.false_eq_true,ite_false,List.append_nil]
  intro ρ hρ
  have hfit := state_fit dim off W cb flag s a x true h
  rw [state_data] at hfit
  have hdata := hc ρ (satCells_of_sub dim
    (((off+flag,s.testBit 0)::dataCellsAt off W a x) ++ zeroBandCells cb (W-1))
    (inputCellsAt off W cb a x) hfit (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
    · exact List.mem_append_right _ hp) ρ hρ)
  have hkeep := hframe ρ (satCells_of_sub dim
    (((off+flag,s.testBit 0)::dataCellsAt off W a x) ++ zeroBandCells cb (W-1))
    ([(off+flag,s.testBit 0)] ++ zeroBandCells cb (W-1)) hfit (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have he : p = (off+flag,s.testBit 0) := by simpa using! hp
      subst p; exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ hp) ρ hρ)
  simpa only [List.singleton_append] using! satCells_append hkeep hdata

noncomputable def command (dim off W cb d flag : Nat) : BaseCom dim :=
  .useq (gateCom dim (shiftGate off (prepareMaskedConstRead W d flag)))
    (.useq (ConstAdders.addNoCarryComAt dim off W cb)
      (gateCom dim (shiftGate off (prepareMaskedConstRead W d flag))))

/-- All three actual child contracts compose at the caller's offset. -/
theorem sequence (dim off W cb d flag s x : Nat) (c : Ctx)
    (h : Layout dim off W cb flag) (hs : s < 2) (hx : x < 2^W) :
    CellStep dim (command dim off W cb d flag)
      (state off W cb flag s 0 x true)
      (state off W cb flag s 0 ((x+s*d)%2^W) false) := by
  have ha : (s*d)%2^W < 2^W := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp := prep_step dim off W cb d flag s 0 x true c h hs (Nat.two_pow_pos _)
  rw [HoareConstAddChain.xor_zero_mod] at hp
  have hadd := adder_step dim off W cb flag s ((s*d)%2^W) x c h ha hx
  have hc := prep_step dim off W cb d flag s ((s*d)%2^W) (((s*d)%2^W+x)%2^W)
    false c h hs ha
  rw [HoareConstAddChain.xor_unprepare] at hc
  have he : ((s*d)%2^W+x)%2^W = (x+s*d)%2^W := by
    rw [Nat.mod_add_mod,Nat.add_comm]
  rw [he] at hadd hc
  exact Triple.seq hp (Triple.seq hadd hc)

#verify_clean sequence

end FormalRV.Audit.Gidney2025.HoareConditionalAddPlacement
