/-
  FormalRV.Audit.Vanilla.ChainModMulConst —
  ★★★★★★★★ **THE FOURTH LINK: `for 0 ≤ w < bits: cAddModN(bits, 2, N, (a·2^w) mod N, 2+(2·bits+1)+w, 1)`
  IS THE `modMulConst` ROW — BY THE `cAddModN` ROW AND A LOOP RULE ON CELLS.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  `modMulConst_correct` (`Audit/Textbook/Proof.lean`) proves the `modMulConst` block for
  `gateCom dim (modmult_const_gate bits N a)` by transplanting the `Arithmetic/` shift-and-add
  induction (`modmult_prefix_state_eq_from`).  It cites NOTHING about the `cAddModN` row: change
  the `ensures` of `cAddModN` and it still compiles.

  This file proves the SAME `(block, circuit)` obligation — `modMulConst_from_chain_gate` — from
    • `cAddModN_from_chain`  (the `cAddModN` row, itself chained from its four callees),
    • `CellStep.range`       (the loop rule on cells, `QParamSpec/SpecTripleCallFrame.lean` §9),
    • `CellStep.ofCallCells` (the call rule with a window, §8),
  and a number lemma about the loop invariant `(v + a·(u mod 2^k)) mod N`  (`mmAcc_step`).

  ── THE SHAPE ────────────────────────────────────────────────────────────────
  The body of `modMulConst` is ONE `for` over `bits` calls of `cAddModN`; the lowered circuit is
  `(List.range bits).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip` (`toBaseCom_unrollAsc`),
  the very shape `CellStep.range` takes.  Iteration `k` sees the `cAddModN` window
  (`cnWin 2 bits CT_k 1`: the adder block `[2, 2·bits+3)`, the control wire `CT_k = 2+(2·bits+1)+k`
  on the `u` band, and the flag wire `1`); the rest of the `u` band and wire `0` ride as frame.
  The cell-level loop invariant after `k` iterations is
      accumulator = (v + a·(u mod 2^k)) mod N,   u band unchanged, flag 0, carry 0, even band 0,
  and `mmAcc_step` is the one line of arithmetic: adding `u_k · ((a·2^k) mod N)` to it modulo `N`
  yields the invariant at `k+1`.

  So: change the `ensures` text of `cAddModN` (or anything beneath it), and this file breaks.

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.Vanilla.ChainModMulConst`
-/
import FormalRV.Audit.Textbook.Semantic.Composition.ChainCAddModN

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo

/-! ## §0  the arithmetic of the loop invariant -/

theorem testBit_toNat_eq (u k : Nat) : (Nat.testBit u k).toNat = u / 2^k % 2 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (u / 2^k) with h | h <;> simp [h]

/-- the shift-and-add step on numbers: one controlled `+ (a·2^k mod N)` advances the invariant. -/
theorem mmAcc_step (N a v u k : Nat) :
    ((v + a * (u % 2^k)) % N + (Nat.testBit u k).toNat * ((a * 2^k) % N)) % N
      = (v + a * (u % 2^(k+1))) % N := by
  rw [Nat.mod_pow_succ, testBit_toNat_eq, Nat.mul_add, ← Nat.add_assoc]
  have h2 : (u / 2^k % 2 * (a * 2^k % N)) % N = (u / 2^k % 2 * (a * 2^k)) % N := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod, Nat.mod_mod, h2, ← Nat.add_mod]
  congr 1
  ring

theorem testBit_toNat_zero (b : Bool) : Nat.testBit b.toNat 0 = b := by cases b <;> rfl

theorem toNat_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem mmAcc_zero (N a v u : Nat) (hv : v < N) : (v + a * (u % 2^0)) % N = v := by
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hv]

theorem mmAcc_last (N a v u bits : Nat) (hu : u < 2^bits) :
    (v + a * (u % 2^bits)) % N = (v + a * u) % N := by rw [Nat.mod_eq_of_lt hu]

/-! ## §1  the `cAddModN` circuit as ONE label channel on the full window -/

/-- the five-statement body of `cAddModN`, as one circuit. -/
noncomputable def cnCom (dim bits B N C CT FL : Nat) : BaseCom dim :=
  Com.useq (cmCondAdd dim bits B C CT)
    (Com.useq (cmCompare dim bits B N FL)
      (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
        (Com.useq (cmCtrlCompare dim bits B C CT FL)
          (Com.embedU (BaseUCom.CNOT CT FL)))))

/-- `cAddModN`'s circuit on labels: the four stage actions, then the flag flip. -/
def cnAct (B N C CT FL bits : Nat) (f : BasisFn) : BasisFn :=
  let g := tcAct B C CT FL bits
    (caAct B (2^bits - N) FL bits (cmpAct B N FL bits (caAct B C CT bits f)))
  update g FL (xor (g FL) (g CT))

theorem cnCom_pair (dim bits B N C CT FL : Nat) (hctd : CT < dim) (hfd : FL < dim)
    (hdim : B + 2*bits + 1 ≤ dim) (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL) (hne : CT ≠ FL) :
    IsPairChannel dim (cnCom dim bits B N C CT FL) (cnAct B N C CT FL bits) := by
  have h := IsPairChannel.useq (cmCondAdd_pair dim bits B C CT hctd hdim hCTout)
    (IsPairChannel.useq (cmCompare_pair dim bits B N FL hfd hdim hFLout)
      (IsPairChannel.useq (cmCondAdd_pair dim bits B (2^bits - N) FL hfd hdim hFLout)
        (IsPairChannel.useq (cmCtrlCompare_pair dim bits B C CT FL hctd hfd hdim hCTout hFLout)
          (IsPairChannel.cnot dim CT FL hctd hfd hne))))
  exact h

theorem caWin_sub_cnWin_ctrl (B bits CT FL : Nat) :
    ∀ q, caWin B bits CT q → cnWin B bits CT FL q := by
  intro q hq
  rcases hq with hq | hq
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)

theorem cxWin_sub_cnWin (B bits CT FL : Nat) :
    ∀ q, (q = CT ∨ q = FL) → cnWin B bits CT FL q := by
  intro q hq
  exact Or.inr hq

theorem cnAct_local (B N C CT FL bits : Nat) (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL) :
    WindowLocal (cnWin B bits CT FL) (cnAct B N C CT FL bits) := by
  have h := WindowLocal.comp
    ((caAct_local B C CT bits hCTout).mono (caWin_sub_cnWin_ctrl B bits CT FL))
    (WindowLocal.comp ((cmpAct_local B N FL bits).mono (caWin_sub_cnWin B bits CT FL))
      (WindowLocal.comp
        ((caAct_local B (2^bits - N) FL bits hFLout).mono (caWin_sub_cnWin B bits CT FL))
        (WindowLocal.comp (tcAct_local B C CT FL bits hCTout)
          ((WindowLocal.cnot CT FL).mono (cxWin_sub_cnWin B bits CT FL)))))
  exact h

/-! ## §2  the loop body and the loop, as circuits -/

/-- iteration `k` of `modMulConst`'s `for`: the parsed `cAddModN` call, lowered
    (`cAddModN_lower_G` — the `if C = 0` guard is the parse's). -/
noncomputable def mcCell (dim bits N a k : Nat) : BaseCom dim :=
  if (a * 2^k) % N = 0 then Com.cskip
  else cnCom dim bits 2 N ((a * 2^k) % N) (2 + (2*bits + 1) + k) 1

/-- the lowered `for` (`toBaseCom_unrollAsc`'s shape). -/
noncomputable def mcLoop (dim bits N a : Nat) : BaseCom dim :=
  (List.range bits).foldl (fun acc k => Com.useq acc (mcCell dim bits N a k)) Com.cskip

theorem mcCell_eq_gateCom (dim bits N a k : Nat) :
    mcCell dim bits N a k = gateCom dim (modmult_step_gate bits N a k) := by
  unfold mcCell cnCom modmult_step_gate sqir_style_controlledModAddConst_gate mult_control_idx
  by_cases h : (a * 2^k) % N = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; exact cAddModN_com_eq_gateCom dim bits 2 N _ _ 1

theorem mcLoop_eq_gateCom (dim bits N a : Nat) :
    mcLoop dim bits N a = gateCom dim (modmult_const_gate bits N a) := by
  unfold mcLoop
  simp only [mcCell_eq_gateCom]
  exact prefixFold_eq_gateCom dim bits N a bits

/-! ## §3  the caller's cells: `mmCells` -/

/-- the `modMulConst` writer as a cell list (writer order): wires `0,1,2`, the odd band
    (accumulator `acc`), the even band (`0`), the `u` band. -/
def mmCells (bits acc u : Nat) : List (Nat × Bool) :=
  [(0, false)] ++ [(1, false)] ++ [(2, false)]
    ++ (List.range bits).map (fun i => (3 + 2*i, Nat.testBit acc i))
    ++ (List.range bits).map (fun i => (4 + 2*i, false))
    ++ (List.range bits).map (fun i => (2*bits + 3 + 1*i, Nat.testBit u i))

theorem mem_mmCells (bits acc u : Nat) (p : Nat × Bool) :
    p ∈ mmCells bits acc u ↔
      p = (0, false)
      ∨ p = (1, false)
      ∨ p = (2, false)
      ∨ (∃ i, i < bits ∧ (3 + 2*i, Nat.testBit acc i) = p)
      ∨ (∃ i, i < bits ∧ (4 + 2*i, false) = p)
      ∨ (∃ i, i < bits ∧ (2*bits + 3 + 1*i, Nat.testBit u i) = p) := by
  simp only [mmCells, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, or_assoc]

theorem mmCells_dim (bits acc u dim : Nat) (hdim : 3*bits + 3 ≤ dim) :
    ∀ p ∈ mmCells bits acc u, p.1 < dim := by
  rintro ⟨w, b⟩ hp
  simp only [mem_mmCells, Prod.mk.injEq] at hp
  change w < dim
  rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ <;>
    omega

theorem mmCells_consistent (bits acc u : Nat) : Consistent (mmCells bits acc u) := by
  rintro ⟨w, b⟩ hp ⟨w', b'⟩ hq hpq
  simp only [mem_mmCells, Prod.mk.injEq] at hp hq
  change w = w' at hpq
  change b = b'
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩
    | ⟨i, hi, h1, h2⟩ <;>
  rcases hq with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨j, hj, g1, g2⟩ | ⟨j, hj, g1, g2⟩
    | ⟨j, hj, g1, g2⟩ <;>
  subst h2 <;> subst g2 <;>
  first | rfl | (exfalso; omega) | (rw [show i = j by omega])

/-- decode the parsed `modMulConst` writer (accumulator expression `val`) into `mmCells`. -/
theorem mm_cells (F : Nat) (cc : Ctx) (bits ju w : Nat) (val : SExpr)
    (hval : toN (SExpr.evalF shDefs F cc val) = w)
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ))
    (hb1 : 1 ≤ bits) :
    writerCells shDefs F cc (mcWv val) = mmCells bits w ju := by
  have hn := valN_var shDefs F cc "bits" bits hnc
  rw [mcWv]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs F cc false _ 0 (wires_one_q shDefs F cc _ 0 (valN_lit _ _ _ _)),
      cellsEq_ketConst_one shDefs F cc false _ 1 (wires_one_q shDefs F cc _ 1 (valN_lit _ _ _ _)),
      cellsEq_ketConst_one shDefs F cc false _ 2 (wires_one_q shDefs F cc _ 2 (valN_lit _ _ _ _)),
      cellsEq_ketE_stride shDefs F cc _ _ 3 2 bits w (wires_mc_odd shDefs F cc bits hn hb1) hval,
      cellsEq_ketConst_stride shDefs F cc false _ 4 2 bits (wires_mc_even shDefs F cc bits hn hb1),
      cellsEq_ketE_stride shDefs F cc _ _ (2*bits+3) 1 bits ju (wires_mc_u shDefs F cc bits hn)
        (valN_toN (valN_var shDefs F cc "u" ju huc))]
  rfl

/-! ## §4  the window of iteration `k` inside `mmCells` -/

/-- the callee's pre-cells (window at `CT_k = 2+(2·bits+1)+k`, flag `1`, base `2`) are caller cells. -/
theorem mm_pre (bits acc u k : Nat) (hk : k < bits) :
    ∀ p ∈ cnCells 2 bits 1 (2 + (2*bits + 1) + k) acc 0 false (Nat.testBit u k),
      p ∈ mmCells bits acc u := by
  rintro ⟨w, b⟩ hp
  simp only [mem_cnCells, mem_mmCells, Prod.mk.injEq] at hp ⊢
  rcases hp with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, by omega, h2⟩)))
  · rw [Nat.zero_testBit] at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, by omega, h2⟩))))
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, by omega, h2.symm⟩))))

/-- a caller cell inside the window is a callee post-cell. -/
theorem mm_post (bits acc u k : Nat) (hk : k < bits) :
    ∀ p ∈ mmCells bits acc u, cnWin 2 bits (2 + (2*bits + 1) + k) 1 p.1 →
      p ∈ cnCells 2 bits 1 (2 + (2*bits + 1) + k) acc 0 false (Nat.testBit u k) := by
  rintro ⟨w, b⟩ hp hw
  change (2 ≤ w ∧ w < 2 + 2*bits + 1) ∨ w = 2 + (2*bits + 1) + k ∨ w = 1 at hw
  simp only [mem_cnCells, mem_mmCells, Prod.mk.injEq] at hp ⊢
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩
    | ⟨i, hi, h1, h2⟩
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨i, hi, by omega, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by omega, by rw [Nat.zero_testBit]; exact h2⟩))
  · rcases hw with ⟨_, h⟩ | h | h
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by rw [show k = i by omega]; exact h2.symm⟩)))
    · exfalso; omega

/-- a caller cell outside the window is unchanged by the iteration (whatever the accumulator did). -/
theorem mm_frame (bits acc acc' u k : Nat) (hk : k < bits) :
    ∀ p ∈ mmCells bits acc' u, ¬ cnWin 2 bits (2 + (2*bits + 1) + k) 1 p.1 →
      p ∈ mmCells bits acc u := by
  rintro ⟨w, b⟩ hp hw
  change ¬ ((2 ≤ w ∧ w < 2 + 2*bits + 1) ∨ w = 2 + (2*bits + 1) + k ∨ w = 1) at hw
  simp only [mem_mmCells, Prod.mk.injEq] at hp ⊢
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩
    | ⟨i, hi, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, h1, h2⟩))))

/-! ## §5  a `cAddModN`-shaped callee through the window `cnWin`, with a frame -/

theorem step_cnWin_frame (dim : Nat) (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (B bits FL CT v v' : Nat) (fl fl' ct ct' : Bool)
    (L M : List (Nat × Bool)) (hloc : WindowLocal (cnWin B bits CT FL) π)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ cnCells B bits FL CT v 0 fl ct, p ∈ L)
    (hM : ∀ p ∈ M, cnWin B bits CT FL p.1 → p ∈ cnCells B bits FL CT v' 0 fl' ct')
    (hpostF : ∀ p ∈ M, ¬ cnWin B bits CT FL p.1 → p ∈ L)
    (g0 : BasisFn) (hg0 : ∀ p ∈ cnCells B bits FL CT v 0 fl ct, g0 p.1 = p.2)
    (hMc : ∀ p ∈ cnCells B bits FL CT v' 0 fl' ct', π g0 p.1 = p.2) :
    CellStep dim C L M := by
  refine CellStep.ofCallCells C π hpair (cnWin B bits CT FL) hloc L M
    (cnCells B bits FL CT v 0 fl ct) (cnCells B bits FL CT v' 0 fl' ct') g0 hLdim hMdim
    ?_ hpre hg0 hMc hM hpostF
  intro q hq
  rcases hq with ⟨h1, h2⟩ | hq | hq
  · obtain ⟨p, hp, hpq⟩ := block_wire_cell B bits FL v fl q h1 h2
    exact ⟨p, List.mem_append.2 (Or.inl hp), hpq⟩
  · exact ⟨(CT, ct), (mem_cnCells B bits FL CT v 0 fl ct _).2
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hq.symm⟩
  · exact ⟨(FL, fl), (mem_cnCells B bits FL CT v 0 fl ct _).2
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hq.symm⟩

/-! ## §6  THE LINK — iteration `k` from the `cAddModN` row -/

/-- ★★★ iteration `k` of the loop, on the caller's cells, BY THE `cAddModN` ROW (`cAddModN_from_chain`)
    read through the window `cnWin 2 bits CT_k 1`.  `jd` is the control bit as a number
    (`Nat.testBit jd 0 = Nat.testBit u k`), the callee's second binder `d < 2`. -/
theorem cAddModN_link (F : Nat) (cc : Ctx) (dim bits N a k acc u jd : Nat)
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hNc : cc.lookupVar "N" = (N : ℂ))
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hdim : 3*bits + 3 ≤ dim)
    (hk : k < bits) (hC0 : 0 < (a * 2^k) % N) (hacc : acc < N)
    (hjd2 : jd < 2) (hjdk : Nat.testBit jd 0 = Nat.testBit u k) :
    CellStep dim (cnCom dim bits 2 N ((a * 2^k) % N) (2 + (2*bits + 1) + k) 1)
      (mmCells bits acc u) (mmCells bits ((acc + jd * ((a * 2^k) % N)) % N) u) := by
  set C := (a * 2^k) % N with hC
  set CT := 2 + (2*bits + 1) + k with hCT
  have hCN : C < N := Nat.mod_lt _ hN0
  have hctd : CT < dim := by omega
  have hfd : (1 : Nat) < dim := by omega
  have hdim' : 2 + 2*bits + 1 ≤ dim := by omega
  have hCTout : CT < 2 ∨ 2 + 2*bits + 1 ≤ CT := Or.inr (by omega)
  have hFLout : (1 : Nat) < 2 ∨ 2 + 2*bits + 1 ≤ 1 := Or.inl (by omega)
  have hne : CT ≠ 1 := by omega
  -- the callee's own context: `cAddModN(bits, 2, N, C, CT, 1)`
  set ccK := (((cc.withVar "base" ((2 : Nat) : ℂ)).withVar "cst" ((C : Nat) : ℂ)).withVar "ctrl"
    ((CT : Nat) : ℂ)).withVar "flag" ((1 : Nat) : ℂ) with hccK
  have hncK : ccK.lookupVar "bits" = (bits : ℂ) := by
    rw [hccK]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hNcK : ccK.lookupVar "N" = (N : ℂ) := by
    rw [hccK]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hbcK : ccK.lookupVar "base" = ((2 : Nat) : ℂ) := by
    rw [hccK]; simp [Ctx.withVar, Ctx.lookupVar]
  have hCcK : ccK.lookupVar "cst" = ((C : Nat) : ℂ) := by
    rw [hccK]; simp [Ctx.withVar, Ctx.lookupVar]
  have hctcK : ccK.lookupVar "ctrl" = ((CT : Nat) : ℂ) := by
    rw [hccK]; simp [Ctx.withVar, Ctx.lookupVar]
  have hfcK : ccK.lookupVar "flag" = ((1 : Nat) : ℂ) := by rw [hccK]; rfl
  have hpair := cnCom_pair dim bits 2 N C CT 1 hctd hfd hdim' hCTout hFLout hne
  have hm := specTriple_meets (wpre := cnW (.var "u"))
    (wpost := cnW (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N")))
    cAddModN_assumes rfl rfl cAddModN_ensures rfl rfl hpair
    (cAddModN_from_chain F ccK dim bits 2 N C CT 1 hncK hbcK hNcK hCcK hctcK hfcK hN0 h2N hC0 hCN
      hCTout hFLout hne hdim' hctd hfd)
  rw [cAddModN_binders] at hm
  have hacc' : acc < toN (SExpr.evalF shDefs F ccK (SExpr.var "N")) := by
    rw [valN_toN (valN_var shDefs F ccK "N" N hNcK)]; exact hacc
  have hjd' : jd < toN (SExpr.evalF shDefs F (ccK.withVar "u" ((acc : Nat) : ℂ)) (SExpr.lit 2)) := by
    rw [valN_toN (valN_lit shDefs F _ 2)]; exact hjd2
  set cc3 := (ccK.withVar "u" ((acc : Nat) : ℂ)).withVar "d" ((jd : Nat) : ℂ) with hcc3
  have hbc3 : cc3.lookupVar "base" = ((2 : Nat) : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hbcK
  have hnc3 : cc3.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hncK
  have hNc3 : cc3.lookupVar "N" = (N : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hNcK
  have hCc3 : cc3.lookupVar "cst" = ((C : Nat) : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hCcK
  have hctc3 : cc3.lookupVar "ctrl" = ((CT : Nat) : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hctcK
  have hfc3 : cc3.lookupVar "flag" = ((1 : Nat) : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hfcK
  have huc3 : cc3.lookupVar "u" = ((acc : Nat) : ℂ) := by
    rw [hcc3]; simp [Ctx.withVar, Ctx.lookupVar]
  have hdc3 : cc3.lookupVar "d" = ((jd : Nat) : ℂ) := by rw [hcc3]; rfl
  have hm' : (∀ p ∈ writerCells shDefs F cc3
        (cnW (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N"))),
        p.1 < dim) →
      ∀ p ∈ writerCells shDefs F cc3
        (cnW (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N"))),
        cnAct 2 N C CT 1 bits (basisOf shDefs F cc3 (cnW (.var "u")) (fun _ => false)) p.1 = p.2 :=
    hm acc hacc' jd hjd'
  have hAc := cn_cells F cc3 2 bits 1 CT jd acc (.var "u")
    (valN_toN (valN_var shDefs F cc3 "u" acc huc3)) hbc3 hnc3 hfc3 hctc3 hdc3
  have hEc := cn_cells F cc3 2 bits 1 CT jd ((acc + jd*C) % N) _
    (valN_toN (valN_mod _ _ _ _ _ (acc + jd*C) N
      (valN_add _ _ _ _ _ acc (jd*C) (valN_var _ _ _ _ _ huc3)
        (valN_mul _ _ _ _ _ jd C (valN_var _ _ _ _ _ hdc3) (valN_var _ _ _ _ _ hCc3)))
      (valN_var _ _ _ _ _ hNc3) hN0))
    hbc3 hnc3 hfc3 hctc3 hdc3
  rw [hEc] at hm'
  have hm'' := hm' (cnCells_dim 2 bits 1 CT ((acc + jd*C) % N) 0 _ _ dim hdim' hfd hctd)
  rw [hjdk] at hm'' hAc
  refine step_cnWin_frame dim _ _ hpair 2 bits 1 CT acc ((acc + jd*C) % N) false false _ _ _ _
    (cnAct_local 2 N C CT 1 bits hCTout hFLout)
    (mmCells_dim bits acc u dim hdim) (mmCells_dim bits _ u dim hdim)
    (mm_pre bits acc u k hk) (mm_post bits _ u k hk) (mm_frame bits acc _ u k hk)
    (basisOf shDefs F cc3 (cnW (.var "u")) (fun _ => false)) ?_ hm''
  rw [← hAc]
  exact basisOf_meets shDefs F cc3 (cnW (.var "u")) rfl
    (by rw [hAc]; exact cnCells_consistent 2 bits 1 CT acc 0 false _ hFLout hCTout hne)
    (fun _ => false)

/-! ## §7  THE ROW — `modMulConst` from the `cAddModN` row and the loop rule -/

/-- ★★★★★★ **`modMulConst` FROM THE CHAIN.**  Same block as `modMulConst_correct`, the circuit
    written as the lowered `for` (`mcLoop`); the proof cites `cAddModN_from_chain` once per
    iteration through `CellStep.range`, the number lemma `mmAcc_step`, and NOTHING about the
    stages' circuits beyond their locality and well-typedness.  The precondition
    `∀ w < bits, 0 < (a·2^w) mod N` is the parsed `requires` conjunct that the callee's `0 < cst`
    needs. -/
theorem modMulConst_from_chain (F : Nat) (c : Ctx) (dim bits N a : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hcst : ∀ w, w < bits → 0 < (a * 2^w) % N) (hdim : 3*bits + 3 ≤ dim) :
    specTriple shModMulConstReq shDefs F c dim (mcLoop dim bits N a) := by
  refine specTriple_of_cellStep (wpre := mcWv (.var "v")) (wpost := mcWv mcEnsE)
    modMulConst_assumes rfl rfl modMulConst_ensures rfl rfl ?_
  rw [modMulConst_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hccx
  have hnc' : cc.lookupVar "bits" = (bits : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hNc' : cc.lookupVar "N" = (N : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hac' : cc.lookupVar "a" = (a : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac
  have huc' : cc.lookupVar "u" = ((ju : Nat) : ℂ) := by
    rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar]
  have hvc' : cc.lookupVar "v" = ((jv : Nat) : ℂ) := by rw [hccx]; rfl
  have hjuP : ju < 2^bits := by
    rwa [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnc))] at hju
  have hjvN : jv < N := by
    rwa [valN_toN (valN_var _ _ _ _ N
      (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))] at hjv
  have hens : toN (SExpr.evalF shDefs F cc mcEnsE) = (jv + a * ju) % N :=
    valN_toN (valN_mod _ _ _ _ _ (jv + a*ju) N
      (valN_add _ _ _ _ _ jv (a*ju) (valN_var _ _ _ _ _ hvc')
        (valN_mul _ _ _ _ _ a ju (valN_var _ _ _ _ _ hac') (valN_var _ _ _ _ _ huc')))
      (valN_var _ _ _ _ _ hNc') hN0)
  show (∀ p ∈ writerCells shDefs F cc (mcWv (.var "v")), p.1 < dim)
    ∧ Consistent (writerCells shDefs F cc (mcWv (.var "v")))
    ∧ CellStep dim _ (writerCells shDefs F cc (mcWv (.var "v")))
        (writerCells shDefs F cc (mcWv mcEnsE))
  rw [mm_cells F cc bits ju jv (.var "v") (valN_toN (valN_var shDefs F cc "v" jv hvc')) hnc' huc' hb1,
      mm_cells F cc bits ju ((jv + a * ju) % N) mcEnsE hens hnc' huc' hb1]
  refine ⟨mmCells_dim bits jv ju dim hdim, mmCells_consistent bits jv ju, ?_⟩
  -- ── THE LOOP: invariant after `k` iterations = `(v + a·(u mod 2^k)) mod N` ──
  have hloop : CellStep dim (mcLoop dim bits N a)
      (mmCells bits ((jv + a * (ju % 2^0)) % N) ju)
      (mmCells bits ((jv + a * (ju % 2^bits)) % N) ju) :=
    CellStep.range (mcCell dim bits N a)
      (fun k => mmCells bits ((jv + a * (ju % 2^k)) % N) ju) bits
      (fun k hk => by
        show CellStep dim (mcCell dim bits N a k)
          (mmCells bits ((jv + a * (ju % 2^k)) % N) ju)
          (mmCells bits ((jv + a * (ju % 2^(k+1))) % N) ju)
        have h := cAddModN_link F cc dim bits N a k ((jv + a * (ju % 2^k)) % N) ju
          (Nat.testBit ju k).toNat hnc' hNc' hN0 h2N hdim hk (hcst k hk) (Nat.mod_lt _ hN0)
          (toNat_lt_two _) (testBit_toNat_zero _)
        rw [mmAcc_step] at h
        unfold mcCell
        rw [if_neg (Nat.pos_iff_ne_zero.mp (hcst k hk))]
        exact h)
  rw [mmAcc_zero N a jv ju hjvN, mmAcc_last N a jv ju bits hjuP] at hloop
  exact hloop

/-- ★★★★★★ the same statement as `modMulConst_correct` — the circuit is
    `gateCom dim (modmult_const_gate bits N a)` — proved from the chain. -/
theorem modMulConst_from_chain_gate (F : Nat) (c : Ctx) (dim bits N a : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hcst : ∀ w, w < bits → 0 < (a * 2^w) % N) (hdim : 3*bits + 3 ≤ dim) :
    specTriple shModMulConstReq shDefs F c dim (gateCom dim (modmult_const_gate bits N a)) := by
  rw [← mcLoop_eq_gateCom]
  exact modMulConst_from_chain F c dim bits N a hnc hNc hac hb1 hN0 h2N hcst hdim

#verify_clean FormalRV.QParamSpec.CorpusShor.testBit_toNat_eq
#verify_clean FormalRV.QParamSpec.CorpusShor.mmAcc_step
#verify_clean FormalRV.QParamSpec.CorpusShor.testBit_toNat_zero
#verify_clean FormalRV.QParamSpec.CorpusShor.toNat_lt_two
#verify_clean FormalRV.QParamSpec.CorpusShor.mmAcc_zero
#verify_clean FormalRV.QParamSpec.CorpusShor.mmAcc_last
#verify_clean FormalRV.QParamSpec.CorpusShor.cnCom_pair
#verify_clean FormalRV.QParamSpec.CorpusShor.caWin_sub_cnWin_ctrl
#verify_clean FormalRV.QParamSpec.CorpusShor.cxWin_sub_cnWin
#verify_clean FormalRV.QParamSpec.CorpusShor.cnAct_local
#verify_clean FormalRV.QParamSpec.CorpusShor.mcCell_eq_gateCom
#verify_clean FormalRV.QParamSpec.CorpusShor.mcLoop_eq_gateCom
#verify_clean FormalRV.QParamSpec.CorpusShor.mem_mmCells
#verify_clean FormalRV.QParamSpec.CorpusShor.mmCells_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.mmCells_consistent
#verify_clean FormalRV.QParamSpec.CorpusShor.mm_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.mm_pre
#verify_clean FormalRV.QParamSpec.CorpusShor.mm_post
#verify_clean FormalRV.QParamSpec.CorpusShor.mm_frame
#verify_clean FormalRV.QParamSpec.CorpusShor.step_cnWin_frame
#verify_clean FormalRV.QParamSpec.CorpusShor.cAddModN_link
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain_gate

end FormalRV.QParamSpec.CorpusShor
