/-
  FormalRV.Audit.Vanilla.ChainModMulInPlace —
  ★★★★★★★★ **THE FIFTH LINK: `modMulConst(bits,N,a) ⨾ swapAccMult(bits) ⨾ modMulConst(bits,N,(N−ainv) mod N)`
  IS THE `modMulInPlace` ROW — BY THE `modMulConst` ROW (TWICE) AND THE `swapAccMult` ROW.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  `modMulInPlace_correct` (`Audit/Textbook/Proof.lean`) proves the `modMulInPlace` block for
  `gateCom dim (modmult_inplace_candidate bits N a ainv)` by transplanting the `Arithmetic/`
  state lemma `modmult_inplace_candidate_state_eq`.  It cites NOTHING about the `modMulConst`
  or `swapAccMult` rows.

  This file proves the SAME `(block, circuit)` obligation — `modMulInPlace_from_chain_gate` — from
    • `modMulConst_from_chain`  (the `modMulConst` row, itself chained four links deep),
    • `swapAccMult_correct`     (the `swapAccMult` row, a LEAF proved from its parse),
    • `CellStep.seq`            (sequencing on cells) and `CellStep.ofCallCells` (the call rule),
  and number lemmas about the two constants (`cst_pos_of_coprime`, `mip_uncompute`).

  ── THE SHAPE ────────────────────────────────────────────────────────────────
  The body is three calls on the WHOLE `modMulConst` layout `[0, 3·bits+3)`: wires `0,1,2`,
  the odd band (accumulator), the even band (junk), the `u` band.  On cells:
      mmCells bits 0 u  ─modMulConst(a)─▶  mmCells bits ((a·u) mod N) u
                        ─swapAccMult────▶  mmCells bits u ((a·u) mod N)
                        ─modMulConst(b)─▶  mmCells bits ((u + b·((a·u) mod N)) mod N) ((a·u) mod N)
  with `b = (N − ainv) mod N`, and `mip_uncompute` says the last accumulator is `0` — because
  `a·ainv ≡ 1 (mod N)` (the parsed `requires` of `modMulInPlace`).

  ── ⚠ THE FINDING: THE CALLERS' `requires` DO NOT ENTAIL THE CALLEE'S ─────────
  `modMulConst`'s parsed `requires` has the conjunct `∀ w < bits, 0 < (a·2^w) mod N` (the `if C = 0`
  guard in the loop body needs it).  `modMulInPlace`'s parsed `requires` does NOT imply it: with
  `a` a unit mod `N`, `(a·2^w) mod N = 0 ⟺ N ∣ 2^w ⟺ N = 2^j` for some `j ≤ w`, and `N = 2`,
  `a = ainv = 1`, `bits = 2` satisfies every `modMulInPlace` conjunct.  So this row carries the
  EXTRA hypothesis `hnp : ∀ j, N ≠ 2^j` (N odd suffices), from which BOTH constants' conjuncts
  follow by `cst_pos_of_coprime`.  The legacy `modMulInPlace_correct` needs no such hypothesis —
  its circuit lemma never runs through `modMulConst`'s spec.  `hnp` must be carried upward
  (`modMulMCP`, `shor`) and surfaced at the top-level theorem.

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.Vanilla.ChainModMulInPlace`
-/
import FormalRV.Audit.Textbook.Semantic.Composition.ChainModMulConst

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

/-! ## §0  the arithmetic of the two constants -/

/-- ★ the `modMulConst` conjunct `0 < (a·2^w) mod N` holds for a unit `a` iff `N` is not a power of
    two — this is the hypothesis the callers' `requires` do not supply. -/
theorem cst_pos_of_coprime (N a w : Nat) (hcop : Nat.Coprime a N)
    (hnp : ∀ j, N ≠ 2^j) : 0 < (a * 2^w) % N := by
  rcases Nat.eq_zero_or_pos ((a * 2^w) % N) with h | h
  · exfalso
    have hdvd : N ∣ a * 2^w := Nat.dvd_of_mod_eq_zero h
    have h2 : N ∣ 2^w := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
    exact hnp k hk
  · exact h

theorem coprime_of_inv (N a ainv : Nat) (hN : 1 < N) (hinv : (a * ainv) % N = 1) :
    Nat.Coprime a N :=
  Nat.coprime_of_mul_modEq_one ainv
    (by show (a * ainv) % N = 1 % N; rw [hinv, Nat.mod_eq_of_lt hN])

theorem coprime_inv_of_inv (N a ainv : Nat) (hN : 1 < N) (hinv : (a * ainv) % N = 1) :
    Nat.Coprime ainv N :=
  coprime_of_inv N ainv a hN (by rw [Nat.mul_comm]; exact hinv)

theorem ainv_lt (N a ainv : Nat) (hN0 : 0 < N) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1) :
    ainv < N := by
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso; subst h; rw [Nat.mul_mod_left] at hinv; exact absurd hinv (by omega)

theorem N_gt_one (N a ainv : Nat) (hN0 : 0 < N) (hinv : (a * ainv) % N = 1) : 1 < N := by
  match N, hN0, hinv with
  | 0, h0, _ => exact absurd h0 (by omega)
  | 1, _, h => exact absurd h (by rw [Nat.mod_one]; omega)
  | n+2, _, _ => omega

theorem negInv_mod (N ainv : Nat) (h0 : 0 < ainv) (hlt : ainv < N) : (N - ainv) % N = N - ainv :=
  Nat.mod_eq_of_lt (by omega)

/-- the second constant `(N − ainv) mod N` is a unit too. -/
theorem coprime_negInv (N a ainv : Nat) (hN0 : 0 < N) (h0 : 0 < ainv) (hle : ainv ≤ N)
    (hinv : (a * ainv) % N = 1) : Nat.Coprime ((N - ainv) % N) N := by
  rw [negInv_mod N ainv h0 (ainv_lt N a ainv hN0 hle hinv)]
  exact (Nat.coprime_self_sub_left hle).mpr
    (coprime_inv_of_inv N a ainv (N_gt_one N a ainv hN0 hinv) hinv)

/-- ★ the uncompute: `u + ((N − ainv) mod N)·((a·u) mod N) ≡ 0 (mod N)` when `a·ainv ≡ 1`. -/
theorem mip_uncompute (N a ainv u : Nat) (hN0 : 0 < N) (hle : ainv ≤ N)
    (hinv : (a * ainv) % N = 1) (hu : u < N) :
    (u + ((N - ainv) % N) * ((a * u) % N)) % N = 0 := by
  have h1 : (u + ((N - ainv) % N) * ((a * u) % N)) % N = (u + (N - ainv) * (a * u)) % N := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : (N - ainv) * (a * u) + ainv * (a * u) = N * (a * u) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have h3 : (ainv * (a * u)) % N = u := by
    rw [show ainv * (a * u) = (a * ainv) * u by ring, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod,
      Nat.mod_eq_of_lt hu]
  have h4 : (u + (N - ainv) * (a * u) + ainv * (a * u)) % N = u := by
    rw [Nat.add_assoc, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have h5 : ((u + (N - ainv) * (a * u)) % N + u) % N = u := by
    have h6 : ((u + (N - ainv) * (a * u)) % N + ainv * (a * u) % N) % N = u := by
      rw [← Nat.add_mod, h4]
    rw [h3] at h6
    exact h6
  set y := (u + (N - ainv) * (a * u)) % N with hy
  have hyN : y < N := Nat.mod_lt _ hN0
  by_contra hne
  have hy0 : 0 < y := Nat.pos_of_ne_zero hne
  rcases Nat.lt_or_ge (y + u) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h5; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h5; omega

/-! ## §1  the circuit: three calls in sequence -/

/-- the lowered `swapAccMult(bits)` body (`swapAccMult_lower_G`). -/
noncomputable def swapLoop (dim bits : Nat) : BaseCom dim :=
  (List.range bits).foldl (fun acc s => Com.useq acc (swapCom dim (saA s) (saB bits s))) Com.cskip

theorem swapLoop_eq_gateCom (dim bits : Nat) :
    swapLoop dim bits = gateCom dim (modmult_swap_acc_mult bits) := by
  unfold swapLoop
  exact swapFold_eq_gateCom dim bits bits

/-- the lowered `modMulInPlace(bits, N, a, ainv)` body: `modMulConst(a) ⨾ swapAccMult ⨾ modMulConst(b)`. -/
noncomputable def inPlaceCom (dim bits N a ainv : Nat) : BaseCom dim :=
  Com.useq (mcLoop dim bits N a)
    (Com.useq (swapLoop dim bits) (mcLoop dim bits N ((N - ainv) % N)))

theorem inPlaceCom_eq_gateCom (dim bits N a ainv : Nat) :
    inPlaceCom dim bits N a ainv = gateCom dim (modmult_inplace_candidate bits N a ainv) := by
  unfold inPlaceCom
  rw [mcLoop_eq_gateCom, mcLoop_eq_gateCom, swapLoop_eq_gateCom]
  rfl

/-! ## §2  pair channels and locality of the three callees -/

/-- a gate well-typed at `d` acts within `[0, d)`. -/
theorem gWithin_of_wellTyped (d : Nat) : ∀ g : Gate, Gate.WellTyped d g → gWithin 0 d g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; exact ⟨Nat.zero_le _, h⟩
  | CX c t => intro h; exact ⟨⟨Nat.zero_le _, h.1⟩, ⟨Nat.zero_le _, h.2.1⟩⟩
  | CCX a b c =>
      intro h; exact ⟨⟨Nat.zero_le _, h.1⟩, ⟨Nat.zero_le _, h.2.1⟩, ⟨Nat.zero_le _, h.2.2.1⟩⟩
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

theorem mcLoop_pair (dim bits N a : Nat) (hb1 : 1 ≤ bits) (hdim : 3*bits + 3 ≤ dim) :
    IsPairChannel dim (mcLoop dim bits N a) (Gate.applyNat (modmult_const_gate bits N a)) := by
  rw [mcLoop_eq_gateCom]
  exact IsPairChannel.gateCom dim _
    (modmult_prefix_gate_wellTyped_tight bits N a dim hb1 hdim bits (le_refl _))

theorem mcLoop_local (bits N a : Nat) (hb1 : 1 ≤ bits) :
    WindowLocal (fun q => 0 ≤ q ∧ q < 3*bits + 3) (Gate.applyNat (modmult_const_gate bits N a)) :=
  WindowLocal.applyNat 0 (3*bits + 3) _
    (gWithin_of_wellTyped (3*bits + 3) _
      (modmult_prefix_gate_wellTyped_tight bits N a (3*bits + 3) hb1 (le_refl _) bits (le_refl _)))

theorem swapLoop_pair (dim bits : Nat) (hb1 : 1 ≤ bits) (hdim : 3*bits + 3 ≤ dim) :
    IsPairChannel dim (swapLoop dim bits) (Gate.applyNat (modmult_swap_acc_mult bits)) := by
  rw [swapLoop_eq_gateCom]
  exact IsPairChannel.gateCom dim _
    (modmult_swap_acc_mult_wellTyped_tight bits dim hb1 hdim bits (le_refl _))

theorem swapLoop_local (bits : Nat) (hb1 : 1 ≤ bits) :
    WindowLocal (fun q => 0 ≤ q ∧ q < 3*bits + 3) (Gate.applyNat (modmult_swap_acc_mult bits)) :=
  WindowLocal.applyNat 0 (3*bits + 3) _
    (gWithin_of_wellTyped (3*bits + 3) _
      (modmult_swap_acc_mult_wellTyped_tight bits (3*bits + 3) hb1 (le_refl _) bits (le_refl _)))

/-! ## §3  the cells: `mmCells` covers the whole window; the two other writers decode into it -/

/-- every wire of `[0, 3·bits+3)` carries a cell of `mmCells`. -/
theorem mmCells_covers (bits v u : Nat) :
    ∀ q, q < 3*bits + 3 → ∃ p ∈ mmCells bits v u, p.1 = q := by
  intro q hq
  rcases Nat.lt_or_ge q 3 with h3 | h3
  · interval_cases q
    · exact ⟨(0, false), (mem_mmCells _ _ _ _).mpr (Or.inl rfl), rfl⟩
    · exact ⟨(1, false), (mem_mmCells _ _ _ _).mpr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨(2, false), (mem_mmCells _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
  rcases Nat.lt_or_ge q (2*bits + 3) with h2 | h2
  · rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(4 + 2*(k-2), false),
        (mem_mmCells _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k-2, by omega, rfl⟩))))),
        by show 4 + 2*(k-2) = q; omega⟩
    · exact ⟨(3 + 2*(k-1), Nat.testBit v (k-1)),
        (mem_mmCells _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨k-1, by omega, rfl⟩)))),
        by show 3 + 2*(k-1) = q; omega⟩
  · exact ⟨(2*bits + 3 + 1*(q - (2*bits+3)), Nat.testBit u (q - (2*bits+3))),
      (mem_mmCells _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q - (2*bits+3), by omega, rfl⟩))))),
      by show 2*bits + 3 + 1*(q - (2*bits+3)) = q; omega⟩

/-- decode the parsed `modMulInPlace` writer (`u` band expression `val`, accumulator `0`). -/
theorem mm0_cells (F : Nat) (cc : Ctx) (bits ju : Nat) (val : SExpr)
    (hval : toN (SExpr.evalF shDefs F cc val) = ju)
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hb1 : 1 ≤ bits) :
    writerCells shDefs F cc (mcW0 val) = mmCells bits 0 ju := by
  have hn := valN_var shDefs F cc "bits" bits hnc
  rw [mcW0]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs F cc false _ 0 (wires_one_q shDefs F cc _ 0 (valN_lit _ _ _ _)),
      cellsEq_ketConst_one shDefs F cc false _ 1 (wires_one_q shDefs F cc _ 1 (valN_lit _ _ _ _)),
      cellsEq_ketConst_one shDefs F cc false _ 2 (wires_one_q shDefs F cc _ 2 (valN_lit _ _ _ _)),
      cellsEq_ketConst_stride shDefs F cc false _ 3 2 bits (wires_mc_odd shDefs F cc bits hn hb1),
      cellsEq_ketConst_stride shDefs F cc false _ 4 2 bits (wires_mc_even shDefs F cc bits hn hb1),
      cellsEq_ketE_stride shDefs F cc _ _ (2*bits+3) 1 bits ju (wires_mc_u shDefs F cc bits hn) hval]
  simp only [mmCells, Nat.zero_testBit]

/-- decode the parsed `swapAccMult` writer (odd band `x`, `u` band `y`) into `mmCells`. -/
theorem sa_cells (F : Nat) (cc : Ctx) (bits w1 w2 : Nat) (x y : SExpr)
    (hx : toN (SExpr.evalF shDefs F cc x) = w1) (hy : toN (SExpr.evalF shDefs F cc y) = w2)
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) (hb1 : 1 ≤ bits) :
    writerCells shDefs F cc (saW x y) = mmCells bits w1 w2 := by
  have hn := valN_var shDefs F cc "bits" bits hnc
  have hb0 : 0 < bits := hb1
  rw [saW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs F cc false _ 0 (wires_one_q shDefs F cc _ 0 (valN_lit _ _ _ _)),
      cellsEq_ketConst_one shDefs F cc false _ 1 (wires_one_q shDefs F cc _ 1 (valN_lit _ _ _ _)),
      cellsEq_ketConst_one shDefs F cc false _ 2 (wires_one_q shDefs F cc _ 2 (valN_lit _ _ _ _)),
      cellsEq_ketE_stride shDefs F cc _ _ 3 2 bits w1 (wires_saOdd F cc bits hb0 hn) hx,
      cellsEq_ketConst_stride shDefs F cc false _ 4 2 bits (wires_saEven F cc bits hb0 hn),
      cellsEq_ketE_stride shDefs F cc _ _ (2*bits+3) 1 bits w2 (wires_saAcc F cc bits hn) hy]
  rfl

/-! ## §4  the full-window call step on `mmCells` -/

/-- ★ a callee that sees the WHOLE layout: the window is `[0, 3·bits+3)`, the callee's pre-cells
    are the caller's cells, and nothing rides as frame (`hpostF` is vacuous). -/
theorem step_mmFull (dim : Nat) (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (bits : Nat)
    (hloc : WindowLocal (fun q => 0 ≤ q ∧ q < 3*bits + 3) π)
    (v u v' u' : Nat) (Mc : List (Nat × Bool)) (g0 : BasisFn)
    (hdim : 3*bits + 3 ≤ dim)
    (hg0 : ∀ p ∈ mmCells bits v u, g0 p.1 = p.2)
    (hMc : ∀ p ∈ Mc, π g0 p.1 = p.2)
    (hM : ∀ p ∈ mmCells bits v' u', p ∈ Mc) :
    CellStep dim C (mmCells bits v u) (mmCells bits v' u') :=
  CellStep.ofCallCells C π hpair (fun q => 0 ≤ q ∧ q < 3*bits + 3) hloc
    (mmCells bits v u) (mmCells bits v' u') (mmCells bits v u) Mc g0
    (mmCells_dim bits v u dim hdim) (mmCells_dim bits v' u' dim hdim)
    (fun q hq => mmCells_covers bits v u q hq.2)
    (fun _ hp => hp) hg0 hMc (fun p hp _ => hM p hp)
    (fun p hp hw =>
      absurd ⟨Nat.zero_le _, mmCells_dim bits v' u' (3*bits + 3) (le_refl _) p hp⟩ hw)

/-! ## §5  THE LINKS — each call from its callee's row -/

/-- ★★★ a `modMulConst(bits, N, A)` call on the caller's cells, BY THE `modMulConst` ROW
    (`modMulConst_from_chain`): accumulator `v ↦ (v + A·u) mod N`, `u` band unchanged. -/
theorem modMulConst_link (F : Nat) (cc : Ctx) (dim bits N A u v : Nat)
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hcst : ∀ w, w < bits → 0 < (A * 2^w) % N) (hdim : 3*bits + 3 ≤ dim)
    (hu : u < 2^bits) (hv : v < N) :
    CellStep dim (mcLoop dim bits N A) (mmCells bits v u) (mmCells bits ((v + A*u) % N) u) := by
  -- the callee's own context: `modMulConst(bits, N, A)`
  set ccK := ((cc.withVar "bits" ((bits : Nat) : ℂ)).withVar "N" ((N : Nat) : ℂ)).withVar "a"
    ((A : Nat) : ℂ) with hccK
  have hncK : ccK.lookupVar "bits" = (bits : ℂ) := by
    rw [hccK]; simp [Ctx.withVar, Ctx.lookupVar]
  have hNcK : ccK.lookupVar "N" = (N : ℂ) := by
    rw [hccK]; simp [Ctx.withVar, Ctx.lookupVar]
  have hacK : ccK.lookupVar "a" = (A : ℂ) := by rw [hccK]; rfl
  have hpair := mcLoop_pair dim bits N A hb1 hdim
  have hm := specTriple_meets (wpre := mcWv (.var "v")) (wpost := mcWv mcEnsE)
    modMulConst_assumes rfl rfl modMulConst_ensures rfl rfl hpair
    (modMulConst_from_chain F ccK dim bits N A hncK hNcK hacK hb1 hN0 h2N hcst hdim)
  rw [modMulConst_binders] at hm
  have hu' : u < toN (SExpr.evalF shDefs F ccK (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hncK))]
    exact hu
  have hv' : v < toN (SExpr.evalF shDefs F (ccK.withVar "u" ((u : Nat) : ℂ)) (SExpr.var "N")) := by
    rw [valN_toN (valN_var _ _ _ _ N (by simpa [Ctx.withVar, Ctx.lookupVar] using hNcK))]
    exact hv
  set cc3 := (ccK.withVar "u" ((u : Nat) : ℂ)).withVar "v" ((v : Nat) : ℂ) with hcc3
  have hnc3 : cc3.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hncK
  have hNc3 : cc3.lookupVar "N" = (N : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hNcK
  have hac3 : cc3.lookupVar "a" = (A : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hacK
  have huc3 : cc3.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hcc3]; simp [Ctx.withVar, Ctx.lookupVar]
  have hvc3 : cc3.lookupVar "v" = ((v : Nat) : ℂ) := by rw [hcc3]; rfl
  have hm' : (∀ p ∈ writerCells shDefs F cc3 (mcWv mcEnsE), p.1 < dim) →
      ∀ p ∈ writerCells shDefs F cc3 (mcWv mcEnsE),
        Gate.applyNat (modmult_const_gate bits N A)
          (basisOf shDefs F cc3 (mcWv (.var "v")) (fun _ => false)) p.1 = p.2 :=
    hm u hu' v hv'
  have hAc := mm_cells F cc3 bits u v (.var "v")
    (valN_toN (valN_var shDefs F cc3 "v" v hvc3)) hnc3 huc3 hb1
  have hEc := mm_cells F cc3 bits u ((v + A*u) % N) mcEnsE
    (valN_toN (valN_mod _ _ _ _ _ (v + A*u) N
      (valN_add _ _ _ _ _ v (A*u) (valN_var _ _ _ _ _ hvc3)
        (valN_mul _ _ _ _ _ A u (valN_var _ _ _ _ _ hac3) (valN_var _ _ _ _ _ huc3)))
      (valN_var _ _ _ _ _ hNc3) hN0)) hnc3 huc3 hb1
  rw [hEc] at hm'
  have hm'' := hm' (mmCells_dim bits _ u dim hdim)
  refine step_mmFull dim _ _ hpair bits (mcLoop_local bits N A hb1) v u _ u _
    (basisOf shDefs F cc3 (mcWv (.var "v")) (fun _ => false)) hdim ?_ hm'' (fun p hp => hp)
  rw [← hAc]
  exact basisOf_meets shDefs F cc3 (mcWv (.var "v")) rfl
    (by rw [hAc]; exact mmCells_consistent bits v u) (fun _ => false)

/-- ★★★ a `swapAccMult(bits)` call on the caller's cells, BY THE `swapAccMult` ROW
    (`swapAccMult_correct`, a leaf proved from its parse): the odd band and the `u` band trade. -/
theorem swapAccMult_link (F : Nat) (cc : Ctx) (dim bits u v : Nat)
    (hb1 : 1 ≤ bits) (hdim : 4*bits + 3 ≤ dim)
    (hu : u < 2^bits) (hv : v < 2^bits) :
    CellStep dim (swapLoop dim bits) (mmCells bits v u) (mmCells bits u v) := by
  have hdim3 : 3*bits + 3 ≤ dim := by omega
  -- the callee's own context: `swapAccMult(bits)`
  set ccK := cc.withVar "bits" ((bits : Nat) : ℂ) with hccK
  have hncK : ccK.lookupVar "bits" = (bits : ℂ) := by rw [hccK]; rfl
  have hpair := swapLoop_pair dim bits hb1 hdim3
  have hrow : specTriple shSwapAccMultReq shDefs F ccK dim (swapLoop dim bits) :=
    swapAccMult_correct F ccK dim bits hncK hb1 hdim
  have hm := specTriple_meets (wpre := saW (.var "v") (.var "u"))
    (wpost := saW (.var "u") (.var "v"))
    swapAccMult_assumes rfl rfl swapAccMult_ensures rfl rfl hpair hrow
  rw [swapAccMult_binders] at hm
  have hu' : u < toN (SExpr.evalF shDefs F ccK (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hncK))]
    exact hu
  have hv' : v < toN (SExpr.evalF shDefs F (ccK.withVar "u" ((u : Nat) : ℂ))
      (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hncK)))]
    exact hv
  set cc3 := (ccK.withVar "u" ((u : Nat) : ℂ)).withVar "v" ((v : Nat) : ℂ) with hcc3
  have hnc3 : cc3.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hncK
  have huc3 : cc3.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hcc3]; simp [Ctx.withVar, Ctx.lookupVar]
  have hvc3 : cc3.lookupVar "v" = ((v : Nat) : ℂ) := by rw [hcc3]; rfl
  have hm' : (∀ p ∈ writerCells shDefs F cc3 (saW (.var "u") (.var "v")), p.1 < dim) →
      ∀ p ∈ writerCells shDefs F cc3 (saW (.var "u") (.var "v")),
        Gate.applyNat (modmult_swap_acc_mult bits)
          (basisOf shDefs F cc3 (saW (.var "v") (.var "u")) (fun _ => false)) p.1 = p.2 :=
    hm u hu' v hv'
  have hAc := sa_cells F cc3 bits v u (.var "v") (.var "u")
    (valN_toN (valN_var shDefs F cc3 "v" v hvc3))
    (valN_toN (valN_var shDefs F cc3 "u" u huc3)) hnc3 hb1
  have hEc := sa_cells F cc3 bits u v (.var "u") (.var "v")
    (valN_toN (valN_var shDefs F cc3 "u" u huc3))
    (valN_toN (valN_var shDefs F cc3 "v" v hvc3)) hnc3 hb1
  rw [hEc] at hm'
  have hm'' := hm' (mmCells_dim bits u v dim hdim3)
  refine step_mmFull dim _ _ hpair bits (swapLoop_local bits hb1) v u u v _
    (basisOf shDefs F cc3 (saW (.var "v") (.var "u")) (fun _ => false)) hdim3 ?_ hm''
    (fun p hp => hp)
  rw [← hAc]
  exact basisOf_meets shDefs F cc3 (saW (.var "v") (.var "u")) rfl
    (by rw [hAc]; exact mmCells_consistent bits v u) (fun _ => false)

/-! ## §6  THE ROW — `modMulInPlace` from the three callees' rows -/

/-- ★★★★★★ **`modMulInPlace` FROM THE CHAIN.**  Same block as `modMulInPlace_correct`, the circuit
    written as the three lowered calls (`inPlaceCom`); the proof cites `modMulConst_from_chain`
    twice and `swapAccMult_correct` once through `CellStep.seq`, the number lemma `mip_uncompute`,
    and NOTHING about the stages' circuits beyond their locality and well-typedness.

    ⚠ `hnp : ∀ j, N ≠ 2^j` is NOT a conjunct of the parsed `requires` — it is what the callee
    `modMulConst`'s conjunct `∀ w < bits, 0 < (a·2^w) mod N` needs and the caller does not supply
    (see the file header).  `hinv0 : 0 < ainv` is implied by `hinv` but is taken as a hypothesis
    to keep the number lemmas simple. -/
theorem modMulInPlace_from_chain (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hinv0 : 0 < ainv) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1)
    (hdim : 4*bits + 3 ≤ dim) (hnp : ∀ j, N ≠ 2^j) :
    specTriple shModMulInPlaceReq shDefs F c dim (inPlaceCom dim bits N a ainv) := by
  refine specTriple_of_cellStep (wpre := mcW0 (.var "u"))
    (wpost := mcW0 (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")))
    modMulInPlace_assumes rfl rfl modMulInPlace_ensures rfl rfl ?_
  rw [modMulInPlace_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hnc' : cc.lookupVar "bits" = (bits : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hNc' : cc.lookupVar "N" = (N : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hac' : cc.lookupVar "a" = (a : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac
  have huc' : cc.lookupVar "u" = ((ju : Nat) : ℂ) := by rw [hccx]; rfl
  have hjuN : ju < N := by
    rwa [valN_toN (valN_var shDefs F c "N" N hNc)] at hju
  have hens : toN (SExpr.evalF shDefs F cc
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))) = (a * ju) % N :=
    valN_toN (valN_mod _ _ _ _ _ (a*ju) N
      (valN_mul _ _ _ _ _ a ju (valN_var _ _ _ _ _ hac') (valN_var _ _ _ _ _ huc'))
      (valN_var _ _ _ _ _ hNc') hN0)
  show (∀ p ∈ writerCells shDefs F cc (mcW0 (.var "u")), p.1 < dim)
    ∧ Consistent (writerCells shDefs F cc (mcW0 (.var "u")))
    ∧ CellStep dim _ (writerCells shDefs F cc (mcW0 (.var "u")))
        (writerCells shDefs F cc
          (mcW0 (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))))
  rw [mm0_cells F cc bits ju (.var "u") (valN_toN (valN_var shDefs F cc "u" ju huc')) hnc' hb1,
      mm0_cells F cc bits ((a * ju) % N) _ hens hnc' hb1]
  have hdim3 : 3*bits + 3 ≤ dim := by omega
  refine ⟨mmCells_dim bits 0 ju dim hdim3, mmCells_consistent bits 0 ju, ?_⟩
  -- ── the number facts ──
  have hN1 : 1 < N := N_gt_one N a ainv hN0 hinv
  have hcstA : ∀ w, w < bits → 0 < (a * 2^w) % N :=
    fun w _ => cst_pos_of_coprime N a w (coprime_of_inv N a ainv hN1 hinv) hnp
  have hcstB : ∀ w, w < bits → 0 < (((N - ainv) % N) * 2^w) % N :=
    fun w _ => cst_pos_of_coprime N _ w (coprime_negInv N a ainv hN0 hinv0 hle hinv) hnp
  have hjuP : ju < 2^bits := by omega
  have hauN : (a * ju) % N < N := Nat.mod_lt _ hN0
  have hauP : (a * ju) % N < 2^bits := by omega
  -- ── the three calls ──
  have h1 : CellStep dim (mcLoop dim bits N a) (mmCells bits 0 ju)
      (mmCells bits ((0 + a * ju) % N) ju) :=
    modMulConst_link F cc dim bits N a ju 0 hb1 hN0 h2N hcstA hdim3 hjuP hN0
  rw [Nat.zero_add] at h1
  have h2 : CellStep dim (swapLoop dim bits) (mmCells bits ((a * ju) % N) ju)
      (mmCells bits ju ((a * ju) % N)) :=
    swapAccMult_link F cc dim bits ju ((a * ju) % N) hb1 hdim hjuP hauP
  have h3 : CellStep dim (mcLoop dim bits N ((N - ainv) % N)) (mmCells bits ju ((a * ju) % N))
      (mmCells bits ((ju + ((N - ainv) % N) * ((a * ju) % N)) % N) ((a * ju) % N)) :=
    modMulConst_link F cc dim bits N ((N - ainv) % N) ((a * ju) % N) ju hb1 hN0 h2N hcstB hdim3
      hauP hjuN
  rw [mip_uncompute N a ainv ju hN0 hle hinv hjuN] at h3
  show CellStep dim (Com.useq _ (Com.useq _ _)) _ _
  exact CellStep.seq h1 (CellStep.seq h2 h3)

/-- ★★★★★★ the same statement as `modMulInPlace_correct` — the circuit is
    `gateCom dim (modmult_inplace_candidate bits N a ainv)` — proved from the chain. -/
theorem modMulInPlace_from_chain_gate (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hinv0 : 0 < ainv) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1)
    (hdim : 4*bits + 3 ≤ dim) (hnp : ∀ j, N ≠ 2^j) :
    specTriple shModMulInPlaceReq shDefs F c dim
      (gateCom dim (modmult_inplace_candidate bits N a ainv)) := by
  rw [← inPlaceCom_eq_gateCom]
  exact modMulInPlace_from_chain F c dim bits N a ainv hnc hNc hac hb1 hN0 h2N hinv0 hle hinv
    hdim hnp

#verify_clean FormalRV.QParamSpec.CorpusShor.cst_pos_of_coprime
#verify_clean FormalRV.QParamSpec.CorpusShor.coprime_of_inv
#verify_clean FormalRV.QParamSpec.CorpusShor.coprime_inv_of_inv
#verify_clean FormalRV.QParamSpec.CorpusShor.ainv_lt
#verify_clean FormalRV.QParamSpec.CorpusShor.N_gt_one
#verify_clean FormalRV.QParamSpec.CorpusShor.negInv_mod
#verify_clean FormalRV.QParamSpec.CorpusShor.coprime_negInv
#verify_clean FormalRV.QParamSpec.CorpusShor.mip_uncompute
#verify_clean FormalRV.QParamSpec.CorpusShor.swapLoop_eq_gateCom
#verify_clean FormalRV.QParamSpec.CorpusShor.inPlaceCom_eq_gateCom
#verify_clean FormalRV.QParamSpec.CorpusShor.gWithin_of_wellTyped
#verify_clean FormalRV.QParamSpec.CorpusShor.mcLoop_pair
#verify_clean FormalRV.QParamSpec.CorpusShor.mcLoop_local
#verify_clean FormalRV.QParamSpec.CorpusShor.swapLoop_pair
#verify_clean FormalRV.QParamSpec.CorpusShor.swapLoop_local
#verify_clean FormalRV.QParamSpec.CorpusShor.mmCells_covers
#verify_clean FormalRV.QParamSpec.CorpusShor.mm0_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.sa_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.step_mmFull
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulConst_link
#verify_clean FormalRV.QParamSpec.CorpusShor.swapAccMult_link
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulInPlace_from_chain
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulInPlace_from_chain_gate

end FormalRV.QParamSpec.CorpusShor
