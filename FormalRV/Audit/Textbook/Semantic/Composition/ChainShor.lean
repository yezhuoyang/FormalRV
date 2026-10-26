/-
================================================================================
  ★★★★★★ THE SEVENTH LINK — `shor` FROM THE CHAINED `modMulMCP` ROW
================================================================================
  The legacy `shor` row (`RowClose.shor_correct`) never reads the `modMulMCP` ROW at all: its
  modexp induction (`ModexpInduction.trip_mcpState`) rewrites with the ARITHMETIC-LAYER equation
  `modmult_MCP_gate_apply_encode` (a `Gate.applyNat` fact about the circuit).  So a wrong
  `modMulMCP` spec text would not have broken `shor_correct`.

  This file re-feeds the induction from the CHAINED row `modMulMCP_from_chain_gate`
  (`ChainModMulMCP.lean`), which is proved from the callees' parsed rows all the way down to
  `majChain`/`umaChainRev`:

    §1  THE BRIDGE — the chained row, read back as the gate's basis action on the encoded input
        (`specTriple_meets` + `IsPairChannel.gateCom` + locality outside the block's window).
    §2  the modexp induction, twinned (`_via_chain`) with the bridge in the `trip` slot.
    §3  `shorWorkClean_proved_via_chain`, `shor_correct_via_chain` — the same statements as
        `RowClose`, plus the ONE extra hypothesis `hnp : ∀ j, N ≠ 2^j` the chain needs
        (the callers' parsed `requires` admit `N = 2^j`; `modMulConst`'s does not).

  ⚠ Every `_via_chain` twin has the SAME statement as its legacy original, plus `hnp`.
  ⚠ `0 < ainv` is NOT threaded to the top: the per-trip inverse `ainv^(2^(m-1-k)) % N` is
     positive because it inverts something (`mcpCst_pos`).
-/
import FormalRV.Audit.Textbook.Semantic.Composition.ChainModMulMCP
import FormalRV.Audit.Textbook.Semantic.Composition.RowClose

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusShorRow.Chain

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed (modmult_MCP_gate_wellTyped_at_corpus_width)
open FormalRV.Framework
open FormalRV.BQAlgo

/-! ## §1  THE BRIDGE — the chained row as the gate's basis action

`modMulMCP_from_chain_gate` is `specTriple shModMulMCPReq … (gateCom dim (modmult_MCP_gate …))`
under the binder `u < N`.  `specTriple_meets` reads it as cells: on every wire of the block's
window `[0, 4·bits+3)` the gate's action on the canonical `assumes` state equals the `ensures`
cell.  Outside the window the gate is the identity (`WindowLocal.applyNat` from well-typedness),
and both encodings are `false` there (`mcpEnc_off`).  Together: the full `funext` equation
`trip_mcpState` consumes — with `hnp` instead of the arithmetic layer. -/

/-- the block's own context: `bits`, `N`, `a` bound and nothing else. -/
def mcpCtx (bits N a : Nat) : Ctx :=
  { vars := [("bits", (bits : ℂ)), ("N", (N : ℂ)), ("a", (a : ℂ))] }

theorem mcpCtx_bits (bits N a : Nat) : (mcpCtx bits N a).lookupVar "bits" = (bits : ℂ) := rfl
theorem mcpCtx_N (bits N a : Nat) : (mcpCtx bits N a).lookupVar "N" = (N : ℂ) := rfl
theorem mcpCtx_a (bits N a : Nat) : (mcpCtx bits N a).lookupVar "a" = (a : ℂ) := rfl

/-- ★★★★★★ **THE BRIDGE.**  Same statement as `modmult_MCP_gate_apply_encode`
    (`CleanBundleAndAdapter.lean`), proved from the chained `modMulMCP` row instead of the
    circuit.  ⚠ needs `hnp`; does not need `N ≤ 2^bits` separately (it follows from `h2N`). -/
theorem mcpGateAction_from_chain (bits N a ainv u : Nat)
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hinv0 : 0 < ainv) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2^j) (hu : u < N) :
    Gate.applyNat (modmult_MCP_gate bits N a ainv)
        (encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) u)
      = encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) ((a * u) % N) := by
  -- the block at its own declared width
  have hwtA : Gate.WellTyped (4*bits+3) (encode_to_mult_adapter bits) :=
    encode_to_mult_adapter_wellTyped_tight bits (4*bits+3) hb1 (le_refl _)
  have hwt : Gate.WellTyped (4*bits+3) (modmult_MCP_gate bits N a ainv) :=
    modmult_MCP_gate_wellTyped_at_corpus_width (4*bits+3) bits N a ainv hb1 (le_refl _) hwtA
  have hrow := modMulMCP_from_chain_gate 0 (mcpCtx bits N a) (4*bits+3) bits N a ainv
    (mcpCtx_bits bits N a) (mcpCtx_N bits N a) (mcpCtx_a bits N a)
    hb1 hN0 h2N hinv0 hle hinv (le_refl _) hnp
  have hm := specTriple_meets (wpre := mcpWv (.var "u"))
    (wpost := mcpWv (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")))
    modMulMCP_assumes rfl rfl modMulMCP_ensures rfl rfl
    (IsPairChannel.gateCom (4*bits+3) _ hwt) hrow
  rw [modMulMCP_binders] at hm
  -- instantiate the binder at `u`
  have huN : u < toN (SExpr.evalF shDefs (0+(bits+2)) (mcpCtx bits N a) (.var "N")) := by
    rw [valN_toN (valN_var shDefs (0+(bits+2)) (mcpCtx bits N a) "N" N (mcpCtx_N bits N a))]
    exact hu
  set cc := (mcpCtx bits N a).withVar "u" ((u : Nat) : ℂ) with hccx
  have hcell : (∀ p ∈ writerCells shDefs (0+(bits+2)) cc
        (mcpWv (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))), p.1 < 4*bits+3) →
      ∀ p ∈ writerCells shDefs (0+(bits+2)) cc
        (mcpWv (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))),
        Gate.applyNat (modmult_MCP_gate bits N a ainv)
          (basisOf shDefs (0+(bits+2)) cc (mcpWv (.var "u")) (fun _ => false)) p.1 = p.2 :=
    hm u huN
  -- the context readings
  have hnc' : cc.lookupVar "bits" = (bits : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using mcpCtx_bits bits N a
  have hNc' : cc.lookupVar "N" = (N : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using mcpCtx_N bits N a
  have hac' : cc.lookupVar "a" = (a : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using mcpCtx_a bits N a
  have huc' : cc.lookupVar "u" = ((u : Nat) : ℂ) := by rw [hccx]; rfl
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnc'
  have hens : SExpr.evalF shDefs (0+(bits+1)) cc
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")) = (((a * u) % N : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ (a*u) N
      (valN_mul _ _ _ _ _ a u (valN_var _ _ _ _ _ hac') (valN_var _ _ _ _ _ huc'))
      (valN_var _ _ _ _ _ hNc') hN0
  -- decode the parsed writers
  rw [mcp_cells 0 cc bits ((a * u) % N) _ hens hnc',
      modMulMCP_basisOf 0 cc bits u (.var "u") (hn _) (hn _) (valN_var _ _ _ _ _ huc') hb1]
    at hcell
  have hc2 := hcell (mcpCellL_dim bits _ (4*bits+3) (le_refl _))
  have hanc : 0 < sqir_modmult_rev_anc bits := by unfold sqir_modmult_rev_anc; omega
  funext q
  by_cases hq : q < 4*bits+3
  · by_cases hlo : q < bits
    · -- a data cell
      have hmem : (q, Nat.testBit (revN bits ((a * u) % N)) q) ∈ mcpCellL bits ((a * u) % N) :=
        (mem_mcpCellL bits _ _).mpr (Or.inl ⟨q, hlo, by rw [Nat.zero_add, Nat.one_mul]⟩)
      have h := hc2 _ hmem
      change Gate.applyNat _ _ q = Nat.testBit (revN bits ((a * u) % N)) q at h
      rw [h, testBit_revN bits _ q hlo, mcpEnc_at bits _ _ q hlo]
    · -- a zero cell
      have hmem : (q, false) ∈ mcpCellL bits ((a * u) % N) :=
        (mem_mcpCellL bits _ _).mpr (Or.inr ⟨q - bits, by omega, by
          show (bits + 1*(q - bits), false) = (q, false)
          congr 1; omega⟩)
      have h := hc2 _ hmem
      change Gate.applyNat _ _ q = false at h
      rw [h, mcpEnc_off bits _ _ q (by omega) hanc]
  · -- outside the block's window: the gate is the identity, both encodings are `false`
    have hloc := WindowLocal.applyNat 0 (4*bits+3) _ (gWithin_of_wellTyped (4*bits+3) _ hwt)
    rw [hloc.2 _ q (by omega), mcpEnc_off bits _ _ q (by omega) hanc,
        mcpEnc_off bits _ _ q (by omega) hanc]


/-! ## §2  THE MODEXP INDUCTION, RE-FED FROM THE BRIDGE

Every theorem below has the SAME statement as its `ModexpInduction` original plus `hnp`; the
proofs are the originals with `mcpGateAction_from_chain` in the slot where
`modmult_MCP_gate_apply_encode` stood.  `hN : N ≤ 2^bits` is dropped where the original only
used it to feed the arithmetic layer. -/

open FormalRV.QParamSpec.CorpusShorRow.Modexp
open FormalRV.QParamSpec.CorpusShorRow.ControlLift (ctrlRelabel)
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (bandOver OuterRelabel shorWorkClean_wire_of_R2)
open FormalRV.QParam.Ex1 (bandAssign hBandCom)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.Framework.BaseCom (c_eval)

/-- the per-trip inverse is positive BECAUSE it inverts something: `c · 0 ≡ 1` is impossible. -/
theorem mcpCst_pos (m N a ainv j : Nat) (hN : 1 < N) (hinv : (a * ainv) % N = 1) :
    0 < mcpCst m N ainv j := by
  rcases Nat.eq_zero_or_pos (mcpCst m N ainv j) with h0 | h0
  · exfalso
    have h := mcpCst_inv m N a ainv j hN hinv
    rw [h0, Nat.mul_zero, Nat.zero_mod] at h
    exact absurd h (by omega)
  · exact h0

/-- ★★★★★ `trip_mcpState`, via the chain.  ⚠ `hN : N ≤ 2^bits` is gone (implied by `h2N`);
    `hinv0`, `hnp` are new. -/
theorem trip_mcpState_via_chain (m bits N cst cstinv x u : Nat)
    (hbits : 1 ≤ bits) (hN0 : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hinv0 : 0 < cstinv) (hle : cstinv ≤ N) (hu : u < N) (hinv : (cst * cstinv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j) :
    Gate.applyNat (Gate.shift m (modmult_MCP_gate bits N cst cstinv)) (mcpState m bits x u)
      = mcpState m bits x ((cst * u) % N) := by
  funext i
  by_cases hi : i < m
  · rw [applyNat_shift_below m _ _ i hi, mcpState_below m bits x u i hi,
        mcpState_below m bits x ((cst * u) % N) i hi]
  · obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩
    rw [applyNat_shift_above, mcpState_restrict,
        mcpGateAction_from_chain bits N cst cstinv u hbits hN0 hN2 hinv0 hle hinv hnp hu,
        mcpState_above]

/-- ★★★★★★ `modexpLoop_mcpState`, via the chain. -/
theorem modexpLoop_mcpState_via_chain (m bits N a ainv x : Nat)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j) :
    ∀ k, k ≤ m →
      modexpLoop m bits N a ainv k (mcpState m bits x 1)
        = mcpState m bits x (modexpAcc m N a k x) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      rw [modexpLoop_succ, ih (by omega)]
      simp only [ctrlRelabel]
      rw [mcpState_below m bits x (modexpAcc m N a k x) k (by omega)]
      by_cases hb : Nat.testBit x k
      · rw [if_pos hb]
        show Gate.applyNat
            (Gate.shift m (modmult_MCP_gate bits N (mcpCst m N a k) (mcpCst m N ainv k))) _ = _
        rw [trip_mcpState_via_chain m bits N (mcpCst m N a k) (mcpCst m N ainv k) x
              (modexpAcc m N a k x) hbits (by omega) hN2
              (mcpCst_pos m N a ainv k hN hinv)
              (mcpCst_le m N ainv k (by omega)) (modexpAcc_lt m N a hN x k)
              (mcpCst_inv m N a ainv k hN hinv) hnp]
        show mcpState m bits x _
            = mcpState m bits x (if Nat.testBit x k then _ else _)
        rw [if_pos hb]
      · rw [if_neg hb]
        show mcpState m bits x (modexpAcc m N a k x)
            = mcpState m bits x (if Nat.testBit x k then _ else _)
        rw [if_neg hb]

/-- ★★★★★ `modexpLoop_clears_work_band`, via the chain. -/
theorem modexpLoop_clears_work_band_via_chain (m bits N a ainv x q : Nat)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j) (hq : m + bits ≤ q) :
    modexpLoop m bits N a ainv m (mcpState m bits x 1) q = false := by
  rw [modexpLoop_mcpState_via_chain m bits N a ainv x hbits hN hN2 hinv hnp m (le_refl m)]
  exact mcpState_work m bits x _ q hq

/-- ★★★★★★ (R2), via the chain. -/
theorem shor_hR2_via_chain (m bits N a ainv R q : Nat)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (hR : R = revN bits 1) (hq : m + bits ≤ q) :
    ∀ x ∈ Finset.range (2 ^ m),
      modexpLoop m bits N a ainv m (bandOver (bandAssign m bits R) 0 m x) q = false := by
  intro x _
  rw [bandOver_eq_mcpState m bits R 1 x hR]
  exact modexpLoop_clears_work_band_via_chain m bits N a ainv x q hbits hN hN2 hinv hnp hq

/-- ★★★★★★ the band-2 goal at one work wire, via the chain. -/
theorem shorWorkClean_wire_of_modexp_via_chain (dim m bits N a ainv R q : Nat)
    (hfit : m ≤ dim) (hq : q < dim) (hqw : m + bits ≤ q)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (hR : R = revN bits 1)
    (C2 C3 : BaseCom dim)
    (hrel : OuterRelabel dim C2 (modexpLoop m bits N a ainv m))
    (htail : ∀ ρ : DensityMat dim, ZeroAt dim q ρ → ZeroAt dim q (c_eval C3 ρ)) :
    ZeroAt dim q
      (c_eval (Com.useq (hBandCom dim 0 m) (Com.useq C2 C3))
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (bandAssign m bits R))) :=
  shorWorkClean_wire_of_R2 dim m bits R q hfit hq C2 C3 (modexpLoop m bits N a ainv m) hrel
    (shor_hR2_via_chain m bits N a ainv R q hbits hN hN2 hinv hnp hR hqw) htail

/-! ## §3  THE `shor` ROW, VIA THE CHAIN

Same statements as `RowClose.shorWorkClean_proved` / `RowClose.shor_correct`, plus `hnp`.
The lowering split, the nparH pin, the loop's outer relabel and the keeps-zero tail are the
legacy ones — they are transport (how the parsed program lowers and where its wires are), not
the arithmetic; the arithmetic now comes from the chain. -/

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisAncillaFreshness (lower_seq_inv)
open FormalRV.QParamSpec.CorpusShorRow (ShorWorkClean shor_row_one_goal)
open FormalRV.QParamSpec.CorpusShorRow.WireA
  (shProgC_elab_split shModLoop_outerRelabel kz_tail)

/-- ★★★★★★ `shorWorkClean_proved`, via the chain. -/
theorem shorWorkClean_proved_via_chain (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (hRv : R = revN bits 1)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    ShorWorkClean dim m bits R C := by
  rw [shProgC_elab_split] at hC
  obtain ⟨Cn, Crest, hCn, hCrest, rfl⟩ := lower_seq_inv [] hC
  obtain ⟨C2, C3, hC2, hC3, rfl⟩ := lower_seq_inv [] hCrest
  have hCn' : Cn = hBandCom dim 0 m :=
    Option.some.inj (hCn.symm.trans
      (FormalRV.QParamSpec.CorpusShorRow.NparHPin.nparH_call_lowers_at_shor dim (F + 20 + 8) m
        (shorEnv m bits N aa ainv rec) (shorEnv m bits N aa ainv rec) rfl))
  subst hCn'
  intro q hq1 hq2
  refine shorWorkClean_wire_of_modexp_via_chain dim m bits N aa ainv R q (by omega) (by omega)
    hq1 hbits hN h2N hinv hnp hRv C2 C3
    (shModLoop_outerRelabel dim m bits N aa ainv rec F _ hbits (by omega) C2 hC2)
    (kz_tail dim q m bits N aa ainv rec (F + 20) (by omega) (fun w hw => by omega) C3 hC3)

/-- ★★★★★★ **`shor`, THE PROGRAM ROW — VIA THE CHAIN.**  Same statement as
    `RowClose.shor_correct` plus `hnp : ∀ j, N ≠ 2^j`.  The arithmetic under this theorem is
    the parsed `modMulMCP` row, which is the parsed `modMulInPlace` row, … down to the parsed
    `majChain`/`umaChainRev` rows: change any of those spec texts and this theorem breaks. -/
theorem shor_correct_via_chain (de : DefEnv) (Fs : Nat) (c : Ctx)
    (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (hRv : R = revN bits 1)
    (hm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "m") = (m : ℂ))
    (hmb : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "dim") = (dim : ℂ))
    (hw : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        = ((m + 4 * bits + 3 : Nat) : ℂ))
    (hrm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "rec").add (SExpr.var "m")) = ((rec + m : Nat) : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF de Fs (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specTriple shShorReq de Fs c dim C :=
  shor_row_one_goal de Fs c dim m bits N aa ainv rec R F C hbits hrec hdim
    hm hmb hd hw hrm hR hC
    (shorWorkClean_proved_via_chain dim m bits N aa ainv rec R F C hbits hrec hdim hN h2N hinv
      hnp hRv hC)

end FormalRV.QParamSpec.CorpusShorRow.Chain

/-! ## §4  AXIOM GATE -/

#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.mcpGateAction_from_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.mcpCst_pos
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.trip_mcpState_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.modexpLoop_mcpState_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.modexpLoop_clears_work_band_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.shor_hR2_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.shorWorkClean_wire_of_modexp_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.shorWorkClean_proved_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.Chain.shor_correct_via_chain
