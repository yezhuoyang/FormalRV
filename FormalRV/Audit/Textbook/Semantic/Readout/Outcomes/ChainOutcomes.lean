import FormalRV.Audit.Textbook.Semantic.Composition.ChainShor
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesClose

/-!
# `ChainOutcomes` — THE `outcomes` COLUMN OF `Shor.prog`, FED BY THE CHAIN

★★★★★★★ `vanillaShor_outcomes_via_chain` proves the PARSED `outcomes` row
(`specOutcomesOf shShorReq …`) with every hypothesis discharged, and with the modular arithmetic
under it being the CHAINED `modMulMCP` row (`ChainShor.modexpLoop_mcpState_via_chain`) — not the
arithmetic-layer equation `modmult_MCP_gate_apply_encode` the legacy
`OutcomesClose.vanillaShor_outcomes_closed` route would have used, had its three hypotheses
(`hbound`, `hw`, `hterm`) ever been discharged.  They never were: this file is the first place the
column is closed at all.

Four sections, one theorem each that a later reader should reuse:

* §1  `qftInv_call_lowers` — the `qftInv` CALL lowers at ANY caller environment (the standalone
      `QftInv.qftInv_lower` lowered only the body at a literal env).
* §2  `_via_chain` twins of the two loop-semantics theorems — SAME statements plus
      `hnp : ∀ j, N ≠ 2^j`.  The assembly of §4 takes the loop fact as a hypothesis
      (`LoopOnPrepared`), so the row is stated twice: `vanillaShor_outcomes_via_chain`
      (from the chained gadget rows, with `hnp`) and `vanillaShor_outcomes_direct` (from the
      direct circuit proof, at every modulus).
* §3  the three mechanical decodes the legacy route left as hypotheses: `shBound_re` (the parsed
      bound evaluates to `4 / (π² · invFact N)`), `shPred_cBands`/`shPred_width` (the predicate's
      record band is `c[0,m)`).
* §4  the assembly: the whole program lowers to FOUR named pieces (`shProgC_lowers_to_four`), the
      final state before measurement (`shor_final_state_via_chain`), the per-outcome Born term
      (`shor_hterm_via_chain`), and the row (`vanillaShor_outcomes_via_chain`).

Fuel: the spec side is read at a GENERAL fuel `Fs` with two lower bounds (`bits + 2 ≤ Fs` for the
`rev` reading, `2m + 7 ≤ Fs` for the predicate decode); the circuit side at `F + 20 + 12` as in
`RowClose.shProgC_elab_split`.
-/

namespace FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_useq)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShor.QftInv (qftInvCom stageCom swp rung_lower rungCell ascCom ph)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)
open FormalRV.QParamSpec.BasisAncillaFreshness (lower_seq_inv)
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.OutcomesOrbit (qpeAvg qpeAvg_nonneg qpeAvg_peak
  shorBandRead_eq_avg_qpe_prob)
open FormalRV.QParamSpec.CorpusShorRow.OutcomesClose (eventProb_shPred_eq_weighted)
open FormalRV.QParamSpec.CorpusShorRow.WireA (shCell cell_outerRelabel shProgC_elab_split
  shModLoop_lowers mpLoop_is_recLoop qftInv_on_the_loop_output)
open FormalRV.QParamSpec.CorpusShorRow.NparHPin (nparH_call_lowers_at_shor)
open FormalRV.QParamSpec.CorpusShorRow.Modexp (loopCom mcpState modexpAcc mcpTripG modexpLoop
  outerRelabel_modexpLoop bandOver_eq_mcpState shor_R_is_revN)
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (OuterRelabel outerRelabel_carries_a_superposition
  bandOver bandOver_eq_bandOverW)
open FormalRV.QParamSpec.CorpusShorRow.ControlLift (ctrlRelabel)
open FormalRV.QParamSpec.CorpusShorRow.Chain (modexpLoop_mcpState_via_chain)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.Ex1 (hBandCom bandAssign hBandCom_makes_uniform_over)
open FormalRV.Examples.Grover.Spec.Read (recLoop)
open FormalRV.SQIRPort (r_found invFact Order)
open FormalRV.BQAlgo (shor_bound_of_peak_invFact BasicSettingRelaxed_order)
open Matrix

/-! ## §1  THE `qftInv` CALL LOWERS AT ANY CALLER ENVIRONMENT

`QftInv.stage_lower` / `qftInv_lower` (Proof.lean) lower the BODY at a literal environment.  The
program calls `qftInv(m, 0)` with `m` a VARIABLE of the caller's env, and `elab_call_idM` inlines
the body with the formals replaced by `.lit (arg.eval env)`.  So the call-level lemma re-runs the
same two `unrollAsc` folds with the literal cells `stage_lower_lit` / `swapcell_lower_lit`. -/

theorem stage_lower_lit (dim bv k F : Nat) (env venv : VarEnv) :
    Circ.toBaseCom [] dim
        (elabAt shGadgets [] (F + 5) (("i", k) :: env)
          (Circ.seq
            (Circ.forRange "s" (.lit 0) (.var "i")
              (Circ.ctrl (.add (.lit bv) (.var "s"))
                (Circ.Rz (.add (.lit bv) (.var "i")) (.sub (.var "i") (.var "s")))))
            (Circ.H (.add (.lit bv) (.var "i")))))
        venv 0
      = some (stageCom dim bv k) := by
  show Circ.toBaseCom [] dim
      (Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun j => Circ.ctrl (.lit (bv + (0 + j)))
            (Circ.Rz (.lit (bv + k)) (.lit (k - (0 + j))))) k)
        (Circ.H (.lit (bv + k)))) venv 0 = _
  simp only [Nat.zero_add]
  show (match Circ.toBaseCom [] dim _ venv 0, Circ.toBaseCom [] dim _ venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [rung_lower dim bv k venv k]
  show (match (some (Com.embedU (BaseUCom.H (0 + (bv + k)))) : Option (BaseCom dim)) with
        | some y => some (Com.useq (ascCom (rungCell dim bv k) k) y) | _ => none) = _
  simp only [Nat.zero_add, stageCom]

theorem swapcell_lower_lit (dim bv nv k F : Nat) (env venv : VarEnv) :
    Circ.toBaseCom [] dim
        (elabAt shGadgets [] (F + 5) (("i", k) :: env)
          (Circ.call "swapW"
            [.add (.lit bv) (.var "i"),
             .sub (.sub (.add (.lit bv) (.lit nv)) (.lit 1)) (.var "i")]
            (MapExpr.gen (.var "#i"))))
        venv 0
      = some (swp dim (bv + k) (bv + nv - 1 - k)) := by
  show some (Com.useq (Com.embedU (BaseUCom.CNOT (0 + (bv + k)) (0 + (bv + nv - 1 - k))))
             (Com.useq (Com.embedU (BaseUCom.CNOT (0 + (bv + nv - 1 - k)) (0 + (bv + k))))
               (Com.embedU (BaseUCom.CNOT (0 + (bv + k)) (0 + (bv + nv - 1 - k)))))) = _
  simp only [Nat.zero_add, swp]

/-- ★★★★★ **THE `qftInv` CALL, LOWERED AT THE CALLER.**  `n`/`base` are arbitrary `GExpr`s
    evaluated in the caller's `env`; the result is `QftInv.qftInvCom` at those values. -/
theorem qftInv_call_lowers (dim fu : Nat) (env venv : VarEnv) (nE bE : GExpr) :
    (elabAt shGadgets [] (fu + 8) env
        (Circ.call "qftInv" [nE, bE] (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (qftInvCom dim (bE.eval env []) (nE.eval env [])) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qftInv_defines
  show (elabAt shGadgets [] (fu + 7 + 1) env _).toBaseCom [] dim venv 0 = _
  rw [FormalRV.QParam.elab_call_idM shGadgets [] (fu + 7) env hfind [nE, bE] idm_isId,
      hparams, hbody]
  show (elabAt shGadgets [] (fu + 6 + 1) env
    (Circ.seq
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.seq
          (Circ.forRange "s" (.lit 0) (.var "i")
            (Circ.ctrl (.add (.lit (bE.eval env [])) (.var "s"))
              (Circ.Rz (.add (.lit (bE.eval env [])) (.var "i")) (.sub (.var "i") (.var "s")))))
          (Circ.H (.add (.lit (bE.eval env [])) (.var "i")))))
      (Circ.forRange "i" (.lit 0) (.div (.lit (nE.eval env [])) (.lit 2))
        (Circ.call "swapW"
          [.add (.lit (bE.eval env [])) (.var "i"),
           .sub (.sub (.add (.lit (bE.eval env [])) (.lit (nE.eval env []))) (.lit 1))
             (.var "i")]
          (MapExpr.gen (.var "#i")))))).toBaseCom [] dim venv 0 = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_forRange, FormalRV.QParam.elab_forRange]
  show (match Circ.toBaseCom [] dim
            (FormalRV.QParam.unrollAsc
              (fun k => elabAt shGadgets [] (fu + 5) (("i", 0 + k) :: env)
                (Circ.seq
                  (Circ.forRange "s" (.lit 0) (.var "i")
                    (Circ.ctrl (.add (.lit (bE.eval env [])) (.var "s"))
                      (Circ.Rz (.add (.lit (bE.eval env [])) (.var "i"))
                        (.sub (.var "i") (.var "s")))))
                  (Circ.H (.add (.lit (bE.eval env [])) (.var "i"))))) (nE.eval env [])) venv 0,
          Circ.toBaseCom [] dim
            (FormalRV.QParam.unrollAsc
              (fun k => elabAt shGadgets [] (fu + 5) (("i", 0 + k) :: env)
                (Circ.call "swapW"
                  [.add (.lit (bE.eval env [])) (.var "i"),
                   .sub (.sub (.add (.lit (bE.eval env [])) (.lit (nE.eval env []))) (.lit 1))
                     (.var "i")]
                  (MapExpr.gen (.var "#i")))) (nE.eval env [] / 2)) venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [toBaseCom_unrollAsc [] dim venv 0 _ (stageCom dim (bE.eval env []))
        (fun k => by simpa using stage_lower_lit dim (bE.eval env []) (0 + k) fu env venv) _,
      toBaseCom_unrollAsc [] dim venv 0 _
        (fun k => swp dim (bE.eval env [] + k) (bE.eval env [] + nE.eval env [] - 1 - k))
        (fun k => by simpa using
          swapcell_lower_lit dim (bE.eval env []) (nE.eval env []) (0 + k) fu env venv) _]
  rfl

/-! ## §2  THE LOOP SEMANTICS, VIA THE CHAIN

Statement-identical twins of `Modexp.shorLoop_carries_the_nparH_superposition`,
`WireA.shorLoop_at_the_real_cells` and `WireA.nparH_then_loop`, each plus `hnp`.  The ONLY change
in the proofs is `modexpLoop_mcpState ↦ modexpLoop_mcpState_via_chain` at the leaf. -/

theorem shorLoop_carries_the_nparH_superposition_via_chain {dim : Nat}
    (m bits N aa ainv : Nat) (cell : Nat → BaseCom dim) (α : Nat → ℂ)
    (hcell : ∀ j, j < m → OuterRelabel dim (cell j)
      (ctrlRelabel j (FormalRV.BQAlgo.Gate.applyNat (mcpTripG m bits N aa ainv j))))
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j) :
    c_eval (loopCom cell m)
        ((∑ x ∈ Finset.range (2 ^ m), α x • f_to_vec dim (mcpState m bits x 1))
          * (∑ y ∈ Finset.range (2 ^ m), α y • f_to_vec dim (mcpState m bits y 1))ᴴ)
      = (∑ x ∈ Finset.range (2 ^ m),
            α x • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
          * (∑ y ∈ Finset.range (2 ^ m),
            α y • f_to_vec dim (mcpState m bits y (modexpAcc m N aa m y)))ᴴ := by
  have hrel : OuterRelabel dim (loopCom cell m) (modexpLoop m bits N aa ainv m) :=
    outerRelabel_modexpLoop m bits N aa ainv cell m hcell
  rw [outerRelabel_carries_a_superposition (loopCom cell m)
        (modexpLoop m bits N aa ainv m) hrel (Finset.range (2 ^ m)) α
        (fun x => mcpState m bits x 1)]
  have hstep : ∀ x : Nat,
      modexpLoop m bits N aa ainv m (mcpState m bits x 1)
        = mcpState m bits x (modexpAcc m N aa m x) := fun x =>
    modexpLoop_mcpState_via_chain m bits N aa ainv x hbits hN hN2 hinv hnp m (le_refl m)
  simp only [hstep]

theorem shorLoop_at_the_real_cells_via_chain (dim m bits N aa ainv : Nat) (α : Nat → ℂ)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim)
    (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j) :
    c_eval (loopCom (shCell dim m bits N aa ainv) m)
        ((∑ x ∈ Finset.range (2 ^ m), α x • f_to_vec dim (mcpState m bits x 1))
          * (∑ y ∈ Finset.range (2 ^ m), α y • f_to_vec dim (mcpState m bits y 1))ᴴ)
      = (∑ x ∈ Finset.range (2 ^ m),
            α x • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
          * (∑ y ∈ Finset.range (2 ^ m),
            α y • f_to_vec dim (mcpState m bits y (modexpAcc m N aa m y)))ᴴ :=
  shorLoop_carries_the_nparH_superposition_via_chain m bits N aa ainv
    (shCell dim m bits N aa ainv) α
    (fun j hj => cell_outerRelabel dim m bits N aa ainv j hj hb1 hdim)
    hb1 hN hN2 hinv hnp

theorem nparH_then_loop_via_chain (dim m bits N aa ainv R : Nat)
    (hR : R = revN bits 1) (hfit : 0 + m ≤ dim)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim)
    (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j) :
    c_eval (Com.useq (hBandCom dim 0 m) (loopCom (shCell dim m bits N aa ainv) m))
        (f_to_vec dim (bandAssign m bits R) * (f_to_vec dim (bandAssign m bits R))ᴴ)
      = (∑ x ∈ Finset.range (2 ^ m),
            ((Real.sqrt 2 / 2 : ℂ)) ^ m
              • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
          * (∑ y ∈ Finset.range (2 ^ m),
            ((Real.sqrt 2 / 2 : ℂ)) ^ m
              • f_to_vec dim (mcpState m bits y (modexpAcc m N aa m y)))ᴴ := by
  have hbg : ∀ i, i < m → bandAssign m bits R (0 + i) = false := by
    intro i hi; simp only [bandAssign]; rw [if_neg]; omega
  have hmcp : ∀ x, FormalRV.QParam.Ex1W.bandOverW (bandAssign m bits R) (fun i => 0 + i) m x
      = mcpState m bits x 1 := by
    intro x
    rw [← bandOver_eq_bandOverW (bandAssign m bits R) 0 m x]
    exact bandOver_eq_mcpState m bits R 1 x hR
  rw [c_eval_useq, hBandCom_makes_uniform_over dim 0 (bandAssign m bits R) m hfit hbg]
  simp only [hmcp]
  rw [Finset.smul_sum]
  exact shorLoop_at_the_real_cells_via_chain dim m bits N aa ainv
    (fun _ => ((Real.sqrt 2 / 2 : ℂ)) ^ m) hb1 hdim hN hN2 hinv hnp

/-! ## §3  THE THREE MECHANICAL DECODES

`vanillaShor_outcomes_closed` took `hbound` and `hw` as hypotheses.  Both are readings of the
parsed text: the bound `4 / (pi^2 * (Σ k < ilog2(N) + 1 . (if (Π i < k + 1 . (i + 1)) ≤ N then 1
else 0)))` and the predicate's band `c[0,m)`. -/

/-- `Π i < n . (i + 1)`, as `SExpr.evalF` folds it, is `n!`. -/
private theorem foldl_mul_succ (n : ℕ) :
    (List.range n).foldl (fun (acc : ℂ) (i : ℕ) => acc * ((i : ℂ) + ((1 : ℕ) : ℂ))) 1
      = ((Nat.factorial n : ℕ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.factorial_succ]
    push_cast
    ring

/-- A sum of `0`/`1` indicators, as `SExpr.evalF` folds it, is the count. -/
private theorem foldl_add_indicator (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (List.range n).foldl
        (fun (acc : ℂ) (k : ℕ) => acc + (if p k then ((1 : ℕ) : ℂ) else ((0 : ℕ) : ℂ))) 0
      = ((((Finset.range n).filter p).card : ℕ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.range_add_one, Finset.filter_insert]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : p n
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
      push_cast
      ring
    · rw [if_neg h, if_neg h]
      simp

private theorem toN_natCast_add_one (k : ℕ) : toN ((k : ℂ) + ((1 : ℕ) : ℂ)) = k + 1 := by
  rw [← Nat.cast_add]
  exact toN_natCast _

/-- The elaborator reads `(List.range n).foldl (fun acc k => … (k : ℂ) …)` in `SExpr.evalF` as a
fold over the list cast to `ℂ`; this is that list as a `map`. -/
private theorem castList_eq_map (l : List ℕ) :
    (do let a ← l; pure ((a : ℕ) : ℂ)) = l.map (fun a : ℕ => (a : ℂ)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons, List.map_cons,
      List.singleton_append] at ih ⊢
    rw [ih]

/-- ★ the parsed bound evaluates to `4 / (π² · invFact N)`: the sum counts the `k ≤ log₂ N` with
`(k + 1)! ≤ N`, the product being `(k + 1)!`. -/
theorem shBound_re (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hN : SExpr.evalF de F c (SExpr.var "N") = (N : ℂ)) :
    (SExpr.evalF de F c shBound).re = 4 / (Real.pi ^ 2 * (invFact N : ℝ)) := by
  have hN' : c.lookupVar "N" = (N : ℂ) := by simpa only [SExpr.evalF] using hN
  have hcx : SExpr.evalF de F c shBound
      = (((4 / (Real.pi ^ 2 * (invFact N : ℝ)) : ℝ)) : ℂ) := by
    simp only [shBound, SExpr.evalF, hN', toI_natCast, toN_natCast, zpow_natCast,
      lookupVar_withVar_shadows, lookupVar_withVar_ne' _ "k" "N" _ (by decide), cmpHolds,
      Complex.natCast_re, decide_eq_true_eq, castList_eq_map, List.foldl_map,
      toN_natCast_add_one, foldl_mul_succ, Nat.cast_le]
    rw [foldl_add_indicator]
    push_cast [invFact]
    ring
  rw [hcx, Complex.ofReal_re]

/-- ⚠ NOT `rfl` (`cBands` folds through `.app`'s argument list) — `simp` it is. -/
theorem shPred_cBands : shPred.cBands = [(SExpr.lit 0, SExpr.var "m")] := by
  simp [shPred, SProp'.cBands, SExpr.cBands]

/-- ★ the window `eventProb` reads off `shPred` is `m`.

⚠ 2026-09-04: `Meaning.eventWidth` is the maximum band EXTENT (`hi`), not the maximum band WIDTH
(`hi - lo`) — the repair that made an OFFSET band readable at all.  `shPred`'s only `c`-band is
`c[0, m)`, whose `lo` is the literal `0`, so this theorem proves the SAME NUMBER it proved before;
`Meaning.eventProb_is_unchanged_when_every_band_starts_at_zero` is that fact in general, and it is
why this file's `outcomes` row is untouched by the repair. -/
theorem shPred_width (de : DefEnv) (F : Nat) (c : Ctx) (m : Nat)
    (hm : SExpr.evalF de F c (SExpr.var "m") = (m : ℂ)) :
    eventWidth de F c shPred = m := by
  show (shPred.cBands.map (fun b => toN (SExpr.evalF de F c b.2))).foldl Nat.max 0 = m
  rw [shPred_cBands]
  simp [SExpr.evalF, hm, toN, toI]

/-- ★★★ **AND THE OLD READING GAVE THE SAME NUMBER HERE** — the no-op, instantiated at the one
`outcomes` row this repository has actually proved.  `shPred`'s band starts at the literal `0`, so
`Meaning.eventProb_is_unchanged_when_every_band_starts_at_zero` applies and the Born sum
`vanillaShor_outcomes_via_chain` bounds is TERM FOR TERM the sum it bounded before 2026-09-04. -/
theorem shor_outcomes_is_untouched_by_the_extent_repair
    (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (ρ : FormalRV.Framework.DensityMat dim) :
    eventProbAtWidth de F c dim ρ shPred (eventWidthByMaxBandWidth de F c shPred)
      = eventProb de F c dim ρ shPred := by
  refine eventProb_is_unchanged_when_every_band_starts_at_zero de F c dim ρ shPred ?_
  intro b hb
  rw [shPred_cBands] at hb
  rcases List.mem_singleton.mp hb with rfl
  simp [SExpr.evalF, toN, toI]

/-- ★ a variable read is fuel-blind (`evalF`'s `.var` arm ignores the fuel). -/
theorem evalF_var_fuel_blind (de : DefEnv) (f g : Nat) (c : Ctx) (s : String) :
    SExpr.evalF de f c (SExpr.var s) = SExpr.evalF de g c (SExpr.var s) := by
  simp [SExpr.evalF]

/-- ★ …and blind to the register override `eventProb` installs (`lookupVar` reads `vars` only). -/
theorem evalF_var_regs_blind (de : DefEnv) (f g : Nat) (c : Ctx) (R : Nat → Bool) (s : String) :
    SExpr.evalF de f { c with regs := R } (SExpr.var s) = SExpr.evalF de g c (SExpr.var s) := by
  simp [SExpr.evalF, Ctx.lookupVar]

theorem evalF_add_at (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.add a b) = SExpr.evalF de f c a + SExpr.evalF de f c b := by
  simp [SExpr.evalF]

/-! ## §4  THE ASSEMBLY -/

/-- ★★★★★ **THE PROGRAM LOWERS TO FOUR NAMED PIECES** — `nparH`, the controlled-modexp loop,
    `qftInv`, `measurePhase` — each by its own call-level lowering lemma.  Nothing is unrolled. -/
theorem shProgC_lowers_to_four (dim m bits N aa ainv rec F : Nat) (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    C = Com.useq (hBandCom dim 0 m)
          (Com.useq (loopCom (shCell dim m bits N aa ainv) m)
            (Com.useq (qftInvCom dim 0 m) (recLoop dim (rec + m) m))) := by
  rw [shProgC_elab_split] at hC
  obtain ⟨Cn, Crest, hCn, hCrest, rfl⟩ := lower_seq_inv [] hC
  obtain ⟨C2, C3, hC2, hC3, rfl⟩ := lower_seq_inv [] hCrest
  rw [FormalRV.QParam.elab_seq] at hC3
  obtain ⟨Cq, Cm, hCq, hCm, rfl⟩ := lower_seq_inv [] hC3
  have hCn' : Cn = hBandCom dim 0 m :=
    Option.some.inj (hCn.symm.trans
      (nparH_call_lowers_at_shor dim (F + 20 + 8) m
        (shorEnv m bits N aa ainv rec) (shorEnv m bits N aa ainv rec) rfl))
  have hC2' : C2 = loopCom (shCell dim m bits N aa ainv) m :=
    Option.some.inj (hC2.symm.trans (shModLoop_lowers dim m bits N aa ainv rec F _))
  have hCq' : Cq = qftInvCom dim 0 m :=
    Option.some.inj (hCq.symm.trans
      (qftInv_call_lowers dim (F + 21) (shorEnv m bits N aa ainv rec)
        (shorEnv m bits N aa ainv rec) (GExpr.var "m") (GExpr.lit 0)))
  have hCm' : Cm = recLoop dim (rec + m) m :=
    Option.some.inj (hCm.symm.trans (mpLoop_is_recLoop dim m bits N aa ainv rec (F + 23) _))
  subst hCn' hC2' hCq' hCm'
  rfl

/-- ★ **What both routes prove of `nparH ⨾ loop` on the prepared state**: the uniform
    superposition over the exponent, each branch carrying its modular power.  The chained gadget
    rows prove it when `N` is not a power of two (`nparH_then_loop_via_chain`); the direct circuit
    proof proves it at every modulus (`WireA.nparH_then_loop`). -/
def LoopOnPrepared (dim m bits N aa : Nat) (C : BaseCom dim) : Prop :=
  c_eval C
      (f_to_vec dim (bandAssign m bits (revN bits 1))
        * (f_to_vec dim (bandAssign m bits (revN bits 1)))ᴴ)
    = (∑ x ∈ Finset.range (2 ^ m),
          ((Real.sqrt 2 / 2 : ℂ)) ^ m
            • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
        * (∑ y ∈ Finset.range (2 ^ m),
          ((Real.sqrt 2 / 2 : ℂ)) ^ m
            • f_to_vec dim (mcpState m bits y (modexpAcc m N aa m y)))ᴴ

/-- ★★★★★★ **THE STATE THE RECORD LOOP READS** — the block's `assumes` state, pushed through
    `nparH ⨾ loop ⨾ qftInv` at the program's own lowering, from the loop fact. -/
theorem shor_final_state_of_loop (dim m bits N aa ainv rec F : Nat) (C : BaseCom dim)
    (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hloop : LoopOnPrepared dim m bits N aa
      (Com.useq (hBandCom dim 0 m) (loopCom (shCell dim m bits N aa ainv) m)))
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    c_eval C (f_to_vec dim (bandAssign m bits (revN bits 1))
        * (f_to_vec dim (bandAssign m bits (revN bits 1)))ᴴ)
      = c_eval (recLoop dim (rec + m) m)
          ((∑ x ∈ Finset.range (2 ^ m), ((Real.sqrt 2 / 2 : ℂ)) ^ m •
              ∑ y ∈ Finset.range (2 ^ m),
                ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
                  • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))
            * (∑ x ∈ Finset.range (2 ^ m), ((Real.sqrt 2 / 2 : ℂ)) ^ m •
              ∑ y ∈ Finset.range (2 ^ m),
                ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
                  • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))ᴴ) := by
  rw [shProgC_lowers_to_four dim m bits N aa ainv rec F C hC]
  have h1 := hloop
  unfold LoopOnPrepared at h1
  rw [c_eval_useq] at h1
  rw [c_eval_useq, c_eval_useq, c_eval_useq, h1,
      qftInv_on_the_loop_output dim m bits N aa ((Real.sqrt 2 / 2 : ℂ) ^ m) (by omega)]

open scoped Classical in
/-- ★★★★★★ **THE PER-OUTCOME BORN TERM** — `vanillaShor_outcomes_closed`'s `hterm`, DISCHARGED
    at the block's own context: the `assumes` state decodes to the loaded basis state
    (`shAssW_basis` + `shor_R_is_revN`), the circuit is the four pieces, the record wires are
    `[rec+m, rec+2m)` (`hrb`), the predicate decodes to `r_found` (`rFound_is_r_found`), and the
    Born read is `qpeAvg` (`shorBandRead_eq_avg_qpe_prob`).

    ⚠ `Order aa j N` is taken here, not `j < N`: it comes from the row's own guard
    (`shAnt_decode`) at the call site. -/
theorem shor_hterm_of_loop (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (G : ShorGrounding shDefs Fs c m bits N aa ainv rec dim)
    (hrb : c.recBase = rec + m)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits)
    (hloop : LoopOnPrepared dim m bits N aa
      (Com.useq (hBandCom dim 0 m) (loopCom (shCell dim m bits N aa ainv) m)))
    (F : Nat) (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C)
    (j : Nat) (hord : Order aa j N) :
    ∀ v, v < 2 ^ m →
      (if SProp'.holds shDefs Fs
            { (c.withVar "r" ((j : Nat) : ℂ)) with regs := fun k => Nat.testBit v k } shPred
        then bandReadsProb dim
              ((List.range m).map (fun i => (c.withVar "r" ((j : Nat) : ℂ)).recBase + i)) v
              (c_eval C (Assertion.toVec shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim
                  { ket := .w shAssW }
                * (Assertion.toVec shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim
                  { ket := .w shAssW })ᴴ))
        else 0)
        = (((r_found (revN m v) m j aa N * qpeAvg m j (revN m v) : ℝ)) : ℂ) := by
  intro v hv
  -- (1) the `assumes` state is the loaded basis state `bandAssign m bits (rev bits 1)`
  have hR : toN (SExpr.evalF shDefs Fs (c.withVar "r" ((j : Nat) : ℂ))
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = revN bits 1 := by
    have h0 := shor_R_is_revN (Fs - (bits + 2)) (c.withVar "r" ((j : Nat) : ℂ)) bits
      (by rw [evalF_var_fuel_blind shDefs _ Fs]; exact G.gbits _)
    rw [show Fs - (bits + 2) + (bits + 2) = Fs by omega] at h0
    exact h0
  have hpre : Assertion.toVec shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim { ket := .w shAssW }
      = f_to_vec dim (bandAssign m bits (revN bits 1)) := by
    show Ket.toVec shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (.w shAssW) = _
    exact shAssW_basis shDefs Fs _ dim m bits (revN bits 1) (G.gm _)
      (by rw [evalF_add_at, G.gm, G.gbits]; push_cast; ring) (G.gdim _) hR
  -- (2) the circuit, and the record wires
  rw [hpre, shor_final_state_of_loop dim m bits N aa ainv rec F C hrec hdim hloop hC,
        withVar_recBase, hrb]
  -- (3) the predicate decode
  have hdec := rFound_is_r_found (Fs - (2 * m + 2) - 5)
    { (c.withVar "r" ((j : Nat) : ℂ)) with regs := fun k => Nat.testBit v k } m N aa j v
    (fun _ => rfl)
    (fun f => (evalF_var_regs_blind shDefs f Fs _ _ "a").trans (G.ga _))
    (fun f => (evalF_var_regs_blind shDefs f Fs _ _ "N").trans (G.gN _))
    (fun f => (evalF_var_regs_blind shDefs f Fs _ _ "m").trans (G.gm _))
    (fun f => (evalF_var_regs_blind shDefs f Fs _ _ "r").trans (G.gr _))
    (by omega)
  rw [show Fs - (2 * m + 2) - 5 + (2 * m + 2) + 4 + 1 = Fs by omega,
      Nat.mod_eq_of_lt hv] at hdec
  by_cases hp : SProp'.holds shDefs Fs
      { (c.withVar "r" ((j : Nat) : ℂ)) with regs := fun k => Nat.testBit v k } shPred
  · rw [if_pos hp, hdec.mp hp, one_mul]
    rw [show (List.range m).map (fun i => rec + m + i)
          = FormalRV.QParamSpec.QParamSpec.Bridge.recWires (rec + m) m from rfl,
        shorBandRead_eq_avg_qpe_prob dim rec m bits N aa j v hord hN (by omega) (by omega)
          hdim hv]
    rfl
  · rw [if_neg hp]
    have hne : r_found (revN m v) m j aa N ≠ 1 := fun h1 => hp (hdec.mpr h1)
    have h0 : r_found (revN m v) m j aa N = 0 := by
      unfold r_found at hne ⊢
      split_ifs at hne ⊢ <;> first | rfl | exact absurd rfl hne
    rw [h0, zero_mul, Complex.ofReal_zero]

/-- ★★★★★★★ **THE `outcomes` ROW OF `Shor.prog`, VIA THE CHAIN.**  Every hypothesis of
    `OutcomesClose.vanillaShor_outcomes_closed` is discharged; the modular arithmetic underneath
    is the CHAINED `modMulMCP` row.  Generic in the context `c` (a `ShorGrounding` + the record
    base); `vanillaShor_outcomes_via_chain_at_blockCtx` instantiates it at the block's own ctx. -/
theorem vanillaShor_outcomes_of_loop (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (G : ShorGrounding shDefs Fs c m bits N aa ainv rec dim)
    (hrb : c.recBase = rec + m)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits)
    (hloop : LoopOnPrepared dim m bits N aa
      (Com.useq (hBandCom dim 0 m) (loopCom (shCell dim m bits N aa ainv) m)))
    (F : Nat) (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specOutcomesOf shShorReq shDefs Fs c dim C := by
  refine vanillaShor_outcomes_row_of_bound shDefs Fs c dim C m bits N aa ainv rec G
    { ket := .w shAssW } shPred shBound _ sh_assumes sh_outcomes_pin
    (fun j => shBound_re shDefs Fs _ N (G.gN _)) ?_
  intro j hjN hg
  have hbasic := shAnt_decode shDefs Fs c m bits N aa ainv rec dim j G (by omega) hg
  have hjpos : 0 < j := (BasicSettingRelaxed_order hbasic).1
  rw [eventProb_shPred_eq_weighted shDefs Fs _ dim m j aa N _
    (shPred_width shDefs Fs _ m (G.gm _))
    (shor_hterm_of_loop Fs dim m bits N aa ainv rec c G hrb hFb hFm hbits hrec hdim hN h2N
      hloop F C hC j (BasicSettingRelaxed_order hbasic))]
  exact shor_bound_of_peak_invFact aa j N m bits (qpeAvg m j) hbasic (qpeAvg_nonneg m j)
    (fun i hi => qpeAvg_peak m j i hjpos hi)

/-- ★★★★★★★ **THE `outcomes` ROW, VIA THE CHAIN**: the loop fact from the chained gadget rows
    (`modMulMCP`'s row, down to the adder chains), which need `N` not a power of two, because
    `modMulConst`'s own `requires` asks every constant `(a·2^w) mod N` to be positive. -/
theorem vanillaShor_outcomes_via_chain (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (G : ShorGrounding shDefs Fs c m bits N aa ainv rec dim)
    (hrb : c.recBase = rec + m)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (F : Nat) (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specOutcomesOf shShorReq shDefs Fs c dim C :=
  vanillaShor_outcomes_of_loop Fs dim m bits N aa ainv rec c G hrb hFb hFm hbits hrec hdim hN h2N
    (nparH_then_loop_via_chain dim m bits N aa ainv (revN bits 1) rfl (by omega) hbits
      (by omega) hN h2N hinv hnp) F C hC

/-- ★★★★★★★ **THE `outcomes` ROW AT EVERY MODULUS**: the loop fact from the direct circuit proof
    of the controlled multiplication (`WireA.nparH_then_loop`).  No hypothesis on `N` beyond the
    row's own `requires`. -/
theorem vanillaShor_outcomes_direct (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (G : ShorGrounding shDefs Fs c m bits N aa ainv rec dim)
    (hrb : c.recBase = rec + m)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (F : Nat) (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specOutcomesOf shShorReq shDefs Fs c dim C :=
  vanillaShor_outcomes_of_loop Fs dim m bits N aa ainv rec c G hrb hFb hFm hbits hrec hdim hN h2N
    (FormalRV.QParamSpec.CorpusShorRow.WireA.nparH_then_loop dim m bits N aa ainv
      (revN bits 1) rfl (by omega) hbits (by omega) hN h2N hinv) F C hC

/-- ★★★★★★★ …at the block's OWN context, where the grounding and the record base are theorems
    (`shorGrounding_at_blockCtx`, `shor_blockCtx_recBase`): no reading is assumed. -/
theorem vanillaShor_outcomes_via_chain_at_blockCtx (Fs dim m bits N aa ainv rec : Nat)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (F : Nat) (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specOutcomesOf shShorReq shDefs Fs
      (blockCtx shShorReq shDefs Fs dim (shorEnv m bits N aa ainv rec)) dim C :=
  vanillaShor_outcomes_via_chain Fs dim m bits N aa ainv rec _
    (shorGrounding_at_blockCtx shDefs Fs dim m bits N aa ainv rec)
    (shor_blockCtx_recBase shDefs Fs dim m bits N aa ainv rec)
    hFb hFm hbits hrec hdim hN h2N hinv hnp F C hC

end FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes

/-! ## §5  AXIOM GATE -/

#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.stage_lower_lit
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.swapcell_lower_lit
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.qftInv_call_lowers
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shorLoop_carries_the_nparH_superposition_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shorLoop_at_the_real_cells_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.nparH_then_loop_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shBound_re
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shPred_cBands
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shPred_width
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.evalF_var_fuel_blind
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.evalF_var_regs_blind
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.evalF_add_at
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shProgC_lowers_to_four
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shor_final_state_of_loop
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shor_hterm_of_loop
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.vanillaShor_outcomes_of_loop
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.vanillaShor_outcomes_direct
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.vanillaShor_outcomes_via_chain
#verify_clean FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.vanillaShor_outcomes_via_chain_at_blockCtx
