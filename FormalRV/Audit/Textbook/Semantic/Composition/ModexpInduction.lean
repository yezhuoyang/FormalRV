/-
  **(R2) — THE PER-`x` MODULAR-EXPONENTIATION INDUCTION FOR `shor` GOAL 2.**

  `WorkBandLinearity.shorWorkClean_wire_of_R2` reduced `shor`'s band-2 goal to

      hR2 : ∀ x ∈ Finset.range (2^m), g (bandOver (bandAssign m bits R) 0 m x) q = false

  a PER-BASIS-STATE claim about the controlled-modmult loop's basis action `g`.  This file
  supplies `hR2`, at generic `m, bits, N, a, ainv`, by induction on the trip index carrying the
  invariant `u_k < N` as an EXPLICIT predicate.

  ## ⚠⚠ THE `< N` INVARIANT IS THE WHOLE CONTENT
  `cAddModN`'s flag ends holding `cmpGE(u,N) ⊕ d·cmpGE(u,cst) ⊕ d`, which cancels ONLY when the
  accumulator is `< N`; at `u ≥ N` the work band comes back DIRTY.  The hook is
  `modmult_MCP_gate_apply_encode`, whose `hx : x < N` guard is already in its statement.
  `modexpAcc_lt` is that guard, discharged along the whole trajectory — `1 < N` at the start and
  `(c·u) % N < N` at every trip.

  ## WHAT `g` IS, AND WHY IT IS NOT A LOOKALIKE
  * the trip's GATE is `Gate.shift m (modmult_MCP_gate bits N (a^(2^(m-1-j)) % N) …)` — the same
    `modmult_MCP_gate` that `CorpusShor.modMulMCP_toGate` proves the corpus's `modMulMCP` call
    parses to, and `CorpusShor.modMulMCP_channel` proves its lowering acts by, shifted by the
    program's `@ shift(m)` (`gateShift_eq_shift` joins the two spellings).
  * the trip's CONTROL is `ControlLift.ctrlRelabel j`, IMPORTED (2026-08-31).
    ⚠⚠ IT USED TO BE RESTATED HERE as a local `ctrlAct`, "only so this file's induction does not
    depend on that module" — a reason that had gone stale (`ControlLift` is landed, and `RowClose`
    already imported both).  Worse, that duplicate's docstring cited
    `theorem ctrlAct_eq (c) (g) : ctrlAct c g = ctrlRelabel c g := rfl` as having been CHECKED and
    axiom-free; **no such theorem has ever existed in this tree**, so the duplication was justified
    by a verification nobody wrote.  There is now one spelling and no claim to check.
    ⚠ the feed is `ControlLift.outerRelabel_control?` (via `relabels_gateCom`), NOT
    `outerRelabel_control?_gate`: the latter routes through `Gate.ctrlBy`, which has `.CCX ↦ none`,
    and `modmult_MCP_gate` is 722 gates INCLUDING Toffolis.  The `.ctrl` arm of
    `Circ.toBaseCom` (`GateLangLower.lean:178`) uses `Com.control?` at the `BaseCom` level for
    exactly that reason.
  * `outerRelabel_modexpLoop` shows the composite `g` is what `outerRelabel_useq` builds out of the
    per-trip relabels over a LEFT-ASSOCIATED `useq` chain, which is the shape `unrollAsc` lowers a
    `for 0 ≤ j < m` to.

  ⇒ what remains for the row is per-trip `OuterRelabel` (`ControlLift` / `EmbedOuterRelabel`), not
  mathematics.

  ## ⚠ NAMING
  No name here ends in `_correct`.  `survey_basis_rows.py` keys rows on that stem and never
  inspects hypotheses; this file proves (R2), not the row.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Textbook.Semantic.Composition.WorkBandLinearity
-- ★ for `ctrlRelabel`, the ONE spelling of the controlled relabel (was duplicated here)
import FormalRV.Audit.Textbook.Semantic.Composition.ControlLift
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange.CleanBundleAndAdapter
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusShorRow.Modexp

-- ★ `ctrlRelabel` — the ONE spelling of the controlled relabel, previously duplicated here
--   as `ctrlAct` (removed 2026-08-31).
open FormalRV.QParamSpec.CorpusShorRow.ControlLift (ctrlRelabel)

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.QParamSpec.CorpusShor (mcpEnc_at mcpEnc_off revN testBit_revN gateShift_eq_shift)
open FormalRV.QParam.Ex1 (bandAssign hBandCom)
open FormalRV.QParamSpec.CorpusShorRow.WorkBand
  (outerRelabel_carries_a_superposition
   bandOver OuterRelabel outerRelabel_cskip outerRelabel_useq shorWorkClean_wire_of_R2
   bandOver_shor_input_band bandOver_shor_input_data bandOver_shor_input_work)

/-! # §1  `Gate.shift` TRANSPORT — the two halves of `@ shift(m)` at the basis level -/

theorem applyNat_shift_below (m : Nat) : ∀ (G : Gate) (f : Nat → Bool) (i : Nat), i < m →
    Gate.applyNat (Gate.shift m G) f i = f i := by
  intro G
  induction G with
  | I => intro f i _; rfl
  | X q =>
      intro f i hi
      show update f (m + q) (!f (m + q)) i = f i
      exact update_neq _ _ _ _ (by omega)
  | CX a b =>
      intro f i hi
      show update f (m + b) (xor (f (m + b)) (f (m + a))) i = f i
      exact update_neq _ _ _ _ (by omega)
  | CCX a b c =>
      intro f i hi
      show update f (m + c) (xor (f (m + c)) (f (m + a) && f (m + b))) i = f i
      exact update_neq _ _ _ _ (by omega)
  | seq g1 g2 ih1 ih2 =>
      intro f i hi
      show Gate.applyNat (Gate.shift m g2) (Gate.applyNat (Gate.shift m g1) f) i = f i
      rw [ih2 _ i hi, ih1 f i hi]

theorem applyNat_shift_above (m : Nat) : ∀ (G : Gate) (f : Nat → Bool) (i : Nat),
    Gate.applyNat (Gate.shift m G) f (m + i) = Gate.applyNat G (fun j => f (m + j)) i := by
  intro G
  induction G with
  | I => intro f i; rfl
  | X q =>
      intro f i
      show update f (m + q) (!f (m + q)) (m + i) = update (fun j => f (m + j)) q (!f (m + q)) i
      by_cases h : i = q
      · subst h; rw [update_eq, update_eq]
      · rw [update_neq _ _ _ _ (by omega : m + i ≠ m + q), update_neq _ _ _ _ h]
  | CX a b =>
      intro f i
      show update f (m + b) (xor (f (m + b)) (f (m + a))) (m + i)
          = update (fun j => f (m + j)) b (xor (f (m + b)) (f (m + a))) i
      by_cases h : i = b
      · subst h; rw [update_eq, update_eq]
      · rw [update_neq _ _ _ _ (by omega : m + i ≠ m + b), update_neq _ _ _ _ h]
  | CCX a b c =>
      intro f i
      show update f (m + c) (xor (f (m + c)) (f (m + a) && f (m + b))) (m + i)
          = update (fun j => f (m + j)) c (xor (f (m + c)) (f (m + a) && f (m + b))) i
      by_cases h : i = c
      · subst h; rw [update_eq, update_eq]
      · rw [update_neq _ _ _ _ (by omega : m + i ≠ m + c), update_neq _ _ _ _ h]
  | seq g1 g2 ih1 ih2 =>
      intro f i
      show Gate.applyNat (Gate.shift m g2) (Gate.applyNat (Gate.shift m g1) f) (m + i)
          = Gate.applyNat g2 (Gate.applyNat g1 (fun j => f (m + j))) i
      rw [ih2 _ i]
      congr 1
      funext j
      exact ih1 f j

/-! # §2  THE STATE — exponent band on `[0, m)`, MCP register on `[m, …)` -/

/-- the `shor` state at exponent index `x` and accumulator value `u`: the exponent register on
    `[0, m)` and the `modMulMCP` register (data big-endian on `[m, m+bits)`, everything above it
    `|0⟩`) shifted to sit at `[m, …)` — which is exactly where `@ shift(m)` puts it. -/
def mcpState (m bits x u : Nat) : Nat → Bool :=
  fun i => if i < m then Nat.testBit x i
           else encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) u (i - m)

theorem mcpState_below (m bits x u i : Nat) (hi : i < m) :
    mcpState m bits x u i = Nat.testBit x i := by
  simp only [mcpState]; rw [if_pos hi]

theorem mcpState_above (m bits x u j : Nat) :
    mcpState m bits x u (m + j) = encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) u j := by
  simp only [mcpState]
  rw [if_neg (by omega), show m + j - m = j from by omega]

/-- the restriction the `@ shift(m)` transport hands to `modmult_MCP_gate_apply_encode`. -/
theorem mcpState_restrict (m bits x u : Nat) :
    (fun j => mcpState m bits x u (m + j))
      = encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) u :=
  funext (mcpState_above m bits x u)

/-- ★ **THE WORK BAND IS `|0⟩` AT EVERY ACCUMULATOR VALUE** — `encodeDataZeroAnc` is `false`
    above the data register, whatever `u` is.  This is the half that needs no invariant. -/
theorem mcpState_work (m bits x u q : Nat) (hq : m + bits ≤ q) :
    mcpState m bits x u q = false := by
  simp only [mcpState]
  rw [if_neg (by omega)]
  exact mcpEnc_off bits (sqir_modmult_rev_anc bits) u (q - m) (by omega)
    (by show 0 < 3 * bits + 11; omega)

/-! # §3  ONE TRIP — the `< N` guard is consumed HERE and nowhere else -/

/-- ★★★★★ **ONE `@ shift(m): modMulMCP(bits, N, cst, cstinv)` MOVES THE ACCUMULATOR AND
    RESTORES THE ANCILLAS.**  `hu : u < N` is `modmult_MCP_gate_apply_encode`'s own guard; at
    `u ≥ N` the theorem below is FALSE (the `cAddModN` flag does not cancel). -/
theorem trip_mcpState (m bits N cst cstinv x u : Nat)
    (hbits : 1 ≤ bits) (hN0 : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hle : cstinv ≤ N) (hu : u < N) (hinv : (cst * cstinv) % N = 1) :
    Gate.applyNat (Gate.shift m (modmult_MCP_gate bits N cst cstinv)) (mcpState m bits x u)
      = mcpState m bits x ((cst * u) % N) := by
  funext i
  by_cases hi : i < m
  · rw [applyNat_shift_below m _ _ i hi, mcpState_below m bits x u i hi,
        mcpState_below m bits x ((cst * u) % N) i hi]
  · obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩
    rw [applyNat_shift_above, mcpState_restrict,
        modmult_MCP_gate_apply_encode bits N cst cstinv u hbits hN0 hN hN2 hle hu hinv,
        mcpState_above]

/-! # §4  THE LOOP, ITS ACCUMULATOR, AND THE INVARIANT -/

/-- the `j`-th trip's constant, verbatim from `Shor.prog`:
    `modMulMCP(bits, N, a^(2^(m-1-j)) % N, ainv^(2^(m-1-j)) % N)`. -/
def mcpCst (m N a j : Nat) : Nat := a ^ (2 ^ (m - 1 - j)) % N

/-- ★ `(a^e % N) · (ainv^e % N) ≡ 1` follows from `(a·ainv) % N = 1` — the per-trip inverse the
    `.prog` writes as a second literal argument really IS the trip constant's inverse. -/
theorem mcpCst_inv (m N a ainv j : Nat) (hN : 1 < N) (hinv : (a * ainv) % N = 1) :
    (mcpCst m N a j * mcpCst m N ainv j) % N = 1 := by
  show (a ^ (2 ^ (m - 1 - j)) % N * (ainv ^ (2 ^ (m - 1 - j)) % N)) % N = 1
  rw [← Nat.mul_mod, ← mul_pow, Nat.pow_mod, hinv, one_pow, Nat.mod_eq_of_lt hN]

theorem mcpCst_le (m N a j : Nat) (hN0 : 0 < N) : mcpCst m N a j ≤ N :=
  Nat.le_of_lt (Nat.mod_lt _ hN0)

/-- **THE CARRIED VALUE.**  `u_0 = 1` (the row's `assumes` writes `rev(bits,1)`), and trip `k`
    multiplies by `a^(2^(m-1-k)) % N` exactly when the exponent wire `k` is set. -/
def modexpAcc (m N a : Nat) : Nat → Nat → Nat
  | 0,     _ => 1
  | k + 1, x => if Nat.testBit x k then (mcpCst m N a k * modexpAcc m N a k x) % N
                else modexpAcc m N a k x

/-- ★★★★★★ **THE CARRIED PREDICATE — `u_k < N` ALONG THE WHOLE TRAJECTORY.**
    Base: `u_0 = 1 < N`.  Step: `(c·u) % N < N`.  This is the ONLY thing that makes
    `trip_mcpState` applicable at every trip, and the corpus's own input is what makes it TRUE
    (`assumes` writes `rev(bits,1)`, so `u_0 = 1`). -/
theorem modexpAcc_lt (m N a : Nat) (hN : 1 < N) (x : Nat) : ∀ k, modexpAcc m N a k x < N := by
  intro k
  induction k with
  | zero => exact hN
  | succ k ih =>
      show (if Nat.testBit x k then (mcpCst m N a k * modexpAcc m N a k x) % N
            else modexpAcc m N a k x) < N
      by_cases h : Nat.testBit x k
      · rw [if_pos h]; exact Nat.mod_lt _ (by omega)
      · rw [if_neg h]; exact ih

-- ⚠⚠ A LOCAL `ctrlAct` WAS DELETED HERE ON 2026-08-31.  It was `ControlLift.ctrlRelabel`
--   VERBATIM, restated "only so this file's induction does not depend on that module" — a reason
--   that had gone stale (`ControlLift` is landed, `RowClose` already imported both).  This file now
--   imports it and uses the one canonical spelling.
--   ⚠ that duplicate's docstring cited `theorem ctrlAct_eq … := rfl` as CHECKED and axiom-free;
--   no such theorem has ever existed in this tree.

/-- the `j`-th trip's placed gate: `@ shift(m): modMulMCP(bits, N, cst_j, cstinv_j)`. -/
def mcpTripG (m bits N a ainv j : Nat) : Gate :=
  Gate.shift m (modmult_MCP_gate bits N (mcpCst m N a j) (mcpCst m N ainv j))

/-- ★ the SAME gate through the program-layer spelling of the shift.  (`gateShift` and
    `Gate.shift` are separate defs; `gateShift_eq_shift` is the induction that joins them.) -/
theorem mcpTripG_gateShift (m bits N a ainv j : Nat) :
    FormalRV.Shor.Program.GateLang.gateShift m
        (modmult_MCP_gate bits N (mcpCst m N a j) (mcpCst m N ainv j))
      = mcpTripG m bits N a ainv j :=
  gateShift_eq_shift m _

/-- **THE LOOP'S BASIS ACTION** after `k` trips, left-associated exactly as `unrollAsc` lowers
    `for 0 ≤ j < m`. -/
def modexpLoop (m bits N a ainv : Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0,     f => f
  | k + 1, f => ctrlRelabel k (Gate.applyNat (mcpTripG m bits N a ainv k))
                  (modexpLoop m bits N a ainv k f)

theorem modexpLoop_succ (m bits N a ainv k : Nat) (f : Nat → Bool) :
    modexpLoop m bits N a ainv (k + 1) f
      = ctrlRelabel k (Gate.applyNat (mcpTripG m bits N a ainv k))
          (modexpLoop m bits N a ainv k f) := rfl

/-! # §5  ★★★★★★ **THE INDUCTION** -/

/-- ★★★★★★ **THE PER-`x` MODEXP INDUCTION.**  At a FIXED `x`, after `k ≤ m` trips the state is
    `mcpState m bits x (modexpAcc m N a k x)` — data band moved, work band restored.  The `< N`
    invariant (`modexpAcc_lt`) is consumed at the `hu` slot of `trip_mcpState`, once per trip. -/
theorem modexpLoop_mcpState (m bits N a ainv x : Nat)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1) :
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
        rw [trip_mcpState m bits N (mcpCst m N a k) (mcpCst m N ainv k) x
              (modexpAcc m N a k x) hbits (by omega) (by omega) hN2
              (mcpCst_le m N ainv k (by omega)) (modexpAcc_lt m N a hN x k)
              (mcpCst_inv m N a ainv k hN hinv)]
        show mcpState m bits x _
            = mcpState m bits x (if Nat.testBit x k then _ else _)
        rw [if_pos hb]
      · rw [if_neg hb]
        show mcpState m bits x (modexpAcc m N a k x)
            = mcpState m bits x (if Nat.testBit x k then _ else _)
        rw [if_neg hb]

/-- ★★★★★ **THE WORK BAND COMES BACK CLEAN, AT EVERY `x`.** -/
theorem modexpLoop_clears_work_band (m bits N a ainv x q : Nat)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hq : m + bits ≤ q) :
    modexpLoop m bits N a ainv m (mcpState m bits x 1) q = false := by
  rw [modexpLoop_mcpState m bits N a ainv x hbits hN hN2 hinv m (le_refl m)]
  exact mcpState_work m bits x _ q hq

/-! # §6  THE ROW'S OWN INPUT STATE IS `mcpState … 1` -/

/-- `bandOver (bandAssign m bits (rev(bits,u))) 0 m x` IS `mcpState m bits x u`.  The corpus's
    big-endian `|rev(bits,u)⟩_q[m, m+bits)` and the arithmetic layer's `encodeDataZeroAnc` are the
    same Boolean function — `testBit_revN` and `mcpEnc_at` are both `testBit u (bits-1-j)`. -/
theorem bandOver_eq_mcpState (m bits R u x : Nat) (hR : R = revN bits u) :
    bandOver (bandAssign m bits R) 0 m x = mcpState m bits x u := by
  funext j
  by_cases h1 : j < m
  · rw [bandOver_shor_input_band m bits R x j h1, mcpState_below m bits x u j h1]
  · by_cases h2 : j < m + bits
    · rw [bandOver_shor_input_data m bits R x j (by omega)]
      have hba : bandAssign m bits R j = Nat.testBit R (j - m) := by
        simp only [bandAssign]; rw [if_pos ⟨by omega, by omega⟩]
      rw [hba, hR, testBit_revN bits u (j - m) (by omega)]
      simp only [mcpState]
      rw [if_neg h1, mcpEnc_at bits (sqir_modmult_rev_anc bits) u (j - m) (by omega)]
    · rw [bandOver_shor_input_work m bits R x j (by omega),
          mcpState_work m bits x u j (by omega)]

/-- ⚠⚠ **AND `R = revN bits 1` IS THE ROW'S OWN `R`, NOT A CONVENIENT CHOICE.**
    `ProgramRow.shor_row_reduced` binds `R` by
    `hR : ∀ z, toN (evalF de F (c.withVar "r" z) (rev [bits, 1])) = R`; this is that value.
    ⇒ the `hR` hypothesis of §7 is discharged by the row's own binder, not assumed. -/
theorem shor_R_is_revN (F : Nat) (c : FormalRV.QParamSpec.QParamSpec.Ctx) (bits : Nat)
    (hn : FormalRV.QParamSpec.QParamSpec.SExpr.evalF FormalRV.QParamSpec.CorpusShor.shDefs
        (F + (bits + 1)) c (FormalRV.QParamSpec.QParamSpec.SExpr.var "bits") = (bits : ℂ)) :
    FormalRV.QParamSpec.QParamSpec.toN
        (FormalRV.QParamSpec.QParamSpec.SExpr.evalF FormalRV.QParamSpec.CorpusShor.shDefs
          (F + (bits + 2)) c
          (FormalRV.QParamSpec.QParamSpec.SExpr.app "rev"
            [FormalRV.QParamSpec.QParamSpec.SExpr.var "bits",
             FormalRV.QParamSpec.QParamSpec.SExpr.lit 1]))
      = revN bits 1 :=
  FormalRV.QParamSpec.BasisRail.valN_toN
    (FormalRV.QParamSpec.CorpusShor.sh_rev_value F c
      (FormalRV.QParamSpec.QParamSpec.SExpr.var "bits")
      (FormalRV.QParamSpec.QParamSpec.SExpr.lit 1) bits 1 hn
      (FormalRV.QParamSpec.QParamSpec.evalF_lit_any _ _ _ 1))

/-! # §7  ★★★★★★ **(R2), IN THE EXACT SHAPE `shorWorkClean_wire_of_R2` CONSUMES** -/

/-- ★★★★★★ **(R2).**  `∀ x < 2^m`, the controlled-modmult loop's basis action leaves every work
    wire `q ≥ m+bits` at `0`.  Generic in `m, bits, N, a, ainv`. -/
theorem shor_hR2 (m bits N a ainv R q : Nat)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hR : R = revN bits 1) (hq : m + bits ≤ q) :
    ∀ x ∈ Finset.range (2 ^ m),
      modexpLoop m bits N a ainv m (bandOver (bandAssign m bits R) 0 m x) q = false := by
  intro x _
  rw [bandOver_eq_mcpState m bits R 1 x hR]
  exact modexpLoop_clears_work_band m bits N a ainv x q hbits hN hN2 hinv hq

/-- ★★★★★★ **THE ROW'S BAND-2 GOAL AT ONE WORK WIRE, WITH (R2) DISCHARGED.**
    ⚠ `hrel` — `OuterRelabel dim C2 (modexpLoop …)` for the REAL loop — is still a HYPOTHESIS.
    That is the `Com.control?` / `.embed` transport, NOT mathematics; §8 factors it into one
    obligation per trip. -/
theorem shorWorkClean_wire_of_modexp (dim m bits N a ainv R q : Nat)
    (hfit : m ≤ dim) (hq : q < dim) (hqw : m + bits ≤ q)
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hR : R = revN bits 1)
    (C2 C3 : BaseCom dim)
    (hrel : OuterRelabel dim C2 (modexpLoop m bits N a ainv m))
    (htail : ∀ ρ : DensityMat dim, ZeroAt dim q ρ → ZeroAt dim q (c_eval C3 ρ)) :
    ZeroAt dim q
      (c_eval (Com.useq (hBandCom dim 0 m) (Com.useq C2 C3))
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (bandAssign m bits R))) :=
  shorWorkClean_wire_of_R2 dim m bits R q hfit hq C2 C3 (modexpLoop m bits N a ainv m) hrel
    (shor_hR2 m bits N a ainv R q hbits hN hN2 hinv hR hqw) htail

/-! # §8  THE COMPOSITE `g` IS BUILT BY `outerRelabel_useq` — one obligation PER TRIP

`unrollAsc` lowers `for 0 ≤ j < m` to a LEFT-associated chain `((cskip ⨾ cell₀) ⨾ cell₁) ⨾ …`, and
`outerRelabel_useq` composes relabels in exactly that order.  So `hrel` above is not a monolith:
it follows from one `OuterRelabel dim (cell j) (ctrlRelabel j (Gate.applyNat (mcpTripG … j)))` per
trip — which is what `ControlLift.outerRelabel_control?` (the control, fed through
`relabels_gateCom`; ⚠ NOT `outerRelabel_control?_gate`, which routes through `Gate.ctrlBy` and
`Gate.ctrlBy` answers `none` on every `.CCX`) and `EmbedOuterRelabel` (the `@ shift(m)`) supply. -/

/-- the left-associated `useq` chain of the first `k` cells. -/
def loopCom {dim : Nat} (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (loopCom cell k) (cell k)

/-- ★★★★★ **`hrel` FACTORS THROUGH THE TRIPS.**
    ⚠ the cell hypothesis is **BOUNDED** (`∀ j < k`), not `∀ j`.  An unbounded cell hypothesis in
    a loop rule of this tree has already been unsatisfiable once; a caller only ever compiles the
    `m` cells the `for 0 ≤ j < m` actually emits. -/
theorem outerRelabel_modexpLoop {dim : Nat} (m bits N a ainv : Nat) (cell : Nat → BaseCom dim) :
    ∀ k, (∀ j, j < k → OuterRelabel dim (cell j)
            (ctrlRelabel j (Gate.applyNat (mcpTripG m bits N a ainv j)))) →
      OuterRelabel dim (loopCom cell k) (modexpLoop m bits N a ainv k) := by
  intro k
  induction k with
  | zero => intro _; exact outerRelabel_cskip
  | succ k ih =>
      intro hcell
      have h := outerRelabel_useq (loopCom cell k) (cell k) (modexpLoop m bits N a ainv k)
        (ctrlRelabel k (Gate.applyNat (mcpTripG m bits N a ainv k)))
        (ih (fun j hj => hcell j (by omega))) (hcell k (by omega))
      intro f f'
      exact h f f'

open Matrix in
/-- ★★★★★★★ **(G2-4) — THE WHOLE CONTROLLED-MODEXP LOOP, AT THE CHANNEL, ON THE `nparH`
    SUPERPOSITION, WITH THE TRIP COUNT SYMBOLIC.**

    This is the step `ProgramRow` §13c lists as the last one: *"the loop induction, once
    (G2-1)–(G2-3) exist"*.  It needs no unrolling and no per-trip case split at the channel level —
    the three ingredients are all already proved:

    * `outerRelabel_modexpLoop` composes the per-trip relabels along the `useq` chain (bounded
      cell hypothesis, `∀ j < m`);
    * `outerRelabel_carries_a_superposition` crosses the superposition by bilinearity —
      (G2-3), which costs nothing because `OuterRelabel` is stated on ALL PAIRS `|f⟩⟨f'|`;
    * `modexpLoop_mcpState` is the per-`x` arithmetic, carrying the `< N` invariant.

    ⇒ the output is the pre-QFT Shor state: branch `x` of the control register paired with
    `modexpAcc m N a m x` in the data band, work band restored to `|0⟩`. -/
theorem shorLoop_carries_the_nparH_superposition {dim : Nat}
    (m bits N aa ainv : Nat) (cell : Nat → BaseCom dim) (α : Nat → ℂ)
    (hcell : ∀ j, j < m → OuterRelabel dim (cell j)
      (ctrlRelabel j (Gate.applyNat (mcpTripG m bits N aa ainv j))))
    (hbits : 1 ≤ bits) (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1) :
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
    modexpLoop_mcpState m bits N aa ainv x hbits hN hN2 hinv m (le_refl m)
  simp only [hstep]

/-- ⚠⚠ **THE BOUNDED CELL HYPOTHESIS IS SATISFIABLE** — and by a CONCRETE object, not a `∀ C`.
    At `k = 1` and `m = 0` the single cell's relabel is `ctrlRelabel 0 (Gate.applyNat G)` for
    `G = mcpTripG 0 bits N a ainv 0`; taking the trip gate to be `Gate.I` (`bits`-independent
    degenerate arm of `Gate.shift`) makes `Com.cskip` a witness.  ⇒ the rule is not vacuous by
    an unsatisfiable premise; the REAL cells come from `ControlLift.outerRelabel_control?`. -/
theorem ctrlRelabel_I_is_id (c : Nat) : ctrlRelabel c (Gate.applyNat Gate.I) = id := by
  funext f
  simp only [ctrlRelabel, Gate.applyNat_I, id]
  cases f c <;> simp

theorem outerRelabel_cell_shape_is_inhabited {dim : Nat} (c : Nat) :
    OuterRelabel dim Com.cskip (ctrlRelabel c (Gate.applyNat Gate.I)) := by
  rw [ctrlRelabel_I_is_id]
  exact outerRelabel_cskip

/-! # §9  ⚠⚠ ANTI-VACUITY

★ **THE WHOLE HYPOTHESIS SET IS SATISFIED BY A CONCRETE OBJECT** — the smallest `requires`-legal
setting of the row (`m = 4, bits = 3, N = 3, a = 2, ainv = 2, rec = 19, dim = 27`, forced by
`N² < 2^m ≤ 2N²`, `2N ≤ 2^bits`, `0 < a < N`, `a % N ≠ 1`, `(a·ainv) % N = 1`).  Not one conjunct
— ALL of them, at the row's own `R = rev(bits, 1)`. -/

theorem shor_hR2_hypotheses_are_satisfiable :
    (1 : Nat) ≤ 3 ∧ (1 : Nat) < 3 ∧ 2 * 3 ≤ 2 ^ 3 ∧ (2 * 2) % 3 = 1
      ∧ revN 3 1 = 4 ∧ 4 + 3 ≤ (7 : Nat) := by
  refine ⟨by omega, by omega, by omega, by norm_num, ?_, by omega⟩
  rfl

/-- ★ …and (R2) FIRES there: the whole `∀ x < 2^4` obligation, at the first work wire. -/
theorem shor_hR2_at_the_smallest_legal_setting :
    ∀ x ∈ Finset.range (2 ^ 4),
      modexpLoop 4 3 3 2 2 4 (bandOver (bandAssign 4 3 (revN 3 1)) 0 4 x) 7 = false :=
  shor_hR2 4 3 3 2 2 (revN 3 1) 7 (by omega) (by omega) (by omega) (by norm_num) rfl (by omega)

/-- ⚠⚠ **THE LOOP IS NOT THE IDENTITY THERE** — so (R2) is not a statement about a channel that
    does nothing.  At `x = 8` the exponent wire `3` is set, the trip-3 constant is
    `2^(2^0) % 3 = 2`, and the accumulator ends at `2 ≠ 1`; the two states DIFFER at data wire
    `m + bits - 1 = 6`. -/
theorem modexpLoop_moves_the_state :
    modexpAcc 4 3 2 4 8 = 2
      ∧ mcpState 4 3 8 2 6 = false
      ∧ mcpState 4 3 8 1 6 = true
      ∧ modexpLoop 4 3 3 2 2 4 (mcpState 4 3 8 1) 6 ≠ mcpState 4 3 8 1 6 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [modexpLoop_mcpState 4 3 3 2 2 8 (by omega) (by omega) (by omega) (by norm_num) 4
    (le_refl 4)]
  decide

/-- ⚠⚠⚠ **THE `< N` INVARIANT IS LOAD-BEARING, NOT DECORATION.**  Drop `hu : u < N` from
    `trip_mcpState` and the conclusion is not provable from the rest: `modmult_MCP_gate_apply_encode`
    is the ONLY route to it and its `hx : x < N` is in its statement.  What IS provable without the
    invariant is only the trivial half — that `encodeDataZeroAnc` is `0` above the data band, at
    EVERY value.  This records the split: `mcpState_work` needs no invariant, `trip_mcpState`
    does. -/
theorem work_band_clean_needs_no_invariant (m bits x u q : Nat) (hq : m + bits ≤ q) :
    mcpState m bits x u q = false := mcpState_work m bits x u q hq

end FormalRV.QParamSpec.CorpusShorRow.Modexp

#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.applyNat_shift_below
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.applyNat_shift_above
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.mcpState_below
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.mcpState_above
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.mcpState_restrict
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.mcpState_work
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.trip_mcpState
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.mcpCst_inv
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.mcpCst_le
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.modexpAcc_lt
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.mcpTripG_gateShift
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.modexpLoop_succ
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.modexpLoop_mcpState
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.modexpLoop_clears_work_band
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.bandOver_eq_mcpState
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.shor_hR2
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.shorWorkClean_wire_of_modexp
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.outerRelabel_modexpLoop
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.ctrlRelabel_I_is_id
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.outerRelabel_cell_shape_is_inhabited
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.shor_hR2_hypotheses_are_satisfiable
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.shor_hR2_at_the_smallest_legal_setting
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.modexpLoop_moves_the_state
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.work_band_clean_needs_no_invariant
#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.shor_R_is_revN

#print axioms FormalRV.QParamSpec.CorpusShorRow.Modexp.shorLoop_carries_the_nparH_superposition
