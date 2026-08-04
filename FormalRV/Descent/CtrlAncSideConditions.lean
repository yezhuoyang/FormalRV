/-
  FormalRV.Descent.CtrlAncSideConditions
  ──────────────────────────────────────
  **THE SIDE CONDITIONS FOR ANCILLA-MEDIATED CONTROL, PARAMETRICALLY.**

  `PPMCompile.ctrlAnc` (`:502`) is the repo's ancilla-mediated control — necessary because
  `Gate.ctrlBy .CCX = none` (`GateLang.lean:966`): a Toffoli has no direct controlled form in the
  `Gate` IR.  It ships one semantic theorem (`applyNat_ctrlAnc`, `:581`) and one monotonicity
  theorem (`ctrlAnc_mono`, `:570`), and its own header names the route this file starts down
  (`PPMCompile.lean:356`):

      "§5 supplies the missing ingredient (`applyNat_ctrlAnc`: quantum control IS implementable,
       with one fresh ancilla per Toffoli); wiring it in means threading a control context through
       `rots?` and replacing `toGate?` with `ctrlAnc ∘ toGate?` as the reference."

  What blocked that wiring is that `ctrlAnc` has **no `opsOK` and no `width` lemma at all** — and
  those are exactly what `ExactShorPPM.exactShorPPM_wf` and `lowerFlatN_wf` demand of any gate they
  compile.  This file supplies them, by structural induction, at every parameter.

  ## Why a wire-range predicate is the right hypothesis

  `ctrlAnc c anc g` emits `CX c q` / `CCX c a b` / `CCX c a anc`, so `opsOK` of the result needs the
  control wire `c` to be DISTINCT from every wire of `g`, and the ancilla `anc` to be distinct from
  both.  In QPE stage 2 that is automatic and for a structural reason: the oracle is
  `gateShift m g₀`, so its wires sit in `[m, m + width g₀)` while the control wire is `i < m`.
  §1 makes that the hypothesis (`wiresIn`), §2 proves it holds of every `gateShift`, and §3 gets
  `opsOK`/`width` from it.  No `decide` anywhere — the owner's standing rule, and unavoidable here
  anyway: at N=15 the controlled-powers stage carries ~3200 ancillas.

  ## Honest scope

  * §1–§4 are the STRUCTURAL side conditions; §5 adds the SEMANTIC step at matrix level
    (`applyMat_ctrlAnc`).  That step is short because `applyMat` is *defined* in terms of
    `Gate.applyNat` (`BasisAction.lean:232`), so lifting `applyNat_ctrlAnc` is a push through the
    definition rather than a new development.
  * What is still NOT here: the assembly of the `k+1` controlled powers into one gate with the
    `revIndex` reindexing, and the relation of that assembly to
    `WholeProgramExact.shorOracleStage` at `uc_eval` level (which additionally needs
    `GateDictionary.uc_eval_toUCom_eq_revPerm_conj`, the MSB/LSB conjugation).  Named, not hidden.
  * ⚠ **RESOURCE WARNING, and it is large.**  `ctrlAnc` allocates one fresh ancilla per Toffoli and
    NEVER reuses them (`.seq` threads the counter forward, `ctrlAnc_snd_eq`).  Every ancilla is in
    fact restored immediately by the cancelling outer `CCX` pair, so ONE wire would suffice.  At
    N=15 that is ≈400 Toffoli × 8 powers ≈ 3200 ancillas where ~1 is needed.  Correctness is
    unaffected; any RESOURCE number read off a `ctrlAnc`-built program is therefore wildly
    pessimistic and must not be quoted as Shor's cost.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.PPMCompile
import FormalRV.Descent.OracleSideConditions
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.CtrlAncSideConditions

open FormalRV.Framework FormalRV.PauliRotation FormalRV.Resource FormalRV.BQAlgo FormalRV.Descent
open FormalRV.Shor.Program.GateLang (gateShift)

/-! ## §1. The wire-range predicate, and the ancilla count. -/

/-- Every qubit index of `g` lies in `[lo, hi)`. -/
def wiresIn (lo hi : Nat) : Gate → Bool
  | .I         => true
  | .X q       => decide (lo ≤ q) && decide (q < hi)
  | .CX a b    => decide (lo ≤ a) && decide (a < hi) && decide (lo ≤ b) && decide (b < hi)
  | .CCX a b t => decide (lo ≤ a) && decide (a < hi) && decide (lo ≤ b) && decide (b < hi)
                    && decide (lo ≤ t) && decide (t < hi)
  | .seq g h   => wiresIn lo hi g && wiresIn lo hi h

/-- Ancillas `ctrlAnc` consumes: one per Toffoli, never reused. -/
def toffCount : Gate → Nat
  | .I | .X _ | .CX _ _ => 0
  | .CCX _ _ _          => 1
  | .seq g h            => toffCount g + toffCount h

/-- **The exact ancilla cost.**  Stated so the resource warning in the header is a theorem, not
prose: the counter advances by exactly the Toffoli count. -/
theorem ctrlAnc_snd_eq (c : Nat) : ∀ (g : Gate) (anc : Nat),
    (ctrlAnc c anc g).2 = anc + toffCount g := by
  intro g
  induction g with
  | I => intro anc; simp [ctrlAnc, toffCount]
  | X q => intro anc; simp [ctrlAnc, toffCount]
  | CX a b => intro anc; simp [ctrlAnc, toffCount]
  | CCX a b t => intro anc; simp [ctrlAnc, toffCount]
  | seq x y ihx ihy => intro anc; simp only [ctrlAnc, toffCount, ihy, ihx]; omega

theorem wiresIn_mono_hi (lo hi hi' : Nat) (h : hi ≤ hi') :
    ∀ g : Gate, wiresIn lo hi g = true → wiresIn lo hi' g = true := by
  intro g
  induction g with
  | I => intro _; rfl
  | X q => intro hw; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢; omega
  | CX a b => intro hw; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢; omega
  | CCX a b t => intro hw; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢; omega
  | seq x y ihx ihy =>
      intro hw
      simp only [wiresIn, Bool.and_eq_true] at hw ⊢
      exact ⟨ihx hw.1, ihy hw.2⟩

/-! ## §2. Every `gateShift` satisfies it — this is why QPE's control wire is automatically safe. -/

/-- **★★ THE STRUCTURAL REASON CONTROL IS SAFE IN QPE.**  `gateShift off g` lives exactly in
`[off, off + width g)`, so a control wire `< off` is distinct from all of it — at every parameter,
with no case analysis on the oracle. -/
theorem wiresIn_gateShift (off : Nat) :
    ∀ g : Gate, wiresIn off (off + width g) (gateShift off g) = true := by
  intro g
  induction g with
  | I => rfl
  | X q => simp only [gateShift, width, wiresIn, Bool.and_eq_true, decide_eq_true_eq]; omega
  | CX a b => simp only [gateShift, width, wiresIn, Bool.and_eq_true, decide_eq_true_eq]; omega
  | CCX a b t => simp only [gateShift, width, wiresIn, Bool.and_eq_true, decide_eq_true_eq]; omega
  | seq x y ihx ihy =>
      simp only [gateShift, width, wiresIn, Bool.and_eq_true]
      exact ⟨wiresIn_mono_hi off (off + width x) _ (by omega) _ ihx,
             wiresIn_mono_hi off (off + width y) _ (by omega) _ ihy⟩

/-! ## §3. Hence `ctrlAnc`'s two missing side conditions. -/

/-- **★★★ `ctrlAnc` PRESERVES `opsOK`.**  Control strictly below the body's wires, ancillas
strictly above.  Structural induction; no `decide` on the gate. -/
theorem opsOK_ctrlAnc (c lo hi : Nat) (hc : c < lo) :
    ∀ (g : Gate) (anc : Nat), wiresIn lo hi g = true → opsOK g = true → hi ≤ anc →
      opsOK (ctrlAnc c anc g).1 = true := by
  intro g
  induction g with
  | I => intro anc _ _ _; rfl
  | X q =>
      intro anc hw _ _
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp [ctrlAnc, opsOK]; omega
  | CX a b =>
      intro anc hw ho _
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [opsOK, decide_eq_true_eq] at ho
      simp [ctrlAnc, opsOK, ho]
      omega
  | CCX a b t =>
      intro anc hw ho hanc
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [opsOK, Bool.and_eq_true, decide_eq_true_eq] at ho
      simp [ctrlAnc, opsOK]
      omega
  | seq x y ihx ihy =>
      intro anc hw ho hanc
      simp only [wiresIn, Bool.and_eq_true] at hw
      simp only [opsOK, Bool.and_eq_true] at ho
      simp only [ctrlAnc, opsOK, Bool.and_eq_true]
      exact ⟨ihx anc hw.1 ho.1 hanc,
             ihy _ hw.2 ho.2 (le_trans hanc (ctrlAnc_mono c x anc))⟩

/-- **★★★ THE WIDTH BOUND.**  The controlled body fits under its own final ancilla counter, so
`ctrlPowersGate` has an EXPLICIT width `anc + toffCount g` (via `ctrlAnc_snd_eq`). -/
theorem width_ctrlAnc_le (c lo hi : Nat) (hc : c < lo) :
    ∀ (g : Gate) (anc : Nat), wiresIn lo hi g = true → hi ≤ anc →
      width (ctrlAnc c anc g).1 ≤ (ctrlAnc c anc g).2 := by
  intro g
  induction g with
  | I => intro anc _ _; simp [ctrlAnc, width]
  | X q =>
      intro anc hw hanc
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [ctrlAnc, width, Nat.max_le]; omega
  | CX a b =>
      intro anc hw hanc
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [ctrlAnc, width, Nat.max_le]; omega
  | CCX a b t =>
      intro anc hw hanc
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [ctrlAnc, width, Nat.max_le]; omega
  | seq x y ihx ihy =>
      intro anc hw hanc
      simp only [wiresIn, Bool.and_eq_true] at hw
      have h2 : (ctrlAnc c anc x).2 ≤ (ctrlAnc c (ctrlAnc c anc x).2 y).2 := ctrlAnc_mono c y _
      simp only [ctrlAnc, width, Nat.max_le]
      exact ⟨le_trans (ihx anc hw.1 hanc) h2,
             ihy _ hw.2 (le_trans hanc (ctrlAnc_mono c x anc))⟩

/-! ## §4. Assembled at the REAL Shor oracle, at every parameter. -/

/-- **★★★ ONE CONTROLLED POWER OF THE REAL ORACLE IS `opsOK`.**  Control wire `i < k` (a phase
wire), body `gateShift k (modmult_MCP_gate …)` (the real modular multiplier), ancillas above both.
Reuses `OracleSideConditions.modmult_opsOK` / `opsOK_gateShift`; no `decide`. -/
theorem ctrlPower_opsOK (i k bits N a ainv anc : Nat) (hik : i < k)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hanc : k + width (modmult_MCP_gate bits N a ainv) ≤ anc) :
    opsOK (ctrlAnc i anc (gateShift k (modmult_MCP_gate bits N a ainv))).1 = true := by
  refine opsOK_ctrlAnc i k (k + width (modmult_MCP_gate bits N a ainv)) hik _ anc
    (wiresIn_gateShift k _) ?_ hanc
  rw [OracleSideConditions.opsOK_gateShift]
  exact OracleSideConditions.modmult_opsOK bits N a ainv hbits hN_pos hN hN2

/-- **★★★ ONE CONTROLLED POWER OF THE REAL ORACLE HAS AN EXPLICIT WIDTH.** -/
theorem ctrlPower_width_le (i k bits N a ainv anc : Nat) (hik : i < k)
    (hanc : k + width (modmult_MCP_gate bits N a ainv) ≤ anc) :
    width (ctrlAnc i anc (gateShift k (modmult_MCP_gate bits N a ainv))).1
      ≤ anc + toffCount (gateShift k (modmult_MCP_gate bits N a ainv)) := by
  rw [← ctrlAnc_snd_eq i _ anc]
  exact width_ctrlAnc_le i k (k + width (modmult_MCP_gate bits N a ainv)) hik _ anc
    (wiresIn_gateShift k _) hanc

/-! ## §5. THE SEMANTIC STEP, at matrix level.

`applyMat` is *defined* pointwise from `Gate.applyNat` (`BasisAction.lean:232`):

    applyMat n g i j = if ∀ k < n, i.testBit k = Gate.applyNat g (j.testBit ·) k then 1 else 0

so `applyNat_ctrlAnc` transports through it directly — no reindexing lemma, no `funbool_to_nat`
detour.  The clean-ancilla condition becomes a hypothesis on the COLUMN index `j`: bits in
`[anc, n)` must be zero (bits `≥ n` are zero automatically since `j < 2^n`). -/

theorem applyNat_I (f : Nat → Bool) : Gate.applyNat Gate.I f = f := rfl

/-- **★★★ ANCILLA-MEDIATED CONTROL IS THE CONTROLLED MATRIX.**  On the clean-ancilla subspace,
`applyMat` of `ctrlAnc c anc g` is `applyMat` of `g` on the branch where the control bit is set and
the identity on the branch where it is not.  This is the semantic ingredient the controlled-powers
stage needs, and it holds at every `n`, `c`, `anc`, `g`. -/
theorem applyMat_ctrlAnc (n c anc : Nat) (g : Gate)
    (hc : c < anc) (hw : width g ≤ anc) (hav : avoids c g = true) (hops : opsOK g = true)
    (i j : Fin (2 ^ n))
    (hj : ∀ k, anc ≤ k → k < n → (j : Nat).testBit k = false) :
    applyMat n (ctrlAnc c anc g).1 i j
      = if (j : Nat).testBit c then applyMat n g i j else applyMat n Gate.I i j := by
  have hclean : ∀ b, anc ≤ b → (fun b => (j : Nat).testBit b) b = false := by
    intro b hb
    by_cases hbn : b < n
    · exact hj b hb hbn
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have key := applyNat_ctrlAnc c g anc (fun b => (j : Nat).testBit b) hc hw hav hops hclean
  by_cases hb : (j : Nat).testBit c
  · simp only [applyMat, key, hb, if_true]
  · simp only [applyMat, key, hb, applyNat_I]
    simp

/-- The real oracle's controlled power, semantically — §4's side conditions feeding §5. -/
theorem applyMat_ctrlPower (n i k bits N a ainv anc : Nat) (hik : i < k)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hanc : k + width (modmult_MCP_gate bits N a ainv) ≤ anc)
    (x y : Fin (2 ^ n))
    (hy : ∀ q, anc ≤ q → q < n → (y : Nat).testBit q = false) :
    applyMat n (ctrlAnc i anc (gateShift k (modmult_MCP_gate bits N a ainv))).1 x y
      = if (y : Nat).testBit i
        then applyMat n (gateShift k (modmult_MCP_gate bits N a ainv)) x y
        else applyMat n Gate.I x y :=
  applyMat_ctrlAnc n i anc _ (by omega)
    (le_trans (OracleSideConditions.width_gateShift_le k _) (by omega))
    (OracleSideConditions.avoids_gateShift i k hik _)
    (by rw [OracleSideConditions.opsOK_gateShift]
        exact OracleSideConditions.modmult_opsOK bits N a ainv hbits hN_pos hN hN2)
    x y hy

#verify_clean FormalRV.Descent.CtrlAncSideConditions.applyNat_I
#verify_clean FormalRV.Descent.CtrlAncSideConditions.applyMat_ctrlAnc
#verify_clean FormalRV.Descent.CtrlAncSideConditions.applyMat_ctrlPower
#verify_clean FormalRV.Descent.CtrlAncSideConditions.ctrlAnc_snd_eq
#verify_clean FormalRV.Descent.CtrlAncSideConditions.wiresIn_mono_hi
#verify_clean FormalRV.Descent.CtrlAncSideConditions.wiresIn_gateShift
#verify_clean FormalRV.Descent.CtrlAncSideConditions.opsOK_ctrlAnc
#verify_clean FormalRV.Descent.CtrlAncSideConditions.width_ctrlAnc_le
#verify_clean FormalRV.Descent.CtrlAncSideConditions.ctrlPower_opsOK
#verify_clean FormalRV.Descent.CtrlAncSideConditions.ctrlPower_width_le

end FormalRV.Descent.CtrlAncSideConditions
