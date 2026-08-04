/-
  FormalRV.Descent.OracleSideConditions
  ─────────────────────────────────────
  **THE REAL SHOR ORACLE'S `PPMProg` SIDE CONDITIONS, PARAMETRICALLY.**

  `ExactShorPPM.exactShorPPM n k m anc g` and every theorem about it carry two side conditions on
  the oracle gate: `opsOK g = true` and `width g ≤ n`.  Until now the only discharge was
  `demoOracle15_opsOK` / `demoOracle15_width` — `by decide` on a TOY gate
  (`CCX 8 9 10 ⨾ CX 8 9`).  That made the witness an instance of a schema rather than the frozen
  program, and it is exactly the shape the owner's standing rule forbids in a general theorem.

  ## The observation that makes this free

  `Gate.WellTyped` (`Arithmetic/GateToUCom.lean:109`) already contains, constructor by constructor,
  EXACTLY the two things wanted:

      | Gate.CX a b    => a < dim ∧ b < dim ∧ a ≠ b
      | Gate.CCX a b c => a < dim ∧ b < dim ∧ c < dim ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

  the DISTINCTNESS conjuncts are `opsOK` (`PauliRotation/Compiler/GateBridge.lean:66`), and the
  INDEX BOUNDS are `width ≤ dim` (`Resource/GateCount.lean:94`).  So both side conditions are
  projections of a predicate the repo already proves for the real oracle, **for all parameters**:

      modmult_MCP_gate_wellTyped (bits N a ainv) (hbits) (hN_pos) (hN) (hN2)
        : Gate.WellTyped (modmult_total_dim bits) (modmult_MCP_gate bits N a ainv)
      -- Arithmetic/ModMult/Internal/AccumulatorRange/CleanBundleAndAdapter.lean:455

  `GateDictionary.wellTyped_of_opsOK_width` (`Descent/GateDictionary.lean:128`) is the FORWARD
  direction; nothing went back.  §1 supplies the converse, by structural induction over `Gate`.

  Note `modmult_total_dim bits = bits + sqir_modmult_rev_anc bits` (`ModMult/ModMultDef.lean:81`) —
  literally the register width `probability_of_success` and `SuccessBound.compilerOracleFamily` use,
  so §2 lands at the width the success chain already speaks about.

  ## Honest scope

  * This closes the ORACLE-GATE side conditions at every `(bits, N, a, ainv)` satisfying the
    modmult preconditions.  It does NOT by itself make `exactShorPPM` the frozen program: the
    frozen stage-2 loop is `forRange j (ctrl j (embed m (call "modMulMCP" …)))`, and compiling
    THAT to a single `Gate` for all `m` still rests on `OracleFaithful.elimOK_at_E2`, which is
    discharged only at `E2 = [m=2, bits=2, N=3]`.  Named, not hidden — see that module's own note.
  * No `decide` anywhere in this file.  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Descent.GateDictionary
import FormalRV.Descent.PPMCompile
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange.CleanBundleAndAdapter
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.OracleSideConditions

open FormalRV.Framework FormalRV.PauliRotation FormalRV.Resource FormalRV.BQAlgo FormalRV.Descent
open FormalRV.Shor.Program.GateLang (gateShift)

/-! ## §1. `Gate.WellTyped` projects onto both side conditions. -/

/-- **`WellTyped ⇒ opsOK`.**  The distinctness conjuncts of `Gate.WellTyped` ARE `opsOK`. -/
theorem opsOK_of_wellTyped : ∀ (dim : Nat) (g : Gate), Gate.WellTyped dim g → opsOK g = true := by
  intro dim g
  induction g with
  | I => intro _; rfl
  | X q => intro _; rfl
  | CX c t => intro h; simpa [opsOK] using h.2.2
  | CCX a b t =>
      intro h
      obtain ⟨_, _, _, hab, hat, hbt⟩ := h
      simp [opsOK, hab, hat, hbt]
  | seq x y ihx ihy => intro h; simp [opsOK, ihx h.1, ihy h.2]

/-- **`WellTyped ⇒ width ≤ dim`.**  The index bounds of `Gate.WellTyped` ARE the width bound. -/
theorem width_le_of_wellTyped : ∀ (dim : Nat) (g : Gate), Gate.WellTyped dim g → width g ≤ dim := by
  intro dim g
  induction g with
  | I => intro _; simp [width]
  | X q => intro h; simpa [width] using h
  | CX c t =>
      intro h
      obtain ⟨hc, ht, _⟩ := h
      simp only [width, Nat.max_le]; omega
  | CCX a b t =>
      intro h
      obtain ⟨ha, hb, ht, _, _, _⟩ := h
      simp only [width, Nat.max_le]; omega
  | seq x y ihx ihy =>
      intro h
      simp only [width, Nat.max_le]
      exact ⟨ihx h.1, ihy h.2⟩

/-! ## §2. Hence the REAL oracle's side conditions, at every parameter. -/

/-- **★★★ `opsOK` FOR THE REAL SHOR ORACLE, PARAMETRICALLY.**  No `decide`, no toy gate. -/
theorem modmult_opsOK (bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (modmult_MCP_gate bits N a ainv) = true :=
  opsOK_of_wellTyped _ _ (modmult_MCP_gate_wellTyped bits N a ainv hbits hN_pos hN hN2)

/-- **★★★ `width` FOR THE REAL SHOR ORACLE, PARAMETRICALLY**, at the register width the success
chain already uses (`modmult_total_dim bits = bits + sqir_modmult_rev_anc bits`). -/
theorem modmult_width_le (bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    width (modmult_MCP_gate bits N a ainv) ≤ modmult_total_dim bits :=
  width_le_of_wellTyped _ _ (modmult_MCP_gate_wellTyped bits N a ainv hbits hN_pos hN hN2)

/-- The per-iterate oracle of the QPE family `a^(2^i) mod N`, which is what
`SuccessBound.compilerOracleFamily` scores — side conditions at every `i`. -/
theorem modmult_family_opsOK (bits N a ainv i : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)) = true :=
  modmult_opsOK bits N _ _ hbits hN_pos hN hN2

theorem modmult_family_width_le (bits N a ainv i : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    width (modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N))
      ≤ modmult_total_dim bits :=
  modmult_width_le bits N _ _ hbits hN_pos hN hN2

/-! ## §3. …and they survive the `embed`, which is what `ElimOK` actually asks about.

`Circ.toGate`'s embed arm is `gateShift (o.eval env) (b.toGate env)` (`GateLang.lean:297`), so the
frozen stage-2 body `embed (var "m") (call "modMulMCP" …)` compiles to
`gateShift m (modmult_MCP_gate bits N _ _)`.  `CtrlElim.ElimOK` (`CtrlElim.lean:1130`) asks, at a
`ctrl` node, for exactly three facts about that gate — conjuncts 8, 9, 10:

    width (Circ.toGate env b) ≤ anc
    avoids (cw.eval env) (Circ.toGate env b) = true
    opsOK (Circ.toGate env b) = true

§1–§2 give the unshifted versions at every parameter; this section transports them through the
shift.  Together they discharge the three conjuncts of `ElimOK` that are NOT syntactic — which is
what `OracleFaithful.elimOK_at_E2` currently gets by `decide` at `E2 = [m=2, bits=2, N=3]`. -/

/-- Shifting preserves `opsOK`: distinctness is translation-invariant. -/
theorem opsOK_gateShift (k : Nat) : ∀ g : Gate, opsOK (gateShift k g) = opsOK g := by
  intro g
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => simp [gateShift, opsOK]
  | CCX a b t => simp [gateShift, opsOK]
  | seq x y ihx ihy => simp [gateShift, opsOK, ihx, ihy]

/-- A shifted gate lives in `[k, k + width g)`. -/
theorem width_gateShift_le (k : Nat) : ∀ g : Gate, width (gateShift k g) ≤ k + width g := by
  intro g
  induction g with
  | I => simp [gateShift, width]
  | X q => simp [gateShift, width]
  | CX c t => simp only [gateShift, width, Nat.max_le]; omega
  | CCX a b t => simp only [gateShift, width, Nat.max_le]; omega
  | seq x y ihx ihy =>
      simp only [gateShift, width, Nat.max_le]
      exact ⟨le_trans ihx (by omega), le_trans ihy (by omega)⟩

/-- **A shifted gate touches no wire below the shift**, so it `avoids` every index `< k`.
`ElimOK` conjunct 9, parametrically: the loop's control wire `j < m` is untouched by a body
embedded at offset `m`.  This is the conjunct that most obviously LOOKED like it needed the
concrete loop range, and does not. -/
theorem avoids_gateShift (c k : Nat) (hck : c < k) :
    ∀ g : Gate, avoids c (gateShift k g) = true := by
  intro g
  induction g with
  | I => rfl
  | X q => simp [gateShift, avoids]; omega
  | CX a t => simp [gateShift, avoids]; omega
  | CCX a b t => simp [gateShift, avoids]; omega
  | seq x y ihx ihy => simp [gateShift, avoids, ihx, ihy]

/-! ### The three non-syntactic `ElimOK` conjuncts, assembled at the real oracle. -/

/-- **★★★ `ElimOK` CONJUNCT 10 FOR THE FROZEN STAGE-2 BODY, AT EVERY PARAMETER.** -/
theorem embedded_modmult_opsOK (m bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (gateShift m (modmult_MCP_gate bits N a ainv)) = true := by
  rw [opsOK_gateShift]
  exact modmult_opsOK bits N a ainv hbits hN_pos hN hN2

/-- **★★★ `ElimOK` CONJUNCT 8 FOR THE FROZEN STAGE-2 BODY, AT EVERY PARAMETER.**  The ancilla
budget the loop needs is `m + modmult_total_dim bits` — explicit, not measured at an instance. -/
theorem embedded_modmult_width_le (m bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hanc : m + modmult_total_dim bits ≤ anc) :
    width (gateShift m (modmult_MCP_gate bits N a ainv)) ≤ anc :=
  le_trans (le_trans (width_gateShift_le m _)
    (Nat.add_le_add_left (modmult_width_le bits N a ainv hbits hN_pos hN hN2) m)) hanc

/-- **★★★ `ElimOK` CONJUNCT 9 FOR THE FROZEN STAGE-2 BODY, AT EVERY LOOP ITERATION.**  The control
wire at iteration `j < m` is below the embed offset `m`, hence untouched. -/
theorem embedded_modmult_avoids (m bits N a ainv j : Nat) (hj : j < m) :
    avoids j (gateShift m (modmult_MCP_gate bits N a ainv)) = true :=
  avoids_gateShift j m hj _

#verify_clean FormalRV.Descent.OracleSideConditions.opsOK_gateShift
#verify_clean FormalRV.Descent.OracleSideConditions.width_gateShift_le
#verify_clean FormalRV.Descent.OracleSideConditions.avoids_gateShift
#verify_clean FormalRV.Descent.OracleSideConditions.embedded_modmult_opsOK
#verify_clean FormalRV.Descent.OracleSideConditions.embedded_modmult_width_le
#verify_clean FormalRV.Descent.OracleSideConditions.embedded_modmult_avoids
#verify_clean FormalRV.Descent.OracleSideConditions.opsOK_of_wellTyped
#verify_clean FormalRV.Descent.OracleSideConditions.width_le_of_wellTyped
#verify_clean FormalRV.Descent.OracleSideConditions.modmult_opsOK
#verify_clean FormalRV.Descent.OracleSideConditions.modmult_width_le
#verify_clean FormalRV.Descent.OracleSideConditions.modmult_family_opsOK
#verify_clean FormalRV.Descent.OracleSideConditions.modmult_family_width_le

end FormalRV.Descent.OracleSideConditions
