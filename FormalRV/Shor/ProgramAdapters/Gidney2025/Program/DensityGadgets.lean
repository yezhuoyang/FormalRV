import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityValue
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ THREE MORE SHIPPED GADGETS, FULLY CORRECT ON THE DENSITY RAIL

`CircTwoRailBridge` §6 (`slFwd_channel_is_applyNat`) carries ANY forward straight-line gadget's
`Circ.applyNat` value to its quantum channel with no per-gadget `Gate` lemma.  This module cashes
that in three times over, for gadgets that already had COMPLETE bit-value specifications:

| gadget | what it is | spec carried |
|---|---|---|
| `finalCxCascade` | the addend→value copy inside the adder | value + frame + addend preserved |
| `loadConst`      | loads a classical constant into the addend band | value + frame + **decodes to `d % 2^W`** |
| `prepMaskedP`    | loads `p` gated on a flag qubit | value + frame |

Each statement is TOTAL: a value clause pinning the band and a frame clause pinning everything
outside it, so nothing is left unaccounted for.

★ Zero new arithmetic.  Every proof below is the bridge plus a citation of a theorem `Inline.lean`
already had — which is what a floor between two towers is for.
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.WindowedCircuit (cxCascade)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue (cxCascade_wellTyped_lt)
open FormalRV.Shor.Program.Gidney2025Direct

set_option autoImplicit false

/-! ## §1. `finalCxCascade` — the addend→value copy

In Gidney's stride-3 layout wire `3i` is addend bit `i` and `3i+1` is value bit `i`, so this is the
cascade that XORs the addend into the running value: the step between the forward carry sweep and
the measured reverse. -/

theorem finalCx_slFwd : slFwd finalCxCascadeBody = true := rfl

theorem finalCx_lowers (dim n : Nat) :
    ((finalCxCascadeBody.toBaseCom [] dim [("n", n)] 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim []
    finalCxCascadeBody rfl _ 0

/-- **★★★★★ THE ADDEND→VALUE COPY, ON THE DENSITY RAIL — TOTAL.**  Every value wire ends XORed with
its addend wire, every other wire is untouched, and the addend register is preserved (which is what
lets the caller run the cascade twice to undo it). -/
theorem finalCx_channel_total (dim : Nat) (hd : 0 < dim) (n : Nat)
    (hwt : ∀ g : Gate, finalCxCascadeBody.toGate? [("n", n)] [] = some g → Gate.WellTyped dim g)
    (f : Nat → Bool) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      finalCxCascadeBody.toBaseCom [] dim [("n", n)] 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < n → f' (3 * i + 1) = xor (f (3 * i + 1)) (f (3 * i)))
        ∧ (∀ q, (∀ i, i < n → q ≠ 3 * i + 1) → f' q = f q)
        ∧ (∀ i, f' (3 * i) = f (3 * i)) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (finalCx_lowers dim n)
  refine ⟨C, Circ.applyNat [("n", n)] finalCxCascadeBody f, hC, ?_, ?_, ?_, ?_⟩
  · exact slFwd_channel_is_applyNat dim hd _ finalCx_slFwd [("n", n)] hwt C hC f
  · exact fun i hi => finalCxCascadeBody_value n f i hi
  · exact fun q hq => finalCxCascadeBody_frame n f q hq
  · exact fun i => finalCxCascadeBody_preserves_addend n f i

/-! ## §2. `loadConst` — the classical constant load

The gadget that puts a compile-time constant into the addend band.  Its spec has a genuinely
ARITHMETIC clause: the band DECODES to `d % 2^W`, not merely "each bit is XORed correctly". -/

theorem loadConst_slFwd : slFwd loadConstBody = true := rfl

theorem loadConst_lowers (dim W d : Nat) :
    ((loadConstBody.toBaseCom [] dim [("W", W), ("d", d)] 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim []
    loadConstBody rfl _ 0

/-- **★★★★★ THE CONSTANT LOAD, ON THE DENSITY RAIL — TOTAL, AND ARITHMETIC.**  Starting from a clean
addend band, the channel leaves that band DECODING TO `d % 2^W`; every wire outside it is untouched.

★ The third clause is what makes this a load rather than a bit-shuffle: it is a statement about the
NUMBER the register holds. -/
theorem loadConst_channel_total (dim : Nat) (hd : 0 < dim) (W d : Nat)
    (hwt : ∀ g : Gate, loadConstBody.toGate? [("W", W), ("d", d)] [] = some g →
      Gate.WellTyped dim g)
    (f : Nat → Bool) (hzero : ∀ b, b < W → f (3 * b) = false) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      loadConstBody.toBaseCom [] dim [("W", W), ("d", d)] 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < W → f' (3 * i) = xor (f (3 * i)) (d.testBit i))
        ∧ (∀ q, (∀ b, b < W → q ≠ 3 * b) → f' q = f q)
        ∧ FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W f' = d % 2 ^ W := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (loadConst_lowers dim W d)
  refine ⟨C, Circ.applyNat [("W", W), ("d", d)] loadConstBody f, hC, ?_, ?_, ?_, ?_⟩
  · exact slFwd_channel_is_applyNat dim hd _ loadConst_slFwd [("W", W), ("d", d)] hwt C hC f
  · exact fun i hi => loadConstBody_at W d f i hi
  · exact fun q hq => loadConstBody_frame W d f q hq
  · exact loadConstBody_loads W d f hzero

/-! ## §3. `prepMaskedP` — the flag-gated modulus load

The keystone's conditional add starts here: `p` is XORed into the addend band only where the flag
qubit is set.  ★ Its frame clause is load-bearing in a way the others' are not — it says the FLAG
ITSELF is preserved, which is what lets the caller uncompute. -/

theorem prepMaskedP_slFwd : slFwd prepMaskedPBody = true := rfl

theorem prepMaskedP_lowers (dim W pc flag : Nat) :
    ((prepMaskedPBody.toBaseCom [] dim [("W", W), ("p", pc), ("flag", flag)] 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim []
    prepMaskedPBody rfl _ 0

/-- **★★★★★ THE FLAG-GATED LOAD, ON THE DENSITY RAIL — TOTAL.**  Each addend wire ends XORed with
`p`'s bit AND the flag; everything outside the band — the flag included — is untouched. -/
theorem prepMaskedP_channel_total (dim : Nat) (hd : 0 < dim) (W pc flag : Nat)
    (hflag : ∀ b, flag ≠ 3 * b)
    (hwt : ∀ g : Gate, prepMaskedPBody.toGate? [("W", W), ("p", pc), ("flag", flag)] [] = some g →
      Gate.WellTyped dim g)
    (f : Nat → Bool) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      prepMaskedPBody.toBaseCom [] dim [("W", W), ("p", pc), ("flag", flag)] 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < W → f' (3 * i) = xor (f (3 * i)) (pc.testBit i && f flag))
        ∧ (∀ q, (∀ b, b < W → q ≠ 3 * b) → f' q = f q)
        ∧ f' flag = f flag := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (prepMaskedP_lowers dim W pc flag)
  refine ⟨C, Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f,
    hC, ?_, ?_, ?_, ?_⟩
  · exact slFwd_channel_is_applyNat dim hd _ prepMaskedP_slFwd
      [("W", W), ("p", pc), ("flag", flag)] hwt C hC f
  · exact fun i hi => prepMaskedPBody_at W pc flag f hflag i hi
  · exact fun q hq => prepMaskedPBody_frame W pc flag f q hq
  · exact prepMaskedPBody_frame W pc flag f flag (fun b _ => hflag b)

/-! ## §4. ⚠ NOT VACUOUS

Every theorem above carries a `Gate.WellTyped` layout hypothesis and, for `loadConst`, a
clean-band precondition.  The `#guard`s below show the layouts are real: the wires fit, and each
gadget genuinely writes. -/

-- ⚠★★ the layouts fit a 32-qubit register …
#guard ((finalCxCascadeBody.wires [("n", 3)] []).all (fun w => w < 32))
#guard ((loadConstBody.wires [("W", 3), ("d", 5)] []).all (fun w => w < 32))
#guard ((prepMaskedPBody.wires [("W", 3), ("p", 5), ("flag", 31)] []).all (fun w => w < 32))
-- ⚠★★ … and each gadget MOVES data, so the value clauses are real constraints.
#guard Circ.applyNat [("n", 3)] finalCxCascadeBody (fun w => decide (w = 3)) 4 == true
#guard Circ.applyNat [("W", 3), ("d", 5)] loadConstBody (fun _ => false) 0 == true
#guard Circ.applyNat [("W", 3), ("d", 5)] loadConstBody (fun _ => false) 3 == false
#guard Circ.applyNat [("W", 3), ("p", 5), ("flag", 31)] prepMaskedPBody
         (fun w => decide (w = 31)) 0 == true
-- ⚠★★ NEGATIVE CONTROL: with the flag CLEAR, `prepMaskedP` writes nothing — so the `&& f flag`
-- factor in §3's value clause is load-bearing, not decoration.
#guard Circ.applyNat [("W", 3), ("p", 5), ("flag", 31)] prepMaskedPBody
         (fun _ => false) 0 == false

/-! ## §5. ★★★★★ THE ADDER'S FORWARD CARRY SWEEP — THE ARITHMETIC CORE

`gidneyForward` is the gadget the whole modular-adder column is built on: the ripple-carry
propagation of `a + b`.  Everything else in the adder (the final CX, the measured reverse) is
bookkeeping around what this computes.

★ Its channel content follows from four existing results and no new arithmetic:
`gidneyForward_call_action` (`Inline.lean:2615`, the extracted gadget IS the library gate),
`denote_eq_applyNat`, `gidney_adder_forward_faithful_full_applyNat`
(`PropagationReverse/ApplyNatBridge.lean:128`), and `Gidney.post_last_bit_invariant_holds`
(`DecideWitnesses/ForwardInvariant.lean:59`). -/

/-- The inlined forward sweep, as the caller invokes it. -/
def fwdInlined : Circ := Circ.expand envD 3 (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM)

theorem fwd_slFwd : slFwd fwdInlined = true := rfl

theorem fwd_classicalFree : fwdInlined.classicalFree = true := rfl

theorem fwd_lowers (dim n : Nat) :
    ((fwdInlined.toBaseCom [] dim [("n", n)] 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim [] fwdInlined rfl _ 0

/-- **★★★★★ THE FORWARD SWEEP'S QUANTUM CHANNEL COMPUTES THE TRUE RIPPLE CARRIES OF `a + b`.**

On the standard adder input at any width `n ≥ 2` and any addends below `2^n`, the density channel of
the shipped `gidneyForward` produces the basis state in which, for EVERY position `j < n`:

* the carry wire holds `Adder.carry false (j+1) a b` — the real ripple carry;
* the read wire holds `a_j ⊕ c_j`;
* the target wire holds `b_j ⊕ c_j`.

All `3n` wires of the band are pinned, so this is the sweep's specification.

★ This is the arithmetic core of Gidney's adder, stated about a QUANTUM CHANNEL of the frozen
parametric program. -/
theorem gidneyForward_channel_computes_carries (dim : Nat) (hd : 0 < dim)
    (n a b : Nat) (hn : 2 ≤ n) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hwt : ∀ g : Gate, fwdInlined.toGate? [("n", n)] [] = some g → Gate.WellTyped dim g) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      fwdInlined.toBaseCom [] dim [("n", n)] 0 = some C
        ∧ c_eval C (pureOf dim (FormalRV.BQAlgo.adder_input_F n a b)) = pureOf dim f'
        ∧ ∀ j, j < n →
            (f' (FormalRV.BQAlgo.carry_idx j)
              = FormalRV.BQAlgo.Adder.carry false (j + 1) a.testBit b.testBit)
            ∧ (f' (FormalRV.BQAlgo.read_idx j)
              = xor (a.testBit j) (FormalRV.BQAlgo.Adder.carry false j a.testBit b.testBit))
            ∧ (f' (FormalRV.BQAlgo.target_idx j)
              = xor (b.testBit j) (FormalRV.BQAlgo.Adder.carry false j a.testBit b.testBit)) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (fwd_lowers dim n)
  refine ⟨C, Circ.applyNat [("n", n)] fwdInlined (FormalRV.BQAlgo.adder_input_F n a b),
    hC, ?_, ?_⟩
  · exact slFwd_channel_is_applyNat dim hd _ fwd_slFwd [("n", n)] hwt C hC _
  · -- the extracted sweep IS the library gate, and that gate's post-state is the carry invariant
    have hden : Circ.applyNat [("n", n)] fwdInlined (FormalRV.BQAlgo.adder_input_F n a b)
        = Gate.applyNat (FormalRV.BQAlgo.gidney_adder_forward_faithful_full n)
            (FormalRV.BQAlgo.adder_input_F n a b) := by
      have h := gidneyForward_call_action n hn []
        (FormalRV.BQAlgo.adder_input_F n a b, fun _ => false)
      rw [FormalRV.Contract.CircIR.denote_eq_applyNat
        (Circ.expand envD 3 (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM))
        fwd_classicalFree [("n", n)]
        (FormalRV.BQAlgo.adder_input_F n a b, fun _ => false)] at h
      exact h
    show FormalRV.BQAlgo.Gidney.post_last_bit_invariant n a b
      (Circ.applyNat [("n", n)] fwdInlined (FormalRV.BQAlgo.adder_input_F n a b))
    rw [hden, FormalRV.BQAlgo.gidney_adder_forward_faithful_full_applyNat n]
    exact FormalRV.BQAlgo.Gidney.post_last_bit_invariant_holds n a b (by omega) ha hb

/-! ## §6. ★★★★★ `finalCxCascade`'s LAYOUT HYPOTHESIS, DISCHARGED

`finalCxCascade` is `cxCascade` at `(cBase,cStride) = (0,3)` and `(tBase,tStride) = (1,3)` — the
stride-3 addend→value copy.  So the bounded cascade rule types it, and its `WellTyped` hypothesis
becomes two plain wire bounds. -/

/-- ★★ The gate the shipped body translates to. -/
theorem finalCxCascadeBody_toGate (n : Nat) :
    finalCxCascadeBody.toGate? [("n", n)] []
      = some (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) := by
  unfold finalCxCascadeBody
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl
        _ _ _ _ _ _ (fun k => Gate.CX (3 * (0 + k)) (3 * (0 + k) + 1)) (fun k => rfl)]
  simp only [Nat.zero_add, Nat.sub_zero]
  rfl

/-- **★★★★★ THE ADDEND→VALUE COPY, WITH NO WELL-TYPEDNESS HYPOTHESIS LEFT.**  One wire bound —
the stride-3 band fits the register — replaces it, and the diagonal distinctness `3k ≠ 3k+1` is
arithmetic rather than an assumption. -/
theorem finalCx_channel_total_discharged (dim : Nat) (hd : 0 < dim) (n : Nat)
    (hfit : ∀ k, k < n → 3 * k + 1 < dim) (f : Nat → Bool) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      finalCxCascadeBody.toBaseCom [] dim [("n", n)] 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < n → f' (3 * i + 1) = xor (f (3 * i + 1)) (f (3 * i)))
        ∧ (∀ q, (∀ i, i < n → q ≠ 3 * i + 1) → f' q = f q)
        ∧ (∀ i, f' (3 * i) = f (3 * i)) := by
  obtain ⟨C, f', hC, hch, hv, hfr, had⟩ := finalCx_channel_total dim hd n
    (fun g hg => by
      rw [finalCxCascadeBody_toGate n] at hg
      rw [← Option.some.inj hg]
      exact cxCascade_wellTyped_lt dim hd _ _ n
        (fun k hk => by have := hfit k hk; omega)
        (fun k hk => hfit k hk)
        (fun k _ => by omega))
    f
  exact ⟨C, f', hC, hch, hv, hfr, had⟩

/-- ⚠★★ THE WIRE BOUND IS SATISFIABLE at a non-degenerate setting: an 8-step stride-3 band fits a
32-qubit register. -/
theorem finalCx_fit_inhabited : ∀ k, k < 8 → 3 * k + 1 < 32 := by intro k hk; omega

/-! ## §7. ★★★★★ `loadConst`'s LAYOUT HYPOTHESIS, DISCHARGED

`loadConst` is a `forRange` of a `testBit`-guarded `ite`, so the gate it translates to is a fold of
`if d.testBit k then X (3k) else I`.  Every cell is an `X` or the identity, so `WellTyped` needs only
the wire bound — no distinctness condition at all.

★ `hwt_of_gate` (`CircTwoRailBridge` §7) is what makes this a citation rather than a proof: it turns
the bridge's `∀ g, toGate? = some g → …` shape into a bare `WellTyped` goal once the gate is named. -/

/-- ★★ The gate the shipped constant-load translates to. -/
theorem loadConstBody_toGate (W d : Nat) :
    loadConstBody.toGate? [("W", W), ("d", d)] []
      = some ((List.range W).foldl
          (fun g k => Gate.seq g (if d.testBit k then Gate.X (3 * k) else Gate.I)) Gate.I) := by
  have hcell : ∀ k : Nat,
      (Circ.ite (GPred.testBit (GExpr.var "d") (GExpr.var "b"))
        (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip).toGate?
          (("b", (GExpr.lit 0).eval [("W", W), ("d", d)] [] + k) :: [("W", W), ("d", d)]) []
        = some (if d.testBit (0 + k) then Gate.X (3 * (0 + k)) else Gate.I) := by
    intro k
    show (if d.testBit (0 + k) then some (Gate.X (3 * (0 + k))) else some Gate.I) = _
    by_cases h : d.testBit (0 + k) = true
    · rw [if_pos h, if_pos h]
    · simp only [Bool.not_eq_true] at h
      rw [h]
      simp
  unfold loadConstBody
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl
        _ _ _ _ _ _ _ hcell]
  simp only [Nat.zero_add, Nat.sub_zero]
  rfl

/-- **★★★★★ THE CONSTANT LOAD, WITH NO WELL-TYPEDNESS HYPOTHESIS LEFT.**  One wire bound replaces
it: the stride-3 addend band fits the register. -/
theorem loadConst_channel_total_discharged (dim : Nat) (hd : 0 < dim) (W d : Nat)
    (hfit : ∀ k, k < W → 3 * k < dim)
    (f : Nat → Bool) (hzero : ∀ b, b < W → f (3 * b) = false) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      loadConstBody.toBaseCom [] dim [("W", W), ("d", d)] 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < W → f' (3 * i) = xor (f (3 * i)) (d.testBit i))
        ∧ (∀ q, (∀ b, b < W → q ≠ 3 * b) → f' q = f q)
        ∧ FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W f' = d % 2 ^ W := by
  obtain ⟨C, f', hC, hch, hv, hfr, hdec⟩ := loadConst_channel_total dim hd W d
    (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.hwt_of_gate dim loadConstBody
      [("W", W), ("d", d)] _ (loadConstBody_toGate W d)
      (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_foldl_seq_mem dim
        (fun k => if d.testBit k then Gate.X (3 * k) else Gate.I) (List.range W)
        (fun k hk => by
          by_cases h : d.testBit k = true
          · show Gate.WellTyped dim (if d.testBit k then Gate.X (3 * k) else Gate.I)
            rw [if_pos h]; exact hfit k (List.mem_range.mp hk)
          · show Gate.WellTyped dim (if d.testBit k then Gate.X (3 * k) else Gate.I)
            simp only [Bool.not_eq_true] at h
            rw [h]; exact hd)
        Gate.I hd))
    f hzero
  exact ⟨C, f', hC, hch, hv, hfr, hdec⟩

/-- ⚠★★ THE WIRE BOUND IS SATISFIABLE — an 8-bit constant on the stride-3 band fits 32 qubits. -/
theorem loadConst_fit_inhabited : ∀ k, k < 8 → 3 * k < 32 := by intro k hk; omega

/-! ## §8. ★★★★★ `prepMaskedP`'s LAYOUT HYPOTHESIS, DISCHARGED

Same shape as §7, with `CX` cells instead of `X` — so this one DOES need a distinctness condition,
and it is exactly the `hflag` the value theorem already assumed: the flag qubit is not an addend
wire.  Nothing new is assumed to discharge the well-typedness. -/

/-- ★★ The gate the shipped flag-gated load translates to. -/
theorem prepMaskedPBody_toGate (W pc flag : Nat) :
    prepMaskedPBody.toGate? [("W", W), ("p", pc), ("flag", flag)] []
      = some ((List.range W).foldl
          (fun g k => Gate.seq g (if pc.testBit k then Gate.CX flag (3 * k) else Gate.I))
          Gate.I) := by
  have hcell : ∀ k : Nat,
      (Circ.ite (GPred.testBit (GExpr.var "p") (GExpr.var "b"))
        (Circ.CX (GExpr.var "flag") (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip).toGate?
          (("b", (GExpr.lit 0).eval [("W", W), ("p", pc), ("flag", flag)] [] + k)
            :: [("W", W), ("p", pc), ("flag", flag)]) []
        = some (if pc.testBit (0 + k) then Gate.CX flag (3 * (0 + k)) else Gate.I) := by
    intro k
    show (if pc.testBit (0 + k) then some (Gate.CX flag (3 * (0 + k))) else some Gate.I) = _
    by_cases h : pc.testBit (0 + k) = true
    · rw [if_pos h, if_pos h]
    · simp only [Bool.not_eq_true] at h
      rw [h]
      simp
  unfold prepMaskedPBody
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl
        _ _ _ _ _ _ _ hcell]
  simp only [Nat.zero_add, Nat.sub_zero]
  rfl

/-- **★★★★★ THE FLAG-GATED LOAD, WITH NO WELL-TYPEDNESS HYPOTHESIS LEFT.**  Two wire bounds and the
flag-disjointness the value theorem already required. -/
theorem prepMaskedP_channel_total_discharged (dim : Nat) (hd : 0 < dim) (W pc flag : Nat)
    (hflag : ∀ b, flag ≠ 3 * b) (hflagd : flag < dim)
    (hfit : ∀ k, k < W → 3 * k < dim)
    (f : Nat → Bool) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      prepMaskedPBody.toBaseCom [] dim [("W", W), ("p", pc), ("flag", flag)] 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < W → f' (3 * i) = xor (f (3 * i)) (pc.testBit i && f flag))
        ∧ (∀ q, (∀ b, b < W → q ≠ 3 * b) → f' q = f q)
        ∧ f' flag = f flag := by
  obtain ⟨C, f', hC, hch, hv, hfr, hfl⟩ := prepMaskedP_channel_total dim hd W pc flag hflag
    (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.hwt_of_gate dim prepMaskedPBody
      [("W", W), ("p", pc), ("flag", flag)] _ (prepMaskedPBody_toGate W pc flag)
      (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_foldl_seq_mem dim
        (fun k => if pc.testBit k then Gate.CX flag (3 * k) else Gate.I) (List.range W)
        (fun k hk => by
          by_cases h : pc.testBit k = true
          · show Gate.WellTyped dim (if pc.testBit k then Gate.CX flag (3 * k) else Gate.I)
            rw [if_pos h]
            exact ⟨hflagd, hfit k (List.mem_range.mp hk), hflag k⟩
          · show Gate.WellTyped dim (if pc.testBit k then Gate.CX flag (3 * k) else Gate.I)
            simp only [Bool.not_eq_true] at h
            rw [h]; exact hd)
        Gate.I hd))
    f
  exact ⟨C, f', hC, hch, hv, hfr, hfl⟩

/-- ⚠★★ THE LAYOUT IS SATISFIABLE — flag on wire 31 (not a multiple of 3), 8-bit band on 32
qubits. -/
theorem prepMaskedP_layout_inhabited :
    (∀ b, 31 ≠ 3 * b) ∧ 31 < 32 ∧ (∀ k, k < 8 → 3 * k < 32) :=
  ⟨by intro b; omega, by omega, by intro k hk; omega⟩

/-! ## §9. ★★★★★ `gidneyForward`'s LAYOUT HYPOTHESIS, DISCHARGED

This was the last leaf in the G25 density column without a `_discharged` twin.  A previous attempt
guessed the expansion's shape and failed; the fix was to EXHIBIT it first.

⚠ CORRECTION to the note this section used to carry: the expansion *is* `seq (forRange …) (last …)`,
exactly as `GidneyPrograms.lean:96-102` predicts.  The earlier destructuring failed for some other
reason; `fwdInlined_shape` below settles it by `rfl`, so nothing here is proved against a guess.

★ The route is the general one — `gateSafe` + `hwt_of_gateSafe` (`CircTwoRailBridge` §8).  No gate
is named, no `Gate` lemma is written: the whole hypothesis becomes `2 ≤ n` (already present) and the
single band inequality `3 * n ≤ dim`. -/

/-- ★★★★★ THE EXPANSION, EXHIBITED.  `Circ.expand envD 3 (gidneyForward n)` is the interior/first
sweep followed by the last-position pair, with the stride-3 wire arithmetic in the open.  Anchored by
`rfl`, so §9's `gateSafe` proof runs against the real tree rather than a predicted one. -/
theorem fwdInlined_shape :
    fwdInlined =
      Circ.seq
        (Circ.forRange "i" (GExpr.lit 0) (GExpr.sub (GExpr.var "n") (GExpr.lit 1))
          (Circ.ite (GPred.nonzero (GExpr.var "i"))
            (Circ.seq
              (Circ.seq
                (Circ.seq
                  (Circ.CCX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
                    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))
                    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2)))
                  (Circ.CX
                    (GExpr.add
                      (GExpr.mul (GExpr.lit 3) (GExpr.sub (GExpr.var "i") (GExpr.lit 1)))
                      (GExpr.lit 2))
                    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2))))
                (Circ.CX
                  (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2))
                  (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "i") (GExpr.lit 1)))))
              (Circ.CX
                (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2))
                (GExpr.add
                  (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "i") (GExpr.lit 1)))
                  (GExpr.lit 1))))
            (Circ.seq
              (Circ.seq (Circ.CCX (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 2))
                (Circ.CX (GExpr.lit 2) (GExpr.lit 3)))
              (Circ.CX (GExpr.lit 2) (GExpr.lit 4)))))
        (Circ.seq
          (Circ.CCX
            (GExpr.mul (GExpr.lit 3) (GExpr.sub (GExpr.var "n") (GExpr.lit 1)))
            (GExpr.add
              (GExpr.mul (GExpr.lit 3) (GExpr.sub (GExpr.var "n") (GExpr.lit 1)))
              (GExpr.lit 1))
            (GExpr.add
              (GExpr.mul (GExpr.lit 3) (GExpr.sub (GExpr.var "n") (GExpr.lit 1)))
              (GExpr.lit 2)))
          (Circ.CX
            (GExpr.add
              (GExpr.mul (GExpr.lit 3)
                (GExpr.sub (GExpr.sub (GExpr.var "n") (GExpr.lit 1)) (GExpr.lit 1)))
              (GExpr.lit 2))
            (GExpr.add
              (GExpr.mul (GExpr.lit 3) (GExpr.sub (GExpr.var "n") (GExpr.lit 1)))
              (GExpr.lit 2)))) := rfl

/-- ★★★ THE WIRE CONDITIONS OF THE WHOLE FORWARD SWEEP, from one band inequality.

The sweep's widest wire is the last carry, `3(n-1)+2 = 3n-1`, so `3 * n ≤ dim` is exactly the fit —
and `fwd_gateSafe_refuses_short_register` shows it is TIGHT.  `2 ≤ n` is load-bearing for a second,
independent reason: at `n = 1` the last-position CX would alias (`CX 2 2`), which no wire bound
can see (`fwd_gateSafe_refuses_one_bit`). -/
theorem fwd_gateSafe (dim n : Nat) (hn : 2 ≤ n) (hfit : 3 * n ≤ dim) :
    gateSafe dim fwdInlined [("n", n)] := by
  rw [fwdInlined_shape]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro k hk
    simp only [gateSafe, GPred.eval, GExpr.eval, List.find?, beq_self_eq_true,
      Option.map_some, Option.getD_some, Nat.zero_add] at hk ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
      omega
    · rw [if_pos (by simp; omega)]
      omega
  · simp only [gateSafe, GExpr.eval, List.find?, beq_self_eq_true, Option.map_some,
      Option.getD_some]
    omega

/-- **★★★★★ THE FORWARD CARRY SWEEP'S CHANNEL, WITH NO WELL-TYPEDNESS HYPOTHESIS LEFT.**

Identical conclusion to §5's `gidneyForward_channel_computes_carries`, but the `Gate.WellTyped`
premise is gone: `3 * n ≤ dim` — the stride-3 band fits the register — replaces it, and `0 < dim`
is now implied rather than assumed.

⇒ With this, EVERY gadget in the G25 density column has a `_discharged` form. -/
theorem gidneyForward_channel_computes_carries_discharged (dim : Nat)
    (n a b : Nat) (hn : 2 ≤ n) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hfit : 3 * n ≤ dim) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      fwdInlined.toBaseCom [] dim [("n", n)] 0 = some C
        ∧ c_eval C (pureOf dim (FormalRV.BQAlgo.adder_input_F n a b)) = pureOf dim f'
        ∧ ∀ j, j < n →
            (f' (FormalRV.BQAlgo.carry_idx j)
              = FormalRV.BQAlgo.Adder.carry false (j + 1) a.testBit b.testBit)
            ∧ (f' (FormalRV.BQAlgo.read_idx j)
              = xor (a.testBit j) (FormalRV.BQAlgo.Adder.carry false j a.testBit b.testBit))
            ∧ (f' (FormalRV.BQAlgo.target_idx j)
              = xor (b.testBit j) (FormalRV.BQAlgo.Adder.carry false j a.testBit b.testBit)) :=
  gidneyForward_channel_computes_carries dim (by omega) n a b hn ha hb
    (hwt_of_gateSafe dim fwdInlined fwd_slFwd [("n", n)] (fwd_gateSafe dim n hn hfit))

/-- ⚠★★ POSITIVE CONTROL — the discharged theorem's OWN hypotheses, verbatim, at the SHIPPED width
`n = 16` (`GidneyPrograms.lean:1812`) on its own 48-qubit band.  So the theorem is not vacuous. -/
theorem fwd_discharged_hyps_inhabited : 2 ≤ 16 ∧ 3 * 16 ≤ 48 := ⟨by omega, by omega⟩

/-- ⚠★★ NEGATIVE CONTROL #1, ATTRIBUTABLE TO `2 ≤ n` — at `n = 1` the last-position CX aliases
(`CX 2 2`, since `3*((1-1)-1)+2 = 2 = 3*(1-1)+2` under truncated subtraction), so `gateSafe` fails
for EVERY `dim`.  A wire bound alone would have accepted it. -/
theorem fwd_gateSafe_refuses_one_bit (dim : Nat) : ¬ gateSafe dim fwdInlined [("n", 1)] := by
  rw [fwdInlined_shape]
  intro h
  have halias : (2 : Nat) ≠ 2 := h.2.2.2.2
  exact halias rfl

/-- ⚠★★ NEGATIVE CONTROL #2, ATTRIBUTABLE TO `3 * n ≤ dim` — the bound is TIGHT: at `n = 2` the
sweep touches wire `3*2-1 = 5`, so a 5-qubit register is one short and `gateSafe` fails. -/
theorem fwd_gateSafe_refuses_short_register : ¬ gateSafe 5 fwdInlined [("n", 2)] := by
  rw [fwdInlined_shape]
  intro h
  have hshort : (5 : Nat) < 5 := h.2.2.2.1
  omega

end FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.finalCx_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.finalCx_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.finalCx_channel_total
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.loadConst_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.loadConst_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.loadConst_channel_total
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.prepMaskedP_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.prepMaskedP_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.prepMaskedP_channel_total
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwd_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwd_classicalFree
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwd_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.gidneyForward_channel_computes_carries
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.finalCxCascadeBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.finalCx_channel_total_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.finalCx_fit_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.loadConstBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.loadConst_channel_total_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.loadConst_fit_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.prepMaskedPBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.prepMaskedP_channel_total_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.prepMaskedP_layout_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwdInlined_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwd_gateSafe
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.gidneyForward_channel_computes_carries_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwd_discharged_hyps_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwd_gateSafe_refuses_one_bit
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.DensityGadgets.fwd_gateSafe_refuses_short_register
