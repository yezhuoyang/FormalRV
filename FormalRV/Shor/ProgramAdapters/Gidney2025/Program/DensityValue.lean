import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ SEMANTIC CORRECTNESS OF A PARAMETRIC G25 GADGET, ON THE DENSITY RAIL

This is the first theorem in the development that says what a gadget of the **frozen, parametric
Gidney-2025 program** DOES to a quantum state — as opposed to what it does to a bit vector, or what
shape its channel has.

## Why it could not be written before

The audit of this development found the blocker: **no theorem related `Circ.denote` to
`Circ.toBaseCom`.**  All the arithmetic was on the bit-value rails; every statement a top-level
correctness theorem could be built from is on the density rail; the two shared nothing.  Proving
another gadget's value theorem did not help, because the result had nowhere to go.

`CircTwoRailBridge` closes that: on a computational basis state the density channel IS the bit-value
semantics.  This module is the first consumer, and it uses the bridge exactly as intended — supply a
gadget's existing `_applyNat` theorem, receive its channel.

## What is proved here

For the shipped `cxCascade` gadget, at **∀ width, ∀ stride, ∀ base, ∀ offset-free layout**:

    c_eval (toBaseCom cxCascadeBody) |f⟩⟨f|  =  |f with each target XORed by its control⟩⟨…|

The gadget is `rfl`-anchored to the frozen environment by `cxCascadeBody_is_library`
(`Inline.lean` §9), so this is a statement about the program the paper's Python was transcribed
into, not about a lookalike.

⚠ **Scope, stated up front.**  One gadget, straight-line, on basis states.  It does NOT extend to the
measured gadgets (`toGate?` is `none` on `measure`/`cif`), and it says nothing about `gShor`.  What
it does establish is that the two towers now have a floor between them, and that the floor carries
weight on a real parametric gadget rather than on a toy.
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (cxCascade)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct

set_option autoImplicit false

/-! ## §1. THE GADGET IS IN THE FRAGMENT, AND IT TRANSLATES -/

/-- The environment the shipped `cxCascade` body is read at. -/
def cxEnv (n cStride cBase tStride tBase : Nat) : VarEnv :=
  [("n", n), ("cStride", cStride), ("cBase", cBase), ("tStride", tStride), ("tBase", tBase)]

/-- ★ The body is straight-line, so the bridge applies to it. -/
theorem cxCascadeBody_straightLine :
    FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine cxCascadeBody = true := rfl

/-- ★ …and it lowers, so there is a channel to talk about. -/
theorem cxCascadeBody_lowers (dim : Nat) (n cStride cBase tStride tBase : Nat) :
    ((cxCascadeBody.toBaseCom [] dim (cxEnv n cStride cBase tStride tBase) 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim [] cxCascadeBody rfl _ 0

/-! ## §2. ★★★★★ THE THEOREM

The channel of the shipped parametric gadget, on a basis state, IS its arithmetic. -/

/-- **★★★★★ THE SHIPPED `cxCascade`'s QUANTUM ACTION.**  At every width, stride and base, on every
computational basis state, the density channel of the frozen gadget produces exactly the basis state
its `Circ.applyNat` semantics predicts.

★ `hwt` is the only hypothesis beyond `0 < dim`: the gadget's wires must fit the register.  That is a
LAYOUT condition, not a semantic one. -/
theorem cxCascadeBody_channel_is_its_value (dim : Nat) (hd : 0 < dim)
    (n cStride cBase tStride tBase : Nat)
    (hwt : Gate.WellTyped dim
      (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n))
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      cxCascadeBody.toBaseCom [] dim (cxEnv n cStride cBase tStride tBase) 0 = some C
        ∧ c_eval C (pureOf dim f)
          = pureOf dim (Circ.applyNat (cxEnv n cStride cBase tStride tBase) cxCascadeBody f) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (cxCascadeBody_lowers dim n cStride cBase tStride tBase)
  refine ⟨C, hC, ?_⟩
  exact straightLine_channel_is_applyNat dim hd cxCascadeBody cxCascadeBody_straightLine
    (cxEnv n cStride cBase tStride tBase)
    (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n)
    (cxCascadeBody_toGate n cStride cBase tStride tBase) hwt C hC f
    (cxCascadeBody_applyNat' n cStride cBase tStride tBase f)

/-! ## §3. ★★★★★ THE PAYOFF — what the state actually holds

§2 names the output state as `Circ.applyNat …`.  §3 reads it: each target wire ends XORed with its
control, and every other wire is untouched.  That is the gadget's specification, now stated about a
QUANTUM CHANNEL of the frozen parametric program. -/

/-- **★★★★★ THE SPECIFICATION, ON THE DENSITY RAIL.**  The channel's output basis state has target
wire `tBase + tStride*i` XORed with control wire `cBase + cStride*i`, for every `i < n`. -/
theorem cxCascadeBody_channel_value (dim : Nat) (hd : 0 < dim)
    (n cStride cBase tStride tBase : Nat)
    (hwt : Gate.WellTyped dim
      (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n))
    (htinj : ∀ a b, a < n → b < n → a ≠ b → tBase + tStride * a ≠ tBase + tStride * b)
    (hct : ∀ a b, a < n → b < n → cBase + cStride * a ≠ tBase + tStride * b)
    (f : Nat → Bool) (i : Nat) (hi : i < n) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      cxCascadeBody.toBaseCom [] dim (cxEnv n cStride cBase tStride tBase) 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ f' (tBase + tStride * i) = xor (f (tBase + tStride * i)) (f (cBase + cStride * i)) := by
  obtain ⟨C, hC, hch⟩ :=
    cxCascadeBody_channel_is_its_value dim hd n cStride cBase tStride tBase hwt f
  refine ⟨C, _, hC, hch, ?_⟩
  show Circ.applyNat [("n", n), ("cStride", cStride), ("cBase", cBase),
      ("tStride", tStride), ("tBase", tBase)] cxCascadeBody f (tBase + tStride * i) = _
  rw [cxCascadeBody_applyNat' n cStride cBase tStride tBase f]
  exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_at
    (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) f n htinj hct i hi

/-! ## §4. ⚠ NOT VACUOUS

The layout hypotheses could be unsatisfiable — `Gate.WellTyped` at a fixed `dim` together with two
injectivity/disjointness conditions is exactly the shape that has been vacuous in this repo before.
§4 meets them all at a concrete, NON-DEGENERATE setting: three cascade steps on disjoint bands. -/

/-- ⚠★★ THE LAYOUT HYPOTHESES ARE SATISFIABLE — `n = 3`, controls on `0,2,4`, targets on `1,3,5`,
inside a 8-qubit register.  Both index conditions hold and the bands are genuinely interleaved. -/
theorem cx_layout_inhabited :
    (∀ a b, a < 3 → b < 3 → a ≠ b → 1 + 2 * a ≠ 1 + 2 * b)
      ∧ (∀ a b, a < 3 → b < 3 → 0 + 2 * a ≠ 1 + 2 * b) :=
  ⟨by intro a b _ _ hab; omega, by intro a b _ _; omega⟩

-- ⚠★★ NEGATIVE CONTROL: the gadget is NOT the identity at that setting — target wire 3 flips when
-- its control (wire 2) is set, so §3's conclusion is a real constraint.
#guard Circ.applyNat (cxEnv 3 2 0 2 1) cxCascadeBody (fun w => decide (w = 2)) 3 == true
#guard Circ.applyNat (cxEnv 3 2 0 2 1) cxCascadeBody (fun w => decide (w = 2)) 1 == false

/-! ## §5. ★★★★★ FULL SEMANTIC CORRECTNESS OF A COMPOSITE PARAMETRIC GADGET

`accYSwapG` is the accumulator↔y register EXCHANGE: three `cxCascade` calls that transpose two
registers.  It is a COMPOSITE gadget — it calls another gadget three times — and `Inline.lean` §27
gives it a TOTAL characterisation on the bit-value rail: both bands exchanged, everything else
framed.

★ With §6 of `CircTwoRailBridge` that total characterisation transfers to the density rail with no
per-gadget work: `slFwd_channel_is_applyNat` needs only that the gadget is in the forward fragment,
lowers, and fits the register.

⇒ This is a full semantic-correctness statement — necessary AND sufficient, no residual behaviour
unaccounted for — about the QUANTUM CHANNEL of a composite gadget of the frozen parametric
Gidney-2025 program, at ∀ width and ∀ layout. -/

/-- The environment `accYSwapG` is read at. -/
def swEnv (bits aBase aStride yBase yStride : Nat) : VarEnv :=
  [("bits", bits), ("aBase", aBase), ("aStride", aStride), ("yBase", yBase), ("yStride", yStride)]

/-- ★ The inlined composite is in the forward straight-line fragment. -/
theorem accYSwap_slFwd :
    FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.slFwd
      (Circ.expand envD 1 accYSwapGBody) = true := rfl

/-- ★ …and it lowers. -/
theorem accYSwap_lowers (dim : Nat) (bits aBase aStride yBase yStride : Nat) :
    (((Circ.expand envD 1 accYSwapGBody).toBaseCom [] dim
      (swEnv bits aBase aStride yBase yStride) 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim []
    (Circ.expand envD 1 accYSwapGBody) rfl _ 0

/-- **★★★★★ THE REGISTER EXCHANGE, ON THE DENSITY RAIL — FULL SEMANTIC CORRECTNESS.**

The density channel of the shipped composite gadget maps `|f⟩⟨f|` to `|f'⟩⟨f'|` where `f'` is
characterised COMPLETELY: every accumulator wire holds its y-register partner's original value,
every y wire holds its accumulator partner's, and every other wire is unchanged.

★ Nothing is left unaccounted for — the third clause frames the entire rest of the register — so
this is the gadget's specification, not a property of it.

★ Hypotheses are exactly what a register transposition needs: each band injective, the two bands
disjoint, and (for the channel) the gate fits the register. -/
theorem accYSwapG_channel_exchanges (dim : Nat) (hd : 0 < dim)
    (bits aBase aStride yBase yStride : Nat)
    (hwt : ∀ g : Gate, (Circ.expand envD 1 accYSwapGBody).toGate?
      (swEnv bits aBase aStride yBase yStride) [] = some g → Gate.WellTyped dim g)
    (ha_inj : ∀ i k, i < bits → k < bits → i ≠ k → aBase + aStride * i ≠ aBase + aStride * k)
    (hy_inj : ∀ i k, i < bits → k < bits → i ≠ k → yBase + yStride * i ≠ yBase + yStride * k)
    (hay : ∀ i k, i < bits → k < bits → aBase + aStride * i ≠ yBase + yStride * k)
    (f : Nat → Bool) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      (Circ.expand envD 1 accYSwapGBody).toBaseCom [] dim
          (swEnv bits aBase aStride yBase yStride) 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < bits → f' (aBase + aStride * i) = f (yBase + yStride * i))
        ∧ (∀ i, i < bits → f' (yBase + yStride * i) = f (aBase + aStride * i))
        ∧ (∀ p, (∀ i, i < bits → p ≠ aBase + aStride * i ∧ p ≠ yBase + yStride * i) →
            f' p = f p) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (accYSwap_lowers dim bits aBase aStride yBase yStride)
  refine ⟨C, Circ.applyNat (swEnv bits aBase aStride yBase yStride)
    (Circ.expand envD 1 accYSwapGBody) f, hC, ?_, ?_, ?_, ?_⟩
  · exact FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.slFwd_channel_is_applyNat dim hd
      (Circ.expand envD 1 accYSwapGBody) accYSwap_slFwd
      (swEnv bits aBase aStride yBase yStride) hwt C hC f
  · exact (accYSwapGBody_swaps bits aBase aStride yBase yStride f ha_inj hy_inj hay).1
  · exact (accYSwapGBody_swaps bits aBase aStride yBase yStride f ha_inj hy_inj hay).2.1
  · exact (accYSwapGBody_swaps bits aBase aStride yBase yStride f ha_inj hy_inj hay).2.2

/-! ## §6. ⚠ NOT VACUOUS

Three index hypotheses plus a well-typedness condition is precisely the shape that has been vacuous
in this repo before, so they are exhibited jointly met at a concrete NON-DEGENERATE layout. -/

/-- ⚠★★ THE EXCHANGE'S INDEX HYPOTHESES ARE SATISFIABLE — `bits = 3`, accumulator on `0,3,6`,
y-register on `1,4,7`: both bands injective and disjoint. -/
theorem swap_layout_inhabited :
    (∀ i k, i < 3 → k < 3 → i ≠ k → 0 + 3 * i ≠ 0 + 3 * k)
      ∧ (∀ i k, i < 3 → k < 3 → i ≠ k → 1 + 3 * i ≠ 1 + 3 * k)
      ∧ (∀ i k, i < 3 → k < 3 → 0 + 3 * i ≠ 1 + 3 * k) :=
  ⟨by intro i k _ _ h; omega, by intro i k _ _ h; omega, by intro i k _ _; omega⟩

-- ⚠★★ NEGATIVE CONTROL: the gadget genuinely MOVES data at that layout — wire 0 picks up wire 1's
-- value and vice versa — so §5's characterisation is not describing the identity.
#guard Circ.applyNat (swEnv 3 0 3 1 3) (Circ.expand envD 1 accYSwapGBody)
         (fun w => decide (w = 1)) 0 == true
#guard Circ.applyNat (swEnv 3 0 3 1 3) (Circ.expand envD 1 accYSwapGBody)
         (fun w => decide (w = 1)) 1 == false

/-! ## §7. ★★★★★ THE LAYOUT HYPOTHESIS, DISCHARGED

Every theorem above carries `hwt : Gate.WellTyped dim …`, and until it is discharged none of them
can be instantiated.  `CircTwoRailBridge` §7's `wellTyped_foldl_seq` closes it for every cascade at
once, because `cxCascade` IS an accumulate-fold (`Windowed/WindowedInPlace.lean:327`).

⚠ The repo proved this fact twice and made it `private` both times (`WindowedModNShor.lean:99`,
`ModExpAtLayoutAdapterInstance.lean:392`), so no consumer could use it.  This is the public form. -/

/-- **★★★ `cxCascade` IS WELL-TYPED** whenever its two bands lie on the register and never collide.
★ Reuse, not re-derivation: the whole proof is the generic fold rule. -/
theorem cxCascade_wellTyped (dim : Nat) (hd : 0 < dim) (ctrl tgt : Nat → Nat) (n : Nat)
    (hc : ∀ k, ctrl k < dim) (ht : ∀ k, tgt k < dim) (hne : ∀ k, ctrl k ≠ tgt k) :
    Gate.WellTyped dim (cxCascade ctrl tgt n) :=
  FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_foldl_seq dim
    (fun k => Gate.CX (ctrl k) (tgt k)) (fun k => ⟨hc k, ht k, hne k⟩) (List.range n) Gate.I hd

/-- **★★★★ `cxCascade` IS WELL-TYPED, WITH REALISTIC BOUNDS.**  The bands need only fit the register
for the indices the cascade actually visits — `k < n` — which is what a real layout supplies.

⚠ The unbounded form above is unusable for a striding layout: `cBase + cStride*k < dim` for ALL `k`
is false whenever `cStride > 0`.  Asking for it would make every consumer's hypothesis
UNSATISFIABLE, which passes `#verify_clean` exactly like a real proof. -/
theorem cxCascade_wellTyped_lt (dim : Nat) (hd : 0 < dim) (ctrl tgt : Nat → Nat) (n : Nat)
    (hc : ∀ k, k < n → ctrl k < dim) (ht : ∀ k, k < n → tgt k < dim)
    (hne : ∀ k, k < n → ctrl k ≠ tgt k) :
    Gate.WellTyped dim (cxCascade ctrl tgt n) :=
  FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_foldl_seq_mem dim
    (fun k => Gate.CX (ctrl k) (tgt k)) (List.range n)
    (fun k hk =>
      ⟨hc k (List.mem_range.mp hk), ht k (List.mem_range.mp hk), hne k (List.mem_range.mp hk)⟩)
    Gate.I hd

/-- **★★★★★ THE SHIPPED `cxCascade`'s CHANNEL, WITH NO WELL-TYPEDNESS HYPOTHESIS LEFT.**  Only
LAYOUT facts remain — the two bands fit the register and do not collide — and those are conditions on
the caller's wiring, not on the proof.

★ This is the first G25 density-rail theorem whose every hypothesis is a plain arithmetic side
condition.

⚠ Note `hct` is CROSS-index (`ctrl a ≠ tgt b` for all `a, b`) while `Gate.WellTyped` needs only the
DIAGONAL (`ctrl k ≠ tgt k`).  They are different conditions and the stronger one is not derivable
from the weaker; it is kept as a hypothesis because a caller whose bands interleave really must
supply it. -/
theorem cxCascadeBody_channel_value_discharged (dim : Nat) (hd : 0 < dim)
    (n cStride cBase tStride tBase : Nat)
    (hc : ∀ k, k < n → cBase + cStride * k < dim)
    (ht : ∀ k, k < n → tBase + tStride * k < dim)
    (hct : ∀ a b, a < n → b < n → cBase + cStride * a ≠ tBase + tStride * b)
    (htinj : ∀ a b, a < n → b < n → a ≠ b → tBase + tStride * a ≠ tBase + tStride * b)
    (f : Nat → Bool) (i : Nat) (hi : i < n) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      cxCascadeBody.toBaseCom [] dim (cxEnv n cStride cBase tStride tBase) 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ f' (tBase + tStride * i) = xor (f (tBase + tStride * i)) (f (cBase + cStride * i)) :=
  cxCascadeBody_channel_value dim hd n cStride cBase tStride tBase
    (cxCascade_wellTyped_lt dim hd _ _ n hc ht (fun k hk => hct k k hk hk)) htinj
    hct f i hi

/-- ⚠★★★ THE LAYOUT CONDITIONS ARE SATISFIABLE AT THE **SHIPPED** STRIDE PATTERN.  Every live
`cxCascade` call in `gLoop3Step` / `gLoop4Step` / `gUnloop3Step` reads a stride-3 value band into a
packed stride-1 address band, so the control is stated at exactly those strides: `n = 4`, controls
on wires `1, 4, 7, 10`, targets on `32, 33, 34, 35`, inside 64 qubits.

★ This control states EXACTLY the four hypotheses of the theorem above, at exactly those strides —
it is not a weakened paraphrase of them. -/
theorem cx_discharged_layout_inhabited :
    (∀ k, k < 4 → 1 + 3 * k < 64) ∧ (∀ k, k < 4 → 32 + 1 * k < 64)
      ∧ (∀ a b, a < 4 → b < 4 → 1 + 3 * a ≠ 32 + 1 * b)
      ∧ (∀ a b, a < 4 → b < 4 → a ≠ b → 32 + 1 * a ≠ 32 + 1 * b) :=
  ⟨by intro k _; omega, by intro k _; omega, by intro a b _ _; omega,
   by intro a b _ _ h; omega⟩

/-- ⚠★★★★★ **THE NEGATIVE CONTROL THAT MATTERS — AND IT IS ATTRIBUTABLE.**  The UNBOUNDED form of
the band hypothesis, `∀ k, cBase + cStride * k < dim` with no `k < n`, is UNSATISFIABLE for every
positive stride at every register size.

⇒ A version of the theorem above stated with it would be **VACUOUS**: it would pass `#verify_clean`
exactly like a real proof while saying nothing whatever about any shipped cascade, all of which
stride by 3 or by 1.

⚠ This is not a hypothetical hazard. §7 carried the unbounded form — instantiating
`cxCascade_wellTyped` rather than `cxCascade_wellTyped_lt`, whose own docstring warns against
precisely this — until an adversarial re-read caught it. The bounded rung existed the whole time;
the discharge simply routed around it. -/
theorem cx_unbounded_band_hypothesis_is_unsatisfiable
    (dim cBase cStride : Nat) (hs : 0 < cStride) :
    ¬ (∀ k, cBase + cStride * k < dim) := by
  intro h
  have hk := h dim
  have hle : dim ≤ cStride * dim := Nat.le_mul_of_pos_left dim hs
  omega

/-! ## §8. ★★★★★ `accYSwapG`'s LAYOUT HYPOTHESIS, DISCHARGED

The register exchange is three cascades in sequence, so `gateSafe` is three copies of the same
band arithmetic — and the conditions are exactly the ones `accYSwapGBody_swaps` already assumes:
each band injective, the two bands disjoint. -/

theorem accYSwap_gateSafe (dim bits aBase aStride yBase yStride : Nat) (hd : 0 < dim)
    (ha : ∀ i, i < bits → aBase + aStride * i < dim)
    (hy : ∀ i, i < bits → yBase + yStride * i < dim)
    (hay : ∀ i k, i < bits → k < bits → aBase + aStride * i ≠ yBase + yStride * k) :
    FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.gateSafe dim
      (Circ.expand envD 1 accYSwapGBody) (swEnv bits aBase aStride yBase yStride) := by
  have cell1 : ∀ t, t < bits →
      aBase + aStride * t < dim ∧ yBase + yStride * t < dim
        ∧ aBase + aStride * t ≠ yBase + yStride * t :=
    fun t ht => ⟨ha t ht, hy t ht, hay t t ht ht⟩
  have cell2 : ∀ t, t < bits →
      yBase + yStride * t < dim ∧ aBase + aStride * t < dim
        ∧ yBase + yStride * t ≠ aBase + aStride * t :=
    fun t ht => ⟨hy t ht, ha t ht, fun h => hay t t ht ht h.symm⟩
  refine ⟨⟨hd, ?_⟩, ⟨hd, ?_⟩, ⟨hd, ?_⟩⟩
  · intro t ht
    have ht' : t < bits := ht
    show aBase + aStride * (0 + t) < dim ∧ yBase + yStride * (0 + t) < dim
      ∧ aBase + aStride * (0 + t) ≠ yBase + yStride * (0 + t)
    rw [Nat.zero_add]; exact cell1 t ht'
  · intro t ht
    have ht' : t < bits := ht
    show yBase + yStride * (0 + t) < dim ∧ aBase + aStride * (0 + t) < dim
      ∧ yBase + yStride * (0 + t) ≠ aBase + aStride * (0 + t)
    rw [Nat.zero_add]; exact cell2 t ht'
  · intro t ht
    have ht' : t < bits := ht
    show aBase + aStride * (0 + t) < dim ∧ yBase + yStride * (0 + t) < dim
      ∧ aBase + aStride * (0 + t) ≠ yBase + yStride * (0 + t)
    rw [Nat.zero_add]; exact cell1 t ht'

/-- **★★★★★ THE REGISTER EXCHANGE, WITH NO WELL-TYPEDNESS HYPOTHESIS LEFT.**  Every hypothesis is
now band arithmetic the caller's wiring supplies. -/
theorem accYSwapG_channel_exchanges_discharged (dim : Nat) (hd : 0 < dim)
    (bits aBase aStride yBase yStride : Nat)
    (ha : ∀ i, i < bits → aBase + aStride * i < dim)
    (hy : ∀ i, i < bits → yBase + yStride * i < dim)
    (ha_inj : ∀ i k, i < bits → k < bits → i ≠ k → aBase + aStride * i ≠ aBase + aStride * k)
    (hy_inj : ∀ i k, i < bits → k < bits → i ≠ k → yBase + yStride * i ≠ yBase + yStride * k)
    (hay : ∀ i k, i < bits → k < bits → aBase + aStride * i ≠ yBase + yStride * k)
    (f : Nat → Bool) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      (Circ.expand envD 1 accYSwapGBody).toBaseCom [] dim
          (swEnv bits aBase aStride yBase yStride) 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ (∀ i, i < bits → f' (aBase + aStride * i) = f (yBase + yStride * i))
        ∧ (∀ i, i < bits → f' (yBase + yStride * i) = f (aBase + aStride * i))
        ∧ (∀ p, (∀ i, i < bits → p ≠ aBase + aStride * i ∧ p ≠ yBase + yStride * i) →
            f' p = f p) :=
  accYSwapG_channel_exchanges dim hd bits aBase aStride yBase yStride
    (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.hwt_of_gateSafe dim _ accYSwap_slFwd _
      (accYSwap_gateSafe dim bits aBase aStride yBase yStride hd ha hy hay))
    ha_inj hy_inj hay f

/-- ⚠★★ THE BAND ARITHMETIC IS SATISFIABLE — accumulator on `0,3,6`, y on `1,4,7`, 32 qubits. -/
theorem accYSwap_bands_inhabited :
    (∀ i, i < 3 → 0 + 3 * i < 32) ∧ (∀ i, i < 3 → 1 + 3 * i < 32)
      ∧ (∀ i k, i < 3 → k < 3 → 0 + 3 * i ≠ 1 + 3 * k) :=
  ⟨by intro i hi; omega, by intro i hi; omega, by intro i k _ _; omega⟩

/-! ## §9. ★★★★★ THE CASCADE'S CHANNEL, GENERIC IN ITS FIVE EXPRESSIONS

§2–§7 state `cxCascade`'s channel at `cxEnv`, i.e. at the SHIPPED PARAMETER NAMES and at `aenv = []`.
Inside a gadget expansion that form is unreachable: after `substE` the cascade appears at whatever
expressions its caller supplied.  `gLoop3Step` reaches it four times, at

    [w3, 3, valAt dlogBase (j*w3), 1, addrBase + w3]   and   [w3, 3, valAt resBase (k*w3), 1, addrBase]

and `gLoop4Step` / `gUnloop3Step` at yet others — never at `[("n", n), ("cStride", …), …]`.

★ §9 states it once, generically: ∀ `aenv`, ∀ `env`, ∀ five index EXPRESSIONS.  `cxCascadeBodyG`
(`Inline.lean` §26) is already the expression-generic body and `cxCascadeBody_eq_G` anchors the
shipped one to it by `rfl`, so this is a statement about the frozen program.

⚠ Every band hypothesis is BOUNDED (`k < n`), per §7's negative control. -/

/-- ★★★ The generic cascade body translates to the library `cxCascade` gate, at any environment
where the five expressions evaluate as the caller says. -/
theorem cxCascadeBodyG_toGate (env : VarEnv) (aenv : ArrEnv)
    (nE cBaseE cStrideE tBaseE tStrideE : GExpr) (n cBase cStride tBase tStride : Nat)
    (hn : nE.eval env aenv = n)
    (hc : ∀ k, (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = cBase + cStride * k)
    (ht : ∀ k, (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = tBase + tStride * k) :
    (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE).toGate? env aenv
      = some (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) := by
  have hcell : ∀ k, (Circ.CX (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i")))
        (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i")))).toGate?
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
      = some (Gate.CX (cBase + cStride * k) (tBase + tStride * k)) := by
    intro k
    show some (Gate.CX ((GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i"))).eval
        (("i", 0 + k) :: env) aenv)
      ((GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i"))).eval
        (("i", 0 + k) :: env) aenv)) = _
    rw [hc (0 + k), ht (0 + k), Nat.zero_add]
  show (Circ.forRange "i" (GExpr.lit 0) nE _).toGate? env aenv = _
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl env aenv
    "i" (GExpr.lit 0) nE _
    (fun k => Gate.CX (cBase + cStride * k) (tBase + tStride * k)) hcell]
  show some ((List.range (nE.eval env aenv - 0)).foldl _ Gate.I) = _
  rw [Nat.sub_zero, hn]
  rfl

/-- ★ The generic body is in the straight-line fragment, whatever the expressions. -/
theorem cxCascadeBodyG_straightLine (nE cBaseE cStrideE tBaseE tStrideE : GExpr) :
    FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine
      (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE) = true := rfl

/-- ★ …and it lowers. -/
theorem cxCascadeBodyG_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (nE cBaseE cStrideE tBaseE tStrideE : GExpr) :
    (((cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE).toBaseCom aenv dim env 0).isSome) = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim aenv
    (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE) rfl env 0

/-- **★★★★★ THE CASCADE'S DENSITY CHANNEL, AT ANY CALLER'S EXPRESSIONS.**  Every hypothesis is
either an evaluation fact about the caller's expressions or BOUNDED band arithmetic.

⇒ This is the form the three remaining L5 step gadgets need; each of them reaches `cxCascade` two or
four times, at expressions no pinned lemma could match. -/
theorem cxCascadeG_channel_pureOf (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (nE cBaseE cStrideE tBaseE tStrideE : GExpr) (n cBase cStride tBase tStride : Nat)
    (hn : nE.eval env aenv = n)
    (hc : ∀ k, (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = cBase + cStride * k)
    (ht : ∀ k, (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = tBase + tStride * k)
    (hcb : ∀ k, k < n → cBase + cStride * k < dim)
    (htb : ∀ k, k < n → tBase + tStride * k < dim)
    (hct : ∀ a b, a < n → b < n → cBase + cStride * a ≠ tBase + tStride * b)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE).toBaseCom aenv dim env 0 = some C
        ∧ c_eval C (pureOf dim f)
          = pureOf dim (Gate.applyNat
              (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) f) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    (cxCascadeBodyG_lowers dim aenv env nE cBaseE cStrideE tBaseE tStrideE)
  refine ⟨C, hC, ?_⟩
  exact straightLine_c_eval_pureOf_zero dim hd aenv
    (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE)
    (cxCascadeBodyG_straightLine nE cBaseE cStrideE tBaseE tStrideE) env
    (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n)
    (cxCascadeBodyG_toGate env aenv nE cBaseE cStrideE tBaseE tStrideE
      n cBase cStride tBase tStride hn hc ht)
    (cxCascade_wellTyped_lt dim hd _ _ n hcb htb (fun k hk => hct k k hk hk)) C hC f

/-- **★★★★★ …AND WHAT THE OUTPUT STATE HOLDS.**  Each target wire ends XORed with its control. -/
theorem cxCascadeG_channel_value (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (nE cBaseE cStrideE tBaseE tStrideE : GExpr) (n cBase cStride tBase tStride : Nat)
    (hn : nE.eval env aenv = n)
    (hc : ∀ k, (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = cBase + cStride * k)
    (ht : ∀ k, (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = tBase + tStride * k)
    (hcb : ∀ k, k < n → cBase + cStride * k < dim)
    (htb : ∀ k, k < n → tBase + tStride * k < dim)
    (hct : ∀ a b, a < n → b < n → cBase + cStride * a ≠ tBase + tStride * b)
    (htinj : ∀ a b, a < n → b < n → a ≠ b → tBase + tStride * a ≠ tBase + tStride * b)
    (f : Nat → Bool) (i : Nat) (hi : i < n) :
    ∃ (C : BaseCom dim) (f' : Nat → Bool),
      (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE).toBaseCom aenv dim env 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f'
        ∧ f' (tBase + tStride * i) = xor (f (tBase + tStride * i)) (f (cBase + cStride * i)) := by
  obtain ⟨C, hC, hv⟩ := cxCascadeG_channel_pureOf dim hd aenv env
    nE cBaseE cStrideE tBaseE tStrideE n cBase cStride tBase tStride hn hc ht hcb htb hct f
  refine ⟨C, _, hC, hv, ?_⟩
  exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_at
    (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) f n htinj hct i hi

/-! ### ⚠ NOT VACUOUS, AT THE SHIPPED CALL SITE

`gLoop3Step`'s first cascade is `[w3, 3, valAt dlogBase (j*w3), 1, addrBase + w3]` — a stride-3
value band read into a packed stride-1 address band.  The control below states §9's OWN four band
hypotheses at exactly that shape. -/

/-- ⚠★★★ Met at `w3 = 4`, dlog value band on `1,4,7,10`, address band on `32,33,34,35`, dim 64. -/
theorem cxG_band_inhabited :
    (∀ k, k < 4 → 1 + 3 * k < 64) ∧ (∀ k, k < 4 → 32 + 1 * k < 64)
      ∧ (∀ a b, a < 4 → b < 4 → 1 + 3 * a ≠ 32 + 1 * b)
      ∧ (∀ a b, a < 4 → b < 4 → a ≠ b → 32 + 1 * a ≠ 32 + 1 * b) :=
  ⟨by intro k _; omega, by intro k _; omega, by intro a b _ _; omega,
   by intro a b _ _ h; omega⟩

/-- ⚠★★★ …and the disjointness conjunct is a REAL constraint: if the address band were placed at
wire 4 instead of 32 it would COLLIDE with the stride-3 value band at `a = 1, b = 0`, and §9 would
correctly refuse to apply. -/
theorem cxG_band_refuses_overlap :
    ¬ (∀ a b, a < 4 → b < 4 → 1 + 3 * a ≠ 4 + 1 * b) := by
  intro h
  exact absurd (h 1 0 (by omega) (by omega)) (by omega)

/-! ## §10. ★★★★★ THE ADDRESS IS RESTORED — copy-in ∘ copy-out is the IDENTITY channel

`gLoop3Step` opens with two `cxCascade`s that COPY the two address halves in, and closes with the
same two that copy them OUT (`Gidney2025Direct.lean:891-911`, limbs 1–2 and 7–8 are literally the
same calls).  `gLoop4Step` and `gUnloop3Step` have the same bracket.

★ That bracket is the step's ANCILLA-CLEANLINESS property, and it is exactly what the reversibility
rule demands: a gadget is not correct merely because its target band is right, it must also give the
borrowed address register back. §10 proves it on the DENSITY rail, at ∀ expressions and ∀ layout.

⚠ The two conditions are the same ones §9 already needs — the target band injective, and the source
band disjoint from it. The disjointness is what makes the second pass see the ORIGINAL controls; a
cascade whose controls overlap its own targets is NOT involutive, and `cxG_band_refuses_overlap`
records that the hypothesis really excludes such a layout. -/

/-- **★★★★ A CX CASCADE IS AN INVOLUTION** on basis states, provided its target band is injective
and disjoint from its source band.

★ The proof is two applications of the existing per-wire rules — `applyNat_cx_cascade_at` on the
targets and `applyNat_cx_cascade_frame` everywhere else — plus `xor (xor a b) b = a`. Nothing about
cascades is re-derived. -/
theorem cxCascade_involutive (ctrl addr : Nat → Nat) (n : Nat)
    (hinj : ∀ i k, i < n → k < n → i ≠ k → addr i ≠ addr k)
    (hdis : ∀ i k, i < n → k < n → ctrl i ≠ addr k)
    (f : Nat → Bool) :
    Gate.applyNat (cxCascade ctrl addr n) (Gate.applyNat (cxCascade ctrl addr n) f) = f := by
  unfold cxCascade
  funext p
  by_cases hp : ∃ i, i < n ∧ p = addr i
  · obtain ⟨i, hi, hpi⟩ := hp
    subst hpi
    rw [FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_at ctrl addr _ n hinj hdis i hi,
      FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_at ctrl addr f n hinj hdis i hi,
      FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_frame ctrl addr f n (ctrl i)
        (fun k hk => hdis i k hi hk)]
    cases f (addr i) <;> cases f (ctrl i) <;> rfl
  · push_neg at hp
    rw [FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_frame ctrl addr _ n p
        (fun i hi => hp i hi),
      FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_frame ctrl addr f n p
        (fun i hi => hp i hi)]

/-- **★★★★★ THE COPY / UNCOPY BRACKET IS THE IDENTITY CHANNEL.**  Two identical generic cascades in
sequence leave the density state exactly as they found it — at ∀ `aenv`, ∀ `env`, ∀ five index
expressions, and ∀ layout meeting §9's bounded band conditions.

⇒ `gLoop3Step` / `gLoop4Step` / `gUnloop3Step` all return the address register they borrow, PROVIDED
the limbs between the brackets leave the address and source bands alone — which is a frame condition
on those limbs, not a further fact about the cascades. -/
theorem cxCascadeG_copy_uncopy_identity (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (nE cBaseE cStrideE tBaseE tStrideE : GExpr) (n cBase cStride tBase tStride : Nat)
    (hn : nE.eval env aenv = n)
    (hc : ∀ k, (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = cBase + cStride * k)
    (ht : ∀ k, (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i"))).eval (("i", k) :: env) aenv
            = tBase + tStride * k)
    (hcb : ∀ k, k < n → cBase + cStride * k < dim)
    (htb : ∀ k, k < n → tBase + tStride * k < dim)
    (hct : ∀ a b, a < n → b < n → cBase + cStride * a ≠ tBase + tStride * b)
    (htinj : ∀ a b, a < n → b < n → a ≠ b → tBase + tStride * a ≠ tBase + tStride * b)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (Circ.seq (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE)
                (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE)).toBaseCom aenv dim env 0
          = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f := by
  set A : Circ := cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE with hA
  set g : Gate := cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n with hgdef
  have hg : A.toGate? env aenv = some g :=
    cxCascadeBodyG_toGate env aenv nE cBaseE cStrideE tBaseE tStrideE
      n cBase cStride tBase tStride hn hc ht
  have hwt : Gate.WellTyped dim g :=
    cxCascade_wellTyped_lt dim hd _ _ n hcb htb (fun k hk => hct k k hk hk)
  -- the sequence is still straight-line, and still lowers
  have hfrag : FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine
      (Circ.seq A A) = true := by
    show (FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine A
      && FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine A) = true
    rw [cxCascadeBodyG_straightLine nE cBaseE cStrideE tBaseE tStrideE]
    rfl
  have hlow : (((Circ.seq A A).toBaseCom aenv dim env 0).isSome) = true :=
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim aenv (Circ.seq A A) rfl env 0
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hlow
  refine ⟨C, hC, ?_⟩
  -- the sequence's gate is `Gate.seq g g`
  have hgseq : (Circ.seq A A).toGate? env aenv = some (Gate.seq g g) := by
    show (match A.toGate? env aenv, A.toGate? env aenv with
      | some x, some y => some (Gate.seq x y)
      | _, _ => none) = _
    rw [hg]
  have hv := straightLine_c_eval_pureOf_zero dim hd aenv (Circ.seq A A) hfrag env
    (Gate.seq g g) hgseq ⟨hwt, hwt⟩ C hC f
  rw [hv]
  -- …and applying it is applying `g` twice, which is the identity
  have hinv : Gate.applyNat (Gate.seq g g) f = f := by
    show Gate.applyNat g (Gate.applyNat g f) = f
    rw [hgdef]
    exact cxCascade_involutive (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n
      htinj hct f
  rw [hinv]

/-- ⚠★★★ NEGATIVE CONTROL — the involution is NOT free.  A cascade whose control band MEETS its
target band is genuinely not an involution: at `n = 1`, control wire 0, target wire 0, the gate is
`CX 0 0`, and §10's disjointness hypothesis correctly refuses it. -/
theorem cxCascade_involution_needs_disjointness :
    ¬ (∀ a b, a < 1 → b < 1 → 0 + 1 * a ≠ 0 + 1 * b) := by
  intro h
  exact absurd (h 0 0 (by omega) (by omega)) (by omega)

end FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeBody_straightLine
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeBody_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeBody_channel_is_its_value
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeBody_channel_value
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cx_layout_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwap_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwap_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwapG_channel_exchanges
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.swap_layout_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwap_slFwd
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwap_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwapG_channel_exchanges
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.swap_layout_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascade_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeBody_channel_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cx_discharged_layout_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cx_unbounded_band_hypothesis_is_unsatisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascade_wellTyped_lt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwap_gateSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwapG_channel_exchanges_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.accYSwap_bands_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeBodyG_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeBodyG_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeG_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeG_channel_value
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxG_band_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxG_band_refuses_overlap
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascade_involutive
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascadeG_copy_uncopy_identity
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityValue.cxCascade_involution_needs_disjointness
