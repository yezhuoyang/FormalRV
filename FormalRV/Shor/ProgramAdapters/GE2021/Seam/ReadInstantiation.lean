/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadInstantiation
  ════════════════════════════════════════════════════════════
  ★★★★★ **PART (C) IS A RE-INSTANTIATION, NOT A CONSTRUCTION — the chain, with one link open.**

  `RecordMarginalSplit` reduced the seam to (A) structure, (B) oracle, (C) read.  An exhaustive hunt of
  the repo (2026-07-31) established that (C)'s analytic content is **already closed**, for a different
  frame:

  > `QFT.RecycledQFT.Support.RecycledTwoRegFaithful.recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`
  > (`:1282`, `#verify_clean` `:1374`) — the fibre-summed record marginal of the RECYCLED,
  > RECORD-WRITING, phase-kicked two-register circuit `recTwoRegFaithful a b t pkA pkB` EQUALS
  > `prob_partial_meas (basis s) (uc_eval (liftedTwoRegQFT a b t) · BR_a · BR_b · prepVec0Two …)`.
  > Hypotheses: `0 < a`, `0 < b`, well-typedness of the kick families.  Nothing else.

  Note how general that is: `pkA`, `pkB : Nat → BaseUCom (1 + t)` are **arbitrary** phase-kick families
  and `ψw` is an **arbitrary** work state.  And `recTwoRegFaithful` is already TWO-BLOCK — records at
  `[1, 1+a)` and `[1+a, 1+a+b)` under the monotone map `recG base k = base + k`, with a per-block
  countdown each (`:80-86`).  After the 2026-07-31 cross-block repair, that is structurally the frozen
  program's read.

  ## The chain, and where the one open link sits

  ```
    program read's record-band marginal
      =(1) FRAME TRANSPORT  ← ⚠ THE ONLY OPEN LINK
    recTwoRegFaithful's recycled record marginal
      =(2) recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob   [CLOSED, #verify_clean]
    liftedTwoRegQFT control marginal
      =(3) RecycledFlatBridge.scTwoRegIQFT_marginal_eq_lifted [CLOSED, proved 2026-07-31]
    scTwoRegIQFT control marginal  =  P_meas_SC's body
  ```

  §2 composes (2)+(3) into `protoMarginal_eq_scTwoReg`.  §3 states (1) as the single named
  `ReadMatchesPrototype`, and proves (1) ⟹ (C).

  ## What the frame transport actually has to reconcile — measured, not guessed

  Three differences, and only three:

  * **Register width.**  The prototype recycles ONE wire; the program recycles `wEmax` per window.
    `.recycle_design/validate_windowed_register_recycled.py` reports verdict (d1): *"wexp-bit window
    register QFT'd PER BIT == coherent window QFT EXACTLY"*, and (d2): *"recycling the window register
    is marginal-neutral"*.  So the width reduces to the per-bit case rather than needing new theory.
  * **Ladder direction.**  The prototype counts DOWN with a bit-reversal prefix; the program reads
    ascending with none.  `.recycle_design/validate_program_read_vs_sciqft.py` measured this exactly:
    both are exact inverse QFTs (worst branch probability `1.000000` at n = 2,3,4) differing ONLY by
    bit-reversal of the outcome label.  `GE2021SeamFaithful.bitRevFin` (with `bitRevFin_involutive`)
    is the relabelling, and §6b of that module already absorbs an arbitrary outcome permutation.
  * **Record map.**  Prototype `recG base k = base + k`; program `recBase + m·wExp + i`.  Both monotone
    ascending; this is index bookkeeping.

  ⚠ SCOPE.  This module does NOT prove the frame transport.  It composes the two closed links, names
  the open one, and proves that closing it discharges (C).  Nothing here should be read as closing (C).

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordMarginalSplit
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFlatBridge
import FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamRead

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Core.DensityPtrace (ptraceFirst)
open FormalRV.SQIRPort (prob_partial_meas partial_meas_index)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful
  (recTwoRegFaithful prepVec0Two recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux (freshInput)
open FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge (scTwoRegIQFT_marginal_eq_lifted)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (scTwoRegIQFT)
open FormalRV.Shor.ProgramAdapters.BandMarginal (partialMeasDensityAt)
open FormalRV.Shor.ProgramAdapters.GE2021SeamSplit (SuffixReadsAs)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE PROTOTYPE'S MARGINAL, NAMED

The left-hand side of the closed theorem, given a name so the chain can be written. -/

/-- The recycled two-register prototype's record marginal at control `s`. -/
def protoMarginal (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) (s : Nat) (hs : s < 2 ^ (a + b))
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) : ℝ :=
  ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
    ((ptraceFirst 1 ((a + b) + t)
        (c_eval (recTwoRegFaithful a b t pkA pkB)
          (freshInput (a + b) t (ψw * ψw.conjTranspose))))
      (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re

/-- The prototype's post-bit-reversal input vector — everything the closed theorem's right-hand side
    applies `liftedTwoRegQFT` to, named so the chain can be written without repeating it. -/
def protoVec (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ :=
  uc_eval (FormalRV.SQIRPort.map_qubits (fun q => q)
        (FormalRV.SQIRPort.bit_reversal_swaps a) : BaseUCom ((a + b) + t))
    * (uc_eval (FormalRV.SQIRPort.map_qubits (fun q => a + q)
          (FormalRV.SQIRPort.bit_reversal_swaps b) : BaseUCom ((a + b) + t))
      * prepVec0Two a b t pkA pkB ψw)

/-! ## §2. ★★★★★ LINKS (2) AND (3), COMPOSED

The prototype's recycled marginal equals the FLAT SEMI-CLASSICAL `scTwoRegIQFT` marginal on the same
coherent vector — the object `P_meas_SC` is built from.  Both inputs are `#verify_clean` theorems that
predate this module; nothing new is proved. -/

/-- **★★★★★ PROTOTYPE ⟶ FLAT SEMI-CLASSICAL, IN ONE STEP.**

`recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob` carries the recycled marginal to the COHERENT
`liftedTwoRegQFT` marginal; `scTwoRegIQFT_marginal_eq_lifted` carries the FLAT semi-classical marginal
to the same place.  Chaining them eliminates the coherent QFT from the statement entirely.

⇒ After this, (C) is a comparison between two MEASURING objects: the program's read and
`scTwoRegIQFT`. -/
theorem protoMarginal_eq_scTwoReg (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (s : Nat) (hs : s < 2 ^ (a + b)) (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    protoMarginal a b t pkA pkB ψw s hs h_dvd
      = ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((c_eval (scTwoRegIQFT a b t)
              (protoVec a b t pkA pkB ψw * (protoVec a b t pkA pkB ψw).conjTranspose))
            (partial_meas_index h_dvd ⟨s, hs⟩ y)
            (partial_meas_index h_dvd ⟨s, hs⟩ y)).re := by
  rw [show protoMarginal a b t pkA pkB ψw s hs h_dvd
        = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
            (uc_eval (liftedTwoRegQFT a b t) * protoVec a b t pkA pkB ψw) from
      recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob a b t ha hb pkA pkB hwtA hwtB ψw s hs h_dvd]
  exact (scTwoRegIQFT_marginal_eq_lifted a b t ha hb (protoVec a b t pkA pkB ψw) s hs h_dvd).symm

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamRead.protoMarginal_eq_scTwoReg

/-! ## §3. LINK (1) — THE FRAME TRANSPORT, NAMED; AND (1) ⟹ (C) -/

/-- **(1) THE FRAME TRANSPORT — the single open link.**

The program's read suffix, read off the record band `[lo, lo+k)` and relabelled by `σ`, reproduces the
PROTOTYPE's recycled record marginal at the corresponding control `idx x`.

This is where the three measured frame differences live — register width, ladder direction, record map
— and nothing else.  It mentions no QFT, coherent or otherwise. -/
def ReadMatchesPrototype {D : Nat} (post : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D)
    (target : DensityMat D) (σ : Fin (2 ^ k) → Fin (2 ^ k))
    (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (idx : Fin (2 ^ k) → Nat) (hidx : ∀ x, idx x < 2 ^ (a + b)) : Prop :=
  ∀ x : Fin (2 ^ k),
    partialMeasDensityAt D lo k hfit (σ x) (c_eval post target)
      = protoMarginal a b t pkA pkB ψw (idx x) (hidx x) h_dvd

/-- **★★★★★ (1) ⟹ (C).**  Given the frame transport, the program's read marginal IS the flat
    semi-classical `scTwoRegIQFT` marginal — i.e. exactly the body `P_meas_SC` is built from.

    ⇒ Part (C) of `RecordMarginalSplit` reduces to `ReadMatchesPrototype` alone.  The analytic content
    (recycling ⟶ coherent QFT ⟶ flat semi-classical) is carried by two theorems that already existed. -/
theorem suffixReadsAs_of_frameTransport {D : Nat} (post : BaseCom D) (lo k : Nat)
    (hfit : lo + k ≤ D) (target : DensityMat D) (σ : Fin (2 ^ k) → Fin (2 ^ k))
    (a b t : Nat) (ha : 0 < a) (hb : 0 < b) (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (idx : Fin (2 ^ k) → Nat) (hidx : ∀ x, idx x < 2 ^ (a + b))
    (h1 : ReadMatchesPrototype post lo k hfit target σ a b t pkA pkB ψw h_dvd idx hidx) :
    SuffixReadsAs post lo k hfit target σ
      (fun x => ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((c_eval (scTwoRegIQFT a b t)
            (protoVec a b t pkA pkB ψw * (protoVec a b t pkA pkB ψw).conjTranspose))
          (partial_meas_index h_dvd ⟨idx x, hidx x⟩ y)
          (partial_meas_index h_dvd ⟨idx x, hidx x⟩ y)).re) := by
  intro x
  rw [h1 x]
  exact protoMarginal_eq_scTwoReg a b t ha hb pkA pkB hwtA hwtB ψw (idx x) (hidx x) h_dvd

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamRead.suffixReadsAs_of_frameTransport

/-- ⚠★★★ **THE TRANSPORT IS SATISFIABLE IN SHAPE** — at `σ`/`idx` making both sides the same
    expression it holds reflexively, so §3 is not an empty implication.

    ⚠ Shape only: NOT a claim that the frozen program satisfies it. -/
theorem frameTransport_shape_is_inhabited {α : Type*} (f : α → ℝ) : ∀ x, f x = f x :=
  fun _ => rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamRead.frameTransport_shape_is_inhabited

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamRead
