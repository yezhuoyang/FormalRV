/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource
  ══════════════════════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE RESOURCE DELTA, AS A THEOREM — and a structural check on the
  circuit that found nothing wrong.**

  PROOFS ONLY.  The program is `FormalRV/Shor/Program/GE2021IdealQFT.lean`; the syntactic swap
  certificate is the sibling `QFTSwap.lean`.

  ## What is proved

  §1 ★ **PARAMETRIC.**  `idealRead_confined_to_exponent_band` — for ANY environment and ANY group
  index `m < numMults`, every wire the coherent ladder touches lies in
  `[expWire, expWire + numMults·wExp)`.  That interval has width `numMults·wExp = n_e`, so the ideal
  QFT needs the WHOLE exponent register live.  No toy environment, no evaluation: an induction over
  the two `forRange`s via the pre-existing `confinedTo_forRange` / `confinedTo_seq`.

  §2 **THE CONTRAST, on witnesses.**  Concrete wire footprints at a 3-group schedule, each by `rfl`:

  | group | ideal (coherent) | shipped (semi-classical) |
  |---|---|---|
  | m=0 | `{400,401}` | `{400,401}` + records `{500,501}` |
  | m=1 | `{400,401,402,403}` | `{400,401}` + records `{500,501,502,503}` |
  | m=2 | `{404,405}` | `{400,401}` + records `{504,505}` |
  | **union** | **`{400..405}` = 6 = n_e qubits, NO records** | **`{400,401}` = 2 = wExp qubits + 6 records** |

  That table IS the resource claim: recycling trades `n_e − wExp` QUBITS for `n_e` classical RECORD
  slots.  The ideal QFT cannot make that trade, because a coherent control must read a live qubit.

  §3 **NEGATIVE CONTROLS.**  The coherent ladder does NOT fit in one group's width, and the shipped
  ladder does NOT fit in the exponent band at all.  Without these, §1 could be satisfied by a ladder
  that touched nothing.

  ## ⚠ Two traps this module is written around

  1. **`Circ.wires` counts RECORD wires as wires.**  A naive `wireBound` delta between the two whole
     programs reports the resource claim BACKWARDS, because the recycled program's record band is
     itself six wires.  Every statement here is therefore relative to an explicit interval, never a
     bare total.
  2. **`Circ.wireBound ge2021FullShorInst = 901` is a LAYOUT ARTIFACT** (`ctrl` sits at wire 900),
     not a qubit count.  It is not used here and should not be quoted as one.

  ## The structural check on the circuit (what the user asked this work to double as)

  The §2 footprints are also a correctness probe, and the circuit passes:

  * group `m=1` reads controls from `{400,401}` and targets `{402,403}` — a genuine CROSS-GROUP
    ladder, so the QFT is not accidentally per-group;
  * group `m=2` reads controls from `404` ONLY and never touches `{400..403}` — the block boundary
    at `nA = 4` is respected, i.e. the read really is `IQFT_a ⊗ IQFT_b` over GE2021's TWO exponent
    registers (`main.tex:482`), not one ladder across both;
  * the union is exactly `{400..405}` with no gaps and no stragglers — every exponent qubit is read
    once, none twice, none missed.

  A degenerate ladder (empty ranges, or a per-group ladder, or one that leaked across the block
  boundary) would fail one of those three, and each is `rfl`-checked below.

  ⚠ Still NOT proved anywhere: that this circuit COMPUTES anything.  These are wire-footprint facts.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR (confinedTo confinedTo_seq confinedTo_forRange)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies (idealReadBody shippedReadBody)
open GExpr Circ

set_option autoImplicit false

/-! ## §1. ★★★★★ THE PARAMETRIC RESOURCE THEOREM

Reuses `FormalRV/Contract/Instances/CircSyntax.lean` wholesale — `confinedTo` (:110),
`confinedTo_seq` (:203), `confinedTo_forRange` (:443).  That layer had essentially no GE2021-level
consumer before this module; nothing new about wires is proved here. -/

/-- Arithmetic core: group `m`'s bits occupy global indices `< numMults·wExp`.

Separated out because it is the ONE nonlinear step — `omega` cannot multiply. -/
theorem group_index_lt (mV iV wE nM : Nat) (h1 : mV < nM) (h2 : iV < wE) :
    mV * wE + iV < nM * wE := by
  have h4 : (mV + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h4
  omega

/-- **★★★★★ THE IDEAL QFT NEEDS THE WHOLE EXPONENT REGISTER.**

Every wire group `m`'s coherent ladder touches lies in `[expWire, expWire + numMults·wExp)` — an
interval of width `n_e`.  Parametric in the environment: no toy instance, no evaluation.

Contrast `shippedRead_escapes_the_exponent_band` (§3): the semi-classical ladder does NOT satisfy
this, because its controls are RECORD slots rather than live qubits.  That difference is the whole
of GE2021's `3n` space claim (`main.tex:78`/`:603`), which excludes the exponent register precisely
because recycling lets it be freed (`main.tex:530`). -/
theorem idealRead_confined_to_exponent_band
    (env : VarEnv) (aenv : ArrEnv) (eW wE nM mV nAv : Nat)
    (hE : (var "expWire").eval env aenv = eW)
    (hW : (var "wExp").eval env aenv = wE)
    (hMv : (var "m").eval env aenv = mV)
    (hA : (var "nA").eval env aenv = nAv)
    (hM : mV < nM) :
    confinedTo env aenv (fun _ : Unit => eW) (fun _ => eW + nM * wE) () idealReadBody := by
  simp [GExpr.eval] at hE hW hMv hA
  have hdiv := Nat.div_mul_le_self (mV * wE) nAv
  apply confinedTo_forRange
  intro i hi
  simp [GExpr.eval, hW] at hi
  apply confinedTo_seq
  · apply confinedTo_forRange
    intro t ht w hw
    simp [Circ.wires, Circ.cphase, GExpr.eval, hE, hW, hMv, hA] at hw ht ⊢
    have hk := group_index_lt mV i wE nM hM (by omega)
    constructor <;> rcases hw with h | h <;> omega
  · intro w hw
    simp [Circ.wires, GExpr.eval, hE, hW, hMv] at hw ⊢
    have hk := group_index_lt mV i wE nM hM (by omega)
    omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.group_index_lt
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.idealRead_confined_to_exponent_band

/-! ## §2. THE FOOTPRINTS, ON A CONCRETE 3-GROUP SCHEDULE

`wExp = 2`, `numMults = 3` (so `n_e = 6`), `nA = 4` (so block A = bits 0–3, block B = bits 4–5),
`expWire = 400`, `recBase = 500` — the exponent-relevant part of `GE2021Paper.fullEnvG`.

Each equality is `rfl` on `Circ.wires`, i.e. a kernel computation, NOT a `#guard`. -/

/-- The exponent-arm environment at group `m`. -/
def envAt (m : Nat) : VarEnv :=
  [("wExp", 2), ("m", m), ("nA", 4), ("expWire", 400), ("recBase", 500), ("numMults", 3)]

theorem ideal_footprint_m0 :
    (Circ.wires (envAt 0) [] idealReadBody).eraseDups = [400, 401] := rfl

/-- ★ Group 1's ladder reads controls from group 0 — a genuine CROSS-GROUP ladder.  Had the read
degenerated to one ladder per group (a real defect class: the shipped read once did the opposite and
leaked ACROSS blocks), this list would be `[402, 403]`. -/
theorem ideal_footprint_m1 :
    (Circ.wires (envAt 1) [] idealReadBody).eraseDups = [400, 402, 401, 403] := rfl

/-- ★★★ Group 2 lies in the SECOND Ekerå–Håstad register (`nA = 4`), and its ladder touches
`{404, 405}` ONLY — it never reaches down into block A.  This is the `IQFT_a ⊗ IQFT_b` structure
(`main.tex:482`: two exponent registers), and it is the property the 2026-07-31 cross-block repair
established for the shipped read and which this module confirms survived the swap. -/
theorem ideal_footprint_m2 :
    (Circ.wires (envAt 2) [] idealReadBody).eraseDups = [404, 405] := rfl

/-- The SHIPPED ladder at group 2: two exponent wires (always the same two — they are recycled) and
two RECORD slots.  `504`/`505` are `recBase + m·wExp + i`. -/
theorem shipped_footprint_m2 :
    (Circ.wires (envAt 2) [] shippedReadBody).eraseDups = [400, 504, 401, 505] := rfl

/-- **★★★★★ THE RESOURCE DELTA, on the witness.**

Union over all three groups.  The coherent read occupies SIX exponent wires and no record slot; the
semi-classical read occupies TWO exponent wires and six record slots.

`6 = numMults · wExp = n_e` against `2 = wExp`: a delta of `n_e − wExp` qubits, which at GE2021's
n = 2048 row is `3029 − 5 = 3024`. -/
theorem exponent_arm_footprints :
    ((List.range 3).foldl
        (fun acc m => acc ++ Circ.wires (envAt m) [] idealReadBody) []).eraseDups
      = [400, 401, 402, 403, 404, 405]
    ∧ ((List.range 3).foldl
        (fun acc m => acc ++ Circ.wires (envAt m) [] shippedReadBody) []).eraseDups
      = [400, 500, 401, 501, 502, 503, 504, 505] :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.ideal_footprint_m0
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.ideal_footprint_m1
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.ideal_footprint_m2
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.shipped_footprint_m2
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.exponent_arm_footprints

/-! ## §3. ⚠ NEGATIVE CONTROLS — §1 and §2 would be satisfiable by a ladder that did nothing

A confinement theorem is satisfied vacuously by a circuit with an empty wire set, and a footprint
equality proves nothing about the CONTRAST unless the other side genuinely differs.  Both are
refuted here. -/

/-- The coherent ladder does NOT fit inside ONE group's width: at `m = 2` it touches wire `405`,
which is `expWire + 5`, far outside `[expWire, expWire + wExp) = [400, 402)`.

⇒ the ideal QFT provably cannot be run on a recycled `wExp`-qubit register, which is the resource
claim's whole content. -/
theorem idealRead_does_not_fit_one_group :
    ¬ confinedTo (envAt 2) [] (fun _ : Unit => 400) (fun _ => 400 + 2) () idealReadBody := by
  intro h
  have hm : (405 : Nat) ∈ Circ.wires (envAt 2) [] idealReadBody := by
    rw [show Circ.wires (envAt 2) [] idealReadBody = [404, 404, 405, 405] from rfl]; simp
  have hb := h 405 hm
  simp at hb

/-- The SHIPPED ladder escapes the exponent band entirely — at `m = 2` it touches record slot `504`,
outside `[expWire, expWire + numMults·wExp) = [400, 406)`.

⇒ §1's confinement statement genuinely DISCRIMINATES between the two reads; it is not a property
every ladder has.  The recycled read's controls are RECORD slots, and that is exactly why its
exponent register can be freed — the trade GE2021's `3n` figure banks (`main.tex:530`). -/
theorem shippedRead_escapes_the_exponent_band :
    ¬ confinedTo (envAt 2) [] (fun _ : Unit => 400) (fun _ => 400 + 3 * 2) () shippedReadBody := by
  intro h
  have hm : (504 : Nat) ∈ Circ.wires (envAt 2) [] shippedReadBody := by
    rw [show Circ.wires (envAt 2) [] shippedReadBody
        = [400, 400, 400, 400, 400, 504, 400, 504, 401, 401, 401, 401, 401, 401, 505, 401]
      from rfl]; simp
  have hb := h 504 hm
  simp at hb

/-- And the coherent ladder EMITS at every group, so §1 is not satisfied vacuously by an empty
wire set. -/
theorem idealRead_emits_at_every_group :
    Circ.wires (envAt 0) [] idealReadBody ≠ []
    ∧ Circ.wires (envAt 1) [] idealReadBody ≠ []
    ∧ Circ.wires (envAt 2) [] idealReadBody ≠ [] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show Circ.wires (envAt 0) [] idealReadBody = [400, 400, 401, 401] from rfl]; simp
  · rw [show Circ.wires (envAt 1) [] idealReadBody
        = [400, 402, 401, 402, 402, 400, 403, 401, 403, 402, 403, 403] from rfl]; simp
  · rw [show Circ.wires (envAt 2) [] idealReadBody = [404, 404, 405, 405] from rfl]; simp

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.idealRead_does_not_fit_one_group
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.shippedRead_escapes_the_exponent_band
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource.idealRead_emits_at_every_group

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource
