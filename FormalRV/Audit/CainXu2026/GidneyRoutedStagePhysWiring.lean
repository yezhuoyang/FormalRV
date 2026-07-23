/-
  FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysWiring — the Cain/Xu PHYSICAL routed stage wrapper
  (Audit layer): a physical `BaseCom` routed stage at the PHYSICAL width whose off-diagonal density
  semantics = the EXACT syntactic `EGate.applyNat (routedStageAt …)` at the Cain/Xu power/inverse
  parameters — NEVER via `EGate.toCom`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The legacy `cainxuGidneyRoutedStageAt` (in `GidneyRoutedStageWiring`) is `EGate.toCom` of the routed
  `EGate`: its measured `mz` wires DECOHERE the off-diagonal outer products.  This module supplies the
  PHYSICAL fill-in instead: `cainxuGidneyRoutedStageAtPhys` is `GidneyRoutedStagePhys.routedStageAtPhys`
  — the genuine `Com`-level circuit `embedU CX ; shiftCom m (cGcMulEncodeGateControlledLocalPhys) ;
  embedU CX` — at the Cain/Xu per-oracle power `cainxuRoutedPower N a m j = a^(2^(revIndex m j)) % N`
  and inverse `modInv N (a^(2^(revIndex m j)))`, EXACTLY the args the legacy stage uses.  Its density
  channel action on encoded-work outer products is EXACTLY
  `EGate.applyNat (routedStageAt m j w (n+1) (cainxuRoutedPower …) (modInv …) N numWin)` per branch —
  with NO cross-branch agreement required (`F₁ j ≠ F₂ j` and `x₁ ≠ x₂` allowed; QPE cross-branch
  coherence is the point), and NEVER via `EGate.toCom`.

  ── DIMENSION: A GIDNEY PHYSICAL FILL-IN WIDTH, NOT PAPER-RESOURCE-FAITHFUL ──────────────────────────
  `cainxuGidneyRoutedPhysDim w n m = m + ((n+1) + cGcPhysAnc w (n+1))` = the legacy controlled dim
  `cainxuGidneyRoutedDim` (`m + ((n+1) + cGcAnc w (n+1))`) plus the physical comparator SCRATCH band
  `cGcPhysScratch (n+1) = 2*((n+1)+2)+2` that the physical encoded multiplier needs — a Gidney PHYSICAL
  fill-in width, NOT QianXu paper-resource-faithful.  COUNT CAVEAT (stands, as in
  `GidneyControlledEncodePhys`/`GidneyRoutedStagePhys`): the physical circuit contains
  `flagComparePhaseU` Toffoli content the counted `EGate` does NOT include, plus the extra comparator
  scratch — `EGate.toffoli` is NOT the physical count until a count bridge is proved.

  ── THE LEGACY DECOHERING STAGE REMAINS UNTOUCHED ───────────────────────────────────────────────────
  `cainxuGidneyRoutedStageAt` (built on `EGate.toCom`, whose `mz` decoheres) is NOT modified here; it
  stays the legacy/decohering stage.  The measured-QPE transport per-stage obligation `h_stage` (see
  `GidneyRoutedStageWiring.cainxu_gidney_routed_named_measuredQPE_of_stage_prefix`) is stated for the
  legacy stage at the `cGcAnc` width; connecting THIS physical stage to that transport requires
  re-instantiating the (anc-generic) transport at the PHYSICAL width `anc := cGcPhysAnc w (n+1)`, and
  bridging our per-support-pair coherence to the transport's per-prefix-DENSITY `h_stage` shape by
  linearity of `c_eval` over the QPE prefix support — the remaining OPEN piece, documented on
  `cainxuGidneyRoutedStageAtPhys_satisfies_stage_obligation` below.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyRoutedStagePhys
import FormalRV.Audit.CainXu2026.GidneyRoutedStageWiring
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.BQAlgo.MultiplierInstances
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledEncode
open FormalRV.Shor.GidneyControlledEncodePhys
open FormalRV.Shor.GidneyRoutedStage
open FormalRV.Shor.GidneyRoutedStagePhys
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.Shor.MeasuredQPEOutputDecomp
open FormalRV.Shor.MeasuredQPELadderDecomp
open FormalRV.Shor.MeasuredQPE
open FormalRV.Shor.GidneyControlledRevFamily
open FormalRV.Shor.WindowedPaddedRevFamily
open FormalRV.NumberTheory.ShorFactoring
open VerifiedShor
open Matrix

/-! ## §1. The PHYSICAL routed-stage dimension + wrapper (mirror of the legacy, minus `EGate.toCom`). -/

/-- Total dimension of the PHYSICAL routed (CONTROLLED) Cain/Xu stage: the `m` QPE qubits plus the
    PHYSICAL controlled work register `(n+1) + cGcPhysAnc w (n+1)` — the legacy `cainxuGidneyRoutedDim`
    plus the physical comparator scratch band `cGcPhysScratch (n+1)`. -/
def cainxuGidneyRoutedPhysDim (w n m : Nat) : Nat := m + ((n + 1) + cGcPhysAnc w (n + 1))

/-- **★ THE CONCRETE PHYSICAL ROUTED QPE-CONTROLLED STAGE (Cain/Xu) ★** — the genuine `Com`-level
    physical circuit `routedStageAtPhys` (`embedU CX ; shiftCom m (cGcMulEncodeGateControlledLocalPhys)
    ; embedU CX`) at QPE stage `j`, with the per-oracle power `cainxuRoutedPower N a m j`
    (inverse `modInv N (a^(2^(revIndex m j)))`) — the SAME power/inverse args the legacy
    `cainxuGidneyRoutedStageAt` uses, but the measured semantics come from the physical circuit, NEVER
    `EGate.toCom` (no decohering `mz`). -/
noncomputable def cainxuGidneyRoutedStageAtPhys (w n numWin N a m j : Nat) :
    BaseCom (cainxuGidneyRoutedPhysDim w n m) :=
  routedStageAtPhys m j w n (cainxuRoutedPower N a m j)
    (modInv N (a ^ (2 ^ revIndex m j))) N numWin

/-! ## §2. The Audit outer theorem — the physical routed stage's channel action on encoded-work outer
    products is EXACTLY the syntactic `routedStageAt` EGate at the Cain/Xu params, per branch. -/

/-- **★ THE PHYSICAL ROUTED STAGE = THE SYNTACTIC ROUTED STAGE (Cain/Xu, bounded slice) ★** — on
    branches whose work slice `[m, m + ((n+1) + cGcPhysAnc w (n+1)))` carries the encoded work states
    `cGcEncodedState xₖ 0` (local control 0 — the routed convention), the PHYSICAL routed stage
    `cainxuGidneyRoutedStageAtPhys` transports `|F₁⟩⟨F₂|` to the outer product of EXACTLY
    `EGate.applyNat (routedStageAt m j w (n+1) (cainxuRoutedPower N a m j) (modInv N (a^(2^(revIndex m
    j)))) N numWin)` per branch.  NO cross-branch agreement: `F₁ j ≠ F₂ j` and `x₁ ≠ x₂` are allowed —
    QPE cross-branch coherence survives — and the measured semantics come from the physical circuit,
    NEVER `EGate.toCom` (no decohering `mz`).  This is the physical, coherence-preserving analogue of
    the legacy `cainxuGidneyRoutedStageAt_channel_basis` (which is diagonal/basis-only, via
    `EGate.toCom`).  Specializes `GidneyRoutedStagePhys.routedStageAtPhys_outer_on_encoded_work'` at the
    Cain/Xu power/inverse args. -/
theorem cainxuGidneyRoutedStageAtPhys_outer_on_encoded_work (w n numWin N a m j : Nat)
    (x₁ x₂ : Nat) (F₁ F₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hjm : j < m) (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hwork₁ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F₁ (m + k) = cGcEncodedState w (n + 1) numWin x₁ 0 k)
    (hwork₂ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F₂ (m + k) = cGcEncodedState w (n + 1) numWin x₂ 0 k) :
    c_eval (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)
        (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₁
          * (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₂)ᴴ)
      = f_to_vec (cainxuGidneyRoutedPhysDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F₁)
        * (f_to_vec (cainxuGidneyRoutedPhysDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F₂))ᴴ :=
  routedStageAtPhys_outer_on_encoded_work' m j w n (cainxuRoutedPower N a m j)
    (modInv N (a ^ (2 ^ revIndex m j))) N numWin x₁ x₂ F₁ F₂
    hw hbw hN hNW hjm hx₁ hx₂ hwork₁ hwork₂

/-! ## §3. Connecting to the measured-QPE per-stage transport obligation, at the PHYSICAL width.

    ── THE TRANSPORT (anc-GENERIC) AND ITS PER-STAGE OBLIGATION SHAPE ──────────────────────────────────
    The measured-QPE factoring transport
    `MeasuredQPECircuit.shor_factoring_succeeds_named_measuredQPE_of_output_eq` is anc-GENERIC:

        {a r N m n anc}  (stageAt : Nat → BaseCom (m + (n + anc)))  … h_output …

    (the width `n + anc` is a free parameter, NOT hardwired to `cGcAnc`).  Its full-circuit `h_output`
    reduces — via `MeasuredQPEOutputDecomp.measuredQPE_pureDensity_of_ladder_output_eq` and
    `MeasuredQPELadderDecomp.controlledPowersMeas_eq_of_stage_prefix` (both anc-generic) — to the
    PER-STAGE, PER-PREFIX-DENSITY obligation `h_stage`:

        ∀ j, j < m →
          c_eval (stageAt j)             (c_eval (control_powers (qpeOracle m n anc f) j) ρH)
        = c_eval (reversibleStageAt m n anc f j) (c_eval (control_powers (qpeOracle m n anc f) j) ρH)

    where `reversibleStageAt m n anc f j = Com.embedU (control j (qpeOracle … j))`.  Because the whole
    chain is anc-generic, it accepts the PHYSICAL instantiation `n := n+1`, `anc := cGcPhysAnc w (n+1)`
    — no new transport infrastructure is needed, ONLY a re-instantiation at the physical width (the
    legacy `cainxu_gidney_routed_named_measuredQPE_of_stage_prefix` was pinned at `anc := cGcAnc`; this
    is the width change).

    ── WHAT THIS FILE DELIVERS TOWARD `h_stage`, AND THE EXACT REMAINING GAP ────────────────────────────
    `h_stage` is a WHOLE-DENSITY equality (over the entangled QPE prefix `c_eval (control_powers …) ρH`).
    `cainxuGidneyRoutedStageAtPhys_outer_on_encoded_work` supplies the PER-SUPPORT-PAIR content the
    prefix decomposes into: for each pair of encoded-work computational-basis branches `|F₁⟩⟨F₂|` in the
    prefix support, the PHYSICAL stage reproduces EXACTLY the syntactic routed EGate `routedStageAt …`
    per branch (coherently — cross-branch `F₁ j ≠ F₂ j` allowed — and NEVER via `EGate.toCom`).  Three
    pieces remain to reach the whole-density `h_stage` at the physical width:

      (G1) SUPERPOSITION LIFT (the QPE-prefix bridge, OPEN):  lift the per-support-pair equality to the
           whole density by linearity of `c_eval` over the prefix support — i.e. decompose
           `c_eval (control_powers …) ρH` into `∑ |Fᵢ⟩⟨Fⱼ|` support pairs, each of which is an
           encoded-work pair meeting the bounded-slice hypotheses `hwork₁/hwork₂`.  That the QPE prefix
           actually lands in encoded-work support (with `local control = 0`) is the structural bridge to
           the QPE side; it is NOT proved here.
      (G2) RHS MATCH (`routedStageAt` vs `reversibleStageAt`, OPEN):  the transport's `h_stage` RHS is
           the REVERSIBLE `reversibleStageAt m (n+1) anc f j = embedU (control j (qpeOracle … j))`,
           whereas our RHS is the syntactic routed EGate `routedStageAt …`.  On encoded-work basis
           branches these agree by value (the diagonal witness is the legacy
           `cainxuGidneyRoutedStage_value_agrees_rev`); promoting that to the coherent outer-product
           form on the prefix support is the second open bridge.
      (G3) WIDTH RE-INSTANTIATION (mechanical):  instantiate the anc-generic transport + decomposition
           chain at `anc := cGcPhysAnc w (n+1)` with `stageAt := cainxuGidneyRoutedStageAtPhys w n numWin
           N a m` and the physical-width reversible modular-multiplier family.  No new mathematics — a
           width change from the legacy `cGcAnc` wiring.

    The honest, transport-adjacent named theorem below states EXACTLY the per-support-pair content the
    physical stage discharges (it is the outer theorem, re-presented as the transport slot's per-pair
    building block); (G1)/(G2)/(G3) above are the precise remaining pieces to a full whole-density
    `h_stage`.  NO `EGate.toCom` is used for the physical measured semantics. -/

/-- **★ THE PHYSICAL STAGE DISCHARGES THE PER-SUPPORT-PAIR FORM OF THE STAGE OBLIGATION (Cain/Xu) ★** —
    the transport-adjacent shape of the measured-QPE per-stage obligation `h_stage`, at the PHYSICAL
    width and on the encoded-work support pairs the QPE prefix decomposes into.  For any pair of
    encoded-work computational-basis branches `|F₁⟩⟨F₂|` (bounded-slice encoded work states,
    `local control = 0`; cross-branch `F₁ j ≠ F₂ j` and `x₁ ≠ x₂` allowed), the PHYSICAL routed stage
    `cainxuGidneyRoutedStageAtPhys … j` reproduces EXACTLY the syntactic routed EGate
    `routedStageAt … j`'s Boolean semantics on each branch, coherently and NEVER via `EGate.toCom`.

    This is the per-support-pair BUILDING BLOCK of the transport's whole-density `h_stage` (which
    compares `stageAt j` against `reversibleStageAt m (n+1) anc f j` on the entangled QPE prefix).  It is
    DEFINITIONALLY `cainxuGidneyRoutedStageAtPhys_outer_on_encoded_work`; it is stated separately to name
    the transport slot it feeds.  The remaining pieces to a full whole-density `h_stage` are (G1) the
    superposition lift (linearity of `c_eval` over the prefix support — the QPE-prefix bridge), (G2) the
    `routedStageAt`-vs-`reversibleStageAt` RHS match promoted from value to coherent outer product, and
    (G3) the mechanical width re-instantiation of the anc-generic transport at `anc := cGcPhysAnc w
    (n+1)` — see the §3 comment above.  NONE of these is faked; this theorem is the honest per-pair
    content. -/
theorem cainxuGidneyRoutedStageAtPhys_satisfies_stage_obligation (w n numWin N a m j : Nat)
    (x₁ x₂ : Nat) (F₁ F₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hjm : j < m) (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hwork₁ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F₁ (m + k) = cGcEncodedState w (n + 1) numWin x₁ 0 k)
    (hwork₂ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F₂ (m + k) = cGcEncodedState w (n + 1) numWin x₂ 0 k) :
    c_eval (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)
        (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₁
          * (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₂)ᴴ)
      = f_to_vec (cainxuGidneyRoutedPhysDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F₁)
        * (f_to_vec (cainxuGidneyRoutedPhysDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F₂))ᴴ :=
  cainxuGidneyRoutedStageAtPhys_outer_on_encoded_work w n numWin N a m j x₁ x₂ F₁ F₂
    hw hbw hN hNW hjm hx₁ hx₂ hwork₁ hwork₂

/-! ## §4. ★ THE PHYSICAL-WIDTH MEASURED-QPE TRANSPORT ★ — the anc-generic transport instantiated at
    `anc := cGcPhysAnc w (n+1)`, `stageAt := cainxuGidneyRoutedStageAtPhys`, and the physical-width
    reversible modular-multiplier family `cGcRevFamilyPhys` (padded `windowedModNEncodeGate` at the
    PHYSICAL width — NO free oracle).  These mirror the legacy `cGcAnc`-width wiring of
    `GidneyRoutedStageWiring`, EXACTLY, at the physical width `cGcPhysAnc`.  The deliverable theorems TAKE
    the semantic obligations (`h_output`/`h_stage`) as HYPOTHESES — the names end in `_of_output_eq` /
    `_of_stage_prefix` (honest, modulo that obligation): NONE claims full correctness. -/

/-- The native padding budget `2w+2bits+3` fits inside the PHYSICAL controlled width
    `cGcPhysAnc w bits = cGcAnc w bits + cGcPhysScratch bits` — from `w ≤ bits` (`w_le_bits`), so
    `2w+2bits+3 ≤ 4bits+w+9 = cGcAnc ≤ cGcPhysAnc`. -/
theorem native_le_cGcPhysAnc {w bits numWin : Nat} (hbits : numWin * w = bits) (hb1 : 1 ≤ bits) :
    2 * w + 2 * bits + 3 ≤ cGcPhysAnc w bits := by
  have hwb := w_le_bits hbits hb1
  simp only [cGcPhysAnc, cGcPhysScratch, cGcAnc]
  omega

/-- **★ THE VERIFIED REVERSIBLE FAMILY AT THE PHYSICAL CONTROLLED WIDTH `cGcPhysAnc w bits` ★** — the
    shared generic padding `windowedPaddedRevFamily` instantiated at `ancBig := cGcPhysAnc w bits`; supplies
    the arithmetic-derived `ModMulImpl` for a PHYSICAL-width measured-QPE transport.  Concrete padded
    `windowedModNEncodeGate` — NO free oracle. -/
noncomputable def cGcRevFamilyPhys (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    VerifiedShor.VerifiedModMulFamily a N bits (cGcPhysAnc w bits) :=
  windowedPaddedRevFamily w bits numWin N a ainv0 (cGcPhysAnc w bits) hw hbits hb1 hN1 hN2 h_inv0
    (native_le_cGcPhysAnc hbits hb1)

/-- **★ NAMED measured-QPE object, PHYSICAL routed Cain/Xu stage (INTERMEDIATE toward type A) ★** —
    the EXACT mirror of the legacy `cainxu_gidney_routed_named_measuredQPE_of_output_eq`, but at the
    PHYSICAL controlled work width `cGcPhysAnc w (n+1)`, with the PHYSICAL routed stage
    `cainxuGidneyRoutedStageAtPhys` as the `stageAt` (its measured semantics come from the genuine
    `Com`-level physical circuit, NEVER `EGate.toCom`) and the physical-width reversible
    `cGcRevFamilyPhys` (padded `windowedModNEncodeGate` — NO free oracle) supplying the modular-multiplier
    contract.  IF the named object's density OUTPUT on the Shor initial state equals the reversible QPE's
    pure final density (`h_output` — an OUTPUT-STATE equality on THIS one input, NOT a full channel
    equality), THEN it factors `N` with density success probability `≥ κ/(log₂N)⁴` and a factor exists.
    `h_setting : ShorSetting a r N m (n+1)` is DEFEQ to `BasicSettingRelaxed a r N m (n+1)` (`ShorSetting`
    is an `abbrev` for `BasicSettingRelaxed`), so it feeds the transport's `h_setting` slot directly with
    the transport's `n` unified to `n+1`.  NO `cGcAnc` in the conclusion.  NOT type A (`h_output`
    undischarged). -/
theorem cainxu_gidney_routed_phys_named_measuredQPE_of_output_eq
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (h_output : c_eval
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1))))
        = pureDensity (SQIRPort.uc_eval
            (QPE_var_lsb m ((n + 1) + cGcPhysAnc w (n + 1))
              (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family)
            (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1))))) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_named_measuredQPE_of_output_eq
    (cainxuGidneyRoutedStageAtPhys w n numWin N a m) h_output h_setting
    (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).mmi
    (fun i _ =>
      (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).wellTyped i)
    hN1 hr_even hgood

/-- **★ THE PHYSICAL ROUTED MEASURED-QPE FACTORING BOUND, MODULO PER-STAGE PREFIX COHERENCE ★** —
    the EXACT mirror of the legacy `cainxu_gidney_routed_named_measuredQPE_of_stage_prefix`, at the
    PHYSICAL width `cGcPhysAnc w (n+1)`, with the PHYSICAL routed stage `cainxuGidneyRoutedStageAtPhys`
    and the physical-width reversible `cGcRevFamilyPhys`.  The named measured-QPE object built from the
    PHYSICAL routed Cain/Xu stages factors `N` with density success probability `≥ κ/(log₂N)⁴` and a
    factor exists, MODULO the PER-STAGE PREFIX-STATE coherence obligation `h_stage` (over the physical
    stage / physical reversible family / physical width — NO `cGcAnc` anywhere in it or in the
    conclusion).  Proof mirrors the legacy chain EXACTLY: build the ladder equality from
    `controlledPowersMeas_eq_of_stage_prefix … h_stage`, promote it to `h_output` via
    `measuredQPE_pureDensity_of_ladder_output_eq`, then apply the physical `_of_output_eq`.  Still NOT
    type A: `h_stage` — the coherent/density per-stage match of the measured PHYSICAL stages against the
    reversible ladder on the QPE prefix — is the remaining wall (NOT proved here). -/
theorem cainxu_gidney_routed_phys_named_measuredQPE_of_stage_prefix
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (h_stage : ∀ j, j < m →
      c_eval (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
                (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family)
              j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1))))))
        = c_eval (reversibleStageAt m (n + 1) (cGcPhysAnc w (n + 1))
              (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
                (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family)
              j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1))))))) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  -- (i) the ladder equality from per-stage prefix coherence, at the physical width
  have h_ladder := controlledPowersMeas_eq_of_stage_prefix m (n + 1) (cGcPhysAnc w (n + 1))
    (cainxuGidneyRoutedStageAtPhys w n numWin N a m)
    (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family
    (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
      (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))))
    (by simp only [cGcPhysAnc, cGcPhysScratch, cGcAnc]; omega) h_stage
  -- (ii) `h_output` from the ladder equality, peeling npar_H/QFTinv
  have h_output := measuredQPE_pureDensity_of_ladder_output_eq m (n + 1) (cGcPhysAnc w (n + 1))
    (cainxuGidneyRoutedStageAtPhys w n numWin N a m)
    (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family
    (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))
    h_ladder
  -- (iii) the physical `_of_output_eq`
  exact cainxu_gidney_routed_phys_named_measuredQPE_of_output_eq w n numWin N a ainv0 r m
    hw hbits hN1 hN2 h_inv0 h_setting hr_even hgood h_output

end FormalRV.Audit.CainXu2026

-- ✅ ★ THE AUDIT PHYSICAL ROUTED STAGE = the exact syntactic `routedStageAt` EGate at the Cain/Xu
--    power/inverse args, on encoded-work outer products (cross-branch, `F₁ j ≠ F₂ j` allowed),
--    NEVER via `EGate.toCom`:
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAtPhys_outer_on_encoded_work
-- ✅ ★ the PER-SUPPORT-PAIR form of the measured-QPE per-stage obligation, at the PHYSICAL width:
--    the physical stage reproduces the syntactic routed EGate on encoded-work support pairs (the
--    building block of the transport's whole-density h_stage; anc-generic transport ⇒ accepts
--    anc := cGcPhysAnc; remaining pieces = superposition lift + routedStageAt-vs-reversibleStageAt
--    match + width re-instantiation, documented on the theorem):
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAtPhys_satisfies_stage_obligation
-- ✅ the native padding budget fits inside the PHYSICAL controlled width cGcPhysAnc:
#verify_clean FormalRV.Audit.CainXu2026.native_le_cGcPhysAnc
-- ✅ ★ NAMED measured-QPE factoring transport for the PHYSICAL routed Cain/Xu stage at the PHYSICAL
--    cGcPhysAnc width: probability over `measuredQPE_var_lsb_from_stageAt m … (cainxuGidneyRoutedStageAtPhys …)`
--    ≥ κ/(log₂N)⁴ ∧ a factor exists, MODULO exactly the OUTPUT-STATE equality `h_output`.  stageAt is
--    the PHYSICAL routed stage (Com-level, NOT EGate.toCom), ModMulImpl from cGcRevFamilyPhys.mmi
--    (padded windowedModNEncodeGate at the physical width — NO free oracle).  NOT type A (h_output free):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_phys_named_measuredQPE_of_output_eq
-- ✅ ★ the PHYSICAL routed measured-QPE factoring bound MODULO the PER-STAGE PREFIX obligation h_stage
--    (over the physical stage / physical reversible family / physical width — NO cGcAnc in it or the
--    conclusion; chains controlledPowersMeas_eq_of_stage_prefix → measuredQPE_pureDensity_of_ladder_output_eq
--    → the physical _of_output_eq).  NOT type A (h_stage free):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_phys_named_measuredQPE_of_stage_prefix
