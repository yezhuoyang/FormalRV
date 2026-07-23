/-
  FormalRV.Shor.Resource.PhysAdderDecomp — OPENING the measured Gidney modular adder
  gadget `mulNAdder` structurally into its pieces, closing the Clifford channels and the
  `flagComparePhaseU` Cuccaro comparator, and bottoming out at the measured-adder core
  `gidneyAdderMeasuredPhys` (the known measured-coherence wall).
  ════════════════════════════════════════════════════════════════════════════════════════════

  WHERE THIS SITS.  `FormalRV.Shor.Resource.PhysMulNDecomp` §5 opened the per-window measured core
  `mulNWindow` into `lookup ; adder ; lookup`, leaving the TWO deepest measured gadgets `mulNLookup`
  and `mulNAdder` as the sole obligations.  This file OPENS the measured Gidney modular adder
  `mulNAdder = cGidneyModAddRegMeasuredPhysWithResiduals dim (n+1) N ctrl readWordClearPhys
  flagClearPhys`, whose skeleton (`GidneyModAddRegPhys.lean:178`) is a `Com.useq` chain of the
  following pieces (association read verbatim from the def):

    [1] ctrlMaskRead              — `embedU (Gate.toUCom (ctrlMaskRead ctrl (bits+1)))`   (Toffoli mask)
    [2] gidneyAdderMeasuredPhys   — forward measured Gidney adder    (★ MEASURED-CORE WALL)
    [3] readWordClearPhys         — `measANDWordClearPhys` read-word clear     (Clifford, CLOSED)
    [4] result CX                 — `embedU (Gate.toUCom (CX (target_idx bits) (adder_n_qubits …)))`
    [5] prepareMaskedP            — `embedU (Gate.toUCom (prepareMaskedP …))`  (CX cascade, prepare)
    [6] gidneyAdderMeasuredPhys   — reverse measured Gidney adder    (★ MEASURED-CORE WALL)
    [7] prepareMaskedP            — `embedU (Gate.toUCom (prepareMaskedP …))`  (CX cascade, un-prepare)
    [8] flagClearPhys             — `measPhaseFnUncompute (flagComparePhaseU …)` (comparator, CLOSED)

  with `bits = n+1`, so `bits+1 = n+2` and both `gidneyAdderMeasuredPhys` occurrences are
  `gidneyAdderMeasuredPhys dim (n+2)`.

  WHAT IS CLOSED HERE.
    • The read-word clear `measANDWordClearPhys` (piece [3]) is PURE CLIFFORD; its `comRVec`
      (`comRVec_measANDWordClearPhys`, closed form `h = 3W`, `x = W`, `cnot = W`, `meas = W`,
      `oneQ = 1+4W`, `gates = 1+5W`, `t = 0`) and `BaseComWellTyped`
      (`baseComWellTyped_measANDWordClearPhys`) are FULLY CLOSED, by induction on `W`.
    • The `flagComparePhaseU` Cuccaro comparator (inside piece [8]) is `marshal ; CZ ; reverse
      marshal`; its `uRVec` (`uRVec_flagComparePhaseU`) is CLOSED with T field
      `.t = 14 * countToffoli (flagCompareMarshal W C srcPos tgtPos S)` — the comparator's Toffoli
      content is NOT zeroed (`14 = 2·7` per marshal Toffoli, counted twice by the marshal/reverse
      pair).  The flag-clear channel `measPhaseFnUncompute` (piece [8]) `comRVec`
      (`comRVec_measPhaseFnUncompute`) and `BaseComWellTyped`
      (`baseComWellTyped_measPhaseFnUncompute`) are CLOSED in terms of `uRVec (flagComparePhaseU …)`.
    • The single-`Gate` leaves [1] ctrlMaskRead, [4] result CX, [5]/[7] prepareMaskedP are handled by
      the shared `uRVec_toUCom` bridge (their `.t = 7 · countToffoli`, `.cnot = 6 · countToffoli +
      countCNOT`, etc.), left in that `countToffoli/countCNOT/countX/countI` form (honest — no fake
      closed integer is forced; the mask's Toffoli count is `countToffoli (ctrlMaskRead …)`).

  WHAT REMAINS — THE MEASURED-ADDER CORE WALL.  The TWO `gidneyAdderMeasuredPhys dim (n+2)` terms
  (pieces [2] and [6]) are the SOLE remaining obligation.  Their per-gadget `comRVec` /
  `BaseComWellTyped` are NOT closed here — the measured Gidney adder's `BaseCom` coherence channel
  is the known measured-adder wall.  The structural decomposition `comRVec_mulNAdder_decomp` leaves
  BOTH terms SYMBOLIC (`comRVec (gidneyAdderMeasuredPhys dim (n+2))`), and the WT reduction
  `baseComWellTyped_mulNAdder_of_core` takes the core's `BaseComWellTyped` as the honest residual
  hypothesis `hcore`.  This is the honest bottom of the whole physical-count reduction.

  ════════════════════════════════════════════════════════════════════════════════════════════
  ★ RESOURCE SIDE NOW CLOSED DOWN TO `gidneyAdderMeasuredPhys` — ALL FIELDS (§6′ + §6½).

  The comparator-marshal + mask Toffoli counts are computed to CLOSED values with the correct
  UNITS (‼ `Resource.countToffoli` counts CCX/Toffoli GATES — there is NO factor of 7; the 7 lives
  ONLY in the T-count `Gate.tcount = 7·countToffoli`):

      countToffoli (flagCompareMarshal W C srcPos tgtPos S) = 4·(W+1)
        (= 2·(W+1) from `cuccaro_addConstGate (W+1)` + 2·(W+1) from `regCompareXor (W+1)`; the two
         `regCopy` copy cascades and the trailing `X` carry no Toffoli — the two `2·(W+1)` are the
         Cuccaro pieces' Toffoli counts, i.e. `tcount 14·(W+1) / 7`, NOT `14·(W+1)`);
      countToffoli (ctrlMaskRead ctrl bits)                 = bits      (one CCX per source bit).

  Every `comRVec (mulNAdder …)` field then reduces to a CLOSED leaf overhead PLUS the SOLE
  measured-core term `2·(comRVec (gidneyAdderMeasuredPhys dim (n+2))).F`:

      • `s`    = 2·core.s                                  (FULLY closed — no Clifford-S in the leaves)
      • `t`    = 7·(n+2) + 56·(n+3) + 2·core.t             (FULLY closed; 56·(n+3) = 14·4·(n+3), the
                                                            comparator's Toffoli content, NOT zeroed)
      • `h`    = 5·(n+2) + 16·(n+3) + 3 + 2·core.h         (FULLY closed)
      • `meas` = (n+3) + 2·core.meas                       (FULLY closed — W read-word-clear measures
                                                            + 1 flag-clear measure, W = n+2)
      • `x`    = (n+2) + (2·countX(marshal) + 1) + 2·core.x
      • `idc`  = 2 + 2·countI(prepareMaskedP) + 2·countI(marshal) + 2·core.idc
      • `cnot` = 6·(n+2) + (n+2) + 1 + 2·countCNOT(prepareMaskedP)
                   + (48·(n+3) + 2·countCNOT(marshal) + 1) + 2·core.cnot
      • `oneQ` = (9·(n+2)+1) + (1+4·(n+2)) + 2·countI(prepareMaskedP)
                   + (72·(n+3) + 2·countX(marshal) + 2·countI(marshal) + 4) + 2·core.oneQ
      • `gates`= (15·(n+2)+1) + (1+5·(n+2)) + 1 + 2·(n+3)
                   + (120·(n+3) + 2·countX(marshal) + 2·countI(marshal) + 2·countCNOT(marshal) + 5)
                   + 2·core.gates

  ‼ HONEST LEAF RESIDUALS (`x`, `idc`, `cnot`, `oneQ`, `gates`).  These four fields additionally
  carry the marshal's / masked-prepare's `countX / countCNOT / countI` — LEAF gadget counts that
  depend on the BIT PATTERN of the constants `C = 2^(n+2)−N` / `N` (Cuccaro add-const prepare `X`s,
  `targetComplement` `X`s, MAJ-chain CNOTs, masked-prepare `CX`/`I` split).  NO existing lemma
  closes these to an integer, so they are honestly left as explicit LEAF symbols rather than faked
  into a closed number.  They are NOT the measured-adder wall — they are fully-evaluated LEAF
  gadgets, not recursion into the adder core.  Only `2·core.F` genuinely bottoms out at the
  measured-adder core `gidneyAdderMeasuredPhys`.  The FOUR fully-closed fields (`s`, `t`, `h`,
  `meas`) carry ONLY `2·core.F`.

  COUNT DISCIPLINE.  Native `comRVec`/`uRVec` ONLY — no `EGate.tcount`/`EGate.toffoli` (which would
  charge the measured `EGate.mz` at cost 0 and OMIT the comparator's genuine Toffoli content).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean` —
  axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Shor.Resource.PhysMulNDecomp
import FormalRV.Shor.Resource.PhysLeafCounts
import FormalRV.Shor.Resource.PhysLookupDecomp
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.GidneyControlledStep (cGcLocalCtrl)
open FormalRV.Shor.MeasuredPhaseFnUncompute (measPhaseFnUncompute)
open FormalRV.Shor.FlagComparePhase (flagComparePhaseU flagCompareMarshal)
open FormalRV.Arithmetic.MeasuredAdder (srcA_idx ctrlMaskRead)
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup (prepareMaskedP)
open FormalRV.Shor.GidneyModAddRegPhys (cGidneyModAddRegMeasuredPhysWithResiduals)
open FormalRV.Shor.MeasuredANDWordPhys (measANDWordClearPhys)
open FormalRV.Shor.MeasuredAdderCarryPhys (gidneyAdderMeasuredPhys)
open FormalRV.Shor.Resource.PhysLeafCounts (comRVec_measANDUncompute)
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute)
open FormalRV.Shor.GidneyInPlace.GatePerm (reverse_wellTyped)
open FormalRV.Shor.GidneyInPlace.GateReversible

/-! ## §0. `bitCountBelow` — the genuine population count of a classical constant.

    `bitCountBelow c b` = number of set bits of `c` strictly below index `b`, DEFINED UPSTREAM in
    `PhysLookupDecomp` (`FormalRV.Shor.Resource.bitCountBelow`, re-used here without redefinition).
    This is the EXACT, computable quantity that governs the `countX` / `countI` splits of the two
    data-dependent leaf gadgets in the modular adder:
      • `cuccaro_prepareConstRead` writes one `X` per set bit of the add-constant `C`;
      • `prepareMaskedP` writes one `CX` per set bit of the masked constant `p`.
    Both are honestly `bitCountBelow`-dependent (there is NO single closed integer for them — the
    split depends on the bit pattern of the constant), so we keep them as EXACT `bitCountBelow`
    expressions rather than faking an integer. -/

/-! ## §1. `Gate.reverse` count lemmas.

    `Gate.reverse` fixes every generator (`I/X/CX/CCX` reverse to themselves) and only reorders
    `seq` (reversing the composition order).  Each honest `Resource` counter therefore returns the
    SAME value on `Gate.reverse g` as on `g` (the `seq` case uses commutativity of `+`).  This
    unblocks the reverse-marshal count in the `flagComparePhaseU` comparator.

    Placed here (NOT in `Resource/GateCount.lean`) because `Gate.reverse` lives in
    `Shor.GidneyInPlace.GateReversible`, downstream of the R3-restricted `Resource/` layer. -/

/-- **★ `countToffoli` is invariant under `Gate.reverse`.**  Generators are fixed; `seq` reverses
    order, and `+` is commutative. -/
theorem countToffoli_reverse (g : Gate) :
    Resource.countToffoli (Gate.reverse g) = Resource.countToffoli g := by
  induction g with
  | I => rfl
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | seq g₁ g₂ ih₁ ih₂ =>
      show Resource.countToffoli (Gate.reverse g₂) + Resource.countToffoli (Gate.reverse g₁)
          = Resource.countToffoli g₁ + Resource.countToffoli g₂
      rw [ih₁, ih₂]; ring

/-- **`countCNOT` is invariant under `Gate.reverse`.** -/
theorem countCNOT_reverse (g : Gate) :
    Resource.countCNOT (Gate.reverse g) = Resource.countCNOT g := by
  induction g with
  | I => rfl
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | seq g₁ g₂ ih₁ ih₂ =>
      show Resource.countCNOT (Gate.reverse g₂) + Resource.countCNOT (Gate.reverse g₁)
          = Resource.countCNOT g₁ + Resource.countCNOT g₂
      rw [ih₁, ih₂]; ring

/-- **`countX` is invariant under `Gate.reverse`.** -/
theorem countX_reverse (g : Gate) :
    Resource.countX (Gate.reverse g) = Resource.countX g := by
  induction g with
  | I => rfl
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | seq g₁ g₂ ih₁ ih₂ =>
      show Resource.countX (Gate.reverse g₂) + Resource.countX (Gate.reverse g₁)
          = Resource.countX g₁ + Resource.countX g₂
      rw [ih₁, ih₂]; ring

/-- **`countI` is invariant under `Gate.reverse`.** -/
theorem countI_reverse (g : Gate) :
    Resource.countI (Gate.reverse g) = Resource.countI g := by
  induction g with
  | I => rfl
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | seq g₁ g₂ ih₁ ih₂ =>
      show Resource.countI (Gate.reverse g₂) + Resource.countI (Gate.reverse g₁)
          = Resource.countI g₁ + Resource.countI g₂
      rw [ih₁, ih₂]; ring

/-! ## §2. The read-word clear `measANDWordClearPhys` — CLOSED, PURE CLIFFORD.

    `measANDWordClearPhys dim ctrl bIdx cIdx W` folds a base identity leaf with `W` copies of the
    Clifford `measANDUncompute` (each `.t = 0`, `.h = 3`, `.x = 1`, `.cnot = 1`, `.meas = 1`,
    `.oneQ = 4`, `.gates = 5`).  Induction on `W` gives the closed vector below. -/

/-- **★ THE READ-WORD CLEAR RESOURCE VECTOR (CLOSED, `.t = 0`).**  `measANDWordClearPhys dim ctrl
    bIdx cIdx W` costs, as an explicit `comRVec`:

        t = 0   (‼ PURE CLIFFORD — the read-word clear is a cascade of measured-AND uncomputes),
        s = 0,  h = 3·W,  x = W,  idc = 1,  cnot = W,
        oneQ = 1 + 4·W,  gates = 1 + 5·W,  meas = W,  ambientWidth = dim.

    Breakdown: the base leaf `embedU (Gate.toUCom Gate.I)` (`idc = oneQ = gates = 1`) plus `W`
    measured-AND uncomputes (each `h += 3`, `x += 1`, `cnot += 1`, `meas += 1`, `oneQ += 4`,
    `gates += 5`).  Induction on `W`. -/
theorem comRVec_measANDWordClearPhys (dim ctrl : Nat) (bIdx cIdx : Nat → Nat) (W : Nat) :
    comRVec (measANDWordClearPhys dim ctrl bIdx cIdx W)
      = { t := 0, s := 0, h := 3 * W, x := W, idc := 1, cnot := W,
          oneQ := 1 + 4 * W, gates := 1 + 5 * W, meas := W, ambientWidth := dim } := by
  induction W with
  | zero =>
      show comRVec (Com.embedU (Gate.toUCom dim Gate.I)) = _
      rw [comRVec_embedU, uRVec_toUCom]
      rw [RVec.ext_iff']
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
        simp [Resource.countToffoli, Resource.countX, Resource.countI, Resource.countCNOT]
  | succ W ih =>
      show comRVec (Com.useq (measANDWordClearPhys dim ctrl bIdx cIdx W)
          (measANDUncompute dim ctrl (bIdx W) (cIdx W))) = _
      rw [comRVec_useq, ih, comRVec_measANDUncompute]
      rw [RVec.ext_iff']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [RVec.add_t, RVec.add_s, RVec.add_h, RVec.add_x, RVec.add_idc,
          RVec.add_cnot, RVec.add_oneQ, RVec.add_gates, RVec.add_meas, RVec.add_ambientWidth]
      all_goals first | omega | exact Nat.max_self dim

/-- **★ The read-word clear is well-typed** provided its three families of wires are in range and
    disjoint as required by each `measANDUncompute` leaf (`ctrl < dim`; each `bIdx i`, `cIdx i` in
    range; and `ctrl ≠ bIdx i` for the leaf's `CZ`).  The base identity leaf is discharged from
    `0 < dim`; each step is `baseComWellTyped_measANDUncompute`.  Induction on `W`. -/
theorem baseComWellTyped_measANDWordClearPhys (dim ctrl : Nat) (bIdx cIdx : Nat → Nat) (W : Nat)
    (hd : 0 < dim) (hctrl : ctrl < dim)
    (hb : ∀ i, i < W → bIdx i < dim) (hc : ∀ i, i < W → cIdx i < dim)
    (hbne : ∀ i, i < W → ctrl ≠ bIdx i) :
    BaseComWellTyped (measANDWordClearPhys dim ctrl bIdx cIdx W) := by
  induction W with
  | zero =>
      show BaseComWellTyped (Com.embedU (Gate.toUCom dim Gate.I))
      exact Gate.WellTyped_toUCom dim Gate.I hd
  | succ W ih =>
      show BaseComWellTyped (Com.useq (measANDWordClearPhys dim ctrl bIdx cIdx W)
          (measANDUncompute dim ctrl (bIdx W) (cIdx W)))
      refine ⟨ih (fun i hi => hb i (by omega)) (fun i hi => hc i (by omega))
        (fun i hi => hbne i (by omega)), ?_⟩
      exact baseComWellTyped_measANDUncompute dim ctrl (bIdx W) (cIdx W)
        hctrl (hb W (Nat.lt_succ_self W)) (hc W (Nat.lt_succ_self W))
        (hbne W (Nat.lt_succ_self W))

/-! ## §3. The `flagComparePhaseU` Cuccaro comparator — CLOSED `uRVec`, NOT zeroed.

    `flagComparePhaseU dim W C ctrlWire srcPos tgtPos S = UCom.seq (marshal) (UCom.seq (CZ) (reverse
    marshal))`, a `BaseUCom`.  Its `uRVec` is the sum over the seq: `uRVec (Gate.toUCom marshal) +
    uRVec (CZ) + uRVec (Gate.toUCom (reverse marshal))`.  The marshal is a genuine Toffoli-bearing
    `Gate` (`cuccaro_addConstGate` etc.), so its Toffoli content is NOT zeroed: the T field is
    `7 · countToffoli(marshal)` per copy, `14 · countToffoli(marshal)` for the marshal/reverse pair
    (using `countToffoli_reverse`), plus the single `CZ` (`.t = 0`). -/

/-- `uRVec` of a `UCom.seq` is the componentwise sum of the two summands' `uRVec`s (each field is a
    `_seq` law of the underlying `BaseUCom` counter). -/
theorem uRVec_seq {dim : Nat} (u v : BaseUCom dim) :
    uRVec (UCom.seq u v) = uRVec u + uRVec v := by
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact (Nat.max_self dim).symm

/-- **★ THE FLAG COMPARATOR RESOURCE VECTOR (CLOSED, comparator T NOT zeroed).**  The
    `flagComparePhaseU` compare-phase unitary `marshal ; CZ ; reverse-marshal` has resource vector

        t     = 14 · countToffoli(marshal)   (‼ the comparator's Toffoli content, NOT zeroed;
                                               7 per marshal Toffoli, ×2 for the marshal/reverse pair),
        s     = 0,
        h     = 4 · countToffoli(marshal) + 2   (2 H per marshal Toffoli ×2 marshals, + 2 from the CZ),
        x     = 2 · countX(marshal),
        idc   = 2 · countI(marshal),
        cnot  = 12 · countToffoli(marshal) + 2 · countCNOT(marshal) + 1   (6 per Toffoli ×2, plus the
                                                                            CZ's one CNOT),
        oneQ  = 18 · countToffoli(marshal) + 2 · countX(marshal) + 2 · countI(marshal) + 2,
        gates = 30 · countToffoli(marshal) + 2 · countX(marshal) + 2 · countI(marshal)
                  + 2 · countCNOT(marshal) + 3,
        meas  = 0,  ambientWidth = dim,

    where `marshal = flagCompareMarshal W C srcPos tgtPos S`.  Computed via `uRVec_seq` +
    `uRVec_toUCom` on both marshals (reverse handled by the §1 `count*_reverse` lemmas) + the leaf
    `uRVec_CZ` (`= 2 H, 1 CNOT`). -/
theorem uRVec_flagComparePhaseU (dim W C ctrlWire : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat) :
    uRVec (flagComparePhaseU dim W C ctrlWire srcPos tgtPos S)
      = { t     := 14 * Resource.countToffoli (flagCompareMarshal W C srcPos tgtPos S),
          s     := 0,
          h     := 4 * Resource.countToffoli (flagCompareMarshal W C srcPos tgtPos S) + 2,
          x     := 2 * Resource.countX (flagCompareMarshal W C srcPos tgtPos S),
          idc   := 2 * Resource.countI (flagCompareMarshal W C srcPos tgtPos S),
          cnot  := 12 * Resource.countToffoli (flagCompareMarshal W C srcPos tgtPos S)
                     + 2 * Resource.countCNOT (flagCompareMarshal W C srcPos tgtPos S) + 1,
          oneQ  := 18 * Resource.countToffoli (flagCompareMarshal W C srcPos tgtPos S)
                     + 2 * Resource.countX (flagCompareMarshal W C srcPos tgtPos S)
                     + 2 * Resource.countI (flagCompareMarshal W C srcPos tgtPos S) + 2,
          gates := 30 * Resource.countToffoli (flagCompareMarshal W C srcPos tgtPos S)
                     + 2 * Resource.countX (flagCompareMarshal W C srcPos tgtPos S)
                     + 2 * Resource.countI (flagCompareMarshal W C srcPos tgtPos S)
                     + 2 * Resource.countCNOT (flagCompareMarshal W C srcPos tgtPos S) + 3,
          meas  := 0, ambientWidth := dim } := by
  unfold flagComparePhaseU
  rw [uRVec_seq, uRVec_seq, uRVec_toUCom, uRVec_toUCom, PhysLeafCounts.uRVec_CZ,
      countToffoli_reverse, countCNOT_reverse, countX_reverse, countI_reverse]
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RVec.add_t, RVec.add_s, RVec.add_h, RVec.add_x, RVec.add_idc,
      RVec.add_cnot, RVec.add_oneQ, RVec.add_gates, RVec.add_meas, RVec.add_ambientWidth]
  all_goals first | ring | simp only [Nat.max_self]

/-! ## §4. The flag-clear channel `measPhaseFnUncompute` — CLOSED in terms of `uRVec U`.

    `measPhaseFnUncompute dim U q = useq (embedU (H q)) (meas q (useq (embedU U) (embedU (X q)))
    cskip)`.  The `Com.meas` node's static-sum policy charges the true branch `U ; X q` and the
    empty false branch `cskip` (= 0), plus `meas := 1`; the leading `H q` adds 1 H.  So on every
    field except `meas` the count is `uRVec (H q) + uRVec U + uRVec (X q)`; the `meas` field is
    `1 + (uRVec U).meas + 0 = 1` (a bare unitary `U` has `.meas = 0`). -/

/-- **★ THE FLAG-CLEAR CHANNEL RESOURCE VECTOR (CLOSED in `uRVec U`).**  `measPhaseFnUncompute dim
    U q` costs, as an explicit `comRVec`, `uRVec (H q) + uRVec U + uRVec (X q)` on every additive
    field, with `.meas = 1` (the single measurement node — `U` is a bare unitary):

        t    = (uRVec U).t,     s = (uRVec U).s,
        h    = (uRVec U).h + 1  (the leading `H q`),
        x    = (uRVec U).x + 1  (the resetting `X q`),
        idc  = (uRVec U).idc,   cnot = (uRVec U).cnot,
        oneQ = (uRVec U).oneQ + 2,   gates = (uRVec U).gates + 2,
        meas = 1,  ambientWidth = dim. -/
theorem comRVec_measPhaseFnUncompute (dim : Nat) (U : BaseUCom dim) (q : Nat) :
    comRVec (measPhaseFnUncompute dim U q)
      = { t := (uRVec U).t, s := (uRVec U).s, h := (uRVec U).h + 1, x := (uRVec U).x + 1,
          idc := (uRVec U).idc, cnot := (uRVec U).cnot, oneQ := (uRVec U).oneQ + 2,
          gates := (uRVec U).gates + 2, meas := 1, ambientWidth := dim } := by
  unfold measPhaseFnUncompute
  simp only [comRVec_useq, comRVec_meas, comRVec_embedU, comRVec_cskip,
    PhysLeafCounts.uRVec_H, PhysLeafCounts.uRVec_X]
  have huM : (uRVec U).meas = 0 := rfl
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RVec.add_t, RVec.add_s, RVec.add_h, RVec.add_x, RVec.add_idc,
      RVec.add_cnot, RVec.add_oneQ, RVec.add_gates, RVec.add_meas, RVec.add_ambientWidth,
      RVec.zero_t, RVec.zero_s, RVec.zero_h, RVec.zero_x, RVec.zero_idc,
      RVec.zero_cnot, RVec.zero_oneQ, RVec.zero_gates, RVec.zero_meas, huM]
  all_goals first | omega | exact Nat.max_self dim

/-- **★ The flag-clear channel is well-typed** provided the measured wire `q < dim` and the fixup
    unitary `U` is well-typed.  `measPhaseFnUncompute` unfolds to `H q ; meas q (U ; X q) cskip`:
    `H q`/`X q` well-typed from `q < dim`, the `meas` node needs `q < dim` + both branches, `U` is
    `hU`, and the false branch `cskip` is trivially well-typed. -/
theorem baseComWellTyped_measPhaseFnUncompute (dim : Nat) (U : BaseUCom dim) (q : Nat)
    (hq : q < dim) (hU : UCom.WellTyped dim U) :
    BaseComWellTyped (measPhaseFnUncompute dim U q) := by
  refine ⟨UCom.WellTyped.app1 hq, hq, ⟨hU, UCom.WellTyped.app1 hq⟩, trivial⟩

/-! ## §5. WT of the `flagComparePhaseU` comparator (marshal + CZ + reverse-marshal).

    `flagComparePhaseU = marshal ; CZ ; reverse-marshal`.  Both marshal legs are well-typed
    `Gate.toUCom` translations (the reverse leg via `reverse_wellTyped`), and the single `CZ` is
    well-typed from its two wires being in range and distinct.  This closes the flag comparator's
    well-typedness from the marshal's `Gate.WellTyped` and the `CZ` layout, so the flag-clear
    channel WT below is fully discharged (given the honest marshal/CZ layout hyps). -/

/-- **★ The flag comparator unitary is well-typed** provided the marshal is a well-typed gate and
    the `CZ`'s two wires (`ctrlWire` and the flag-scratch wire `S + 2*(W+1) + 1`) are in range and
    distinct.  The reverse marshal leg reuses `reverse_wellTyped`. -/
theorem uComWellTyped_flagComparePhaseU (dim W C ctrlWire : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat)
    (hmarshal : Gate.WellTyped dim (flagCompareMarshal W C srcPos tgtPos S))
    (hctrl : ctrlWire < dim) (hflag : S + 2 * (W + 1) + 1 < dim)
    (hne : ctrlWire ≠ S + 2 * (W + 1) + 1) :
    UCom.WellTyped dim (flagComparePhaseU dim W C ctrlWire srcPos tgtPos S) := by
  unfold flagComparePhaseU
  refine UCom.WellTyped.seq (Gate.WellTyped_toUCom dim _ hmarshal) ?_
  refine UCom.WellTyped.seq ?_ (Gate.WellTyped_toUCom dim _ (reverse_wellTyped _ dim hmarshal))
  -- CZ ctrlWire flag = H flag ; CNOT ctrlWire flag ; H flag
  exact UCom.WellTyped.seq (UCom.WellTyped.app1 hflag)
    (UCom.WellTyped.seq (UCom.WellTyped.app2 hctrl hflag hne) (UCom.WellTyped.app1 hflag))

/-! ## §6. ★ STRUCTURAL DECOMPOSITION of `mulNAdder` — into its 8 pieces.

    `mulNAdder dim w n N numWin S k = cGidneyModAddRegMeasuredPhysWithResiduals dim (n+1) N ctrl
    readWordClearPhys flagClearPhys`, whose `Com.useq` skeleton (read verbatim) is

      P1 ; ((P2 ; P3 ; P4) ; ((P5 ; P6 ; P7) ; P8))

    with the exact association `useq P1 (useq (useq (useq P2 P3) P4) (useq (useq (useq P5 P6) P7) P8))`
    where:
      P1 = ctrlMaskRead leaf,   P2 = forward gidneyAdderMeasuredPhys,   P3 = readWordClearPhys,
      P4 = result-CX leaf,      P5 = prepareMaskedP leaf,   P6 = reverse gidneyAdderMeasuredPhys,
      P7 = prepareMaskedP leaf (un-prepare),   P8 = flagClearPhys (= measPhaseFnUncompute channel).

    The decomposition is unconditional (`comRVec_useq`, `rfl`-transparent).  The two
    `gidneyAdderMeasuredPhys dim (n+2)` terms (P2, P6) are LEFT SYMBOLIC — the measured-core wall. -/

/-- **★ STRUCTURAL DECOMPOSITION (unconditional, native `comRVec`).**  `mulNAdder` opens into the
    sum of its 8 structural pieces, matching the exact `useq` association of
    `cGidneyModAddRegMeasuredPhysWithResiduals`.  The two `gidneyAdderMeasuredPhys dim (n+2)` terms
    (forward P2, reverse P6) are LEFT SYMBOLIC — the measured-adder core wall.  Pure `comRVec_useq`
    fold; NO well-typedness, NO `EGate.tcount`. -/
theorem comRVec_mulNAdder_decomp (dim w n N numWin S k : Nat) :
    comRVec (mulNAdder dim w n N numWin S k)
      = uRVec (Gate.toUCom dim (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 1 + 1)))
        + ((comRVec (gidneyAdderMeasuredPhys dim (n + 2))
            + comRVec (measANDWordClearPhys dim (cGcLocalCtrl w (n + 1) numWin)
                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) read_idx (n + 1 + 1))
            + uRVec (Gate.toUCom dim (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))))
          + ((uRVec (Gate.toUCom dim (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N))
              + comRVec (gidneyAdderMeasuredPhys dim (n + 2))
              + uRVec (Gate.toUCom dim (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)))
            + comRVec (measPhaseFnUncompute dim
                (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N) (cGcLocalCtrl w (n + 1) numWin)
                  (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
                (adder_n_qubits (n + 2))))) := by
  unfold mulNAdder cGidneyModAddRegMeasuredPhysWithResiduals
  simp only [comRVec_useq, comRVec_embedU]

/-- `prepareMaskedP` is a pure CX/I cascade (each bit is `if p.testBit k then CX … else I`), so it
    carries NO Toffoli.  Induction on the width. -/
theorem countToffoli_prepareMaskedP (flagIdx W p : Nat) :
    Resource.countToffoli (prepareMaskedP flagIdx W p) = 0 := by
  induction W with
  | zero => rfl
  | succ W ih =>
      show Resource.countToffoli (Gate.seq (prepareMaskedP flagIdx W p)
        (if p.testBit W then Gate.CX flagIdx (read_idx W) else Gate.I)) = 0
      rw [Resource.countToffoli_seq, ih]
      by_cases hpw : p.testBit W <;> simp [hpw, Resource.countToffoli]

/-! ### The comparator-marshal and controlled-mask Toffoli counts — CLOSED (correct UNITS).

    ‼ UNITS.  `Resource.countToffoli` counts CCX/Toffoli GATES (one CCX ↦ 1).  There is NO factor
    of 7 here — the 7 lives ONLY in the T-count (`Gate.tcount = 7 · countToffoli`).  The existing
    arithmetic lemmas are T-COUNTS (`tcount_cuccaro_addConstGate = 14·bits`,
    `tcount_regCompareXor = 14·bits`), so the corresponding `countToffoli = tcount / 7 = 2·bits`.
    The bridge `Gate.tcount g = 7 · Resource.countToffoli g` (from `countT_eq_tcount` +
    `countT_eq_seven_countToffoli`) turns `tcount = 14·bits` into `7·countToffoli = 14·bits`, hence
    `countToffoli = 2·bits` (by `omega`). -/

/-- **The generic tcount→countToffoli bridge.**  `Gate.tcount g = 7 · countToffoli g` for every
    reversible `Gate` (each CCX carries 7 T; every other generator is T-free). -/
theorem tcount_eq_seven_countToffoli (g : Gate) :
    Gate.tcount g = 7 * Resource.countToffoli g := by
  rw [← Resource.countT_eq_tcount]; exact Resource.countT_eq_seven_countToffoli g

/-- **`countToffoli` of the add-const marshal piece = `2·bits`** (‼ NOT `14·bits` — that's the
    T-count).  From `tcount_cuccaro_addConstGate = 14·bits` via the `/7` bridge. -/
theorem countToffoli_cuccaro_addConstGate (bits q_start c : Nat) :
    Resource.countToffoli (cuccaro_addConstGate bits q_start c) = 2 * bits := by
  have ht : Gate.tcount (cuccaro_addConstGate bits q_start c) = 14 * bits :=
    tcount_cuccaro_addConstGate bits q_start c
  rw [tcount_eq_seven_countToffoli] at ht
  omega

/-- **`countToffoli` of the register-register comparator = `2·bits`** (‼ NOT `14·bits`).  From
    `tcount_regCompareXor = 14·bits` (two MAJ-chain passes, `7·bits` each) via the `/7` bridge. -/
theorem countToffoli_regCompareXor (bits q_start flagPos : Nat) :
    Resource.countToffoli (FormalRV.Shor.WindowedCircuit.regCompareXor bits q_start flagPos)
      = 2 * bits := by
  have ht : Gate.tcount (FormalRV.Shor.WindowedCircuit.regCompareXor bits q_start flagPos)
      = 14 * bits := FormalRV.Shor.WindowedCircuit.tcount_regCompareXor bits q_start flagPos
  rw [tcount_eq_seven_countToffoli] at ht
  omega

/-- **`countToffoli` of the CX copy cascade = `0`** (`regCopy` is a pure CX/I cascade). -/
theorem countToffoli_regCopy (srcPos dstPos : Nat → Nat) (W : Nat) :
    Resource.countToffoli (FormalRV.Shor.FlagComparePhase.regCopy srcPos dstPos W) = 0 := by
  induction W with
  | zero => rfl
  | succ W ih =>
      show Resource.countToffoli (Gate.seq (FormalRV.Shor.FlagComparePhase.regCopy srcPos dstPos W)
        (Gate.CX (srcPos W) (dstPos W))) = 0
      rw [Resource.countToffoli_seq, ih]; rfl

/-- **★ THE COMPARATOR-MARSHAL TOFFOLI COUNT = `4·(W+1)`** (‼ a Toffoli/CCX count — NO factor of
    7).  The marshal `regCopy ; addConst(W+1) ; regCopy ; regCompareXor(W+1) ; X` carries Toffolis
    ONLY in the two `(W+1)`-width Cuccaro pieces (`addConst` and `compareXor`, `2·(W+1)` each); the
    two `regCopy` copy cascades and the trailing `X` are Toffoli-free.  So

        countToffoli(flagCompareMarshal W C srcPos tgtPos S) = 2·(W+1) + 2·(W+1) = 4·(W+1). -/
theorem countToffoli_flagCompareMarshal (W C : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat) :
    Resource.countToffoli (flagCompareMarshal W C srcPos tgtPos S) = 4 * (W + 1) := by
  unfold flagCompareMarshal
  simp only [Resource.countToffoli_seq, countToffoli_regCopy,
    countToffoli_cuccaro_addConstGate, countToffoli_regCompareXor]
  show 0 + 2 * (W + 1) + 0 + 2 * (W + 1) + Resource.countToffoli (Gate.X (S + 2 * (W + 1) + 1)) = _
  show 0 + 2 * (W + 1) + 0 + 2 * (W + 1) + 0 = 4 * (W + 1)
  ring

/-- **★ THE CONTROLLED-MASK TOFFOLI COUNT = `bits`** (‼ a Toffoli/CCX count — NO factor of 7).
    `ctrlMaskRead ctrl bits` is a cascade of `bits` `CCX` gates (one per source bit), each exactly
    one Toffoli, so `countToffoli(ctrlMaskRead ctrl bits) = bits`. -/
theorem countToffoli_ctrlMaskRead (ctrl : Nat) : ∀ bits : Nat,
    Resource.countToffoli (ctrlMaskRead ctrl bits) = bits
  | 0 => rfl
  | bits + 1 => by
      show Resource.countToffoli (Gate.seq (ctrlMaskRead ctrl bits)
        (Gate.CCX ctrl (srcA_idx ctrl bits) (read_idx bits))) = bits + 1
      rw [Resource.countToffoli_seq, countToffoli_ctrlMaskRead ctrl bits]; rfl

/-- `countX (ctrlMaskRead …) = 0` — the mask is a pure CCX cascade (only the base `Gate.I`, no X). -/
theorem countX_ctrlMaskRead (ctrl : Nat) : ∀ bits : Nat,
    Resource.countX (ctrlMaskRead ctrl bits) = 0
  | 0 => rfl
  | bits + 1 => by
      show Resource.countX (Gate.seq (ctrlMaskRead ctrl bits)
        (Gate.CCX ctrl (srcA_idx ctrl bits) (read_idx bits))) = 0
      rw [Resource.countX_seq, countX_ctrlMaskRead ctrl bits]; rfl

/-- `countCNOT (ctrlMaskRead …) = 0` — the mask carries no bare CX (all CCX). -/
theorem countCNOT_ctrlMaskRead (ctrl : Nat) : ∀ bits : Nat,
    Resource.countCNOT (ctrlMaskRead ctrl bits) = 0
  | 0 => rfl
  | bits + 1 => by
      show Resource.countCNOT (Gate.seq (ctrlMaskRead ctrl bits)
        (Gate.CCX ctrl (srcA_idx ctrl bits) (read_idx bits))) = 0
      rw [Resource.countCNOT_seq, countCNOT_ctrlMaskRead ctrl bits]; rfl

/-- `countI (ctrlMaskRead …) = 1` — the single base identity leaf survives every step. -/
theorem countI_ctrlMaskRead (ctrl : Nat) : ∀ bits : Nat,
    Resource.countI (ctrlMaskRead ctrl bits) = 1
  | 0 => rfl
  | bits + 1 => by
      show Resource.countI (Gate.seq (ctrlMaskRead ctrl bits)
        (Gate.CCX ctrl (srcA_idx ctrl bits) (read_idx bits))) = 1
      rw [Resource.countI_seq, countI_ctrlMaskRead ctrl bits]; rfl

/-- `countX (prepareMaskedP …) = 0` — every bit is `CX` or `I`, never `X`. -/
theorem countX_prepareMaskedP (flagIdx W p : Nat) :
    Resource.countX (prepareMaskedP flagIdx W p) = 0 := by
  induction W with
  | zero => rfl
  | succ W ih =>
      show Resource.countX (Gate.seq (prepareMaskedP flagIdx W p)
        (if p.testBit W then Gate.CX flagIdx (read_idx W) else Gate.I)) = 0
      rw [Resource.countX_seq, ih]
      by_cases hpw : p.testBit W <;> simp [hpw, Resource.countX]

/-- `countCNOT (prepareMaskedP …) + countI (prepareMaskedP …) = W + 1` — the base identity leaf
    contributes one `I`, and each of the `W` bits is exactly one `CX` (a CNOT) or one `I` (an
    identity), so the two leaf counts sum to `W + 1`.  The SPLIT between them is data-dependent
    (`popcount p` vs `W − popcount p`), so it is honestly left as this sum identity rather than
    faked into separate closed numbers. -/
theorem countCNOT_add_countI_prepareMaskedP (flagIdx W p : Nat) :
    Resource.countCNOT (prepareMaskedP flagIdx W p)
      + Resource.countI (prepareMaskedP flagIdx W p) = W + 1 := by
  induction W with
  | zero => rfl
  | succ W ih =>
      show Resource.countCNOT (Gate.seq (prepareMaskedP flagIdx W p)
          (if p.testBit W then Gate.CX flagIdx (read_idx W) else Gate.I))
        + Resource.countI (Gate.seq (prepareMaskedP flagIdx W p)
          (if p.testBit W then Gate.CX flagIdx (read_idx W) else Gate.I)) = W + 1 + 1
      rw [Resource.countCNOT_seq, Resource.countI_seq]
      by_cases hpw : p.testBit W <;> simp [hpw, Resource.countCNOT, Resource.countI] <;> omega

/-- **★ EXACT `countCNOT (prepareMaskedP …)` — data-dependent (`= bitCountBelow p W`).**  The masked
    prepare fires exactly ONE `CX` per set bit of the masked constant `p` (below `W`), so its CNOT
    count is EXACTLY `bitCountBelow p W`.  ‼ EXACT, DATA-DEPENDENT (NOT a single integer) — the count
    is the population count of `p`, honestly kept as a `bitCountBelow` expression. -/
theorem countCNOT_prepareMaskedP (flagIdx W p : Nat) :
    Resource.countCNOT (prepareMaskedP flagIdx W p) = bitCountBelow p W := by
  induction W with
  | zero => rfl
  | succ W ih =>
      show Resource.countCNOT (Gate.seq (prepareMaskedP flagIdx W p)
        (if p.testBit W then Gate.CX flagIdx (read_idx W) else Gate.I)) = _
      rw [Resource.countCNOT_seq, ih]
      by_cases hpw : p.testBit W <;> simp [hpw, Resource.countCNOT, bitCountBelow]

/-- **★ EXACT `countI (prepareMaskedP …)` — data-dependent (`= 1 + (W − bitCountBelow p W)`).**  The
    base identity leaf contributes one `I`, and each of the `W` bits contributes one `I` iff `p`'s
    bit there is CLEAR, i.e. `W − bitCountBelow p W` identity leaves.  ‼ EXACT, DATA-DEPENDENT (NOT a
    single integer). -/
theorem countI_prepareMaskedP (flagIdx W p : Nat) :
    Resource.countI (prepareMaskedP flagIdx W p) = 1 + (W - bitCountBelow p W) := by
  induction W with
  | zero => rfl
  | succ W ih =>
      show Resource.countI (Gate.seq (prepareMaskedP flagIdx W p)
        (if p.testBit W then Gate.CX flagIdx (read_idx W) else Gate.I)) = _
      rw [Resource.countI_seq, ih]
      have hle := bitCountBelow_le p W
      by_cases hpw : p.testBit W <;> simp [hpw, Resource.countI, bitCountBelow] <;> omega

/-- `gates (uRVec (toUCom (prepareMaskedP …))) = W + 1` — the total primitive gate count of the
    masked-prepare cascade is exactly `W + 1` (`15·0 + countX + (countI + countCNOT) = 0 + (W+1)`,
    the extra `+1` being the base identity leaf). -/
theorem gates_uRVec_prepareMaskedP (dim flagIdx W p : Nat) :
    (uRVec (Gate.toUCom dim (prepareMaskedP flagIdx W p))).gates = W + 1 := by
  rw [uRVec_toUCom_gates, countToffoli_prepareMaskedP, countX_prepareMaskedP]
  have := countCNOT_add_countI_prepareMaskedP flagIdx W p
  omega

/-- **★ `t` field of the structural decomposition.**  `mulNAdder`'s native T-count is

        (ctrlMaskRead).t  +  2 · (gidneyAdderMeasuredPhys dim (n+2)).t
          +  (flag-clear).t

    where the closed pieces contribute `.t = 7 · countToffoli(ctrlMaskRead)` (mask), `0` (readWord
    clear + prepareMaskedP CX cascades + result CX), and the flag-clear channel's
    `.t = 14 · countToffoli(marshal)` (the comparator, NOT zeroed).  The two
    `gidneyAdderMeasuredPhys` T-counts stay SYMBOLIC (`2 · (…).t`) — the measured-core wall. -/
theorem comRVec_mulNAdder_decomp_t (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).t
      = 7 * Resource.countToffoli (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 1 + 1))
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t
        + 14 * Resource.countToffoli
            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N) (srcA_idx (cGcLocalCtrl w (n + 1) numWin))
              target_idx S) := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_t]
  -- the closed leaves: mask via uRVec_toUCom, readClear via its closed vector, CX/prepareMaskedP,
  -- flag-clear via comRVec_measPhaseFnUncompute + uRVec_flagComparePhaseU
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU]
  -- prepareMaskedP is a pure CX/I cascade (0 Toffoli), result-CX is 0 Toffoli, readClear.t = 0
  simp only [countToffoli_prepareMaskedP, Resource.countToffoli]
  ring

/-! ## §6½. ★ ALL-FIELD structural decomposition of `mulNAdder`.

    Every `comRVec (mulNAdder …)` field reduces to a closed leaf overhead **plus** the SOLE
    measured-core term `2 · (comRVec (gidneyAdderMeasuredPhys dim (n+2))).F` (the forward + reverse
    adder occurrences P2/P6).  The comparator-marshal Toffoli count is substituted to its closed
    value `countToffoli(flagCompareMarshal (n+2) …) = 4·(n+3)` (‼ a Toffoli count — NO factor of 7),
    and the mask Toffoli count to `countToffoli(ctrlMaskRead … (n+2)) = n+2`.

    ‼ HONEST LEAF RESIDUALS.  Four fields (`x`, `idc`, `cnot`, `oneQ`, `gates`) additionally retain
    the marshal's / masked-prepare's **data-dependent** leaf counts `countX (marshal)`,
    `countCNOT (marshal)`, `countI (marshal)`, `countI (prepareMaskedP …)`, `countCNOT (prepareMaskedP
    …)`.  These are NOT the adder-core wall — they are honest LEAF gadget counts that depend on the
    bit pattern of the constants `C = 2^(n+2)−N` / `N` (the Cuccaro add-const prepare `X`s, the
    `targetComplement` `X`s, the MAJ-chain CNOTs, the masked-prepare `CX`/`I` split), and NO existing
    lemma closes them to an integer.  They are left as explicit leaf symbols rather than faked into a
    closed number.  The FULLY-closed fields (`s`, `t`, `h`, `meas`) carry ONLY `2·core.F`. -/

/-- **`s` field — FULLY closed.**  No Clifford-`S` anywhere in the leaves, so
    `(comRVec (mulNAdder …)).s = 2 · (comRVec (gidneyAdderMeasuredPhys dim (n+2))).s`. -/
theorem comRVec_mulNAdder_decomp_s (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).s
      = 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).s := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_s]
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU]
  ring

/-- **`meas` field — FULLY closed.**  Only the read-word clear (`W = n+2` measured-AND uncomputes)
    and the single flag-clear measurement contribute measurements; the two adder cores' meas counts
    stay symbolic.  `(comRVec (mulNAdder …)).meas = (n+3) + 2·(core).meas`. -/
theorem comRVec_mulNAdder_decomp_meas (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).meas
      = (n + 3) + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).meas := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_meas]
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU]
  dsimp only
  omega

/-- **`t` field — FULLY closed** (Toffoli counts substituted).  `mulNAdder`'s native T-count is
    `7·(n+2)` (mask) + `56·(n+3)` (comparator: `14·countToffoli(marshal) = 14·4·(n+3)`, NOT zeroed)
    + `2·(core).t` (the measured-adder wall). -/
theorem comRVec_mulNAdder_decomp_t_closed (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).t
      = 7 * (n + 2) + 56 * (n + 3)
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t := by
  rw [comRVec_mulNAdder_decomp_t, countToffoli_ctrlMaskRead, countToffoli_flagCompareMarshal]
  ring

/-- **`h` field — FULLY closed.**  Hadamards: mask `2·(n+2)`, read-word clear `3·(n+2)`, comparator
    `4·countToffoli(marshal)+3 = 16·(n+3)+3`; prepares/CX carry none.
    `= 5·(n+2) + 16·(n+3) + 3 + 2·(core).h`. -/
theorem comRVec_mulNAdder_decomp_h (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).h
      = 5 * (n + 2) + 16 * (n + 3) + 3
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).h := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_h]
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU,
      countToffoli_prepareMaskedP, countToffoli_ctrlMaskRead, countToffoli_flagCompareMarshal]
  simp only [Resource.countToffoli]
  ring

/-- **`x` field.**  `X` gates: read-word clear `n+2`, plus the comparator's flag-reset `X` giving
    `2·countX(marshal)+1` (the marshal's own `X` count is data-dependent — see the §6½ note).
    `= (n+2) + (2·countX(marshal) + 1) + 2·(core).x`. -/
theorem comRVec_mulNAdder_decomp_x (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).x
      = (n + 2) + (2 * Resource.countX
            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S) + 1)
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).x := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_x]
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU,
      countX_prepareMaskedP, countX_ctrlMaskRead]
  simp only [Resource.countX]
  ring

/-- **`idc` field.**  Base identities: the mask's base leaf (`1`), the read-word clear's base leaf
    (`1`), the two masked-prepare cascades (`2·countI(prepareMaskedP …)`), and the comparator's
    marshal/reverse-marshal identity leaves (`2·countI(marshal)`).  The two `countI(…)` are
    data-dependent leaf counts (§6½ note).
    `= 2 + 2·countI(prepareMaskedP …) + 2·countI(marshal) + 2·(core).idc`. -/
theorem comRVec_mulNAdder_decomp_idc (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).idc
      = 2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
        + 2 * Resource.countI
            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).idc := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_idc]
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU,
      countI_ctrlMaskRead]
  simp only [Resource.countI]
  ring

/-- **`cnot` field.**  CNOTs: mask `6·(n+2)` (physical, 6 per Toffoli), read-word clear `n+2`,
    result-CX `1`, the two masked-prepare cascades `2·countCNOT(prepareMaskedP …)`, and the
    comparator `12·countToffoli(marshal)+2·countCNOT(marshal)+1 = 48·(n+3)+2·countCNOT(marshal)+1`.
    `countCNOT(marshal)` and `countCNOT(prepareMaskedP …)` are data-dependent leaf counts (§6½ note).
    `= 6·(n+2) + (n+2) + 1 + 2·countCNOT(prepareMaskedP …) + (48·(n+3) + 2·countCNOT(marshal) + 1)
        + 2·(core).cnot`. -/
theorem comRVec_mulNAdder_decomp_cnot (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).cnot
      = 6 * (n + 2) + (n + 2) + 1
        + 2 * Resource.countCNOT (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
        + (48 * (n + 3) + 2 * Resource.countCNOT
              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S) + 1)
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).cnot := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_cnot]
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU,
      countToffoli_prepareMaskedP, countToffoli_ctrlMaskRead, countCNOT_ctrlMaskRead,
      countToffoli_flagCompareMarshal]
  simp only [Resource.countCNOT, Resource.countToffoli]
  ring

/-- **`oneQ` field.**  One-qubit gates: mask `9·(n+2)+1`, read-word clear `1+4·(n+2)`, the two
    masked-prepare cascades `2·countI(prepareMaskedP …)` (their oneQ = countI, since Toffoli/X are
    0), and the comparator `18·countToffoli(marshal)+2·countX(marshal)+2·countI(marshal)+4
    = 72·(n+3)+2·countX(marshal)+2·countI(marshal)+4`.  The marshal/prepare leaf `countX`/`countI`
    are data-dependent (§6½ note).
    `= (9·(n+2)+1) + (1+4·(n+2)) + 2·countI(prepareMaskedP …)
        + (72·(n+3) + 2·countX(marshal) + 2·countI(marshal) + 4) + 2·(core).oneQ`. -/
theorem comRVec_mulNAdder_decomp_oneQ (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).oneQ
      = (9 * (n + 2) + 1) + (1 + 4 * (n + 2))
        + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
        + (72 * (n + 3)
            + 2 * Resource.countX
                (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                  (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
            + 2 * Resource.countI
                (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                  (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S) + 4)
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).oneQ := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_oneQ]
  rw [uRVec_toUCom, uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU,
      countToffoli_prepareMaskedP, countX_prepareMaskedP,
      countToffoli_ctrlMaskRead, countX_ctrlMaskRead, countI_ctrlMaskRead,
      countToffoli_flagCompareMarshal]
  simp only [Resource.countToffoli, Resource.countX, Resource.countI]
  ring

/-- **`gates` field.**  Total primitive gates: mask `15·(n+2)+1`, read-word clear `1+5·(n+2)`,
    result-CX `1`, the two masked-prepare cascades `2·(n+3)` (each `gates = W+1 = n+3`, fully
    closed by `gates_uRVec_prepareMaskedP`), and the comparator
    `30·countToffoli(marshal)+2·countX(marshal)+2·countI(marshal)+2·countCNOT(marshal)+5
    = 120·(n+3)+2·countX(marshal)+2·countI(marshal)+2·countCNOT(marshal)+5`.  The marshal leaf
    `countX`/`countI`/`countCNOT` are data-dependent (§6½ note).
    `= (15·(n+2)+1) + (1+5·(n+2)) + 1 + 2·(n+3)
        + (120·(n+3) + 2·countX(marshal) + 2·countI(marshal) + 2·countCNOT(marshal) + 5)
        + 2·(core).gates`. -/
theorem comRVec_mulNAdder_decomp_gates (dim w n N numWin S k : Nat) :
    (comRVec (mulNAdder dim w n N numWin S k)).gates
      = (15 * (n + 2) + 1) + (1 + 5 * (n + 2)) + 1 + 2 * (n + 3)
        + (120 * (n + 3)
            + 2 * Resource.countX
                (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                  (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
            + 2 * Resource.countI
                (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                  (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
            + 2 * Resource.countCNOT
                (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                  (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S) + 5)
        + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).gates := by
  rw [comRVec_mulNAdder_decomp]
  simp only [RVec.add_gates]
  rw [gates_uRVec_prepareMaskedP,
      uRVec_toUCom, uRVec_toUCom,
      comRVec_measANDWordClearPhys, comRVec_measPhaseFnUncompute, uRVec_flagComparePhaseU,
      countToffoli_ctrlMaskRead, countX_ctrlMaskRead, countI_ctrlMaskRead, countCNOT_ctrlMaskRead,
      countToffoli_flagCompareMarshal]
  simp only [Resource.countToffoli, Resource.countX, Resource.countI, Resource.countCNOT]
  ring

/-! ## §7. ★ WT REDUCTION of `mulNAdder` — reduces to the measured-core WT + closed pieces.

    The 8-`useq` well-typedness of `mulNAdder` reduces to the measured-adder core's `BaseComWellTyped`
    (piece P2/P6, TAKEN AS the honest residual hypothesis `hcore` — the measured-adder wall) plus the
    closed pieces' WT: the mask/CX/prepareMaskedP leaves via `Gate.WellTyped_toUCom`, the read-word
    clear via §2, and the flag-clear channel via §4/§5. -/

/-- **★ WT REDUCTION.**  `mulNAdder` is well-typed provided:
      • `hcore`     — the measured Gidney adder core `gidneyAdderMeasuredPhys dim (n+2)` is well-typed
                      (the SOLE measured-adder-wall residual, honestly stated);
      • `hmask`     — the controlled-mask gate `ctrlMaskRead` is well-typed;
      • `hclear`    — the read-word clear `measANDWordClearPhys` is well-typed (closed by §2 under
                      its layout hyps, but stated as a hypothesis here to keep the decomposition
                      layout-agnostic);
      • `hcx`       — the result-CX gate is well-typed;
      • `hprep`     — the masked-prepare gate is well-typed;
      • `hflag`     — the flag-clear channel `measPhaseFnUncompute (flagComparePhaseU …)` is
                      well-typed (closed by §4/§5 under the comparator layout hyps).
    Matches the exact `useq (useq (useq (useq (useq (useq (useq P1 P2) P3) P4) P5) P6) P7) P8`
    ... i.e. `useq P1 (useq ((P2;P3);P4) (((P5;P6);P7);P8))` association. -/
theorem baseComWellTyped_mulNAdder_of_core (dim w n N numWin S k : Nat)
    (hmask : Gate.WellTyped dim (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 1 + 1)))
    (hcore : BaseComWellTyped (gidneyAdderMeasuredPhys dim (n + 2)))
    (hclear : BaseComWellTyped (measANDWordClearPhys dim (cGcLocalCtrl w (n + 1) numWin)
        (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) read_idx (n + 1 + 1)))
    (hcx : Gate.WellTyped dim (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2))))
    (hprep : Gate.WellTyped dim (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N))
    (hflag : BaseComWellTyped (measPhaseFnUncompute dim
        (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N) (cGcLocalCtrl w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
        (adder_n_qubits (n + 2)))) :
    BaseComWellTyped (mulNAdder dim w n N numWin S k) := by
  unfold mulNAdder cGidneyModAddRegMeasuredPhysWithResiduals
  refine ⟨Gate.WellTyped_toUCom dim _ hmask, ?_⟩
  refine ⟨⟨⟨hcore, hclear⟩, Gate.WellTyped_toUCom dim _ hcx⟩, ?_⟩
  exact ⟨⟨⟨Gate.WellTyped_toUCom dim _ hprep, hcore⟩,
    Gate.WellTyped_toUCom dim _ hprep⟩, hflag⟩

/-! ## §7½. ★ WT REDUCTION of `mulNAdder` DOWN TO THE SINGLE MEASURED CORE `gidneyAdderMeasuredPhys`.

    `baseComWellTyped_mulNAdder_of_core` (§7) still carried FIVE Clifford/const-gadget WT hypotheses
    (`hmask`/`hclear`/`hcx`/`hprep`/`hflag`).  All five are STRUCTURAL layout facts — every piece is a
    Clifford or constant gadget whose `Gate.WellTyped`/`BaseComWellTyped` follows mechanically from the
    step-layout wire bounds.  Here we DISCHARGE all five from the concrete Cain/Xu step layout
    (control = `cGcLocalCtrl w (n+1) numWin`, comparator scratch base `S`), leaving `hcore` (the
    measured Gidney adder core `gidneyAdderMeasuredPhys dim (n+2)` — the SOLE measured wall) as the
    ONLY measured-gadget hypothesis, plus PURE dimension/index bounds.

    The wire bounds mirror `cGcStepPhys_outer_with_two_residuals`'s own layout discharge verbatim
    (`GidneyModAddRegPhys.lean:773-778`): `hctrl_ge`/`hctrl_lt`/`hsrc_lt` all follow from
    `hdim : gcCtrl w (n+1) numWin + n + 4 ≤ dim`; the comparator scratch band `[S, S+2·(n+3)+2)`
    lies above the adder block, so both the source register (`srcA_idx (cGcLocalCtrl …)`, above the
    adder) and the target register (`target_idx`, inside the adder) sit strictly BELOW `S` — the
    `hsrc_out`/`htgt_out` disjointness are the left disjunct, from `hSsrc`/`hStgt`. -/

/-- **★ WT REDUCTION TO THE MEASURED CORE.**  `mulNAdder` is well-typed provided ONLY the measured
    Gidney adder core `gidneyAdderMeasuredPhys dim (n+2)` is well-typed (`hcore` — the SOLE
    measured-gadget hypothesis, the measured-adder wall), plus the PURE dimension/index bounds of the
    concrete step layout:
      • `hdim0`  — `0 < dim`;
      • `hdim`   — `gcCtrl w (n+1) numWin + n + 4 ≤ dim` (EXACTLY the coherence theorem's premise —
                   discharges the mask/read-clear/CX/prepare wire bounds and `ctrlWire < dim`);
      • `hSdim`  — `S + 2·(n+3) + 2 ≤ dim` (the comparator scratch band fits under `dim`);
      • `hSsrc`  — `cGcLocalCtrl w (n+1) numWin + 1 + (n+2) ≤ S` (the source register sits below the
                   scratch band `S`, giving `srcA_idx` disjointness + `ctrlWire ≠ flag-scratch`);
      • `hStgt`  — `adder_n_qubits (n+2) ≤ S` (the target register sits below the scratch band `S`).
    The mask/read-clear/result-CX/masked-prepare/flag-comparator pieces are each discharged from
    these bounds via the existing layout WT lemmas (`ctrlMaskRead_wellTyped_of`,
    `baseComWellTyped_measANDWordClearPhys`, `prepareMaskedP_wellTyped_of`,
    `baseComWellTyped_measPhaseFnUncompute` + `uComWellTyped_flagComparePhaseU` +
    `flagCompareMarshal_wellTyped`).  `hcore` is the honest bottom. -/
theorem baseComWellTyped_mulNAdder_of_gidneyCore (dim w n N numWin S k : Nat)
    (hcore : BaseComWellTyped (gidneyAdderMeasuredPhys dim (n + 2)))
    (hdim0 : 0 < dim)
    (hdim : FormalRV.Shor.GidneyCheapModMul.gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hSdim : S + 2 * (n + 3) + 2 ≤ dim)
    (hSsrc : cGcLocalCtrl w (n + 1) numWin + 1 + (n + 2) ≤ S)
    (hStgt : adder_n_qubits (n + 2) ≤ S) :
    BaseComWellTyped (mulNAdder dim w n N numWin S k) := by
  -- layout bounds for the modular-adder skeleton (mirror cGcStepPhys_outer_with_two_residuals)
  have hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ cGcLocalCtrl w (n + 1) numWin := by
    simp only [cGcLocalCtrl, FormalRV.Shor.GidneyCheapModMul.gcCtrl,
      FormalRV.Shor.GidneyCheapModMul.gcYBase, adder_n_qubits]; omega
  have hctrl_lt : cGcLocalCtrl w (n + 1) numWin < dim := by
    simp only [cGcLocalCtrl]; omega
  have hsrc_lt : ∀ i, i < n + 2 → srcA_idx (cGcLocalCtrl w (n + 1) numWin) i < dim := by
    intro i hi; simp only [srcA_idx, cGcLocalCtrl]; omega
  -- hdim with the concrete gcCtrl/gcYBase layout unfolded (for the omega-ready wire bounds below;
  -- `numWin * w` stays an opaque atom for omega)
  simp only [FormalRV.Shor.GidneyCheapModMul.gcCtrl,
    FormalRV.Shor.GidneyCheapModMul.gcYBase, adder_n_qubits] at hdim
  -- the flag ancilla (adder_n_qubits (n+2)) is below dim
  have hflag_lt : adder_n_qubits (n + 2) < dim := by
    simp only [adder_n_qubits]; omega
  refine baseComWellTyped_mulNAdder_of_core dim w n N numWin S k ?_ hcore ?_ ?_ ?_ ?_
  · -- hmask : ctrlMaskRead well-typed
    exact FormalRV.Shor.GidneyModAddRegPhys.ctrlMaskRead_wellTyped_of dim
      (cGcLocalCtrl w (n + 1) numWin) n hctrl_ge hctrl_lt hsrc_lt (n + 1 + 1) le_rfl
  · -- hclear : read-word clear well-typed
    refine baseComWellTyped_measANDWordClearPhys dim (cGcLocalCtrl w (n + 1) numWin)
      (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) read_idx (n + 1 + 1) hdim0 hctrl_lt
      (fun i hi => hsrc_lt i (by omega)) ?_ ?_
    · -- read_idx i < dim
      intro i hi; simp only [read_idx]; omega
    · -- ctrl ≠ srcA_idx ctrl i  (the source word sits strictly ABOVE the control by `1 + i`)
      intro i hi; simp only [srcA_idx]; omega
  · -- hcx : result-CX well-typed
    simp only [Gate.WellTyped, target_idx, adder_n_qubits]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · -- hprep : masked-prepare well-typed
    exact FormalRV.Shor.GidneyModAddRegPhys.prepareMaskedP_wellTyped_of dim n N
      hflag_lt (n + 2) le_rfl
  · -- hflag : flag-clear channel well-typed (measPhaseFnUncompute over the comparator)
    refine baseComWellTyped_measPhaseFnUncompute dim _ (adder_n_qubits (n + 2)) hflag_lt ?_
    -- comparator unitary well-typed: marshal WT + ctrlWire/flag bounds + distinctness
    refine uComWellTyped_flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N)
      (cGcLocalCtrl w (n + 1) numWin) (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S
      ?_ hctrl_lt (by omega) (by simp only [cGcLocalCtrl] at hSsrc ⊢; omega)
    -- marshal well-typed (W = n+2, so W+1 = n+3)
    refine FormalRV.Shor.FlagComparePhase.flagCompareMarshal_wellTyped (n + 2) (2 ^ (n + 2) - N)
      (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S dim
      (by omega)
      (fun i hi => hsrc_lt i hi)                                          -- srcPos i < dim
      ?_ ?_ ?_
    · -- tgtPos i = target_idx i < dim  (below the adder block, below dim)
      intro i hi; simp only [target_idx]; omega
    · -- srcPos i outside the scratch band [S, S+2·(n+3)+2): left disjunct srcA_idx … < S
      intro i hi; left; simp only [srcA_idx]; omega
    · -- tgtPos i outside the scratch band: left disjunct target_idx i < S
      intro i hi; left; simp only [target_idx, adder_n_qubits] at hStgt ⊢; omega

/-! ## §6‴. ★ THE COMPARATOR-MARSHAL LEAF `countX` / `countCNOT` / `countI` — CLOSED (exact).

    The marshal `flagCompareMarshal W C srcPos tgtPos S =
      regCopy T→u ; cuccaro_addConstGate (W+1) S C ; regCopy A→t ; regCompareXor (W+1) S flag ; X flag`
    (see `FlagComparePhase.flagCompareMarshal`).  Its `countX` / `countI` are genuinely
    POPULATION-COUNT-dependent on the add-constant `C` (via the two `cuccaro_prepareConstRead`
    passes inside `cuccaro_addConstGate`, each writing one `X` per set bit of `C`); its `countCNOT`
    is a single CLOSED integer.  We build each up structurally from the atomic Cuccaro gadgets.

    ‼ HONEST LABELS (each lemma below):
      • `countCNOT (flagCompareMarshal W C …) = 10·W + 9`               — SINGLE CLOSED INTEGER.
      • `countX   (flagCompareMarshal W C …) = 2·bitCountBelow C (W+1) + 2·(W+1) + 1`
                                                        — EXACT, DATA-DEPENDENT (popcount of C).
      • `countI   (flagCompareMarshal W C …) = 10 + 2·((W+1) − bitCountBelow C (W+1))`
                                                        — EXACT, DATA-DEPENDENT (popcount of C). -/

open FormalRV.Shor.WindowedCircuit (targetComplement regCompareXor)

/-! ### The forward/inverse MAJ/UMA chains — `countCNOT = 2·n`, `countX = 0`, `countI = 1`. -/

theorem countCNOT_cuccaro_maj_chain : ∀ (n q : Nat),
    Resource.countCNOT (cuccaro_maj_chain n q) = 2 * n
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countCNOT (Gate.seq (cuccaro_MAJ q (q+1) (q+2)) (cuccaro_maj_chain n (q+2))) = _
      rw [Resource.countCNOT_seq, countCNOT_cuccaro_maj_chain n (q+2)]
      show 2 + 2 * n = 2 * (n + 1); omega

theorem countX_cuccaro_maj_chain : ∀ (n q : Nat),
    Resource.countX (cuccaro_maj_chain n q) = 0
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countX (Gate.seq (cuccaro_MAJ q (q+1) (q+2)) (cuccaro_maj_chain n (q+2))) = _
      rw [Resource.countX_seq, countX_cuccaro_maj_chain n (q+2)]; rfl

theorem countI_cuccaro_maj_chain : ∀ (n q : Nat),
    Resource.countI (cuccaro_maj_chain n q) = 1
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countI (Gate.seq (cuccaro_MAJ q (q+1) (q+2)) (cuccaro_maj_chain n (q+2))) = _
      rw [Resource.countI_seq, countI_cuccaro_maj_chain n (q+2)]; rfl

theorem countCNOT_cuccaro_uma_chain_reverse : ∀ (n q : Nat),
    Resource.countCNOT (cuccaro_uma_chain_reverse n q) = 2 * n
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countCNOT (Gate.seq (cuccaro_uma_chain_reverse n (q+2))
        (cuccaro_UMA q (q+1) (q+2))) = _
      rw [Resource.countCNOT_seq, countCNOT_cuccaro_uma_chain_reverse n (q+2)]
      show 2 * n + 2 = 2 * (n + 1); omega

theorem countX_cuccaro_uma_chain_reverse : ∀ (n q : Nat),
    Resource.countX (cuccaro_uma_chain_reverse n q) = 0
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countX (Gate.seq (cuccaro_uma_chain_reverse n (q+2))
        (cuccaro_UMA q (q+1) (q+2))) = _
      rw [Resource.countX_seq, countX_cuccaro_uma_chain_reverse n (q+2)]; rfl

theorem countI_cuccaro_uma_chain_reverse : ∀ (n q : Nat),
    Resource.countI (cuccaro_uma_chain_reverse n q) = 1
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countI (Gate.seq (cuccaro_uma_chain_reverse n (q+2))
        (cuccaro_UMA q (q+1) (q+2))) = _
      rw [Resource.countI_seq, countI_cuccaro_uma_chain_reverse n (q+2)]; rfl

theorem countCNOT_cuccaro_maj_chain_inv : ∀ (n q : Nat),
    Resource.countCNOT (cuccaro_maj_chain_inv n q) = 2 * n
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countCNOT (Gate.seq (cuccaro_maj_chain_inv n (q+2))
        (cuccaro_MAJ_inv q (q+1) (q+2))) = _
      rw [Resource.countCNOT_seq, countCNOT_cuccaro_maj_chain_inv n (q+2)]
      show 2 * n + 2 = 2 * (n + 1); omega

theorem countX_cuccaro_maj_chain_inv : ∀ (n q : Nat),
    Resource.countX (cuccaro_maj_chain_inv n q) = 0
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countX (Gate.seq (cuccaro_maj_chain_inv n (q+2))
        (cuccaro_MAJ_inv q (q+1) (q+2))) = _
      rw [Resource.countX_seq, countX_cuccaro_maj_chain_inv n (q+2)]; rfl

theorem countI_cuccaro_maj_chain_inv : ∀ (n q : Nat),
    Resource.countI (cuccaro_maj_chain_inv n q) = 1
  | 0, _ => rfl
  | n + 1, q => by
      show Resource.countI (Gate.seq (cuccaro_maj_chain_inv n (q+2))
        (cuccaro_MAJ_inv q (q+1) (q+2))) = _
      rw [Resource.countI_seq, countI_cuccaro_maj_chain_inv n (q+2)]; rfl

/-! ### The full Cuccaro adder — `countCNOT = 4·n`, `countX = 0`, `countI = 2`. -/

theorem countCNOT_cuccaro_n_bit_adder_full (n q : Nat) :
    Resource.countCNOT (cuccaro_n_bit_adder_full n q) = 4 * n := by
  show Resource.countCNOT (Gate.seq (cuccaro_maj_chain n q) (cuccaro_uma_chain_reverse n q)) = _
  rw [Resource.countCNOT_seq, countCNOT_cuccaro_maj_chain, countCNOT_cuccaro_uma_chain_reverse]; omega

theorem countX_cuccaro_n_bit_adder_full (n q : Nat) :
    Resource.countX (cuccaro_n_bit_adder_full n q) = 0 := by
  show Resource.countX (Gate.seq (cuccaro_maj_chain n q) (cuccaro_uma_chain_reverse n q)) = _
  rw [Resource.countX_seq, countX_cuccaro_maj_chain, countX_cuccaro_uma_chain_reverse]

theorem countI_cuccaro_n_bit_adder_full (n q : Nat) :
    Resource.countI (cuccaro_n_bit_adder_full n q) = 2 := by
  show Resource.countI (Gate.seq (cuccaro_maj_chain n q) (cuccaro_uma_chain_reverse n q)) = _
  rw [Resource.countI_seq, countI_cuccaro_maj_chain, countI_cuccaro_uma_chain_reverse]

/-! ### `cuccaro_prepareConstRead` — the `X`-per-set-bit constant loader (popcount-dependent). -/

theorem countX_cuccaro_prepareConstRead (q c : Nat) : ∀ bits : Nat,
    Resource.countX (cuccaro_prepareConstRead bits q c) = bitCountBelow c bits
  | 0 => rfl
  | b + 1 => by
      show Resource.countX (Gate.seq (cuccaro_prepareConstRead b q c)
        (cond (c.testBit b) (Gate.X (q + 2 * b + 2)) Gate.I)) = _
      rw [Resource.countX_seq, countX_cuccaro_prepareConstRead q c b]
      by_cases hb : c.testBit b <;> simp [cond, hb, Resource.countX, bitCountBelow]

theorem countCNOT_cuccaro_prepareConstRead (q c : Nat) : ∀ bits : Nat,
    Resource.countCNOT (cuccaro_prepareConstRead bits q c) = 0
  | 0 => rfl
  | b + 1 => by
      show Resource.countCNOT (Gate.seq (cuccaro_prepareConstRead b q c)
        (cond (c.testBit b) (Gate.X (q + 2 * b + 2)) Gate.I)) = _
      rw [Resource.countCNOT_seq, countCNOT_cuccaro_prepareConstRead q c b]
      by_cases hb : c.testBit b <;> simp [cond, hb, Resource.countCNOT]

theorem countI_cuccaro_prepareConstRead (q c : Nat) : ∀ bits : Nat,
    Resource.countI (cuccaro_prepareConstRead bits q c) = 1 + (bits - bitCountBelow c bits)
  | 0 => rfl
  | b + 1 => by
      show Resource.countI (Gate.seq (cuccaro_prepareConstRead b q c)
        (cond (c.testBit b) (Gate.X (q + 2 * b + 2)) Gate.I)) = _
      rw [Resource.countI_seq, countI_cuccaro_prepareConstRead q c b]
      have hle := bitCountBelow_le c b
      by_cases hb : c.testBit b <;> simp [cond, hb, bitCountBelow] <;> omega

/-! ### `cuccaro_addConstGate` — `countX = 2·popcount`, `countCNOT = 4·bits`, `countI` popcount. -/

/-- **`countX (cuccaro_addConstGate bits q C) = 2·bitCountBelow C bits`** — the two
    `cuccaro_prepareConstRead` passes each write one `X` per set bit of `C`.  EXACT, DATA-DEPENDENT. -/
theorem countX_cuccaro_addConstGate (bits q c : Nat) :
    Resource.countX (cuccaro_addConstGate bits q c) = 2 * bitCountBelow c bits := by
  show Resource.countX (Gate.seq (cuccaro_prepareConstRead bits q c)
    (Gate.seq (cuccaro_n_bit_adder_full bits q) (cuccaro_prepareConstRead bits q c))) = _
  simp only [Resource.countX_seq, countX_cuccaro_prepareConstRead, countX_cuccaro_n_bit_adder_full]
  omega

/-- **`countCNOT (cuccaro_addConstGate bits q C) = 4·bits`** — SINGLE CLOSED INTEGER (the adder's
    `4·bits` CNOTs; both prepare passes are pure `X`/`I`). -/
theorem countCNOT_cuccaro_addConstGate (bits q c : Nat) :
    Resource.countCNOT (cuccaro_addConstGate bits q c) = 4 * bits := by
  show Resource.countCNOT (Gate.seq (cuccaro_prepareConstRead bits q c)
    (Gate.seq (cuccaro_n_bit_adder_full bits q) (cuccaro_prepareConstRead bits q c))) = _
  simp only [Resource.countCNOT_seq, countCNOT_cuccaro_prepareConstRead,
    countCNOT_cuccaro_n_bit_adder_full]
  omega

/-- **`countI (cuccaro_addConstGate bits q C) = 4 + 2·(bits − bitCountBelow C bits)`** — the adder's
    two identity leaves + the two prepare passes' `bits − popcount` identity leaves each.  EXACT,
    DATA-DEPENDENT. -/
theorem countI_cuccaro_addConstGate (bits q c : Nat) :
    Resource.countI (cuccaro_addConstGate bits q c) = 4 + 2 * (bits - bitCountBelow c bits) := by
  show Resource.countI (Gate.seq (cuccaro_prepareConstRead bits q c)
    (Gate.seq (cuccaro_n_bit_adder_full bits q) (cuccaro_prepareConstRead bits q c))) = _
  simp only [Resource.countI_seq, countI_cuccaro_prepareConstRead, countI_cuccaro_n_bit_adder_full]
  omega

/-! ### `regCopy` — `countCNOT = W`, `countX = 0`, `countI = 1`. -/

theorem countCNOT_regCopy (s d : Nat → Nat) : ∀ W : Nat,
    Resource.countCNOT (FormalRV.Shor.FlagComparePhase.regCopy s d W) = W
  | 0 => rfl
  | W + 1 => by
      show Resource.countCNOT (Gate.seq (FormalRV.Shor.FlagComparePhase.regCopy s d W)
        (Gate.CX (s W) (d W))) = _
      rw [Resource.countCNOT_seq, countCNOT_regCopy s d W]; rfl

theorem countX_regCopy (s d : Nat → Nat) : ∀ W : Nat,
    Resource.countX (FormalRV.Shor.FlagComparePhase.regCopy s d W) = 0
  | 0 => rfl
  | W + 1 => by
      show Resource.countX (Gate.seq (FormalRV.Shor.FlagComparePhase.regCopy s d W)
        (Gate.CX (s W) (d W))) = _
      rw [Resource.countX_seq, countX_regCopy s d W]; rfl

theorem countI_regCopy (s d : Nat → Nat) : ∀ W : Nat,
    Resource.countI (FormalRV.Shor.FlagComparePhase.regCopy s d W) = 1
  | 0 => rfl
  | W + 1 => by
      show Resource.countI (Gate.seq (FormalRV.Shor.FlagComparePhase.regCopy s d W)
        (Gate.CX (s W) (d W))) = _
      rw [Resource.countI_seq, countI_regCopy s d W]; rfl

/-! ### `targetComplement` — `countX = bits`, `countCNOT = 0`, `countI = 1`. -/

theorem countX_targetComplement (q : Nat) : ∀ bits : Nat,
    Resource.countX (targetComplement bits q) = bits
  | 0 => rfl
  | b + 1 => by
      show Resource.countX (Gate.seq (targetComplement b q) (Gate.X (q + 2 * b + 1))) = _
      rw [Resource.countX_seq, countX_targetComplement q b]; rfl

theorem countCNOT_targetComplement (q : Nat) : ∀ bits : Nat,
    Resource.countCNOT (targetComplement bits q) = 0
  | 0 => rfl
  | b + 1 => by
      show Resource.countCNOT (Gate.seq (targetComplement b q) (Gate.X (q + 2 * b + 1))) = _
      rw [Resource.countCNOT_seq, countCNOT_targetComplement q b]; rfl

theorem countI_targetComplement (q : Nat) : ∀ bits : Nat,
    Resource.countI (targetComplement bits q) = 1
  | 0 => rfl
  | b + 1 => by
      show Resource.countI (Gate.seq (targetComplement b q) (Gate.X (q + 2 * b + 1))) = _
      rw [Resource.countI_seq, countI_targetComplement q b]; rfl

/-! ### `regCompareXor` — `countX = 2·bits`, `countCNOT = 4·bits + 1`, `countI = 4` (all CLOSED). -/

/-- **`countX (regCompareXor bits q flag) = 2·bits`** — the two `targetComplement` passes (`bits`
    each); the MAJ/CX/MAJ⁻¹ core is `X`-free.  SINGLE CLOSED INTEGER. -/
theorem countX_regCompareXor (bits q flag : Nat) :
    Resource.countX (regCompareXor bits q flag) = 2 * bits := by
  show Resource.countX (Gate.seq (targetComplement bits q) (Gate.seq (cuccaro_maj_chain bits q)
    (Gate.seq (Gate.CX (q + 2 * bits) flag) (Gate.seq (cuccaro_maj_chain_inv bits q)
      (targetComplement bits q))))) = _
  simp only [Resource.countX_seq, countX_targetComplement, countX_cuccaro_maj_chain,
    countX_cuccaro_maj_chain_inv, Resource.countX]
  omega

/-- **`countCNOT (regCompareXor bits q flag) = 4·bits + 1`** — the forward + inverse MAJ chains
    (`2·bits` each) + the single flag `CX`.  SINGLE CLOSED INTEGER. -/
theorem countCNOT_regCompareXor (bits q flag : Nat) :
    Resource.countCNOT (regCompareXor bits q flag) = 4 * bits + 1 := by
  show Resource.countCNOT (Gate.seq (targetComplement bits q) (Gate.seq (cuccaro_maj_chain bits q)
    (Gate.seq (Gate.CX (q + 2 * bits) flag) (Gate.seq (cuccaro_maj_chain_inv bits q)
      (targetComplement bits q))))) = _
  simp only [Resource.countCNOT_seq, countCNOT_targetComplement, countCNOT_cuccaro_maj_chain,
    countCNOT_cuccaro_maj_chain_inv, Resource.countCNOT]
  omega

/-- **`countI (regCompareXor bits q flag) = 4`** — the two `targetComplement` bases + the forward and
    inverse MAJ chain bases (one `I` each); the flag `CX` is not an identity.  SINGLE CLOSED INTEGER. -/
theorem countI_regCompareXor (bits q flag : Nat) :
    Resource.countI (regCompareXor bits q flag) = 4 := by
  show Resource.countI (Gate.seq (targetComplement bits q) (Gate.seq (cuccaro_maj_chain bits q)
    (Gate.seq (Gate.CX (q + 2 * bits) flag) (Gate.seq (cuccaro_maj_chain_inv bits q)
      (targetComplement bits q))))) = _
  simp only [Resource.countI_seq, countI_targetComplement, countI_cuccaro_maj_chain,
    countI_cuccaro_maj_chain_inv, Resource.countI]

/-! ### ★ THE MARSHAL LEAF COUNTS (assembled). -/

/-- **★ `countCNOT (flagCompareMarshal W C srcPos tgtPos S) = 10·W + 9` — SINGLE CLOSED INTEGER.**
    `= W (regCopy T) + 4·(W+1) (addConst) + W (regCopy A) + (4·(W+1)+1) (regCompareXor) + 0 (X flag)`. -/
theorem countCNOT_flagCompareMarshal (W C : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat) :
    Resource.countCNOT (flagCompareMarshal W C srcPos tgtPos S) = 10 * W + 9 := by
  show Resource.countCNOT (Gate.seq (Gate.seq (Gate.seq (Gate.seq
      (FormalRV.Shor.FlagComparePhase.regCopy tgtPos (fun i => S + 2 * i + 1) W)
        (cuccaro_addConstGate (W + 1) S C))
      (FormalRV.Shor.FlagComparePhase.regCopy srcPos (fun i => S + 2 * i + 2) W))
      (regCompareXor (W + 1) S (S + 2 * (W + 1) + 1)))
      (Gate.X (S + 2 * (W + 1) + 1))) = _
  simp only [Resource.countCNOT_seq, countCNOT_regCopy, countCNOT_cuccaro_addConstGate,
    countCNOT_regCompareXor, Resource.countCNOT]
  omega

/-- **★ `countX (flagCompareMarshal W C srcPos tgtPos S) = 2·bitCountBelow C (W+1) + 2·(W+1) + 1`.**
    ‼ EXACT, DATA-DEPENDENT (NOT a single integer): the `2·bitCountBelow C (W+1)` term is the two
    `cuccaro_prepareConstRead` passes' population count of the add-constant `C`; the `2·(W+1)` is the
    two `targetComplement` passes inside `regCompareXor`; the `+1` is the final `X flag`. -/
theorem countX_flagCompareMarshal (W C : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat) :
    Resource.countX (flagCompareMarshal W C srcPos tgtPos S)
      = 2 * bitCountBelow C (W + 1) + 2 * (W + 1) + 1 := by
  show Resource.countX (Gate.seq (Gate.seq (Gate.seq (Gate.seq
      (FormalRV.Shor.FlagComparePhase.regCopy tgtPos (fun i => S + 2 * i + 1) W)
        (cuccaro_addConstGate (W + 1) S C))
      (FormalRV.Shor.FlagComparePhase.regCopy srcPos (fun i => S + 2 * i + 2) W))
      (regCompareXor (W + 1) S (S + 2 * (W + 1) + 1)))
      (Gate.X (S + 2 * (W + 1) + 1))) = _
  simp only [Resource.countX_seq, countX_regCopy, countX_cuccaro_addConstGate,
    countX_regCompareXor, Resource.countX]
  omega

/-- **★ `countI (flagCompareMarshal W C srcPos tgtPos S) = 10 + 2·((W+1) − bitCountBelow C (W+1))`.**
    ‼ EXACT, DATA-DEPENDENT (NOT a single integer): the `10` collects the two `regCopy` bases (1 each),
    the addConst's fixed `4` identity part, and the `regCompareXor`'s `4`; the
    `2·((W+1) − bitCountBelow C (W+1))` is the two prepare passes' CLEARED-bit identity leaves. -/
theorem countI_flagCompareMarshal (W C : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat) :
    Resource.countI (flagCompareMarshal W C srcPos tgtPos S)
      = 10 + 2 * ((W + 1) - bitCountBelow C (W + 1)) := by
  show Resource.countI (Gate.seq (Gate.seq (Gate.seq (Gate.seq
      (FormalRV.Shor.FlagComparePhase.regCopy tgtPos (fun i => S + 2 * i + 1) W)
        (cuccaro_addConstGate (W + 1) S C))
      (FormalRV.Shor.FlagComparePhase.regCopy srcPos (fun i => S + 2 * i + 2) W))
      (regCompareXor (W + 1) S (S + 2 * (W + 1) + 1)))
      (Gate.X (S + 2 * (W + 1) + 1))) = _
  simp only [Resource.countI_seq, countI_regCopy, countI_cuccaro_addConstGate,
    countI_regCompareXor, Resource.countI]
  omega

end FormalRV.Shor.Resource

/-! ## §8. `#verify_clean` gates — every headline is axiom-clean
    (axioms ⊆ {propext, Classical.choice, Quot.sound}). -/

-- ✅ §1 Gate.reverse count invariance (unblocks the reverse-marshal count):
#verify_clean FormalRV.Shor.Resource.countToffoli_reverse
#verify_clean FormalRV.Shor.Resource.countCNOT_reverse
#verify_clean FormalRV.Shor.Resource.countX_reverse
#verify_clean FormalRV.Shor.Resource.countI_reverse
-- ✅ §2 the read-word clear (Clifford) — CLOSED comRVec + WT:
#verify_clean FormalRV.Shor.Resource.comRVec_measANDWordClearPhys
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_measANDWordClearPhys
-- ✅ §3 the flagComparePhaseU comparator — CLOSED uRVec (T = 14·countToffoli(marshal), NOT zeroed):
#verify_clean FormalRV.Shor.Resource.uRVec_seq
#verify_clean FormalRV.Shor.Resource.uRVec_flagComparePhaseU
-- ✅ §4 the flag-clear channel measPhaseFnUncompute — CLOSED comRVec + WT (in terms of uRVec U):
#verify_clean FormalRV.Shor.Resource.comRVec_measPhaseFnUncompute
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_measPhaseFnUncompute
-- ✅ §5 WT of the flagComparePhaseU comparator (marshal + CZ + reverse-marshal):
#verify_clean FormalRV.Shor.Resource.uComWellTyped_flagComparePhaseU
-- ✅ §6 ★ STRUCTURAL DECOMPOSITION of mulNAdder into its 8 pieces (adder core LEFT SYMBOLIC):
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_t
-- ✅ §6′ ★ THE COMPARATOR-MARSHAL / CONTROLLED-MASK TOFFOLI COUNTS (correct UNITS — Toffoli, NO 7):
#verify_clean FormalRV.Shor.Resource.tcount_eq_seven_countToffoli
#verify_clean FormalRV.Shor.Resource.countToffoli_cuccaro_addConstGate
#verify_clean FormalRV.Shor.Resource.countToffoli_regCompareXor
#verify_clean FormalRV.Shor.Resource.countToffoli_regCopy
#verify_clean FormalRV.Shor.Resource.countToffoli_flagCompareMarshal   -- = 4·(W+1)
#verify_clean FormalRV.Shor.Resource.countToffoli_ctrlMaskRead         -- = bits
-- ✅ §6½ ★ ALL-FIELD structural decomposition of mulNAdder (SOLE symbolic term = the adder core):
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_s        -- FULLY closed: 2·core.s
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_t_closed -- FULLY closed (Toffoli subst)
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_h        -- FULLY closed
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_meas     -- FULLY closed: (n+3)+2·core.meas
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_x        -- closed + honest leaf countX(marshal)
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_idc      -- closed + honest leaf countI's
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_cnot     -- closed + honest leaf countCNOT's
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_oneQ     -- closed + honest leaf countX/I's
#verify_clean FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_gates    -- closed + honest leaf countX/I/CNOT's
-- ✅ §7 ★ WT REDUCTION of mulNAdder (reduces to the measured-adder core WT + closed pieces):
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_mulNAdder_of_core
-- ✅ §7½ ★ WT REDUCTION of mulNAdder DOWN TO THE SINGLE MEASURED CORE gidneyAdderMeasuredPhys
--    (all 5 Clifford/const-gadget WT hyps DISCHARGED; ONLY hcore + pure dimension/index bounds remain):
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_mulNAdder_of_gidneyCore
-- ✅ §0 bitCountBelow helper is gated UPSTREAM in PhysLookupDecomp (re-used here, not redefined).
-- ✅ EXACT prepareMaskedP leaf split (countX = 0 already; CNOT/I are popcount-exact, data-dependent):
#verify_clean FormalRV.Shor.Resource.countCNOT_prepareMaskedP   -- = bitCountBelow p W (EXACT, data-dep)
#verify_clean FormalRV.Shor.Resource.countI_prepareMaskedP      -- = 1 + (W − bitCountBelow p W) (EXACT, data-dep)
-- ✅ §6‴ atomic Cuccaro chain leaf counts (all CLOSED single integers):
#verify_clean FormalRV.Shor.Resource.countCNOT_cuccaro_maj_chain
#verify_clean FormalRV.Shor.Resource.countX_cuccaro_maj_chain
#verify_clean FormalRV.Shor.Resource.countI_cuccaro_maj_chain
#verify_clean FormalRV.Shor.Resource.countCNOT_cuccaro_uma_chain_reverse
#verify_clean FormalRV.Shor.Resource.countX_cuccaro_uma_chain_reverse
#verify_clean FormalRV.Shor.Resource.countI_cuccaro_uma_chain_reverse
#verify_clean FormalRV.Shor.Resource.countCNOT_cuccaro_maj_chain_inv
#verify_clean FormalRV.Shor.Resource.countX_cuccaro_maj_chain_inv
#verify_clean FormalRV.Shor.Resource.countI_cuccaro_maj_chain_inv
#verify_clean FormalRV.Shor.Resource.countCNOT_cuccaro_n_bit_adder_full
#verify_clean FormalRV.Shor.Resource.countX_cuccaro_n_bit_adder_full
#verify_clean FormalRV.Shor.Resource.countI_cuccaro_n_bit_adder_full
-- ✅ cuccaro_prepareConstRead (popcount X loader — X is data-dependent):
#verify_clean FormalRV.Shor.Resource.countX_cuccaro_prepareConstRead     -- = bitCountBelow C bits (EXACT, data-dep)
#verify_clean FormalRV.Shor.Resource.countCNOT_cuccaro_prepareConstRead  -- = 0 (CLOSED)
#verify_clean FormalRV.Shor.Resource.countI_cuccaro_prepareConstRead     -- = 1 + (bits − popcount) (EXACT, data-dep)
-- ✅ cuccaro_addConstGate leaf counts (countX/countI popcount-exact; countCNOT closed):
#verify_clean FormalRV.Shor.Resource.countX_cuccaro_addConstGate         -- = 2·bitCountBelow C bits (EXACT, data-dep)
#verify_clean FormalRV.Shor.Resource.countCNOT_cuccaro_addConstGate      -- = 4·bits (CLOSED)
#verify_clean FormalRV.Shor.Resource.countI_cuccaro_addConstGate         -- = 4 + 2·(bits − popcount) (EXACT, data-dep)
-- ✅ regCopy / targetComplement / regCompareXor leaf counts (all CLOSED single integers):
#verify_clean FormalRV.Shor.Resource.countCNOT_regCopy
#verify_clean FormalRV.Shor.Resource.countX_regCopy
#verify_clean FormalRV.Shor.Resource.countI_regCopy
#verify_clean FormalRV.Shor.Resource.countX_targetComplement
#verify_clean FormalRV.Shor.Resource.countCNOT_targetComplement
#verify_clean FormalRV.Shor.Resource.countI_targetComplement
#verify_clean FormalRV.Shor.Resource.countX_regCompareXor                -- = 2·bits (CLOSED)
#verify_clean FormalRV.Shor.Resource.countCNOT_regCompareXor             -- = 4·bits + 1 (CLOSED)
#verify_clean FormalRV.Shor.Resource.countI_regCompareXor                -- = 4 (CLOSED)
-- ✅ ★ THE MARSHAL LEAF COUNTS (Task 1):
#verify_clean FormalRV.Shor.Resource.countCNOT_flagCompareMarshal        -- = 10·W + 9 (SINGLE CLOSED INTEGER)
#verify_clean FormalRV.Shor.Resource.countX_flagCompareMarshal           -- = 2·bitCountBelow C (W+1)+2·(W+1)+1 (EXACT, data-dep)
#verify_clean FormalRV.Shor.Resource.countI_flagCompareMarshal           -- = 10 + 2·((W+1)−bitCountBelow C (W+1)) (EXACT, data-dep)
