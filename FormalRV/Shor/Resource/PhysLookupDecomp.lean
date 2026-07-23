/-
  FormalRV.Shor.Resource.PhysLookupDecomp — CLOSING the Babbush unary-QROM lookup gadget
  `mulNLookup` (= `cGcStepLookupPhys` = `unaryQROMPosPhys`): its native `comRVec` resource
  vector and its `BaseComWellTyped`, using the SHARED `FormalRV.Resource` infrastructure only.
  ════════════════════════════════════════════════════════════════════════════════════════════

  WHERE THIS SITS.  `PhysMulNDecomp` reduced the per-window measured core `mulNWindow` to TWO
  deepest measured gadgets — the Babbush lookup `mulNLookup` (appearing twice) and the measured
  Gidney adder `mulNAdder`.  This file CLOSES the FIRST of the two, `mulNLookup`, on BOTH the
  UNCONDITIONAL resource axis (`comRVec`) and the structural well-typedness axis
  (`BaseComWellTyped`), leaving only `mulNAdder` (the measured-adder coherence wall).

  THE GADGET.
    mulNLookup dim w n a N numWin k  =  cGcStepLookupPhys dim w (n+1) a N numWin k
      =  unaryQROMPosPhys dim (gcAIdxAt …) (gcCAnc …) (srcA_idx …) (n+2)
           (biasedTableValue …) w (gcCtrl …) 0

  So the recursion DEPTH is `w` (the window width), and the base-case word width `W` is `n+2`.

  `unaryQROMPosPhys` recursion (depth `d`):
    d = 0     : embedU (Gate.toUCom (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))))
    d + 1     : useq⁵ [ CCX ; (lookup d) ; CX ; (lookup d) ; CX ] ; measANDUncompute
  — each level adds exactly ONE CCX (7 T), and its measANDUncompute leaf is PURE CLIFFORD (t = 0).

  ═══════════════════════ RESULTS (native `comRVec`/`uRVec` only — NO `EGate.tcount`) ═══════════

  ★ RESOURCE (UNCONDITIONAL).  `comRVec_unaryQROMPosPhys_t` (and `_h`/`_x`/`_s`/`_meas`) CLOSE by
  induction on depth `d` to formulas INDEPENDENT of the table `T`/base:
      T(d) = 7·(2^d − 1)     H(d) = 2·(2^d − 1)     X(d) = 2^d − 1
      S(d) = 0               meas(d) = 2^d − 1
  Recurrence: each `.t` obeys `F(d+1) = 7 + 2·F(d)`, `F(0) = 0` ⟹ `F(d) = 7·(2^d − 1)`; the CCX
  ladder gives the 7 per level, the two depth-`d` sub-lookups double, the base case is Clifford
  (0 T), and the measANDUncompute leaf is Clifford.  For `mulNLookup` the depth is `w`, so
      (comRVec (mulNLookup …)).t = 7·(2^w − 1)     — CLOSED, table-INDEPENDENT.

  ⚠ HONEST — table-DEPENDENT fields.  The base case
  `cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))` emits ONE `Gate.CX` per set bit of the
  table word `T base` (below `W`), so the `.cnot`/`.gates`/`.idc`/`.oneQ` of the whole lookup carry
  a term SUMMED over the `2^d` base leaves that DEPENDS on `T`.  We do NOT fake a table-independent
  formula for these; `comRVec_unaryQROMPosPhys` gives every closed field and states the rest via the
  concrete `comRVec`; the honest closed content is exactly the five Clifford-ladder fields above.

  ★ WT (structural).  `baseComWellTyped_unaryQROMPosPhys` closes `BaseComWellTyped
  (unaryQROMPosPhys …)` by induction on `d` from the SAME wire bounds `cGcStepLookupPhys_outer_on_clean`
  already discharges: each level's CCX/CX `embedU (Gate.toUCom …)` is well-typed via
  `Gate.WellTyped_toUCom`; the base CNOT layer via `SplitPhaseFixup.cxGates_wellTyped`; the
  `measANDUncompute` leaf via `baseComWellTyped_measANDUncompute` (proved here from its H/meas/CZ/X
  structure); recursive calls by IH.  Then `baseComWellTyped_mulNLookup` discharges every wire bound
  from the concrete `gc*` layout maps + `hdim : gcCtrl w (n+1) numWin + n + 4 ≤ dim` (EXACTLY the
  premise the coherence theorem uses), via the SAME `simp only [gc…]; omega` scripts.

  WHAT REMAINS for `mulNLookup`.  Nothing on the T-count (closed `7·(2^w − 1)`) or the Clifford
  ladder fields; nothing on WT.  The genuinely open residual is the *table-dependent* CNOT/gate
  content of the base word-CNOT layers (a `∑` of `wordCnotsAt` lengths — a data-dependent count, not
  a bug), and — separately — the OTHER gadget `mulNAdder` (the measured Gidney adder), which is the
  known measured-coherence wall and is NOT touched here.

  No `sorry`, no `admit`, no `axiom`, no `native_decide`, no `unsafe`.  Every headline is gated with
  `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Shor.GidneyControlledStepPhys
import FormalRV.Shor.Resource.PhysLeafCounts
import FormalRV.Shor.Resource.PhysMulNDecomp
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.MeasuredBabbushPhys (unaryQROMPosPhys)
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute)
open FormalRV.Arithmetic.MeasuredAdder (srcA_idx)
open FormalRV.Shor.GidneyControlledStep (cGcLocalCtrl)
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStepPhys (cGcStepLookupPhys)
open FormalRV.Shor.WindowedCircuit (wordCnotsAt)
open FormalRV.Shor.Resource.PhysLeafCounts (comRVec_measANDUncompute comRVec_embedU_CCX comRVec_embedU_CX)

/-! ## §0₀. `bitCountBelow` — the population count of a classical constant (shared with
    `PhysAdderDecomp`; this is the UPSTREAM home).  `bitCountBelow c b = #{ i < b : c.testBit i }`.
    It is the EXACT, computable quantity governing every data-dependent leaf count in the whole
    physical modular-exponentiation resource ledger (the word-CNOT layers here, and the
    add-constant / masked-prepare leaves in `PhysAdderDecomp`). -/

/-- **Population count below `b`.**  `bitCountBelow c b = #{ i < b : c.testBit i }`. -/
def bitCountBelow (c : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => bitCountBelow c b + (if c.testBit b then 1 else 0)

/-- The population count below `b` is at most `b` (each of the `b` bits contributes `≤ 1`). -/
theorem bitCountBelow_le (c : Nat) : ∀ b, bitCountBelow c b ≤ b
  | 0 => Nat.le_refl 0
  | b + 1 => by
      have ih := bitCountBelow_le c b
      unfold bitCountBelow
      by_cases hk : c.testBit b <;> simp [hk] <;> omega

/-! ## §0. Base-leaf gate counts: `cx_gates_from_indices` is a pure CX/I chain (no Toffoli, no X). -/

/-- The `cx_gates_from_indices ctrl xs` word-CNOT chain contains NO Toffoli (it is built from
    `Gate.I` and `Gate.CX` only). -/
theorem countToffoli_cx_gates_from_indices (ctrl : Nat) (xs : List Nat) :
    Resource.countToffoli (cx_gates_from_indices ctrl xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      show Resource.countToffoli (Gate.seq (cx_gates_from_indices ctrl rest) (Gate.CX ctrl t)) = 0
      simp only [Resource.countToffoli, ih]

/-- The `cx_gates_from_indices ctrl xs` word-CNOT chain contains NO Pauli-X. -/
theorem countX_cx_gates_from_indices (ctrl : Nat) (xs : List Nat) :
    Resource.countX (cx_gates_from_indices ctrl xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      show Resource.countX (Gate.seq (cx_gates_from_indices ctrl rest) (Gate.CX ctrl t)) = 0
      simp only [Resource.countX, ih]

/-- **The word-CNOT chain has exactly `xs.length` CNOTs.**  `cx_gates_from_indices ctrl xs`
    emits ONE `Gate.CX ctrl t` per element `t ∈ xs` (and a single trailing `Gate.I` from the
    empty base), so its `Resource.countCNOT` is exactly the list length.  This is the ONLY
    table-DEPENDENT quantity in the base leaf of `unaryQROMPosPhys`. -/
theorem countCNOT_cx_gates_from_indices (ctrl : Nat) (xs : List Nat) :
    Resource.countCNOT (cx_gates_from_indices ctrl xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      show Resource.countCNOT (Gate.seq (cx_gates_from_indices ctrl rest) (Gate.CX ctrl t))
        = (t :: rest).length
      simp only [Resource.countCNOT, ih, List.length_cons]

/-- **The word-CNOT chain has exactly ONE identity node** (the empty-list base `Gate.I`); every
    `cons` step appends a `Gate.CX` which is not an identity, so `countI` stays `1`, INDEPENDENT of
    the table.  Needed for the `.idc`/`.oneQ`/`.gates` fields (each charges the base `Gate.I`). -/
theorem countI_cx_gates_from_indices (ctrl : Nat) (xs : List Nat) :
    Resource.countI (cx_gates_from_indices ctrl xs) = 1 := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      show Resource.countI (Gate.seq (cx_gates_from_indices ctrl rest) (Gate.CX ctrl t)) = 1
      simp only [Resource.countI, ih]

/-! ## §1. WT of the `measANDUncompute` Clifford leaf.

    `measANDUncompute dim a b c = H c ; meas c (CZ a b ; X c) cskip`.  Its `BaseComWellTyped`
    unfolds to: `H c` well-typed (`c < dim`), the `meas` node (`c < dim` + both branches), the true
    branch `CZ a b ; X c` (`CZ` = `H b ; CNOT a b ; H b` needs `a,b < dim`, `a ≠ b`; `X c` needs
    `c < dim`), and the false branch `cskip` (trivially `True`). -/

/-- **The measured AND-uncompute leaf is well-typed** provided its three wires are in range and the
    two `CZ` wires are distinct (`a ≠ b`).  Note there is NO requirement `a ≠ c`/`b ≠ c` — the
    `CZ`/`X`/`H`/`meas` structure only constrains the `CZ` pair. -/
theorem baseComWellTyped_measANDUncompute (dim a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim) (hab : a ≠ b) :
    BaseComWellTyped (measANDUncompute dim a b c) := by
  refine ⟨UCom.WellTyped.app1 hc, hc, ?_, trivial⟩
  refine ⟨?_, UCom.WellTyped.app1 hc⟩
  -- CZ a b = H b ; CNOT a b ; H b
  exact UCom.WellTyped.seq (UCom.WellTyped.app1 hb)
    (UCom.WellTyped.seq (UCom.WellTyped.app2 ha hb hab) (UCom.WellTyped.app1 hb))

/-! ## §2. ★ RESOURCE — the depth-`d` unary-QROM `comRVec` closed fields (table-INDEPENDENT).

    Induction on `d`.  At `d+1` the vector is
      ((((CCX + lookup d) + CX) + lookup d) + CX) + measANDUncompute
    so on each Clifford-ladder field `F`:
        F(d+1) = F(CCX) + 2·F(lookup d) + 2·F(CX) + F(measANDUncompute).
    With `F(CX) = 0` (T/H/X/S/meas) this is `F(CCX) + F(measAND) + 2·F(d)`.  The base `d = 0` is a
    pure CX/I chain, contributing `0` on T/H/X/S/meas.  Solving `F(d+1) = c + 2·F(d)`, `F(0)=0`
    gives `F(d) = c·(2^d − 1)` with the per-field constant `c = F(CCX) + F(measAND)`:
      T:     c = 7 (CCX) + 0 (measAND)  ⟹ T(d)    = 7·(2^d − 1)
      H:     c = 2 (CCX) + 3 (measAND)  ⟹ H(d)    = 5·(2^d − 1)
      X:     c = 0 (CCX) + 1 (measAND)  ⟹ X(d)    =    2^d − 1
      S:     c = 0                      ⟹ S(d)    = 0
      meas:  c = 0 (CCX) + 1 (measAND)  ⟹ meas(d) =    2^d − 1 -/

/-- **★ T-count (CLOSED, table-independent).**  `(comRVec (unaryQROMPosPhys …)).t = 7·(2^d − 1)`.
    Each level contributes exactly ONE CCX (7 T); the base CX/I chain and every `measANDUncompute`
    leaf are pure Clifford (0 T).  Recurrence `T(d+1) = 7 + 2·T(d)`, `T(0) = 0`. -/
theorem comRVec_unaryQROMPosPhys_t (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).t = 7 * (2 ^ d - 1) := by
  induction d with
  | zero =>
      intro ctrl base
      -- base leaf: pure CX/I chain, no Toffoli ⟹ t = 0 = 7·(2^0 − 1)
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).t = _
      rw [comRVec_embedU, uRVec_toUCom]
      simp only [countToffoli_cx_gates_from_indices]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).t = _
      simp only [comRVec_useq, RVec.add_t, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-- **★ H-count (CLOSED, table-independent).**  `(comRVec (unaryQROMPosPhys …)).h = 5·(2^d − 1)`.
    Per level: CCX gives 2 H, each `measANDUncompute` gives 3 H, CX gives 0.  Recurrence
    `H(d+1) = (2 + 3) + 2·H(d) = 5 + 2·H(d)`, `H(0) = 0` ⟹ `H(d) = 5·(2^d − 1)`. -/
theorem comRVec_unaryQROMPosPhys_h (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).h = 5 * (2 ^ d - 1) := by
  induction d with
  | zero =>
      intro ctrl base
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).h = _
      rw [comRVec_embedU, uRVec_toUCom]
      simp only [countToffoli_cx_gates_from_indices]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).h = _
      simp only [comRVec_useq, RVec.add_h, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-- **★ X-count (CLOSED, table-independent).**  `(comRVec (unaryQROMPosPhys …)).x = 2^d − 1`.
    Per level: CCX gives 0 X, each `measANDUncompute` gives 1 X, CX gives 0, base CX/I chain gives 0.
    Recurrence `X(d+1) = 1 + 2·X(d)`, `X(0) = 0` ⟹ `X(d) = 2^d − 1`. -/
theorem comRVec_unaryQROMPosPhys_x (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).x = 2 ^ d - 1 := by
  induction d with
  | zero =>
      intro ctrl base
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).x = _
      rw [comRVec_embedU, uRVec_toUCom]
      simp only [countX_cx_gates_from_indices]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).x = _
      simp only [comRVec_useq, RVec.add_x, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-- **★ S-count (CLOSED, table-independent).**  `(comRVec (unaryQROMPosPhys …)).s = 0`.
    Every leaf (CCX/CX Toffoli decomposition, base CX/I chain, `measANDUncompute`) is S-free. -/
theorem comRVec_unaryQROMPosPhys_s (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).s = 0 := by
  induction d with
  | zero =>
      intro ctrl base
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).s = _
      rw [comRVec_embedU, uRVec_toUCom]
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).s = _
      simp only [comRVec_useq, RVec.add_s, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]

/-- **★ meas-count (CLOSED, table-independent).**  `(comRVec (unaryQROMPosPhys …)).meas = 2^d − 1`.
    Exactly one measured-AND uncompute per level (its `meas = 1`); the CCX/CX and base CX/I leaves
    are bare unitaries (0 meas).  Recurrence `M(d+1) = 1 + 2·M(d)`, `M(0) = 0` ⟹ `M(d) = 2^d − 1`. -/
theorem comRVec_unaryQROMPosPhys_meas (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).meas = 2 ^ d - 1 := by
  induction d with
  | zero =>
      intro ctrl base
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).meas = _
      rw [comRVec_embedU, uRVec_toUCom]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).meas = _
      simp only [comRVec_useq, RVec.add_meas, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-! ## §2½. ★ CNOT-count (table-DEPENDENT) — the HONEST closed formula.

    Unlike the five Clifford-ladder fields, the `.cnot` field carries a term that DEPENDS on the
    table `T`: each depth-0 base leaf `cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))`
    emits ONE CNOT per set bit of the table word `T base` — i.e. `(wordCnotsAt pos W (T base)).length`
    CNOTs.  Over the full depth-`d` tree the `2^d` base leaves visit bases `base, base+1, …, base+2^d−1`,
    so the table-dependent contribution is EXACTLY the `Finset.range (2^d)` sum below.

    The table-INDEPENDENT part is a per-internal-node constant `cL`.  Reading it off the `d+1` body:
    each internal node contributes `6` (physical CCX) `+ 1` (first CX) `+ 1` (second CX) `+ 1`
    (measANDUncompute CX) `= 9` CNOTs, and the two depth-`d` sub-lookups double.  Solving
    `C(d+1) = 9 + 2·C(d) + (both subtree table sums)`, `C(0) = (wordCnotsAt … (T base)).length`, gives
    `C(d) = 9·(2^d − 1) + qromTableCnot pos W T d base`. -/

/-- **The table-bit CNOT sum.**  Summing over the `2^d` base leaves of the depth-`d` unary-QROM,
    the number of word-CNOTs written at each is `(wordCnotsAt pos W (T (base + β))).length` — one
    CNOT per set bit of the table word `T (base+β)` (below `W`).  This is the ONLY table-dependent
    quantity in the whole lookup's CNOT count. -/
def qromTableCnot (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (d base : Nat) : Nat :=
  ∑ β ∈ Finset.range (2 ^ d), (wordCnotsAt pos W (T (base + β))).length

/-- **The table-sum split.**  A depth-`d+1` table sum decomposes into the two depth-`d` subtree
    sums (over bases `base` and `base + 2^d`), matching the two recursive sub-lookups exactly. -/
theorem qromTableCnot_succ (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (d base : Nat) :
    qromTableCnot pos W T (d + 1) base
      = qromTableCnot pos W T d base + qromTableCnot pos W T d (base + 2 ^ d) := by
  unfold qromTableCnot
  have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
  rw [h2, Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · rfl
  · apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_assoc]

/-! ### ★ THE `qromTableCnot` EVALUATOR — reduce the word-CNOT sum to a `pos`-INDEPENDENT
    population-count `Finset.sum` that `decide`/`simp`/`Finset.sum` can EVALUATE on any concrete
    table (Task 3).  The key bridge is that the length of the word-CNOT list at a table word is
    EXACTLY its population count `bitCountBelow`, so the whole depth-`d` sum collapses to a purely
    arithmetic sum over the `2^d` table entries — fully computable by the kernel, NO `native_decide`. -/

/-- **★ `(wordCnotsAt pos W Tv).length = bitCountBelow Tv W` — the word-CNOT count is the population
    count of the table word.**  `wordCnotsAt` emits one wire per SET bit of `Tv` below `W`, so its
    length is exactly `#{ j < W : Tv.testBit j } = bitCountBelow Tv W` — INDEPENDENT of the layout
    map `pos`.  This is the bridge that makes `qromTableCnot` a computable population-count sum. -/
theorem length_wordCnotsAt (pos : Nat → Nat) (W Tv : Nat) :
    (wordCnotsAt pos W Tv).length = bitCountBelow Tv W := by
  unfold wordCnotsAt
  induction W with
  | zero => rfl
  | succ W ih =>
      rw [List.range_succ, List.filterMap_append, List.length_append, ih]
      by_cases hb : Tv.testBit W <;> simp [hb, List.filterMap_cons, bitCountBelow]

/-- **★ THE `qromTableCnot` EVALUATOR (Task 3).**  The table-bit CNOT sum equals the `pos`-INDEPENDENT
    population-count sum over the `2^d` table entries:

        qromTableCnot pos W T d base = ∑_{β < 2^d} bitCountBelow (T (base + β)) W.

    This is a GENUINE computable reduction: `bitCountBelow` reduces by the kernel on any concrete
    table word, so for a FIXED small table the whole `Finset.range (2^d)` sum evaluates by
    `decide`/`simp`/`Finset.sum` — NO `native_decide`.  See `qromTableCnot_demo` for a worked
    instance (`W = 3`, `d = 2`, a fixed 4-word table, computed to `8` by `decide`). -/
theorem qromTableCnot_eval (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (d base : Nat) :
    qromTableCnot pos W T d base
      = ∑ β ∈ Finset.range (2 ^ d), bitCountBelow (T (base + β)) W := by
  unfold qromTableCnot
  exact Finset.sum_congr rfl (fun β _ => length_wordCnotsAt pos W (T (base + β)))

/-! ### A worked CONCRETE instance of the evaluator — a fixed 4-word table, computed by `decide`. -/

/-- A fixed demonstration table: `T 0 = 0b101 (=5)`, `T 1 = 0b011 (=3)`, `T 2 = 0b111 (=7)`,
    `T 3 = 0b010 (=2)` (all others `2`).  Population counts below `W = 3`: `2, 2, 3, 1`. -/
def qromDemoTable : Nat → Nat
  | 0 => 5
  | 1 => 3
  | 2 => 7
  | _ => 2

/-- **★ CONCRETE EVALUATION (no `native_decide`).**  On the fixed table `qromDemoTable` with word
    width `W = 3`, depth `d = 2` (so `2^d = 4` words) and base `0`, the table-bit CNOT sum evaluates
    to `2 + 2 + 3 + 1 = 8` — computed by the evaluator `qromTableCnot_eval` + kernel `decide`, for
    ANY layout map `pos` (the sum is `pos`-independent). -/
theorem qromTableCnot_demo (pos : Nat → Nat) :
    qromTableCnot pos 3 qromDemoTable 2 0 = 8 := by
  rw [qromTableCnot_eval]; decide

/-- **★ CNOT-count (table-DEPENDENT, HONEST closed formula).**
    `(comRVec (unaryQROMPosPhys …)).cnot = 9·(2^d − 1) + qromTableCnot pos W T d base`.

    The `9·(2^d − 1)` is the table-independent internal-node ladder (`cL = 9` CNOTs per internal
    node: `6` from the CCX + `1` + `1` from the two routing CXs + `1` from the measANDUncompute leaf).
    The `qromTableCnot` term is the honest data-dependent contribution — the total number of set bits
    (below `W`) of the `2^d` table words `T base, …, T (base + 2^d − 1)`.  Recurrence
    `C(d+1) = 9 + 2·C(d) + (table split)`, `C(0) = (wordCnotsAt pos W (T base)).length`. -/
theorem comRVec_unaryQROMPosPhys_cnot (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat)
    (T : Nat → Nat) (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).cnot
      = 9 * (2 ^ d - 1) + qromTableCnot pos W T d base := by
  induction d with
  | zero =>
      intro ctrl base
      -- base leaf: one CNOT per set bit of `T base`, i.e. `(wordCnotsAt pos W (T base)).length`
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).cnot = _
      rw [comRVec_embedU, uRVec_toUCom]
      simp only [countToffoli_cx_gates_from_indices, countCNOT_cx_gates_from_indices]
      simp only [qromTableCnot, pow_zero, Finset.sum_range_one, Nat.add_zero]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).cnot = _
      simp only [comRVec_useq, RVec.add_cnot, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      rw [qromTableCnot_succ]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-- **★ idc-count (CLOSED, table-INDEPENDENT).**  `(comRVec (unaryQROMPosPhys …)).idc = 2^d`.
    Each base leaf carries exactly ONE `Gate.I` identity (`countI = 1`); the CCX/CX and
    `measANDUncompute` leaves carry none.  The `2^d` base leaves therefore give `2^d` identities.
    Per-internal-node constant `cL_idc = 0`; recurrence `I(d+1) = 2·I(d)`, `I(0) = 1` ⟹ `I(d) = 2^d`. -/
theorem comRVec_unaryQROMPosPhys_idc (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat)
    (T : Nat → Nat) (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).idc = 2 ^ d := by
  induction d with
  | zero =>
      intro ctrl base
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).idc = _
      rw [comRVec_embedU, uRVec_toUCom]
      simp only [countI_cx_gates_from_indices]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).idc = _
      simp only [comRVec_useq, RVec.add_idc, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-- **★ oneQ-count (CLOSED, table-INDEPENDENT).**  `(comRVec (unaryQROMPosPhys …)).oneQ =
    13·(2^d − 1) + 2^d`.  Per internal node: CCX gives 9 oneQ, each `measANDUncompute` gives 4, the
    two CX give 0 ⟹ `cL_oneQ = 13`; each base leaf carries `oneQ = countI = 1` (the identity, no X).
    Recurrence `Q(d+1) = 13 + 2·Q(d)`, `Q(0) = 1` ⟹ `Q(d) = 13·(2^d − 1) + 2^d`.  Table-INDEPENDENT
    (the base's X-count is 0; the CNOT bits do NOT enter `oneQ`). -/
theorem comRVec_unaryQROMPosPhys_oneQ (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat)
    (T : Nat → Nat) (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).oneQ = 13 * (2 ^ d - 1) + 2 ^ d := by
  induction d with
  | zero =>
      intro ctrl base
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).oneQ = _
      rw [comRVec_embedU, uRVec_toUCom]
      simp only [countToffoli_cx_gates_from_indices, countX_cx_gates_from_indices,
        countI_cx_gates_from_indices]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).oneQ = _
      simp only [comRVec_useq, RVec.add_oneQ, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-- **★ gates-count (table-DEPENDENT, HONEST closed formula).**
    `(comRVec (unaryQROMPosPhys …)).gates = 22·(2^d − 1) + 2^d + qromTableCnot pos W T d base`.
    Per internal node: CCX gives 15 gates, the two CX give 1 each, `measANDUncompute` gives 5 ⟹
    `cL_gates = 22`.  Each base leaf carries `gates = countI + countCNOT = 1 + (wordCnotsAt …).length`;
    the `+1`s telescope to `2^d` (like `idc`) and the word-CNOT lengths sum to the SAME
    `qromTableCnot` term as the `.cnot` field.  Recurrence `G(d+1) = 22 + 2·G(d) + (table split)`,
    `G(0) = 1 + (wordCnotsAt pos W (T base)).length`. -/
theorem comRVec_unaryQROMPosPhys_gates (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat)
    (T : Nat → Nat) (d : Nat) : ∀ (ctrl base : Nat),
    (comRVec (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base)).gates
      = 22 * (2 ^ d - 1) + 2 ^ d + qromTableCnot pos W T d base := by
  induction d with
  | zero =>
      intro ctrl base
      show (comRVec (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).gates = _
      rw [comRVec_embedU, uRVec_toUCom]
      simp only [countToffoli_cx_gates_from_indices, countX_cx_gates_from_indices,
        countI_cx_gates_from_indices, countCNOT_cx_gates_from_indices]
      simp only [qromTableCnot, pow_zero, Finset.sum_range_one, Nat.add_zero]
      norm_num
  | succ d ih =>
      intro ctrl base
      show (comRVec (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))).gates = _
      simp only [comRVec_useq, RVec.add_gates, comRVec_embedU_CCX, comRVec_embedU_CX,
        comRVec_measANDUncompute, ih]
      rw [qromTableCnot_succ]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega

/-! ## §3. ★ WT — the depth-`d` unary-QROM is well-typed from the layout wire bounds.

    Induction on `d`, mirroring `unaryQROMPosPhys_outer_on_clean`'s hypothesis package: the same
    per-level index bounds/distinctness discharge each `embedU (Gate.toUCom …)` (CCX/CX) via
    `Gate.WellTyped_toUCom`, the base CX/I layer via `SplitPhaseFixup.cxGates_wellTyped`, and the
    `measANDUncompute` leaf via §1.  Recursive calls (both sub-lookups, controlled on `cIdx d`) by
    IH with bounds weakened `< d+1 ⟹ < d`. -/

open FormalRV.Shor.SplitPhaseFixup (cxGates_wellTyped)
open FormalRV.Shor.WindowedCircuit (mem_wordCnotsAt)

/-- **★ WT (structural).**  The depth-`d` physical Babbush unary-QROM lookup `unaryQROMPosPhys` is
    well-typed provided the same layout wire bounds the coherence theorem uses: `ctrl < dim`, each
    `aIdx i`/`cIdx i` (`i < d`) and `pos j` (`j < W`) in range, and pairwise distinctness among
    `ctrl`/`aIdx`/`cIdx`/`pos`.  Induction on `d`. -/
theorem baseComWellTyped_unaryQROMPosPhys (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat)
    (T : Nat → Nat) (hdim : 0 < dim)
    (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i') :
    ∀ (d ctrl base : Nat),
      ctrl < dim →
      (∀ i, i < d → aIdx i < dim) → (∀ i, i < d → cIdx i < dim) → (∀ j, j < W → pos j < dim) →
      (∀ i, i < d → ctrl ≠ aIdx i) → (∀ i, i < d → ctrl ≠ cIdx i) →
      (∀ i i', i < d → aIdx i ≠ cIdx i') →
      (∀ i j, i < d → j < W → cIdx i ≠ pos j) →
      (∀ j, j < W → ctrl ≠ pos j) →
      BaseComWellTyped (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base) := by
  intro d
  induction d with
  | zero =>
      intro ctrl base hctrl _ _ hpos_dim _ _ _ _ hctrl_pos
      -- base: `embedU (Gate.toUCom (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))))`
      show BaseComWellTyped (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))
      refine Gate.WellTyped_toUCom dim _ (cxGates_wellTyped dim ctrl _ hdim hctrl ?_)
      intro t ht
      obtain ⟨j, hj, _, htj⟩ := (mem_wordCnotsAt pos W (T base) t).mp ht
      subst htj
      exact ⟨hpos_dim j hj, hctrl_pos j hj⟩
  | succ d ih =>
      intro ctrl base hctrl h_aIdx_dim h_cIdx_dim hpos_dim
        h_ctrl_aIdx h_ctrl_cIdx h_aIdx_cIdx h_cIdx_pos hctrl_pos
      have hd : d < d + 1 := Nat.lt_succ_self d
      have haIdxd : aIdx d < dim := h_aIdx_dim d hd
      have hcIdxd : cIdx d < dim := h_cIdx_dim d hd
      have hca : ctrl ≠ aIdx d := h_ctrl_aIdx d hd
      have hcc : ctrl ≠ cIdx d := h_ctrl_cIdx d hd
      have hac : aIdx d ≠ cIdx d := h_aIdx_cIdx d d hd
      -- weakened bounds for the IH (controlled on `cIdx d`, over `< d`)
      have wa : ∀ i, i < d → aIdx i < dim := fun i hi => h_aIdx_dim i (Nat.lt_succ_of_lt hi)
      have wc : ∀ i, i < d → cIdx i < dim := fun i hi => h_cIdx_dim i (Nat.lt_succ_of_lt hi)
      have wcd_a : ∀ i, i < d → cIdx d ≠ aIdx i :=
        fun i hi => (h_aIdx_cIdx i d (Nat.lt_succ_of_lt hi)).symm
      have wcd_c : ∀ i, i < d → cIdx d ≠ cIdx i :=
        fun i hi hq => absurd (hc_inj d i hq) (by omega)
      have wac : ∀ i i', i < d → aIdx i ≠ cIdx i' :=
        fun i i' hi => h_aIdx_cIdx i i' (Nat.lt_succ_of_lt hi)
      have wcp : ∀ i j, i < d → j < W → cIdx i ≠ pos j :=
        fun i j hi hj => h_cIdx_pos i j (Nat.lt_succ_of_lt hi) hj
      have wcd_pos : ∀ j, j < W → cIdx d ≠ pos j := fun j hj => h_cIdx_pos d j hd hj
      -- the recursive sub-lookup at depth `d`, root `cIdx d`
      have hsub : ∀ b : Nat,
          BaseComWellTyped (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) b) :=
        fun b => ih (cIdx d) b hcIdxd wa wc hpos_dim wcd_a wcd_c wac wcp wcd_pos
      -- assemble the 6-op useq
      show BaseComWellTyped (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d)))
      refine ⟨⟨⟨⟨⟨?_, hsub _⟩, ?_⟩, hsub _⟩, ?_⟩, ?_⟩
      · exact Gate.WellTyped_toUCom dim _ ⟨hctrl, haIdxd, hcIdxd, hca, hcc, hac⟩
      · exact Gate.WellTyped_toUCom dim _ ⟨hctrl, hcIdxd, hcc⟩
      · exact Gate.WellTyped_toUCom dim _ ⟨hctrl, hcIdxd, hcc⟩
      · exact baseComWellTyped_measANDUncompute dim ctrl (aIdx d) (cIdx d) hctrl haIdxd hcIdxd hca

/-! ## §4. ★ THE `mulNLookup` INSTANTIATION — the Babbush lookup gadget at the concrete step layout.

    `mulNLookup dim w n a N numWin k = cGcStepLookupPhys dim w (n+1) a N numWin k =
      unaryQROMPosPhys dim (gcAIdxAt …) (gcCAnc …) (srcA_idx …) (n+2) (biasedTableValue …) w
        (gcCtrl …) 0`,
    so the recursion DEPTH is `w` (the window width) and the base word width `W` is `n+2`.  The
    closed Clifford-ladder fields specialize at `d := w`; the WT bounds are discharged from the
    concrete `gc*` maps + `hdim` (the SAME premise the coherence theorem `cGcStepLookupPhys_outer_on_clean`
    uses), via the SAME `simp only [gc…]; omega` scripts. -/

open FormalRV.Shor.GidneyCheapModMul (gcCtrl gcYBase gcAIdxAt gcCAnc)

/-- **★ `mulNLookup` T-count — CLOSED, table-independent: `7·(2^w − 1)`.**  The window width `w` is
    the recursion depth; each depth level fires exactly one Toffoli (7 T), so the Babbush lookup's
    T-count is `7·(2^w − 1)`, INDEPENDENT of the table `biasedTableValue`, the modulus `N`, the base
    `a`, the window index `k`, and the register count.  Specializes `comRVec_unaryQROMPosPhys_t` at
    `d := w`. -/
theorem comRVec_mulNLookup_t (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).t = 7 * (2 ^ w - 1) := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).t = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_t dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` H-count — CLOSED, table-independent: `5·(2^w − 1)`.** -/
theorem comRVec_mulNLookup_h (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).h = 5 * (2 ^ w - 1) := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).h = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_h dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` X-count — CLOSED, table-independent: `2^w − 1`.** -/
theorem comRVec_mulNLookup_x (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).x = 2 ^ w - 1 := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).x = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_x dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` S-count — CLOSED, table-independent: `0` (S-free).** -/
theorem comRVec_mulNLookup_s (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).s = 0 := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).s = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_s dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` meas-count — CLOSED, table-independent: `2^w − 1`.**  Exactly one measured-AND
    uncompute per recursion level: the number of measured wires in the Babbush lookup is `2^w − 1`. -/
theorem comRVec_mulNLookup_meas (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).meas = 2 ^ w - 1 := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).meas = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_meas dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` CNOT-count — the HEADLINE table-DEPENDENT field, HONEST closed formula.**
    `(comRVec (mulNLookup …)).cnot = 9·(2^w − 1) + qromTableCnot (srcA_idx …) (n+2) (biasedTableValue …) w 0`.

    The window width `w` is the recursion depth and the base word width is `n+2`; the pos map is the
    adder-addend layout `srcA_idx (cGcLocalCtrl w (n+1) numWin)`, the table is
    `biasedTableValue a N (n+1) w k`, and the root base is `0`.  The `9·(2^w − 1)` is the
    table-independent internal-node CNOT ladder; the `qromTableCnot` term is the honest
    data-dependent contribution — the total number of set bits (below `n+2`) of the `2^w` table
    words `biasedTableValue a N (n+1) w k 0, …, biasedTableValue … (2^w − 1)`.  Specializes
    `comRVec_unaryQROMPosPhys_cnot` at `d := w`. -/
theorem comRVec_mulNLookup_cnot (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).cnot
      = 9 * (2 ^ w - 1)
        + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
            (biasedTableValue a N (n + 1) w k) w 0 := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).cnot = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_cnot dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` idc-count — CLOSED, table-independent: `2^w`.**  One identity per base leaf,
    `2^w` leaves.  Specializes `comRVec_unaryQROMPosPhys_idc` at `d := w`. -/
theorem comRVec_mulNLookup_idc (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).idc = 2 ^ w := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).idc = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_idc dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` oneQ-count — CLOSED, table-independent: `13·(2^w − 1) + 2^w`.**  Specializes
    `comRVec_unaryQROMPosPhys_oneQ` at `d := w`. -/
theorem comRVec_mulNLookup_oneQ (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).oneQ = 13 * (2 ^ w - 1) + 2 ^ w := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).oneQ = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_oneQ dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` gates-count — table-DEPENDENT, HONEST closed formula.**
    `(comRVec (mulNLookup …)).gates = 22·(2^w − 1) + 2^w
      + qromTableCnot (srcA_idx …) (n+2) (biasedTableValue …) w 0`.  The `22·(2^w − 1) + 2^w` is
    table-independent (internal-node ladder + one identity per base leaf); the `qromTableCnot` term
    is the SAME honest data-dependent word-CNOT sum as the `.cnot` field.  Specializes
    `comRVec_unaryQROMPosPhys_gates` at `d := w`. -/
theorem comRVec_mulNLookup_gates (dim w n a N numWin k : Nat) :
    (comRVec (mulNLookup dim w n a N numWin k)).gates
      = 22 * (2 ^ w - 1) + 2 ^ w
        + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
            (biasedTableValue a N (n + 1) w k) w 0 := by
  show (comRVec (cGcStepLookupPhys dim w (n + 1) a N numWin k)).gates = _
  unfold cGcStepLookupPhys
  exact comRVec_unaryQROMPosPhys_gates dim _ _ _ (n + 1 + 1) _ w _ 0

/-- **★ `mulNLookup` WELL-TYPED — from the concrete step layout + `hdim`.**  The Babbush lookup
    gadget `mulNLookup` is well-typed provided `0 < w`, `k < numWin`, `0 < dim`, and the ambient
    register is large enough (`gcCtrl w (n+1) numWin + n + 4 ≤ dim` — EXACTLY the premise the
    coherence theorem `cGcStepLookupPhys_outer_on_clean` requires).  All per-level wire
    bounds/distinctness are discharged from the concrete `gc*` maps by `simp only [gc…]; omega`,
    mirroring the coherence theorem's premise discharge verbatim. -/
theorem baseComWellTyped_mulNLookup (dim w n a N numWin k : Nat)
    (hk : k < numWin) (hdim0 : 0 < dim)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim) :
    BaseComWellTyped (mulNLookup dim w n a N numWin k) := by
  show BaseComWellTyped (cGcStepLookupPhys dim w (n + 1) a N numWin k)
  unfold cGcStepLookupPhys
  have hkw : k * w + w ≤ numWin * w := by
    calc k * w + w = (k + 1) * w := by ring
      _ ≤ numWin * w := Nat.mul_le_mul_right w hk
  have hc_inj : ∀ i i', gcCAnc w (n + 1) numWin i = gcCAnc w (n + 1) numWin i' → i = i' := by
    intro i i' h; simp only [gcCAnc] at h; omega
  exact baseComWellTyped_unaryQROMPosPhys dim (gcAIdxAt w (n + 1) k) (gcCAnc w (n + 1) numWin)
    (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1) (biasedTableValue a N (n + 1) w k)
    hdim0 hc_inj
    w (gcCtrl w (n + 1) numWin) 0
    (by simp only [gcCtrl, gcYBase] at hdim ⊢; omega)                                  -- ctrl < dim
    (by intro i hi; simp only [gcAIdxAt, gcCtrl, gcYBase] at hdim ⊢; omega)            -- aIdx i < dim
    (by intro i hi; simp only [gcCAnc, gcCtrl, gcYBase] at hdim ⊢; omega)              -- cIdx i < dim
    (by intro jj hjj; simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase] at hdim ⊢; omega)  -- pos < dim
    (by intro i hi; simp only [gcCtrl, gcAIdxAt]; omega)                                -- ctrl ≠ aIdx i
    (by intro i hi; simp only [gcCtrl, gcCAnc]; omega)                                  -- ctrl ≠ cIdx i
    (by intro i i' hi; simp only [gcAIdxAt, gcCAnc]; omega)                             -- aIdx i ≠ cIdx i'
    (by intro i jj hi hjj; simp only [gcCAnc, srcA_idx, cGcLocalCtrl, gcCtrl]; omega)   -- cIdx i ≠ pos jj
    (by intro jj hjj; simp only [gcCtrl, srcA_idx, cGcLocalCtrl]; omega)                -- ctrl ≠ pos jj

end FormalRV.Shor.Resource

/-! ## §5. `#verify_clean` gates — every headline is axiom-clean (⊆ {propext, Classical.choice,
    Quot.sound}). -/

-- Base-leaf gate counts (the word-CNOT chain is a pure CX/I chain, with `.length` CNOTs):
#verify_clean FormalRV.Shor.Resource.countToffoli_cx_gates_from_indices
#verify_clean FormalRV.Shor.Resource.countX_cx_gates_from_indices
#verify_clean FormalRV.Shor.Resource.countCNOT_cx_gates_from_indices
#verify_clean FormalRV.Shor.Resource.countI_cx_gates_from_indices
-- WT of the measured AND-uncompute Clifford leaf:
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_measANDUncompute
-- ★ RESOURCE — the depth-`d` unary-QROM closed Clifford-ladder fields (table-INDEPENDENT):
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_t
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_h
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_x
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_s
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_meas
-- ★ CNOT/gates — the depth-`d` unary-QROM's HONEST table-DEPENDENT closed formulas:
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_cnot
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_gates
-- ★ idc/oneQ — additional CLOSED table-INDEPENDENT fields:
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_idc
#verify_clean FormalRV.Shor.Resource.comRVec_unaryQROMPosPhys_oneQ
-- ★ WT — the depth-`d` unary-QROM is well-typed from the layout wire bounds:
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_unaryQROMPosPhys
-- ★ THE `mulNLookup` INSTANTIATION — closed T/H/X/S/meas at depth `w`, plus WT from the step layout:
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_t
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_h
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_x
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_s
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_meas
-- ★ the HEADLINE table-DEPENDENT fields — `mulNLookup`'s honest CNOT/gates closed formulas:
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_cnot
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_gates
-- ★ additional CLOSED table-INDEPENDENT `mulNLookup` fields:
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_idc
#verify_clean FormalRV.Shor.Resource.comRVec_mulNLookup_oneQ
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_mulNLookup
-- ★ §0₀ / Task 3: the population-count helper + the `qromTableCnot` EVALUATOR (computable, no native_decide):
#verify_clean FormalRV.Shor.Resource.bitCountBelow_le
#verify_clean FormalRV.Shor.Resource.length_wordCnotsAt        -- = bitCountBelow Tv W (pos-independent)
#verify_clean FormalRV.Shor.Resource.qromTableCnot_eval        -- = ∑_{β<2^d} bitCountBelow (T (base+β)) W
#verify_clean FormalRV.Shor.Resource.qromTableCnot_demo        -- concrete table → 8, by `decide`
