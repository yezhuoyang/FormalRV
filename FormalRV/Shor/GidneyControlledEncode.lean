/-
  FormalRV.Shor.GidneyControlledEncode — a reusable LOCAL-control CONTROLLED **encoded** in-place
  Gidney modular multiplier, the controlled analogue of `gcMulEncodeGate`.

  `cGcMulEncodeGateControlledLocal = gcEncodeIn ; cGcMulInPlace ; gcEncodeOut` at the WIDER controlled
  ancilla width `cGcAnc w bits` (which hosts the local control `cGcLocalCtrl` and the whole source
  register above the uncontrolled `gcAnc`).  The encode adapters `gcEncodeIn`/`gcEncodeOut` are REUSED
  VERBATIM from the uncontrolled construction — they only reshuffle data↔y and toggle the internal
  Babbush root `gcCtrl`, never the local control, so the local control + source are pure FRAME.

  The canonical CONTROLLED encoded input is
  `cGcEncodedState w bits numWin x cval = update (encodeDataZeroAnc bits (cGcAnc w bits) x)
       (cGcLocalCtrl w bits numWin) (decide (cval = 1))`
  — the canonical Shor encoding of `x`, with the LOCAL control preset to `cval`.

  Established here (all BASIS-LEVEL, `EGate.applyNat` on one `f : Nat → Bool`):
   • `cGcEncodeIn_CGCInv` — the encode-IN semantic bridge: `gcEncodeIn` maps the encoded input to a
     clean `CGCInv x 0 cval` internal state (reusing `gcEncodeIn_GCInv` via width-irrelevance of the
     encoding + `Gate.applyNat_congr` to strip the local-control update, + `gcEncodeIn_frame` for the
     local control and source register).
   • `cGcMulEncodeGateControlledLocal_wellTypedAt` (+ canonical) — well-typed at `bits + cGcAnc`.
   • `toffoli_cGcMulEncodeGateControlledLocal` — the exact CONSERVATIVE Toffoli count, identical to
     `cGcMulInPlace` (the encode adapters are T-free).

  `cGcLocalCtrl` is a LOCAL gadget ancilla, NOT a QPE wire.  Resource counts are CONSERVATIVE (two
  lookups per window — not the paper's single-lookup accounting).  No `sorry`, no `native_decide`, no
  axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyControlledInPlace
import FormalRV.Shor.GidneyCheapModMulInPlace
import FormalRV.Arithmetic.MCPBridge

namespace FormalRV.Shor.GidneyControlledEncode

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedModNShor
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
open FormalRV.Arithmetic.ModularAdder.GidneyModAddRegWellTyped
open FormalRV.Shor.GidneyRunwayMul
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapModMulInPlace
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyCheapControlledModMul
open FormalRV.Shor.ControlledSwap
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.EGateToUnitaryBridge

/-! ## §1. Width-irrelevance of the canonical encoding + a `GCInv` congruence. -/

/-- The canonical encoding `encodeDataZeroAnc n anc x` is INDEPENDENT of the (positive) ancilla width:
    its data lands in `[0, n)` and every wire `≥ n` is `false`, regardless of `anc`.  This is what lets
    the controlled construction reuse the uncontrolled `gcEncodeIn_GCInv` (stated at `gcAnc`) at the
    wider `cGcAnc`. -/
theorem encodeDataZeroAnc_width_irrel (n a1 a2 x : Nat)
    (hx : x < 2 ^ n) (h1 : 0 < a1) (h2 : 0 < a2) :
    encodeDataZeroAnc n a1 x = encodeDataZeroAnc n a2 x := by
  funext p
  by_cases hpb : p < n
  · rw [encodeDataZeroAnc_data hx hpb, encodeDataZeroAnc_data hx hpb]
  · rw [not_lt] at hpb
    have hL : encodeDataZeroAnc n a1 x p = false := by
      by_cases hlt : p < n + a1
      · have h := encodeDataZeroAnc_anc (n := n) (anc := a1) (x := x) (j := p - n) hx (by omega)
        rwa [Nat.add_sub_cancel' hpb] at h
      · exact encodeDataZeroAnc_oob h1 (by omega)
    have hR : encodeDataZeroAnc n a2 x p = false := by
      by_cases hlt : p < n + a2
      · have h := encodeDataZeroAnc_anc (n := n) (anc := a2) (x := x) (j := p - n) hx (by omega)
        rwa [Nat.add_sub_cancel' hpb] at h
      · exact encodeDataZeroAnc_oob h2 (by omega)
    rw [hL, hR]

/-- `GCInv` depends only on wires strictly below `cGcLocalCtrl` (the maximum GCInv wire is `gcCtrl =
    cGcLocalCtrl - 1`), so it transfers across any two states agreeing there.  (No `hbw` needed:
    `gcCtrl = gcYBase + numWin·w + w` definitionally bounds every field.) -/
theorem GCInv_congr_below (w bits numWin y acc : Nat) (g g' : Nat → Bool)
    (hagree : ∀ q, q < cGcLocalCtrl w bits numWin → g q = g' q)
    (hg : GCInv w bits numWin y acc g) :
    GCInv w bits numWin y acc g' := by
  obtain ⟨hblock, hflag, hy, hanc, hctrl⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [← hagree q (by
      simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits] at hq ⊢; omega)]
    exact hblock q hq
  · rw [← hagree _ (by
      simp only [cGcLocalCtrl, gcCtrl, gcFlag, gcYBase, adder_n_qubits]; omega)]
    exact hflag
  · intro k hk
    rw [← hagree _ (by
      simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega)]
    exact hy k hk
  · intro i hi
    rw [← hagree _ (by
      simp only [cGcLocalCtrl, gcCtrl, gcCAnc, gcYBase, adder_n_qubits]; omega)]
    exact hanc i hi
  · rw [← hagree _ (by
      simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega)]
    exact hctrl

/-! ## §2. The CONTROLLED encoded input state and the CONTROLLED encode gate. -/

/-- The CONTROLLED encoded input state: the canonical `encodeDataZeroAnc` at the WIDER controlled
    ancilla width `cGcAnc w bits`, with the LOCAL control wire `cGcLocalCtrl` preset to
    `decide (cval = 1)`.  `encodeDataZeroAnc` already zeroes `cGcLocalCtrl` and the whole source
    register; the single `update` only sets the local control (for `cval = 1`). -/
def cGcEncodedState (w bits numWin x cval : Nat) : Nat → Bool :=
  update (encodeDataZeroAnc bits (cGcAnc w bits) x) (cGcLocalCtrl w bits numWin) (decide (cval = 1))

/-- The LOCAL-control CONTROLLED encode gate — the mirror of `gcMulEncodeGate` at the wider controlled
    width, reusing the SAME (uncontrolled, T-free) encode adapters and the CONTROLLED inner multiplier
    `cGcMulInPlace`. -/
def cGcMulEncodeGateControlledLocal (w bits a ainv N numWin : Nat) : EGate :=
  EGate.seq (EGate.base (gcEncodeIn w bits numWin))
    (EGate.seq (cGcMulInPlace w bits a ainv N numWin)
      (EGate.base (gcEncodeOut w bits numWin)))

/-! ## §3. ★ THE ENCODE-IN SEMANTIC BRIDGE ★ — `gcEncodeIn` maps the encoded input to `CGCInv`. -/

/-- **★ CONTROLLED ENCODE-IN ★** — the (uncontrolled, T-free) `gcEncodeIn` adapter maps the CONTROLLED
    encoded input `cGcEncodedState x cval` to a clean internal `CGCInv x 0 cval` state: the data moves
    into the y-register, the Babbush root is set, the accumulator/flag/AND-ancillas are clean, and the
    preset local control + clean source register are carried through untouched (pure frame). -/
theorem cGcEncodeIn_CGCInv (w n a numWin x cval : Nat)
    (hbw : numWin * w = n + 1) (hx2 : x < 2 ^ (n + 1)) :
    CGCInv w (n + 1) numWin x 0 cval
      (EGate.applyNat (EGate.base (gcEncodeIn w (n + 1) numWin))
        (cGcEncodedState w (n + 1) numWin x cval)) := by
  set bits := n + 1 with hbits
  have hgcanc_pos : 0 < gcAnc w bits := by simp only [gcAnc]; omega
  have hcganc_pos : 0 < cGcAnc w bits := by simp only [cGcAnc]; omega
  set cLC := cGcLocalCtrl w bits numWin with hcLC
  set v := decide (cval = 1) with hvdef
  set e0 := encodeDataZeroAnc bits (cGcAnc w bits) x with he0
  -- unfold the state to `update e0 cLC v`
  simp only [cGcEncodedState, ← he0, ← hcLC, ← hvdef]
  -- `gcEncodeIn` is well-typed at `cLC = bits + gcAnc`
  have hwt : Gate.WellTyped cLC (gcEncodeIn w bits numWin) := by
    apply gcEncodeIn_wellTyped w n numWin cLC hbw
    simp only [hcLC, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, hbw]; omega
  -- stripping the local-control update on every wire `gcEncodeIn` reads (`< cLC`)
  have hstrip : ∀ p, p < cLC →
      Gate.applyNat (gcEncodeIn w bits numWin) (update e0 cLC v) p
        = Gate.applyNat (gcEncodeIn w bits numWin) e0 p :=
    fun p hp => Gate.applyNat_congr hwt (update e0 cLC v) e0
      (fun i hi => update_neq e0 cLC i v (by omega)) p hp
  -- `cLC = bits + gcAnc`, used by the two `gcEncodeIn_frame` obligations
  have hcLCeq : cLC = bits + gcAnc w bits := by
    simp only [hcLC, cGcLocalCtrl, gcCtrl, gcAnc, gcYBase, adder_n_qubits, hbw]; omega
  refine ⟨?_, ?_, ?_⟩
  · -- (A) GCInv, via `GCInv_congr_below` back onto the un-updated encoding + `gcEncodeIn_GCInv`
    refine GCInv_congr_below w bits numWin x 0
      (EGate.applyNat (EGate.base (gcEncodeIn w bits numWin)) e0)
      (EGate.applyNat (EGate.base (gcEncodeIn w bits numWin)) (update e0 cLC v))
      (fun q hq => (hstrip q hq).symm) ?_
    have hgi := gcEncodeIn_GCInv w n a numWin x hbw hx2
    rw [he0, encodeDataZeroAnc_width_irrel bits (cGcAnc w bits) (gcAnc w bits) x hx2 hcganc_pos hgcanc_pos]
    exact hgi
  · -- (B) local control: `gcEncodeIn` frames `cLC`, then `update_eq`
    have hframe := gcEncodeIn_frame w n numWin hbw (update e0 cLC v) cLC (by rw [hcLCeq])
    rw [show EGate.applyNat (EGate.base (gcEncodeIn w bits numWin)) (update e0 cLC v) cLC
          = EGate.applyNat (EGate.base (gcEncodeIn w bits numWin)) (update e0 cLC v) cLC from rfl,
        hframe, update_eq]
  · -- (C) source register clean: `gcEncodeIn` frames each source wire, then `update_neq` + encoding is 0
    intro i hi
    have hsrc_ge : bits + gcAnc w bits ≤ srcA_idx cLC i := by
      simp only [srcA_idx, hcLC, cGcLocalCtrl, gcCtrl, gcAnc, gcYBase, adder_n_qubits, hbw]; omega
    have hsrc_ne : srcA_idx cLC i ≠ cLC := by simp only [srcA_idx]; omega
    have hsrc_band : ∃ j, j < cGcAnc w bits ∧ srcA_idx cLC i = bits + j := by
      refine ⟨srcA_idx cLC i - bits, ?_, by omega⟩
      simp only [srcA_idx, hcLC, cGcLocalCtrl, gcCtrl, cGcAnc, gcYBase, adder_n_qubits, hbw] at *; omega
    obtain ⟨j, hj, hpj⟩ := hsrc_band
    have hframe := gcEncodeIn_frame w n numWin hbw (update e0 cLC v) (srcA_idx cLC i) hsrc_ge
    rw [hframe, update_neq e0 cLC _ v hsrc_ne, he0, hpj]
    exact encodeDataZeroAnc_anc hx2 hj

/-! ## §3½. The controlled in-place multiplier FRAMES wires above `bits + cGcAnc`.
    (The companion of `gcMulInPlace_frame`; needed to discharge the OOB wires of the round-trip.) -/

/-- `cGcSwap` frames every wire `≥ bits + cGcAnc` (case on the local control: OFF ⟹ full identity,
    ON ⟹ the Fredkin cascade only touches `target_idx`/y-register wires). -/
theorem cGcSwap_frame (w n numWin : Nat) (hbw : numWin * w = n + 1) (g : Nat → Bool) (p : Nat)
    (hp : (n + 1) + cGcAnc w (n + 1) ≤ p) :
    EGate.applyNat (EGate.base (cGcSwap w (n + 1) numWin)) g p = g p := by
  have hu : ∀ i, i < n + 1 → cGcLocalCtrl w (n + 1) numWin ≠ target_idx i := fun i hi => by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, target_idx, adder_n_qubits]; omega
  have hv : ∀ i, i < n + 1 → cGcLocalCtrl w (n + 1) numWin ≠ gcYBase (n + 1) + i := fun i hi => by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase]; omega
  have huv : ∀ i k, i < n + 1 → k < n + 1 → target_idx i ≠ gcYBase (n + 1) + k := fun i k _ _ => by
    simp only [target_idx, gcYBase, adder_n_qubits]; omega
  have hpu : ∀ i, i < n + 1 → p ≠ target_idx i := fun i hi => by
    simp only [target_idx, cGcAnc] at hp ⊢; omega
  have hpv : ∀ i, i < n + 1 → p ≠ gcYBase (n + 1) + i := fun i hi => by
    simp only [gcYBase, cGcAnc, adder_n_qubits] at hp ⊢; omega
  show Gate.applyNat (cSwapCascade (cGcLocalCtrl w (n + 1) numWin) target_idx
    (fun k => gcYBase (n + 1) + k) (n + 1)) g p = g p
  by_cases hc : g (cGcLocalCtrl w (n + 1) numWin) = true
  · have hu_inj : ∀ i k, i < n + 1 → k < n + 1 → target_idx i = target_idx k → i = k :=
      fun i k _ _ h => by simp only [target_idx] at h; omega
    have hv_inj : ∀ i k, i < n + 1 → k < n + 1 → gcYBase (n + 1) + i = gcYBase (n + 1) + k → i = k :=
      fun i k _ _ h => by omega
    obtain ⟨_, _, hfr⟩ := cSwapCascade_true (cGcLocalCtrl w (n + 1) numWin) target_idx
      (fun k => gcYBase (n + 1) + k) g hc (n + 1) hu hv hu_inj hv_inj huv
    exact hfr p (fun i hi => ⟨hpu i hi, hpv i hi⟩)
  · have hc' : g (cGcLocalCtrl w (n + 1) numWin) = false := Bool.not_eq_true _ ▸ hc
    rw [cSwapCascade_false (cGcLocalCtrl w (n + 1) numWin) target_idx (fun k => gcYBase (n + 1) + k) g hc'
      (n + 1) hu hv (fun i hi => huv i i hi hi)]

/-- One controlled window step `cGcStep` frames every wire `≥ bits + cGcAnc`: both Babbush reads
    (`unaryQROMPos_frame`) and the controlled keystone (`cGidneyModAddRegMeasured_frame_ge`). -/
theorem cGcStep_frame (w n a N numWin j : Nat) (hbw : numWin * w = n + 1) (f : Nat → Bool) (p : Nat)
    (hp : (n + 1) + cGcAnc w (n + 1) ≤ p) :
    EGate.applyNat (cGcStep w (n + 1) a N numWin j) f p = f p := by
  have hpos : ∀ k, k < (n + 1) + 1 → p ≠ srcA_idx (cGcLocalCtrl w (n + 1) numWin) k := by
    intro k hk
    simp only [srcA_idx, cGcLocalCtrl, gcCtrl, cGcAnc, gcYBase, adder_n_qubits, hbw] at hp ⊢; omega
  have hanc : ∀ i, i < w → p ≠ gcCAnc w (n + 1) numWin i := by
    intro i hi; simp only [gcCAnc, cGcAnc, gcYBase, adder_n_qubits, hbw] at hp ⊢; omega
  have hk_ge : adder_n_qubits (n + 2) + 1 ≤ p := by
    simp only [cGcAnc, adder_n_qubits] at hp ⊢; omega
  show EGate.applyNat
      (unaryQROMPos (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
        (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) ((n + 1) + 1) (biasedTableValue a N (n + 1) w j) w
        (gcCtrl w (n + 1) numWin) 0)
      (EGate.applyNat (cGidneyModAddRegMeasured (n + 1) N (cGcLocalCtrl w (n + 1) numWin))
        (EGate.applyNat
          (unaryQROMPos (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) ((n + 1) + 1) (biasedTableValue a N (n + 1) w j) w
            (gcCtrl w (n + 1) numWin) 0) f)) p = f p
  rw [unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
        (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) ((n + 1) + 1) (biasedTableValue a N (n + 1) w j) w
        (gcCtrl w (n + 1) numWin) 0 _ p hpos hanc,
      cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin) p hk_ge _,
      unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
        (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) ((n + 1) + 1) (biasedTableValue a N (n + 1) w j) w
        (gcCtrl w (n + 1) numWin) 0 f p hpos hanc]

/-- The folded controlled multiply-add `cGcMulN … m` frames every wire `≥ bits + cGcAnc`. -/
theorem cGcMulN_frame (w n a N numWin : Nat) (hbw : numWin * w = n + 1) (f : Nat → Bool) (p : Nat)
    (hp : (n + 1) + cGcAnc w (n + 1) ≤ p) :
    ∀ m, EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f p = f p := by
  intro m
  induction m with
  | zero => simp only [cGcMulN, List.range_zero, List.foldl_nil]; rfl
  | succ m ih =>
    have hunfold : cGcMulN w (n + 1) a N numWin (m + 1)
        = EGate.seq (cGcMulN w (n + 1) a N numWin m) (cGcStep w (n + 1) a N numWin m) := by
      unfold cGcMulN; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hunfold]
    show EGate.applyNat (cGcStep w (n + 1) a N numWin m)
      (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f) p = f p
    rw [cGcStep_frame w n a N numWin m hbw _ p hp, ih]

/-- **★ `cGcMulInPlace` FRAMES wires above `bits + cGcAnc` ★** — companion of `gcMulInPlace_frame`. -/
theorem cGcMulInPlace_frame (w n a ainv N numWin : Nat) (hbw : numWin * w = n + 1)
    (f : Nat → Bool) (p : Nat) (hp : (n + 1) + cGcAnc w (n + 1) ≤ p) :
    EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin) f p = f p := by
  show EGate.applyNat (cGcMulN w (n + 1) (N - ainv) N numWin numWin)
    (EGate.applyNat (EGate.base (cGcSwap w (n + 1) numWin))
      (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f)) p = f p
  rw [cGcMulN_frame w n (N - ainv) N numWin hbw _ p hp numWin,
      cGcSwap_frame w n numWin hbw _ p hp,
      cGcMulN_frame w n a N numWin hbw f p hp numWin]

/-! ## §4. WellTypedAt + the exact (CONSERVATIVE) Toffoli count on the controlled encode gate. -/

/-- **Well-typedness** of the controlled encode gate at `dim ≥ 5·(n+1)+w+9 = bits + cGcAnc` — the
    encode adapters only need `4·(n+1)+w+7 ≤ dim`, the inner multiplier the full width. -/
theorem cGcMulEncodeGateControlledLocal_wellTypedAt (w n a ainv N numWin dim : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    EGate.WellTypedAt dim (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin) := by
  refine ⟨?_, ?_, ?_⟩
  · show Gate.WellTyped dim (gcEncodeIn w (n + 1) numWin)
    exact gcEncodeIn_wellTyped w n numWin dim hbw (by omega)
  · exact cGcMulInPlace_wellTypedAt w n a ainv N numWin dim hbw hdim
  · show Gate.WellTyped dim (gcEncodeOut w (n + 1) numWin)
    exact gcEncodeOut_wellTyped w n numWin dim hbw (by omega)

/-- Canonical dimension `bits + cGcAnc w bits`. -/
theorem cGcMulEncodeGateControlledLocal_wellTypedAt_canonical (w n a ainv N numWin : Nat)
    (hbw : numWin * w = n + 1) :
    EGate.WellTypedAt ((n + 1) + cGcAnc w (n + 1))
      (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin) := by
  apply cGcMulEncodeGateControlledLocal_wellTypedAt w n a ainv N numWin _ hbw
  simp only [cGcAnc]; omega

/-- **★ THE CONTROLLED ENCODE-GATE TOFFOLI COUNT ★** — `2·numWin·(2·(2^w−1)+3·(bits+1)) + bits`,
    identical to `cGcMulInPlace` (the encode adapters `gcEncodeIn`/`gcEncodeOut` are T-free).
    CONSERVATIVE (two lookups per window; NOT the paper's single-lookup accounting). -/
theorem toffoli_cGcMulEncodeGateControlledLocal (w n a ainv N numWin : Nat) :
    EGate.toffoli (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
      = 2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n + 2))) + (n + 1) := by
  have htc : EGate.tcount (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
      = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1) := by
    show EGate.tcount (EGate.base (gcEncodeIn w (n + 1) numWin))
        + (EGate.tcount (cGcMulInPlace w (n + 1) a ainv N numWin)
          + EGate.tcount (EGate.base (gcEncodeOut w (n + 1) numWin)))
      = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1)
    have hin : EGate.tcount (EGate.base (gcEncodeIn w (n + 1) numWin)) = 0 := by
      show Gate.tcount (gcEncodeIn w (n + 1) numWin) = 0
      show Gate.tcount (Gate.seq (swapCascade (fun k => (n + 1) - 1 - k)
          (fun k => gcYBase (n + 1) + k) (n + 1)) (Gate.X (gcCtrl w (n + 1) numWin))) = 0
      show Gate.tcount (swapCascade (fun k => (n + 1) - 1 - k) (fun k => gcYBase (n + 1) + k) (n + 1))
          + Gate.tcount (Gate.X (gcCtrl w (n + 1) numWin)) = 0
      rw [tcount_swapCascade]; rfl
    have hout : EGate.tcount (EGate.base (gcEncodeOut w (n + 1) numWin)) = 0 := by
      show Gate.tcount (gcEncodeOut w (n + 1) numWin) = 0
      show Gate.tcount (Gate.seq (Gate.X (gcCtrl w (n + 1) numWin))
          (swapCascade (fun k => (n + 1) - 1 - k) (fun k => gcYBase (n + 1) + k) (n + 1))) = 0
      show Gate.tcount (Gate.X (gcCtrl w (n + 1) numWin))
          + Gate.tcount (swapCascade (fun k => (n + 1) - 1 - k) (fun k => gcYBase (n + 1) + k) (n + 1)) = 0
      rw [tcount_swapCascade]; rfl
    have hmip : EGate.tcount (cGcMulInPlace w (n + 1) a ainv N numWin)
        = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1) := by
      show EGate.tcount (cGcMulN w (n + 1) a N numWin numWin)
          + EGate.tcount (EGate.base (cGcSwap w (n + 1) numWin))
          + EGate.tcount (cGcMulN w (n + 1) (N - ainv) N numWin numWin)
        = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1)
      have hsw : EGate.tcount (EGate.base (cGcSwap w (n + 1) numWin)) = 7 * (n + 1) := by
        show Gate.tcount (cSwapCascade (cGcLocalCtrl w (n + 1) numWin) target_idx
          (fun k => gcYBase (n + 1) + k) (n + 1)) = 7 * (n + 1)
        rw [tcount_cSwapCascade]
      rw [tcount_cGcMulN, tcount_cGcMulN, hsw]; ring
    rw [hin, hout, hmip]; ring
  unfold EGate.toffoli
  rw [htc, show 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1)
        = (2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n + 2))) + (n + 1)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-! ## §5. ★ THE CONTROLLED ENCODE ROUND-TRIP VALUE ★ — `x ↦ (a·x) mod N` (control 1) / exact identity
    (control 0), on the canonical CONTROLLED encoding.

  The encode-OUT round-trip: from a clean post-multiply `CGCInv Y 0 cval` internal state (the output of
  `gcEncodeIn ; cGcMulInPlace`), `gcEncodeOut` reconstructs exactly `cGcEncodedState Y cval`.  Mirrors
  `gcMulEncodeGate_apply`'s inlined encode-out tail, with the three extra CONTROLLED bands: the preset
  local control (carried through, `CGCInv`'s 2nd field), the clean source register (`CGCInv`'s 3rd
  field), and the OOB wires above `bits + cGcAnc` (framed via `cGcMulInPlace_frame`). -/
private theorem encodeOut_roundtrip (w n a ainv N numWin X Y cval : Nat)
    (hbw : numWin * w = n + 1) (_hX2 : X < 2 ^ (n + 1)) (hY2 : Y < 2 ^ (n + 1))
    (h2 : CGCInv w (n + 1) numWin Y 0 cval
      (EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin)
        (EGate.applyNat (EGate.base (gcEncodeIn w (n + 1) numWin))
          (cGcEncodedState w (n + 1) numWin X cval)))) :
    EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
        (cGcEncodedState w (n + 1) numWin X cval)
      = cGcEncodedState w (n + 1) numWin Y cval := by
  set bits := n + 1 with hbits
  set g2 := EGate.applyNat (cGcMulInPlace w bits a ainv N numWin)
    (EGate.applyNat (EGate.base (gcEncodeIn w bits numWin)) (cGcEncodedState w bits numWin X cval))
    with hg2def
  obtain ⟨⟨hblock, hflag, hy, hancc, hctrl⟩, hlc, hsrc⟩ := h2
  have hcganc_pos : 0 < cGcAnc w bits := by simp only [cGcAnc]; omega
  have hYbase_eq : gcYBase bits = 3 * bits + 6 := by simp only [gcYBase, adder_n_qubits]; ring
  have hctrl_eq : gcCtrl w bits numWin = 4 * bits + w + 6 := by
    simp only [gcCtrl, gcYBase, adder_n_qubits, hbw]; omega
  have hcanc_eq : ∀ i, gcCAnc w bits numWin i = 4 * bits + 6 + i := by
    intro i; simp only [gcCAnc, gcYBase, adder_n_qubits, hbw]; omega
  have hflag_eq : gcFlag bits = 3 * bits + 5 := by simp only [gcFlag, adder_n_qubits]; ring
  have hcLC_eq : cGcLocalCtrl w bits numWin = 4 * bits + w + 7 := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, hbw]; omega
  have hu_inj : ∀ i k, i < bits → k < bits → i ≠ k → (bits - 1 - i) ≠ (bits - 1 - k) := by
    intro i k hi hk hik; omega
  have hv_inj : ∀ i k, i < bits → k < bits → i ≠ k → gcYBase bits + i ≠ gcYBase bits + k := by
    intro i k _ _ hik; omega
  have huv : ∀ i k, i < bits → k < bits → (bits - 1 - i) ≠ gcYBase bits + k := by
    intro i k hi _; simp only [gcYBase, adder_n_qubits]; omega
  set g2' := Gate.applyNat (Gate.X (gcCtrl w bits numWin)) g2 with hg2'def
  obtain ⟨hsw_uv, hsw_vu, hsw_frame⟩ :=
    swapCascade_apply (fun k => bits - 1 - k) (fun k => gcYBase bits + k) bits g2' hu_inj hv_inj huv
  set swapG := swapCascade (fun k => bits - 1 - k) (fun k => gcYBase bits + k) bits with hswapG
  have hg2'_off : ∀ q, q ≠ gcCtrl w bits numWin → g2' q = g2 q := by
    intro q hq; rw [hg2'def, Gate.applyNat_X, update_neq _ _ _ _ hq]
  have hLHS : EGate.applyNat (cGcMulEncodeGateControlledLocal w bits a ainv N numWin)
      (cGcEncodedState w bits numWin X cval) = Gate.applyNat swapG g2' := by
    show Gate.applyNat (Gate.seq (Gate.X (gcCtrl w bits numWin)) swapG) g2 = Gate.applyNat swapG g2'
    rw [Gate.applyNat_seq]
  rw [hLHS]
  funext p
  simp only [cGcEncodedState]
  by_cases hpb : p < bits
  · -- DATA band: the y-register product returns to the data wires
    have hkb : bits - 1 - p < bits := by omega
    have hh := hsw_uv (bits - 1 - p) hkb
    have huq : (bits - 1 - (bits - 1 - p)) = p := by omega
    rw [huq] at hh
    have hne : p ≠ cGcLocalCtrl w bits numWin := by rw [hcLC_eq]; omega
    rw [update_neq _ _ _ _ hne, encodeDataZeroAnc_data hY2 hpb, hh]
    have hne2 : gcYBase bits + (bits - 1 - p) ≠ gcCtrl w bits numWin := by rw [hYbase_eq, hctrl_eq]; omega
    rw [hg2'_off _ hne2, hy (bits - 1 - p) (by rw [hbw]; omega),
        VerifiedShor.Windowed.nat_to_funbool_eq_testBit]
  · by_cases hpl : p = cGcLocalCtrl w bits numWin
    · -- LOCAL control: framed by gcEncodeOut, carried from CGCInv's 2nd field
      rw [hpl, update_eq]
      rw [hsw_frame (cGcLocalCtrl w bits numWin) (by
        intro i hi; exact ⟨by rw [hcLC_eq]; omega, by rw [hcLC_eq, hYbase_eq]; omega⟩)]
      have hne : cGcLocalCtrl w bits numWin ≠ gcCtrl w bits numWin := by rw [hcLC_eq, hctrl_eq]; omega
      rw [hg2'_off _ hne, hlc]
    · -- REST (p ≥ bits, p ≠ cLC): everything is clean/false
      rw [update_neq _ _ _ _ hpl]
      have hRHS : encodeDataZeroAnc bits (cGcAnc w bits) Y p = false := by
        by_cases hpo : p < bits + cGcAnc w bits
        · obtain ⟨jj, hjj, hpjj⟩ : ∃ jj, jj < cGcAnc w bits ∧ p = bits + jj :=
            ⟨p - bits, by omega, by omega⟩
          rw [hpjj]; exact encodeDataZeroAnc_anc hY2 hjj
        · exact encodeDataZeroAnc_oob hcganc_pos (by omega)
      rw [hRHS]
      by_cases hpv : ∃ k, k < bits ∧ p = gcYBase bits + k
      · -- a y-register slot: the GCInv accumulator block is 0
        obtain ⟨k, hk, hpk⟩ := hpv
        rw [hpk, hsw_vu k hk]
        have hne : (bits - 1 - k) ≠ gcCtrl w bits numWin := by rw [hctrl_eq]; omega
        rw [hg2'_off _ hne, hblock (bits - 1 - k) (by simp only [adder_n_qubits]; omega),
            adder_input_F_zero]
      · have hpv' : ∀ k, k < bits → p ≠ gcYBase bits + k := fun k hk hc => hpv ⟨k, hk, hc⟩
        rw [hsw_frame p (fun i hi => ⟨by omega, hpv' i hi⟩)]
        by_cases hpc : p = gcCtrl w bits numWin
        · rw [hpc, hg2'def, Gate.applyNat_X, update_eq, hctrl, Bool.not_true]
        · rw [hg2'_off p hpc]
          by_cases hpblk : p < 3 * bits + 5
          · rw [hblock p (by simp only [adder_n_qubits]; omega), adder_input_F_zero]
          · by_cases hpf : p = gcFlag bits
            · rw [hpf, hflag]
            · -- p is above the flag, not a block/y-slot/gcCtrl wire ⟹ `4·bits+6 ≤ p`
              have hp_ge6 : 3 * bits + 6 ≤ p := by rw [hflag_eq] at hpf; omega
              have hpge2 : 4 * bits + 6 ≤ p := by
                by_contra hlt
                rw [not_le] at hlt
                exact hpv' (p - (3 * bits + 6)) (by omega) (by rw [hYbase_eq]; omega)
              by_cases hpganc : p < bits + gcAnc w bits
              · -- the Babbush AND-ancilla band `gcCAnc`
                have hi : p - (4 * bits + 6) < w := by
                  simp only [gcAnc] at hpganc; rw [hctrl_eq] at hpc; omega
                have hpeq : p = gcCAnc w bits numWin (p - (4 * bits + 6)) := by rw [hcanc_eq]; omega
                rw [hpeq, hancc (p - (4 * bits + 6)) hi]
              · by_cases hpsrc : p < bits + cGcAnc w bits
                · -- the SOURCE register (`CGCInv`'s 3rd field is clean)
                  have hp_lo : 4 * bits + w + 8 ≤ p := by
                    simp only [gcAnc] at hpganc; rw [hcLC_eq] at hpl; omega
                  have hp_hi : p < 5 * bits + w + 9 := by simp only [cGcAnc] at hpsrc; omega
                  have hi : p - (cGcLocalCtrl w bits numWin + 1) < bits + 1 := by rw [hcLC_eq]; omega
                  have hpeq : p = srcA_idx (cGcLocalCtrl w bits numWin)
                      (p - (cGcLocalCtrl w bits numWin + 1)) := by
                    simp only [srcA_idx]; rw [hcLC_eq]; omega
                  rw [hpeq, hsrc (p - (cGcLocalCtrl w bits numWin + 1)) hi]
                · -- OOB (`p ≥ bits + cGcAnc`): framed all the way back to the encoding, which is 0
                  have hp_oob : bits + cGcAnc w bits ≤ p := not_lt.mp hpsrc
                  have hp_oobc : (n + 1) + cGcAnc w (n + 1) ≤ p := by rw [← hbits]; exact hp_oob
                  have hp_oobg : (n + 1) + gcAnc w (n + 1) ≤ p := by
                    simp only [gcAnc]; simp only [cGcAnc] at hp_oobc; omega
                  rw [hg2def, cGcMulInPlace_frame w n a ainv N numWin hbw _ p hp_oobc,
                      gcEncodeIn_frame w n numWin hbw _ p hp_oobg]
                  simp only [cGcEncodedState]
                  rw [update_neq _ _ _ _ hpl]
                  exact encodeDataZeroAnc_oob hcganc_pos hp_oob

/-- **★ CONTROL-TRUE ENCODED VALUE ★** — on the CONTROLLED encoding with the local control preset to 1,
    the controlled encode gate computes `x ↦ (a·x) mod N` EXACTLY (full basis-state function equality). -/
theorem cGcMulEncodeGateControlledLocal_apply_true (w n a ainv N numWin x : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hx : x < N) (hainv : ainv < N) (h_inv : a * ainv % N = 1) :
    EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
        (cGcEncodedState w (n + 1) numWin x 1)
      = cGcEncodedState w (n + 1) numWin ((a * x) % N) 1 := by
  have hxlt2 : x < 2 ^ (n + 1) := lt_of_lt_of_le hx hN2
  have hPlt2 : (a * x) % N < 2 ^ (n + 1) := lt_of_lt_of_le (Nat.mod_lt _ hN) hN2
  have h1 := cGcEncodeIn_CGCInv w n a numWin x 1 hbw hxlt2
  have h2 := cGcMulInPlace_true w n a ainv N numWin x hw hN hN2 hbw hx hainv h_inv _ h1
  exact encodeOut_roundtrip w n a ainv N numWin x ((a * x) % N) 1 hbw hxlt2 hPlt2 h2

/-- **★ CONTROL-FALSE ENCODED IDENTITY ★** — on the CONTROLLED encoding with the local control preset
    to 0, the controlled encode gate is the EXACT identity `cGcEncodedState x 0 ↦ cGcEncodedState x 0`
    (full basis-state function equality).  This is obtained via `cGcMulInPlace`'s INVARIANT preservation
    (`cGcMulInPlace_false`, value stays `x`) + the encode round-trip — NOT a raw `applyNat … g = g`. -/
theorem cGcMulEncodeGateControlledLocal_apply_false (w n a ainv N numWin x : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hx : x < N) :
    EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
        (cGcEncodedState w (n + 1) numWin x 0)
      = cGcEncodedState w (n + 1) numWin x 0 := by
  have hxlt2 : x < 2 ^ (n + 1) := lt_of_lt_of_le hx hN2
  have h1 := cGcEncodeIn_CGCInv w n a numWin x 0 hbw hxlt2
  have h2 := cGcMulInPlace_false w n a ainv N numWin x hw hN hN2 hbw _ h1
  exact encodeOut_roundtrip w n a ainv N numWin x x 0 hbw hxlt2 hxlt2 h2

end FormalRV.Shor.GidneyControlledEncode

-- ✅ width-irrelevance of the canonical encoding + the GCInv congruence:
#verify_clean FormalRV.Shor.GidneyControlledEncode.encodeDataZeroAnc_width_irrel
#verify_clean FormalRV.Shor.GidneyControlledEncode.GCInv_congr_below
-- ✅ ★ the CONTROLLED encode-IN semantic bridge ★ (encoded input → clean CGCInv internal state):
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcEncodeIn_CGCInv
-- ✅ WellTypedAt (+ canonical) and the exact CONSERVATIVE Toffoli count on the controlled encode gate:
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcMulEncodeGateControlledLocal_wellTypedAt
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcMulEncodeGateControlledLocal_wellTypedAt_canonical
#verify_clean FormalRV.Shor.GidneyControlledEncode.toffoli_cGcMulEncodeGateControlledLocal
-- ✅ the frame tower: `cGcMulInPlace` (and its parts) frames every wire above `bits + cGcAnc`:
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcSwap_frame
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcStep_frame
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcMulN_frame
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcMulInPlace_frame
-- ✅ ★ THE CONTROLLED ENCODE ROUND-TRIP VALUE ★ (control-1 multiply / control-0 EXACT identity):
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcMulEncodeGateControlledLocal_apply_true
#verify_clean FormalRV.Shor.GidneyControlledEncode.cGcMulEncodeGateControlledLocal_apply_false
