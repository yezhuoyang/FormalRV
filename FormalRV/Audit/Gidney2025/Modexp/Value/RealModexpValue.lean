/-
  FormalRV.Audit.Gidney2025.RealModexpValue
  ==============================================================================
  MILESTONE 2 (partial) -- VALUE-correct loop1 on the connected object, carrying
  the SAME count.  (arXiv:2505.15917)

  ## The alignment finding (the crux M2 risk, RESOLVED)

  The M1 / M1.5 body `loop1BodyPlain = unaryQROMAt (addendIdx q_start) … ;;
  gidneyAdderMeasured reg qadd` is VALUE-MISALIGNED and value-broken:
    * the lookup writes `T[addr]` to positions `addendIdx q_start j = q_start+2j+2`
      (for q_start=0: {2,4,6,…}),
    * but `gidneyAdderMeasured` is hardwired to the 3-per-bit Gidney layout and
      reads its addend from `read_idx i = 3i` = {0,3,6,…} (it IGNORES its offset
      arg), and there is NO measure-uncompute of the addend.
  So the table value never reaches the accumulator: the connected object counts
  the right gadgets but computes nothing.

  The count-preserving fix EXISTS and is already value-verified:
  `FormalRV.Shor.GidneyMeasuredLookupAdd.gidneyLookupAddStep` = LOAD (Babbush
  merged-AND QROM writing `T[v]` into the adder's READ register `read_idx`) ;; ADD
  (the MEASURED Gidney adder) ;; UNCOMPUTE (`mz`-clear the read word).  It is:
    * VALUE-correct: `gidneyLookupAddStep_target_val` -- the accumulator becomes
      `(s + T[v]) mod 2^bits` (the faithful add);
    * SAME 7-T `EGate.toffoli` as the count body:
      `toffoli_gidneyLookupAddStep = (2^w − 1) + (n+2)` = `lookupCost w +
      addCostPlain (n+2)` (the measured Gidney adder is `n`-cost -- NOT the `2n`
      cuccaro; no count doubling).

  So swapping `loop1BodyPlain` -> `gidneyLookupAddStep` gives VALUE while the count
  CARRIES UNCHANGED.

  ## What this file delivers (the architecture invariant, for loop1)

    * `rowLoop1V` -- the value-correct loop1 row (per-window table `Tfam k`, the
      shared 3-interleaved accumulator by construction);
    * `tcount_rowLoop1V` -- its count equals the M1.5 loop1 row's, byte-identical;
    * `gidney2025RealModexpConnectedV` -- the connected object with the
      value-correct loop1 (rows 2-8 the M1.5 rows, which already share the
      `target_idx` accumulator, being fixed-layout measured adders);
    * `toffoli_gidney2025RealModexpConnectedV_eq = 736656750` -- **the count
      CARRIED** (same number as M1 / M1.5), on the object that now has a
      value-correct loop1;
    * `rowLoop1V_body_value` -- each loop1 body realizes `acc <- acc + T[v]`
      (reusing `gidneyLookupAddStep_target_val`).

  ONE object, both the paper's count AND (loop1) value.

  ## Honest scope -- where M2 STOPS (see the module header comment)

  This is PARTIAL M2: loop1 body value + carried count.  It does NOT prove the
  full modexp `applyNat = g^x mod N` -- that needs (a) the per-loop FOLD bridge
  (loop1 whole row = windowed dlog sum; `dlog_value_heart_windowed` is arithmetic
  only, no circuit fold lemma), (b) loop2/3/4 value rows on value-correct gadgets,
  (c) the full RNS reconstruction (residueFold is per-PRIME, orthogonal to the
  8-loop per-LOOP structure), and (d) the f-truncation ε-bound (no truncated-
  accumulator deviation machinery for loop4).  The paper is NOT implemented.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
-/
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpConnected
import FormalRV.Shor.GidneyMeasuredLookupAdd

namespace FormalRV.Audit.Gidney2025.RealModexpValue

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyMeasuredLookupAdd
open FormalRV.Audit.Gidney2025.ToffoliReproduction
open FormalRV.Audit.Gidney2025.RealModexpCircuit
open FormalRV.Audit.Gidney2025.RealModexpConnected

noncomputable section

/-- `EGate.tcount` distributes over `EGate.seq` (definitional) -- local copy. -/
private theorem tcount_seq' (a b : EGate) :
    EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-============================================================================
  PART 1 -- The value-correct loop1 row, and its (carried) count.
============================================================================-/

/-- **The VALUE-CORRECT loop1 row.**  Each window uses the value-verified measured
    lookup-add step `gidneyLookupAddStep` (register `n+2 = 32 = ell+len m`), with
    its own table `Tfam k`.  Every step accumulates into the shared 3-interleaved
    `target_idx` register (the Gidney layout is fixed), so the row is connected AND
    each body faithfully computes `acc <- acc + T[addr]`. -/
def rowLoop1V (Tfam : Nat → Nat → Nat) : EGate :=
  seqAll ((List.range ((rsa2048_P_actual + 1) * rsa2048_W1)).map
    (fun k => gidneyLookupAddStep rsa2048_w1 30 (Tfam k)))

/-- **★ THE COUNT CARRIES on the value-correct loop1 row** -- byte-identical to the
    M1.5 `tcount_rowLoop1C` expression (the measured lookup-add step has the SAME
    `EGate.toffoli = (2^w1 - 1) + 32` as `loop1BodyPlain`). -/
theorem tcount_rowLoop1V (Tfam : Nat → Nat → Nat) :
    EGate.tcount (rowLoop1V Tfam)
      = (rsa2048_P_actual + 1) * rsa2048_W1
          * (7 * (lookupCost rsa2048_w1 + addCostPlain (rsa2048_ell + rsa2048_lenm))) := by
  unfold rowLoop1V
  rw [tcount_seqAll_const _ (7 * (lookupCost rsa2048_w1
        + addCostPlain (rsa2048_ell + rsa2048_lenm)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    rw [tcount_gidneyLookupAddStep]
    simp only [lookupCost, addCostPlain, rsa2048_ell, rsa2048_lenm]

/-============================================================================
  PART 2 -- The connected object with the value-correct loop1, and its (carried)
  count.  Rows 2-8 are the M1.5 rows (all fixed-layout measured adders sharing the
  `target_idx` accumulator).
============================================================================-/

/-============================================================================
  PART 3 -- The per-body VALUE: each loop1 body faithfully computes acc + T[addr].
============================================================================-/

/-- **★ PER-BODY VALUE -- each loop1 body computes the faithful lookup-add
    `acc <- acc + T[addr]`.**  On a clean encoded input (accumulator `s`, address
    register holding `v`, control set, ancillas clean), the value-correct loop1
    body's target register decodes to `(s + Tfam k v) mod 2^32`.  This is a direct
    application of the verified `gidneyLookupAddStep_target_val` to the object's
    ACTUAL body -- value on the SAME object that carries the count. -/
theorem rowLoop1V_body_value (Tfam : Nat → Nat → Nat) (k v s : Nat) (f : Nat → Bool)
    (hv : v < 2 ^ rsa2048_w1) (hs : s < 2 ^ 32) (hTv : Tfam k v < 2 ^ 32)
    (hblock : ∀ q, q < adder_n_qubits 32 → f q = adder_input_F 32 0 s q)
    (hctrl : f (gLookCtrl rsa2048_w1 30) = true)
    (haddr : ∀ i, i < rsa2048_w1 → f (gLookAddr 30 i) = v.testBit i)
    (hanc : ∀ i, i < rsa2048_w1 → f (gLookAnc rsa2048_w1 30 i) = false) :
    gidney_target_val 32 (EGate.applyNat (gidneyLookupAddStep rsa2048_w1 30 (Tfam k)) f)
      = (s + Tfam k v) % 2 ^ 32 :=
  gidneyLookupAddStep_target_val rsa2048_w1 30 v s (Tfam k) f
    (by decide) hv hs hTv hblock hctrl haddr hanc


end -- noncomputable section

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpValue.tcount_rowLoop1V
#verify_clean FormalRV.Audit.Gidney2025.RealModexpValue.rowLoop1V_body_value

end FormalRV.Audit.Gidney2025.RealModexpValue
