import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivSlot

/-!
# The modular multiplication on words

`iqGcdMul` replays the recorded GCD backwards: after the loop of `CX` from the accumulator onto
the operand, it runs the groups from the last to the first, each between a fetch and
decompression of its six flags and their compression and store.  Every group but the first
runs three steps `iqGcdMulStep`, on the flag pairs from the last to the first; the first group
runs two steps and the swap of the two registers under its second flag.  Each step has its own
slot of `n + 2·kap + del + tau − 2` records, `3·nG − 1` slots in all.

* `mulGroupPart`: a group between the last and the first, as a part; `gcdMulPart`: the gadget,
  as a part; `gcdMulPart_w`: its records.
* `gcdMul_runs`: the run of `iqGcdMul` as written is the part `gcdMulPart`.
* `gcdMul_shaped`: from a clean word on which no step's wrap addition leaves a sign, the run
  is a run of releases that leaves the word of `gcdMulPart`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-- An expression of the program evaluated: by `simp`, with `omega` for what is left. -/
local macro "ev" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

/-! ## The parts -/

/-- **A group of the multiplication between the last and the first**, group `j`: its six flags
fetched and decompressed, three steps on the flag pairs from the last, the flags compressed and
stored. -/
def mulGroupPart (n kap del tau nFix K M uB wB zB aB bB j : Nat) : Part :=
  Part.after (fetchW M j uB wB zB) (Part.after (d6W zB)
    (Part.thenW
      (Part.iter (fun t ↦ mulPart tape n kap del tau (nFix + 1 - (3 * j + 2 - t)) K aB bB
        (zB + 4 - 2 * t) (zB + 5 - 2 * t)) 3)
      (fun R ↦ storeW M j uB wB zB (c6W zB R))))

theorem mulGroupPart_w (n kap del tau nFix K M uB wB zB aB bB j : Nat) :
    (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).w =
      3 * (n + 2 * kap + del + tau - 2) :=
  Part.iter_w 3 fun _ _ ↦ rfl

/-- **`iqGcdMul` as a part**: the loop of `CX` from the accumulator onto the operand, the last
group (three steps), the `nG − 2` groups between, then the first group (two steps and the swap
under its second flag). -/
def gcdMulPart (n kap del tau nFix K M nG uB wB zB aB bB : Nat) : Part :=
  Part.after (cxRegW bB aB n) (Part.after (fetchW M (nG - 1) uB wB zB) (Part.after (d6W zB)
    (Part.then (mulPart tape n kap del tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5))
      (Part.then
        (mulPart tape n kap del tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3))
        (Part.then (mulPart tape n kap del tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1))
          (Part.after (c6W zB) (Part.after (storeW M (nG - 1) uB wB zB)
            (Part.then
              (Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
                (nG - 1 - (1 + k))) (nG - 2))
              (Part.after (fetchW M 0 uB wB zB) (Part.after (d6W zB)
                (Part.then (mulPart tape n kap del tau (nFix - 1) K aB bB (zB + 4) (zB + 5))
                  (Part.thenW (mulPart tape n kap del tau nFix K aB bB (zB + 2) (zB + 3))
                    (fun R ↦ storeW M 0 uB wB zB
                      (c6W zB (cswapMW n (zB + 1) aB bB R)))))))))))))))

/-- The records of the groups of the multiplication between the last and the first. -/
theorem mulGroups_w (n kap del tau nFix K M nG uB wB zB aB bB : Nat) :
    (Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
      (nG - 1 - (1 + k))) (nG - 2)).w = (nG - 2) * (3 * (n + 2 * kap + del + tau - 2)) :=
  Part.iter_w (nG - 2) fun k _ ↦
    mulGroupPart_w tape n kap del tau nFix K M uB wB zB aB bB (nG - 1 - (1 + k))

/-- The change and the condition of a group do not read the tape. -/
theorem mulGroupPart_shape (tape' : Nat → Bool) (n kap del tau nFix K M uB wB zB aB bB j : Nat) :
    (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).X =
        (mulGroupPart tape' n kap del tau nFix K M uB wB zB aB bB j).X ∧
      (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).P =
        (mulGroupPart tape' n kap del tau nFix K M uB wB zB aB bB j).P := by
  obtain ⟨h1, h2⟩ := Part.iter_shape
    (S := fun t ↦ mulPart tape n kap del tau (nFix + 1 - (3 * j + 2 - t)) K aB bB (zB + 4 - 2 * t) (zB + 5 - 2 * t))
    (S' := fun t ↦ mulPart tape' n kap del tau (nFix + 1 - (3 * j + 2 - t)) K aB bB (zB + 4 - 2 * t) (zB + 5 - 2 * t)) (fun _ ↦ ⟨rfl, rfl⟩) 3
  unfold mulGroupPart
  simp only [Part.after, Part.thenW]
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- The change and the condition of the multiplication do not read the tape. -/
theorem gcdMulPart_shape (tape' : Nat → Bool) (n kap del tau nFix K M nG uB wB zB aB bB : Nat) :
    (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).X =
        (gcdMulPart tape' n kap del tau nFix K M nG uB wB zB aB bB).X ∧
      (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).P =
        (gcdMulPart tape' n kap del tau nFix K M nG uB wB zB aB bB).P := by
  obtain ⟨h1, h2⟩ := Part.iter_shape
    (S := fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB (nG - 1 - (1 + k)))
    (S' := fun k ↦ mulGroupPart tape' n kap del tau nFix K M uB wB zB aB bB (nG - 1 - (1 + k)))
    (fun _ ↦ mulGroupPart_shape tape tape' _ _ _ _ _ _ _ _ _ _ _ _ _) (nG - 2)
  unfold gcdMulPart
  simp only [Part.after, Part.then, Part.thenW]
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- The multiplication writes `3·nG − 1` slots of records. -/
theorem gcdMulPart_w (n kap del tau nFix K M nG uB wB zB aB bB : Nat) (hG : 2 ≤ nG) :
    (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).w =
      (3 * nG - 1) * (n + 2 * kap + del + tau - 2) := by
  show (n + 2 * kap + del + tau - 2) + ((n + 2 * kap + del + tau - 2) +
    ((n + 2 * kap + del + tau - 2) +
      ((Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
        (nG - 1 - (1 + k))) (nG - 2)).w +
        ((n + 2 * kap + del + tau - 2) + (n + 2 * kap + del + tau - 2))))) = _
  rw [mulGroups_w]
  obtain ⟨m, rfl⟩ : ∃ m, nG = m + 2 := ⟨nG - 2, by omega⟩
  rw [Nat.add_sub_cancel, show 3 * (m + 2) - 1 = 3 * m + 5 by omega]
  ring

/-! ## The run -/

set_option maxHeartbeats 4000000 in
/-- **`iqGcdMul` as written is the part `gcdMulPart`** from its record wire: on registers that
are apart (`L`), with the flag wires of every group inside the two flag registers (`hjM`) and
the top `tau` bits of the modulus equal (`hP`). -/
theorem gcdMul_runs (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del tau nFix K M nG uB wB zB aB bB cB cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, nFix, K, M, nG, uB, wB, zB, aB, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n) (hG : 2 ≤ nG)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (L : GDLay n M rw uB wB zB aB bB cB cb0 dim)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0) :
    Runs cB n cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 9) (.call "iqGcdMul" args (.gen x)) env W)
      (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdMul" = some d0 := ⟨_, rfl⟩
  refine Runs.congr (e := exec iqGadgets ae dim true tape (dp + 8) d0.body
    (d0.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) (fun u ↦ u)) ?_ fun t ↦ by
      rw [exec_call iqGadgets ae dim true tape (dp + 8) env W t hd0 (by decide) args x
        (Or.inl rfl), show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from
          funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  unfold gcdMulPart
  have hzLt := L.gg.zLt
  have hza := L.za
  have hzb := L.zb
  have hzR := L.gg.zR
  have hjL : (5 * (nG - 1) + 4) / 2 < M := hjM (nG - 1) (by omega)
  have hj0 : (5 * 0 + 4) / 2 < M := hjM 0 (by omega)
  -- the loop of `CX`, then the last group: fetch, decompress
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (cxRegW_offRec L.ar (by have := L.br; omega))
    (cxRegW_offRec L.ac (by have := L.bc; omega)).keep
    (cxReg_step ae dim tape (dp + 7) _ (fun u ↦ u) _ _ _ _ n bB aB ?_ ?_ ?_ L.aLt
      (by have := L.bLt; omega) (by have := L.ab; omega)) ?_
  · ev
  · intro k hk'; simp [nexpr_eval]
  · intro k hk'; simp [nexpr_eval]
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (fetchW_offRec hjL L.gg.uR L.gg.wR L.gg.zR) (fetchW_offRec hjL L.gg.uC L.gg.wC L.gg.zC).keep
    (L.gg.fetch_step ae tape (dp + 6) _ (fun u ↦ u) _ _ (nG - 1) ?_ ?_ hjL) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (d6W_offRec L.gg.zR) (d6W_offRec L.gg.zC).keep
    (L.gg.decompress_step ae tape (dp + 6) _ (fun u ↦ u) _ _ ?_ ?_) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  -- its three steps
  refine Runs.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (gcdMulStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau (nFix + 1 - (3 * nG - 1)) K
      aB bB cB (zB + 4) (zB + 5) cb rw cb0 ?_ ?_ hkap hk hdel hdw htau htn
      (L.step (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      (fun _ ↦ hP)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (gcdMulStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau (nFix + 1 - (3 * nG - 2)) K
      aB bB cB (zB + 2) (zB + 3) (cb + (n + 2 * kap + del + tau - 2)) rw cb0 ?_ ?_ hkap hk hdel
      hdw htau htn (L.step (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      (fun _ ↦ hP)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (Runs.at (gcdMulStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau
      (nFix + 1 - (3 * nG - 3)) K aB bB cB zB (zB + 1)
      (cb + 2 * (n + 2 * kap + del + tau - 2)) rw cb0 ?_ ?_ hkap hk hdel hdw htau htn
      (L.step (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      (fun _ ↦ hP)) ?_) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  · show cb + 2 * (n + 2 * kap + del + tau - 2) =
      cb + (n + 2 * kap + del + tau - 2) + (n + 2 * kap + del + tau - 2)
    omega
  -- compress and store
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (c6W_offRec L.gg.zR) (c6W_offRec L.gg.zC).keep
    (L.gg.compress_step ae tape (dp + 6) _ (fun u ↦ u) _ _ ?_ ?_) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (storeW_offRec hjL L.gg.uR L.gg.wR L.gg.zR) (storeW_offRec hjL L.gg.uC L.gg.wC L.gg.zC).keep
    (L.gg.store_step ae tape (dp + 6) _ (fun u ↦ u) _ _ (nG - 1) ?_ ?_ hjL) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  -- the groups between the last and the first
  refine Runs.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (Runs.forRange tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _ _ _ (nG - 2) 1 ?_ ?_
      (S := fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB (nG - 1 - (1 + k)))
      (w := 3 * (n + 2 * kap + del + tau - 2))
      (fun k _ ↦ mulGroupPart_w tape n kap del tau nFix K M uB wB zB aB bB (nG - 1 - (1 + k)))
      (fun k hk' ↦ ?_)) ?_
  · ev
  · ev
  · -- group `nG − 1 − (1 + k)`
    have hj1 : (5 * (nG - 1 - (1 + k)) + 4) / 2 < M := hjM (nG - 1 - (1 + k)) (by omega)
    unfold mulGroupPart
    refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
      (fetchW_offRec hj1 L.gg.uR L.gg.wR L.gg.zR)
      (fetchW_offRec hj1 L.gg.uC L.gg.wC L.gg.zC).keep
      (L.gg.fetch_step ae tape (dp + 6) _ (fun u ↦ u) _ _ (nG - 1 - (1 + k)) ?_ ?_ hj1) ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
      (d6W_offRec L.gg.zR) (d6W_offRec L.gg.zC).keep
      (L.gg.decompress_step ae tape (dp + 6) _ (fun u ↦ u) _ _ ?_ ?_) ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    refine Runs.execThenW tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
      (Runs.forRange tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _ _ _ 3 0 ?_ ?_
        (S := fun t ↦ mulPart tape n kap del tau
          (nFix + 1 - (3 * (nG - 1 - (1 + k)) + 2 - t)) K aB bB (zB + 4 - 2 * t)
          (zB + 5 - 2 * t))
        (w := n + 2 * kap + del + tau - 2) (fun _ _ ↦ rfl) (fun t ht ↦ ?_))
      ((storeW_offRec hj1 L.gg.uR L.gg.wR L.gg.zR).comp (c6W_offRec L.gg.zR))
      ((storeW_offRec hj1 L.gg.uC L.gg.wC L.gg.zC).comp (c6W_offRec L.gg.zC)).keep
      (WordStep.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
        (L.gg.compress_step ae tape (dp + 6) _ (fun u ↦ u) _ _ ?_ ?_)
        (L.gg.store_step ae tape (dp + 6) _ (fun u ↦ u) _ _ (nG - 1 - (1 + k)) ?_ ?_ hj1))
    · ev
    · ev
    · -- step `t` of the group
      refine Runs.at (gcdMulStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau
        (nFix + 1 - (3 * (nG - 1 - (1 + k)) + 2 - t)) K aB bB cB (zB + 4 - 2 * t)
        (zB + 5 - 2 * t) (cb + (3 * (1 + k) + t) * (n + 2 * kap + del + tau - 2)) rw cb0 ?_ ?_
        hkap hk hdel hdw htau htn (L.step (by omega) (by omega)) (by omega) (by omega)
        (by omega) (by omega) (fun _ ↦ hP)) ?_
      · ev
      · exact fun u ↦ idxVar_eval ae u _
      · show cb + (3 * (1 + k) + t) * (n + 2 * kap + del + tau - 2) =
          cb + (n + 2 * kap + del + tau - 2) + (n + 2 * kap + del + tau - 2) +
            (n + 2 * kap + del + tau - 2) + k * (3 * (n + 2 * kap + del + tau - 2)) +
            t * (n + 2 * kap + del + tau - 2)
        ring
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    · ev
    · exact fun u ↦ idxVar_eval ae u _
  -- the first group: fetch, decompress
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (fetchW_offRec hj0 L.gg.uR L.gg.wR L.gg.zR) (fetchW_offRec hj0 L.gg.uC L.gg.wC L.gg.zC).keep
    (L.gg.fetch_step ae tape (dp + 6) _ (fun u ↦ u) _ _ 0 ?_ ?_ hj0) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (d6W_offRec L.gg.zR) (d6W_offRec L.gg.zC).keep
    (L.gg.decompress_step ae tape (dp + 6) _ (fun u ↦ u) _ _ ?_ ?_) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  -- its two steps, then the swap, the compression and the store
  have hslot : cb + (3 * nG - 3) * (n + 2 * kap + del + tau - 2) =
      cb + (n + 2 * kap + del + tau - 2) + (n + 2 * kap + del + tau - 2) +
        (n + 2 * kap + del + tau - 2) + (nG - 2) * (3 * (n + 2 * kap + del + tau - 2)) := by
    obtain ⟨m, rfl⟩ : ∃ m, nG = m + 2 := ⟨nG - 2, by omega⟩
    rw [Nat.add_sub_cancel, show 3 * (m + 2) - 3 = 3 * m + 3 by omega]
    ring
  have hslot' : cb + (3 * nG - 2) * (n + 2 * kap + del + tau - 2) =
      cb + (n + 2 * kap + del + tau - 2) + (n + 2 * kap + del + tau - 2) +
        (n + 2 * kap + del + tau - 2) + (nG - 2) * (3 * (n + 2 * kap + del + tau - 2)) +
        (n + 2 * kap + del + tau - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, nG = m + 2 := ⟨nG - 2, by omega⟩
    rw [Nat.add_sub_cancel, show 3 * (m + 2) - 2 = 3 * m + 4 by omega]
    ring
  refine Runs.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (Runs.at (gcdMulStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau (nFix - 1) K aB bB
      cB (zB + 4) (zB + 5) (cb + (3 * nG - 3) * (n + 2 * kap + del + tau - 2)) rw cb0 ?_ ?_
      hkap hk hdel hdw htau htn (L.step (by omega) (by omega)) (by omega) (by omega) (by omega)
      (by omega) (fun _ ↦ hP)) ?_) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  · rw [hslot, ← mulGroups_w tape n kap del tau nFix K M nG uB wB zB aB bB]
    rfl
  refine Runs.execThenW tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
    (Runs.at (gcdMulStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau nFix K aB bB cB
      (zB + 2) (zB + 3) (cb + (3 * nG - 2) * (n + 2 * kap + del + tau - 2)) rw cb0 ?_ ?_ hkap hk
      hdel hdw htau htn (L.step (by omega) (by omega)) (by omega) (by omega) (by omega)
      (by omega) (fun _ ↦ hP)) ?_)
    ((storeW_offRec hj0 L.gg.uR L.gg.wR L.gg.zR).comp ((c6W_offRec L.gg.zR).comp
      (cswapMW_offRec L.ar (by have := L.br; omega) (by omega))))
    ((storeW_offRec hj0 L.gg.uC L.gg.wC L.gg.zC).comp ((c6W_offRec L.gg.zC).comp
      (cswapMW_offRec L.ac (by have := L.bc; omega) (by have := L.gg.zC; omega)))).keep
    (WordStep.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
      (Y1 := cswapMW n (zB + 1) aB bB) (Y2 := fun R ↦ storeW M 0 uB wB zB (c6W zB R))
      (cswap_step ae dim tape (dp + 6) _ (fun u ↦ u) _ _ n (zB + 1) aB bB ?_ ?_ L.aLt
        (by have := L.bLt; omega) (by omega) (by have := L.ab; omega) (by omega) (by omega))
      (WordStep.execSeq tape iqGadgets ae dim true (dp + 7) _ (fun u ↦ u) _ _
        (Y1 := c6W zB) (Y2 := storeW M 0 uB wB zB)
        (L.gg.compress_step ae tape (dp + 6) _ (fun u ↦ u) _ _ ?_ ?_)
        (L.gg.store_step ae tape (dp + 6) _ (fun u ↦ u) _ _ 0 ?_ ?_ hj0)))
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  · rw [hslot', ← mulGroups_w tape n kap del tau nFix K M nG uB wB zB aB bB]
    rfl
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  · ev
  · exact fun u ↦ idxVar_eval ae u _

/-- **The modular multiplication from a clean word**: with the carries and the `3·nG − 1` slots
of records clear and no step's wrap addition leaving a sign (`hok`), the run of `iqGcdMul` as
written is a run of releases that leaves the word of `gcdMulPart`. -/
theorem gcdMul_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del tau nFix K M nG uB wB zB aB bB cB cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, nFix, K, M, nG, uB, wB, zB, aB, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n) (hG : 2 ≤ nG)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (L : GDLay n M rw uB wB zB aB bB cB cb0 dim)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0)
    (hcb1 : cb0 ≤ cb) (hcb2 : cb + (3 * nG - 1) * (n + 2 * kap + del + tau - 2) ≤ cb0 + rw)
    (s : WState) (hs : s.pend = none) (hC : ∀ i < n, s.word (cB + i) = false)
    (hR : ∀ k < (3 * nG - 1) * (n + 2 * kap + del + tau - 2), s.word (cb + k) = false)
    (hok : (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).P s.word) :
    Shaped (exec iqGadgets ae dim true tape (dp + 9) (.call "iqGcdMul" args (.gen x)) env W s)
      s ((gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).G s.pos cb)
      ((gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).X
        (((gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).G s.pos cb).F s.word)) :=
  (gcdMul_runs ae dim tape dp env W args x n kap del tau nFix K M nG uB wB zB aB bB cB cb rw
    cb0 hargs hW hkap hk hdel hdw htau htn hG hjM L hP).shaped s hs L.gg.cR hcb1
    (by rw [gcdMulPart_w tape n kap del tau nFix K M nG uB wB zB aB bB hG]; exact hcb2) hC
    (by rw [gcdMulPart_w tape n kap del tau nFix K M nG uB wB zB aB bB hG]; exact hR) hok

#verify_clean gcdMulPart_w
#verify_clean gcdMul_runs
#verify_clean gcdMul_shaped
#verify_clean mulGroupPart_shape
#verify_clean gcdMulPart_shape

end FormalRV.Audit.IonQ.Compilation.Run
