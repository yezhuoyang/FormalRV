import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivSlot

/-!
# The modular division on words

`iqGcdDiv` replays the recorded GCD on an operand and an accumulator: group by group it fetches
six flags, decompresses them, runs the group's steps `iqGcdDivStep` under them, and compresses
and stores the flags again.  The first group swaps the two registers under its second flag and
runs two steps; every later group runs three.  A loop of `CX` from the accumulator onto the
operand ends it.  Each step has its own slot of `n + 2·kap + del + tau − 2` records, `3·nG − 1`
slots in all.

* `divGroupPart`: a group after the first, as a part; `gcdDivPart`: the gadget, as a part;
  `gcdDivPart_w`: its records.
* `gcdDiv_runs`: the run of `iqGcdDiv` as written is the part `gcdDivPart`.
* `gcdDiv_shaped`: from a clean word on which no step's wrap addition leaves a sign, the run
  is a run of releases that leaves the word of `gcdDivPart`.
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

/-- **A group of the division after the first**, group `j`: its six flags fetched and
decompressed, three steps, the flags compressed and stored. -/
def divGroupPart (n kap del tau nFix K M uB wB zB aB bB j : Nat) : Part :=
  Part.after (fetchW M j uB wB zB) (Part.after (d6W zB)
    (Part.thenW
      (Part.iter (fun t ↦ divPart tape n kap del tau (nFix + 1 - (3 * j + t)) K aB bB
        (zB + 2 * t) (zB + 2 * t + 1)) 3)
      (fun R ↦ storeW M j uB wB zB (c6W zB R))))

theorem divGroupPart_w (n kap del tau nFix K M uB wB zB aB bB j : Nat) :
    (divGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).w =
      3 * (n + 2 * kap + del + tau - 2) :=
  Part.iter_w 3 fun _ _ ↦ rfl

/-- **`iqGcdDiv` as a part**: the first group (the swap under its second flag, two steps), the
`nG − 1` groups after it, then the loop of `CX` from the accumulator onto the operand. -/
def gcdDivPart (n kap del tau nFix K M nG uB wB zB aB bB : Nat) : Part :=
  Part.after (fetchW M 0 uB wB zB) (Part.after (d6W zB)
    (Part.after (cswapMW n (zB + 1) aB bB)
      (Part.then (divPart tape n kap del tau nFix K aB bB (zB + 2) (zB + 3))
        (Part.then (divPart tape n kap del tau (nFix - 1) K aB bB (zB + 4) (zB + 5))
          (Part.after (c6W zB) (Part.after (storeW M 0 uB wB zB)
            (Part.thenW
              (Part.iter (fun k ↦
                divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k)) (nG - 1))
              (cxRegW bB aB n))))))))

/-- The change and the condition of a group do not read the tape. -/
theorem divGroupPart_shape (tape' : Nat → Bool) (n kap del tau nFix K M uB wB zB aB bB j : Nat) :
    (divGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).X =
        (divGroupPart tape' n kap del tau nFix K M uB wB zB aB bB j).X ∧
      (divGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).P =
        (divGroupPart tape' n kap del tau nFix K M uB wB zB aB bB j).P := by
  obtain ⟨h1, h2⟩ := Part.iter_shape
    (S := fun t ↦ divPart tape n kap del tau (nFix + 1 - (3 * j + t)) K aB bB (zB + 2 * t) (zB + 2 * t + 1))
    (S' := fun t ↦ divPart tape' n kap del tau (nFix + 1 - (3 * j + t)) K aB bB (zB + 2 * t) (zB + 2 * t + 1)) (fun _ ↦ ⟨rfl, rfl⟩) 3
  unfold divGroupPart
  simp only [Part.after, Part.thenW]
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- The change and the condition of the division do not read the tape. -/
theorem gcdDivPart_shape (tape' : Nat → Bool) (n kap del tau nFix K M nG uB wB zB aB bB : Nat) :
    (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).X =
        (gcdDivPart tape' n kap del tau nFix K M nG uB wB zB aB bB).X ∧
      (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).P =
        (gcdDivPart tape' n kap del tau nFix K M nG uB wB zB aB bB).P := by
  obtain ⟨h1, h2⟩ := Part.iter_shape
    (S := fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k))
    (S' := fun k ↦ divGroupPart tape' n kap del tau nFix K M uB wB zB aB bB (1 + k))
    (fun _ ↦ divGroupPart_shape tape tape' _ _ _ _ _ _ _ _ _ _ _ _ _) (nG - 1)
  unfold gcdDivPart
  simp only [Part.after, Part.then, Part.thenW]
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- The division writes `3·nG − 1` slots of records. -/
theorem gcdDivPart_w (n kap del tau nFix K M nG uB wB zB aB bB : Nat) (hG : 1 ≤ nG) :
    (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).w =
      (3 * nG - 1) * (n + 2 * kap + del + tau - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, nG = m + 1 := ⟨nG - 1, by omega⟩
  show (n + 2 * kap + del + tau - 2) + ((n + 2 * kap + del + tau - 2) +
    (Part.iter (fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k))
      (m + 1 - 1)).w) = _
  rw [Part.iter_w (w := 3 * (n + 2 * kap + del + tau - 2)) (m + 1 - 1) fun k _ ↦
    divGroupPart_w tape n kap del tau nFix K M uB wB zB aB bB (1 + k), Nat.add_sub_cancel,
    show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
  ring

/-! ## The run -/

set_option maxHeartbeats 4000000 in
/-- **`iqGcdDiv` as written is the part `gcdDivPart`** from its record wire: on registers that
are apart (`L`), with the flag wires of every group inside the two flag registers (`hjM`) and
the top `tau` bits of the modulus equal (`hP`). -/
theorem gcdDiv_runs (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del tau nFix K M nG uB wB zB aB bB cB cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, nFix, K, M, nG, uB, wB, zB, aB, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n) (hG : 1 ≤ nG)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (L : GDLay n M rw uB wB zB aB bB cB cb0 dim)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0) :
    Runs cB n cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 10) (.call "iqGcdDiv" args (.gen x)) env W)
      (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdDiv" = some d0 := ⟨_, rfl⟩
  refine Runs.congr (e := exec iqGadgets ae dim true tape (dp + 9) d0.body
    (d0.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) (fun u ↦ u)) ?_ fun t ↦ by
      rw [exec_call iqGadgets ae dim true tape (dp + 9) env W t hd0 (by decide) args x
        (Or.inl rfl), show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from
          funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  unfold gcdDivPart
  have hzLt := L.gg.zLt
  have hza := L.za
  have hzb := L.zb
  have hzR := L.gg.zR
  -- the first group: fetch, decompress, swap
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (fetchW_offRec (hjM 0 hG) L.gg.uR L.gg.wR L.gg.zR)
    (fetchW_offRec (hjM 0 hG) L.gg.uC L.gg.wC L.gg.zC).keep
    (L.gg.fetch_step ae tape (dp + 7) _ (fun u ↦ u) _ _ 0 ?_ ?_ (hjM 0 hG)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (d6W_offRec L.gg.zR) (d6W_offRec L.gg.zC).keep
    (L.gg.decompress_step ae tape (dp + 7) _ (fun u ↦ u) _ _ ?_ ?_) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (cswapMW_offRec L.ar (by have := L.br; omega) (by omega))
    (cswapMW_offRec L.ac (by have := L.bc; omega) (by have := L.gg.zC; omega)).keep
    (cswap_step ae dim tape (dp + 7) _ (fun u ↦ u) _ _ n (zB + 1) aB bB ?_ ?_ L.aLt
      (by have := L.bLt; omega) (by omega) (by have := L.ab; omega) (by omega) (by omega)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  -- its two steps
  refine Runs.execSeq tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (gcdDivStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau nFix K aB bB cB (zB + 2)
      (zB + 3) cb rw cb0 ?_ ?_ hkap hk hdel hdw htau htn (L.step (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (fun _ ↦ hP)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execSeq tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (gcdDivStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau (nFix - 1) K aB bB cB
      (zB + 4) (zB + 5) (cb + (n + 2 * kap + del + tau - 2)) rw cb0 ?_ ?_ hkap hk hdel hdw htau
      htn (L.step (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      (fun _ ↦ hP)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  -- compress and store
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (c6W_offRec L.gg.zR) (c6W_offRec L.gg.zC).keep
    (L.gg.compress_step ae tape (dp + 7) _ (fun u ↦ u) _ _ ?_ ?_) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  refine Runs.execAfter tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (storeW_offRec (hjM 0 hG) L.gg.uR L.gg.wR L.gg.zR)
    (storeW_offRec (hjM 0 hG) L.gg.uC L.gg.wC L.gg.zC).keep
    (L.gg.store_step ae tape (dp + 7) _ (fun u ↦ u) _ _ 0 ?_ ?_ (hjM 0 hG)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  -- the later groups, then the loop of `CX`
  refine Runs.execThenW tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
    (Runs.forRange tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _ _ _ (nG - 1) 1 ?_ ?_
      (S := fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k))
      (w := 3 * (n + 2 * kap + del + tau - 2))
      (fun k _ ↦ divGroupPart_w tape n kap del tau nFix K M uB wB zB aB bB (1 + k))
      (fun k hk' ↦ ?_))
    (cxRegW_offRec L.ar (by have := L.br; omega))
    (cxRegW_offRec L.ac (by have := L.bc; omega)).keep
    (cxReg_step ae dim tape (dp + 8) _ (fun u ↦ u) _ _ _ _ n bB aB ?_ ?_ ?_ L.aLt
      (by have := L.bLt; omega) (by have := L.ab; omega))
  · ev
  · ev
  · -- group `1 + k`
    have hj1 : (5 * (1 + k) + 4) / 2 < M := hjM (1 + k) (by omega)
    unfold divGroupPart
    refine Runs.execAfter tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
      (fetchW_offRec hj1 L.gg.uR L.gg.wR L.gg.zR)
      (fetchW_offRec hj1 L.gg.uC L.gg.wC L.gg.zC).keep
      (L.gg.fetch_step ae tape (dp + 7) _ (fun u ↦ u) _ _ (1 + k) ?_ ?_ hj1) ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    refine Runs.execAfter tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
      (d6W_offRec L.gg.zR) (d6W_offRec L.gg.zC).keep
      (L.gg.decompress_step ae tape (dp + 7) _ (fun u ↦ u) _ _ ?_ ?_) ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    refine Runs.execThenW tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
      (Runs.forRange tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _ _ _ 3 0 ?_ ?_
        (S := fun t ↦ divPart tape n kap del tau (nFix + 1 - (3 * (1 + k) + t)) K aB bB
          (zB + 2 * t) (zB + 2 * t + 1))
        (w := n + 2 * kap + del + tau - 2) (fun _ _ ↦ rfl) (fun t ht ↦ ?_))
      ((storeW_offRec hj1 L.gg.uR L.gg.wR L.gg.zR).comp (c6W_offRec L.gg.zR))
      ((storeW_offRec hj1 L.gg.uC L.gg.wC L.gg.zC).comp (c6W_offRec L.gg.zC)).keep
      (WordStep.execSeq tape iqGadgets ae dim true (dp + 8) _ (fun u ↦ u) _ _
        (L.gg.compress_step ae tape (dp + 7) _ (fun u ↦ u) _ _ ?_ ?_)
        (L.gg.store_step ae tape (dp + 7) _ (fun u ↦ u) _ _ (1 + k) ?_ ?_ hj1))
    · ev
    · ev
    · -- step `t` of the group
      refine Runs.at (gcdDivStep_runs ae dim tape dp _ (fun u ↦ u) _ _ n kap del tau
        (nFix + 1 - (3 * (1 + k) + t)) K aB bB cB (zB + 2 * t) (zB + 2 * t + 1)
        (cb + (3 * (1 + k) + t - 1) * (n + 2 * kap + del + tau - 2)) rw cb0 ?_ ?_ hkap hk hdel
        hdw htau htn (L.step (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
        (fun _ ↦ hP)) ?_
      · ev
      · exact fun u ↦ idxVar_eval ae u _
      · show cb + (3 * (1 + k) + t - 1) * (n + 2 * kap + del + tau - 2) =
          cb + (n + 2 * kap + del + tau - 2) + (n + 2 * kap + del + tau - 2) +
            k * (3 * (n + 2 * kap + del + tau - 2)) + t * (n + 2 * kap + del + tau - 2)
        rw [show 3 * (1 + k) + t - 1 = 3 * k + t + 2 by omega]
        ring
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    · ev
    · exact fun u ↦ idxVar_eval ae u _
  · ev
  · intro k hk'; simp [nexpr_eval]
  · intro k hk'; simp [nexpr_eval]

/-- **The modular division from a clean word**: with the carries and the `3·nG − 1` slots of
records clear and no step's wrap addition leaving a sign (`hok`), the run of `iqGcdDiv` as
written is a run of releases that leaves the word of `gcdDivPart`. -/
theorem gcdDiv_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del tau nFix K M nG uB wB zB aB bB cB cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, nFix, K, M, nG, uB, wB, zB, aB, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n) (hG : 1 ≤ nG)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (L : GDLay n M rw uB wB zB aB bB cB cb0 dim)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0)
    (hcb1 : cb0 ≤ cb) (hcb2 : cb + (3 * nG - 1) * (n + 2 * kap + del + tau - 2) ≤ cb0 + rw)
    (s : WState) (hs : s.pend = none) (hC : ∀ i < n, s.word (cB + i) = false)
    (hR : ∀ k < (3 * nG - 1) * (n + 2 * kap + del + tau - 2), s.word (cb + k) = false)
    (hok : (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).P s.word) :
    Shaped (exec iqGadgets ae dim true tape (dp + 10) (.call "iqGcdDiv" args (.gen x)) env W s)
      s ((gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).G s.pos cb)
      ((gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).X
        (((gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).G s.pos cb).F s.word)) :=
  (gcdDiv_runs ae dim tape dp env W args x n kap del tau nFix K M nG uB wB zB aB bB cB cb rw
    cb0 hargs hW hkap hk hdel hdw htau htn hG hjM L hP).shaped s hs L.gg.cR hcb1
    (by rw [gcdDivPart_w tape n kap del tau nFix K M nG uB wB zB aB bB hG]; exact hcb2) hC
    (by rw [gcdDivPart_w tape n kap del tau nFix K M nG uB wB zB aB bB hG]; exact hR) hok

#verify_clean gcdDivPart_w
#verify_clean gcdDiv_runs
#verify_clean gcdDiv_shaped
#verify_clean divGroupPart_shape
#verify_clean gcdDivPart_shape

end FormalRV.Audit.IonQ.Compilation.Run
