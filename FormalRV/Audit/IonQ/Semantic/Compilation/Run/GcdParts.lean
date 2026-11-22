import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDiv
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdMul
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdRecord

/-!
# The recorded GCD of the point addition, as parts

The point addition records the binary GCD of a coordinate (`iqGcdRecord`), replays it on two
registers (`iqGcdDiv`, `iqGcdMul`) and undoes the record (`iqGcdUnrecord`), each on its slot of
records and on the carries the modular gadgets share.  The record's adder is `n + 2` wires wide
and uses `n + 1` carries; the replays use `n`.

* `gcdRecordW_offRec`, `gcdUnrecordW_offRec`: the record and its inverse change no wire of a
  region their registers avoid;
* `recPart`, `gcdRecord_runs`: `iqGcdRecord` as a part, on the words whose six flags are clear
  before each group (`recOk`); `unrecPart`, `gcdUnrecord_runs`: `iqGcdUnrecord`;
* `gcdDiv_runsW`, `gcdMul_runsW`: the replays on more carries: the carries they do not use are
  a region their registers avoid, so their change keeps them.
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

/-! ## The record and its inverse change no other wire -/

theorem gcdRecordW_offRec {n pad tr M nG K uB wB zB cb tot : Nat} (hM : n + 2 ≤ M)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (hu : Disj uB M cb tot) (hw : Disj wB M cb tot)
    (hz : Disj zB 6 cb tot) : OffRec cb tot (gcdRecordW n pad tr M nG K uB wB zB) := by
  unfold gcdRecordW
  unfold Disj at hu hw hz
  exact (flipW_offRec (by omega)).comp ((flipW_offRec (by omega)).comp
    ((iterW_offRec nG fun j hj ↦ gcdGroupW_offRec hM (hjM j hj) hu hw hz).comp
      (gcdPreW_offRec (by unfold Disj; omega) (by unfold Disj; omega))))

theorem gcdUnrecordW_offRec {n pad tr M nG K uB wB zB cb tot : Nat} (hM : n + 2 ≤ M)
    (hnG : 1 ≤ nG) (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (hu : Disj uB M cb tot)
    (hw : Disj wB M cb tot) (hz : Disj zB 6 cb tot) :
    OffRec cb tot (gcdUnrecordW n pad tr M nG K uB wB zB) := by
  unfold gcdUnrecordW
  have hu' := hu
  have hw' := hw
  unfold Disj at hu' hw'
  exact (xorCW_offRec (by omega)).comp ((shrW_offRec (by omega)).comp ((notW_offRec (by omega)).comp
    ((addW_offRec (by omega) (by omega)).comp ((notW_offRec (by omega)).comp
      ((iterW_offRec (nG - 1) fun k hk ↦
          gcdUngroupW_offRec hM (hjM (nG - 2 - k) (by omega)) hu hw hz).comp
        ((gcdUngroupW_offRec hM (hjM (nG - 1) (by omega)) hu hw hz).comp
          ((flipW_offRec (by omega)).comp (flipW_offRec (by omega)))))))))

/-! ## The record as a part -/

/-- The words on which `iqGcdRecord` runs: before each group the six flags are clear. -/
def recOk (n pad tr M nG K uB wB zB : Nat) (T : Word) : Prop :=
  ∀ j < nG, ∀ i < 6,
    iterW (gcdGroupsW n pad tr M uB wB zB) j (gcdPreW n K uB wB T) (zB + i) = false

/-- **`iqGcdRecord` as a part**: the preparation's releases and the `nG` groups. -/
def recPart (n pad tr M nG K uB wB zB : Nat) : Part :=
  ⟨gcdRecordDesc tape n pad tr nG, gcdRecordW n pad tr M nG K uB wB zB,
    recOk n pad tr M nG K uB wB zB, n + 1 + nG * (3 * (n + 2 + tr))⟩

set_option maxHeartbeats 1000000 in
/-- **`iqGcdRecord` is the part `recPart`** from its record wire. -/
theorem gcdRecord_runs (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n pad tr M nG K uB wB zB cB cb cw cb0 rw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, pad, tr, M, nG, K, uB, wB, zB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hj : ∀ j < nG, 1000 * (3 * j + 2) / 1413 ≤ n + pad) (hM : n + 2 ≤ M)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GGLay M cw rw uB wB zB cB cb0 dim) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 8) (.call "iqGcdRecord" args (.gen x)) env W)
      (recPart tape n pad tr M nG K uB wB zB) := by
  refine ⟨fun p c ↦ ?_, (relDesc_fits tape (n + 1)).then
    (Desc.iter_fits nG fun k hk ↦ gcdGroupDesc_fits tape htr htn (hj k hk)),
    gcdRecordW_offRec hM hjM L.uR L.wR L.zR,
    fun R u h1 h2 ↦ (gcdRecordW_offRec hM hjM L.uC L.wC L.zC).keep R u h1 h2, ?_⟩
  · show (n + 1) + (Desc.iter (gcdGroupDesc tape n pad tr) nG _ _).k =
      n + 1 + nG * (3 * (n + 2 + tr))
    rw [Desc.iter_k (fun j p c ↦ gcdGroupDesc_k tape n pad tr j p c)]
  · intro t T hi ht hT hhi hP
    have hhi' : cb + (n + 1 + nG * (3 * (n + 2 + tr))) ≤ hi := hhi
    have hle := hT.le
    have hhl := hT.hi_le
    have hZ : ∀ j < nG, ∀ i < 6,
        iterW (gcdGroupsW n pad tr M uB wB zB) j (gcdPreW n K uB wB t.word) (zB + i) = false := by
      intro j hj' i hi'
      have hO : OffRec cb0 rw (fun R ↦ iterW (gcdGroupsW n pad tr M uB wB zB) j
          (gcdPreW n K uB wB R)) :=
        (iterW_offRec j fun k hk ↦ gcdGroupW_offRec hM (hjM k (by omega)) L.uR L.wR L.zR).comp
          (gcdPreW_offRec (by have := L.uR; unfold Disj at this ⊢; omega)
            (by have := L.wR; unfold Disj at this ⊢; omega))
      rw [hO.blind t.word T hT.eq (zB + i) (by have := L.zR; unfold Disj at this; omega)]
      exact hP j hj' i hi'
    exact gcdRecord_shaped ae dim tape dp env W args x n pad tr M nG K uB wB zB cB cb cw rw cb0
      hargs hW htr htn hj hM hjM hcw1 hcw2 L hle (by omega) t ht hZ hT.car
      (fun k hk ↦ hT.clr _ (by omega) (by omega))

/-- **`iqGcdUnrecord` as a part**: the `nG` inverse groups and the preparation's releases. -/
def unrecPart (n pad tr M nG K uB wB zB : Nat) : Part :=
  ⟨gcdUnrecordDesc tape n pad tr nG, gcdUnrecordW n pad tr M nG K uB wB zB, fun _ ↦ True,
    nG * (3 * (n + 2 + tr)) + (n + 1)⟩

set_option maxHeartbeats 1000000 in
/-- **`iqGcdUnrecord` is the part `unrecPart`** from its record wire. -/
theorem gcdUnrecord_runs (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n pad tr M nG K uB wB zB cB cb cw cb0 rw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, pad, tr, M, nG, K, uB, wB, zB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hnG : 1 ≤ nG) (hj : ∀ j < nG, 1000 * (3 * j + 2) / 1413 ≤ n + pad) (hM : n + 2 ≤ M)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GGLay M cw rw uB wB zB cB cb0 dim) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 8) (.call "iqGcdUnrecord" args (.gen x)) env W)
      (unrecPart tape n pad tr M nG K uB wB zB) := by
  refine ⟨fun p c ↦ ?_, (gcdUngroupDesc_fits tape htr htn (hj (nG - 1) (by omega))).then
    ((Desc.iter_fits (nG - 1) fun k hk ↦ gcdUngroupDesc_fits tape htr htn
      (hj (nG - 2 - k) (by omega))).then (relDesc_fits tape (n + 1))),
    gcdUnrecordW_offRec hM hnG hjM L.uR L.wR L.zR,
    fun R u h1 h2 ↦ (gcdUnrecordW_offRec hM hnG hjM L.uC L.wC L.zC).keep R u h1 h2, ?_⟩
  · show (gcdUngroupDesc tape n pad tr (nG - 1) _ _).k +
      ((Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1) _ _).k + (n + 1)) =
      nG * (3 * (n + 2 + tr)) + (n + 1)
    rw [gcdUngroupDesc_k, Desc.iter_k (fun j p c ↦ gcdUngroupDesc_k tape n pad tr _ p c)]
    obtain ⟨m, rfl⟩ : ∃ m, nG = m + 1 := ⟨nG - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
    ring
  · intro t T hi ht hT hhi _
    have hhi' : cb + (nG * (3 * (n + 2 + tr)) + (n + 1)) ≤ hi := hhi
    have hle := hT.le
    have hhl := hT.hi_le
    exact gcdUnrecord_shaped ae dim tape dp env W args x n pad tr M nG K uB wB zB cB cb cw rw cb0
      hargs hW htr htn hnG hj hM hjM hcw1 hcw2 L hle (by omega) t ht hT.car
      (fun k hk ↦ hT.clr _ (by omega) (by omega))

/-! ## The replays on more carries -/

/-- The registers of a replay, with the carries beyond its `n` as the records' region. -/
theorem GDLay.extra {n M rw uB wB zB aB bB cB cb0 cw : Nat}
    (L : GDLay n M rw uB wB zB aB bB cB cb0 dim) (hcd : cB + cw ≤ dim) (hcw : n ≤ cw)
    (hu : Disj uB M (cB + n) (cw - n)) (hw : Disj wB M (cB + n) (cw - n))
    (hz : Disj zB 6 (cB + n) (cw - n)) (ha : Disj aB n (cB + n) (cw - n))
    (hb : Disj bB (n + 1) (cB + n) (cw - n)) :
    GDLay n M (cw - n) uB wB zB aB bB cB (cB + n) dim :=
  { gg := { uLt := L.gg.uLt, wLt := L.gg.wLt, zLt := L.gg.zLt, cLt := L.gg.cLt
            rLt := by omega
            uW := L.gg.uW, uZ := L.gg.uZ, uC := L.gg.uC, uR := hu, wZ := L.gg.wZ, wC := L.gg.wC
            wR := hw, zC := L.gg.zC, zR := hz
            cR := Or.inl (Nat.le_refl _) }
    aLt := L.aLt, bLt := L.bLt, ab := L.ab, ac := L.ac, ar := ha, bc := L.bc, br := hb
    za := L.za, zb := L.zb }

/-- **`iqGcdDiv` on more carries**: its change keeps the carries beyond its `n`. -/
theorem gcdDiv_runsW (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del tau nFix K M nG uB wB zB aB bB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, nFix, K, M, nG, uB, wB, zB, aB, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n) (hG : 1 ≤ nG)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (L : GDLay n M rw uB wB zB aB bB cB cb0 dim)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0)
    (hcd : cB + cw ≤ dim) (hcw : n ≤ cw) (hu : Disj uB M (cB + n) (cw - n))
    (hw : Disj wB M (cB + n) (cw - n)) (hz : Disj zB 6 (cB + n) (cw - n))
    (ha : Disj aB n (cB + n) (cw - n)) (hb : Disj bB (n + 1) (cB + n) (cw - n)) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 10) (.call "iqGcdDiv" args (.gen x)) env W)
      (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB) :=
  (gcdDiv_runs ae dim tape dp env W args x n kap del tau nFix K M nG uB wB zB aB bB cB cb rw cb0
    hargs hW hkap hk hdel hdw htau htn hG hjM L hP).widen hcw fun R u h1 h2 ↦
      (gcdDiv_runs ae dim tape dp env W args x n kap del tau nFix K M nG uB wB zB aB bB cB cb
        (cw - n) (cB + n) hargs hW hkap hk hdel hdw htau htn hG hjM
        (L.extra dim hcd hcw hu hw hz ha hb) hP).offR.keep R u h1 (by omega)

/-- **`iqGcdMul` on more carries**: its change keeps the carries beyond its `n`. -/
theorem gcdMul_runsW (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del tau nFix K M nG uB wB zB aB bB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, nFix, K, M, nG, uB, wB, zB, aB, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n) (hG : 2 ≤ nG)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (L : GDLay n M rw uB wB zB aB bB cB cb0 dim)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0)
    (hcd : cB + cw ≤ dim) (hcw : n ≤ cw) (hu : Disj uB M (cB + n) (cw - n))
    (hw : Disj wB M (cB + n) (cw - n)) (hz : Disj zB 6 (cB + n) (cw - n))
    (ha : Disj aB n (cB + n) (cw - n)) (hb : Disj bB (n + 1) (cB + n) (cw - n)) :
    Runs cB cw cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 9) (.call "iqGcdMul" args (.gen x)) env W)
      (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB) :=
  (gcdMul_runs ae dim tape dp env W args x n kap del tau nFix K M nG uB wB zB aB bB cB cb rw cb0
    hargs hW hkap hk hdel hdw htau htn hG hjM L hP).widen hcw fun R u h1 h2 ↦
      (gcdMul_runs ae dim tape dp env W args x n kap del tau nFix K M nG uB wB zB aB bB cB cb
        (cw - n) (cB + n) hargs hW hkap hk hdel hdw htau htn hG hjM
        (L.extra dim hcd hcw hu hw hz ha hb) hP).offR.keep R u h1 (by omega)

#verify_clean gcdRecordW_offRec
#verify_clean gcdUnrecordW_offRec
#verify_clean gcdRecord_runs
#verify_clean gcdUnrecord_runs
#verify_clean gcdDiv_runsW
#verify_clean gcdMul_runsW

end FormalRV.Audit.IonQ.Compilation.Run
