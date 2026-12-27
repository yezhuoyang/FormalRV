import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ProductB

/-!
# The runs of the product's high half, digit by digit with wrap, on words

The high half of a square stands for `2^n·S ≡ K·S`: for each signed binary digit of `K` at the
position `d`, the low `n − d` bits of `S` are added into the target's top `n − d` bits by the
wrap addition, or subtracted by the wrap subtraction (`iqAddCDigit`), and the bits of `S` that
fall off the top are collected and added back (`iqHsCompute`, `iqGCompute`, `iqLocalSub`).

* `cdigCnt`, `cdigLen`, `cdigLive`, `cdigBad`, `cdigVal`, `cdigRec`: a digit's releases, tape
  positions, live tapes, sign, target and records, by the program constant `sg`.
* `addCDigit_run`: **`iqAddCDigit`**: a signed run of releases (`Release.SRel`): the sign is
  the wrap addition's.
* `cdigsVal`, `cdigsPos`, `cdigsRec`, `addCDigit_step`, `addCDigits5_run`: the five digits one
  after the other; their signs multiply.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open GEWordContract (setRegN testBit_setRegN)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## A digit with wrap -/

/-- The releases of a digit: the wrap addition's, and the two complements' when it subtracts. -/
def cdigCnt (sg n kap del d : Nat) : Nat :=
  if sg = 0 then n - d + kap + del - 1 else 3 * kap + (n - d) + del - 3

/-- The tape positions a digit reads. -/
def cdigLen (sg n kap del d : Nat) : Nat :=
  if sg = 0 then 2 * (n - d + kap + del) - 1
  else 2 * (kap - 1) + (2 * (n - d + kap + del) - 1) + 2 * (kap - 1)

/-- The tapes on which a digit from the position `p` is live. -/
def cdigLive (sg n kap del d p : Nat) : Prop :=
  if sg = 0 then wrapLive (n - d) kap del tape p
  else (∀ k < kap - 1, tape (p + 2 * k + 1) = tape (p + 2 * k)) ∧
    wrapLive (n - d) kap del tape (p + 2 * (kap - 1)) ∧
    ∀ k < kap - 1, tape (p + 2 * (kap - 1) + (2 * (n - d + kap + del) - 1) + 2 * k + 1) =
      tape (p + 2 * (kap - 1) + (2 * (n - d + kap + del) - 1) + 2 * k)

/-- A digit's sign: the outcome of the carry's release, when the truncated comparison is not
the carry. -/
def cdigBad (sg n kap del K d X T p : Nat) : Bool :=
  if sg = 0 then
    tape (p + 2 * (n - d + kap - 2)) &&
      xor (wrapCarry (n - d) d X T) (wrapCmp (n - d) kap del d K X T)
  else
    tape (p + 2 * (kap - 1) + 2 * (n - d + kap - 2)) &&
      xor (wrapCarry (n - d) d X (complCVal (d + (n - d)) kap K T))
        (wrapCmp (n - d) kap del d K X (complCVal (d + (n - d)) kap K T))

/-- The target after a digit: the low `n − d` bits of `X` added into its top by the wrap
addition, or subtracted. -/
def cdigVal (sg n kap K d X T : Nat) : Nat :=
  if sg = 0 then wrapVal (n - d) kap d K X T else wrapSubVal (n - d) kap d K X T

/-- A digit's records, from the wire `cb`, over the word `R`. -/
def cdigRec (sg n kap del d cb p : Nat) (R : Word) : Word :=
  if sg = 0 then
    seg cb (n - d + kap + del - 1) (wrapRec (n - d) kap (fun j ↦ tape (p + j))) R
  else
    seg (cb + 2 * kap + (n - d) + del - 2) (kap - 1)
      (fun k ↦ tape (p + 2 * (kap - 1) + (2 * (n - d + kap + del) - 1) + 2 * k))
      (seg (cb + kap - 1) (n - d + kap + del - 1)
        (wrapRec (n - d) kap (fun j ↦ tape (p + 2 * (kap - 1) + j)))
        (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R))

/-- A digit's records, written between two writes of the target. -/
theorem cdigRec_absorb {sg n kap del d cb p tB : Nat} {a a' : Nat → Bool} {R : Word}
    (hkap : 2 ≤ kap) (h : cb + (3 * kap + (n - d) + del - 3) ≤ tB ∨ tB + n ≤ cb) :
    seg tB n a (cdigRec tape sg n kap del d cb p (seg tB n a' R)) =
      seg tB n a (cdigRec tape sg n kap del d cb p R) := by
  unfold cdigRec
  split_ifs with h0
  · exact seg_absorb (by omega)
  · have h1 : cb + (kap - 1) ≤ tB ∨ tB + n ≤ cb := by omega
    have h2 : cb + kap - 1 + (n - d + kap + del - 1) ≤ tB ∨ tB + n ≤ cb + kap - 1 := by omega
    have h3 : cb + 2 * kap + (n - d) + del - 2 + (kap - 1) ≤ tB ∨
        tB + n ≤ cb + 2 * kap + (n - d) + del - 2 := by omega
    rw [seg_comm h1, seg_comm h2, seg_comm h3, seg_idem]

set_option maxHeartbeats 2000000 in
/-- **`iqAddCDigit(n, kap, del, K, sg, d, sB, tB, cB, zB, cb)` on words**, called on the caller's
wires: the low `n − d` bits of `X` on `[sB, sB + n − d)` are added into the target's top
`n − d` bits by the wrap addition when `sg = 0`, and subtracted by the wrap subtraction
otherwise.  A signed run of `cdigCnt` releases; the sign is the wrap addition's. -/
theorem addCDigit_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del K sg d sB tB cB zB cb cw zw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, del, K, sg, d, sB, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hd : d ≤ n) (hkap : 2 ≤ kap)
    (hkw : kap ≤ n - d) (hdel : 2 ≤ del) (hdw : del ≤ n - d) (hcw : n - d ≤ cw)
    (hzw : kap ≤ zw)
    (lay : SliceLay (n - d) n cw zw (3 * kap + (n - d) + del - 3) sB tB cB zB cb dim)
    (X T : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n - d, s.word (sB + i) = X.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false)
    (hR : ∀ k < 3 * kap + (n - d) + del - 3, s.word (cb + k) = false) :
    SRel (exec iqGadgets ae dim true tape (dp + 8) (.call "iqAddCDigit" args (.gen x)) env W s) s
      (cdigLive tape sg n kap del d s.pos) (cdigCnt sg n kap del d)
      (cdigBad tape sg n kap del K d X T s.pos)
      (seg tB n (cdigVal sg n kap K d X T).testBit
        (cdigRec tape sg n kap del d cb s.pos s.word))
      (cdigLen sg n kap del d) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqAddCDigit" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 7) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  have hp : (GPred.isZero (.var "sg")).eval
      (List.zip ["n", "kap", "del", "K", "sg", "d", "sB", "tB", "cB", "zB", "cb"]
        [n, kap, del, K, sg, d, sB, tB, cB, zB, cb] ++ env) ae = (sg == 0) := by
    simp [GPred.eval, nexpr_eval]
  rw [exec_ite, hp]
  have tR := lay.tR
  have layS : SliceLay (n - d) (d + (n - d)) cw zw (3 * kap + (n - d) + del - 3) sB tB cB zB cb
      dim := by
    rw [show d + (n - d) = n by omega]
    exact lay
  unfold SRel
  by_cases h0 : sg = 0
  · rw [ite_eq_left (by simp [h0]), cdigLive, cdigCnt, cdigBad, cdigVal, cdigRec, cdigLen, ite_eq_left h0,
      ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
    refine (wrapAdd_run ae dim tape (dp + 1) _ (fun u ↦ u) _ _ (n - d) kap del K sB d tB cB zB
      cb ?_ ?_ hkap hkw hdel hdw (layS.wrap hcw hzw (Nat.le_refl _) (by omega)) X T s hs hX
      (fun i hi ↦ hT i (by omega)) (fun j hj ↦ hC j (by omega)) (fun k hk ↦ hZ k (by omega))
      (fun k hk ↦ hR k (by omega))).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    · rw [show d + (n - d) = n by omega]
      exact seg_comm (by omega)
  · rw [ite_eq_right (by simp [h0]), cdigLive, cdigCnt, cdigBad, cdigVal, cdigRec, cdigLen, ite_eq_right h0,
      ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
    refine (wrapSub_run ae dim tape dp _ (fun u ↦ u) _ _ kap del K (n - d) d sB tB cB zB cb cw
      zw ?_ ?_ hkap hkw hdel hdw hcw hzw layS X T s hs hX (fun i hi ↦ hT i (by omega)) hC hZ
      hR).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
    · simp [nexpr_eval]
      omega
    · exact fun u ↦ idxVar_eval ae u _
    · have h1 : cb + (kap - 1) ≤ tB ∨ tB + n ≤ cb := by omega
      have h2 : cb + kap - 1 + (n - d + kap + del - 1) ≤ tB ∨ tB + n ≤ cb + kap - 1 := by omega
      have h3 : cb + 2 * kap + (n - d) + del - 2 + (kap - 1) ≤ tB ∨
          tB + n ≤ cb + 2 * kap + (n - d) + del - 2 := by omega
      rw [show d + (n - d) = n by omega, seg_comm h1, seg_comm h2, seg_comm h3]

/-! ## The five digits, one after the other -/

/-- The target after the first `k` digits. -/
def cdigsVal (sg t : Nat → Nat) (n kap K X : Nat) : Nat → Nat → Nat
  | 0, T => T
  | k + 1, T => cdigVal (sg k) n kap K (t k) X (cdigsVal sg t n kap K X k T)

/-- The tape position after the first `k` digits from `p`. -/
def cdigsPos (sg t : Nat → Nat) (n kap del p : Nat) : Nat → Nat
  | 0 => p
  | k + 1 => cdigsPos sg t n kap del p k + cdigLen (sg k) n kap del (t k)

/-- The records of the first `k` digits over the word `R`: digit `i` in the slot of `stride`
wires from `cb + lo + i·stride`. -/
def cdigsRec (sg t : Nat → Nat) (n kap del cb lo stride p : Nat) : Nat → Word → Word
  | 0, R => R
  | k + 1, R => cdigRec tape (sg k) n kap del (t k) (cb + (lo + k * stride))
      (cdigsPos sg t n kap del p k) (cdigsRec sg t n kap del cb lo stride p k R)

/-- The digits' records keep the slice register, the carries, the pad and the later slots. -/
theorem cdigsRec_inv {sw n cw zw tot sA tB cB zB cb dim lo S : Nat} {R : Word}
    (L : SliceLay sw n cw zw tot sA tB cB zB cb dim)
    (h : SliceInv sw cw zw tot sA cB zB cb lo S R) (sg t : Nat → Nat) (kap del stride p : Nat)
    (hkap : 2 ≤ kap) (hst : ∀ j, 3 * kap + (n - t j) + del - 3 ≤ stride) :
    ∀ k, lo + k * stride ≤ tot →
      SliceInv sw cw zw tot sA cB zB cb (lo + k * stride) S
        (cdigsRec tape sg t n kap del cb lo stride p k R)
  | 0, _ => by
      rw [Nat.zero_mul, Nat.add_zero]
      exact h
  | k + 1, hk => by
      have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      have hs := hst k
      have ih := (cdigsRec_inv L h sg t kap del stride p hkap hst k (by omega)).mono
        (lo' := lo + (k + 1) * stride) (by omega)
      show SliceInv sw cw zw tot sA cB zB cb (lo + (k + 1) * stride) S
        (cdigRec tape (sg k) n kap del (t k) (cb + (lo + k * stride))
          (cdigsPos sg t n kap del p k) (cdigsRec tape sg t n kap del cb lo stride p k R))
      unfold cdigRec
      split_ifs with h0
      · exact ih.below L _ (by omega) (by omega) hk
      · exact ((ih.below L _ (by omega) (by omega) hk).below L _ (by omega) (by omega) hk).below
          L _ (by omega) (by omega) hk

/-- A digit's records are a change of its slot only. -/
theorem cdigRec_recT (sg n kap del d cb p : Nat) (hkap : 2 ≤ kap) :
    RecT cb (3 * kap + (n - d) + del - 3) (cdigRec tape sg n kap del d cb p) := by
  by_cases h0 : sg = 0
  · have e : cdigRec tape sg n kap del d cb p =
        seg cb (n - d + kap + del - 1) (wrapRec (n - d) kap (fun j ↦ tape (p + j))) := by
      funext R
      unfold cdigRec
      rw [ite_eq_left h0]
    rw [e]
    exact RecT.ofSeg _ (Nat.le_refl _) (by omega)
  · have e : cdigRec tape sg n kap del d cb p = fun R ↦
        seg (cb + 2 * kap + (n - d) + del - 2) (kap - 1)
          (fun k ↦ tape (p + 2 * (kap - 1) + (2 * (n - d + kap + del) - 1) + 2 * k))
          (seg (cb + kap - 1) (n - d + kap + del - 1)
            (wrapRec (n - d) kap (fun j ↦ tape (p + 2 * (kap - 1) + j)))
            (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R)) := by
      funext R
      unfold cdigRec
      rw [ite_eq_right h0]
    rw [e]
    have h1 : RecT cb (3 * kap + (n - d) + del - 3)
        (seg (cb + 2 * kap + (n - d) + del - 2) (kap - 1)
          (fun k ↦ tape (p + 2 * (kap - 1) + (2 * (n - d + kap + del) - 1) + 2 * k))) :=
      RecT.ofSeg _ (by omega) (by omega)
    have h2 : RecT cb (3 * kap + (n - d) + del - 3)
        (seg (cb + kap - 1) (n - d + kap + del - 1)
          (wrapRec (n - d) kap (fun j ↦ tape (p + 2 * (kap - 1) + j)))) :=
      RecT.ofSeg _ (by omega) (by omega)
    have h3 : RecT cb (3 * kap + (n - d) + del - 3)
        (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k))) :=
      RecT.ofSeg _ (Nat.le_refl _) (by omega)
    exact RecT.comp h1 (RecT.comp h2 h3)

/-- The digits' records are a change of the records `[cb + lo, cb + lo + k·stride)` only. -/
theorem cdigsRec_recT (sg t : Nat → Nat) (n kap del cb lo stride p : Nat) (hkap : 2 ≤ kap)
    (hst : ∀ j, 3 * kap + (n - t j) + del - 3 ≤ stride) :
    ∀ k, RecT (cb + lo) (k * stride) (cdigsRec tape sg t n kap del cb lo stride p k)
  | 0 => ⟨fun _ _ _ ↦ rfl, fun _ _ h u h1 h2 ↦ h u h1 h2⟩
  | k + 1 => by
      have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      have hs := hst k
      have h1 : RecT (cb + lo) ((k + 1) * stride)
          (cdigRec tape (sg k) n kap del (t k) (cb + (lo + k * stride))
            (cdigsPos sg t n kap del p k)) :=
        (cdigRec_recT tape (sg k) n kap del (t k) (cb + (lo + k * stride))
          (cdigsPos sg t n kap del p k) hkap).mono (by omega) (by omega)
      have h2 : RecT (cb + lo) ((k + 1) * stride)
          (cdigsRec tape sg t n kap del cb lo stride p k) :=
        (cdigsRec_recT sg t n kap del cb lo stride p hkap hst k).mono (Nat.le_refl _) (by omega)
      show RecT (cb + lo) ((k + 1) * stride)
        (fun R ↦ cdigRec tape (sg k) n kap del (t k) (cb + (lo + k * stride))
          (cdigsPos sg t n kap del p k) (cdigsRec tape sg t n kap del cb lo stride p k R))
      exact RecT.comp h1 h2

set_option maxHeartbeats 1000000 in
/-- **Digit `k` of a chain**, from the word the first `k` digits leave. -/
theorem addCDigit_step (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del K sB tB cB zB cb cw zw ns tot lo stride p0 slot : Nat) (sg t : Nat → Nat) (k : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, K, sg k, t k, sB, tB, cB, zB, slot])
    (hslot : slot = cb + (lo + k * stride))
    (hst : ∀ j, 3 * kap + (n - t j) + del - 3 ≤ stride)
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hd : t k ≤ n) (hns : n - t k ≤ ns)
    (hkap : 2 ≤ kap) (hkw : kap ≤ n - t k) (hdel : 2 ≤ del) (hdw : del ≤ n - t k)
    (hcw : n - t k ≤ cw) (hzw : kap ≤ zw) (L : SliceLay ns n cw zw tot sB tB cB zB cb dim)
    (hk : lo + (k + 1) * stride ≤ tot) (S T : Nat) (R0 : Word)
    (inv : SliceInv ns cw zw tot sB cB zB cb lo S R0) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg tB n (cdigsVal sg t n kap K S k T).testBit
      (cdigsRec tape sg t n kap del cb lo stride p0 k R0))
    (hpos : s.pos = cdigsPos sg t n kap del p0 k) :
    SRel (exec iqGadgets ae dim true tape (dp + 8) (.call "iqAddCDigit" args (.gen x)) env W s) s
      (cdigLive tape (sg k) n kap del (t k) (cdigsPos sg t n kap del p0 k))
      (cdigCnt (sg k) n kap del (t k))
      (cdigBad tape (sg k) n kap del K (t k) S (cdigsVal sg t n kap K S k T)
        (cdigsPos sg t n kap del p0 k))
      (seg tB n (cdigsVal sg t n kap K S (k + 1) T).testBit
        (cdigsRec tape sg t n kap del cb lo stride p0 (k + 1) R0))
      (cdigLen (sg k) n kap del (t k)) := by
  subst hslot
  have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
  have hsk := hst k
  have invk := cdigsRec_inv tape L inv sg t kap del stride p0 hkap hst k (by omega)
  have lay : SliceLay (n - t k) n cw zw (3 * kap + (n - t k) + del - 3) sB tB cB zB
      (cb + (lo + k * stride)) dim :=
    (L.slice (a := 0) (sw' := n - t k) (by omega)).sub (t := 0) (n' := n) (cw' := cw) (zw' := zw)
      (cb' := cb + (lo + k * stride)) (rw' := 3 * kap + (n - t k) + del - 3)
      (Nat.le_of_eq (Nat.zero_add n)) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
  have sT := L.sT
  have tC := L.tC
  have tZ := L.tZ
  have tR := L.tR
  have hX : ∀ i < n - t k, s.word (sB + i) = S.testBit i := fun i hi ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.x i (by omega)
  have hT : ∀ i < n, s.word (tB + i) = (cdigsVal sg t n kap K S k T).testBit i := fun i hi ↦ by
    rw [hword, seg_at hi]
  have hC : ∀ j < cw, s.word (cB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.c j hj
  have hZ : ∀ j < zw, s.word (zB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.z j hj
  have hR : ∀ j < 3 * kap + (n - t k) + del - 3, s.word (cb + (lo + k * stride) + j) = false :=
    fun j hj ↦ by
      rw [hword, seg_out (by omega), Nat.add_assoc]
      exact invk.r _ (by omega) (by omega)
  have key := addCDigit_run ae dim tape dp env W args x n kap del K (sg k) (t k) sB tB cB zB
    (cb + (lo + k * stride)) cw zw hargs hW hd hkap hkw hdel hdw hcw hzw lay S
    (cdigsVal sg t n kap K S k T) s hs hX hT hC hZ hR
  rw [hpos] at key
  unfold SRel at key ⊢
  refine key.congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  rw [hword]
  exact cdigRec_absorb tape hkap (by omega)

/-- The live tapes of five digits. -/
def cdigs5Live (sg t : Nat → Nat) (n kap del p : Nat) : Prop :=
  cdigLive tape (sg 0) n kap del (t 0) (cdigsPos sg t n kap del p 0) ∧
    (cdigLive tape (sg 1) n kap del (t 1) (cdigsPos sg t n kap del p 1) ∧
      (cdigLive tape (sg 2) n kap del (t 2) (cdigsPos sg t n kap del p 2) ∧
        (cdigLive tape (sg 3) n kap del (t 3) (cdigsPos sg t n kap del p 3) ∧
          cdigLive tape (sg 4) n kap del (t 4) (cdigsPos sg t n kap del p 4))))

/-- The releases of five digits. -/
def cdigs5Cnt (sg t : Nat → Nat) (n kap del : Nat) : Nat :=
  cdigCnt (sg 0) n kap del (t 0) + (cdigCnt (sg 1) n kap del (t 1) +
    (cdigCnt (sg 2) n kap del (t 2) + (cdigCnt (sg 3) n kap del (t 3) +
      cdigCnt (sg 4) n kap del (t 4))))

/-- The tape positions of five digits. -/
def cdigs5Len (sg t : Nat → Nat) (n kap del : Nat) : Nat :=
  cdigLen (sg 0) n kap del (t 0) + (cdigLen (sg 1) n kap del (t 1) +
    (cdigLen (sg 2) n kap del (t 2) + (cdigLen (sg 3) n kap del (t 3) +
      cdigLen (sg 4) n kap del (t 4))))

/-- The sign of five digits: the XOR of theirs. -/
def cdigs5Bad (sg t : Nat → Nat) (n kap del K X T p : Nat) : Bool :=
  xor (cdigBad tape (sg 0) n kap del K (t 0) X (cdigsVal sg t n kap K X 0 T)
      (cdigsPos sg t n kap del p 0))
    (xor (cdigBad tape (sg 1) n kap del K (t 1) X (cdigsVal sg t n kap K X 1 T)
        (cdigsPos sg t n kap del p 1))
      (xor (cdigBad tape (sg 2) n kap del K (t 2) X (cdigsVal sg t n kap K X 2 T)
          (cdigsPos sg t n kap del p 2))
        (xor (cdigBad tape (sg 3) n kap del K (t 3) X (cdigsVal sg t n kap K X 3 T)
            (cdigsPos sg t n kap del p 3))
          (cdigBad tape (sg 4) n kap del K (t 4) X (cdigsVal sg t n kap K X 4 T)
            (cdigsPos sg t n kap del p 4)))))

set_option maxHeartbeats 2000000 in
/-- **Five wrap digits one after the other**, from a word whose target holds `T` over `R0`: a
signed run to the word with the target `cdigsVal … 5 T` over the five digits' records. -/
theorem addCDigits5_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (a0 a1 a2 a3 a4 : List GExpr)
    (x0 x1 x2 x3 x4 : GExpr) (n kap del K sB tB cB zB cb cw zw ns tot lo stride : Nat)
    (sg t slot : Nat → Nat)
    (h0 : a0.map (fun e ↦ e.eval env ae) = [n, kap, del, K, sg 0, t 0, sB, tB, cB, zB, slot 0])
    (h1 : a1.map (fun e ↦ e.eval env ae) = [n, kap, del, K, sg 1, t 1, sB, tB, cB, zB, slot 1])
    (h2 : a2.map (fun e ↦ e.eval env ae) = [n, kap, del, K, sg 2, t 2, sB, tB, cB, zB, slot 2])
    (h3 : a3.map (fun e ↦ e.eval env ae) = [n, kap, del, K, sg 3, t 3, sB, tB, cB, zB, slot 3])
    (h4 : a4.map (fun e ↦ e.eval env ae) = [n, kap, del, K, sg 4, t 4, sB, tB, cB, zB, slot 4])
    (hslot : ∀ k < 5, slot k = cb + (lo + k * stride))
    (hst : ∀ j, 3 * kap + (n - t j) + del - 3 ≤ stride)
    (hW0 : ∀ u, W (x0.eval ((idxVar, u) :: env) ae) = u)
    (hW1 : ∀ u, W (x1.eval ((idxVar, u) :: env) ae) = u)
    (hW2 : ∀ u, W (x2.eval ((idxVar, u) :: env) ae) = u)
    (hW3 : ∀ u, W (x3.eval ((idxVar, u) :: env) ae) = u)
    (hW4 : ∀ u, W (x4.eval ((idxVar, u) :: env) ae) = u) (hd : ∀ k < 5, t k ≤ n)
    (hns : ∀ k < 5, n - t k ≤ ns) (hkap : 2 ≤ kap) (hkw : ∀ k < 5, kap ≤ n - t k)
    (hdel : 2 ≤ del) (hdw : ∀ k < 5, del ≤ n - t k) (hcw : ∀ k < 5, n - t k ≤ cw)
    (hzw : kap ≤ zw) (L : SliceLay ns n cw zw tot sB tB cB zB cb dim)
    (htot : lo + 5 * stride ≤ tot) (S T : Nat) (R0 : Word)
    (inv : SliceInv ns cw zw tot sB cB zB cb lo S R0) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg tB n T.testBit R0) :
    SRel (exec iqGadgets ae dim true tape (dp + 8)
        (.seq (.call "iqAddCDigit" a0 (.gen x0)) (.seq (.call "iqAddCDigit" a1 (.gen x1))
          (.seq (.call "iqAddCDigit" a2 (.gen x2)) (.seq (.call "iqAddCDigit" a3 (.gen x3))
            (.call "iqAddCDigit" a4 (.gen x4)))))) env W s) s
      (cdigs5Live tape sg t n kap del s.pos) (cdigs5Cnt sg t n kap del)
      (cdigs5Bad tape sg t n kap del K S T s.pos)
      (seg tB n (cdigsVal sg t n kap K S 5 T).testBit
        (cdigsRec tape sg t n kap del cb lo stride s.pos 5 R0))
      (cdigs5Len sg t n kap del) := by
  unfold cdigs5Live cdigs5Cnt cdigs5Bad cdigs5Len
  rw [exec_seq]
  refine SRel.bind (addCDigit_step ae dim tape dp env W a0 x0 n kap del K sB tB cB zB cb cw zw ns
    tot lo stride s.pos (slot 0) sg t 0 h0 (hslot 0 (by omega)) hst hW0 (hd 0 (by omega))
    (hns 0 (by omega)) hkap (hkw 0 (by omega)) hdel (hdw 0 (by omega)) (hcw 0 (by omega)) hzw L
    (by omega) S T R0 inv s hs hword rfl) (fun _ ↦ ?_)
  rw [exec_seq]
  refine SRel.bind (addCDigit_step ae dim tape dp env W a1 x1 n kap del K sB tB cB zB cb cw zw ns
    tot lo stride s.pos (slot 1) sg t 1 h1 (hslot 1 (by omega)) hst hW1 (hd 1 (by omega))
    (hns 1 (by omega)) hkap (hkw 1 (by omega)) hdel (hdw 1 (by omega)) (hcw 1 (by omega)) hzw L
    (by omega) S T R0 inv _ rfl rfl rfl) (fun _ ↦ ?_)
  rw [exec_seq]
  refine SRel.bind (addCDigit_step ae dim tape dp env W a2 x2 n kap del K sB tB cB zB cb cw zw ns
    tot lo stride s.pos (slot 2) sg t 2 h2 (hslot 2 (by omega)) hst hW2 (hd 2 (by omega))
    (hns 2 (by omega)) hkap (hkw 2 (by omega)) hdel (hdw 2 (by omega)) (hcw 2 (by omega)) hzw L
    (by omega) S T R0 inv _ rfl rfl rfl) (fun _ ↦ ?_)
  rw [exec_seq]
  refine SRel.bind (addCDigit_step ae dim tape dp env W a3 x3 n kap del K sB tB cB zB cb cw zw ns
    tot lo stride s.pos (slot 3) sg t 3 h3 (hslot 3 (by omega)) hst hW3 (hd 3 (by omega))
    (hns 3 (by omega)) hkap (hkw 3 (by omega)) hdel (hdw 3 (by omega)) (hcw 3 (by omega)) hzw L
    (by omega) S T R0 inv _ rfl rfl rfl) (fun _ ↦ ?_)
  exact addCDigit_step ae dim tape dp env W a4 x4 n kap del K sB tB cB zB cb cw zw ns tot lo
    stride s.pos (slot 4) sg t 4 h4 (hslot 4 (by omega)) hst hW4 (hd 4 (by omega))
    (hns 4 (by omega)) hkap (hkw 4 (by omega)) hdel (hdw 4 (by omega)) (hcw 4 (by omega)) hzw L
    (by omega) S T R0 inv _ rfl rfl rfl

#verify_clean cdigRec_absorb
#verify_clean addCDigit_run
#verify_clean cdigsRec_inv
#verify_clean cdigsRec_recT
#verify_clean addCDigit_step
#verify_clean addCDigits5_run

end FormalRV.Audit.IonQ.Compilation.Run
