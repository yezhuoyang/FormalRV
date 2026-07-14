/-
  FormalRV.Shor.CFS.CoherentResidueVecCorrect — Milestone 4b: the full coherent residue-vector fold
  (Option A layout), GROUNDED, gap-independent, returns-clean.

  ## Scope (semantic bridge = GAP 1; NOT resource-faithful loop1 = GAP 2)

  Assembles the per-prime `coherentResidueSeq` (M3) over `j < numP` into the full residue vector, at
  residueFold/`selectTruncEHModexpOf`'s exact layout (Option A, confirmed): residue block `j` at base
  `accSpan accBits + j·residueWidth`, ONE shared `|e⟩` register above all blocks (relative
  `eBase_j = (numP−j)·residueWidth`), one shared control-ancilla above `|e⟩`.  Each block decodes to its
  prime's PSEUDO-residue `modexpProd g N M E % P j` (= residueFold's per-block value; never `g^E mod P j`).
  Grounded from a concrete `residueVecInitState`; the neighbor-filled "gap" is handled by the M4
  gap-independence enabler (`applyNat_eq_of_avoids` + `coherentResidueSeq_avoids`), NOT assumed clean.
  Returns-clean (scratch + ancilla) is proven, for the M5 full-wire bridge.

  ## Reuse

    * `coherentResidueSeq_decode` (M3) — the per-prime residue (NOT re-proven).
    * `applyNat_eq_of_avoids` + `coherentResidueSeq_avoids` (M4) — gap-independence.
    * `applyNat_shiftGate_at` / `shiftGate_frame` — per-block placement.
    * `residueInitState`/`residueInitState_blockReady`/`residueInitState_exp/_clean` (M3) — grounding.

  No `sorry`/`admit`/`native_decide`/new axioms.  New file; no existing decl modified.
-/
import FormalRV.Shor.CFS.CoherentResidueVec
import FormalRV.Shor.CFS.Gidney25Modexp

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate_at shiftGate_frame)

/-! ## §1. General frames (any input with clean ancilla), needed to thread the fold. -/

/-- The single coherent step FIXES every wire ≥ footprint, for ANY input with clean ancilla
    (no `blockReady` needed — just the control structure). -/
theorem coherentMulStep_frame (w bits a ainv pj numWin flag anc : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits)
    (hflag : modNMulFootprint w bits numWin ≤ flag) (hanc : modNMulFootprint w bits numWin ≤ anc)
    (hne : anc ≠ flag) (f : Nat → Bool) (hanc_clean : f anc = false)
    (q : Nat) (hq : modNMulFootprint w bits numWin ≤ q) :
    Gate.applyNat (coherentMulStep w bits a ainv pj numWin flag anc) f q = f q := by
  rw [coherentMulStep_apply w bits a ainv pj numWin flag anc hw hbits hflag hanc hne f hanc_clean]
  split_ifs
  · exact windowedModNMulInPlace_frame w bits a ainv pj numWin q hw hbits hq f
  · rfl

/-- The per-prime fold FIXES every wire ≥ footprint, for ANY input with clean ancilla.  (The
    ancilla-vs-flag hypothesis is bounded to the `M` actual flags `eBase+k`, `k < M` — the shared
    ancilla sits at `eBase+M`, so an unbounded `∀ k` form would be unsatisfiable.) -/
theorem coherentResidueSeq_frame (w bits pj numWin g N M eBase anc : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hanc : modNMulFootprint w bits numWin ≤ anc)
    (hef : ∀ k, k < M → modNMulFootprint w bits numWin ≤ eBase + k ∧ anc ≠ eBase + k)
    (f : Nat → Bool) (hanc_clean : f anc = false) (q : Nat)
    (hq : modNMulFootprint w bits numWin ≤ q) :
    Gate.applyNat (coherentResidueSeq w bits pj numWin g N M eBase anc ainv) f q = f q := by
  suffices h : ∀ n, n ≤ M → ∀ q, modNMulFootprint w bits numWin ≤ q →
      Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n) f q = f q from
    h M (le_refl _) q hq
  intro n
  induction n with
  | zero => intro _ q _; show Gate.applyNat Gate.I f q = f q; rw [Gate.applyNat_I]
  | succ n ih =>
      intro hn q hq
      have hnM : n < M := by omega
      have hsplit : coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1)
          = Gate.seq (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
              (coherentMulStep w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc) := by
        unfold coherentResidueSeqUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit, Gate.applyNat_seq,
          coherentMulStep_frame w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc hw hbits
            (hef n hnM).1 hanc (hef n hnM).2 _ (by rw [ih (by omega) anc hanc]; exact hanc_clean) q hq]
      exact ih (by omega) q hq

/-! ## §2. The block layout and the concrete numP-block initial state. -/

/-- Residue block `j`'s base — residueFold/`selectTruncEHModexpOf`'s layout. -/
def residueBlockBase (accBits w bits numWin j : Nat) : Nat :=
  accSpan accBits + j * residueWidth w bits numWin

/-- The concrete numP-block initial state: every residue block holds the clean `y = 1` encoding, the
    shared `|e⟩` register (just above the last block) holds `E`, everything else clean. -/
def residueVecInitState (accBits w bits numWin M numP E : Nat) : Nat → Bool := fun p =>
  if p < accSpan accBits then false
  else if p < accSpan accBits + numP * residueWidth w bits numWin then
    mulInputOf cuccaroAdder w bits numWin 1 ((p - accSpan accBits) % residueWidth w bits numWin)
  else if p < accSpan accBits + numP * residueWidth w bits numWin + M then
    E.testBit (p - (accSpan accBits + numP * residueWidth w bits numWin))
  else false

/-! ## §3. The residue-vector fold. -/

/-- The fold of the first `n` per-prime residue blocks: block `j` placed (via `shiftGate`) at
    `residueBlockBase j`, reading the SHARED `|e⟩` at relative `(numP−j)·residueWidth` (→ absolute
    `accSpan + numP·residueWidth`) and the SHARED ancilla at relative `(numP−j)·residueWidth + M`. -/
def coherentResidueVecUpto (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (n : Nat) : Gate :=
  (List.range n).foldl
    (fun G j => Gate.seq G
      (shiftGate (residueBlockBase accBits w bits numWin j)
        (coherentResidueSeq w bits (P j) numWin g N M
          ((numP - j) * residueWidth w bits numWin)
          ((numP - j) * residueWidth w bits numWin + M) (ainvOf j)))) Gate.I

/-- **The full coherent residue vector** over all `numP` primes. -/
def coherentResidueVec (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) : Gate :=
  coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf numP

/-! ## §4. Layout arithmetic. -/

private theorem residueBlockBase_succ (accBits w bits numWin n : Nat) :
    residueBlockBase accBits w bits numWin (n + 1)
      = residueBlockBase accBits w bits numWin n + residueWidth w bits numWin := by
  unfold residueBlockBase; ring

/-- **The local view of the numP-block state at block `n` matches `residueInitState` OFF THE GAP.**
    (On the gap `[footprint, (numP−n)·residueWidth)` they differ — that is where gap-independence is
    used; here we establish agreement everywhere else, the `hagree` premise of `applyNat_eq_of_avoids`.) -/
theorem residueVecInitState_local (accBits w bits numWin M numP E n q : Nat) (hn : n < numP)
    (hnotgap : ¬ (modNMulFootprint w bits numWin ≤ q ∧ q < (numP - n) * residueWidth w bits numWin)) :
    residueVecInitState accBits w bits numWin M numP E (residueBlockBase accBits w bits numWin n + q)
      = residueInitState w bits numWin ((numP - n) * residueWidth w bits numWin) M E q := by
  have hrwpos : 0 < residueWidth w bits numWin := by unfold residueWidth; omega
  have hbb : residueBlockBase accBits w bits numWin n
      = accSpan accBits + n * residueWidth w bits numWin := rfl
  have hfoot : modNMulFootprint w bits numWin = residueWidth w bits numWin := rfl
  have hnle : n * residueWidth w bits numWin ≤ numP * residueWidth w bits numWin :=
    Nat.mul_le_mul_right _ (by omega)
  have heB : (numP - n) * residueWidth w bits numWin
      = numP * residueWidth w bits numWin - n * residueWidth w bits numWin := Nat.sub_mul numP n _
  have hge1 : residueWidth w bits numWin ≤ (numP - n) * residueWidth w bits numWin := by
    have : 1 * residueWidth w bits numWin ≤ (numP - n) * residueWidth w bits numWin :=
      Nat.mul_le_mul_right _ (by omega)
    simpa using this
  simp only [residueVecInitState, residueInitState, hbb]
  by_cases hqE : q < (numP - n) * residueWidth w bits numWin
  · have hqf : q < modNMulFootprint w bits numWin := by
      rw [hfoot]; by_contra hc; exact hnotgap ⟨by omega, hqE⟩
    rw [if_neg (show ¬ accSpan accBits + n * residueWidth w bits numWin + q < accSpan accBits by omega),
        if_pos (show accSpan accBits + n * residueWidth w bits numWin + q
          < accSpan accBits + numP * residueWidth w bits numWin by omega), if_pos hqf]
    congr 1
    rw [show accSpan accBits + n * residueWidth w bits numWin + q - accSpan accBits
          = q + n * residueWidth w bits numWin by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [hfoot] at hqf; exact hqf)]
  · have hqf : ¬ q < modNMulFootprint w bits numWin := by rw [hfoot]; omega
    rw [if_neg (show ¬ accSpan accBits + n * residueWidth w bits numWin + q < accSpan accBits by omega),
        if_neg (show ¬ accSpan accBits + n * residueWidth w bits numWin + q
          < accSpan accBits + numP * residueWidth w bits numWin by omega), if_neg hqf]
    by_cases hqEM : q < (numP - n) * residueWidth w bits numWin + M
    · rw [if_pos (show accSpan accBits + n * residueWidth w bits numWin + q
            < accSpan accBits + numP * residueWidth w bits numWin + M by omega),
          if_pos (show (numP - n) * residueWidth w bits numWin ≤ q
            ∧ q < (numP - n) * residueWidth w bits numWin + M from ⟨by omega, hqEM⟩)]
      congr 1; omega
    · rw [if_neg (show ¬ accSpan accBits + n * residueWidth w bits numWin + q
            < accSpan accBits + numP * residueWidth w bits numWin + M by omega),
          if_neg (show ¬ ((numP - n) * residueWidth w bits numWin ≤ q
            ∧ q < (numP - n) * residueWidth w bits numWin + M) by intro h; exact hqEM h.2)]

/-! ## §5. The residue-vector fold — GROUNDED, gap-independent, unconditional. -/

/-- **★ THE RESIDUE-VECTOR FOLD INVARIANT ★.**  Running the first `n ≤ numP` blocks on the CONCRETE
    initial state leaves each processed block decoding to its prime's pseudo-residue, and every wire
    at/above `residueBlockBase n` (the unprocessed blocks, the shared `|e⟩`, and the ancilla)
    preserved.  Inducts on `n`; the `j=n` case uses gap-independence (`applyNat_eq_of_avoids` +
    `coherentResidueSeq_avoids`) then `coherentResidueSeq_decode` (M3), NO per-prime re-proof. -/
theorem coherentResidueVecUpto_correct (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (E : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1) :
    ∀ n, n ≤ numP →
      (∀ j, j < n →
        decodeReg (fun i => residueBlockBase accBits w bits numWin j + (1 + 2 * w + (2 * bits + 1) + i))
            bits (Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
              (residueVecInitState accBits w bits numWin M numP E)) = modexpProd g N M E % P j)
      ∧ (∀ q, residueBlockBase accBits w bits numWin n ≤ q →
          Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
              (residueVecInitState accBits w bits numWin M numP E) q
            = residueVecInitState accBits w bits numWin M numP E q) := by
  have hfoot : modNMulFootprint w bits numWin = residueWidth w bits numWin := rfl
  set init := residueVecInitState accBits w bits numWin M numP E with hinit
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨fun j hj => absurd hj (by omega), fun q _ => ?_⟩
      show Gate.applyNat Gate.I init q = init q; rw [Gate.applyNat_I]
  | succ n ih =>
      intro hn
      have hnP : n < numP := by omega
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      set bb := residueBlockBase accBits w bits numWin n with hbbdef
      set eB := (numP - n) * residueWidth w bits numWin with heBdef
      have hbbsucc : residueBlockBase accBits w bits numWin (n + 1) = bb + residueWidth w bits numWin :=
        residueBlockBase_succ accBits w bits numWin n
      have hshared : bb + eB = accSpan accBits + numP * residueWidth w bits numWin := by
        rw [hbbdef, heBdef, residueBlockBase]
        have : n + (numP - n) = numP := by omega
        rw [Nat.add_assoc, ← Nat.add_mul, this]
      have heBge : residueWidth w bits numWin ≤ eB := by
        rw [heBdef]; have : 1 * residueWidth w bits numWin ≤ (numP - n) * residueWidth w bits numWin :=
          Nat.mul_le_mul_right _ (by omega); simpa using this
      -- the per-block gate and its shifted placement
      set cRS := coherentResidueSeq w bits (P n) numWin g N M eB (eB + M) (ainvOf n) with hcRSdef
      have hsplit : coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf (n + 1)
          = Gate.seq (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
              (shiftGate bb cRS) := by
        unfold coherentResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Fn := Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n) init
        with hFndef
      -- the local view of Fn at block n = residueInitState off the gap (via IH-B + the layout lemma)
      have hlocal : ∀ q', ¬ (modNMulFootprint w bits numWin ≤ q' ∧ q' < eB) →
          Fn (q' + bb) = residueInitState w bits numWin eB M E q' := by
        intro q' hng
        rw [ihB (q' + bb) (by omega), hinit, Nat.add_comm q' bb, hbbdef,
            residueVecInitState_local accBits w bits numWin M numP E n q' hnP (by rw [← heBdef]; exact hng),
            ← heBdef]
      have hPn := hP n hnP
      -- decode of block n from Fn via shift-transport + gap-independence + M3 decode
      have hdecodeN : decodeReg (fun i => bb + (1 + 2 * w + (2 * bits + 1) + i)) bits
          (Gate.applyNat (shiftGate bb cRS) Fn) = modexpProd g N M E % P n := by
        rw [← coherentResidueSeq_decode w bits (P n) numWin g N M eB (eB + M) E (ainvOf n) hw hbits
              hPn.1 hPn.2.1 (by omega) (le_refl _) hPn.2.2]
        refine decodeReg_congr _ _ _ _ _ (fun i hi => ?_)
        have hlt : 1 + 2 * w + (2 * bits + 1) + i < modNMulFootprint w bits numWin := by
          unfold modNMulFootprint; omega
        rw [Nat.add_comm bb (1 + 2 * w + (2 * bits + 1) + i),
            applyNat_shiftGate_at bb cRS Fn (1 + 2 * w + (2 * bits + 1) + i)]
        exact applyNat_eq_of_avoids (fun q' => modNMulFootprint w bits numWin ≤ q' ∧ q' < eB) cRS
          (fun i' => Fn (i' + bb)) (residueInitState w bits numWin eB M E)
          (fun q' hq' => coherentResidueSeq_avoids w bits (P n) numWin g N M eB (eB + M) q' (ainvOf n)
            hw hbits hq'.1 (by omega) (fun k => by omega))
          (fun q' hng => hlocal q' hng)
          (1 + 2 * w + (2 * bits + 1) + i) (by rw [hfoot] at hlt; omega)
      refine ⟨fun j hj => ?_, fun q hq => ?_⟩
      · rw [hsplit, Gate.applyNat_seq, ← hFndef]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
        · -- j < n: block j (< bb) untouched by the shifted block-n gate
          rw [← ihA j hjn]
          refine decodeReg_congr _ _ _ _ _ (fun i hi => ?_)
          rw [shiftGate_frame bb cRS Fn _ (by
            have hX : 1 + 2 * w + (2 * bits + 1) + i < residueWidth w bits numWin := by
              unfold residueWidth; omega
            have hjn : (j + 1) * residueWidth w bits numWin ≤ n * residueWidth w bits numWin :=
              Nat.mul_le_mul_right _ (by omega)
            have hjid : (j + 1) * residueWidth w bits numWin
                = j * residueWidth w bits numWin + residueWidth w bits numWin := by ring
            have hbbn : bb = accSpan accBits + n * residueWidth w bits numWin := hbbdef
            have hbbj : residueBlockBase accBits w bits numWin j
                = accSpan accBits + j * residueWidth w bits numWin := rfl
            rw [hbbn, hbbj]; omega)]
        · exact hdecodeN
      · rw [hbbsucc] at hq
        rw [hsplit, Gate.applyNat_seq, ← hFndef]
        have hqbb : bb ≤ q := by omega
        obtain ⟨r, rfl⟩ : ∃ r, q = r + bb := ⟨q - bb, by omega⟩
        rw [applyNat_shiftGate_at bb cRS Fn r,
            coherentResidueSeq_frame w bits (P n) numWin g N M eB (eB + M) (ainvOf n) hw hbits
              (by omega)
              (fun k _ => ⟨by omega, by omega⟩)
              (fun i' => Fn (i' + bb))
              (by
                show Fn (eB + M + bb) = false
                rw [hlocal (eB + M) (by omega)]; simp only [residueInitState]
                rw [if_neg (by omega), if_neg (by omega)])
              r (by omega)]
        exact ihB (r + bb) (by omega)

/-- **★ THE FULL COHERENT RESIDUE VECTOR — CORRECT, GROUNDED, UNCONDITIONAL ★.**  Every residue block
    decodes to its prime's PSEUDO-residue `modexpProd g N M E % P j`; the shared `|e⟩` register and the
    control-ancilla are returned unchanged (returns-clean, for the M5 full-wire bridge).  From the
    concrete `residueVecInitState` — no assumed invariant. -/
theorem coherentResidueVec_correct (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (E : Nat) (hw : 0 < w) (hbits : numWin * w = bits) (hnumP : 1 ≤ numP)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1) :
    (∀ j, j < numP →
        decodeReg (fun i => residueBlockBase accBits w bits numWin j + (1 + 2 * w + (2 * bits + 1) + i))
            bits (Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
              (residueVecInitState accBits w bits numWin M numP E)) = modexpProd g N M E % P j)
      ∧ (∀ q, accSpan accBits + numP * residueWidth w bits numWin ≤ q →
          Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
              (residueVecInitState accBits w bits numWin M numP E) q
            = residueVecInitState accBits w bits numWin M numP E q) := by
  have h := coherentResidueVecUpto_correct accBits w bits numWin g N M numP P ainvOf E hw hbits hP
    numP (le_refl _)
  have hbb : residueBlockBase accBits w bits numWin numP
      = accSpan accBits + numP * residueWidth w bits numWin := rfl
  rw [hbb] at h
  exact ⟨h.1, h.2⟩

/-! ## §6. Fully-concrete, unconditional numP=2 two-prime witness.

`g=2, N=11, M=3, bits=4, w=2, numWin=2, numP=2`, primes `P₀=7, P₁=3` (distinct; every `Mconst 2 11 k`
is a unit mod both — the paper's prime condition holds), `E=3=0b011` (MIXED: multiply at bits 0,1,
identity at bit 2), inverses `ainvOf 0 = [4,2,3]`, `ainvOf 1 = [2,1,2]`.  Both blocks decode to their
prime's pseudo-residue: `modexpProd 2 11 3 3 = 2·4·1 = 8`, so block 0 → `8 % 7 = 1`, block 1 →
`8 % 3 = 2` — NO assumed hypothesis (every side-condition by `decide`). -/

example :
    decodeReg (fun i => residueBlockBase 1 2 4 2 0 + (1 + 2 * 2 + (2 * 4 + 1) + i)) 4
        (Gate.applyNat (coherentResidueVec 1 2 4 2 2 11 3 2 (fun j => [7, 3].getD j 0)
            (fun j k => ([[4, 2, 3], [2, 1, 2]].getD j []).getD k 0))
          (residueVecInitState 1 2 4 2 3 2 3)) = 1
      ∧ decodeReg (fun i => residueBlockBase 1 2 4 2 1 + (1 + 2 * 2 + (2 * 4 + 1) + i)) 4
        (Gate.applyNat (coherentResidueVec 1 2 4 2 2 11 3 2 (fun j => [7, 3].getD j 0)
            (fun j k => ([[4, 2, 3], [2, 1, 2]].getD j []).getD k 0))
          (residueVecInitState 1 2 4 2 3 2 3)) = 2 := by
  have hc := coherentResidueVec_correct 1 2 4 2 2 11 3 2 (fun j => [7, 3].getD j 0)
    (fun j k => ([[4, 2, 3], [2, 1, 2]].getD j []).getD k 0) 3 (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨by rw [hc.1 0 (by decide)]; decide, by rw [hc.1 1 (by decide)]; decide⟩

#verify_clean coherentMulStep_frame
#verify_clean coherentResidueSeq_frame
#verify_clean residueVecInitState_local
#verify_clean coherentResidueVecUpto_correct
#verify_clean coherentResidueVec_correct

end FormalRV.CFS
