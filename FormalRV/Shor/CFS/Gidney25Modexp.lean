/-
  FormalRV.Shor.CFS.Gidney25Modexp — a WELDED masked-dot-product modexp `Gate`, composing the residue
  fold with a loop4 masked accumulation, with its value semantics AND exact resource count on that
  ONE object.

  ⚠ SCOPE (anti-overclaim).  This is the arithmetic SKELETON, not the paper's efficient oracle:
    * FIXED EXPONENT — `e` is a `Nat` parameter (no `|e⟩` register); the circuit is synthesized per
      fixed `e`, not a coherent Shor/Gidney oracle over `|e⟩`.
    * `loop4Routed` here is ONE clean controlled modular add PER contributing residue bit (cost
      `steps.length · (70·(accBits+1)+14)`), NOT the paper's WINDOWED loop4 (lookup / subtract /
      add-back / phaseup over `|P|·W₄` rows with `1.5` adds, `2.5` lookups, `1` phaseup;
      main.tex:1061).  So the T-count here is exact FOR THIS object, not the paper's loop4 row.
    * `residueFold` uses direct per-prime windowed modular multiplication over all `m` bits, NOT the
      paper's dlog-addition / compression / small-exponentiation optimization (main.tex:879).
  See `Gidney25ModexpExact` §7 for the three honestly-separated levels.

  ## What this welds (Gidney 2025, arXiv:2505.15917, §"Approximate Residue Arithmetic" eq:comp_v /
  eq:approx-residue, and App. A `loop4`)

  The paper computes an approximate modular exponentiation as a masked truncated dot product

      Ṽ = (s + ∑ⱼ ∑ₖ r_{j,k} · C_{j,k}) mod (N ≫ t)

  where `r_j = g^e mod pⱼ` is the residue in register `j` (width `ℓ = bits`), `r_{j,k}` is bit `k` of
  `r_j`, `C_{j,k}` is the classically precomputed truncated CRT constant, `s` is the superposition
  mask preloaded into the accumulator, and the OUTPUT accumulator has its own width `f = accBits`
  (the truncated size, INDEPENDENT of the residue width `ℓ`; the paper's `f` vs `ℓ`).  Its modulus is
  `Q = N ≫ t`, which must fit the accumulator (`Q ≤ 2^accBits`).

  The two halves were verified SEPARATELY:
    * `CFS.ResidueFold.residueFold` (+ `residueFold_correct`, `_toffoli`) computes the residue VECTOR
      `r_j = g^e mod pⱼ` into `|P|` base-disjoint registers (residue width `bits`), reusing the
      verified windowed multiplier;
    * `CFS.Loop4Accumulate.loop4Routed` (+ `loop4Routed_value`, `_tcount`) performs the masked
      controlled modular accumulation `acc ↦ (acc + ∑ c) mod Q` at the accumulator width `accBits`,
      reusing the verified Gidney adder.

  This file WELDS them into one gate `gidney25ApproxModexp` — the residue fold shifted ABOVE the
  `accBits`-wide accumulator (`shiftGate`), then loop4 reading the residue bits produced by the fold —
  and proves, on the SAME object:
    * `gidney25ApproxModexp_tcount`  — exact T-count = residue fold + loop4 (both reused, not recounted);
    * `gidney25ApproxModexp_value` / `_readout` — the accumulator reads out exactly the masked dot
      product over the ACTUAL residue bits `(g^e mod pⱼ).testBit k` the residue circuit produced.

  No arithmetic is re-implemented: the weld is pure composition of the two verified halves via the
  general `Arithmetic.shiftGate` qubit-relabel transport and the `decodeReg`/`decodeReg_testBit`
  read-out bridge.
-/
import FormalRV.Shor.CFS.ResidueFold
import FormalRV.Shor.CFS.Loop4Accumulate

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate applyNat_shiftGate_at shiftGate_frame
  tcount_shiftGate)

/-! ## §1. Layout. -/

/-- Qubits reserved below the residue registers for the loop4 accumulator: the `(accBits+1)`-adder
    block, the low control slot (`loBase accBits`), and the flag (`loBase accBits + 1`). -/
def accSpan (accBits : Nat) : Nat := loBase accBits + 2

/-- Global qubit index of residue bit `k` of residue register `j` in the welded circuit: the residue
    registers sit above the `accBits`-wide accumulator, shifted up by `accSpan accBits`, so this is
    `accSpan accBits` plus the in-register residue-bit index used by `residueFold_correct`. -/
def resBitIdx (accBits w bits numWin j k : Nat) : Nat :=
  accSpan accBits + (j * residueWidth w bits numWin + (1 + 2 * w + (2 * bits + 1) + k))

/-- **The welded residue-controlled masked-dot-product skeleton** (generic in the step list `steps`).
    Compute the residue vector (residue width `bits`) with the residue fold (shifted above the
    `accBits`-wide accumulator), then read those residue bits with the routed loop4 accumulation,
    adding the masked-dot contributions into the output accumulator (modulus `Q`).  This is the
    arithmetic skeleton — the paper's truncated `Ṽ` is the `truncSteps` instantiation
    (`gidney25TruncModexp_readout`), and the exact reconstruction is the `crtSteps` instantiation. -/
def gidney25ApproxModexp (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits Q : Nat) (steps : List (Nat × Nat × Nat)) : Gate :=
  Gate.seq (shiftGate (accSpan accBits) (residueFold P ainvss numP w bits numWin g N e m))
    (loop4Routed accBits Q (steps.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2))))

/-! ## §2. Resource — exact T-count on the one welded object. -/

/-- **Resource weld.**  The welded gate's T-count is exactly the residue fold's plus loop4's — each
    reused verbatim (`tcount_shiftGate` leaves the fold's count invariant, `loop4Routed_tcount` gives
    loop4's), counted on the single welded `Gate`. -/
theorem gidney25ApproxModexp_tcount (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits Q : Nat) (haccBits : 1 ≤ accBits)
    (steps : List (Nat × Nat × Nat)) :
    tcount (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
      = tcount (residueFold P ainvss numP w bits numWin g N e m)
        + steps.length * (70 * (accBits + 1) + 14) := by
  unfold gidney25ApproxModexp
  show tcount (shiftGate (accSpan accBits) (residueFold P ainvss numP w bits numWin g N e m))
      + tcount (loop4Routed accBits Q _) = _
  rw [tcount_shiftGate, loop4Routed_tcount accBits Q haccBits, List.length_map]

/-! ## §3. Value — the accumulator reads the masked dot product over the real residue bits. -/

/-- The composite input: the `(accBits+1)`-wide accumulator block holds a single classical
    accumulator seed `acc0` (a BASIS value — NOT the paper's superposed output mask `s ∈ [0,⌈SN⌉)`,
    main.tex:451, which this basis-level circuit does not model; `acc0 = 0` is the clean seed), and the
    residue registers above hold `|P|` clean `y = 1` blocks (`globalInput`, shifted up by
    `accSpan accBits`). -/
def gidney25Input (accBits w bits numWin acc0 : Nat) : Nat → Bool := fun p =>
  if p < accSpan accBits then adder_input_F (accBits + 1) 0 acc0 p
  else globalInput w bits numWin (p - accSpan accBits)

/-- The classical value a residue-controlled masked-dot accumulation computes over an ARBITRARY step
    list: start from seed `acc0`, and for each step `(src, c)` add `c` mod `Q` iff `residueBit` at
    that step is set.  This is a GENERIC skeleton; the paper's truncated `Ṽ = ∑ⱼ ∑ₖ r_{j,k}·C_{j,k}` is
    the special case where the steps are `truncSteps` with the paper's truncated constants `C_{j,k}`
    (see `gidney25TruncModexp_readout`), and the exact reconstruction is the `crtSteps` case. -/
def maskedDotVal (residueBit : Nat → Nat → Bool) (Q acc0 : Nat)
    (steps : List (Nat × Nat × Nat)) : Nat :=
  steps.foldl (fun acc t => (acc + (if residueBit t.1 t.2.1 then t.2.2 else 0)) % Q) acc0

/-- **The residue-bit bridge.**  After the (shifted) residue fold, the qubit `resBitIdx j k` holds
    exactly bit `k` of the residue `g^e mod pⱼ` — reusing `residueFold_correct` (the register decodes
    to the residue) and `decodeReg_testBit` (the decode's bits are the wire values), transported
    through the `shiftGate` relabel. -/
theorem gidney25_residue_bit (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits acc0 : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (j k : Nat) (hj : j < numP) (hk : k < bits) :
    Gate.applyNat (shiftGate (accSpan accBits) (residueFold P ainvss numP w bits numWin g N e m))
        (gidney25Input accBits w bits numWin acc0) (resBitIdx accBits w bits numWin j k)
      = (modexpProd g N m e % P j).testBit k := by
  have hin : (fun jj => gidney25Input accBits w bits numWin acc0 (jj + accSpan accBits))
      = globalInput w bits numWin := by
    funext jj; show gidney25Input accBits w bits numWin acc0 (jj + accSpan accBits) = _
    unfold gidney25Input; rw [if_neg (by omega)]; congr 1; omega
  rw [resBitIdx, Nat.add_comm (accSpan accBits)
        (j * residueWidth w bits numWin + (1 + 2 * w + (2 * bits + 1) + k)),
      applyNat_shiftGate_at, hin,
      ← residueFold_correct P ainvss w bits numWin g N e m hw hbits numP hP j hj]
  exact (decodeReg_testBit
    (fun i => j * residueWidth w bits numWin + (1 + 2 * w + (2 * bits + 1) + i)) bits
    (Gate.applyNat (residueFold P ainvss numP w bits numWin g N e m) (globalInput w bits numWin)) k hk).symm

/-- The loop4 value over the mapped residue-bit controls equals the masked dot product, given the
    residue-bit bridge holds for every step in the list. -/
theorem loop4Val_map_eq_maskedDot (accBits w bits numWin Q : Nat) (Fmid : Nat → Bool)
    (residueBit : Nat → Nat → Bool) :
    ∀ (steps : List (Nat × Nat × Nat)) (acc0 : Nat),
      (∀ t ∈ steps, Fmid (resBitIdx accBits w bits numWin t.1 t.2.1) = residueBit t.1 t.2.1) →
      loop4Val Q Fmid acc0
          (steps.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2)))
        = maskedDotVal residueBit Q acc0 steps := by
  intro steps
  induction steps with
  | nil => intro acc0 _; rfl
  | cons t ts ih =>
      intro acc0 hbit
      have hstepL : loop4Val Q Fmid acc0
            ((t :: ts).map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2)))
          = loop4Val Q Fmid
              ((acc0 + (if Fmid (resBitIdx accBits w bits numWin t.1 t.2.1) then t.2.2 else 0)) % Q)
              (ts.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2))) := rfl
      have hstepR : maskedDotVal residueBit Q acc0 (t :: ts)
          = maskedDotVal residueBit Q
              ((acc0 + (if residueBit t.1 t.2.1 then t.2.2 else 0)) % Q) ts := rfl
      rw [hstepL, hstepR, hbit t (List.mem_cons.mpr (Or.inl rfl)),
          ih _ (fun s hs => hbit s (List.mem_cons.mpr (Or.inr hs)))]

/-- **★ RESIDUE-CONTROLLED MASKED-DOT SKELETON — VALUE WELD ★.**  On the composite input (seed
    `acc0`, a basis value), the welded circuit leaves the output accumulator block encoding
    `maskedDotVal … acc0 steps = (acc0 + ∑ over set residue bits of the step constant) mod Q` over the
    ACTUAL residue bits `r_{j,k} = (g^e mod pⱼ).testBit k` produced by the residue fold.  GENERIC in
    the (valid) step list: instantiate with `truncSteps` for the paper's truncated `Ṽ`
    (`gidney25TruncModexp_readout`), or `crtSteps` for the exact CRT reconstruction.  NOT the paper's
    efficient/coherent oracle (fixed `e`, per-bit loop4 — see the file header). -/
theorem gidney25ApproxModexp_value (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits Q acc0 : Nat)
    (steps : List (Nat × Nat × Nat))
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQpos : 0 < Q) (hQ : Q ≤ 2 ^ accBits) (hacc0 : acc0 < Q)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hsteps : ∀ t ∈ steps, t.1 < numP ∧ t.2.1 < bits ∧ 0 < t.2.2 ∧ t.2.2 < Q) :
    ∀ p, p < loBase accBits →
      Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
          (gidney25Input accBits w bits numWin acc0) p
        = adder_input_F (accBits + 1) 0
            (maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) Q acc0 steps) p := by
  set input := gidney25Input accBits w bits numWin acc0 with hinput
  set rf := shiftGate (accSpan accBits) (residueFold P ainvss numP w bits numWin g N e m) with hrf
  set Fmid := Gate.applyNat rf input with hFmiddef
  set mapped := steps.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2)) with hmapped
  -- The residue fold fixes the accumulator region (below `accSpan`).
  have hlow : ∀ p, p < accSpan accBits → Fmid p = adder_input_F (accBits + 1) 0 acc0 p := by
    intro p hp
    rw [hFmiddef, hrf, shiftGate_frame _ _ _ _ hp, hinput]
    show gidney25Input accBits w bits numWin acc0 p = _
    unfold gidney25Input; rw [if_pos hp]
  have hFmid_block : ∀ p, p < loBase accBits → Fmid p = adder_input_F (accBits + 1) 0 acc0 p :=
    fun p hp => hlow p (by unfold accSpan; omega)
  have hFmid_lo : Fmid (loBase accBits) = false := by
    rw [hlow (loBase accBits) (by unfold accSpan; omega)]
    exact adder_input_F_above (accBits + 1) 0 acc0 (loBase accBits) (by unfold loBase adder_n_qubits; omega)
  have hFmid_flag : Fmid (loBase accBits + 1) = false := by
    rw [hlow (loBase accBits + 1) (by unfold accSpan; omega)]
    exact adder_input_F_above (accBits + 1) 0 acc0 (loBase accBits + 1) (by unfold loBase adder_n_qubits; omega)
  -- mapped-step side conditions for loop4.
  have hmap_const : ∀ s ∈ mapped, 0 < s.2 ∧ s.2 < Q := by
    intro s hs
    rw [hmapped, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨(hsteps t ht).2.2.1, (hsteps t ht).2.2.2⟩
  have hmap_src : ∀ s ∈ mapped, loBase accBits + 1 < s.1 := by
    intro s hs
    rw [hmapped, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    show loBase accBits + 1 < resBitIdx accBits w bits numWin t.1 t.2.1
    unfold resBitIdx accSpan; omega
  -- Apply the loop4 value identity on `Fmid`.
  obtain ⟨hval, _, _, _⟩ :=
    loop4Routed_value accBits Q Fmid haccBits hQpos hQ mapped acc0 hacc0 hmap_const hmap_src
      hFmid_block hFmid_lo hFmid_flag
  intro p hp
  -- unfold the weld: gate = seq rf (loop4Routed …)
  have hgate : Gate.applyNat
        (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps) input p
      = Gate.applyNat (loop4Routed accBits Q mapped) Fmid p := by
    rw [gidney25ApproxModexp, Gate.applyNat_seq, hFmiddef, hrf, hmapped]
  rw [hgate, hval p hp]
  -- rewrite loop4Val over mapped controls to the masked dot product over residue bits.
  congr 1
  rw [hmapped]
  refine loop4Val_map_eq_maskedDot accBits w bits numWin Q Fmid
    (fun j k => (modexpProd g N m e % P j).testBit k) steps acc0 (fun t ht => ?_)
  obtain ⟨htj, htk, _, _⟩ := hsteps t ht
  exact gidney25_residue_bit P ainvss numP w bits numWin g N e m accBits acc0 hw hbits hP t.1 t.2.1 htj htk

/-- The accumulated masked dot product stays below `Q` (each step reduces mod `Q`, the seed `< Q`). -/
theorem maskedDotVal_lt (residueBit : Nat → Nat → Bool) (Q : Nat) (hQ : 0 < Q) :
    ∀ (steps : List (Nat × Nat × Nat)) (acc0 : Nat), acc0 < Q →
      maskedDotVal residueBit Q acc0 steps < Q := by
  intro steps
  induction steps with
  | nil => intro acc0 h; exact h
  | cons t ts ih => intro acc0 _; exact ih _ (Nat.mod_lt _ hQ)

/-- **Dropping zero-constant steps is free** (for `acc0 < Q`).  A step with constant `0` adds `0` and
    re-reduces the already-reduced accumulator, so it is the identity; hence keeping only the steps
    with a nonzero constant leaves `maskedDotVal` unchanged.  This is what lets the paper's TRUNCATED
    constants — which can be `0` (main.tex line 395) — be fed to `gidney25ApproxModexp_readout`
    (whose per-step precondition requires `0 < c`) after filtering: the circuit reads the same value. -/
theorem maskedDotVal_filter_nonzero (residueBit : Nat → Nat → Bool) (Q : Nat) (hQ : 0 < Q) :
    ∀ (steps : List (Nat × Nat × Nat)) (acc0 : Nat), acc0 < Q →
      maskedDotVal residueBit Q acc0 (steps.filter (fun t => t.2.2 != 0))
        = maskedDotVal residueBit Q acc0 steps := by
  intro steps
  induction steps with
  | nil => intro acc0 _; rfl
  | cons t ts ih =>
      intro acc0 hacc0
      have hcons : ∀ rest, maskedDotVal residueBit Q acc0 (t :: rest)
          = maskedDotVal residueBit Q
              ((acc0 + (if residueBit t.1 t.2.1 then t.2.2 else 0)) % Q) rest := fun _ => rfl
      by_cases hc : t.2.2 = 0
      · rw [List.filter_cons_of_neg (by simp [hc]), hcons ts, hc]
        simp only [ite_self, Nat.add_zero, Nat.mod_eq_of_lt hacc0]
        exact ih acc0 hacc0
      · rw [List.filter_cons_of_pos (by simp [hc]), hcons (ts.filter (fun t => t.2.2 != 0)),
            hcons ts, ih _ (Nat.mod_lt _ hQ)]

/-- The target register of the canonical input decodes bit-for-bit to `b` on `[0, n)`. -/
theorem adder_input_F_target (n a b i : Nat) :
    adder_input_F n a b (target_idx i) = (decide (i < n) && b.testBit i) := by
  unfold adder_input_F target_idx
  rw [show (3 * i + 1) % 3 = 1 from by omega, show (3 * i + 1) / 3 = i from by omega]

/-- **★ MASKED-DOT SKELETON — READ-OUT ★.**  Decoding the output accumulator register of the welded
    circuit yields `maskedDotVal … acc0 steps` for the given (arbitrary, valid) step list.  The paper's
    truncated `Ṽ` is the `truncSteps` instantiation (`gidney25TruncModexp_readout`); this generic form
    is a residue-controlled masked-dot skeleton, not itself the paper's modexp. -/
theorem gidney25ApproxModexp_readout (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits Q acc0 : Nat)
    (steps : List (Nat × Nat × Nat))
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQpos : 0 < Q) (hQ : Q ≤ 2 ^ accBits) (hacc0 : acc0 < Q)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hsteps : ∀ t ∈ steps, t.1 < numP ∧ t.2.1 < bits ∧ 0 < t.2.2 ∧ t.2.2 < Q) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
          (gidney25Input accBits w bits numWin acc0))
      = maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) Q acc0 steps := by
  have hval := gidney25ApproxModexp_value P ainvss numP w bits numWin g N e m accBits Q acc0 steps
    hw hbits haccBits hQpos hQ hacc0 hP hsteps
  set V := maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) Q acc0 steps with hV
  have hVlt : V < Q := maskedDotVal_lt _ Q hQpos steps acc0 hacc0
  rw [gidney_target_val_eq_sum_when_bits_match (accBits + 1) V _ (fun i hi => ?_)]
  · exact Nat.mod_eq_of_lt (by calc V < Q := hVlt
                                    _ ≤ 2 ^ accBits := hQ
                                    _ < 2 ^ (accBits + 1) := by rw [pow_succ]; omega)
  · rw [hval (target_idx i) (by unfold loBase adder_n_qubits target_idx; omega),
        adder_input_F_target (accBits + 1) 0 V i, decide_eq_true hi, Bool.true_and]

end FormalRV.CFS

#verify_clean FormalRV.CFS.gidney25ApproxModexp_tcount
#verify_clean FormalRV.CFS.gidney25_residue_bit
#verify_clean FormalRV.CFS.loop4Val_map_eq_maskedDot
#verify_clean FormalRV.CFS.gidney25ApproxModexp_value
#verify_clean FormalRV.CFS.maskedDotVal_lt
#verify_clean FormalRV.CFS.maskedDotVal_filter_nonzero
#verify_clean FormalRV.CFS.adder_input_F_target
#verify_clean FormalRV.CFS.gidney25ApproxModexp_readout
