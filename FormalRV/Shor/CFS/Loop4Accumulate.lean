/-
  FormalRV.Shor.CFS.Loop4Accumulate — the UNWINDOWED semantic skeleton of the residue-controlled
  masked accumulation, as a genuine welded `Gate` reusing the verified controlled modular
  constant-adder.

  ⚠ SCOPE (anti-overclaim).  This is ONE clean controlled modular add PER contributing residue bit
  (`loop4Routed = foldl` of `controlledModAddConstGate`).  It is NOT the paper's costed loop4 ROW,
  which is WINDOWED over `W₄ = ⌈ℓ/w₄⌉` (main.tex:1061: `1.5` additions, `2.5` lookups, `1` phaseup per
  row) and in code uses `num_windows4`, table subtraction, `ghz_lookup` add-back, a wraparound
  comparison phase, and a phase lookup (`detailed_example_code.py:213`).  So the T-count proven here
  (`steps.length · (70·(bits+1)+14)`) is EXACT for THIS object but is NOT the paper's loop4 cost.
  The paper's own "simple" code (which this matches) is stated to OMIT windowing and quantum details
  (main.tex:418).

  ## What this builds (matching the SIMPLE reference `loop4`, Gidney 2025 arXiv:2505.15917)

  The residue modexp value is finished by a dot-product accumulation (`main.tex` eq:approx-residue,
  eq:comp_v):

      Ṽ = (∑ⱼ ∑ₖ r_{j,k} · C_{j,k}) mod (N ≫ t)

  where `r_{j,k}` is bit `k` of residue `j` and `C_{j,k}` is a classically precomputed truncated CRT
  constant.  The SIMPLE reference (`loop4`) realises this as a sequence of controlled modular
  additions into the output accumulator: for each residue bit, `Q_acc += C[…] (mod trunc)` conditioned
  on that bit — which is what this file formalises (the windowed/optimized version is not built).

  Until now this accumulation existed ONLY as classical `Nat` lemmas (`CFS.TruncatedAccumulation`,
  `modDev_truncAcc_normalized`) — NOT as a circuit.  This file builds it as a real `Gate` by folding
  the verified `BQAlgo.controlledModAddConstGate` (the Gidney modular constant-adder, correctness
  `controlledModAddConst_correct`, resource `tcount_controlledModAddConstGate`) over a list of
  `(controlIdx, constant)` steps.  So the SAME concrete object carries the accumulation semantics AND
  a closed-form resource count — no reimplementation of the adder.

  Layout convention (matching the reused adder): the accumulator occupies the `adder_input_F (bits+1)`
  block at base 0 (indices `< adder_n_qubits (bits+1) = 3(bits+1)+2`); each step's control bit lives
  at an out-of-band index `≥ adder_n_qubits (bits+1)` (in the welded circuit, a residue-register bit
  placed above the accumulator via `shiftGate`); a single shared comparison flag lives at `flagIdx`.

  Results:
    * `loop4Accumulate`            — the fold `Gate`.
    * `controlledModAddConstGate_frame` — REUSABLE per-step locality: the controlled modular adder fixes
      every qubit `≥ 3(bits+1)` other than its flag (its control is only ever a control, so it too is
      fixed).  This is the ingredient the multi-control fold needs (each step must not disturb the
      other steps' control bits).
    * `loop4Accumulate_fixes_above`— the fold fixes every qubit `> flagIdx` (framing backbone), when all
      steps share `flagIdx` and all controls are `≤ flagIdx`.
    * `loop4Accumulate_tcount`     — exact Toffoli count `steps.length · (70·(bits+1)+14)` (uniform per
      step, from `tcount_controlledModAddConstGate`), on the actual gate.
-/
import FormalRV.Arithmetic.ModularAdder.Gidney.Correctness
import FormalRV.Arithmetic.ModularAdder.Gidney.TimeCount
import FormalRV.Arithmetic.Adder.Gidney
import FormalRV.Arithmetic.Windowed.WindowedCircuit
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit

/-- The adder input encoding vanishes at every qubit at or above the register top `3n+2`
    (`adder_n_qubits n`): read/target positions there have window index `≥ n`, and carry positions
    are always clean. -/
theorem adder_input_F_above (n a b k : Nat) (hk : 3 * n + 2 ≤ k) :
    adder_input_F n a b k = false := by
  have hd : ¬ (k / 3 < n) := by omega
  unfold adder_input_F
  split <;> simp [hd]

/-! ## §1. Per-step locality (the reusable frame lemma). -/

/-- **The controlled modular constant-adder is local above its block, save its flag.**  For any
    qubit `q ≥ 3(bits+1)` with `q ≠ flagIdx`, `controlledModAddConstGate bits N c controlIdx flagIdx`
    leaves `q` unchanged.  The eight-step pipeline touches only the `adder_input_F (bits+1)` block and
    the flag `flagIdx`: each `conditionalAddConstGate (bits+1)` fixes positions `≥ 3(bits+1)` (its
    control/flag is never a target), and the two `CCX` and the `CX` only ever target `flagIdx`.  In
    particular the control index `controlIdx` is fixed — it appears solely as a control — which is what
    lets many such gates fold over distinct control bits without disturbing one another. -/
theorem controlledModAddConstGate_frame (bits N c controlIdx flagIdx : Nat)
    (f : Nat → Bool) (q : Nat) (hq : 3 * (bits + 1) ≤ q) (hqf : q ≠ flagIdx) :
    Gate.applyNat (controlledModAddConstGate bits N c controlIdx flagIdx) f q = f q := by
  unfold controlledModAddConstGate
  simp only [Gate.applyNat_seq, Gate.applyNat_CCX, Gate.applyNat_CX]
  repeat first
    | rw [update_neq _ _ _ _ hqf]
    | rw [conditionalAddConstGate_preserves_above_not_flag (bits + 1) _ _ _ q hq]

/-! ## §2. The loop4 accumulation fold. -/

/-- **Loop4 masked truncated accumulation as a welded gate.**  `steps` is a list of
    `(controlIdx, constant)` pairs; folding the verified controlled modular constant-adder produces a
    single `Gate` that, for each step, adds the step's constant into the accumulator modulo `Q` iff
    the step's control bit is set — the paper's `Q_acc += C[…] (mod trunc)` chain. -/
def loop4Accumulate (bits Q flagIdx : Nat) (steps : List (Nat × Nat)) : Gate :=
  steps.foldl (fun g s => Gate.seq g (controlledModAddConstGate bits Q s.2 s.1 flagIdx)) Gate.I

/-- **The fold fixes everything strictly above the shared flag.**  When every step's control index is
    `≤ flagIdx` and shares the flag `flagIdx`, the accumulation touches only `[0, flagIdx]`, so every
    qubit `> flagIdx` is untouched — the framing backbone for welding the accumulator above the
    residue registers. -/
theorem loop4Accumulate_fixes_above (bits Q flagIdx : Nat) (steps : List (Nat × Nat))
    (f : Nat → Bool) (q : Nat) (hq : flagIdx < q) (hb : 3 * (bits + 1) ≤ flagIdx) :
    Gate.applyNat (loop4Accumulate bits Q flagIdx steps) f q = f q := by
  unfold loop4Accumulate
  induction steps using List.reverseRecOn generalizing f with
  | nil => rfl
  | append_singleton ss s ih =>
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Gate.applyNat_seq,
          controlledModAddConstGate_frame bits Q s.2 s.1 flagIdx _ q (by omega) (by omega)]
      exact ih f

/-! ## §3. Resource — exact Toffoli count on the actual gate. -/

/-- **Resource (exact).**  Each step is one `controlledModAddConstGate bits …` costing
    `70·(bits+1)+14` Toffolis (independent of the constant / indices, `tcount_controlledModAddConstGate`
    with `bits = (bits-1)+1`), so the fold costs `steps.length · (70·(bits+1)+14)` — counted on the
    real `Gate`. -/
theorem loop4Accumulate_tcount (bits Q flagIdx : Nat) (hbits : 1 ≤ bits)
    (steps : List (Nat × Nat)) :
    tcount (loop4Accumulate bits Q flagIdx steps)
      = steps.length * (70 * (bits + 1) + 14) := by
  obtain ⟨n, rfl⟩ : ∃ n, bits = n + 1 := ⟨bits - 1, by omega⟩
  have hstep : ∀ s : Nat × Nat,
      tcount (controlledModAddConstGate (n + 1) Q s.2 s.1 flagIdx) = 70 * (n + 1 + 1) + 14 := by
    intro s
    rw [tcount_controlledModAddConstGate n Q s.2 s.1 flagIdx]
  rw [loop4Accumulate,
      tcount_foldl_seq_const _ (70 * (n + 1 + 1) + 14) hstep steps Gate.I,
      show tcount Gate.I = 0 from rfl, Nat.zero_add]

/-! ## §4. Control-routed loop4 — the value identity.

  The raw `loop4Accumulate` fold above places each step's control at an out-of-band index, which makes
  the *value* identity awkward: the modular adder's correctness (`controlledModAddConst_correct`) is
  stated for an input with exactly one out-of-band control set, but a fold's intermediate state has ALL
  the residue controls set at once, and prefix-congruence (`Gate.applyNat_congr`) then can't be used.

  The fix is control ROUTING (as in real circuits): keep the residue-bit controls ABOVE a shared
  flag, and for each step copy the relevant residue bit down into a single fixed low control slot,
  run the controlled modular add there, and copy it back to clear.  The controlled adder's active
  window is then just `[0, flag+1)` = block ⊕ low-slot ⊕ flag — no other control sits in it — so
  prefix-congruence applies and the step's value action is exactly the verified `(acc + c) mod Q`. -/

/-- The canonical low control slot (just above the `(bits+1)`-adder block). -/
def loBase (bits : Nat) : Nat := adder_n_qubits (bits + 1)

/-- **One control-routed loop4 step.**  Copy residue bit `srcCtrl` into the low slot `loBase bits`,
    add `c` (mod `Q`) into the accumulator conditioned on it, then copy `srcCtrl` back to clear the
    slot.  The flag is the fixed index `loBase bits + 1`; `srcCtrl` must sit above it. -/
def loop4StepRouted (bits Q c srcCtrl : Nat) : Gate :=
  Gate.seq (Gate.CX srcCtrl (loBase bits))
    (Gate.seq (controlledModAddConstGate bits Q c (loBase bits) (loBase bits + 1))
      (Gate.CX srcCtrl (loBase bits)))

/-- **Per-step advance (the routed value step).**  From a clean accumulator state — block encodes
    `acc` (`< Q`), low slot and flag clean, `srcCtrl` above the flag — the routed step leaves the block
    encoding `(acc + (if F srcCtrl then c else 0)) mod Q`, the low slot and flag clean again, and every
    qubit above the flag (in particular all residue controls) untouched. -/
theorem loop4StepRouted_advance
    (bits Q c srcCtrl acc : Nat) (F : Nat → Bool)
    (hbits : 1 ≤ bits) (hQpos : 0 < Q) (hQ : Q ≤ 2 ^ bits) (hcpos : 0 < c) (hcQ : c < Q)
    (hacc : acc < Q) (hsrc : loBase bits + 1 < srcCtrl)
    (hblock : ∀ p, p < loBase bits → F p = adder_input_F (bits + 1) 0 acc p)
    (hlo : F (loBase bits) = false) (hflag : F (loBase bits + 1) = false) :
    (∀ p, p < loBase bits →
        Gate.applyNat (loop4StepRouted bits Q c srcCtrl) F p
          = adder_input_F (bits + 1) 0 ((acc + (if F srcCtrl then c else 0)) % Q) p)
    ∧ Gate.applyNat (loop4StepRouted bits Q c srcCtrl) F (loBase bits) = false
    ∧ Gate.applyNat (loop4StepRouted bits Q c srcCtrl) F (loBase bits + 1) = false
    ∧ (∀ p, loBase bits + 1 < p →
        Gate.applyNat (loop4StepRouted bits Q c srcCtrl) F p = F p) := by
  -- Layout facts.
  have hBval : loBase bits = 3 * (bits + 1) + 2 := rfl
  set B := loBase bits with hBdef
  set bC : Bool := F srcCtrl with hbC
  -- The two accumulator-value forms agree.
  have hnewacc : (acc + (if bC then c else 0)) % Q = (if bC then (acc + c) % Q else acc) := by
    by_cases hb : bC
    · simp [hb]
    · simp [hb, Nat.mod_eq_of_lt hacc]
  -- The routed gate applied at any qubit, in nested form.
  have happ : ∀ q, Gate.applyNat (loop4StepRouted bits Q c srcCtrl) F q
      = Gate.applyNat (Gate.CX srcCtrl B)
          (Gate.applyNat (controlledModAddConstGate bits Q c B (B + 1))
            (Gate.applyNat (Gate.CX srcCtrl B) F)) q := by
    intro q; unfold loop4StepRouted; rw [Gate.applyNat_seq, Gate.applyNat_seq]
  -- F1 := after the down-routing CX.
  have hF1 : Gate.applyNat (Gate.CX srcCtrl B) F = update F B bC := by
    rw [Gate.applyNat_CX, hlo, Bool.false_xor]
  set F1 := update F B bC with hF1def
  -- Canonical single-control input C1 that F1 matches on the adder's window.
  set C1 := update (adder_input_F (bits + 1) 0 acc) B bC with hC1def
  have hagree : ∀ i, i < B + 2 → F1 i = C1 i := by
    intro i hi
    rcases eq_or_ne i B with rfl | hiB
    · simp [hF1def, hC1def]
    · rw [hF1def, hC1def, update_neq _ _ _ _ hiB, update_neq _ _ _ _ hiB]
      rcases lt_or_ge i B with hlt | hge
      · exact hblock i hlt
      · have hiB1 : i = B + 1 := by omega
        rw [hiB1, hflag, adder_input_F_above (bits + 1) 0 acc (B + 1) (by omega)]
  -- The controlled adder is well typed on `[0, B+2)`; congruence transfers its action from C1 to F1.
  have hwt : Gate.WellTyped (B + 1 + 1) (controlledModAddConstGate bits Q c B (B + 1)) :=
    controlledModAddConstGate_wellTyped bits Q c B (B + 1) hbits (le_refl _) (Nat.lt_succ_self B)
  have hcong : ∀ p, p < B + 2 →
      Gate.applyNat (controlledModAddConstGate bits Q c B (B + 1)) F1 p
        = Gate.applyNat (controlledModAddConstGate bits Q c B (B + 1)) C1 p := fun p hp =>
    Gate.applyNat_congr hwt F1 C1 hagree p (by omega)
  -- The verified value action on the canonical input.
  have hcorr : Gate.applyNat (controlledModAddConstGate bits Q c B (B + 1)) C1
      = update (adder_input_F (bits + 1) 0 (if bC then (acc + c) % Q else acc)) B bC :=
    controlledModAddConst_correct bits Q c acc bC B (B + 1) hbits hQpos hQ hacc hcpos hcQ
      (le_refl _) (Nat.lt_succ_self B)
  -- F2 := after the controlled modular add.  Value on the window, frame above.
  set F2 := Gate.applyNat (controlledModAddConstGate bits Q c B (B + 1)) F1 with hF2def
  have hF2_win : ∀ p, p < B + 2 →
      F2 p = update (adder_input_F (bits + 1) 0 (if bC then (acc + c) % Q else acc)) B bC p := by
    intro p hp; rw [hcong p hp, hcorr]
  have hF2_above : ∀ p, B + 2 ≤ p → F2 p = F1 p := by
    intro p hp
    exact controlledModAddConstGate_frame bits Q c B (B + 1) F1 p (by omega) (by omega)
  have hsrcB : srcCtrl ≠ B := by omega
  have hF2_src : F2 srcCtrl = bC := by
    rw [hF2_above srcCtrl (by omega), hF1def, update_neq _ _ _ _ hsrcB]
  have hF2_B : F2 B = bC := by
    rw [hF2_win B (by omega)]; simp
  -- The up-routing CX clears the low slot.
  have hclear : xor (F2 B) (F2 srcCtrl) = false := by rw [hF2_B, hF2_src]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [happ p, hF1, Gate.applyNat_CX, ← hF2def, hclear, update_neq _ _ _ _ (by omega : p ≠ B),
        hF2_win p (by omega), update_neq _ _ _ _ (by omega : p ≠ B), hnewacc]
  · rw [happ B, hF1, Gate.applyNat_CX, ← hF2def, hclear]; simp
  · rw [happ (B + 1), hF1, Gate.applyNat_CX, ← hF2def, hclear,
        update_neq _ _ _ _ (by omega : B + 1 ≠ B),
        hF2_win (B + 1) (by omega), update_neq _ _ _ _ (by omega : B + 1 ≠ B),
        adder_input_F_above (bits + 1) 0 _ (B + 1) (by omega)]
  · intro p hp
    rw [happ p, hF1, Gate.applyNat_CX, ← hF2def, hclear, update_neq _ _ _ _ (by omega : p ≠ B),
        hF2_above p (by omega), hF1def, update_neq _ _ _ _ (by omega : p ≠ B)]

/-! ## §5. The routed loop4 fold and its value identity. -/

/-- **The control-routed loop4 accumulation.**  Folds the routed step over a list of
    `(srcCtrl, constant)` pairs (one per residue bit that contributes) — a single concrete `Gate`. -/
def loop4Routed (bits Q : Nat) (steps : List (Nat × Nat)) : Gate :=
  steps.foldl (fun g s => Gate.seq g (loop4StepRouted bits Q s.2 s.1)) Gate.I

/-- The classical value the routed fold accumulates: start at `acc0`, and for each step
    `(srcCtrl, c)` add `c` modulo `Q` iff the source control bit `F srcCtrl` is set. -/
def loop4Val (Q : Nat) (F : Nat → Bool) (acc0 : Nat) (steps : List (Nat × Nat)) : Nat :=
  steps.foldl (fun acc s => (acc + (if F s.1 then s.2 else 0)) % Q) acc0

/-- The accumulated value always stays below `Q` (each step reduces mod `Q`; the seed is `< Q`). -/
theorem loop4Val_lt (Q : Nat) (F : Nat → Bool) (hQ : 0 < Q) :
    ∀ (steps : List (Nat × Nat)) (acc0 : Nat), acc0 < Q → loop4Val Q F acc0 steps < Q := by
  intro steps
  induction steps with
  | nil => intro acc0 h; exact h
  | cons s ss ih =>
      intro acc0 _
      exact ih _ (Nat.mod_lt _ hQ)

/-- **★ ROUTED MASKED-DOT ACCUMULATION — VALUE IDENTITY (welded circuit) ★.**  On a clean accumulator
    input — block encodes `acc0 < Q`, the low control slot and flag clean, and each step's residue
    control above the flag — the routed fold `loop4Routed` leaves the block encoding
    `loop4Val Q F acc0 steps = (acc0 + ∑_{steps with control set} c) mod Q`, with the low slot and flag
    returned clean and every residue control preserved.  A genuine welded `Gate` (reusing the verified
    modular constant-adder), not a meta-level `Nat` computation — GENERIC in the step list; it matches
    the paper's SIMPLE-code loop4 only when the step constants are the paper's `C_{j,k}` (and even then
    it is the UNWINDOWED skeleton, not the paper's windowed loop4 row — see the file header). -/
theorem loop4Routed_value (bits Q : Nat) (F : Nat → Bool) (hbits : 1 ≤ bits)
    (hQpos : 0 < Q) (hQ : Q ≤ 2 ^ bits) :
    ∀ (steps : List (Nat × Nat)) (acc0 : Nat),
      acc0 < Q →
      (∀ s ∈ steps, 0 < s.2 ∧ s.2 < Q) →
      (∀ s ∈ steps, loBase bits + 1 < s.1) →
      (∀ p, p < loBase bits → F p = adder_input_F (bits + 1) 0 acc0 p) →
      F (loBase bits) = false → F (loBase bits + 1) = false →
      (∀ p, p < loBase bits →
          Gate.applyNat (loop4Routed bits Q steps) F p
            = adder_input_F (bits + 1) 0 (loop4Val Q F acc0 steps) p)
      ∧ Gate.applyNat (loop4Routed bits Q steps) F (loBase bits) = false
      ∧ Gate.applyNat (loop4Routed bits Q steps) F (loBase bits + 1) = false
      ∧ (∀ p, loBase bits + 1 < p → Gate.applyNat (loop4Routed bits Q steps) F p = F p) := by
  intro steps
  induction steps using List.reverseRecOn with
  | nil =>
      intro acc0 hacc0 _ _ hblock hlo hflag
      refine ⟨fun p hp => ?_, ?_, ?_, fun p _ => ?_⟩
      · show Gate.applyNat Gate.I F p = _; rw [Gate.applyNat_I]; exact hblock p hp
      · show Gate.applyNat Gate.I F (loBase bits) = false; rw [Gate.applyNat_I]; exact hlo
      · show Gate.applyNat Gate.I F (loBase bits + 1) = false; rw [Gate.applyNat_I]; exact hflag
      · show Gate.applyNat Gate.I F p = F p; rw [Gate.applyNat_I]
  | append_singleton ss s ih =>
      intro acc0 hacc0 hconst hsrc hblock hlo hflag
      -- peel the last step
      have hstep : loop4Routed bits Q (ss ++ [s])
          = Gate.seq (loop4Routed bits Q ss) (loop4StepRouted bits Q s.2 s.1) := by
        rw [loop4Routed, loop4Routed, List.foldl_append]; rfl
      have hvalstep : loop4Val Q F acc0 (ss ++ [s])
          = (loop4Val Q F acc0 ss + (if F s.1 then s.2 else 0)) % Q := by
        rw [loop4Val, loop4Val, List.foldl_append]; rfl
      -- IH gives the clean state after `ss`
      have hmem_ss : ∀ x ∈ ss, x ∈ ss ++ [s] := fun x hx => List.mem_append.mpr (Or.inl hx)
      obtain ⟨ihblock, ihlo, ihflag, ihabove⟩ :=
        ih acc0 hacc0 (fun x hx => hconst x (hmem_ss x hx)) (fun x hx => hsrc x (hmem_ss x hx))
          hblock hlo hflag
      set G := Gate.applyNat (loop4Routed bits Q ss) F with hGdef
      -- facts about the last step
      have hs_mem : s ∈ ss ++ [s] := List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      obtain ⟨hcpos, hcQ⟩ := hconst s hs_mem
      have hsSrc : loBase bits + 1 < s.1 := hsrc s hs_mem
      have haccS : loop4Val Q F acc0 ss < Q := loop4Val_lt Q F hQpos ss acc0 hacc0
      have hGsrc : G s.1 = F s.1 := ihabove s.1 hsSrc
      -- apply the per-step advance to `G`
      obtain ⟨stpblock, stplo, stpflag, stpabove⟩ :=
        loop4StepRouted_advance bits Q s.2 s.1 (loop4Val Q F acc0 ss) G hbits hQpos hQ hcpos hcQ
          haccS hsSrc ihblock ihlo ihflag
      have happ : ∀ q, Gate.applyNat (loop4Routed bits Q (ss ++ [s])) F q
          = Gate.applyNat (loop4StepRouted bits Q s.2 s.1) G q := by
        intro q; rw [hstep, Gate.applyNat_seq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [happ p, stpblock p hp, hGsrc, hvalstep]
      · rw [happ (loBase bits), stplo]
      · rw [happ (loBase bits + 1), stpflag]
      · intro p hp
        rw [happ p, stpabove p hp]; exact ihabove p hp

/-- **Resource — exact T-count of the routed fold.**  Control routing (two CX per step) adds no
    T-gates, so the routed accumulation costs the same `steps.length · (70·(bits+1)+14)` as the raw
    one — counted on the real `Gate`. -/
theorem loop4Routed_tcount (bits Q : Nat) (hbits : 1 ≤ bits) (steps : List (Nat × Nat)) :
    tcount (loop4Routed bits Q steps) = steps.length * (70 * (bits + 1) + 14) := by
  obtain ⟨n, rfl⟩ : ∃ n, bits = n + 1 := ⟨bits - 1, by omega⟩
  have hstep : ∀ s : Nat × Nat,
      tcount (loop4StepRouted (n + 1) Q s.2 s.1) = 70 * (n + 1 + 1) + 14 := by
    intro s
    show tcount (Gate.seq (Gate.CX s.1 (loBase (n + 1)))
        (Gate.seq (controlledModAddConstGate (n + 1) Q s.2 (loBase (n + 1)) (loBase (n + 1) + 1))
          (Gate.CX s.1 (loBase (n + 1))))) = _
    simp only [tcount]
    rw [tcount_controlledModAddConstGate n Q s.2 (loBase (n + 1)) (loBase (n + 1) + 1)]
    omega
  rw [loop4Routed, tcount_foldl_seq_const _ (70 * (n + 1 + 1) + 14) hstep steps Gate.I,
      show tcount Gate.I = 0 from rfl, Nat.zero_add]

end FormalRV.CFS

#verify_clean FormalRV.CFS.adder_input_F_above
#verify_clean FormalRV.CFS.controlledModAddConstGate_frame
#verify_clean FormalRV.CFS.loop4Accumulate_fixes_above
#verify_clean FormalRV.CFS.loop4Accumulate_tcount
#verify_clean FormalRV.CFS.loop4StepRouted_advance
#verify_clean FormalRV.CFS.loop4Val_lt
#verify_clean FormalRV.CFS.loop4Routed_value
#verify_clean FormalRV.CFS.loop4Routed_tcount
