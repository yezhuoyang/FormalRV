/-
  FormalRV.QEC.Semantics.CliffordGadget
  ─────────────────────────────────────
  **★★★ THE COMPILED CLIFFORD CIRCUIT IMPLEMENTS THE PPM.**

  Everything above this module says which OPERATOR a PPM instruction names on the LP code.  This
  module closes the last link of the lowering chain: an explicit Clifford circuit — ancilla,
  two-qubit gates, one ancilla measurement — and a proof that what it measures IS that operator.

  The example is the one that matters: the joint logical measurement a **logical CNOT** performs.
  `cnotGate` (`GateDictionary.lean:68`) implements `CNOT(c,t)` as `(Z_c X_t)_{π/4}` and two
  single-qubit quarter rotations, and the joint `Z̄_c X̄_t` measurement is the part that touches
  two logical qubits at once — the part a CSS merge cannot do in one axis and the part everything
  in `BlockHomogeneous` was about.

  ## What was missing, and why

  `Framework.CliffordConj` already verifies the two HOMOGENEOUS gadgets — `measGadgetConj` for a
  pure `Z`-type product, `xMeasGadgetConj` for a pure `X`-type one, each with a parametric
  characterization.  Neither can measure a MIXED product: with the ancilla in `|+⟩`, `CNOT(a→j)`
  spreads `X` to `j`, and no CNOT direction spreads `Z` from an `X`-type ancilla.  The missing
  coupling is `CZ`, which the repository had no conjugation rule for.

  §1 supplies `czConj`, §2 its fold, §3 the mixed gadget

      ancilla `|+⟩` — CNOT(a→i) for i in the X-support — CZ(a,j) for j in the Z-support — measure X_a

  and its parametric characterization, and §4 instantiates it on two `lp15` blocks at the exact
  supports the encoded `Z̄ ⊗ X̄` has.

  ## ⚠ SCOPE

  This is the JOINT PAULI MEASUREMENT of the CNOT's PPM.  The `π/4` rotation on top of it needs a
  magic state and a conditional correction; that is not claimed here.  Heisenberg picture, so the
  statement is about the measured observable, not about the post-measurement branch signs.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.LoweringComplete
import FormalRV.PPM.Rules.CliffordConj
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.CG

open FormalRV.Framework.LDPC
open FormalRV.Framework.PauliSem
open FormalRV.Framework.CliffordConj
open FormalRV.QEC
open FormalRV.QEC.LogicalFinder
open FormalRV.QEC.Semantics.Enc

/-! ## §1. ★ THE MISSING COUPLING: `CZ` CONJUGATION. -/

/-- Conjugate `p` by `CZ(a, j)`: `z_j ⊕= x_a` and `z_a ⊕= x_j`, with both X-parts fixed.  This is
the coupling that turns an `X`-type ancilla observable into a `Z` on a data qubit — the half of
the mixed gadget `cnotConj` cannot express. -/
def czConj (a j : Nat) (p : PauliString) : PauliString :=
  let pa := p.ops.getD a .I
  let pj := p.ops.getD j .I
  let (xa, za) := toSym pa
  let (xj, zj) := toSym pj
  let pa' := ofSym (xa, xor za xj)
  let pj' := ofSym (xj, xor zj xa)
  { phase := p.phase
    ops   := (p.ops.set a pa').set j pj' }

/-- Sanity, on two qubits: `CZ` maps `X⊗I ↦ X⊗Z` and fixes `Z⊗I`. -/
theorem cz_table :
    czConj 0 1 ⟨Phase.plus, [Pauli.X, Pauli.I]⟩ = ⟨Phase.plus, [Pauli.X, Pauli.Z]⟩
    ∧ czConj 0 1 ⟨Phase.plus, [Pauli.Z, Pauli.I]⟩ = ⟨Phase.plus, [Pauli.Z, Pauli.I]⟩ := by
  refine ⟨by decide, by decide⟩

theorem cz_len (p : PauliString) (a j : Nat) :
    (czConj a j p).ops.length = p.ops.length := by
  simp [czConj, List.length_set]

theorem cz_phase (p : PauliString) (a j : Nat) : (czConj a j p).phase = p.phase := by
  simp [czConj]

/-- `CZ(a,j)` writes `Z` on the data qubit when the ancilla reads `X` and the data reads `I`. -/
theorem cz_target (p : PauliString) (a j : Nat) (hj : j < p.ops.length) (hja : j ≠ a)
    (hca : p.ops.getD a .I = Pauli.X) (hcj : p.ops.getD j .I = Pauli.I) :
    (czConj a j p).ops.getD j .I = Pauli.Z := by
  simp only [czConj, hca, hcj, toSym, ofSym, Bool.xor_false, Bool.false_xor]
  rw [List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by simp [List.length_set]; omega)]
  rfl

/-- ...and leaves the ancilla reading `X`, because the data's X-part is absent. -/
theorem cz_anc (p : PauliString) (a j : Nat) (ha : a < p.ops.length) (hja : j ≠ a)
    (hca : p.ops.getD a .I = Pauli.X) (hcj : p.ops.getD j .I = Pauli.I) :
    (czConj a j p).ops.getD a .I = Pauli.X := by
  simp only [czConj, hca, hcj, toSym, ofSym, Bool.xor_false, Bool.false_xor]
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simpa using ha)]
  rfl

/-- `CZ(a,j)` touches nothing else. -/
theorem cz_other (p : PauliString) (a j k : Nat) (hka : k ≠ a) (hkj : k ≠ j) :
    (czConj a j p).ops.getD k .I = p.ops.getD k .I := by
  simp only [czConj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

/-! ## §2. ★ THE `CZ` FOLD. -/

/-- Conjugate the ancilla observable back through `CZ(a, j)` for every `j` in the Z-support. -/
def czFold (zsupp : List Nat) (a : Nat) (p : PauliString) : PauliString :=
  zsupp.foldl (fun q j => czConj a j q) p

theorem czFold_len (zsupp : List Nat) (a : Nat) : ∀ p : PauliString,
    (czFold zsupp a p).ops.length = p.ops.length := by
  unfold czFold
  induction zsupp with
  | nil => intro p; rfl
  | cons j rest ih => intro p; simp only [List.foldl_cons]; rw [ih, cz_len]

/-- Positions outside the support and the ancilla are untouched by the fold. -/
theorem czFold_untouched (zsupp : List Nat) (a k : Nat) (hka : k ≠ a) :
    ∀ p : PauliString, k ∉ zsupp → (czFold zsupp a p).ops.getD k .I = p.ops.getD k .I := by
  unfold czFold
  induction zsupp with
  | nil => intro p _; rfl
  | cons j rest ih =>
    intro p hk
    simp only [List.foldl_cons]
    have hkj : k ≠ j := fun h => hk (h ▸ List.mem_cons_self ..)
    rw [ih (czConj a j p) (fun h => hk (List.mem_cons_of_mem _ h)), cz_other p a j k hka hkj]

/-- The ancilla still reads `X` after the whole fold. -/
theorem czFold_anc (zsupp : List Nat) (a : Nat) : ∀ p : PauliString, a < p.ops.length →
    a ∉ zsupp → zsupp.Nodup → p.ops.getD a .I = Pauli.X →
    (∀ j ∈ zsupp, p.ops.getD j .I = Pauli.I) →
    (czFold zsupp a p).ops.getD a .I = Pauli.X := by
  unfold czFold
  induction zsupp with
  | nil => intro p _ _ _ hca _; simpa using hca
  | cons j rest ih =>
    intro p ha hanc hnd hca hctrl
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    have hja : j ≠ a := fun h => hanc (h ▸ List.mem_cons_self ..)
    have hcj : p.ops.getD j .I = Pauli.I := hctrl j (List.mem_cons_self ..)
    apply ih (czConj a j p)
    · rw [cz_len]; exact ha
    · exact fun h => hanc (List.mem_cons_of_mem _ h)
    · exact hnd.2
    · exact cz_anc p a j ha hja hca hcj
    · intro m hm
      have hmj : m ≠ j := fun h => hnd.1 (h ▸ hm)
      have hma : m ≠ a := fun h => hanc (h ▸ List.mem_cons_of_mem _ hm)
      rw [cz_other p a j m hma hmj]
      exact hctrl m (List.mem_cons_of_mem _ hm)

/-- **★★ EVERY Z-SUPPORT QUBIT ENDS UP READING `Z`.** -/
theorem czFold_target (zsupp : List Nat) (a : Nat) : ∀ p : PauliString, a < p.ops.length →
    a ∉ zsupp → zsupp.Nodup → p.ops.getD a .I = Pauli.X →
    (∀ j ∈ zsupp, j < p.ops.length) → (∀ j ∈ zsupp, p.ops.getD j .I = Pauli.I) →
    ∀ k ∈ zsupp, (czFold zsupp a p).ops.getD k .I = Pauli.Z := by
  unfold czFold
  induction zsupp with
  | nil => intro p _ _ _ _ _ _ k hk; cases hk
  | cons j rest ih =>
    intro p ha hanc hnd hca hrange hctrl k hk
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    have hja : j ≠ a := fun h => hanc (h ▸ List.mem_cons_self ..)
    have hcj : p.ops.getD j .I = Pauli.I := hctrl j (List.mem_cons_self ..)
    have hjr : j < p.ops.length := hrange j (List.mem_cons_self ..)
    rcases List.mem_cons.mp hk with rfl | hk'
    · -- the head: written now, and never touched again
      show (czFold rest a (czConj a k p)).ops.getD k .I = Pauli.Z
      rw [czFold_untouched rest a k hja (czConj a k p) hnd.1]
      exact cz_target p a k hjr hja hca hcj
    · refine ih (czConj a j p) (by rw [cz_len]; exact ha)
        (fun h => hanc (List.mem_cons_of_mem _ h)) hnd.2
        (cz_anc p a j ha hja hca hcj)
        (fun m hm => by rw [cz_len]; exact hrange m (List.mem_cons_of_mem _ hm))
        ?_ k hk'
      intro m hm
      have hmj : m ≠ j := fun h => hnd.1 (h ▸ hm)
      have hma : m ≠ a := fun h => hanc (h ▸ List.mem_cons_of_mem _ hm)
      rw [cz_other p a j m hma hmj]
      exact hctrl m (List.mem_cons_of_mem _ hm)

/-! ## §3. ★★★ THE MIXED GADGET AND ITS CHARACTERIZATION. -/

/-- **THE COMPILED CIRCUIT**, in the Heisenberg picture: conjugate the measured ancilla observable
`X_a` back through `CNOT(a→i)` for the X-support, then `CZ(a,j)` for the Z-support. -/
def mixedMeasConj (xsupp zsupp : List Nat) (a : Nat) (p : PauliString) : PauliString :=
  czFold zsupp a (xMeasGadgetConj xsupp a p)

/-- **★★★ THE CIRCUIT MEASURES THE MIXED PRODUCT.**  On a canonical input — ancilla `|+⟩`, data
identity — the conjugated observable reads `X` on the X-support, `Z` on the Z-support, `X` on the
ancilla, and nothing anywhere else.  That is exactly `(∏_{i∈X} X_i)(∏_{j∈Z} Z_j) · X_a`.

Parametric in both supports, the ancilla and the width. -/
theorem mixedMeas_characterization
    (xsupp zsupp : List Nat) (a : Nat) (p : PauliString)
    (ha : a < p.ops.length) (hax : a ∉ xsupp) (haz : a ∉ zsupp)
    (hndx : xsupp.Nodup) (hndz : zsupp.Nodup)
    (hdisj : ∀ i ∈ xsupp, i ∉ zsupp)
    (hca : p.ops.getD a .I = Pauli.X)
    (hrx : ∀ i ∈ xsupp, i < p.ops.length) (hrz : ∀ j ∈ zsupp, j < p.ops.length)
    (hix : ∀ i ∈ xsupp, p.ops.getD i .I = Pauli.I)
    (hiz : ∀ j ∈ zsupp, p.ops.getD j .I = Pauli.I) :
    (∀ i ∈ xsupp, (mixedMeasConj xsupp zsupp a p).ops.getD i .I = Pauli.X)
    ∧ (∀ j ∈ zsupp, (mixedMeasConj xsupp zsupp a p).ops.getD j .I = Pauli.Z)
    ∧ (mixedMeasConj xsupp zsupp a p).ops.getD a .I = Pauli.X
    ∧ (∀ m, m ≠ a → m ∉ xsupp → m ∉ zsupp →
        (mixedMeasConj xsupp zsupp a p).ops.getD m .I = p.ops.getD m .I) := by
  obtain ⟨hxX, hxA, hxU⟩ :=
    xMeasGadget_characterization xsupp a p ha hax hndx hca hrx hix
  set q := xMeasGadgetConj xsupp a p with hq
  have hqlen : q.ops.length = p.ops.length := by
    rw [hq]; exact xgadget_len xsupp a p
  have hqa : q.ops.getD a .I = Pauli.X := hxA
  have hqz : ∀ j ∈ zsupp, q.ops.getD j .I = Pauli.I := by
    intro j hj
    have hja : j ≠ a := fun h => haz (h ▸ hj)
    have hjx : j ∉ xsupp := fun h => hdisj j h hj
    rw [hxU j hja hjx]
    exact hiz j hj
  have hqzr : ∀ j ∈ zsupp, j < q.ops.length := by
    intro j hj; rw [hqlen]; exact hrz j hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hia : i ≠ a := fun h => hax (h ▸ hi)
    have hiz' : i ∉ zsupp := hdisj i hi
    show (czFold zsupp a q).ops.getD i .I = Pauli.X
    rw [czFold_untouched zsupp a i hia q hiz']
    exact hxX i hi
  · intro j hj
    exact czFold_target zsupp a q (by rw [hqlen]; exact ha) haz hndz hqa hqzr hqz j hj
  · exact czFold_anc zsupp a q (by rw [hqlen]; exact ha) haz hndz hqa hqz
  · intro m hma hmx hmz
    show (czFold zsupp a q).ops.getD m .I = p.ops.getD m .I
    rw [czFold_untouched zsupp a m hma q hmz]
    exact hxU m hma hmx

/-! ## §4. ★★★ THE LOGICAL CNOT, ON TWO `lp15` BLOCKS.

Program qubit 0 sits at basis index 0 (block 0) and program qubit 1 at basis index 3 (block 1),
which is `LoweringComplete.addr`.  The CNOT's joint measurement is `Z̄₀ X̄₃`, and its encoded
supports are read off the certified basis. -/

/-- The two-block memory: 30 physical qubits, 6 logical slots. -/
def B2 : EncBasis := DS.lpShorBasis 2

/-- The set bits of a support vector, as qubit indices. -/
def suppIdx (v : BoolVec) : List Nat :=
  v.zipIdx.filterMap (fun p => if p.1 then some p.2 else none)

/-- The logical selector for `Z̄` on program qubit 0 (basis index 0). -/
def zsel : BoolVec := [true, false, false, false, false, false]

/-- The logical selector for `X̄` on program qubit 1 (basis index 3). -/
def xsel : BoolVec := [false, false, false, true, false, false]

/-- **★ THE ENCODED SUPPORTS, READ OFF THE CERTIFIED BASIS.**  `Z̄₀` lands on physical qubits 2
and 6 of block 0; `X̄₃` on 17 and 18, i.e. qubits 2 and 3 of block 1. -/
theorem cnot_supports :
    suppIdx (encSupp 30 zsel B2.Z) = [2, 6]
    ∧ suppIdx (encSupp 30 xsel B2.X) = [17, 18] := by
  refine ⟨by decide, by decide⟩

/-- The canonical input: 30 data qubits reading `I`, ancilla 30 reading `X` (i.e. `|+⟩`). -/
def ancIn : PauliString :=
  ⟨Phase.plus, (List.range 31).map (fun i => if i = 30 then Pauli.X else Pauli.I)⟩

/-- The observable the compiled circuit measures, written out. -/
def cnotTarget : PauliString :=
  ⟨Phase.plus, (List.range 31).map (fun i =>
    if i = 17 ∨ i = 18 then Pauli.X
    else if i = 2 ∨ i = 6 then Pauli.Z
    else if i = 30 then Pauli.X
    else Pauli.I)⟩

/-- **★★★ THE COMPILED CLIFFORD CIRCUIT IMPLEMENTS THE PPM.**

The circuit — ancilla in `|+⟩`, `CNOT(30→17)`, `CNOT(30→18)`, `CZ(30,2)`, `CZ(30,6)`, measure
`X₃₀` — measures exactly `X₁₇X₁₈ · Z₂Z₆ · X₃₀`, and `X₁₇X₁₈ · Z₂Z₆` is the encoded image of the
logical `Z̄₀X̄₃` that a CNOT between program qubits 0 and 1 names.

Evaluated, not assumed: this is the circuit run in the Heisenberg picture. -/
theorem cnot_gadget_implements_ppm :
    mixedMeasConj [17, 18] [2, 6] 30 ancIn = cnotTarget := by decide

/-- ...and the same fact through the PARAMETRIC characterization, so the concrete evaluation is
not the only evidence: every hypothesis is discharged at this instance. -/
theorem cnot_gadget_by_characterization :
    (∀ i ∈ [17, 18], (mixedMeasConj [17, 18] [2, 6] 30 ancIn).ops.getD i .I = Pauli.X)
    ∧ (∀ j ∈ [2, 6], (mixedMeasConj [17, 18] [2, 6] 30 ancIn).ops.getD j .I = Pauli.Z)
    ∧ (mixedMeasConj [17, 18] [2, 6] 30 ancIn).ops.getD 30 .I = Pauli.X := by
  obtain ⟨h1, h2, h3, _⟩ :=
    mixedMeas_characterization [17, 18] [2, 6] 30 ancIn
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h1, h2, h3⟩

/-! ## §5. ★ NON-VACUITY. -/

/-- **★ THE CIRCUIT IS NOT MEASURING THE IDENTITY**, and it is not measuring a homogeneous
product either — it genuinely carries both axes, which is the whole point. -/
theorem cnot_gadget_is_mixed :
    cnotTarget.ops.getD 2 .I = Pauli.Z
    ∧ cnotTarget.ops.getD 17 .I = Pauli.X
    ∧ cnotTarget.ops ≠ List.replicate 31 Pauli.I := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★★ AND THE `CZ` COUPLING IS LOAD-BEARING.**  Running the same circuit with `CNOT`s in place
of the `CZ`s — the only gadget `CliffordConj` had — measures a DIFFERENT operator: all-`X`, with
the Z-support wrong. -/
theorem cz_is_load_bearing :
    xMeasGadgetConj [17, 18, 2, 6] 30 ancIn ≠ cnotTarget := by decide

/-- **★ THE ANCILLA IS THE ONLY QUBIT OUTSIDE THE TWO SUPPORTS THAT MOVES.** -/
theorem cnot_gadget_is_local :
    (mixedMeasConj [17, 18] [2, 6] 30 ancIn).ops.getD 0 .I = Pauli.I
    ∧ (mixedMeasConj [17, 18] [2, 6] 30 ancIn).ops.getD 29 .I = Pauli.I := by
  refine ⟨by decide, by decide⟩

/-! ## §6. THE GATE. -/

#verify_clean cz_table
#verify_clean cz_len
#verify_clean cz_phase
#verify_clean cz_target
#verify_clean cz_anc
#verify_clean cz_other
#verify_clean czFold_len
#verify_clean czFold_untouched
#verify_clean czFold_anc
#verify_clean czFold_target
#verify_clean mixedMeas_characterization
#verify_clean cnot_supports
#verify_clean cnot_gadget_implements_ppm
#verify_clean cnot_gadget_by_characterization
#verify_clean cnot_gadget_is_mixed
#verify_clean cz_is_load_bearing
#verify_clean cnot_gadget_is_local

end FormalRV.QEC.Semantics.CG
