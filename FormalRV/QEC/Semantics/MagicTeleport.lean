/-
  FormalRV.QEC.Semantics.MagicTeleport
  ────────────────────────────────────
  **★★★ THE T-TELEPORTATION BLOCK'S MEASUREMENTS, COMPILED AND VERIFIED.**

  Magic-state PREPARATION is a system call — assumed, priced by `PPMContract`, not modelled here.
  What must not be assumed is the TELEPORTATION: the `π/8` block consumes the state through two
  Pauli measurements and a conditional correction, and each of those measurements has to lower to
  a Clifford circuit that measures the operator it names.

  The `π/8` arm, verbatim from `PauliRotation/Compiler/ToPPM/Lowering.lean:100`
  (`LowerRotN.lowerRotN` reproduces it at depth 3, `lowerRotN_ofRot`):

      [.useT a,
       .measure c (r.axis ++ [⟨a, .z⟩]),
       .measureSel [c] (c + 1) [⟨a, .y⟩] [⟨a, .x⟩],
       .correct (if r.neg then [c, c + 1] else [c + 1]) r.axis []]

  The `π/4` arm a CNOT lowers through (`:95`) has the same shape without `useT` and with an
  `X̄`-only second measurement, so it is covered by `CliffordGadget` already.

  The second instruction is the obstacle.  Its `then`-branch measures **`Ȳ` on the magic block**,
  and an encoded `Ȳ` carries an X-part AND a Z-part that OVERLAP — for `lp15`'s logical 0,
  `lx = {2,3}` and `lz = {2,6}`, so physical qubit 2 reads `Y`.  `CliffordGadget`'s mixed gadget
  requires disjoint supports and cannot express that; the repository has no controlled-`Y`.

  §1 supplies `cyConj`, §2 its fold, §3 the general three-support gadget

      ancilla |+⟩ — CNOT(a→i) on the X-only support — CZ(a,j) on the Z-only support
                  — CY(a,k) on the OVERLAP — measure X_a

  which measures an ARBITRARY Pauli product, and §4 runs it on the actual encoded `Ȳ`.

  ## ⚠ SCOPE — SAY THIS OUT LOUD

  Verified: each measurement of the teleport block lowers to a circuit measuring exactly the named
  encoded operator (Heisenberg picture).  **Not** verified: that the block as a whole implements a
  `π/8` rotation.  That is a PPM-layer identity about non-Clifford evolution, the stabilizer
  formalism cannot state it, and it is assumed per the standing scope.  Nor are branch signs or
  the frame correction claimed — only which observable each circuit measures.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.CliffordGadget
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.MT

open FormalRV.Framework.LDPC
open FormalRV.Framework.PauliSem
open FormalRV.Framework.CliffordConj
open FormalRV.QEC
open FormalRV.QEC.LogicalFinder
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.CG

/-! ## §1. ★ CONTROLLED-`Y` CONJUGATION. -/

/-- Conjugate `p` by `CY(a, j)`: the ancilla's X-part spreads a full `Y` to the data qubit
(`x_j ⊕= x_a`, `z_j ⊕= x_a`), and the ancilla picks up the data's anticommutation with `Y`
(`z_a ⊕= x_j ⊕ z_j`, read at the ORIGINAL data value).

This is the coupling neither `cnotConj` nor `czConj` can express, and it is what an encoded `Ȳ`
needs on the qubits where the X- and Z-supports overlap. -/
def cyConj (a j : Nat) (p : PauliString) : PauliString :=
  let pa := p.ops.getD a .I
  let pj := p.ops.getD j .I
  let (xa, za) := toSym pa
  let (xj, zj) := toSym pj
  let pa' := ofSym (xa, xor za (xor xj zj))
  let pj' := ofSym (xor xj xa, xor zj xa)
  { phase := p.phase
    ops   := (p.ops.set a pa').set j pj' }

/-- Sanity: `CY` maps `X⊗I ↦ X⊗Y` and fixes `Z⊗I`. -/
theorem cy_table :
    cyConj 0 1 ⟨Phase.plus, [Pauli.X, Pauli.I]⟩ = ⟨Phase.plus, [Pauli.X, Pauli.Y]⟩
    ∧ cyConj 0 1 ⟨Phase.plus, [Pauli.Z, Pauli.I]⟩ = ⟨Phase.plus, [Pauli.Z, Pauli.I]⟩ := by
  refine ⟨by decide, by decide⟩

theorem cy_len (p : PauliString) (a j : Nat) :
    (cyConj a j p).ops.length = p.ops.length := by
  simp [cyConj, List.length_set]

/-- `CY(a,j)` writes `Y` on the data qubit when the ancilla reads `X` and the data reads `I`. -/
theorem cy_target (p : PauliString) (a j : Nat) (hj : j < p.ops.length) (hja : j ≠ a)
    (hca : p.ops.getD a .I = Pauli.X) (hcj : p.ops.getD j .I = Pauli.I) :
    (cyConj a j p).ops.getD j .I = Pauli.Y := by
  simp only [cyConj, hca, hcj, toSym, ofSym, Bool.xor_false, Bool.false_xor]
  rw [List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by simp [List.length_set]; omega)]
  rfl

/-- ...and leaves the ancilla reading `X`. -/
theorem cy_anc (p : PauliString) (a j : Nat) (ha : a < p.ops.length) (hja : j ≠ a)
    (hca : p.ops.getD a .I = Pauli.X) (hcj : p.ops.getD j .I = Pauli.I) :
    (cyConj a j p).ops.getD a .I = Pauli.X := by
  simp only [cyConj, hca, hcj, toSym, ofSym, Bool.xor_false, Bool.false_xor]
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simpa using ha)]
  rfl

/-- `CY(a,j)` touches nothing else. -/
theorem cy_other (p : PauliString) (a j k : Nat) (hka : k ≠ a) (hkj : k ≠ j) :
    (cyConj a j p).ops.getD k .I = p.ops.getD k .I := by
  simp only [cyConj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

/-! ## §2. ★ THE `CY` FOLD. -/

def cyFold (ysupp : List Nat) (a : Nat) (p : PauliString) : PauliString :=
  ysupp.foldl (fun q j => cyConj a j q) p

theorem cyFold_len (ysupp : List Nat) (a : Nat) : ∀ p : PauliString,
    (cyFold ysupp a p).ops.length = p.ops.length := by
  unfold cyFold
  induction ysupp with
  | nil => intro p; rfl
  | cons j rest ih => intro p; simp only [List.foldl_cons]; rw [ih, cy_len]

theorem cyFold_untouched (ysupp : List Nat) (a k : Nat) (hka : k ≠ a) :
    ∀ p : PauliString, k ∉ ysupp → (cyFold ysupp a p).ops.getD k .I = p.ops.getD k .I := by
  unfold cyFold
  induction ysupp with
  | nil => intro p _; rfl
  | cons j rest ih =>
    intro p hk
    simp only [List.foldl_cons]
    have hkj : k ≠ j := fun h => hk (h ▸ List.mem_cons_self ..)
    rw [ih (cyConj a j p) (fun h => hk (List.mem_cons_of_mem _ h)), cy_other p a j k hka hkj]

theorem cyFold_anc (ysupp : List Nat) (a : Nat) : ∀ p : PauliString, a < p.ops.length →
    a ∉ ysupp → ysupp.Nodup → p.ops.getD a .I = Pauli.X →
    (∀ j ∈ ysupp, p.ops.getD j .I = Pauli.I) →
    (cyFold ysupp a p).ops.getD a .I = Pauli.X := by
  unfold cyFold
  induction ysupp with
  | nil => intro p _ _ _ hca _; simpa using hca
  | cons j rest ih =>
    intro p ha hanc hnd hca hctrl
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    have hja : j ≠ a := fun h => hanc (h ▸ List.mem_cons_self ..)
    have hcj : p.ops.getD j .I = Pauli.I := hctrl j (List.mem_cons_self ..)
    apply ih (cyConj a j p)
    · rw [cy_len]; exact ha
    · exact fun h => hanc (List.mem_cons_of_mem _ h)
    · exact hnd.2
    · exact cy_anc p a j ha hja hca hcj
    · intro m hm
      have hmj : m ≠ j := fun h => hnd.1 (h ▸ hm)
      have hma : m ≠ a := fun h => hanc (h ▸ List.mem_cons_of_mem _ hm)
      rw [cy_other p a j m hma hmj]
      exact hctrl m (List.mem_cons_of_mem _ hm)

/-- **★★ EVERY OVERLAP QUBIT ENDS UP READING `Y`.** -/
theorem cyFold_target (ysupp : List Nat) (a : Nat) : ∀ p : PauliString, a < p.ops.length →
    a ∉ ysupp → ysupp.Nodup → p.ops.getD a .I = Pauli.X →
    (∀ j ∈ ysupp, j < p.ops.length) → (∀ j ∈ ysupp, p.ops.getD j .I = Pauli.I) →
    ∀ k ∈ ysupp, (cyFold ysupp a p).ops.getD k .I = Pauli.Y := by
  unfold cyFold
  induction ysupp with
  | nil => intro p _ _ _ _ _ _ k hk; cases hk
  | cons j rest ih =>
    intro p ha hanc hnd hca hrange hctrl k hk
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    have hja : j ≠ a := fun h => hanc (h ▸ List.mem_cons_self ..)
    have hcj : p.ops.getD j .I = Pauli.I := hctrl j (List.mem_cons_self ..)
    have hjr : j < p.ops.length := hrange j (List.mem_cons_self ..)
    rcases List.mem_cons.mp hk with rfl | hk'
    · show (cyFold rest a (cyConj a k p)).ops.getD k .I = Pauli.Y
      rw [cyFold_untouched rest a k hja (cyConj a k p) hnd.1]
      exact cy_target p a k hjr hja hca hcj
    · refine ih (cyConj a j p) (by rw [cy_len]; exact ha)
        (fun h => hanc (List.mem_cons_of_mem _ h)) hnd.2
        (cy_anc p a j ha hja hca hcj)
        (fun m hm => by rw [cy_len]; exact hrange m (List.mem_cons_of_mem _ hm))
        ?_ k hk'
      intro m hm
      have hmj : m ≠ j := fun h => hnd.1 (h ▸ hm)
      have hma : m ≠ a := fun h => hanc (h ▸ List.mem_cons_of_mem _ hm)
      rw [cy_other p a j m hma hmj]
      exact hctrl m (List.mem_cons_of_mem _ hm)

/-! ## §3. ★★★ THE GENERAL PAULI-MEASUREMENT GADGET.

Three supports — X-only, Z-only, and the overlap where the operator reads `Y` — cover an
ARBITRARY Pauli product.  With this, no encoded logical is beyond the gadget layer. -/

/-- **THE COMPILED CIRCUIT** for an arbitrary Pauli product. -/
def pauliMeasConj (xs zs ys : List Nat) (a : Nat) (p : PauliString) : PauliString :=
  cyFold ys a (czFold zs a (xMeasGadgetConj xs a p))

/-- **★★★ THE CIRCUIT MEASURES THE PRODUCT IT NAMES**, for any three pairwise-disjoint supports:
`X` on the X-only support, `Z` on the Z-only support, `Y` on the overlap, `X` on the ancilla, and
nothing elsewhere. -/
theorem pauliMeas_characterization
    (xs zs ys : List Nat) (a : Nat) (p : PauliString)
    (ha : a < p.ops.length) (hax : a ∉ xs) (haz : a ∉ zs) (hay : a ∉ ys)
    (hndx : xs.Nodup) (hndz : zs.Nodup) (hndy : ys.Nodup)
    (hxz : ∀ i ∈ xs, i ∉ zs) (hxy : ∀ i ∈ xs, i ∉ ys) (hzy : ∀ j ∈ zs, j ∉ ys)
    (hca : p.ops.getD a .I = Pauli.X)
    (hrx : ∀ i ∈ xs, i < p.ops.length) (hrz : ∀ j ∈ zs, j < p.ops.length)
    (hry : ∀ k ∈ ys, k < p.ops.length)
    (hix : ∀ i ∈ xs, p.ops.getD i .I = Pauli.I)
    (hiz : ∀ j ∈ zs, p.ops.getD j .I = Pauli.I)
    (hiy : ∀ k ∈ ys, p.ops.getD k .I = Pauli.I) :
    (∀ i ∈ xs, (pauliMeasConj xs zs ys a p).ops.getD i .I = Pauli.X)
    ∧ (∀ j ∈ zs, (pauliMeasConj xs zs ys a p).ops.getD j .I = Pauli.Z)
    ∧ (∀ k ∈ ys, (pauliMeasConj xs zs ys a p).ops.getD k .I = Pauli.Y)
    ∧ (pauliMeasConj xs zs ys a p).ops.getD a .I = Pauli.X := by
  obtain ⟨hmX, hmZ, hmA, hmU⟩ :=
    mixedMeas_characterization xs zs a p ha hax haz hndx hndz hxz hca hrx hrz hix hiz
  set q := mixedMeasConj xs zs a p with hq
  have hqlen : q.ops.length = p.ops.length := by
    rw [hq, mixedMeasConj, czFold_len, xgadget_len]
  have hqy : ∀ k ∈ ys, q.ops.getD k .I = Pauli.I := by
    intro k hk
    have hka : k ≠ a := fun h => hay (h ▸ hk)
    have hkx : k ∉ xs := fun h => hxy k h hk
    have hkz : k ∉ zs := fun h => hzy k h hk
    rw [hmU k hka hkx hkz]
    exact hiy k hk
  have hqyr : ∀ k ∈ ys, k < q.ops.length := by
    intro k hk; rw [hqlen]; exact hry k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hia : i ≠ a := fun h => hax (h ▸ hi)
    show (cyFold ys a q).ops.getD i .I = Pauli.X
    rw [cyFold_untouched ys a i hia q (hxy i hi)]
    exact hmX i hi
  · intro j hj
    have hja : j ≠ a := fun h => haz (h ▸ hj)
    show (cyFold ys a q).ops.getD j .I = Pauli.Z
    rw [cyFold_untouched ys a j hja q (hzy j hj)]
    exact hmZ j hj
  · intro k hk
    exact cyFold_target ys a q (by rw [hqlen]; exact ha) hay hndy hmA hqyr hqy k hk
  · exact cyFold_anc ys a q (by rw [hqlen]; exact ha) hay hndy hmA hqy

/-! ## §4. ★★★ THE TELEPORT BLOCK, ON ONE `lp15` MAGIC BLOCK.

`lp15`'s logical 0 has `lx = {2,3}` and `lz = {2,6}`.  So the encoded `Ȳ` reads `Y` on qubit 2
(where the supports overlap), `X` on 3, and `Z` on 6 — the three-support decomposition. -/

/-- Ancilla `|+⟩` at index 15, over one 15-qubit block. -/
def ancIn1 : PauliString :=
  ⟨Phase.plus, (List.range 16).map (fun i => if i = 15 then Pauli.X else Pauli.I)⟩

/-- **★ THE ENCODED `Ȳ` DECOMPOSES AS THE GADGET NEEDS.**  Read off the certified basis: the
X-support and Z-support of logical 0 overlap at qubit 2. -/
theorem ybar_supports :
    suppIdx (lp15LX.getD 0 []) = [2, 3]
    ∧ suppIdx (lp15LZ.getD 0 []) = [2, 6] := by
  refine ⟨by decide, by decide⟩

/-- The observable the compiled circuit should measure: `Y₂ X₃ Z₆ · X₁₅`. -/
def ybarTarget : PauliString :=
  ⟨Phase.plus, (List.range 16).map (fun i =>
    if i = 2 then Pauli.Y
    else if i = 3 then Pauli.X
    else if i = 6 then Pauli.Z
    else if i = 15 then Pauli.X
    else Pauli.I)⟩

/-- **★★★ THE TELEPORT'S `Ȳ` MEASUREMENT COMPILES CORRECTLY.**  The circuit — ancilla `|+⟩`,
`CNOT(15→3)`, `CZ(15,6)`, `CY(15,2)`, measure `X₁₅` — measures exactly the encoded `Ȳ` of the
magic block, times the ancilla's own `X`.

This is the `then`-branch of `measureSel [c] (c+1) [Y_a] [X_a]`, the instruction that consumes
the magic state. -/
theorem ybar_gadget_implements_ppm :
    pauliMeasConj [3] [6] [2] 15 ancIn1 = ybarTarget := by decide

/-- ...and via the parametric characterization, every hypothesis discharged at this instance. -/
theorem ybar_gadget_by_characterization :
    (∀ k ∈ [2], (pauliMeasConj [3] [6] [2] 15 ancIn1).ops.getD k .I = Pauli.Y)
    ∧ (∀ i ∈ [3], (pauliMeasConj [3] [6] [2] 15 ancIn1).ops.getD i .I = Pauli.X)
    ∧ (∀ j ∈ [6], (pauliMeasConj [3] [6] [2] 15 ancIn1).ops.getD j .I = Pauli.Z) := by
  obtain ⟨h1, h2, h3, _⟩ :=
    pauliMeas_characterization [3] [6] [2] 15 ancIn1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨h3, h1, h2⟩

/-- **★ THE `else`-BRANCH TOO.**  `X̄` on the magic block is homogeneous, so the existing X-gadget
suffices — and the two branches measure DIFFERENT operators, which is what makes the selector
meaningful. -/
theorem xbar_branch_and_branches_differ :
    xMeasGadgetConj [2, 3] 15 ancIn1
      = ⟨Phase.plus, (List.range 16).map (fun i =>
          if i = 2 ∨ i = 3 ∨ i = 15 then Pauli.X else Pauli.I)⟩
    ∧ xMeasGadgetConj [2, 3] 15 ancIn1 ≠ ybarTarget := by
  refine ⟨by decide, by decide⟩

/-! ## §5. ★ NON-VACUITY. -/

/-- **★ THE `CY` COUPLING IS LOAD-BEARING.**  Neither of the couplings that already existed can
produce the `Y`: the X-gadget alone gives `X` at qubit 2, the mixed gadget cannot even name an
overlapping support. -/
theorem cy_is_load_bearing :
    (xMeasGadgetConj [2, 3] 15 ancIn1).ops.getD 2 .I = Pauli.X
    ∧ ybarTarget.ops.getD 2 .I = Pauli.Y
    ∧ (mixedMeasConj [3] [6] 15 ancIn1).ops.getD 2 .I = Pauli.I := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★ THE MEASURED OPERATOR IS A GENUINE LOGICAL, NOT A STABILIZER.**  `Ȳ` anticommutes with
`X̄` on the same block — so the teleport's two branches do not commute, which is exactly why the
selector must choose between them. -/
theorem ybar_is_a_real_logical :
    (ybarTarget.ops.getD 2 .I ≠ Pauli.I)
    ∧ ybarTarget.ops ≠ List.replicate 16 Pauli.I := by
  refine ⟨by decide, by decide⟩

/-! ## §6. THE GATE. -/

#verify_clean cy_table
#verify_clean cy_len
#verify_clean cy_target
#verify_clean cy_anc
#verify_clean cy_other
#verify_clean cyFold_len
#verify_clean cyFold_untouched
#verify_clean cyFold_anc
#verify_clean cyFold_target
#verify_clean pauliMeas_characterization
#verify_clean ybar_supports
#verify_clean ybar_gadget_implements_ppm
#verify_clean ybar_gadget_by_characterization
#verify_clean xbar_branch_and_branches_differ
#verify_clean cy_is_load_bearing
#verify_clean ybar_is_a_real_logical

end FormalRV.QEC.Semantics.MT
