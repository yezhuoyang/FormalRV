import FormalRV.QEC.Semantics.ParallelPPMGeneral
import FormalRV.Verifier.ProofGate

/-!
# Realizing logical PPM measurements by surgery gadgets on an LP code

This module realizes the measurements of a logical PPM program by surgery gadgets, stated for every
program and every realization. A `Realization g` certifies that one logical Pauli is measured by the
gadget `g` (selected merged generators that lie in the generator set, are single-sector and sum to
the lifted target), and `Realization.decodes` turns it into an operator statement; a `Layer g` is a
list of realizations on the same gadget, several measurements in one merge (`Layer.all_decode`,
`joint_decode_fst`, `joint_decode_snd`). It exhibits a two-target layer on `lp15` (`lp15Layer`,
`lp15Layer_correct`) and a cross-block layer on `lpCross2` (`crossLayer`,
`crossLayer_joint_decode`). `TargetIsLogical` names the obligation, not carried by the certificate,
that a target is not in the merged stabilizer group, and `RealizesProgram` states what running a
program still needs: a realization of every measured target.

Each algorithm qubit is a logical qubit of the code and each `measure P` of the program is realized
by a surgery gadget. The statements are parametric rather than about a fixed program because
`FormalRV/QEC/` may not import `FormalRV.Shor.*` (rule R2 of `scripts/checks/check_layering.py`)
and because the gadget library is data: a Shor program, a larger code or a wider batch is a
different input, not a different proof. Hooking up an actual program needs two pieces of data that
this module neither provides nor assumes: the encoding of the program's Pauli-product targets as
symplectic vectors, and a `Realization` for each of its measurements.
-/

namespace FormalRV.QEC.Semantics.Compile

open Matrix
open FormalRV.BQCode
open FormalRV.PauliRotation
open FormalRV.Framework.LDPC
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Semantics.Symp.SympGadget
open FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.SympBridge
open FormalRV.QEC.Semantics.General
open FormalRV.QEC.Semantics.Capstone
open FormalRV.QEC.Semantics.LPSuite

/-! ## §1. The realisation certificate. -/

/-- **A certificate that one logical Pauli is measured by the gadget `g`.**

Everything a consumer needs and nothing more: which generators the decoder XORs, and the three
facts that make that decoding sound. -/
structure Realization (g : SympGadget) where
  /-- The logical operator being measured, lifted to the merged register. -/
  target : SPauli
  /-- The merged generators whose outcomes the decoder XORs. -/
  rows : List SPauli
  /-- They are generators of the merged code. -/
  hsub : ∀ r ∈ rows, r ∈ g.mergedS
  /-- **Single-sector**: the selected generators are all X-type, or all Z-type.  Either way the
  operator homomorphism `rowMat (p ⊕ q) = rowMat p · rowMat q` is exact, so the `GF(2)` recipe
  becomes a matrix product.  A genuinely mixed selection is excluded, and
  `General.mixed_sector_needs_a_fourth_root` proves that is not a limitation of this interface but
  of `±1` phases: `XZ = −iY` while `ZX = +iY`. -/
  hsingle :
    ((∀ r ∈ rows, (xs g.mergedN r).length = g.mergedN)
      ∧ (∀ r ∈ rows, zs g.mergedN r = zero_vec g.mergedN))
    ∨ ((∀ r ∈ rows, (zs g.mergedN r).length = g.mergedN)
      ∧ (∀ r ∈ rows, xs g.mergedN r = zero_vec g.mergedN))
  /-- **The recipe**: they sum to the target. -/
  hsum : rows.foldr vec_xor (zero_vec (2 * g.mergedN)) = target
  /-- **Non-empty.**  Without this the structure is inhabited by the identity: `rows := []`
  makes `hsub`/`hsingle` vacuous and reduces `hsum` to `zero_vec = target`, so
  `⟨zero_vec _, [], …⟩` was a valid `Realization` measuring nothing — and `Layer.width` counted it.
  A width-`n` layer of such certificates extracted zero bits and claimed `n`. -/
  hne : rows ≠ []
  /-- **The gadget passes its own checker.**  `Realization.decodes` needs only `hiso`/`hwid`,
  so nothing previously tied a realisation to a gadget that had been verified: one could certify a
  "logical measurement" on a merged set that fails `verify` outright. -/
  hverify : g.verify = true
  /-- **The target is not the identity.**  `hne` alone does not exclude a trivial target — a
  non-empty row set can still XOR to zero.  This rules that out.

  It does not establish that the target is a genuine logical operator rather than a stabilizer;
  that is `TargetIsLogical` in §1b, which is stated as an obligation and not assumed here. -/
  hnontrivial : target ≠ zero_vec (2 * g.mergedN)

/-- **A realisation decodes.**  On the branch selected by the generators' outcomes, the
target observable acts by the sign of their XOR.

The two remaining hypotheses are the gadget's own: `hiso` is `mergedIsotropicOK`, the clause the
checker already runs, and `hwid` is a shape condition. -/
theorem Realization.decodes {g : SympGadget} (R : Realization g)
    (hiso : isotropic g.mergedN g.mergedS = true)
    (hwid : ∀ r ∈ g.mergedS, r.length = 2 * g.mergedN)
    (out : List Bool) (hout : R.rows.length = out.length) :
    rowMat g.mergedN R.target * bigProj (R.rows.map (rowMat g.mergedN)) out
      = sgn (out.foldr xor false) • bigProj (R.rows.map (rowMat g.mergedN)) out := by
  rcases R.hsingle with ⟨hl, ht⟩ | ⟨hl, ht⟩
  · exact parallel_ppm_general g.mergedN g.mergedS R.rows out R.target
      R.hsub hiso hwid hl ht hout R.hsum
  · exact parallel_ppm_general_z g.mergedN g.mergedS R.rows out R.target
      R.hsub hiso hwid hl ht hout R.hsum

/-- **The target's operator is the product of the selected ones** — in either sector. -/
theorem Realization.prod_rows {g : SympGadget} (R : Realization g) :
    (R.rows.map (rowMat g.mergedN)).prod = rowMat g.mergedN R.target := by
  rcases R.hsingle with ⟨hl, ht⟩ | ⟨hl, ht⟩
  · rw [General.prod_rowMat_xType g.mergedN R.rows hl ht, R.hsum]
  · rw [General.prod_rowMat_zType g.mergedN R.rows hl ht, R.hsum]

/-- **A realisation extracts at least one bit.**  Direct from `hne` — and the reason `hne` was
added: `Layer.width` previously counted certificates that decoded nothing. -/
theorem Realization.width_pos {g : SympGadget} (R : Realization g) : 0 < R.rows.length :=
  List.length_pos_of_ne_nil R.hne

/-! ## §1b. The obligation the certificate still does not carry.

`hnontrivial` excludes the identity target.  It does not exclude a target that lies in the merged
stabilizer group — such an operator is measured deterministically and carries no logical
information, so a `Realization` of it would be a certificate for a measurement that reads a constant.

Stating it is honest; assuming it would not be.  `GF2Witness.sepWitness` is the intended discharge: a
linear functional vanishing on every generator but not on the target. -/

/-- The target is not a product of merged stabilizer generators. -/
def TargetIsLogical (g : SympGadget) (R : Realization g) : Prop :=
  ¬ InRowspace g.mergedS R.target

/-! ## §2. A layer: several measurements, one merge.

This is the definition of parallel PPM at the compiler's level.  A layer is a list of realisations
sharing a gadget; the gadget is entered once, and every realisation in the list is decoded from that
single merge. -/

/-- A parallel layer: several logical measurements realised by one gadget. -/
abbrev Layer (g : SympGadget) := List (Realization g)

/-- **Every measurement in a layer decodes, from the one merge.**

`∀ realisation in the layer, ∀ outcome string of matching length` — so the layer's measurements are
decoded independently of one another, which is exactly what makes them parallel rather than
sequential. -/
theorem Layer.all_decode {g : SympGadget} (L : Layer g)
    (hiso : isotropic g.mergedN g.mergedS = true)
    (hwid : ∀ r ∈ g.mergedS, r.length = 2 * g.mergedN) :
    ∀ R ∈ L, ∀ out : List Bool, R.rows.length = out.length →
      rowMat g.mergedN R.target * bigProj (R.rows.map (rowMat g.mergedN)) out
        = sgn (out.foldr xor false) • bigProj (R.rows.map (rowMat g.mergedN)) out :=
  fun R _ out hout => R.decodes hiso hwid out hout

/-- The number of logical bits a layer extracts from its single merge. -/
def Layer.width {g : SympGadget} (L : Layer g) : Nat := L.length

/-! ## §2b. One merge, not several.

`Layer.all_decode` gives each realisation its own projector over its own generators.  That is a
statement about several small merges, not about one — and "parallel" means one.  The gap was real
and is closed here.

`bigProj_append` factors the joint projector over all the layer's generators, so each target can be
read off the single joint measurement.  The second target needs its operator to commute past the
first block's projector, which is again the checker's isotropy clause via the bridge. -/

/-- All of a layer's generators, as one list: the single merge. -/
def Layer.joint {g : SympGadget} (L : Layer g) : List SPauli := L.flatMap Realization.rows

theorem joint_cons {g : SympGadget} (R : Realization g) (L : Layer g) :
    Layer.joint (R :: L) = R.rows ++ Layer.joint L := by
  simp [Layer.joint]

/-- **The first target, from the joint merge.**  One projector over `R.rows ++ S.rows`;
`R`'s target reads the XOR of `R`'s outcomes. -/
theorem joint_decode_fst {g : SympGadget} (R S : Realization g)
    (hiso : isotropic g.mergedN g.mergedS = true)
    (hwid : ∀ r ∈ g.mergedS, r.length = 2 * g.mergedN)
    (outR outS : List Bool) (hR : R.rows.length = outR.length) :
    rowMat g.mergedN R.target
        * bigProj ((R.rows ++ S.rows).map (rowMat g.mergedN)) (outR ++ outS)
      = sgn (outR.foldr xor false)
        • bigProj ((R.rows ++ S.rows).map (rowMat g.mergedN)) (outR ++ outS) := by
  rw [List.map_append,
      bigProj_append (R.rows.map (rowMat g.mergedN)) outR (by simpa using! hR) _ outS,
      ← Matrix.mul_assoc, R.decodes hiso hwid outR hR, Matrix.smul_mul]

/-- **And the second target, from the same merge.**  `S`'s operator commutes past `R`'s block
because every generator of the layer lies in the isotropic merged set — the checker's own clause,
through `isotropic_gives_commuting`. -/
theorem joint_decode_snd {g : SympGadget} (R S : Realization g)
    (hiso : isotropic g.mergedN g.mergedS = true)
    (hwid : ∀ r ∈ g.mergedS, r.length = 2 * g.mergedN)
    (outR outS : List Bool) (hR : R.rows.length = outR.length)
    (hS : S.rows.length = outS.length) :
    rowMat g.mergedN S.target
        * bigProj ((R.rows ++ S.rows).map (rowMat g.mergedN)) (outR ++ outS)
      = sgn (outS.foldr xor false)
        • bigProj ((R.rows ++ S.rows).map (rowMat g.mergedN)) (outR ++ outS) := by
  have hcomm : ∀ M ∈ (R.rows.map (rowMat g.mergedN)),
      rowMat g.mergedN S.target * M = M * rowMat g.mergedN S.target := by
    intro M hM
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hM
    -- `S.target` is the product of `S.rows`, and each of those commutes with `r`
    rw [← S.prod_rows]
    refine (Instr.prod_comm (S.rows.map (rowMat g.mergedN)) ?_).symm ▸ rfl
    intro N hN
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hN
    exact (SympBridge.isotropic_gives_commuting g.mergedN g.mergedS hwid hiso
      r (R.hsub r hr) t (S.hsub t ht))
  rw [List.map_append,
      bigProj_append (R.rows.map (rowMat g.mergedN)) outR (by simpa using! hR) _ outS,
      ← Matrix.mul_assoc,
      Instr.comm_bigProj (R.rows.map (rowMat g.mergedN)) outR hcomm,
      Matrix.mul_assoc, S.decodes hiso hwid outS hS, Matrix.mul_smul]

/-! ## §3. The `lp15` instance — a genuine two-target layer. -/

/-- `X̄₀`, realised by generators `r6 = X₂X_{a₀}` and `r7 = X₃X_{a₀}`. -/
def realX0 : Realization lpBatch2 where
  target := lpBatch2.lift (lpBatch2.targets.getD 0 [])
  rows := [r6, r7]
  hsub := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h <;> subst h
    · exact r6_mem
    · exact r7_mem
  hsingle := Or.inl ⟨by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h <;> subst h
      · exact sel_len.1
      · exact sel_len.2.1, by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h <;> subst h
      · exact sel_xType.1
      · exact sel_xType.2.1⟩
  hsum := by decide
  hne := by simp
  hverify := lpBatch2_verifies
  hnontrivial := by decide

/-- `X̄₁`, realised by `r8 = X₀X_{a₁}` and `r9 = X₄X_{a₁}` — a disjoint pair of generators on a
disjoint ancilla.  That disjointness is why the two measurements share one merge. -/
def realX1 : Realization lpBatch2 where
  target := lpBatch2.lift (lpBatch2.targets.getD 1 [])
  rows := [r8, r9]
  hsub := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h <;> subst h
    · exact r8_mem
    · exact r9_mem
  hsingle := Or.inl ⟨by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h <;> subst h
      · exact sel_len.2.2.1
      · exact sel_len.2.2.2, by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h <;> subst h
      · exact sel_xType.2.2.1
      · exact sel_xType.2.2.2⟩
  hsum := by decide
  hne := by simp
  hverify := lpBatch2_verifies
  hnontrivial := by decide

/-- **The two-target layer on `lp15`.** -/
def lp15Layer : Layer lpBatch2 := [realX0, realX1]

theorem lp15Layer_width : lp15Layer.width = 2 := rfl

/-- **The layer is correct: two logical measurements, one merge, both decoded.**

Every hypothesis is discharged — isotropy from the checker's own clause, widths by shape — so this
is a closed statement about operators on `(ℂ²)^{⊗17}`, not a conditional one. -/
theorem lp15Layer_correct :
    ∀ R ∈ lp15Layer, ∀ out : List Bool, R.rows.length = out.length →
      rowMat 17 R.target * bigProj (R.rows.map (rowMat 17)) out
        = sgn (out.foldr xor false) • bigProj (R.rows.map (rowMat 17)) out :=
  Layer.all_decode lp15Layer (by decide) mergedS_len

/-- **And the two realisations measure different operators** — so the layer extracts two bits,
not one bit twice. -/
theorem lp15Layer_targets_differ : realX0.target ≠ realX1.target := by decide

/-- **...on disjoint generators**, which is the structural reason one merge suffices. -/
theorem lp15Layer_rows_disjoint :
    ∀ r ∈ realX0.rows, r ∉ realX1.rows := by decide

/-! ## §3b. The cross-block layer — the layout that is actually lowerable.

`lp15Layer` measures `X̄₀` and `X̄₁` of the same block.  That is the 3-per-block layout which
`SimSquare`'s `cx_not_homogeneous_at_three` rules out as unlowerable — so as a demonstration of a
schedulable layer it is misleading, however correct its algebra.

`lpCross2` is the two-block gadget, and its two targets sit **one per block** — the layout
`BlockHomogeneous` does admit.  This is the layer a real program would use, and it is the one to
quote. -/

set_option maxRecDepth 400000 in
/-- `X̄₀` of block 0, realised by two merged generators of the cross-block gadget. -/
def crossX0 : Realization lpCross2 where
  target := lpCross2.lift (lpCross2.targets.getD 0 [])
  rows := [lpCross2.mergedS.getD 12 [], lpCross2.mergedS.getD 13 []]
  hsub := by decide
  hsingle := Or.inl ⟨by decide, by decide⟩
  hsum := by decide
  hne := by simp
  hverify := lpCross2_verifies
  hnontrivial := by decide

set_option maxRecDepth 400000 in
/-- `X̄₀` of block 1 — a different block, which is what makes the pair schedulable. -/
def crossX1 : Realization lpCross2 where
  target := lpCross2.lift (lpCross2.targets.getD 1 [])
  rows := [lpCross2.mergedS.getD 14 [], lpCross2.mergedS.getD 15 []]
  hsub := by decide
  hsingle := Or.inl ⟨by decide, by decide⟩
  hsum := by decide
  hne := by simp
  hverify := lpCross2_verifies
  hnontrivial := by decide

/-- **The cross-block layer.** -/
def crossLayer : Layer lpCross2 := [crossX0, crossX1]

set_option maxRecDepth 400000 in
theorem lpCross2_mergedS_len : ∀ r ∈ lpCross2.mergedS, r.length = 2 * lpCross2.mergedN := by decide

set_option maxRecDepth 400000 in
theorem lpCross2_iso : isotropic lpCross2.mergedN lpCross2.mergedS = true := by decide

/-- **Two logicals on two different blocks, decoded from one merge.**

This is the statement a compiler needs: the layout is block-homogeneous, so it is lowerable, and
both targets come off the single joint measurement. -/
theorem crossLayer_joint_decode (outR outS : List Bool)
    (hR : crossX0.rows.length = outR.length) (hS : crossX1.rows.length = outS.length) :
    rowMat lpCross2.mergedN crossX0.target
        * bigProj ((crossX0.rows ++ crossX1.rows).map (rowMat lpCross2.mergedN)) (outR ++ outS)
      = sgn (outR.foldr xor false)
        • bigProj ((crossX0.rows ++ crossX1.rows).map (rowMat lpCross2.mergedN)) (outR ++ outS)
    ∧ rowMat lpCross2.mergedN crossX1.target
        * bigProj ((crossX0.rows ++ crossX1.rows).map (rowMat lpCross2.mergedN)) (outR ++ outS)
      = sgn (outS.foldr xor false)
        • bigProj ((crossX0.rows ++ crossX1.rows).map (rowMat lpCross2.mergedN)) (outR ++ outS) :=
  ⟨joint_decode_fst crossX0 crossX1 lpCross2_iso lpCross2_mergedS_len outR outS hR,
   joint_decode_snd crossX0 crossX1 lpCross2_iso lpCross2_mergedS_len outR outS hR hS⟩

set_option maxRecDepth 400000 in
/-- **The two targets are different operators** — two bits, not one bit twice. -/
theorem crossLayer_targets_differ : crossX0.target ≠ crossX1.target := by decide

/-! ## §4. The Shor hook-up, stated as an obligation.

What is missing is not a proof but two pieces of data, and naming them is more useful than prose. -/

/-- **The remaining obligation.**  To run a logical program `p` on the code, one must supply, for
every measurement of `p`, a `Realization` of its encoded target on the gadget of its layer.

Both halves are absent: the encoding of the program's Pauli-product targets as symplectic vectors
(logical address → symplectic vector), and the gadget library covering the targets a given program
actually names, plus the scheduler that groups them into logically disjoint layers.

Neither is assumed anywhere above: `Layer.all_decode` is stated about a layer that has been
supplied, so it is vacuous exactly when no realisation exists — and §3 exhibits one, so it is not
vacuous here. -/
def RealizesProgram (g : SympGadget) (targets : List SPauli) : Prop :=
  ∀ T ∈ targets, ∃ R : Realization g, R.target = T

/-- **The `lp15` layer realises its program** — the predicate is inhabited, so the interface is
not empty. -/
theorem lp15_realizes :
    RealizesProgram lpBatch2 [realX0.target, realX1.target] := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with h | h <;> subst h
  · exact ⟨realX0, rfl⟩
  · exact ⟨realX1, rfl⟩

/-- **The interface is an obligation, not a tautology.**  It quantifies over the targets a
program names; supplying it for a program the gadget library does not cover is impossible, and
nothing above pretends otherwise.  What §3 establishes is only that it is satisfiable — which is
what stops `Layer.all_decode` from being vacuous. -/
theorem RealizesProgram_empty (g : SympGadget) : RealizesProgram g [] := by
  intro T hT
  exact absurd hT (List.not_mem_nil)

/-! ## §5. The gate. -/

#verify_clean Realization.decodes
#verify_clean Realization.prod_rows
#verify_clean Realization.width_pos
#verify_clean Layer.all_decode
#verify_clean joint_cons
#verify_clean joint_decode_fst
#verify_clean joint_decode_snd
#verify_clean lp15Layer_width
#verify_clean lp15Layer_correct
#verify_clean lp15Layer_targets_differ
#verify_clean lp15Layer_rows_disjoint
#verify_clean lpCross2_mergedS_len
#verify_clean lpCross2_iso
#verify_clean crossLayer_joint_decode
#verify_clean crossLayer_targets_differ
#verify_clean lp15_realizes
#verify_clean RealizesProgram_empty

end FormalRV.QEC.Semantics.Compile
