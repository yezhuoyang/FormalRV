import FormalRV.Compile.Passes.Select.SelectLayout
import FormalRV.Compile.Passes.CodeModel
import FormalRV.Verifier.ProofGate

/-!
# The family table of a multi-code layout

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §3.1 and §3.5, for
`docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §3 P2 (staging step 6).

* `cksum`: the number of checks of a list of parent blocks, each counted by its family.
  `flatMap_checks_length` replaces the single-code `LayoutSound.flatMap_checks_length`.
* `FamTable`: the data families at a parameter point, each with its code and wire range.  The
  logical-ancilla family is not in the table; it has its own code.
* `codeModelM`: the stabilizer-formalism model of several declared codes, one per family, and
  `codeModelM_laws`.  `codeModel_eq`: the single-code model is the constant table.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamQEC.Syntax FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM.Instrument (SurgeryPlan)
open FormalRV.Framework.PauliSem

/-! ## §1. Check counts by family -/

/-- The checks of a list of blocks, each block counted by its family's code. -/
def cksum (ck : String → Nat) (l : List (String × Nat)) : Nat := (l.map fun b ↦ ck b.1).sum

@[simp] theorem cksum_nil (ck : String → Nat) : cksum ck [] = 0 := rfl

@[simp] theorem cksum_cons (ck : String → Nat) (b : String × Nat) (l : List (String × Nat)) :
    cksum ck (b :: l) = ck b.1 + cksum ck l := by
  simp [cksum]

/-- With one check count for every family, the sum is the old product. -/
theorem cksum_const (n : Nat) : ∀ l : List (String × Nat), cksum (fun _ ↦ n) l = l.length * n
  | [] => by simp
  | b :: l => by
      rw [cksum_cons, cksum_const n l, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **The syndrome count of a set of parent blocks**, from the per-family check counts. -/
theorem flatMap_checks_length {d : Type*} [Fintype d] [DecidableEq d] {M : Model d}
    {ck : String → Nat} (hchecks : ∀ b, (M.checks b).length = ck b.1) :
    ∀ l : List (String × Nat), (l.flatMap M.checks).length = cksum ck l
  | [] => rfl
  | b :: l => by
      rw [List.flatMap_cons, List.length_append, hchecks b, flatMap_checks_length hchecks l,
        cksum_cons]

/-! ## §2. The table -/

/-- One data family at a parameter point, with its code. -/
structure FamCode where
  fam : String
  code : CodeBlock
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- The data families, in layout order. -/
abbrev FamTable := List FamCode

def FamTable.find (T : FamTable) (F : String) : Option FamCode := T.find? (fun e ↦ e.fam == F)

/-- The layout at the point: `SelectLayout`'s `PLayout`, `k` from each family's code. -/
def FamTable.layout (T : FamTable) : PLayout := T.map fun e ↦ ⟨e.fam, e.code.k, e.lo, e.hi⟩

def FamTable.names (T : FamTable) : List String := T.map (·.fam)

/-- The code of each family; the logical-ancilla family has the code `anc`. -/
def FamTable.codeOf (T : FamTable) (anc : CodeBlock) : String → Option CodeBlock :=
  fun F ↦ if F = "LogicalAncilla" then some anc else (T.find F).map (·.code)

/-- The checks per block of each family; `0` for a family the table does not have. -/
def FamTable.ck (T : FamTable) (anc : CodeBlock) : String → Nat :=
  fun F ↦ ((T.codeOf anc F).map (·.stabs.length)).getD 0

/-- Physical qubits per block of each data family. -/
def FamTable.nOf (T : FamTable) : String → Nat := fun F ↦ ((T.find F).map (·.code.n)).getD 0

/-- The physical base of data family `i`: `Σ_{j<i} blocks_j · n_j`. -/
def FamTable.physBase (T : FamTable) (i : Nat) : Nat := T.layout.physBase T.nOf i

/-- The physical width of the data families; the logical-ancilla blocks start here. -/
def FamTable.dataWidth (T : FamTable) : Nat := T.physBase T.length

/-- Block `b` of family `F` on the wires `[base_F + n_F·b, base_F + n_F·(b+1))`; a
logical-ancilla block past every data family. -/
def FamTable.place (T : FamTable) (anc : CodeBlock) : Placement := fun a i ↦
  if a.1 = "LogicalAncilla" then T.dataWidth + anc.n * a.2 + i
  else T.physBase (T.findIdx (fun e ↦ e.fam == a.1)) + T.nOf a.1 * a.2 + i

theorem FamTable.lookup_layout (T : FamTable) (F : String) :
    T.layout.lookup F = (T.find F).map fun e ↦ ⟨e.fam, e.code.k, e.lo, e.hi⟩ := by
  induction T with
  | nil => rfl
  | cons e T ih =>
      cases h : (e.fam == F)
      · simpa [FamTable.layout, PLayout.lookup, FamTable.find, h] using ih
      · simp [FamTable.layout, PLayout.lookup, FamTable.find, h]

/-! ## §3. The model of several declared codes -/

/-- A code for each family name that has one. -/
abbrev CodeTable := String → Option CodeBlock

/-- A factor's representative: its family's code's, placed on its block.  A family without a
code has none. -/
def addressedFactorM (T : CodeTable) (width : Nat) (place : Placement) (f : GroundFactor) :
    Option PauliString :=
  (T f.1).bind fun code ↦
    (selectedLogical code f.2.2.2 f.2.2.1).map (ambient width code.n (place (address f)))

/-- The parent supports: each distinct block's own code's stabilizers. -/
def parentPaulisM (T : CodeTable) (width : Nat) (place : Placement) (fs : List GroundFactor) :
    List PauliString :=
  (addresses fs).flatMap fun a ↦
    match T a.1 with
    | some code => code.stabs.map fun g ↦ ambient width code.n (place a) (denseOper code.n g)
    | none => []

def interpretM (T : CodeTable) (width : Nat) (place : Placement) (fs : List GroundFactor) :
    Option Interpretation :=
  (fs.mapM (addressedFactorM T width place)).map fun factors ↦
    ⟨factors, parentPaulisM T width place fs⟩

theorem interpretedM_parents (T : CodeTable) (width : Nat) (place : Placement)
    (fs : List GroundFactor) (d : Interpretation) (h : interpretM T width place fs = some d) :
    d.parents = parentPaulisM T width place fs := by
  simp only [interpretM, Option.map_eq_some_iff] at h
  obtain ⟨ps, _, rfl⟩ := h
  rfl

/-- The checks of one block: its family's code's stabilizers, placed on it. -/
noncomputable def checksM (T : CodeTable) (width : Nat) (place : Placement) (b : String × Nat) :
    List (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  match T b.1 with
  | some code => code.stabs.map fun g ↦
      signedMatrix width (ambient width code.n (place b) (denseOper code.n g))
  | none => []

/-- **The stabilizer-formalism model of several declared codes**, one per family. -/
noncomputable def codeModelM (T : CodeTable) (width : Nat) (place : Placement)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :
    Model (Fin (2 ^ width)) where
  logical t := match interpretM T width place t with
    | some I => if quantumCheck width I then some (observable width I) else none
    | none => none
  checks := checksM T width place
  deliver := deliver

section laws

variable {T : CodeTable} {width : Nat} {place : Placement}
  {deliver : Delivery → String × Nat × Nat →
    Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
      Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)}

theorem codeModelM_logical {t : List GroundFactor}
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (h : (codeModelM T width place deliver).logical t = some P) :
    ∃ I, interpretM T width place t = some I ∧ quantumCheck width I = true ∧
      P = observable width I := by
  simp only [codeModelM] at h
  split at h
  · rename_i I hI
    split at h
    · exact ⟨I, hI, by assumption, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- Every check of a block is the matrix of one of its code's stabilizers, placed on it. -/
theorem mem_checksM {b : String × Nat} {S : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (h : S ∈ checksM T width place b) :
    ∃ code g, T b.1 = some code ∧ g ∈ code.stabs ∧
      S = signedMatrix width (ambient width code.n (place b) (denseOper code.n g)) := by
  unfold checksM at h
  split at h
  · rename_i code hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact ⟨code, g, hc, hg, rfl⟩
  · cases h

/-- The checks per block are the code's stabilizer count. -/
theorem codeModelM_checks_length (b : String × Nat) :
    ((codeModelM T width place deliver).checks b).length =
      ((T b.1).map (·.stabs.length)).getD 0 := by
  show (checksM T width place b).length = _
  unfold checksM
  cases T b.1 <;> simp

variable (T width place deliver) in
/-- **The stabilizer formalism supplies every law of the template**, for several codes. -/
theorem codeModelM_laws : (codeModelM T width place deliver).Laws := by
  have valid : ∀ I, quantumCheck width I = true →
      (⟨observable width I, AddressedPauliMatrix.parentMatrices width I, 0, 0⟩ :
        SurgeryPlan (Fin (2 ^ width))).ValidFor 0 := fun I hI ↦
    quantumCheck_plan_valid width I 0 0 0 hI (fun _ _ ↦ by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t P h
    obtain ⟨I, _, hI, rfl⟩ := codeModelM_logical h
    exact (valid I hI).1
  · intro t P h
    obtain ⟨I, _, hI, rfl⟩ := codeModelM_logical h
    exact (valid I hI).2.1
  · intro b S hS
    obtain ⟨code, g, _, _, rfl⟩ := mem_checksM hS
    exact signedMatrix_hermitian width _ (by rw [ambient_phase]; exact denseOper_real code.n g)
  · intro t P h S hS
    obtain ⟨I, hIt, hI, rfl⟩ := codeModelM_logical h
    have hparents := interpretedM_parents T width place t I hIt
    apply ((valid I hI).2.2 S ?_).2.2.2
    obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
    obtain ⟨code, g, hc, hg, rfl⟩ := mem_checksM hSb
    show _ ∈ (I.parents).map (signedMatrix width)
    rw [hparents]
    apply List.mem_map.mpr
    refine ⟨ambient width code.n (place b) (denseOper code.n g), ?_, rfl⟩
    refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
    simp only [hc]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩

end laws

/-- **The single-code model is the constant table.** -/
theorem codeModel_eq (code : CodeBlock) (width : Nat) (place : Placement)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :
    codeModel code width place deliver = codeModelM (fun _ ↦ some code) width place deliver :=
  rfl

/-- The table's model has the table's check counts: the hypothesis `hchecks` of the layout
theorem, discharged. -/
theorem FamTable.checks_length (T : FamTable) (anc : CodeBlock) (width : Nat) (place : Placement)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) (b : String × Nat) :
    ((codeModelM (T.codeOf anc) width place deliver).checks b).length = T.ck anc b.1 :=
  codeModelM_checks_length b

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean cksum_const
open FormalRV.Compile.Passes.LayoutM in
#verify_clean flatMap_checks_length
open FormalRV.Compile.Passes.LayoutM in
#verify_clean codeModelM_laws
open FormalRV.Compile.Passes.LayoutM in
#verify_clean codeModel_eq
open FormalRV.Compile.Passes.LayoutM in
#verify_clean FamTable.checks_length
