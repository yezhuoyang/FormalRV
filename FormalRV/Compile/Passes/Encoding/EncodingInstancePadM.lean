import FormalRV.Compile.Passes.Register.RegisterSegsPad
import FormalRV.Compile.Passes.Encoding.EncodingInstanceM

/-!
# The encoding interface over a family table, with unused logical qubits (padded form)

The padded form serves `docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §5: the cold register of
Gidney's program has 1280 logicals in `[[256, 194, 4]]` blocks, so 7 blocks (1358 slots) of which
1280 are used.

It follows `EncodingInstanceM.lean`, with matrices instead of certificates and `used` instead of
`k·count`.  `multiFamilyPad data anc ancCert ca`: the data
segments `SegP` (`used ≤ k·count`, the other logical slots in `|0⟩`: `PK`), then `ca` ancilla
blocks.  Family `i` owns the logical wires `[LO_i, LO_i + used_i)`, `LO_i = Σ_{j<i} used_j`:
the program's own numbering, families next to each other.  When `used = k·count` for every segment
this is `multiFamily` up to `PK = 1`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix
open scoped Kronecker
open FormalRV.QParamQEC.Syntax
open FormalRV.Compile.SystemTensorEmbedding
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.Passes.Select (PLayout PFam)
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.ExactCodeEncoder (logicalWord)
open FormalRV.Framework.PauliSem (PauliString)
open FormalRV.PauliRotation (axisMat)
open FormalRV.Compile.Passes.WireView (prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.Layout
  (encDeliver prod_intertwine mapM_some_mem ancWire speciesOf deliveryOf)

/-! ## §1. The layout, the codes and the placement of the segments -/

/-- The layout of the data segments: segment `i` on the logical wires after the earlier ones. -/
def segLayoutP : List SegP → PLayout
  | [] => []
  | s :: r => ⟨s.name, s.code.k, 0, s.used⟩ ::
      (segLayoutP r).map fun e ↦
        ⟨e.fam, e.k, e.lo + s.used, e.hi + s.used⟩

theorem segLayoutP_lookup : ∀ (segs : List SegP) (F : String),
    (segLayoutP segs).lookup F = (segFindP segs F).map fun x ↦
      (⟨F, x.2.2.code.k, x.2.1, x.2.1 + x.2.2.used⟩ : PFam)
  | [], F => rfl
  | t :: r, F => by
      by_cases hn : t.name = F
      · subst hn
        simp [PLayout.lookup, segLayoutP, segFindP]
      · have ih := segLayoutP_lookup r F
        have hseg : segFindP (t :: r) F = (segFindP r F).map fun x ↦
            (x.1 + t.code.n * t.count, x.2.1 + t.used, x.2.2) := by
          simp [segFindP, hn]
        have hl : (segLayoutP (t :: r)).lookup F = ((segLayoutP r).lookup F).map
            (fun e ↦ (⟨e.fam, e.k, e.lo + t.used, e.hi + t.used⟩ : PFam)) := by
          have hlay : segLayoutP (t :: r) = (⟨t.name, t.code.k, 0, t.used⟩ : PFam) ::
              (segLayoutP r).map fun e ↦
                ⟨e.fam, e.k, e.lo + t.used, e.hi + t.used⟩ := rfl
          rw [PLayout.lookup, hlay, List.find?_cons_of_neg (by simpa using hn), List.find?_map]
          rfl
        rw [hseg, Option.map_map, hl, ih, Option.map_map]
        congr 1
        funext x
        obtain ⟨nb, kb, s⟩ := x
        simp only [Function.comp]
        congr 1; omega

/-- The code of a family: the ancilla code for `LogicalAncilla`, else the segment's by name. -/
def multiCodeP (data : List SegP) (anc : CodeBlock) : CodeTable := fun F ↦
  if F = "LogicalAncilla" then some anc else (segFindP data F).map (·.2.2.code)

/-- Block `(F, b)` of a data segment on the physical wires `nb + n·b + i`; ancilla block `b` on
`segsNP data + n_anc·b + i`. -/
def multiPlaceP (data : List SegP) (anc : CodeBlock) : Placement := fun a i ↦
  if a.1 = "LogicalAncilla" then segsNP data + (anc.n * a.2 + i)
  else match segFindP data a.1 with
    | some (nb, _, s) => nb + (s.code.n * a.2 + i)
    | none => 0

/-- The isometry: the data register, then the ancilla register. -/
noncomputable def multiVP (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) :
    Matrix (Fin (2 ^ (segsNP data + anc.n * ca))) (Fin (2 ^ (segsKP data + anc.k * ca))) ℂ :=
  opCat (regMatP data) (BlockRegister.certificate ancCert.block ca).matrix

theorem multiVP_isometry (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) :
    (multiVP data ancCert ca).conjTranspose * multiVP data ancCert ca = 1 := by
  unfold multiVP
  rw [opCat_conjTranspose, opCat_mul, regMatP_isometry,
    (BlockRegister.certificate ancCert.block ca).isometry]
  exact opCat_one

/-! ## §2. One factor -/

section factor

variable (data : List SegP) {anc : CodeBlock} (ancCert : CertifiedCodeBlock.Certificate anc)
  (ca : Nat)

/-- **A represented factor** intertwines its logical word, and its block's placed stabilizers fix
the isometry. -/
theorem multi_factorP (f : GroundFactor) (w : Word) (a : PauliString)
    (hw : groundWord (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k f = some w)
    (ha : addressedFactorM (multiCodeP data anc) (segsNP data + anc.n * ca)
    (multiPlaceP data anc) f = some a) :
    signedMatrix (segsNP data + anc.n * ca) a * (multiVP data ancCert ca) =
        (multiVP data ancCert ca) *
          signedMatrix (segsKP data + anc.k * ca)
            (logicalWord (segsKP data + anc.k * ca) w.1 w.2) ∧
      ∀ (code : CodeBlock) (g : CodeOper), multiCodeP data anc f.1 = some code → g ∈ code.stabs →
        signedMatrix (segsNP data + anc.n * ca)
            (ambient (segsNP data + anc.n * ca) code.n (multiPlaceP data anc (address f))
              (denseOper code.n g)) * (multiVP data ancCert ca) =
          (multiVP data ancCert ca) := by
  obtain ⟨F, b, j, kind⟩ := f
  by_cases hF : F = "LogicalAncilla"
  · -- a logical-ancilla block
    subst hF
    simp only [groundWord, ite_true] at hw
    split_ifs at hw with hlt
    simp only [Option.some.injEq] at hw
    subst hw
    simp only [addressedFactorM, multiCodeP, ite_true, Option.bind_some,
      Option.map_eq_some_iff] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    have hj : j < anc.k := lt_of_selectedLogical hp
    have hb : b < ca := by
      by_contra hb
      have : ca * anc.k ≤ b * anc.k := Nat.mul_le_mul_right _ (by omega)
      simp only [ancWire] at hlt
      nlinarith
    have hlt' : ancWire (segsKP data) anc.k b j < segsKP data + anc.k * ca := hlt
    have hplace : multiPlaceP data anc ("LogicalAncilla", b) =
        fun x ↦ segsNP data + (anc.n * b + x) := by
      funext x; simp [multiPlaceP]
    refine ⟨?_, ?_⟩
    · obtain ⟨p', hp', hint⟩ := BlockRegisterOperators.declared_intertwines ancCert ca ⟨b, hb⟩
        ⟨j, hj⟩ kind
      have hpp : p' = p := Option.some.inj (hp'.symm.trans hp)
      subst hpp
      have hc := catP_right (regMatP data) (BlockRegister.certificate ancCert.block ca).matrix
        _ _ hint
      have hwire : (BlockRegister.wire anc.k ca ⟨b, hb⟩ ⟨j, hj⟩).val = anc.k * b + j := rfl
      have hanc : ancWire (segsKP data) anc.k b j = segsKP data + (anc.k * b + j) := by
        simp only [ancWire]; rw [Nat.mul_comm b anc.k]; omega
      rw [hwire, axis_right, ← signed_right (segsNP data) (anc.n * ca) anc.n
        (fun x ↦ anc.n * b + x) p' (fun x hx ↦ by nlinarith)] at hc
      show _ * _ = _ * signedMatrix _ (logicalWord _ kind (ancWire (segsKP data) anc.k b j))
      simp only [address]
      rw [hplace]
      have hlt2 : segsKP data + (anc.k * b + j) < segsKP data + anc.k * ca := by
        rw [← hanc]; exact hlt'
      rw [hanc, CanonicalLogicalAction.logical_word_axis _ kind ⟨_, hlt2⟩]
      exact hc
    · intro code g hc hg
      simp only [multiCodeP, ite_true, Option.some.injEq] at hc
      subst hc
      have hfix := block_check ancCert ca b g hb hg
      have hcf := catP_fixed_right (regMatP data)
        (BlockRegister.certificate ancCert.block ca).matrix _ hfix
      rw [← signed_right (segsNP data) (anc.n * ca) anc.n (fun x ↦ anc.n * b + x)
        (denseOper anc.n g) (fun x hx ↦ by nlinarith)] at hcf
      simp only [address]
      rw [hplace]
      exact hcf
  · -- a data block
    simp only [groundWord, ite_eq_right hF] at hw
    rw [segLayoutP_lookup] at hw
    cases hs : segFindP data F with
    | none => rw [hs] at hw; simp at hw
    | some x =>
      obtain ⟨nb, kb, s⟩ := x
      rw [hs] at hw
      simp only [Option.map_some] at hw
      split_ifs at hw with hlt
      simp only [Option.some.injEq] at hw
      subst hw
      simp only [addressedFactorM, multiCodeP, ite_eq_right hF, hs, Option.map_some,
        Option.bind_some, Option.map_eq_some_iff] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      have hj : j < s.code.k := lt_of_selectedLogical hp
      have hbound := segFindP_bound data F nb kb s hs
      have hu : s.code.k * b + j < s.used := by
        have h1 := hlt.1
        rw [Nat.mul_comm b s.code.k] at h1
        omega
      have hb : b < s.count := by
        by_contra hb
        have : s.code.k * s.count ≤ s.code.k * b := Nat.mul_le_mul_left _ (by omega)
        have := s.hused
        omega
      have hplace : multiPlaceP data anc (F, b) = fun x ↦ nb + (s.code.n * b + x) := by
        funext x; simp [multiPlaceP, hF, hs]
      have hcode : multiCodeP data anc F = some s.code := by
        simp [multiCodeP, hF, hs]
      have hnb : ∀ x, x < s.code.n → nb + (s.code.n * b + x) < segsNP data := by
        intro x hx
        have : s.code.n * b + x < s.code.n * s.count := by nlinarith
        omega
      refine ⟨?_, ?_⟩
      · obtain ⟨p', hp', hint⟩ := reg_factorP data F nb kb s hs b j kind hb hj hu
        have hpp : p' = p := Option.some.inj (hp'.symm.trans hp)
        subst hpp
        have hc := catP_left (regMatP data) (BlockRegister.certificate ancCert.block ca).matrix
          _ _ hint
        have hq : kb + (s.code.k * b + j) < segsKP data := by omega
        have hlt2 : kb + b * s.code.k + j < segsKP data + anc.k * ca := hlt.2.1
        rw [axis_left _ _ _ _ hq, ← signed_left (segsNP data) (anc.n * ca) s.code.n
          (fun x ↦ nb + (s.code.n * b + x)) p' hnb] at hc
        show _ * _ = _ * signedMatrix _ (logicalWord _ kind (kb + b * s.code.k + j))
        simp only [address]
        rw [hplace, CanonicalLogicalAction.logical_word_axis _ kind ⟨_, hlt2⟩]
        have e : kb + b * s.code.k + j = kb + (s.code.k * b + j) := by
          rw [Nat.mul_comm b s.code.k]; omega
        simp only [e]
        exact hc
      · intro code g hc hg
        rw [hcode, Option.some.injEq] at hc
        subst hc
        have hfix := reg_checkP data F nb kb s hs b g hb hg
        have hcf := catP_fixed_left (regMatP data)
          (BlockRegister.certificate ancCert.block ca).matrix _ hfix
        rw [← signed_left (segsNP data) (anc.n * ca) s.code.n (fun x ↦ nb + (s.code.n * b + x))
          (denseOper s.code.n g) hnb] at hcf
        simp only [address]
        rw [hplace]
        exact hcf

end factor

/-! ## §3. The encoding -/

theorem multi_forallP (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) :
    ∀ (t : List GroundFactor) (words : List Word) (ps : List PauliString),
      groundWords (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k t = some words →
      t.mapM (addressedFactorM (multiCodeP data anc) (segsNP data + anc.n * ca)
        (multiPlaceP data anc)) = some ps →
        List.Forall₂ (fun a b ↦ a * (multiVP data ancCert ca) =
            (multiVP data ancCert ca) * b)
          (ps.map (signedMatrix (segsNP data + anc.n * ca)))
          (words.map fun w ↦ signedMatrix (segsKP data + anc.k * ca)
            (logicalWord (segsKP data + anc.k * ca) w.1 w.2))
  | [], words, ps, hw, hp => by
      simp only [groundWords, List.mapM_nil, Option.pure_def, Option.some.injEq] at hw hp
      subst hw hp; exact .nil
  | f :: t, words, ps, hw, hp => by
      simp only [groundWords, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hw hp
      obtain ⟨w, hw1, ws, hws, rfl⟩ := hw
      obtain ⟨a, ha, as, has, rfl⟩ := hp
      exact .cons (multi_factorP data ancCert ca f w a hw1 ha).1
        (multi_forallP data ancCert ca t ws as hws has)

/-- **Several families, one certified code each, satisfy the encoding interface.**  The extended
logical register holds the data families' wires (family `i` on `[LO_i, HI_i)`, whole blocks),
then each logical-ancilla block's wires; the physical register holds the families' blocks, then
the ancilla blocks. -/
noncomputable def multiFamilyPad (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) :
    Encoding (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
      (encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
      (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k where
  V := (multiVP data ancCert ca)
  isometry := multiVP_isometry data ancCert ca
  logical := by
    intro t words P hw hP
    obtain ⟨I, hI, _, rfl⟩ := codeModelM_logical hP
    simp only [interpretM, Option.map_eq_some_iff] at hI
    obtain ⟨ps, hps, rfl⟩ := hI
    have hall := multi_forallP data ancCert ca t words ps hw hps
    refine ⟨?_, ?_⟩
    · simp only [observable, product]
      exact prod_intertwine _ _ _ hall
    · intro S hS
      obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
      have hSb' : S ∈ checksM (multiCodeP data anc) (segsNP data + anc.n * ca)
          (multiPlaceP data anc) b := hSb
      obtain ⟨code, g, hc, hg, rfl⟩ := mem_checksM hSb'
      have hbt : ∃ f ∈ t, (f.1, f.2.1) = b := by
        simpa [parentBlocks, List.mem_eraseDups] using hb
      obtain ⟨f, hf, rfl⟩ := hbt
      obtain ⟨w, hw1⟩ := mapM_some_mem hw f hf
      obtain ⟨a, ha⟩ := mapM_some_mem hps f hf
      exact (multi_factorP data ancCert ca f w a hw1 ha).2 code g hc hg
  deliver := by
    intro sp b ch h
    cases sp <;>
    · simp only [codeModelM, encDeliver, deliveryOf, speciesOf] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hc.2.2, fun x y ↦ ?_, fun R ↦ ?_⟩
        · simp only [Matrix.mul_add, Matrix.add_mul, WireView.prepW_add, encodeDensity]
        · simp only [encodeDensity, ← Matrix.mul_assoc,
            multiVP_isometry data ancCert ca, Matrix.one_mul]
          simp only [Matrix.mul_assoc, multiVP_isometry data ancCert ca, Matrix.mul_one]
      · cases h
  deliverPlus := by
    intro b ch h
    simp only [codeModelM, encDeliver] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨hc.2.2, fun x y ↦ ?_, fun R ↦ ?_⟩
      · simp only [Matrix.mul_add, Matrix.add_mul, WireView.prepW_add, encodeDensity]
      · simp only [encodeDensity, ← Matrix.mul_assoc,
          multiVP_isometry data ancCert ca, Matrix.one_mul]
        simp only [Matrix.mul_assoc, multiVP_isometry data ancCert ca, Matrix.mul_one]
    · cases h

/-- The model's check count per family: the number of stabilizers of its code. -/
theorem multiFamilyPad_checks_length (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) (b : String × Nat) :
    ((codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
      (encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)).checks b).length =
      ((multiCodeP data anc b.1).map (·.stabs.length)).getD 0 :=
  codeModelM_checks_length b

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.segLayoutP_lookup
#verify_clean FormalRV.Compile.Passes.LayoutM.multiVP_isometry
#verify_clean FormalRV.Compile.Passes.LayoutM.multi_factorP
#verify_clean FormalRV.Compile.Passes.LayoutM.multiFamilyPad
#verify_clean FormalRV.Compile.Passes.LayoutM.multiFamilyPad_checks_length
