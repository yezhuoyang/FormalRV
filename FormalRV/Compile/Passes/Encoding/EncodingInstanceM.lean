import FormalRV.Compile.Passes.Register.RegisterSegs
import FormalRV.Compile.Passes.Layout.LayoutSimM
import FormalRV.Compile.Passes.FamilyTable

/-!
# The encoding interface over a family table: one certified code per family

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §3.6.

`multiFamily data anc ancCert ca` builds an `Encoding` (the interface of `LayoutSimM`) for the data
families `data` (`Seg`: a name, a certified code and a block count) followed by `ca` logical-ancilla
blocks of the code `anc`:

* the physical register is the tensor of the families' block registers, then the ancilla
  register: family `i` starts at physical bit `Σ_{j<i} n_j·c_j`;
* the logical register is the tensor of the same, family `i` on `[LO_i, HI_i)` with
  `LO_i = Σ_{j<i} k_j·c_j` and `HI_i = LO_i + k_i·c_i`: the layout `segLayout data` tiles
  `[0, dc)` and a family's range is a whole number of blocks BY CONSTRUCTION (the instance's
  `k_F ∣ HI_F − LO_F`), and the ancilla blocks follow from `dc`;
* the model is `codeModelM` with the code of a family found by name (`multiCode`), and the block
  `(F, b)` on the wires of block `b` of the segment `F` (`multiPlace`).

No hypothesis on the names: a data segment named `LogicalAncilla` is unreachable (the ancilla
branch of `groundWord` and `multiCode` takes the name first).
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
open FormalRV.Compile.Passes.Layout (encDeliver prod_intertwine mapM_some_mem ancWire speciesOf deliveryOf)

/-! ## §1. The layout, the codes and the placement of the segments -/

/-- The layout of the data segments: segment `i` on the logical wires after the earlier ones. -/
def segLayout : List Seg → PLayout
  | [] => []
  | s :: r => ⟨s.name, s.code.k, 0, s.code.k * s.count⟩ ::
      (segLayout r).map fun e ↦
        ⟨e.fam, e.k, e.lo + s.code.k * s.count, e.hi + s.code.k * s.count⟩

theorem segLayout_lookup : ∀ (segs : List Seg) (F : String),
    (segLayout segs).lookup F = (segFind segs F).map fun x ↦
      (⟨F, x.2.2.code.k, x.2.1, x.2.1 + x.2.2.code.k * x.2.2.count⟩ : PFam)
  | [], F => rfl
  | t :: r, F => by
      by_cases hn : t.name = F
      · subst hn
        simp [PLayout.lookup, segLayout, segFind]
      · have ih := segLayout_lookup r F
        have hseg : segFind (t :: r) F = (segFind r F).map fun x ↦
            (x.1 + t.code.n * t.count, x.2.1 + t.code.k * t.count, x.2.2) := by
          simp [segFind, hn]
        have hl : (segLayout (t :: r)).lookup F = ((segLayout r).lookup F).map
            (fun e ↦ (⟨e.fam, e.k, e.lo + t.code.k * t.count, e.hi + t.code.k * t.count⟩ : PFam)) := by
          have hlay : segLayout (t :: r) = (⟨t.name, t.code.k, 0, t.code.k * t.count⟩ : PFam) ::
              (segLayout r).map fun e ↦
                ⟨e.fam, e.k, e.lo + t.code.k * t.count, e.hi + t.code.k * t.count⟩ := rfl
          rw [PLayout.lookup, hlay, List.find?_cons_of_neg (by simpa using hn), List.find?_map]
          rfl
        rw [hseg, Option.map_map, hl, ih, Option.map_map]
        congr 1
        funext x
        obtain ⟨nb, kb, s⟩ := x
        simp only [Function.comp]
        congr 1 <;> omega

/-- The code of a family: the ancilla code for `LogicalAncilla`, else the segment's by name. -/
def multiCode (data : List Seg) (anc : CodeBlock) : CodeTable := fun F ↦
  if F = "LogicalAncilla" then some anc else (segFind data F).map (·.2.2.code)

/-- Block `(F, b)` of a data segment on the physical wires `nb + n·b + i`; ancilla block `b` on
`segsN data + n_anc·b + i`. -/
def multiPlace (data : List Seg) (anc : CodeBlock) : Placement := fun a i ↦
  if a.1 = "LogicalAncilla" then segsN data + (anc.n * a.2 + i)
  else match segFind data a.1 with
    | some (nb, _, s) => nb + (s.code.n * a.2 + i)
    | none => 0

/-- The isometry: the data register, then the ancilla register. -/
noncomputable def multiV (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) :
    BlockEncoding.Certificate (Fin (2 ^ (segsN data + anc.n * ca)))
      (Fin (2 ^ (segsK data + anc.k * ca))) :=
  catCert (regCert data) (BlockRegister.certificate ancCert.block ca)

/-! ## §2. One factor -/

theorem lt_of_selectedLogical {code : CodeBlock} {kind : FormalRV.PPM.Prog.PKind} {i : Nat}
    {p : PauliString} (h : selectedLogical code kind i = some p) : i < code.k := by
  unfold selectedLogical at h
  by_contra hi
  rw [if_neg hi] at h
  cases h

section factor

variable (data : List Seg) {anc : CodeBlock} (ancCert : CertifiedCodeBlock.Certificate anc)
  (ca : Nat)

/-- **A represented factor** intertwines its logical word, and its block's placed stabilizers fix
the isometry. -/
theorem multi_factor (f : GroundFactor) (w : Word) (a : PauliString)
    (hw : groundWord (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k f = some w)
    (ha : addressedFactorM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc) f =
      some a) :
    signedMatrix (segsN data + anc.n * ca) a * (multiV data ancCert ca).matrix =
        (multiV data ancCert ca).matrix *
          signedMatrix (segsK data + anc.k * ca)
            (logicalWord (segsK data + anc.k * ca) w.1 w.2) ∧
      ∀ (code : CodeBlock) (g : CodeOper), multiCode data anc f.1 = some code → g ∈ code.stabs →
        signedMatrix (segsN data + anc.n * ca)
            (ambient (segsN data + anc.n * ca) code.n (multiPlace data anc (address f))
              (denseOper code.n g)) * (multiV data ancCert ca).matrix =
          (multiV data ancCert ca).matrix := by
  obtain ⟨F, b, j, kind⟩ := f
  by_cases hF : F = "LogicalAncilla"
  · -- a logical-ancilla block
    subst hF
    simp only [groundWord, if_true] at hw
    split_ifs at hw with hlt
    simp only [Option.some.injEq] at hw
    subst hw
    simp only [addressedFactorM, multiCode, if_true, Option.bind_some, Option.map_eq_some_iff] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    have hj : j < anc.k := lt_of_selectedLogical hp
    have hb : b < ca := by
      by_contra hb
      have : ca * anc.k ≤ b * anc.k := Nat.mul_le_mul_right _ (by omega)
      simp only [ancWire] at hlt
      nlinarith
    have hlt' : ancWire (segsK data) anc.k b j < segsK data + anc.k * ca := hlt
    have hplace : multiPlace data anc ("LogicalAncilla", b) =
        fun x ↦ segsN data + (anc.n * b + x) := by
      funext x; simp [multiPlace]
    refine ⟨?_, ?_⟩
    · obtain ⟨p', hp', hint⟩ := BlockRegisterOperators.declared_intertwines ancCert ca ⟨b, hb⟩
        ⟨j, hj⟩ kind
      have hpp : p' = p := Option.some.inj (hp'.symm.trans hp)
      subst hpp
      have hc := cat_right (regCert data) (BlockRegister.certificate ancCert.block ca) _ _ hint
      have hwire : (BlockRegister.wire anc.k ca ⟨b, hb⟩ ⟨j, hj⟩).val = anc.k * b + j := rfl
      have hanc : ancWire (segsK data) anc.k b j = segsK data + (anc.k * b + j) := by
        simp only [ancWire]; rw [Nat.mul_comm b anc.k]; omega
      rw [hwire, axis_right, ← signed_right (segsN data) (anc.n * ca) anc.n
        (fun x ↦ anc.n * b + x) p' (fun x hx ↦ by nlinarith)] at hc
      show _ * _ = _ * signedMatrix _ (logicalWord _ kind (ancWire (segsK data) anc.k b j))
      simp only [address]
      rw [hplace]
      have hlt2 : segsK data + (anc.k * b + j) < segsK data + anc.k * ca := by
        rw [← hanc]; exact hlt'
      rw [hanc, CanonicalLogicalAction.logical_word_axis _ kind ⟨_, hlt2⟩]
      exact hc
    · intro code g hc hg
      simp only [multiCode, if_true, Option.some.injEq] at hc
      subst hc
      have hfix := block_check ancCert ca b g hb hg
      have hcf := cat_fixed_right (regCert data) (BlockRegister.certificate ancCert.block ca) _ hfix
      rw [← signed_right (segsN data) (anc.n * ca) anc.n (fun x ↦ anc.n * b + x)
        (denseOper anc.n g) (fun x hx ↦ by nlinarith)] at hcf
      simp only [address]
      rw [hplace]
      exact hcf
  · -- a data block
    simp only [groundWord, if_neg hF] at hw
    rw [segLayout_lookup] at hw
    cases hs : segFind data F with
    | none => rw [hs] at hw; simp at hw
    | some x =>
      obtain ⟨nb, kb, s⟩ := x
      rw [hs] at hw
      simp only [Option.map_some] at hw
      split_ifs at hw with hlt
      simp only [Option.some.injEq] at hw
      subst hw
      simp only [addressedFactorM, multiCode, if_neg hF, hs, Option.map_some, Option.bind_some,
        Option.map_eq_some_iff] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      have hj : j < s.code.k := lt_of_selectedLogical hp
      have hbound := segFind_bound data F nb kb s hs
      have hb : b < s.count := by
        by_contra hb
        have : s.count * s.code.k ≤ b * s.code.k := Nat.mul_le_mul_right _ (by omega)
        nlinarith [hlt.1]
      have hplace : multiPlace data anc (F, b) = fun x ↦ nb + (s.code.n * b + x) := by
        funext x; simp [multiPlace, hF, hs]
      have hcode : multiCode data anc F = some s.code := by
        simp [multiCode, hF, hs]
      have hnb : ∀ x, x < s.code.n → nb + (s.code.n * b + x) < segsN data := by
        intro x hx
        have : s.code.n * b + x < s.code.n * s.count := by nlinarith
        omega
      refine ⟨?_, ?_⟩
      · obtain ⟨p', hp', hint⟩ := reg_factor data F nb kb s hs b j kind hb hj
        have hpp : p' = p := Option.some.inj (hp'.symm.trans hp)
        subst hpp
        have hc := cat_left (regCert data) (BlockRegister.certificate ancCert.block ca) _ _ hint
        have hq : kb + (s.code.k * b + j) < segsK data := by
          have : s.code.k * b + j < s.code.k * s.count := by nlinarith
          omega
        have hlt2 : kb + b * s.code.k + j < segsK data + anc.k * ca := by
          have : s.code.k * b + j < s.code.k * s.count := by nlinarith
          nlinarith
        rw [axis_left _ _ _ _ hq, ← signed_left (segsN data) (anc.n * ca) s.code.n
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
        have hfix := reg_check data F nb kb s hs b g hb hg
        have hcf := cat_fixed_left (regCert data) (BlockRegister.certificate ancCert.block ca) _ hfix
        rw [← signed_left (segsN data) (anc.n * ca) s.code.n (fun x ↦ nb + (s.code.n * b + x))
          (denseOper s.code.n g) hnb] at hcf
        simp only [address]
        rw [hplace]
        exact hcf

end factor

/-! ## §3. The encoding -/

theorem multi_forall (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) :
    ∀ (t : List GroundFactor) (words : List Word) (ps : List PauliString),
      groundWords (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k t = some words →
      t.mapM (addressedFactorM (multiCode data anc) (segsN data + anc.n * ca)
        (multiPlace data anc)) = some ps →
        List.Forall₂ (fun a b ↦ a * (multiV data ancCert ca).matrix =
            (multiV data ancCert ca).matrix * b)
          (ps.map (signedMatrix (segsN data + anc.n * ca)))
          (words.map fun w ↦ signedMatrix (segsK data + anc.k * ca)
            (logicalWord (segsK data + anc.k * ca) w.1 w.2))
  | [], words, ps, hw, hp => by
      simp only [groundWords, List.mapM_nil, Option.pure_def, Option.some.injEq] at hw hp
      subst hw hp; exact .nil
  | f :: t, words, ps, hw, hp => by
      simp only [groundWords, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hw hp
      obtain ⟨w, hw1, ws, hws, rfl⟩ := hw
      obtain ⟨a, ha, as, has, rfl⟩ := hp
      exact .cons (multi_factor data ancCert ca f w a hw1 ha).1
        (multi_forall data ancCert ca t ws as hws has)

/-- **Several families, one certified code each, satisfy the encoding interface.**  The extended
logical register holds the data families' wires (family `i` on `[LO_i, HI_i)`, whole blocks),
then each logical-ancilla block's wires; the physical register holds the families' blocks, then
the ancilla blocks. -/
noncomputable def multiFamily (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) :
    Encoding (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
      (encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
      (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k where
  V := (multiV data ancCert ca).matrix
  isometry := (multiV data ancCert ca).isometry
  logical := by
    intro t words P hw hP
    obtain ⟨I, hI, _, rfl⟩ := codeModelM_logical hP
    simp only [interpretM, Option.map_eq_some_iff] at hI
    obtain ⟨ps, hps, rfl⟩ := hI
    have hall := multi_forall data ancCert ca t words ps hw hps
    refine ⟨?_, ?_⟩
    · simp only [observable, product]
      exact prod_intertwine _ _ _ hall
    · intro S hS
      obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
      have hSb' : S ∈ checksM (multiCode data anc) (segsN data + anc.n * ca)
          (multiPlace data anc) b := hSb
      obtain ⟨code, g, hc, hg, rfl⟩ := mem_checksM hSb'
      have hbt : ∃ f ∈ t, (f.1, f.2.1) = b := by
        simpa [parentBlocks, List.mem_eraseDups] using hb
      obtain ⟨f, hf, rfl⟩ := hbt
      obtain ⟨w, hw1⟩ := mapM_some_mem hw f hf
      obtain ⟨a, ha⟩ := mapM_some_mem hps f hf
      exact (multi_factor data ancCert ca f w a hw1 ha).2 code g hc hg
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
            (multiV data ancCert ca).isometry, Matrix.one_mul]
          simp only [Matrix.mul_assoc, (multiV data ancCert ca).isometry, Matrix.mul_one]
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
          (multiV data ancCert ca).isometry, Matrix.one_mul]
        simp only [Matrix.mul_assoc, (multiV data ancCert ca).isometry, Matrix.mul_one]
    · cases h

/-- The model's check count per family: the number of stabilizers of its code. -/
theorem multiFamily_checks_length (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat) (b : String × Nat) :
    ((codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
      (encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k)).checks b).length =
      ((multiCode data anc b.1).map (·.stabs.length)).getD 0 :=
  codeModelM_checks_length b

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.segLayout_lookup
#verify_clean FormalRV.Compile.Passes.LayoutM.multi_factor
#verify_clean FormalRV.Compile.Passes.LayoutM.multiFamily
#verify_clean FormalRV.Compile.Passes.LayoutM.multiFamily_checks_length
