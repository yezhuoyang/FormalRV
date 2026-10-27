import FormalRV.Compile.Passes.Layout.LayoutSim
import FormalRV.Compile.Passes.CodeModel
import FormalRV.Compile.CodeBlock.CertifiedCodeBlock
import FormalRV.Compile.Register.Block.BlockRegisterChecks

/-!
# The encoding interface is satisfiable: certified code blocks

`singleBlock` builds an `Encoding` for the stabilizer-formalism model of any code with a
`CertifiedCodeBlock.Certificate` (checked signed code, rank witness, isometric encoder, logical
action).  The logical register of `k` qubits sits in one block.

`multiBlock` does the same for `cd` data blocks and `ca` logical-ancilla blocks, the registers
of a real program: physical block `B` occupies wires `[n·B, n·(B+1))` and logical wires
`[k·B, k·(B+1))`, the compiler's little-endian layout (`BlockRegister`); data block `b` is
physical block `b`, logical-ancilla block `b` physical block `cd + b` (`famPlacement`).  Its
delivery model prepares the resource state through the encoder (`encDeliver`).  The encoder is the tensor power of the
block encoder (`BlockRegister.certificate`); each factor's representative intertwines its
logical word on its own block (`BlockRegisterOperators.declared_intertwines`); each declared
stabilizer, placed on a block, is a check of the tensor certificate and fixes its image.

With `compile_sound` this shows the end-to-end theorem's hypotheses hold for real codes at
every block count.  The existing receipt `Examples/CompilerExport/GeneralCodeBlockReceipt`
certifies the non-CSS [[5,1,3]] code.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.QParamQEC.Syntax
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.ExactCodeEncoder (logicalWord)
open FormalRV.Framework.PauliSem
open FormalRV.PauliRotation (opsMat)
open FormalRV.Compile.Passes.WireView (prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.EncodingIsometry (encodeDensity)

theorem opsMat_congr : ∀ (n : Nat) (f g : Nat → FormalRV.BQCode.Pauli), (∀ i < n, f i = g i) →
    opsMat n f = opsMat n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [opsMat]
      rw [opsMat_congr n (fun i ↦ f (i + 1)) (fun i ↦ g (i + 1)) (fun i hi ↦ h (i + 1) (by omega)),
        h 0 (by omega)]

/-- Placing a width-`n` representative at the identity changes no matrix. -/
theorem signedMatrix_ambient_id (n : Nat) (p : PauliString) :
    signedMatrix n (ambient n n (fun i ↦ i) p) = signedMatrix n p := by
  simp only [signedMatrix, ambient_phase]
  congr 1
  apply opsMat_congr
  intro i hi
  rw [ambient_at n n (fun i ↦ i) p i hi hi (fun j _ h ↦ h)]

/-- Every block on the same wires.  A valid logical wire (`block·k + j < k`) names block 0. -/
def blockZero : Placement := fun _ i ↦ i

theorem prod_intertwine {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (V : Matrix P L ℂ) :
    ∀ (A : List (Matrix P P ℂ)) (B : List (Matrix L L ℂ)),
      List.Forall₂ (fun a b ↦ a * V = V * b) A B → A.prod * V = V * B.prod
  | [], [], .nil => by simp
  | a :: A, b :: B, .cons hab h => by
      rw [List.prod_cons, List.prod_cons, Matrix.mul_assoc, prod_intertwine V A B h,
        ← Matrix.mul_assoc, hab, Matrix.mul_assoc]

variable {code : CodeBlock}

/-- A ground factor of the data family names data wires. -/
theorem groundWord_data {dc lw k : Nat} {f : GroundFactor} (hf : f.1 ≠ "LogicalAncilla") :
    groundWord dc lw k f = if f.2.1 * k + f.2.2.1 < lw ∧ f.2.1 * k + f.2.2.1 < dc then
      some (f.2.2.2, f.2.1 * k + f.2.2.1) else none := by
  simp only [groundWord, if_neg hf]

/-- Without room past the data wires, no logical-ancilla factor names a wire. -/
theorem groundWord_anc_none {dc lw k : Nat} (hdl : lw ≤ dc) {f : GroundFactor}
    (hf : f.1 = "LogicalAncilla") : groundWord dc lw k f = none := by
  simp only [groundWord, if_pos hf, ancWire]
  rw [if_neg (by omega)]

/-- Each factor of a valid target: its representative intertwines its logical word. -/
theorem factors_intertwine (c : CertifiedCodeBlock.Certificate code) :
    ∀ (t : List GroundFactor) (words : List Word) (ps : List PauliString),
      groundWords code.k code.k code.k t = some words →
      t.mapM (addressedFactor code code.n blockZero) = some ps →
        List.Forall₂ (fun a b ↦ a * c.block.matrix = c.block.matrix * b)
          (ps.map (signedMatrix code.n))
          (words.map fun w ↦ signedMatrix code.k (logicalWord code.k w.1 w.2))
  | [], words, ps, hw, hp => by
      simp only [groundWords, List.mapM_nil, Option.pure_def, Option.some.injEq] at hw hp
      subst hw hp; exact .nil
  | f :: t, words, ps, hw, hp => by
      simp only [groundWords, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hw hp
      obtain ⟨w, hw1, ws, hws, rfl⟩ := hw
      obtain ⟨a, ha, as, has, rfl⟩ := hp
      by_cases hfam : f.1 = "LogicalAncilla"
      · rw [groundWord_anc_none le_rfl hfam] at hw1; cases hw1
      rw [groundWord_data hfam] at hw1
      obtain ⟨fam, blk, j, kind⟩ := f
      split at hw1
      · rename_i hlt
        simp only [Option.some.injEq] at hw1
        subst hw1
        have hj : j < code.k := by
          have := hlt.1
          rcases Nat.eq_zero_or_pos blk with h0 | hb
          · subst h0; simpa using this
          · nlinarith
        have hblk : blk * code.k + j = j := by
          rcases Nat.eq_zero_or_pos blk with h0 | hb
          · subst h0; simp
          · exfalso; nlinarith [hlt.1]
        obtain ⟨p, hsel, hact⟩ := c.logical_action kind ⟨j, hj⟩
        simp only [addressedFactor, hsel, Option.map_some, Option.some.injEq] at ha
        subst ha
        refine .cons ?_ (factors_intertwine c t ws as hws has)
        show signedMatrix code.n (ambient code.n code.n (fun i ↦ i) p) * _ =
          _ * signedMatrix code.k (logicalWord code.k kind (blk * code.k + j))
        rw [signedMatrix_ambient_id, hblk]
        exact hact
      · cases hw1

/-- **A certified code block satisfies the encoding interface**; it delivers nothing. -/
noncomputable def singleBlock (c : CertifiedCodeBlock.Certificate code) (fam : String) :
    Encoding (codeModel code code.n blockZero (fun _ _ ↦ none)) fam code.k code.k code.k where
  V := c.block.matrix
  isometry := c.sound.1
  logical := by
    intro t words P _ hw hP
    obtain ⟨I, hI, _, rfl⟩ := codeModel_logical hP
    simp only [interpret, Option.map_eq_some_iff] at hI
    obtain ⟨ps, hps, rfl⟩ := hI
    refine ⟨?_, ?_⟩
    · simp only [observable, product]
      rw [show (words.map fun w ↦ signedMatrix code.k (logicalWord code.k w.1 w.2)) =
        words.map (fun w ↦ signedMatrix code.k (logicalWord code.k w.1 w.2)) from rfl]
      exact prod_intertwine _ _ _ (factors_intertwine c t words ps hw hps)
    · intro S hS
      simp only [codeModel, List.mem_flatMap, List.mem_map] at hS
      obtain ⟨b, _, g, hg, rfl⟩ := hS
      have hbz : blockZero b = fun i ↦ i := rfl
      rw [hbz, signedMatrix_ambient_id]
      exact c.encoding.stabilizer g hg
  deliver := by
    intro sp b ch h
    cases h
  deliverPlus := by
    intro b ch h
    cases h

/-! ## Several blocks -/

/-- Block `(family, b)` on the wires `[n·b, n·(b+1))`. -/
def consecutive (n : Nat) : Placement := fun a i ↦ n * a.2 + i

theorem mapM_some_mem {α β : Type*} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, ys, h, x, hx => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨b, hb, bs, hbs, rfl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, hb⟩
      · exact mapM_some_mem hbs x hx

/-- A represented, valid factor names a block below `count` and a logical index below `k`. -/
theorem factor_bounds {count : Nat} {f : GroundFactor} {w : Word} {p : PauliString}
    (hw : groundWord (code.k * count) (code.k * count) code.k f = some w)
    (hp : addressedFactor code (code.n * count) (consecutive code.n) f = some p) :
    f.2.1 < count ∧ f.2.2.1 < code.k := by
  by_cases hfam : f.1 = "LogicalAncilla"
  · rw [groundWord_anc_none le_rfl hfam] at hw; cases hw
  rw [groundWord_data hfam] at hw
  obtain ⟨fam, blk, j, kind⟩ := f
  show blk < count ∧ j < code.k
  simp only [addressedFactor, Option.map_eq_some_iff] at hp
  obtain ⟨q, hq, _⟩ := hp
  have hj : j < code.k := by
    by_contra h
    simp [CodeInterpretation.selectedLogical, h] at hq
  split at hw
  · rename_i hlt
    refine ⟨?_, hj⟩
    by_contra hb
    have : code.k * count ≤ blk * code.k := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    simp only at hlt
    omega
  · cases hw

theorem factors_intertwine_blocks (c : CertifiedCodeBlock.Certificate code) (count : Nat) :
    ∀ (t : List GroundFactor) (words : List Word) (ps : List PauliString),
      groundWords (code.k * count) (code.k * count) code.k t = some words →
      t.mapM (addressedFactor code (code.n * count) (consecutive code.n)) = some ps →
        List.Forall₂ (fun a b ↦ a * (BlockRegister.certificate c.block count).matrix =
            (BlockRegister.certificate c.block count).matrix * b)
          (ps.map (signedMatrix (code.n * count)))
          (words.map fun w ↦ signedMatrix (code.k * count) (logicalWord (code.k * count) w.1 w.2))
  | [], words, ps, hw, hp => by
      simp only [groundWords, List.mapM_nil, Option.pure_def, Option.some.injEq] at hw hp
      subst hw hp; exact .nil
  | f :: t, words, ps, hw, hp => by
      simp only [groundWords, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hw hp
      obtain ⟨w, hw1, ws, hws, rfl⟩ := hw
      obtain ⟨a, ha, as, has, rfl⟩ := hp
      obtain ⟨hblk, hj⟩ := factor_bounds hw1 ha
      by_cases hfam : f.1 = "LogicalAncilla"
      · rw [groundWord_anc_none le_rfl hfam] at hw1; cases hw1
      rw [groundWord_data hfam] at hw1
      obtain ⟨fam, blk, j, kind⟩ := f
      split at hw1
      · rename_i hlt
        simp only [Option.some.injEq] at hw1
        subst hw1
        obtain ⟨p, hsel, hact⟩ := BlockRegisterOperators.declared_intertwines c count
          ⟨blk, hblk⟩ ⟨j, hj⟩ kind
        simp only [addressedFactor, address, hsel, Option.map_some, Option.some.injEq] at ha
        subst ha
        refine .cons ?_ (factors_intertwine_blocks c count t ws as hws has)
        have hwire : (BlockRegister.wire code.k count ⟨blk, hblk⟩ ⟨j, hj⟩).val =
            blk * code.k + j := by
          simp [BlockRegister.wire, Nat.mul_comm]
        show signedMatrix (code.n * count) (ambient (code.n * count) code.n
          (fun i ↦ code.n * blk + i) p) * _ = _ * signedMatrix (code.k * count)
            (logicalWord (code.k * count) kind (blk * code.k + j))
        rw [CanonicalLogicalAction.logical_word_axis (code.k * count) kind
          ⟨blk * code.k + j, hlt.1⟩]
        rw [hwire] at hact
        exact hact
      · cases hw1

/-! ## Data and logical-ancilla blocks -/

/-- Data block `b` on the wires of block `b`; logical-ancilla block `b` past the `cd` data
blocks. -/
def famPlacement (n cd : Nat) : Placement := fun a i ↦
  n * (if a.1 = "LogicalAncilla" then cd + a.2 else a.2) + i

/-- A factor on its physical block, in one family. -/
def normF (cd : Nat) (f : GroundFactor) : GroundFactor :=
  ("", if f.1 = "LogicalAncilla" then cd + f.2.1 else f.2.1, f.2.2.1, f.2.2.2)

theorem addressed_norm (width n cd : Nat) (f : GroundFactor) :
    addressedFactor code width (famPlacement n cd) f =
      addressedFactor code width (consecutive n) (normF cd f) := rfl

theorem mapM_norm (width n cd : Nat) :
    ∀ t : List GroundFactor, t.mapM (addressedFactor code width (famPlacement n cd)) =
      (t.map (normF cd)).mapM (addressedFactor code width (consecutive n))
  | [] => rfl
  | f :: t => by
      simp only [List.mapM_cons, List.map_cons, addressed_norm width n cd f, mapM_norm width n cd t]

theorem groundWord_norm {cd ca : Nat} {f : GroundFactor} {w : Word}
    (h : groundWord (code.k * cd) (code.k * (cd + ca)) code.k f = some w) :
    groundWord (code.k * (cd + ca)) (code.k * (cd + ca)) code.k (normF cd f) = some w := by
  have hne : (normF cd f).1 ≠ "LogicalAncilla" := by simp [normF]
  rw [groundWord_data hne]
  obtain ⟨fam, blk, j, kind⟩ := f
  by_cases hfam : fam = "LogicalAncilla"
  · simp only [groundWord, hfam, if_true, ancWire] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h
      subst h
      simp only [normF, hfam, if_true]
      have heq : (cd + blk) * code.k + j = code.k * cd + blk * code.k + j := by ring
      rw [heq, if_pos ⟨hlt, hlt⟩]
    · cases h
  · rw [groundWord_data hfam] at h
    simp only at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h
      subst h
      simp only [normF, hfam, if_false]
      have : code.k * cd ≤ code.k * (cd + ca) := Nat.mul_le_mul_left _ (by omega)
      rw [if_pos ⟨hlt.1, by omega⟩]
    · cases h

theorem groundWords_norm {cd ca : Nat} :
    ∀ {t : List GroundFactor} {words : List Word},
      groundWords (code.k * cd) (code.k * (cd + ca)) code.k t = some words →
      groundWords (code.k * (cd + ca)) (code.k * (cd + ca)) code.k (t.map (normF cd)) = some words
  | [], words, h => h
  | f :: t, words, h => by
      simp only [groundWords, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, List.map_cons] at h ⊢
      obtain ⟨w, hw1, ws, hws, rfl⟩ := h
      exact ⟨w, groundWord_norm hw1, ws, groundWords_norm hws, rfl⟩

/-- The species a delivery prepares. -/
def speciesOf : Delivery → Option FormalRV.QParamPPM.MagicSpecies
  | .magic .tState => some .tState
  | .magic .cczState => some .cczState
  | .magic .autoCczState => none
  | .state .yPlus => some .yState
  | .state .plus => none

theorem speciesOf_deliveryOf (sp : FormalRV.QParamPPM.MagicSpecies) :
    speciesOf (deliveryOf sp) = some sp := by
  cases sp <;> rfl

/-- **The encoded delivery**: the resource state prepared on the first logical wires of the
named logical-ancilla blocks, through the encoder. -/
noncomputable def encDeliver {w lw : Nat} (V : Matrix (Fin (2 ^ w)) (Fin (2 ^ lw)) ℂ) (dc k : Nat) :
    Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ → Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :=
  fun d blk ↦ match d with
  | .state .plus =>
      if h : blk.1 = "LogicalAncilla" ∧ blk.2.2 = blk.2.1 + 1 ∧ ancWire dc k blk.2.1 0 < lw then
        some fun σ ↦ encodeDensity V (prepW lw (fun _ : Fin 1 ↦ ⟨ancWire dc k blk.2.1 0, h.2.2⟩)
          WireView.plusKet (V.conjTranspose * σ * V))
      else none
  | d => match speciesOf d with
    | none => none
    | some sp =>
        if h : blk.1 = "LogicalAncilla" ∧ blk.2.2 = blk.2.1 + arity sp ∧
            ∀ t : Fin (arity sp), ancWire dc k (blk.2.1 + t) 0 < lw then
          some fun σ ↦ encodeDensity V
            (prepW lw (fun t ↦ ⟨ancWire dc k (blk.2.1 + t) 0, h.2.2 t⟩)
              (fun p ↦ ket sp (bits.symm p)) (V.conjTranspose * σ * V))
        else none

/-- **`cd` data blocks and `ca` logical-ancilla blocks of a certified code satisfy the encoding
interface.**  The extended logical register holds the data wires, then each logical-ancilla
block's wires. -/
noncomputable def multiBlock (c : CertifiedCodeBlock.Certificate code) (cd ca : Nat)
    (fam : String) :
    Encoding (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
      (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k)) fam
      (code.k * cd) (code.k * (cd + ca)) code.k where
  V := (BlockRegister.certificate c.block (cd + ca)).matrix
  isometry := (BlockRegister.certificate c.block (cd + ca)).isometry
  logical := by
    intro t words P _ hw hP
    obtain ⟨I, hI, _, rfl⟩ := codeModel_logical hP
    simp only [interpret, Option.map_eq_some_iff] at hI
    obtain ⟨ps, hps, rfl⟩ := hI
    have hw' := groundWords_norm hw
    have hps' : (t.map (normF cd)).mapM
        (addressedFactor code (code.n * (cd + ca)) (consecutive code.n)) = some ps := by
      rw [← mapM_norm]; exact hps
    refine ⟨?_, ?_⟩
    · simp only [observable, product]
      exact prod_intertwine _ _ _ (factors_intertwine_blocks c (cd + ca) _ words ps hw' hps')
    · intro S hS
      simp only [codeModel, List.mem_flatMap, List.mem_map] at hS
      obtain ⟨b, hb, g, hg, rfl⟩ := hS
      -- the parent block is one of the target's blocks, hence below the block count
      have hbt : ∃ f ∈ t, (f.1, f.2.1) = b := by
        simpa [parentBlocks, List.mem_eraseDups] using hb
      obtain ⟨f, hf, rfl⟩ := hbt
      have hfn : normF cd f ∈ t.map (normF cd) := List.mem_map.mpr ⟨f, hf, rfl⟩
      obtain ⟨w, hw1⟩ := mapM_some_mem hw' _ hfn
      obtain ⟨p, hp1⟩ := mapM_some_mem hps' _ hfn
      have hblk := (factor_bounds hw1 hp1).1
      have hplace : famPlacement code.n cd (f.1, f.2.1) =
          fun i ↦ code.n * (normF cd f).2.1 + i := rfl
      rw [hplace]
      have hcheck : signedMatrix code.n (denseOper code.n g) ∈ c.block.checks := by
        show _ ∈ code.stabs.map fun op ↦ signedMatrix code.n (denseOper code.n op)
        exact List.mem_map.mpr ⟨g, hg, rfl⟩
      have hflat : BlockRegister.onPort (signedMatrix code.n (denseOper code.n g)) (cd + ca)
          ⟨(normF cd f).2.1, hblk⟩ ∈ (BlockRegister.certificate c.block (cd + ca)).checks := by
        rw [BlockRegisterChecks.flat_checks]
        exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨⟨(normF cd f).2.1, hblk⟩, rfl⟩,
          List.mem_map.mpr ⟨_, hcheck, rfl⟩⟩
      have hS := (BlockRegister.certificate c.block (cd + ca)).fixed _ hflat
      rw [BlockRegisterOperators.onPort_signed] at hS
      exact hS
  deliver := by
    intro sp b ch h
    cases sp <;>
    · simp only [codeModel, encDeliver, deliveryOf, speciesOf] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hc.2.2, fun x y ↦ ?_, fun R ↦ ?_⟩
        · simp only [Matrix.mul_add, Matrix.add_mul, WireView.prepW_add, encodeDensity]
        · simp only [encodeDensity, ← Matrix.mul_assoc,
            (BlockRegister.certificate c.block (cd + ca)).isometry, Matrix.one_mul]
          simp only [Matrix.mul_assoc, (BlockRegister.certificate c.block (cd + ca)).isometry,
            Matrix.mul_one]
      · cases h
  deliverPlus := by
    intro b ch h
    simp only [codeModel, encDeliver] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨hc.2.2, fun x y ↦ ?_, fun R ↦ ?_⟩
      · simp only [Matrix.mul_add, Matrix.add_mul, WireView.prepW_add, encodeDensity]
      · simp only [encodeDensity, ← Matrix.mul_assoc,
          (BlockRegister.certificate c.block (cd + ca)).isometry, Matrix.one_mul]
        simp only [Matrix.mul_assoc, (BlockRegister.certificate c.block (cd + ca)).isometry,
          Matrix.mul_one]
    · cases h

end FormalRV.Compile.Passes.Layout
