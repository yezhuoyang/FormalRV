/-
  FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Def
  ==============================================================================
  The Gidney-2025 w=6 SPLIT power-product lookup as a REAL, layout-parametric `BaseCom`
  circuit — the ALGORITHM is exposed as named pieces (NOT an opaque `stageAt` over
  `List.range 57`):

      splitLookup6Padded
        =  computeLowProducts       -- 4 persistent low-half power-product ANDs  (prod 0..3)
        ;  computeHighProducts      -- 4 persistent high-half power-product ANDs (prod 4..7)
        ;  constantWrite            -- ∅-monomial: unconditional X-write of coefficient word T[0]
        ;  lowOnlyWrites            -- 7 one-sided low monomials  → CX-fanout of their coeff word
        ;  highOnlyWrites           -- 7 one-sided high monomials → CX-fanout of their coeff word
        ;  crossWritesPadded        -- 7×7 = 49 cross monomials → `multiTargetANDWrite` (Cartesian!)
        ;  cleanupHighProducts      -- reverse-order measured uncompute of prod 4..7
        ;  cleanupLowProducts       -- reverse-order measured uncompute of prod 3..0

  The 49 cross writes arise from the LENGTH of the `lowMonos × highMonos` Cartesian product
  (`crossStages_length`), not a copied scalar.  Each cross write reuses the generic extracted
  `multiTargetANDWrite` (its own `.t = 4`).  Target lists are the ANF coefficient words placed on
  the output register via `wordCnotsAt (wordPos L) W (coefficientWord T mask)`.

  Faithful to the algorithm & the nonlinear (Toffoli/T) count, NOT to reaction depth (the reused
  `measANDUncompute` uses immediate Clifford corrections).  Arithmetic module — imports NO Audit
  module.  `#verify_clean`-gated below.
-/
import FormalRV.Arithmetic.PowerProductLookup.MultiTargetWrite
import FormalRV.Arithmetic.PowerProductLookup.ANF
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.PowerProductLookup

open FormalRV.Framework FormalRV.Framework.BaseUCom FormalRV.Framework.BaseCom FormalRV.Resource
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.Resource (baseComWellTyped_measANDUncompute)
open FormalRV.BQAlgo FormalRV.Shor.WindowedCircuit FormalRV.Arithmetic Matrix

variable {dim W : Nat}

/-! ## §0.  A left-fold sequencer over an explicit `List (BaseCom dim)` (schedule-transparent). -/

/-- Sequence an explicit list of stages left-to-right (`Com.useq`-fold, `Com.cskip` seed).  The
    schedule is the LITERAL list — no opaque `stageAt`/`List.range` indirection. -/
noncomputable def seqOf (stages : List (BaseCom dim)) : BaseCom dim :=
  stages.foldl Com.useq Com.cskip

theorem seqOf_wellTyped_acc :
    ∀ (stages : List (BaseCom dim)) (acc : BaseCom dim), BaseComWellTyped acc →
      (∀ s ∈ stages, BaseComWellTyped s) → BaseComWellTyped (stages.foldl Com.useq acc)
  | [], acc, hacc, _ => by simpa using hacc
  | s :: rest, acc, hacc, h => by
      rw [List.foldl_cons]
      exact seqOf_wellTyped_acc rest (Com.useq acc s)
        ⟨hacc, h s (List.mem_cons_self ..)⟩ (fun s' hs' => h s' (List.mem_cons_of_mem s hs'))

/-- `seqOf` is well-typed from the per-stage well-typedness. -/
theorem seqOf_wellTyped (stages : List (BaseCom dim))
    (h : ∀ s ∈ stages, BaseComWellTyped s) : BaseComWellTyped (seqOf stages) :=
  seqOf_wellTyped_acc stages Com.cskip trivial h

/-! ## §1.  ANF coefficient WORD + `x_gates`/`cx_gates` well-typedness. -/

-- Word-level GF(2) XOR is commutative/associative — needed for the `Finset.fold Nat.xor`.
local instance : Std.Commutative (Nat.xor) := ⟨Nat.xor_comm⟩
local instance : Std.Associative (Nat.xor) := ⟨Nat.xor_assoc⟩

/-- The ANF/Reed-Muller coefficient WORD of the monomial with address-bit support `S ⊆ {0..5}`:
    word-level GF(2) XOR of the table entries `T (natAddr sub)` over all sub-supports `sub ⊆ S`.  Bit
    `j` is the ANF coefficient of monomial `S` at output bit `j`.  (For `S = ∅` this is `T 0`, the
    constant term.)  Indexing the monomial by its `Finset (Fin 6)` support (rather than a raw `Nat`
    mask) makes the ANF evaluation identity `anf_eval_decodeReg` directly applicable. -/
def coefficientWord (T : Nat → Nat) (S : Finset (Fin 6)) : Nat :=
  S.powerset.fold Nat.xor 0 (fun sub => T (natAddr sub))

/-- Well-typedness of the unconditional X-write layer. -/
theorem xGates_wt (targets : List Nat) (hdim : 0 < dim) (htar : ∀ t ∈ targets, t < dim) :
    Gate.WellTyped dim (x_gates_from_indices targets) := by
  induction targets with
  | nil => exact hdim
  | cons t rest ih =>
      exact ⟨ih (fun t' ht' => htar t' (List.mem_cons_of_mem t ht')), htar t (List.mem_cons_self ..)⟩

/-! ## §2.  The layout: address / output-word / product-scratch wire placement + disjointness. -/

/-- Wire layout for the w=6 split lookup on `dim` wires, `W` output bits: 6 address wires, `W`
    output wires, 8 product-scratch wires (4 low + 4 high multi-bit power products), 1 cross-write
    scratch.  All families range in `dim`, are internally injective, and are mutually disjoint. -/
structure SplitLookup6Layout (dim W : Nat) where
  addr : Fin 6 → Nat
  word : Fin W → Nat
  prod : Fin 8 → Nat
  scratch : Nat
  addr_lt : ∀ i, addr i < dim
  word_lt : ∀ i, word i < dim
  prod_lt : ∀ i, prod i < dim
  scratch_lt : scratch < dim
  addr_inj : Function.Injective addr
  prod_inj : Function.Injective prod
  word_inj : Function.Injective word
  addr_ne_prod : ∀ i j, addr i ≠ prod j
  addr_ne_word : ∀ i j, addr i ≠ word j
  addr_ne_scratch : ∀ i, addr i ≠ scratch
  prod_ne_word : ∀ i j, prod i ≠ word j
  prod_ne_scratch : ∀ i, prod i ≠ scratch
  word_ne_scratch : ∀ i, word i ≠ scratch

namespace SplitLookup6Layout

variable (L : SplitLookup6Layout dim W)

/-- Adapt `word : Fin W → Nat` to the `Nat → Nat` position interface `wordCnotsAt` expects. -/
def wordPos : Nat → Nat := fun j => if h : j < W then L.word ⟨j, h⟩ else 0

/-- The output-register CX/X target positions for monomial support `S`: the bits of the ANF
    coefficient word placed on the output wires. -/
def wordTargets (T : Nat → Nat) (S : Finset (Fin 6)) : List Nat :=
  wordCnotsAt L.wordPos W (coefficientWord T S)

theorem mem_wordTargets {T S x} (hx : x ∈ L.wordTargets T S) : ∃ i : Fin W, x = L.word i := by
  obtain ⟨j, hj, _, rfl⟩ := (mem_wordCnotsAt _ _ _ _).mp hx
  exact ⟨⟨j, hj⟩, by simp [wordPos, hj]⟩

theorem wordTargets_lt {T S x} (hx : x ∈ L.wordTargets T S) : x < dim := by
  obtain ⟨i, rfl⟩ := L.mem_wordTargets hx; exact L.word_lt i

theorem wordTargets_ne_scratch {T S x} (hx : x ∈ L.wordTargets T S) : x ≠ L.scratch := by
  obtain ⟨i, rfl⟩ := L.mem_wordTargets hx; exact L.word_ne_scratch i

theorem wordTargets_nodup {T S} : (L.wordTargets T S).Nodup :=
  wordCnotsAt_nodup L.wordPos W _ (fun j k hj hk hjk => by
    have : L.word ⟨j, hj⟩ = L.word ⟨k, hk⟩ := by
      simpa [wordPos, hj, hk] using hjk
    exact Fin.mk.inj_iff.mp (L.word_inj this))

/-! ## §3.  Power-product monomial tables (control wire × support `Finset (Fin 6)`), explicit lists. -/

/-- The 7 non-empty LOW-half monomials: `(control wire, support ⊆ {0,1,2})`.  Singletons live on the
    address wires; pairs/triple on the persistent product wires `prod 0..3`. -/
def lowMonos : List (Nat × Finset (Fin 6)) :=
  [(L.addr 0, {0}), (L.addr 1, {1}), (L.addr 2, {2}),
   (L.prod 0, {0, 1}), (L.prod 1, {0, 2}), (L.prod 2, {1, 2}), (L.prod 3, {0, 1, 2})]

/-- The 7 non-empty HIGH-half monomials: `(control wire, support ⊆ {3,4,5})`. -/
def highMonos : List (Nat × Finset (Fin 6)) :=
  [(L.addr 3, {3}), (L.addr 4, {4}), (L.addr 5, {5}),
   (L.prod 4, {3, 4}), (L.prod 5, {3, 5}), (L.prod 6, {4, 5}), (L.prod 7, {3, 4, 5})]

theorem lowMonos_ctrl_lt {p} (hp : p ∈ L.lowMonos) : p.1 < dim := by
  fin_cases hp <;> first | exact L.addr_lt _ | exact L.prod_lt _

theorem highMonos_ctrl_lt {p} (hp : p ∈ L.highMonos) : p.1 < dim := by
  fin_cases hp <;> first | exact L.addr_lt _ | exact L.prod_lt _

theorem lowMonos_ctrl_ne_scratch {p} (hp : p ∈ L.lowMonos) : p.1 ≠ L.scratch := by
  fin_cases hp <;> first | exact L.addr_ne_scratch _ | exact L.prod_ne_scratch _

theorem highMonos_ctrl_ne_scratch {p} (hp : p ∈ L.highMonos) : p.1 ≠ L.scratch := by
  fin_cases hp <;> first | exact L.addr_ne_scratch _ | exact L.prod_ne_scratch _

theorem lowMonos_ctrl_ne_word {p} (hp : p ∈ L.lowMonos) (k : Fin W) : p.1 ≠ L.word k := by
  fin_cases hp <;> first | exact L.addr_ne_word _ k | exact L.prod_ne_word _ k

theorem highMonos_ctrl_ne_word {p} (hp : p ∈ L.highMonos) (k : Fin W) : p.1 ≠ L.word k := by
  fin_cases hp <;> first | exact L.addr_ne_word _ k | exact L.prod_ne_word _ k

theorem low_ne_high_ctrl {p q} (hp : p ∈ L.lowMonos) (hq : q ∈ L.highMonos) : p.1 ≠ q.1 := by
  fin_cases hp <;> fin_cases hq <;>
    first
      | exact L.addr_ne_prod _ _
      | exact (L.addr_ne_prod _ _).symm
      | (intro h; exact absurd (L.addr_inj h) (by decide))
      | (intro h; exact absurd (L.prod_inj h) (by decide))

/-! ## §4.  The named circuit pieces. -/

/-- Persistent low-half products: `prod0=a0∧a1`, `prod1=a0∧a2`, `prod2=a1∧a2`, `prod3=prod0∧a2`. -/
noncomputable def computeLowStages : List (BaseCom dim) :=
  [Com.embedU (gidneyAND (L.addr 0) (L.addr 1) (L.prod 0)),
   Com.embedU (gidneyAND (L.addr 0) (L.addr 2) (L.prod 1)),
   Com.embedU (gidneyAND (L.addr 1) (L.addr 2) (L.prod 2)),
   Com.embedU (gidneyAND (L.prod 0) (L.addr 2) (L.prod 3))]

noncomputable def computeLowProducts : BaseCom dim := seqOf L.computeLowStages

/-- Persistent high-half products: `prod4=a3∧a4`, `prod5=a3∧a5`, `prod6=a4∧a5`, `prod7=prod4∧a5`. -/
noncomputable def computeHighStages : List (BaseCom dim) :=
  [Com.embedU (gidneyAND (L.addr 3) (L.addr 4) (L.prod 4)),
   Com.embedU (gidneyAND (L.addr 3) (L.addr 5) (L.prod 5)),
   Com.embedU (gidneyAND (L.addr 4) (L.addr 5) (L.prod 6)),
   Com.embedU (gidneyAND (L.prod 4) (L.addr 5) (L.prod 7))]

noncomputable def computeHighProducts : BaseCom dim := seqOf L.computeHighStages

/-- The constant (∅-monomial) term: unconditional X-write of the coefficient word `T[0]`. -/
noncomputable def constantWrite (T : Nat → Nat) : BaseCom dim :=
  Com.embedU (Gate.toUCom dim (x_gates_from_indices (L.wordTargets T ∅)))

/-- One-sided low writes: for each low monomial, CX-fanout its control wire into its coeff word. -/
noncomputable def lowOnlyStages (T : Nat → Nat) : List (BaseCom dim) :=
  L.lowMonos.map (fun m => Com.embedU (Gate.toUCom dim (cx_gates_from_indices m.1 (L.wordTargets T m.2))))

noncomputable def lowOnlyWrites (T : Nat → Nat) : BaseCom dim := seqOf (L.lowOnlyStages T)

noncomputable def highOnlyStages (T : Nat → Nat) : List (BaseCom dim) :=
  L.highMonos.map (fun m => Com.embedU (Gate.toUCom dim (cx_gates_from_indices m.1 (L.wordTargets T m.2))))

noncomputable def highOnlyWrites (T : Nat → Nat) : BaseCom dim := seqOf (L.highOnlyStages T)

/-- The 7×7 = 49 CROSS writes, as the LITERAL Cartesian product `lowMonos × highMonos`.  Each writes
    `(low product) ∧ (high product)` into the combined monomial's coeff word via `multiTargetANDWrite`
    (fresh scratch AND, fanout, measured uncompute).  Padded: a cross monomial with empty coeff word
    still executes the AND+uncompute (0 fanout) — the official cost table counts all 49. -/
noncomputable def crossStages (T : Nat → Nat) : List (BaseCom dim) :=
  L.lowMonos.flatMap (fun lm =>
    L.highMonos.map (fun hm =>
      multiTargetANDWrite dim lm.1 hm.1 L.scratch (L.wordTargets T (lm.2 ∪ hm.2))))

noncomputable def crossWritesPadded (T : Nat → Nat) : BaseCom dim := seqOf (L.crossStages T)

/-- The cross schedule has EXACTLY 49 stages — derived from the Cartesian product length. -/
theorem crossStages_length (T : Nat → Nat) : (L.crossStages T).length = 49 := by
  simp [crossStages, lowMonos, highMonos, List.length_flatMap, List.length_map]

/-- **SINGLE-LEAF cross-write channel** (one `multiTargetANDWrite` stage).  NOTE: this is a single
    stage, NOT the composed component — it is SUBSUMED by `crossWritesPadded_channel`
    (`SplitLookup6Semantics`), which composes ALL 49 cross writes.  Kept as a reusable building block.
    Each cross-write stage — the LITERAL `multiTargetANDWrite` at `(low control lm, high control hm,
    cross scratch)` that appears in `crossStages` — realises, on ANY off-diagonal `|f₁⟩⟨f₂|`, the
    coherent multi-target Toffoli channel: XOR `lm.control ∧ hm.control` into the coefficient-word
    targets `wordTargets T (lm.support ∪ hm.support)`, clear the scratch, preserve the rest.  All
    disjointness/range side-conditions are DISCHARGED from the layout.  Reuses `multiTargetANDWrite_channel`. -/
theorem crossWrite_channel (T : Nat → Nat) {lm hm : Nat × Finset (Fin 6)}
    (hlm : lm ∈ L.lowMonos) (hhm : hm ∈ L.highMonos) (f₁ f₂ : Nat → Bool)
    (h1 : f₁ L.scratch = false) (h2 : f₂ L.scratch = false) :
    c_eval (multiTargetANDWrite dim lm.1 hm.1 L.scratch (L.wordTargets T (lm.2 ∪ hm.2)))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (multiTargetResult lm.1 hm.1 L.scratch (L.wordTargets T (lm.2 ∪ hm.2)) f₁)
          * (f_to_vec dim (multiTargetResult lm.1 hm.1 L.scratch (L.wordTargets T (lm.2 ∪ hm.2)) f₂))ᴴ :=
  multiTargetANDWrite_channel lm.1 hm.1 L.scratch (L.wordTargets T (lm.2 ∪ hm.2))
    (L.lowMonos_ctrl_lt hlm) (L.highMonos_ctrl_lt hhm) L.scratch_lt
    (L.low_ne_high_ctrl hlm hhm) (L.lowMonos_ctrl_ne_scratch hlm) (L.highMonos_ctrl_ne_scratch hhm)
    (fun t ht => L.wordTargets_lt ht)
    (fun t ht => by obtain ⟨i, rfl⟩ := L.mem_wordTargets ht; exact (L.lowMonos_ctrl_ne_word hlm i).symm)
    (fun t ht => by obtain ⟨i, rfl⟩ := L.mem_wordTargets ht; exact (L.highMonos_ctrl_ne_word hhm i).symm)
    (fun t ht => L.wordTargets_ne_scratch ht) L.wordTargets_nodup
    f₁ f₂ h1 h2

/-- Reverse-order measured uncompute of the high products (prod7 first). -/
noncomputable def cleanupHighStages : List (BaseCom dim) :=
  [measANDUncompute dim (L.prod 4) (L.addr 5) (L.prod 7),
   measANDUncompute dim (L.addr 4) (L.addr 5) (L.prod 6),
   measANDUncompute dim (L.addr 3) (L.addr 5) (L.prod 5),
   measANDUncompute dim (L.addr 3) (L.addr 4) (L.prod 4)]

noncomputable def cleanupHighProducts : BaseCom dim := seqOf L.cleanupHighStages

/-- Reverse-order measured uncompute of the low products (prod3 first). -/
noncomputable def cleanupLowStages : List (BaseCom dim) :=
  [measANDUncompute dim (L.prod 0) (L.addr 2) (L.prod 3),
   measANDUncompute dim (L.addr 1) (L.addr 2) (L.prod 2),
   measANDUncompute dim (L.addr 0) (L.addr 2) (L.prod 1),
   measANDUncompute dim (L.addr 0) (L.addr 1) (L.prod 0)]

noncomputable def cleanupLowProducts : BaseCom dim := seqOf L.cleanupLowStages

/-! ## §5.  The full padded split lookup, as the `Com.useq` of the named pieces. -/

/-- **★ The real w=6 split power-product lookup circuit** (`BaseCom`, layout-parametric). -/
noncomputable def splitLookup6Padded (T : Nat → Nat) : BaseCom dim :=
  Com.useq (L.computeLowProducts)
    (Com.useq (L.computeHighProducts)
      (Com.useq (L.constantWrite T)
        (Com.useq (L.lowOnlyWrites T)
          (Com.useq (L.highOnlyWrites T)
            (Com.useq (L.crossWritesPadded T)
              (Com.useq (L.cleanupHighProducts) (L.cleanupLowProducts)))))))

end SplitLookup6Layout

/-! ## §6.  Well-typedness of every piece and of the whole object. -/

namespace SplitLookup6Layout

variable (L : SplitLookup6Layout dim W)

/-- A uniform closer for the address/product range and disjointness side-goals. -/
macro "wire_disjoint" L: term : tactic =>
  `(tactic| first
      | exact $L:term |>.addr_lt _
      | exact $L:term |>.prod_lt _
      | exact $L:term |>.addr_ne_prod _ _
      | exact ($L:term |>.addr_ne_prod _ _).symm
      | exact fun h => absurd ($L:term |>.prod_inj h) (by decide)
      | exact fun h => absurd ($L:term |>.addr_inj h) (by decide))

theorem computeLowProducts_wt (hdim : 0 < dim) : BaseComWellTyped L.computeLowProducts := by
  refine seqOf_wellTyped _ ?_
  intro s hs
  fin_cases hs <;> refine gidneyAND_wellTyped _ _ _ ?_ ?_ ?_ ?_ ?_ <;> wire_disjoint L

theorem computeHighProducts_wt (hdim : 0 < dim) : BaseComWellTyped L.computeHighProducts := by
  refine seqOf_wellTyped _ ?_
  intro s hs
  fin_cases hs <;> refine gidneyAND_wellTyped _ _ _ ?_ ?_ ?_ ?_ ?_ <;> wire_disjoint L

theorem constantWrite_wt (hdim : 0 < dim) (T : Nat → Nat) : BaseComWellTyped (L.constantWrite T) :=
  Gate.WellTyped_toUCom dim _ (xGates_wt (L.wordTargets T ∅) hdim (fun t ht => L.wordTargets_lt ht))

theorem lowOnlyWrites_wt (hdim : 0 < dim) (T : Nat → Nat) : BaseComWellTyped (L.lowOnlyWrites T) := by
  refine seqOf_wellTyped _ ?_
  intro s hs
  simp only [lowOnlyStages, List.mem_map] at hs
  obtain ⟨m, hm, rfl⟩ := hs
  exact Gate.WellTyped_toUCom dim _
    (cxGates_wt m.1 (L.wordTargets T m.2) hdim (L.lowMonos_ctrl_lt hm)
      (fun t ht => L.wordTargets_lt ht)
      (fun t ht => by
        obtain ⟨i, rfl⟩ := L.mem_wordTargets ht
        exact fun h => (L.lowMonos_ctrl_ne_word hm i) h.symm))

theorem highOnlyWrites_wt (hdim : 0 < dim) (T : Nat → Nat) : BaseComWellTyped (L.highOnlyWrites T) := by
  refine seqOf_wellTyped _ ?_
  intro s hs
  simp only [highOnlyStages, List.mem_map] at hs
  obtain ⟨m, hm, rfl⟩ := hs
  exact Gate.WellTyped_toUCom dim _
    (cxGates_wt m.1 (L.wordTargets T m.2) hdim (L.highMonos_ctrl_lt hm)
      (fun t ht => L.wordTargets_lt ht)
      (fun t ht => by
        obtain ⟨i, rfl⟩ := L.mem_wordTargets ht
        exact fun h => (L.highMonos_ctrl_ne_word hm i) h.symm))

theorem crossWritesPadded_wt (hdim : 0 < dim) (T : Nat → Nat) : BaseComWellTyped (L.crossWritesPadded T) := by
  refine seqOf_wellTyped _ ?_
  intro s hs
  simp only [crossStages, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨lm, hlm, hm, hhm, rfl⟩ := hs
  exact multiTargetANDWrite_wellTyped lm.1 hm.1 L.scratch (L.wordTargets T (lm.2 ∪ hm.2))
    (L.lowMonos_ctrl_lt hlm) (L.highMonos_ctrl_lt hhm) L.scratch_lt
    (L.low_ne_high_ctrl hlm hhm)
    (L.lowMonos_ctrl_ne_scratch hlm) (L.highMonos_ctrl_ne_scratch hhm)
    (fun t ht => L.wordTargets_lt ht) (fun t ht => L.wordTargets_ne_scratch ht)

theorem cleanupHighProducts_wt (hdim : 0 < dim) : BaseComWellTyped L.cleanupHighProducts := by
  refine seqOf_wellTyped _ ?_
  intro s hs
  fin_cases hs <;> refine baseComWellTyped_measANDUncompute dim _ _ _ ?_ ?_ ?_ ?_ <;> wire_disjoint L

theorem cleanupLowProducts_wt (hdim : 0 < dim) : BaseComWellTyped L.cleanupLowProducts := by
  refine seqOf_wellTyped _ ?_
  intro s hs
  fin_cases hs <;> refine baseComWellTyped_measANDUncompute dim _ _ _ ?_ ?_ ?_ ?_ <;> wire_disjoint L

/-- **★ (STOP #3) Well-typedness of the entire padded split lookup** from the layout hypotheses. -/
theorem splitLookup6Padded_wellTyped (hdim : 0 < dim) (T : Nat → Nat) :
    BaseComWellTyped (L.splitLookup6Padded T) :=
  ⟨L.computeLowProducts_wt hdim,
   L.computeHighProducts_wt hdim,
   L.constantWrite_wt hdim T,
   L.lowOnlyWrites_wt hdim T,
   L.highOnlyWrites_wt hdim T,
   L.crossWritesPadded_wt hdim T,
   L.cleanupHighProducts_wt hdim,
   L.cleanupLowProducts_wt hdim⟩

end SplitLookup6Layout

/-! ## §7.  A concrete satisfiable layout witness (non-vacuity of the structure). -/

/-- Offset layout on `dim = 15 + W` wires: addr `0..5`, word `6..6+W-1`, prod `6+W..13+W`,
    scratch `14+W`.  All families disjoint by construction. -/
def witnessLayout (W : Nat) : SplitLookup6Layout (15 + W) W where
  addr i := i
  word i := 6 + i
  prod i := 6 + W + i
  scratch := 14 + W
  addr_lt i := by omega
  word_lt i := by have := i.isLt; omega
  prod_lt i := by have := i.isLt; omega
  scratch_lt := by omega
  addr_inj := by intro i j h; exact Fin.ext (by simpa using h)
  prod_inj := by intro i j h; exact Fin.ext (by simpa using h)
  word_inj := by intro i j h; exact Fin.ext (by simpa using h)
  addr_ne_prod i j := by have := i.isLt; omega
  addr_ne_word i j := by have := i.isLt; omega
  addr_ne_scratch i := by have := i.isLt; omega
  prod_ne_word i j := by have := i.isLt; have := j.isLt; omega
  prod_ne_scratch i := by have := i.isLt; omega
  word_ne_scratch i := by have := i.isLt; omega

/-- **★ Non-vacuity: the whole padded split lookup is well-typed at the concrete witness layout.** -/
theorem splitLookup6Padded_wellTyped_witness (W : Nat) (T : Nat → Nat) :
    BaseComWellTyped ((witnessLayout W).splitLookup6Padded T) :=
  (witnessLayout W).splitLookup6Padded_wellTyped (by omega) T

end FormalRV.Arithmetic.PowerProductLookup

/-!
  ## ANTI-CHEAT GATE — the definitional capstones are axiom-clean (⊆ {propext, Classical.choice, Quot.sound}).
-/
#verify_clean FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Layout.crossStages_length
#verify_clean FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Layout.crossWrite_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Layout.splitLookup6Padded_wellTyped
#verify_clean FormalRV.Arithmetic.PowerProductLookup.splitLookup6Padded_wellTyped_witness
