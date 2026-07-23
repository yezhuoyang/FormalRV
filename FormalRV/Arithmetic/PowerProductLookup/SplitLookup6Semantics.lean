/-
  FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Semantics
  ==============================================================================
  SEMANTIC correctness of the real `splitLookup6Padded` object (density-channel level).  Built on the
  extracted `multiTargetANDWrite_channel` and the ANF machinery.  Everything here is a theorem about
  `c_eval` of a NAMED, COMPOSED component (not a single leaf stage).

  Contents:
    • §1  KEYSTONE fold-channel lemma `c_eval_seqOf_map_channel`: the channel of a `seqOf` over a
          mapped index list factors as the `foldl` of the per-stage classical actions (under a
          preserved invariant).  This is what composes MANY stages.
    • §2  BRIDGE B — `coefficientWord_testBit`: bit `j` of the (Finset-indexed) coefficient word is the
          ANF powerset XOR-fold `⊕_{sub ⊆ S} (T (natAddr sub)).testBit j`.  (Consumed by
          `anf_eval_decodeReg` for the full-object channel.)
    • §3  BRIDGE A — `addrPos` adapter: `decodeReg L.addrPos 6 f` is the address the six layout wires
          represent.
    • §4  Per-stage channel helpers (gidneyAND / X-write / CX-fanout on outer products).
    • §5  `crossWritesPadded_channel` — the composed channel of ALL 49 cross writes, + the shared
          scratch is clean afterwards.
    • §6  `constantWrite_channel`, `lowOnlyWrites_channel`, `highOnlyWrites_channel` — composed
          channels of the constant and one-sided write components.

  No `sorry`/`admit`/`native_decide`/new axiom.  `#verify_clean`-gated.  Arithmetic module — imports
  NO Audit module.
-/
import FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Def
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.PowerProductLookup

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Resource
open FormalRV.Shor.MeasuredANDUncompute FormalRV.Shor.MeasuredStageCoherence
open FormalRV.BQAlgo FormalRV.Shor.WindowedCircuit FormalRV.Arithmetic Matrix
open SplitLookup6Layout

-- word-level / bit-level GF(2) XOR is commutative & associative (needed for the folds).
local instance : Std.Commutative (Nat.xor) := ⟨Nat.xor_comm⟩
local instance : Std.Associative (Nat.xor) := ⟨Nat.xor_assoc⟩
local instance : Std.Commutative (xor : Bool → Bool → Bool) := ⟨Bool.xor_comm⟩
local instance : Std.Associative (xor : Bool → Bool → Bool) := ⟨Bool.xor_assoc⟩
-- Boolean AND is commutative & associative (needed for the monomial-value fold).
local instance : Std.Commutative (· && ·) := ⟨Bool.and_comm⟩
local instance : Std.Associative (· && ·) := ⟨Bool.and_assoc⟩

/-! ## §1.  Keystone: the channel of a `seqOf` over a mapped list = `foldl` of the stage actions. -/

/-- Generalised (accumulator) form: composing the stages left-to-right over an already-run `acc`. -/
theorem c_eval_seqOf_map_acc {dim : Nat} {α : Type*} (mk : α → BaseCom dim)
    (φ : α → (Nat → Bool) → (Nat → Bool)) (P : (Nat → Bool) → Prop) (f₁ f₂ : Nat → Bool) :
    ∀ (items : List α) (acc : BaseCom dim) (g₁ g₂ : Nat → Bool),
      c_eval acc (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ →
      P g₁ → P g₂ →
      (∀ a ∈ items, ∀ h₁ h₂ : Nat → Bool, P h₁ → P h₂ →
        c_eval (mk a) (f_to_vec dim h₁ * (f_to_vec dim h₂)ᴴ)
          = f_to_vec dim (φ a h₁) * (f_to_vec dim (φ a h₂))ᴴ) →
      (∀ a ∈ items, ∀ h : Nat → Bool, P h → P (φ a h)) →
      c_eval ((items.map mk).foldl Com.useq acc) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (items.foldl (fun f a => φ a f) g₁)
            * (f_to_vec dim (items.foldl (fun f a => φ a f) g₂))ᴴ := by
  intro items
  induction items with
  | nil => intro acc g₁ g₂ hacc _ _ _ _; simpa using hacc
  | cons a rest ih =>
      intro acc g₁ g₂ hacc hPg1 hPg2 hstage hpres
      simp only [List.map_cons, List.foldl_cons]
      refine ih (Com.useq acc (mk a)) (φ a g₁) (φ a g₂) ?_
        (hpres a (List.mem_cons_self ..) g₁ hPg1) (hpres a (List.mem_cons_self ..) g₂ hPg2)
        (fun a' ha' => hstage a' (List.mem_cons_of_mem a ha'))
        (fun a' ha' => hpres a' (List.mem_cons_of_mem a ha'))
      rw [c_eval_useq, hacc, hstage a (List.mem_cons_self ..) g₁ g₂ hPg1 hPg2]

/-- **★ KEYSTONE.**  `c_eval (seqOf (items.map mk)) |f₁⟩⟨f₂| = |foldl φ f₁⟩⟨foldl φ f₂|` when each stage
    `mk a` realises the classical action `φ a` on outer products of `P`-states, and `φ a` preserves `P`. -/
theorem c_eval_seqOf_map_channel {dim : Nat} {α : Type*} (items : List α) (mk : α → BaseCom dim)
    (φ : α → (Nat → Bool) → (Nat → Bool)) (P : (Nat → Bool) → Prop)
    (hstage : ∀ a ∈ items, ∀ g₁ g₂ : Nat → Bool, P g₁ → P g₂ →
        c_eval (mk a) (f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ)
          = f_to_vec dim (φ a g₁) * (f_to_vec dim (φ a g₂))ᴴ)
    (hpres : ∀ a ∈ items, ∀ g : Nat → Bool, P g → P (φ a g))
    (f₁ f₂ : Nat → Bool) (h1 : P f₁) (h2 : P f₂) :
    c_eval (seqOf (items.map mk)) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (items.foldl (fun f a => φ a f) f₁)
          * (f_to_vec dim (items.foldl (fun f a => φ a f) f₂))ᴴ := by
  have := c_eval_seqOf_map_acc mk φ P f₁ f₂ items Com.cskip f₁ f₂ (by rw [c_eval_skip]) h1 h2 hstage hpres
  simpa [seqOf] using this

/-! ## §2.  BRIDGE B — the coefficient word's bit `j` IS the ANF powerset XOR-fold. -/

/-- `Nat.testBit` distributes over `Finset.fold Nat.xor`. -/
theorem testBit_fold_xor {α : Type*} [DecidableEq α] (s : Finset α) (g : α → Nat) (j : Nat) :
    (s.fold Nat.xor 0 g).testBit j = s.fold xor false (fun a => (g a).testBit j) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
      rw [Finset.fold_insert hx, Finset.fold_insert hx, ← ih]; exact Nat.testBit_xor _ _ _

/-- **★ BRIDGE B.**  Bit `j` of the coefficient word of monomial `S` is the ANF coefficient at output
    bit `j`: the GF(2) XOR-fold of `(T (natAddr sub)).testBit j` over all sub-supports `sub ⊆ S`. -/
theorem coefficientWord_testBit (T : Nat → Nat) (S : Finset (Fin 6)) (j : Nat) :
    (coefficientWord T S).testBit j
      = S.powerset.fold xor false (fun sub => (T (natAddr sub)).testBit j) := by
  rw [coefficientWord, testBit_fold_xor]

/-! ## §3.  BRIDGE A — the address-wire adapter for `decodeReg`. -/

/-- Adapt `addr : Fin 6 → Nat` to the `Nat → Nat` position interface `decodeReg` expects. -/
def SplitLookup6Layout.addrPos {dim W} (L : SplitLookup6Layout dim W) : Nat → Nat :=
  fun i => if h : i < 6 then L.addr ⟨i, h⟩ else 0

theorem SplitLookup6Layout.addrPos_eq {dim W} (L : SplitLookup6Layout dim W) (i : Fin 6) :
    L.addrPos i = L.addr i := by simp [addrPos, i.isLt]

theorem SplitLookup6Layout.addrPos_lt {dim W} (L : SplitLookup6Layout dim W) {i : Nat} (hi : i < 6) :
    L.addrPos i < dim := by rw [addrPos, dif_pos hi]; exact L.addr_lt _

/-! ## §4.  Per-stage channel helpers (on off-diagonal outer products). -/

/-- One `gidneyAND` stage: on clean target `c`, `|g₁⟩⟨g₂|` ↦ `|update g₁ c (g₁a∧g₁b)⟩⟨…⟩`. -/
theorem gidneyAND_stage_channel {dim} (a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hac : a ≠ c) (hbc : b ≠ c) (g₁ g₂ : Nat → Bool) (h1 : g₁ c = false) (h2 : g₂ c = false) :
    c_eval (Com.embedU (gidneyAND a b c)) (f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ)
      = f_to_vec dim (update g₁ c (g₁ a && g₁ b)) * (f_to_vec dim (update g₂ c (g₂ a && g₂ b)))ᴴ := by
  rw [c_eval_embedU, conj_outer_product₂ (uc_eval (gidneyAND a b c)) (f_to_vec dim g₁) (f_to_vec dim g₂),
      gidneyAND_correct a b c ha hb hc hac hbc g₁ h1, gidneyAND_correct a b c ha hb hc hac hbc g₂ h2]

/-- One unconditional X-write layer on an outer product. -/
theorem xWrite_stage_channel {dim} (hdim : 0 < dim) (targets : List Nat)
    (htar : ∀ t ∈ targets, t < dim) (g₁ g₂ : Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim (x_gates_from_indices targets)))
        (f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ)
      = f_to_vec dim (Lookup.x_flip_post_state targets g₁)
          * (f_to_vec dim (Lookup.x_flip_post_state targets g₂))ᴴ := by
  rw [embedU_toUCom_outer dim _ (xGates_wt targets hdim htar) g₁ g₂,
      applyNat_x_gates_from_indices, applyNat_x_gates_from_indices]

/-- One CX-fanout layer on an outer product. -/
theorem cxFanout_stage_channel {dim} (hdim : 0 < dim) (c : Nat) (targets : List Nat)
    (hc : c < dim) (htar : ∀ t ∈ targets, t < dim) (htc : ∀ t ∈ targets, t ≠ c)
    (g₁ g₂ : Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim (cx_gates_from_indices c targets)))
        (f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ)
      = f_to_vec dim (Lookup.cnot_layer_post_state c targets g₁)
          * (f_to_vec dim (Lookup.cnot_layer_post_state c targets g₂))ᴴ := by
  rw [embedU_toUCom_outer dim _ (cxGates_wt c targets hdim hc htar htc) g₁ g₂,
      applyNat_cx_gates_from_indices, applyNat_cx_gates_from_indices]

/-! ## §5.  The composed channel of ALL 49 cross writes (+ shared scratch clean afterwards). -/

variable {dim W : Nat} (L : SplitLookup6Layout dim W)

/-- The 49-element Cartesian index list, and `crossStages` as a plain `.map` (so the keystone applies). -/
def crossIdx : List ((Nat × Finset (Fin 6)) × (Nat × Finset (Fin 6))) :=
  L.lowMonos.flatMap (fun lm => L.highMonos.map (fun hm => (lm, hm)))

noncomputable def crossMk (T : Nat → Nat) (p : (Nat × Finset (Fin 6)) × (Nat × Finset (Fin 6))) :
    BaseCom dim :=
  multiTargetANDWrite dim p.1.1 p.2.1 L.scratch (L.wordTargets T (p.1.2 ∪ p.2.2))

/-- The classical action of one cross stage. -/
def crossPhi (T : Nat → Nat) (p : (Nat × Finset (Fin 6)) × (Nat × Finset (Fin 6))) (f : Nat → Bool) :
    Nat → Bool :=
  multiTargetResult p.1.1 p.2.1 L.scratch (L.wordTargets T (p.1.2 ∪ p.2.2)) f

theorem crossStages_eq_map (T : Nat → Nat) : L.crossStages T = (crossIdx L).map (crossMk L T) := by
  simp only [SplitLookup6Layout.crossStages, crossIdx, List.map_flatMap, List.map_map]; rfl

theorem crossIdx_mem {p} (hp : p ∈ crossIdx L) : p.1 ∈ L.lowMonos ∧ p.2 ∈ L.highMonos := by
  simp only [crossIdx, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨lm, hlm, hm, hhm, rfl⟩ := hp; exact ⟨hlm, hhm⟩

/-- **★ (composed) CROSS-WRITE CHANNEL.**  `c_eval (L.crossWritesPadded T)` on any off-diagonal
    `|f₁⟩⟨f₂|` with a clean scratch equals the outer product of the `foldl` over ALL 49 cross-stage
    actions — every Cartesian `(low, high)` monomial pair is composed, not a single leaf. -/
theorem crossWritesPadded_channel (T : Nat → Nat) (f₁ f₂ : Nat → Bool)
    (h1 : f₁ L.scratch = false) (h2 : f₂ L.scratch = false) :
    c_eval (L.crossWritesPadded T) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim ((crossIdx L).foldl (fun f p => crossPhi L T p f) f₁)
          * (f_to_vec dim ((crossIdx L).foldl (fun f p => crossPhi L T p f) f₂))ᴴ := by
  rw [SplitLookup6Layout.crossWritesPadded, crossStages_eq_map]
  refine c_eval_seqOf_map_channel (crossIdx L) (crossMk L T) (crossPhi L T)
    (fun g => g L.scratch = false) ?_ ?_ f₁ f₂ h1 h2
  · intro p hp g₁ g₂ hg1 hg2
    exact multiTargetANDWrite_channel p.1.1 p.2.1 L.scratch (L.wordTargets T (p.1.2 ∪ p.2.2))
      (L.lowMonos_ctrl_lt (crossIdx_mem L hp).1) (L.highMonos_ctrl_lt (crossIdx_mem L hp).2)
      L.scratch_lt (L.low_ne_high_ctrl (crossIdx_mem L hp).1 (crossIdx_mem L hp).2)
      (L.lowMonos_ctrl_ne_scratch (crossIdx_mem L hp).1)
      (L.highMonos_ctrl_ne_scratch (crossIdx_mem L hp).2)
      (fun t ht => L.wordTargets_lt ht)
      (fun t ht => by obtain ⟨i, rfl⟩ := L.mem_wordTargets ht
                      exact (L.lowMonos_ctrl_ne_word (crossIdx_mem L hp).1 i).symm)
      (fun t ht => by obtain ⟨i, rfl⟩ := L.mem_wordTargets ht
                      exact (L.highMonos_ctrl_ne_word (crossIdx_mem L hp).2 i).symm)
      (fun t ht => L.wordTargets_ne_scratch ht) L.wordTargets_nodup g₁ g₂ hg1 hg2
  · intro p _ g _; simp [crossPhi, multiTargetResult]

/-- **★ The shared cross scratch is CLEAN (false) after the whole 49-stage component.** -/
theorem crossFold_scratch_clean (T : Nat → Nat) (f : Nat → Bool) (hf : f L.scratch = false) :
    (crossIdx L).foldl (fun f p => crossPhi L T p f) f L.scratch = false := by
  induction crossIdx L generalizing f with
  | nil => simpa using hf
  | cons p rest ih => exact ih (crossPhi L T p f) (by simp [crossPhi, multiTargetResult])

/-- **★ (circuit-facing, same-object) CROSS-WRITE CHANNEL + CLEANUP LEDGER.**  Bundles the literal
    `c_eval (L.crossWritesPadded T)` channel with the fact that the shared scratch is CLEAN on both
    output branches — one theorem mentioning the real circuit AND its cleanup guarantee. -/
theorem crossWritesPadded_channel_cleanup (T : Nat → Nat) (f₁ f₂ : Nat → Bool)
    (h1 : f₁ L.scratch = false) (h2 : f₂ L.scratch = false) :
    c_eval (L.crossWritesPadded T) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim ((crossIdx L).foldl (fun f p => crossPhi L T p f) f₁)
            * (f_to_vec dim ((crossIdx L).foldl (fun f p => crossPhi L T p f) f₂))ᴴ
    ∧ (crossIdx L).foldl (fun f p => crossPhi L T p f) f₁ L.scratch = false
    ∧ (crossIdx L).foldl (fun f p => crossPhi L T p f) f₂ L.scratch = false :=
  ⟨crossWritesPadded_channel L T f₁ f₂ h1 h2,
   crossFold_scratch_clean L T f₁ h1, crossFold_scratch_clean L T f₂ h2⟩

/-! ## §6.  The constant + one-sided write components. -/

/-- **★ CONSTANT (∅-monomial) WRITE CHANNEL.**  Unconditionally XOR the coefficient word `T[0]`. -/
theorem constantWrite_channel (hdim : 0 < dim) (T : Nat → Nat) (f₁ f₂ : Nat → Bool) :
    c_eval (L.constantWrite T) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (Lookup.x_flip_post_state (L.wordTargets T ∅) f₁)
          * (f_to_vec dim (Lookup.x_flip_post_state (L.wordTargets T ∅) f₂))ᴴ := by
  rw [SplitLookup6Layout.constantWrite]
  exact xWrite_stage_channel hdim (L.wordTargets T ∅) (fun t ht => L.wordTargets_lt ht) f₁ f₂

/-- The classical action of one one-sided (CX-fanout) write. -/
def oneSidedPhi (T : Nat → Nat) (m : Nat × Finset (Fin 6)) (f : Nat → Bool) : Nat → Bool :=
  Lookup.cnot_layer_post_state m.1 (L.wordTargets T m.2) f

/-- **★ (composed) LOW ONE-SIDED WRITE CHANNEL** — all 7 low one-sided CX fanouts composed. -/
theorem lowOnlyWrites_channel (hdim : 0 < dim) (T : Nat → Nat) (f₁ f₂ : Nat → Bool) :
    c_eval (L.lowOnlyWrites T) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (L.lowMonos.foldl (fun f m => oneSidedPhi L T m f) f₁)
          * (f_to_vec dim (L.lowMonos.foldl (fun f m => oneSidedPhi L T m f) f₂))ᴴ := by
  rw [SplitLookup6Layout.lowOnlyWrites, SplitLookup6Layout.lowOnlyStages]
  refine c_eval_seqOf_map_channel L.lowMonos _ (oneSidedPhi L T) (fun _ => True) ?_ (fun _ _ _ _ => trivial)
    f₁ f₂ trivial trivial
  intro m hm g₁ g₂ _ _
  exact cxFanout_stage_channel hdim m.1 (L.wordTargets T m.2) (L.lowMonos_ctrl_lt hm)
    (fun t ht => L.wordTargets_lt ht)
    (fun t ht => by obtain ⟨i, rfl⟩ := L.mem_wordTargets ht; exact (L.lowMonos_ctrl_ne_word hm i).symm)
    g₁ g₂

/-- **★ (composed) HIGH ONE-SIDED WRITE CHANNEL** — all 7 high one-sided CX fanouts composed. -/
theorem highOnlyWrites_channel (hdim : 0 < dim) (T : Nat → Nat) (f₁ f₂ : Nat → Bool) :
    c_eval (L.highOnlyWrites T) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (L.highMonos.foldl (fun f m => oneSidedPhi L T m f) f₁)
          * (f_to_vec dim (L.highMonos.foldl (fun f m => oneSidedPhi L T m f) f₂))ᴴ := by
  rw [SplitLookup6Layout.highOnlyWrites, SplitLookup6Layout.highOnlyStages]
  refine c_eval_seqOf_map_channel L.highMonos _ (oneSidedPhi L T) (fun _ => True) ?_ (fun _ _ _ _ => trivial)
    f₁ f₂ trivial trivial
  intro m hm g₁ g₂ _ _
  exact cxFanout_stage_channel hdim m.1 (L.wordTargets T m.2) (L.highMonos_ctrl_lt hm)
    (fun t ht => L.wordTargets_lt ht)
    (fun t ht => by obtain ⟨i, rfl⟩ := L.mem_wordTargets ht; exact (L.highMonos_ctrl_ne_word hm i).symm)
    g₁ g₂

/-! ## §7.  The persistent power-product channels (4-stage `gidneyAND` chains) + product values. -/

/-- `L.prod` is injective, packaged for the product-scratch disjointness `decide`s. -/
theorem prodNeProd {i j : Fin 8} (h : i ≠ j) : L.prod i ≠ L.prod j := fun he => h (L.prod_inj he)

/-- The net classical action of `computeLowProducts`: four sequential product writes. -/
noncomputable def lowProdAction (f : Nat → Bool) : Nat → Bool :=
  let f1 := update f (L.prod 0) (f (L.addr 0) && f (L.addr 1))
  let f2 := update f1 (L.prod 1) (f1 (L.addr 0) && f1 (L.addr 2))
  let f3 := update f2 (L.prod 2) (f2 (L.addr 1) && f2 (L.addr 2))
  update f3 (L.prod 3) (f3 (L.prod 0) && f3 (L.addr 2))

/-- The net classical action of `computeHighProducts`. -/
noncomputable def highProdAction (f : Nat → Bool) : Nat → Bool :=
  let f1 := update f (L.prod 4) (f (L.addr 3) && f (L.addr 4))
  let f2 := update f1 (L.prod 5) (f1 (L.addr 3) && f1 (L.addr 5))
  let f3 := update f2 (L.prod 6) (f2 (L.addr 4) && f2 (L.addr 5))
  update f3 (L.prod 7) (f3 (L.prod 4) && f3 (L.addr 5))

/-- **★ (composed) LOW PRODUCT CHANNEL** — all 4 low `gidneyAND` stages composed (stage 4 uses the
    `prod 0` computed by stage 1). -/
theorem computeLowProducts_channel (f₁ f₂ : Nat → Bool)
    (hp0₁ : f₁ (L.prod 0) = false) (hp1₁ : f₁ (L.prod 1) = false)
    (hp2₁ : f₁ (L.prod 2) = false) (hp3₁ : f₁ (L.prod 3) = false)
    (hp0₂ : f₂ (L.prod 0) = false) (hp1₂ : f₂ (L.prod 1) = false)
    (hp2₂ : f₂ (L.prod 2) = false) (hp3₂ : f₂ (L.prod 3) = false) :
    c_eval (L.computeLowProducts) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (lowProdAction L f₁) * (f_to_vec dim (lowProdAction L f₂))ᴴ := by
  simp only [SplitLookup6Layout.computeLowProducts, seqOf, SplitLookup6Layout.computeLowStages,
    List.foldl_cons, List.foldl_nil]
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_skip,
      gidneyAND_stage_channel (L.addr 0) (L.addr 1) (L.prod 0) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (L.addr_ne_prod _ _) (L.addr_ne_prod _ _) f₁ f₂ hp0₁ hp0₂,
      gidneyAND_stage_channel (L.addr 0) (L.addr 2) (L.prod 1) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (L.addr_ne_prod _ _) (L.addr_ne_prod _ _) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide))]; exact hp1₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide))]; exact hp1₂),
      gidneyAND_stage_channel (L.addr 1) (L.addr 2) (L.prod 2) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (L.addr_ne_prod _ _) (L.addr_ne_prod _ _) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 1)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 0))]; exact hp2₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 1)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 0))]; exact hp2₂),
      gidneyAND_stage_channel (L.prod 0) (L.addr 2) (L.prod 3) (L.prod_lt _) (L.addr_lt _) (L.prod_lt _)
        (prodNeProd L (by decide)) (L.addr_ne_prod _ _) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 2)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 1)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 0))]; exact hp3₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 2)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 1)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 0))]; exact hp3₂)]
  rfl

/-- **★ (composed) HIGH PRODUCT CHANNEL** — all 4 high `gidneyAND` stages composed. -/
theorem computeHighProducts_channel (f₁ f₂ : Nat → Bool)
    (hp4₁ : f₁ (L.prod 4) = false) (hp5₁ : f₁ (L.prod 5) = false)
    (hp6₁ : f₁ (L.prod 6) = false) (hp7₁ : f₁ (L.prod 7) = false)
    (hp4₂ : f₂ (L.prod 4) = false) (hp5₂ : f₂ (L.prod 5) = false)
    (hp6₂ : f₂ (L.prod 6) = false) (hp7₂ : f₂ (L.prod 7) = false) :
    c_eval (L.computeHighProducts) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (highProdAction L f₁) * (f_to_vec dim (highProdAction L f₂))ᴴ := by
  simp only [SplitLookup6Layout.computeHighProducts, seqOf, SplitLookup6Layout.computeHighStages,
    List.foldl_cons, List.foldl_nil]
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_skip,
      gidneyAND_stage_channel (L.addr 3) (L.addr 4) (L.prod 4) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (L.addr_ne_prod _ _) (L.addr_ne_prod _ _) f₁ f₂ hp4₁ hp4₂,
      gidneyAND_stage_channel (L.addr 3) (L.addr 5) (L.prod 5) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (L.addr_ne_prod _ _) (L.addr_ne_prod _ _) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide))]; exact hp5₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide))]; exact hp5₂),
      gidneyAND_stage_channel (L.addr 4) (L.addr 5) (L.prod 6) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (L.addr_ne_prod _ _) (L.addr_ne_prod _ _) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 5)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 4))]; exact hp6₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 5)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 4))]; exact hp6₂),
      gidneyAND_stage_channel (L.prod 4) (L.addr 5) (L.prod 7) (L.prod_lt _) (L.addr_lt _) (L.prod_lt _)
        (prodNeProd L (by decide)) (L.addr_ne_prod _ _) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 6)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 5)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 4))]; exact hp7₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 6)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 5)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 4))]; exact hp7₂)]
  rfl

/-! ## §8.  BRIDGE C — product control VALUES (= their monomial conjunction) + preservation. -/

/-- The Boolean value of monomial support `S`: the conjunction of its address wires. -/
def monoVal (S : Finset (Fin 6)) (f : Nat → Bool) : Bool :=
  S.fold (· && ·) true (fun i => f (L.addr i))

/-- `lowProdAction` preserves every wire off `prod 0..3`. -/
theorem lowProdAction_frame (f : Nat → Bool) (x : Nat)
    (h0 : x ≠ L.prod 0) (h1 : x ≠ L.prod 1) (h2 : x ≠ L.prod 2) (h3 : x ≠ L.prod 3) :
    lowProdAction L f x = f x := by
  simp only [lowProdAction]
  rw [update_neq _ _ _ _ h3, update_neq _ _ _ _ h2, update_neq _ _ _ _ h1, update_neq _ _ _ _ h0]

theorem highProdAction_frame (f : Nat → Bool) (x : Nat)
    (h4 : x ≠ L.prod 4) (h5 : x ≠ L.prod 5) (h6 : x ≠ L.prod 6) (h7 : x ≠ L.prod 7) :
    highProdAction L f x = f x := by
  simp only [highProdAction]
  rw [update_neq _ _ _ _ h7, update_neq _ _ _ _ h6, update_neq _ _ _ _ h5, update_neq _ _ _ _ h4]

theorem lowProdAction_p0 (f) : lowProdAction L f (L.prod 0) = (f (L.addr 0) && f (L.addr 1)) := by
  simp only [lowProdAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 3)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 2)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 1)), update_eq]

theorem lowProdAction_p1 (f) : lowProdAction L f (L.prod 1) = (f (L.addr 0) && f (L.addr 2)) := by
  simp only [lowProdAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (1:Fin 8) ≠ 3)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (1:Fin 8) ≠ 2)), update_eq,
      update_neq _ _ _ _ (L.addr_ne_prod 0 0), update_neq _ _ _ _ (L.addr_ne_prod 2 0)]

theorem lowProdAction_p2 (f) : lowProdAction L f (L.prod 2) = (f (L.addr 1) && f (L.addr 2)) := by
  simp only [lowProdAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 3)), update_eq,
      update_neq _ _ _ _ (L.addr_ne_prod 1 1), update_neq _ _ _ _ (L.addr_ne_prod 1 0),
      update_neq _ _ _ _ (L.addr_ne_prod 2 1), update_neq _ _ _ _ (L.addr_ne_prod 2 0)]

theorem lowProdAction_p3 (f) :
    lowProdAction L f (L.prod 3) = ((f (L.addr 0) && f (L.addr 1)) && f (L.addr 2)) := by
  simp only [lowProdAction]; rw [update_eq]; congr 1
  · rw [update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 2)),
        update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 1)), update_eq]
  · rw [update_neq _ _ _ _ (L.addr_ne_prod 2 2), update_neq _ _ _ _ (L.addr_ne_prod 2 1),
        update_neq _ _ _ _ (L.addr_ne_prod 2 0)]

theorem highProdAction_p4 (f) : highProdAction L f (L.prod 4) = (f (L.addr 3) && f (L.addr 4)) := by
  simp only [highProdAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 7)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 6)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 5)), update_eq]

theorem highProdAction_p5 (f) : highProdAction L f (L.prod 5) = (f (L.addr 3) && f (L.addr 5)) := by
  simp only [highProdAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (5:Fin 8) ≠ 7)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (5:Fin 8) ≠ 6)), update_eq,
      update_neq _ _ _ _ (L.addr_ne_prod 3 4), update_neq _ _ _ _ (L.addr_ne_prod 5 4)]

theorem highProdAction_p6 (f) : highProdAction L f (L.prod 6) = (f (L.addr 4) && f (L.addr 5)) := by
  simp only [highProdAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 7)), update_eq,
      update_neq _ _ _ _ (L.addr_ne_prod 4 5), update_neq _ _ _ _ (L.addr_ne_prod 4 4),
      update_neq _ _ _ _ (L.addr_ne_prod 5 5), update_neq _ _ _ _ (L.addr_ne_prod 5 4)]

theorem highProdAction_p7 (f) :
    highProdAction L f (L.prod 7) = ((f (L.addr 3) && f (L.addr 4)) && f (L.addr 5)) := by
  simp only [highProdAction]; rw [update_eq]; congr 1
  · rw [update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 6)),
        update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 5)), update_eq]
  · rw [update_neq _ _ _ _ (L.addr_ne_prod 5 6), update_neq _ _ _ _ (L.addr_ne_prod 5 5),
        update_neq _ _ _ _ (L.addr_ne_prod 5 4)]

/-- **★ BRIDGE C (low controls).**  Every `lowMonos` control, after `computeLowProducts`, holds the
    conjunction of its monomial's address wires. -/
theorem lowProdAction_ctrl (f : Nat → Bool) :
    ∀ m ∈ L.lowMonos, lowProdAction L f m.1 = monoVal L m.2 f := by
  intro m hm
  fin_cases hm <;>
    first
      | (rw [lowProdAction_frame L f (L.addr 0) (L.addr_ne_prod 0 0) (L.addr_ne_prod 0 1)
              (L.addr_ne_prod 0 2) (L.addr_ne_prod 0 3)]; simp [monoVal])
      | (rw [lowProdAction_frame L f (L.addr 1) (L.addr_ne_prod 1 0) (L.addr_ne_prod 1 1)
              (L.addr_ne_prod 1 2) (L.addr_ne_prod 1 3)]; simp [monoVal])
      | (rw [lowProdAction_frame L f (L.addr 2) (L.addr_ne_prod 2 0) (L.addr_ne_prod 2 1)
              (L.addr_ne_prod 2 2) (L.addr_ne_prod 2 3)]; simp [monoVal])
      | (rw [lowProdAction_p0]; simp [monoVal, Bool.and_assoc])
      | (rw [lowProdAction_p1]; simp [monoVal, Bool.and_assoc])
      | (rw [lowProdAction_p2]; simp [monoVal, Bool.and_assoc])
      | (rw [lowProdAction_p3]; simp [monoVal, Bool.and_assoc])

/-- **★ BRIDGE C (high controls).**  Every `highMonos` control, after `computeHighProducts`, holds
    the conjunction of its monomial's address wires. -/
theorem highProdAction_ctrl (f : Nat → Bool) :
    ∀ m ∈ L.highMonos, highProdAction L f m.1 = monoVal L m.2 f := by
  intro m hm
  fin_cases hm <;>
    first
      | (rw [highProdAction_frame L f (L.addr 3) (L.addr_ne_prod 3 4) (L.addr_ne_prod 3 5)
              (L.addr_ne_prod 3 6) (L.addr_ne_prod 3 7)]; simp [monoVal])
      | (rw [highProdAction_frame L f (L.addr 4) (L.addr_ne_prod 4 4) (L.addr_ne_prod 4 5)
              (L.addr_ne_prod 4 6) (L.addr_ne_prod 4 7)]; simp [monoVal])
      | (rw [highProdAction_frame L f (L.addr 5) (L.addr_ne_prod 5 4) (L.addr_ne_prod 5 5)
              (L.addr_ne_prod 5 6) (L.addr_ne_prod 5 7)]; simp [monoVal])
      | (rw [highProdAction_p4]; simp [monoVal, Bool.and_assoc])
      | (rw [highProdAction_p5]; simp [monoVal, Bool.and_assoc])
      | (rw [highProdAction_p6]; simp [monoVal, Bool.and_assoc])
      | (rw [highProdAction_p7]; simp [monoVal, Bool.and_assoc])

/-- **★ BRIDGE C (preservation).**  Address wires are preserved by both product computations. -/
theorem lowProdAction_addr (f) (i : Fin 6) : lowProdAction L f (L.addr i) = f (L.addr i) :=
  lowProdAction_frame L f _ (L.addr_ne_prod i 0) (L.addr_ne_prod i 1) (L.addr_ne_prod i 2)
    (L.addr_ne_prod i 3)
theorem highProdAction_addr (f) (i : Fin 6) : highProdAction L f (L.addr i) = f (L.addr i) :=
  highProdAction_frame L f _ (L.addr_ne_prod i 4) (L.addr_ne_prod i 5) (L.addr_ne_prod i 6)
    (L.addr_ne_prod i 7)

/-- Low computation preserves the high product wires; high computation preserves the low ones. -/
theorem lowProdAction_highProd (f) {k : Fin 8} (hk : 4 ≤ k.val) : lowProdAction L f (L.prod k) = f (L.prod k) :=
  lowProdAction_frame L f _ (prodNeProd L (by omega)) (prodNeProd L (by omega))
    (prodNeProd L (by omega)) (prodNeProd L (by omega))
theorem highProdAction_lowProd (f) {k : Fin 8} (hk : k.val < 4) : highProdAction L f (L.prod k) = f (L.prod k) :=
  highProdAction_frame L f _ (prodNeProd L (by omega)) (prodNeProd L (by omega))
    (prodNeProd L (by omega)) (prodNeProd L (by omega))

/-- Both product computations preserve output wires and the shared scratch. -/
theorem lowProdAction_word (f) (i : Fin W) : lowProdAction L f (L.word i) = f (L.word i) :=
  lowProdAction_frame L f _ (L.prod_ne_word 0 i).symm (L.prod_ne_word 1 i).symm
    (L.prod_ne_word 2 i).symm (L.prod_ne_word 3 i).symm
theorem highProdAction_word (f) (i : Fin W) : highProdAction L f (L.word i) = f (L.word i) :=
  highProdAction_frame L f _ (L.prod_ne_word 4 i).symm (L.prod_ne_word 5 i).symm
    (L.prod_ne_word 6 i).symm (L.prod_ne_word 7 i).symm
theorem lowProdAction_scratch (f) : lowProdAction L f L.scratch = f L.scratch :=
  lowProdAction_frame L f _ (L.prod_ne_scratch 0).symm (L.prod_ne_scratch 1).symm
    (L.prod_ne_scratch 2).symm (L.prod_ne_scratch 3).symm
theorem highProdAction_scratch (f) : highProdAction L f L.scratch = f L.scratch :=
  highProdAction_frame L f _ (L.prod_ne_scratch 4).symm (L.prod_ne_scratch 5).symm
    (L.prod_ne_scratch 6).symm (L.prod_ne_scratch 7).symm

/-- One-sided (CX-fanout) writes preserve every wire off the output register. -/
theorem oneSidedPhi_frame (T : Nat → Nat) (m : Nat × Finset (Fin 6)) (f : Nat → Bool) (x : Nat)
    (hx : x ∉ L.wordTargets T m.2) : oneSidedPhi L T m f x = f x :=
  Lookup.cnot_layer_post_state_frame m.1 (L.wordTargets T m.2) f x hx

/-- Cross writes preserve every wire off the output register + scratch, and clear the scratch. -/
theorem crossPhi_frame (T : Nat → Nat) (p) (f : Nat → Bool) (x : Nat)
    (hxs : x ≠ L.scratch) (hx : x ∉ L.wordTargets T (p.1.2 ∪ p.2.2)) :
    crossPhi L T p f x = f x := by
  simp only [crossPhi, multiTargetResult, if_neg hxs, if_neg hx]
theorem crossPhi_scratch (T : Nat → Nat) (p) (f : Nat → Bool) :
    crossPhi L T p f L.scratch = false := by simp [crossPhi, multiTargetResult]

/-! ## §9.  The measured-uncompute CLEANUP channels (reverse the persistent products) + cleanup ledger. -/

/-- The net classical action of `cleanupHighProducts`: clear `prod 4..7`. -/
noncomputable def cleanupHighAction (f : Nat → Bool) : Nat → Bool :=
  update (update (update (update f (L.prod 7) false) (L.prod 6) false) (L.prod 5) false) (L.prod 4) false

/-- The net classical action of `cleanupLowProducts`: clear `prod 0..3`. -/
noncomputable def cleanupLowAction (f : Nat → Bool) : Nat → Bool :=
  update (update (update (update f (L.prod 3) false) (L.prod 2) false) (L.prod 1) false) (L.prod 0) false

/-- **★ (composed) HIGH CLEANUP CHANNEL.**  Under the precondition that the high product wires carry
    their conjunctions, `cleanupHighProducts`' 4 measured-uncompute stages return `prod 4..7` to 0. -/
theorem cleanupHighProducts_channel (f₁ f₂ : Nat → Bool)
    (h4₁ : f₁ (L.prod 4) = (f₁ (L.addr 3) && f₁ (L.addr 4)))
    (h5₁ : f₁ (L.prod 5) = (f₁ (L.addr 3) && f₁ (L.addr 5)))
    (h6₁ : f₁ (L.prod 6) = (f₁ (L.addr 4) && f₁ (L.addr 5)))
    (h7₁ : f₁ (L.prod 7) = (f₁ (L.prod 4) && f₁ (L.addr 5)))
    (h4₂ : f₂ (L.prod 4) = (f₂ (L.addr 3) && f₂ (L.addr 4)))
    (h5₂ : f₂ (L.prod 5) = (f₂ (L.addr 3) && f₂ (L.addr 5)))
    (h6₂ : f₂ (L.prod 6) = (f₂ (L.addr 4) && f₂ (L.addr 5)))
    (h7₂ : f₂ (L.prod 7) = (f₂ (L.prod 4) && f₂ (L.addr 5))) :
    c_eval (L.cleanupHighProducts) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (cleanupHighAction L f₁) * (f_to_vec dim (cleanupHighAction L f₂))ᴴ := by
  simp only [SplitLookup6Layout.cleanupHighProducts, seqOf, SplitLookup6Layout.cleanupHighStages,
    List.foldl_cons, List.foldl_nil]
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_skip,
      measANDUncompute_outer (L.prod 4) (L.addr 5) (L.prod 7) (L.prod_lt _) (L.addr_lt _) (L.prod_lt _)
        ((L.addr_ne_prod 5 4).symm) (prodNeProd L (by decide)) (L.addr_ne_prod 5 7) f₁ f₂ h7₁ h7₂,
      measANDUncompute_outer (L.addr 4) (L.addr 5) (L.prod 6) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (by intro h; exact absurd (L.addr_inj h) (by decide)) (L.addr_ne_prod 4 6) (L.addr_ne_prod 5 6) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 7)),
               update_neq _ _ _ _ (L.addr_ne_prod 4 7), update_neq _ _ _ _ (L.addr_ne_prod 5 7)]; exact h6₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 7)),
               update_neq _ _ _ _ (L.addr_ne_prod 4 7), update_neq _ _ _ _ (L.addr_ne_prod 5 7)]; exact h6₂),
      measANDUncompute_outer (L.addr 3) (L.addr 5) (L.prod 5) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (by intro h; exact absurd (L.addr_inj h) (by decide)) (L.addr_ne_prod 3 5) (L.addr_ne_prod 5 5) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (5:Fin 8) ≠ 6)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (5:Fin 8) ≠ 7)),
               update_neq _ _ _ _ (L.addr_ne_prod 3 6), update_neq _ _ _ _ (L.addr_ne_prod 3 7),
               update_neq _ _ _ _ (L.addr_ne_prod 5 6), update_neq _ _ _ _ (L.addr_ne_prod 5 7)]; exact h5₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (5:Fin 8) ≠ 6)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (5:Fin 8) ≠ 7)),
               update_neq _ _ _ _ (L.addr_ne_prod 3 6), update_neq _ _ _ _ (L.addr_ne_prod 3 7),
               update_neq _ _ _ _ (L.addr_ne_prod 5 6), update_neq _ _ _ _ (L.addr_ne_prod 5 7)]; exact h5₂),
      measANDUncompute_outer (L.addr 3) (L.addr 4) (L.prod 4) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (by intro h; exact absurd (L.addr_inj h) (by decide)) (L.addr_ne_prod 3 4) (L.addr_ne_prod 4 4) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 5)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 6)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 7)),
               update_neq _ _ _ _ (L.addr_ne_prod 3 5), update_neq _ _ _ _ (L.addr_ne_prod 3 6),
               update_neq _ _ _ _ (L.addr_ne_prod 3 7), update_neq _ _ _ _ (L.addr_ne_prod 4 5),
               update_neq _ _ _ _ (L.addr_ne_prod 4 6), update_neq _ _ _ _ (L.addr_ne_prod 4 7)]; exact h4₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 5)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 6)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (4:Fin 8) ≠ 7)),
               update_neq _ _ _ _ (L.addr_ne_prod 3 5), update_neq _ _ _ _ (L.addr_ne_prod 3 6),
               update_neq _ _ _ _ (L.addr_ne_prod 3 7), update_neq _ _ _ _ (L.addr_ne_prod 4 5),
               update_neq _ _ _ _ (L.addr_ne_prod 4 6), update_neq _ _ _ _ (L.addr_ne_prod 4 7)]; exact h4₂)]
  rfl

/-- **★ (composed) LOW CLEANUP CHANNEL.**  Symmetric to the high half — returns `prod 0..3` to 0. -/
theorem cleanupLowProducts_channel (f₁ f₂ : Nat → Bool)
    (h0₁ : f₁ (L.prod 0) = (f₁ (L.addr 0) && f₁ (L.addr 1)))
    (h1₁ : f₁ (L.prod 1) = (f₁ (L.addr 0) && f₁ (L.addr 2)))
    (h2₁ : f₁ (L.prod 2) = (f₁ (L.addr 1) && f₁ (L.addr 2)))
    (h3₁ : f₁ (L.prod 3) = (f₁ (L.prod 0) && f₁ (L.addr 2)))
    (h0₂ : f₂ (L.prod 0) = (f₂ (L.addr 0) && f₂ (L.addr 1)))
    (h1₂ : f₂ (L.prod 1) = (f₂ (L.addr 0) && f₂ (L.addr 2)))
    (h2₂ : f₂ (L.prod 2) = (f₂ (L.addr 1) && f₂ (L.addr 2)))
    (h3₂ : f₂ (L.prod 3) = (f₂ (L.prod 0) && f₂ (L.addr 2))) :
    c_eval (L.cleanupLowProducts) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (cleanupLowAction L f₁) * (f_to_vec dim (cleanupLowAction L f₂))ᴴ := by
  simp only [SplitLookup6Layout.cleanupLowProducts, seqOf, SplitLookup6Layout.cleanupLowStages,
    List.foldl_cons, List.foldl_nil]
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_skip,
      measANDUncompute_outer (L.prod 0) (L.addr 2) (L.prod 3) (L.prod_lt _) (L.addr_lt _) (L.prod_lt _)
        ((L.addr_ne_prod 2 0).symm) (prodNeProd L (by decide)) (L.addr_ne_prod 2 3) f₁ f₂ h3₁ h3₂,
      measANDUncompute_outer (L.addr 1) (L.addr 2) (L.prod 2) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (by intro h; exact absurd (L.addr_inj h) (by decide)) (L.addr_ne_prod 1 2) (L.addr_ne_prod 2 2) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 3)),
               update_neq _ _ _ _ (L.addr_ne_prod 1 3), update_neq _ _ _ _ (L.addr_ne_prod 2 3)]; exact h2₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 3)),
               update_neq _ _ _ _ (L.addr_ne_prod 1 3), update_neq _ _ _ _ (L.addr_ne_prod 2 3)]; exact h2₂),
      measANDUncompute_outer (L.addr 0) (L.addr 2) (L.prod 1) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (by intro h; exact absurd (L.addr_inj h) (by decide)) (L.addr_ne_prod 0 1) (L.addr_ne_prod 2 1) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (1:Fin 8) ≠ 2)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (1:Fin 8) ≠ 3)),
               update_neq _ _ _ _ (L.addr_ne_prod 0 2), update_neq _ _ _ _ (L.addr_ne_prod 0 3),
               update_neq _ _ _ _ (L.addr_ne_prod 2 2), update_neq _ _ _ _ (L.addr_ne_prod 2 3)]; exact h1₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (1:Fin 8) ≠ 2)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (1:Fin 8) ≠ 3)),
               update_neq _ _ _ _ (L.addr_ne_prod 0 2), update_neq _ _ _ _ (L.addr_ne_prod 0 3),
               update_neq _ _ _ _ (L.addr_ne_prod 2 2), update_neq _ _ _ _ (L.addr_ne_prod 2 3)]; exact h1₂),
      measANDUncompute_outer (L.addr 0) (L.addr 1) (L.prod 0) (L.addr_lt _) (L.addr_lt _) (L.prod_lt _)
        (by intro h; exact absurd (L.addr_inj h) (by decide)) (L.addr_ne_prod 0 0) (L.addr_ne_prod 1 0) _ _
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 1)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 2)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 3)),
               update_neq _ _ _ _ (L.addr_ne_prod 0 1), update_neq _ _ _ _ (L.addr_ne_prod 0 2),
               update_neq _ _ _ _ (L.addr_ne_prod 0 3), update_neq _ _ _ _ (L.addr_ne_prod 1 1),
               update_neq _ _ _ _ (L.addr_ne_prod 1 2), update_neq _ _ _ _ (L.addr_ne_prod 1 3)]; exact h0₁)
        (by rw [update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 1)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 2)),
               update_neq _ _ _ _ (prodNeProd L (by decide : (0:Fin 8) ≠ 3)),
               update_neq _ _ _ _ (L.addr_ne_prod 0 1), update_neq _ _ _ _ (L.addr_ne_prod 0 2),
               update_neq _ _ _ _ (L.addr_ne_prod 0 3), update_neq _ _ _ _ (L.addr_ne_prod 1 1),
               update_neq _ _ _ _ (L.addr_ne_prod 1 2), update_neq _ _ _ _ (L.addr_ne_prod 1 3)]; exact h0₂)]
  rfl

/-- `cleanupHighAction`/`cleanupLowAction` preserve any wire off their cleared product range. -/
theorem cleanupHighAction_frame (f) (x) (h4 : x ≠ L.prod 4) (h5 : x ≠ L.prod 5)
    (h6 : x ≠ L.prod 6) (h7 : x ≠ L.prod 7) : cleanupHighAction L f x = f x := by
  simp only [cleanupHighAction]
  rw [update_neq _ _ _ _ h4, update_neq _ _ _ _ h5, update_neq _ _ _ _ h6, update_neq _ _ _ _ h7]
theorem cleanupLowAction_frame (f) (x) (h0 : x ≠ L.prod 0) (h1 : x ≠ L.prod 1)
    (h2 : x ≠ L.prod 2) (h3 : x ≠ L.prod 3) : cleanupLowAction L f x = f x := by
  simp only [cleanupLowAction]
  rw [update_neq _ _ _ _ h0, update_neq _ _ _ _ h1, update_neq _ _ _ _ h2, update_neq _ _ _ _ h3]

/-- `cleanupHighAction` zeroes each of `prod 4..7`. -/
theorem cleanupHighAction_p4 (f) : cleanupHighAction L f (L.prod 4) = false := by
  simp only [cleanupHighAction, update_eq]
theorem cleanupHighAction_p5 (f) : cleanupHighAction L f (L.prod 5) = false := by
  simp only [cleanupHighAction]; rw [update_neq _ _ _ _ (prodNeProd L (by decide : (5:Fin 8) ≠ 4)), update_eq]
theorem cleanupHighAction_p6 (f) : cleanupHighAction L f (L.prod 6) = false := by
  simp only [cleanupHighAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 4)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (6:Fin 8) ≠ 5)), update_eq]
theorem cleanupHighAction_p7 (f) : cleanupHighAction L f (L.prod 7) = false := by
  simp only [cleanupHighAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 4)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 5)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (7:Fin 8) ≠ 6)), update_eq]

/-- `cleanupLowAction` zeroes each of `prod 0..3`. -/
theorem cleanupLowAction_p0 (f) : cleanupLowAction L f (L.prod 0) = false := by
  simp only [cleanupLowAction, update_eq]
theorem cleanupLowAction_p1 (f) : cleanupLowAction L f (L.prod 1) = false := by
  simp only [cleanupLowAction]; rw [update_neq _ _ _ _ (prodNeProd L (by decide : (1:Fin 8) ≠ 0)), update_eq]
theorem cleanupLowAction_p2 (f) : cleanupLowAction L f (L.prod 2) = false := by
  simp only [cleanupLowAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 0)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (2:Fin 8) ≠ 1)), update_eq]
theorem cleanupLowAction_p3 (f) : cleanupLowAction L f (L.prod 3) = false := by
  simp only [cleanupLowAction]
  rw [update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 0)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 1)),
      update_neq _ _ _ _ (prodNeProd L (by decide : (3:Fin 8) ≠ 2)), update_eq]

/-- **★ (circuit-facing, same-object) HIGH CLEANUP CHANNEL + LEDGER.**  Bundles the literal
    `c_eval (L.cleanupHighProducts)` channel with: all four cleared product-wire facts (`prod 4..7`
    are `false`), and a quantified frame property (every wire off `prod 4..7` is preserved). -/
theorem cleanupHighProducts_channel_cleanup (f₁ f₂ : Nat → Bool)
    (h4₁ : f₁ (L.prod 4) = (f₁ (L.addr 3) && f₁ (L.addr 4)))
    (h5₁ : f₁ (L.prod 5) = (f₁ (L.addr 3) && f₁ (L.addr 5)))
    (h6₁ : f₁ (L.prod 6) = (f₁ (L.addr 4) && f₁ (L.addr 5)))
    (h7₁ : f₁ (L.prod 7) = (f₁ (L.prod 4) && f₁ (L.addr 5)))
    (h4₂ : f₂ (L.prod 4) = (f₂ (L.addr 3) && f₂ (L.addr 4)))
    (h5₂ : f₂ (L.prod 5) = (f₂ (L.addr 3) && f₂ (L.addr 5)))
    (h6₂ : f₂ (L.prod 6) = (f₂ (L.addr 4) && f₂ (L.addr 5)))
    (h7₂ : f₂ (L.prod 7) = (f₂ (L.prod 4) && f₂ (L.addr 5))) :
    c_eval (L.cleanupHighProducts) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (cleanupHighAction L f₁) * (f_to_vec dim (cleanupHighAction L f₂))ᴴ
    ∧ cleanupHighAction L f₁ (L.prod 4) = false ∧ cleanupHighAction L f₁ (L.prod 5) = false
    ∧ cleanupHighAction L f₁ (L.prod 6) = false ∧ cleanupHighAction L f₁ (L.prod 7) = false
    ∧ (∀ x, x ≠ L.prod 4 → x ≠ L.prod 5 → x ≠ L.prod 6 → x ≠ L.prod 7 → cleanupHighAction L f₁ x = f₁ x) :=
  ⟨cleanupHighProducts_channel L f₁ f₂ h4₁ h5₁ h6₁ h7₁ h4₂ h5₂ h6₂ h7₂,
   cleanupHighAction_p4 L f₁, cleanupHighAction_p5 L f₁, cleanupHighAction_p6 L f₁,
   cleanupHighAction_p7 L f₁, fun x => cleanupHighAction_frame L f₁ x⟩

/-- **★ (circuit-facing, same-object) LOW CLEANUP CHANNEL + LEDGER.** -/
theorem cleanupLowProducts_channel_cleanup (f₁ f₂ : Nat → Bool)
    (h0₁ : f₁ (L.prod 0) = (f₁ (L.addr 0) && f₁ (L.addr 1)))
    (h1₁ : f₁ (L.prod 1) = (f₁ (L.addr 0) && f₁ (L.addr 2)))
    (h2₁ : f₁ (L.prod 2) = (f₁ (L.addr 1) && f₁ (L.addr 2)))
    (h3₁ : f₁ (L.prod 3) = (f₁ (L.prod 0) && f₁ (L.addr 2)))
    (h0₂ : f₂ (L.prod 0) = (f₂ (L.addr 0) && f₂ (L.addr 1)))
    (h1₂ : f₂ (L.prod 1) = (f₂ (L.addr 0) && f₂ (L.addr 2)))
    (h2₂ : f₂ (L.prod 2) = (f₂ (L.addr 1) && f₂ (L.addr 2)))
    (h3₂ : f₂ (L.prod 3) = (f₂ (L.prod 0) && f₂ (L.addr 2))) :
    c_eval (L.cleanupLowProducts) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (cleanupLowAction L f₁) * (f_to_vec dim (cleanupLowAction L f₂))ᴴ
    ∧ cleanupLowAction L f₁ (L.prod 0) = false ∧ cleanupLowAction L f₁ (L.prod 1) = false
    ∧ cleanupLowAction L f₁ (L.prod 2) = false ∧ cleanupLowAction L f₁ (L.prod 3) = false
    ∧ (∀ x, x ≠ L.prod 0 → x ≠ L.prod 1 → x ≠ L.prod 2 → x ≠ L.prod 3 → cleanupLowAction L f₁ x = f₁ x) :=
  ⟨cleanupLowProducts_channel L f₁ f₂ h0₁ h1₁ h2₁ h3₁ h0₂ h1₂ h2₂ h3₂,
   cleanupLowAction_p0 L f₁, cleanupLowAction_p1 L f₁, cleanupLowAction_p2 L f₁,
   cleanupLowAction_p3 L f₁, fun x => cleanupLowAction_frame L f₁ x⟩

end FormalRV.Arithmetic.PowerProductLookup

/-!
  ## ANTI-CHEAT GATE — every semantic capstone is axiom-clean (⊆ {propext, Classical.choice, Quot.sound}).
-/
#verify_clean FormalRV.Arithmetic.PowerProductLookup.c_eval_seqOf_map_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.coefficientWord_testBit
#verify_clean FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Layout.addrPos_eq
#verify_clean FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Layout.addrPos_lt
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossWritesPadded_channel_cleanup
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossWritesPadded_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossFold_scratch_clean
#verify_clean FormalRV.Arithmetic.PowerProductLookup.constantWrite_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowOnlyWrites_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highOnlyWrites_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.computeLowProducts_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.computeHighProducts_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowProdAction_ctrl
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highProdAction_ctrl
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowProdAction_addr
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highProdAction_addr
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowProdAction_highProd
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highProdAction_lowProd
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowProdAction_word
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highProdAction_word
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowProdAction_scratch
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highProdAction_scratch
#verify_clean FormalRV.Arithmetic.PowerProductLookup.oneSidedPhi_frame
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossPhi_frame
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossPhi_scratch
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupHighProducts_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupLowProducts_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupHighProducts_channel_cleanup
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupLowProducts_channel_cleanup
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupHighAction_p7
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupLowAction_p3
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupHighAction_frame
#verify_clean FormalRV.Arithmetic.PowerProductLookup.cleanupLowAction_frame
