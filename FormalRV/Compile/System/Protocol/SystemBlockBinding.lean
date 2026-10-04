import FormalRV.Compile.Code.AddressedPauliMatrix
import FormalRV.Compile.System.Protocol.SystemMagicPreparation

/-!
Finite physical bindings for all wires of the source blocks used by one addressed observable.
Data blocks have the compiler's canonical physical data addresses. A logical T block instead
uses the exact ordered output port of the existing, same-code source preparation witness.
Its logical index never determines an ancilla offset.

The finite check requires precisely the observable's addresses in first-occurrence order and
rejects any overlap between complete blocks. This is an address and provenance boundary only:
it supplies neither an encoded factory state nor joint codespace membership. Those premises,
resource legality, and the source declaration's identification of `code` remain external.
-/

namespace FormalRV.Compile.SystemBlockBinding

open FormalRV.QParamQEC.Syntax
open FormalRV.System.SysProg (SysOp)
open FormalRV.QParamSpecSys
open FormalRV.Compile.TranslationValidation (GroundFactor)
open FormalRV.Compile.SystemMagicPreparation (QecPreparationWitness)

abbrev Address := AddressedPauliMatrix.Address
abbrev Key := Lifetimes.Key

/-- The complete physical data block, including wires absent from the selected support. -/
def dataKeys (code : CodeBlock) (patch : Nat) : List Key :=
  (List.range code.n).map fun i ↦ (.data, patch * code.n + i)

/-- Only these two origins authorize a source block address in this scoped adapter. -/
inductive Origin (code : CodeBlock) (qecEnv : TranslationValidation.Environment)
    (sysEnv : String → Nat) (source : Prog) (ops : List SysOp) :
    Address → List Key → Prop
  | data (patch : Nat) :
      Origin code qecEnv sysEnv source ops ("LogicData", patch) (dataKeys code patch)
  | magicT {sourceStart operationStart : Nat}
      (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart)
      (species : w.species = .tState) :
      Origin code qecEnv sysEnv source ops ("LogicalAncilla", qecEnv.eval w.band.lo) w.port

/-- The origin proof refers to this exact address and this full ordered list of physical keys. -/
structure BoundBlock (code : CodeBlock) (qecEnv : TranslationValidation.Environment)
    (sysEnv : String → Nat) (source : Prog) (ops : List SysOp) where
  address : Address
  keys : List Key
  origin : Origin code qecEnv sysEnv source ops address keys

variable {code : CodeBlock} {qecEnv : TranslationValidation.Environment}
  {sysEnv : String → Nat} {source : Prog} {ops : List SysOp}

theorem origin_width {a : Address} {ks : List Key}
    (h : Origin code qecEnv sysEnv source ops a ks) : ks.length = code.n := by
  cases h with
  | data patch => simp [dataKeys]
  | magicT w species =>
      simpa only [species, SystemMagicPreparation.blocks, Nat.one_mul] using w.physicalWidth

/-- Data provenance is the exact canonical full block, not just equal width. -/
theorem data_origin_exact {patch : Nat} {ks : List Key}
    (h : Origin code qecEnv sysEnv source ops ("LogicData", patch) ks) :
    ks = dataKeys code patch := by
  generalize addressEq : ("LogicData", patch) = a at h
  cases h with
  | data p =>
      have same := congrArg Prod.snd addressEq
      simpa only [Prod.snd] using congrArg (dataKeys code) same.symm
  | magicT w species =>
      have impossible := congrArg Prod.fst addressEq
      exact False.elim ((by decide : ("LogicData" : String) ≠ "LogicalAncilla") impossible)

/-- A logical ancilla has an actual same-code T producer at explicit source/system indices. -/
theorem magic_origin_exact {logical : Nat} {ks : List Key}
    (h : Origin code qecEnv sysEnv source ops ("LogicalAncilla", logical) ks) :
    ∃ sourceStart operationStart,
      ∃ w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart,
        w.species = .tState ∧ logical = qecEnv.eval w.band.lo ∧ ks = w.port := by
  generalize addressEq : ("LogicalAncilla", logical) = a at h
  cases h with
  | data p =>
      have impossible := congrArg Prod.fst addressEq
      exact False.elim ((by decide : ("LogicalAncilla" : String) ≠ "LogicData") impossible)
  | magicT w species => exact ⟨_, _, w, species, congrArg Prod.snd addressEq, rfl⟩

theorem origin_family {a : Address} {ks : List Key}
    (h : Origin code qecEnv sysEnv source ops a ks) :
    a.1 = "LogicData" ∨ a.1 = "LogicalAncilla" := by
  cases h <;> simp

def addresses (bs : List (BoundBlock code qecEnv sysEnv source ops)) : List Address :=
  bs.map (·.address)

def targets (bs : List (BoundBlock code qecEnv sysEnv source ops)) : List Key :=
  bs.flatMap (·.keys)

/-- Exact address coverage and order, full code width, and global physical nonaliasing. -/
def check (fs : List GroundFactor) (bs : List (BoundBlock code qecEnv sysEnv source ops)) : Bool :=
  decide (addresses bs = AddressedPauliMatrix.addresses fs) &&
    bs.all (fun b ↦ decide (b.keys.length = code.n)) && Lifetimes.unique (targets bs)

def lookup (bs : List (BoundBlock code qecEnv sysEnv source ops)) (a : Address) :
    Option (List Key) :=
  (bs.find? (fun b ↦ b.address == a)).map (·.keys)

/-- A total matrix coordinate function. Only known addresses and bounded local wires have
physical meaning, as stated by `physical_position` and enforced by `resolve`. -/
def placement (bs : List (BoundBlock code qecEnv sysEnv source ops)) :
    AddressedPauliMatrix.Placement :=
  fun a i ↦ (addresses bs).idxOf a * code.n + i

/-- Unknown source addresses and out-of-block wires cannot become physical coordinates. -/
def resolve (bs : List (BoundBlock code qecEnv sysEnv source ops)) (a : Address) (i : Nat) :
    Option Nat :=
  if a ∈ addresses bs ∧ i < code.n then some (placement bs a i) else none

theorem targets_width (bs : List (BoundBlock code qecEnv sysEnv source ops)) :
    (targets bs).length = bs.length * code.n := by
  induction bs with
  | nil => simp [targets]
  | cons b bs ih =>
      simp only [targets, List.flatMap_cons, List.length_append] at ih ⊢
      rw [origin_width b.origin, ih, List.length_cons, Nat.succ_mul]
      omega

theorem check_sound {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true) :
    addresses bs = AddressedPauliMatrix.addresses fs ∧
      (∀ b ∈ bs, b.keys.length = code.n) ∧ (targets bs).Nodup := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Lifetimes.unique, and_assoc] using h

theorem checked_addresses_distinct {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true) :
    (addresses bs).Nodup := by
  rw [(check_sound h).1]
  exact AddressedPauliMatrix.addresses_distinct fs

/-- No additional block address can be admitted beyond the grounded source observable. -/
theorem checked_address_coverage {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true)
    (a : Address) : a ∈ addresses bs ↔ a ∈ AddressedPauliMatrix.addresses fs := by
  rw [(check_sound h).1]

theorem address_unique {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    (distinct : (addresses bs).Nodup) {b c : BoundBlock code qecEnv sysEnv source ops}
    (hb : b ∈ bs) (hc : c ∈ bs) (same : b.address = c.address) : b = c :=
  List.inj_on_of_nodup_map distinct hb hc same

theorem lookup_block {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    (distinct : (addresses bs).Nodup) {b : BoundBlock code qecEnv sysEnv source ops}
    (hb : b ∈ bs) : lookup bs b.address = some b.keys := by
  unfold lookup
  cases found : bs.find? (fun c ↦ c.address == b.address) with
  | none =>
      have missing := List.find?_eq_none.mp found b hb
      simp at missing
  | some c =>
      have hc := List.mem_of_find?_eq_some found
      have same : c.address = b.address := by simpa using List.find?_some found
      have eq := address_unique distinct hc hb same
      subst c
      rfl

/-- Every successful lookup carries the original proof of its exact physical provenance. -/
theorem lookup_sound {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    {a : Address} {ks : List Key} (h : lookup bs a = some ks) :
    Origin code qecEnv sysEnv source ops a ks ∧ ks.length = code.n := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨b, found, rfl⟩ := h
  have same : b.address = a := by simpa using List.find?_some found
  exact ⟨same ▸ b.origin, origin_width b.origin⟩

theorem lookup_none_iff (bs : List (BoundBlock code qecEnv sysEnv source ops)) (a : Address) :
    lookup bs a = none ↔ a ∉ addresses bs := by
  simp [lookup, Option.map_eq_none_iff, List.find?_eq_none, addresses, List.mem_map]

/-- Complete blocks, including their idle support wires, are individually nonaliased. -/
theorem checked_block_distinct {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true)
    {b : BoundBlock code qecEnv sysEnv source ops} (hb : b ∈ bs) : b.keys.Nodup :=
  (List.nodup_flatMap.mp (check_sound h).2.2).1 b hb

/-- Distinct source blocks have disjoint complete physical ports. -/
theorem checked_blocks_disjoint {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true)
    {b c : BoundBlock code qecEnv sysEnv source ops} (hb : b ∈ bs) (hc : c ∈ bs)
    (different : b.address ≠ c.address) : List.Disjoint b.keys c.keys := by
  have pairwise := (List.nodup_flatMap.mp (check_sound h).2.2).2
  exact List.Pairwise.forall (fun _ _ d ↦ d.symm) pairwise hb hc
    (fun eq ↦ different (congrArg BoundBlock.address eq))

theorem placement_bound {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    {a : Address} (known : a ∈ addresses bs) {i : Nat} (inside : i < code.n) :
    placement bs a i < (targets bs).length := by
  have index := List.idxOf_lt_length_of_mem known
  have next : ((addresses bs).idxOf a + 1) * code.n ≤ bs.length * code.n := by
    apply Nat.mul_le_mul_right
    simpa only [addresses, List.length_map] using index
  rw [targets_width]
  unfold placement
  rw [Nat.add_mul, Nat.one_mul] at next
  omega

/-- The matrix coordinate selects this exact physical key in the global ordered target port. -/
theorem physical_position {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    (distinct : (addresses bs).Nodup) {b : BoundBlock code qecEnv sysEnv source ops}
    (hb : b ∈ bs) {i : Nat} (inside : i < code.n) :
    (targets bs)[placement bs b.address i]? = b.keys[i]? := by
  induction bs with
  | nil => simp at hb
  | cons head tail ih =>
      have ds : head.address ∉ addresses tail ∧ (addresses tail).Nodup := by
        simpa only [addresses, List.map_cons, List.nodup_cons] using distinct
      rcases List.mem_cons.mp hb with eq | member
      · subst b
        simp only [placement, addresses, List.map_cons, List.idxOf_cons_self,
          Nat.zero_mul, Nat.zero_add, targets, List.flatMap_cons]
        exact List.getElem?_append_left (by rw [origin_width head.origin]; exact inside)
      · have different : head.address ≠ b.address := by
          intro same
          apply ds.1
          exact List.mem_map.mpr ⟨b, member, same.symm⟩
        simp only [placement, addresses, List.map_cons,
          List.idxOf_cons_ne _ different, targets, List.flatMap_cons]
        rw [Nat.succ_mul]
        rw [List.getElem?_append_right (by rw [origin_width head.origin]; omega)]
        rw [origin_width head.origin]
        have arithmetic :
            (tail.map (·.address)).idxOf b.address * code.n + code.n + i - code.n =
              (tail.map (·.address)).idxOf b.address * code.n + i := by omega
        rw [arithmetic]
        exact ih ds.2 member

theorem resolve_known {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    {a : Address} (known : a ∈ addresses bs) {i : Nat} (inside : i < code.n) :
    resolve bs a i = some (placement bs a i) := by simp [resolve, known, inside]

theorem resolve_unknown {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    {a : Address} (unknown : a ∉ addresses bs) (i : Nat) : resolve bs a i = none := by
  simp [resolve, unknown]

theorem resolve_sound {bs : List (BoundBlock code qecEnv sysEnv source ops)}
    {a : Address} {i j : Nat} (h : resolve bs a i = some j) :
    a ∈ addresses bs ∧ i < code.n ∧ j = placement bs a i ∧ j < (targets bs).length := by
  unfold resolve at h
  split at h
  · next known =>
      have same : placement bs a i = j := Option.some.inj h
      exact ⟨known.1, known.2, same.symm, same ▸ placement_bound known.1 known.2⟩
  · contradiction

/-- Every actual source address has a unique full physical lookup after the finite check. -/
theorem checked_lookup {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true)
    {a : Address} (known : a ∈ AddressedPauliMatrix.addresses fs) :
    ∃ ks, lookup bs a = some ks ∧ Origin code qecEnv sysEnv source ops a ks ∧
      ks.length = code.n := by
  have member : a ∈ addresses bs := (checked_address_coverage h a).mpr known
  obtain ⟨b, hb, same⟩ := List.mem_map.mp member
  have found := lookup_block (checked_addresses_distinct h) hb
  rw [same] at found
  exact ⟨b.keys, found, lookup_sound found⟩

/-- A checked lookup's local wire is the exact key at the matrix placement coordinate. -/
theorem checked_lookup_position {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true)
    {a : Address} {ks : List Key} (found : lookup bs a = some ks)
    {i : Nat} (inside : i < code.n) :
    a ∈ AddressedPauliMatrix.addresses fs ∧
      (targets bs)[placement bs a i]? = ks[i]? := by
  simp only [lookup, Option.map_eq_some_iff] at found
  obtain ⟨b, hb, rfl⟩ := found
  have member := List.mem_of_find?_eq_some hb
  have same : b.address = a := by simpa using List.find?_some hb
  have known : a ∈ addresses bs := List.mem_map.mpr ⟨b, member, same⟩
  refine ⟨(checked_address_coverage h a).mp known, ?_⟩
  rw [← same]
  exact physical_position (checked_addresses_distinct h) member inside

/-- Source coverage, not the total placement function alone, authorizes an ambient coordinate. -/
theorem checked_resolve_sound {fs : List GroundFactor}
    {bs : List (BoundBlock code qecEnv sysEnv source ops)} (h : check fs bs = true)
    {a : Address} {i j : Nat} (resolved : resolve bs a i = some j) :
    a ∈ AddressedPauliMatrix.addresses fs ∧ i < code.n ∧
      j = placement bs a i ∧ j < (targets bs).length := by
  obtain ⟨known, inside, same, bound⟩ := resolve_sound resolved
  exact ⟨(checked_address_coverage h a).mp known, inside, same, bound⟩

#verify_clean origin_width
#verify_clean data_origin_exact
#verify_clean magic_origin_exact
#verify_clean origin_family
#verify_clean targets_width
#verify_clean check_sound
#verify_clean checked_addresses_distinct
#verify_clean checked_address_coverage
#verify_clean address_unique
#verify_clean lookup_block
#verify_clean lookup_sound
#verify_clean lookup_none_iff
#verify_clean checked_block_distinct
#verify_clean checked_blocks_disjoint
#verify_clean placement_bound
#verify_clean physical_position
#verify_clean resolve_known
#verify_clean resolve_unknown
#verify_clean resolve_sound
#verify_clean checked_lookup
#verify_clean checked_lookup_position
#verify_clean checked_resolve_sound

end FormalRV.Compile.SystemBlockBinding
