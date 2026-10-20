import FormalRV.Audit.Semantic.Shared.Lookup.UnaryQROM
import FormalRV.Shor.ProgramAdapters.BaseComAtoms

/-!
# The flat unary iteration is the recursive one

An unlookup's phase sweep (Jacinto2026's `jcUnlookup`) walks the table in one loop over steps
`t < 2^(D+1)`, entry `2^(D+1) - 1 - t` at step `t`, and keeps the AND ladder alive between steps:
after step `t` it releases, ascending, the levels `k` whose subtree closes (`2^(k+1) ∣ t + 1`),
flips the top address bit at the half and at the end, toggles the level that turns over, and
recomputes the released levels, descending (`flatStep`).  `flatCom` is the initial ladder and that
loop.  Its atoms are those of the recursive split lookup `splitCom` whose level-`k` records are
grouped by level (`flatRecOf`): `flat_atoms`; so the two have the same channel (`flat_eq_split`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Shared.UnaryQROM

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Shor.ProgramAdapters.BaseComAtoms (atoms c_eval_atoms c_eval_eq_of_atoms)
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg)

theorem atoms_comAsc {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ n, atoms (comAsc cell n) = (List.range n).flatMap (fun k ↦ atoms (cell k))
  | 0 => rfl
  | n + 1 => by
      show atoms (comAsc cell n) ++ atoms (cell n) = _
      rw [atoms_comAsc cell n, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem atoms_ite {dim : Nat} (c : Prop) [Decidable c] (X : BaseCom dim) :
    atoms (if c then X else Com.cskip) = if c then atoms X else [] := by
  split <;> rfl

section Flat

variable {dim : Nat} (aw : Nat → Nat) (anc msb D : Nat) (leaf : Nat → Nat → BaseCom dim)
  (rec : Nat → Nat → Nat)

/-- the control of a depth-`d` lookup in the tree: the ancilla above it, or the top address bit -/
def ctlQ (d : Nat) : Nat := if d < D then anc + d else msb

/-- level `k`'s AND -/
noncomputable def ladCell (k : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.CCX (ctlQ anc msb D (k + 1)) (aw k) (anc + k))

/-- level `k`'s toggle to the lower half -/
noncomputable def togCell (k : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.CNOT (ctlQ anc msb D (k + 1)) (anc + k))

/-- level `k`'s release after step `t`, into record `rec k t` -/
noncomputable def relStep (k t : Nat) : BaseCom dim :=
  Com.useq (togCell anc msb D k)
    (blockComg dim (anc + k) (ctlQ anc msb D (k + 1)) (aw k) (rec k t))

/-- ★ one step of the flat iteration: the leaf at entry `2^(D+1) - 1 - t`, then the releases, the
top bit's flip, the toggle and the recomputations that `t + 1` calls for -/
noncomputable def flatStep (t : Nat) : BaseCom dim :=
  Com.useq (leaf (ctlQ anc msb D 0) (2 ^ (D + 1) - 1 - t))
    (Com.useq (comAsc (fun k ↦ if (t + 1) % 2 ^ (k + 1) = 0 then relStep aw anc msb D rec k t
        else Com.cskip) D)
      (Com.useq (if (t + 1) % 2 ^ D = 0 then Com.embedU (BaseUCom.X msb) else Com.cskip)
        (Com.useq (comAsc (fun k ↦ if (t + 1) % 2 ^ k = 0 then
            (if (t + 1) % 2 ^ (k + 1) ≠ 0 then togCell anc msb D k else Com.cskip)
            else Com.cskip) D)
          (if (t + 1) % 2 ^ (D + 1) ≠ 0 then
            comAsc (fun i ↦ if (t + 1) % 2 ^ (D - 1 - i + 1) = 0 then
              ladCell aw anc msb D (D - 1 - i) else Com.cskip) D
          else Com.cskip))))

/-- ★★ **the flat unary iteration**: the ladder, then `2^(D+1)` steps -/
noncomputable def flatCom : BaseCom dim :=
  Com.useq (comAsc (fun i ↦ ladCell aw anc msb D (D - 1 - i)) D)
    (comAsc (flatStep aw anc msb D leaf rec) (2 ^ (D + 1)))

/-- the records grouped by level: a level-`k` subtree at `base` closes after step
`2^(D+1) - base - 1` -/
def flatRecOf (k base _cb : Nat) : Nat := rec k (2 ^ (D + 1) - base - 1)

/-! ### The atoms of a step, level by level -/

/-- the ladder's atoms below level `d`, descending -/
noncomputable def ladA (d : Nat) : List (BaseCom dim) :=
  (List.range d).flatMap (fun i ↦ atoms (ladCell aw anc msb D (d - 1 - i)))

/-- the releases below level `d` after step `t` -/
noncomputable def relA (d t : Nat) : List (BaseCom dim) :=
  (List.range d).flatMap (fun k ↦ if (t + 1) % 2 ^ (k + 1) = 0 then
    atoms (relStep aw anc msb D rec k t) else [])

/-- the toggles below level `d` after step `t` -/
noncomputable def togA (d t : Nat) : List (BaseCom dim) :=
  (List.range d).flatMap (fun k ↦ if (t + 1) % 2 ^ k = 0 then
    (if (t + 1) % 2 ^ (k + 1) ≠ 0 then atoms (togCell (dim := dim) anc msb D k) else []) else [])

/-- the recomputations below level `d` after step `t`, descending -/
noncomputable def recA (d t : Nat) : List (BaseCom dim) :=
  (List.range d).flatMap (fun i ↦ if (t + 1) % 2 ^ (d - 1 - i + 1) = 0 then
    atoms (ladCell aw anc msb D (d - 1 - i)) else [])

/-- a step inside a level-`d` block (local index `i`): the leaf, the releases below `d`, and,
unless the block ends, the toggles and recomputations below `d` -/
noncomputable def stepA (d t i : Nat) : List (BaseCom dim) :=
  atoms (leaf (ctlQ anc msb D 0) (2 ^ (D + 1) - 1 - t)) ++
    (relA aw anc msb D rec d t ++
      if i + 1 < 2 ^ d then togA (dim := dim) anc msb D d t ++ recA aw anc msb D d t else [])

theorem ladA_succ (d : Nat) :
    ladA aw anc msb D (d + 1) = atoms (ladCell aw anc msb D d) ++ ladA (dim := dim) aw anc msb D d := by
  simp only [ladA, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  rw [show d + 1 - 1 - 0 = d by omega]
  congr 1
  apply List.flatMap_congr
  intro i _
  rw [show d + 1 - 1 - i.succ = d - 1 - i by omega]

theorem relA_succ (d t : Nat) :
    relA aw anc msb D rec (d + 1) t = relA aw anc msb D rec d t ++
      (if (t + 1) % 2 ^ (d + 1) = 0 then atoms (relStep (dim := dim) aw anc msb D rec d t) else []) := by
  simp only [relA, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem togA_succ (d t : Nat) :
    togA (dim := dim) anc msb D (d + 1) t = togA anc msb D d t ++
      (if (t + 1) % 2 ^ d = 0 then
        (if (t + 1) % 2 ^ (d + 1) ≠ 0 then atoms (togCell (dim := dim) anc msb D d) else []) else []) := by
  simp only [togA, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem recA_succ (d t : Nat) :
    recA aw anc msb D (d + 1) t =
      (if (t + 1) % 2 ^ (d + 1) = 0 then atoms (ladCell aw anc msb D d) else []) ++
        recA (dim := dim) aw anc msb D d t := by
  simp only [recA, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  rw [show d + 1 - 1 - 0 = d by omega]
  congr 1
  apply List.flatMap_congr
  intro i _
  rw [show d + 1 - 1 - i.succ = d - 1 - i by omega]

/-! ### Steps inside a block -/

theorem mod_shift {s x m : Nat} (h : m ∣ s) : (s + x) % m = x % m := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]

theorem dvd_mod_zero {t d k : Nat} (h : 2 ^ d ∣ t) (hk : k ≤ d) : t % 2 ^ k = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hk) h)

theorem togA_nil (d t : Nat) (h : ∀ k, k < d → (t + 1) % 2 ^ (k + 1) = 0) :
    togA (dim := dim) anc msb D d t = [] := by
  unfold togA
  rw [List.flatMap_eq_nil_iff]
  intro k hk
  have := h k (List.mem_range.mp hk)
  split
  · rw [if_neg (by omega)]
  · rfl

theorem recA_all (d t : Nat) (h : ∀ k, k < d → (t + 1) % 2 ^ (k + 1) = 0) :
    recA aw anc msb D d t = ladA (dim := dim) aw anc msb D d := by
  unfold recA ladA
  apply List.flatMap_congr
  intro i hi
  rw [if_pos (h _ (by have := List.mem_range.mp hi; omega))]

/-- a list over `range n` whose last entry is extended -/
theorem flatMap_last {α : Type} {n : Nat} (hn : 0 < n) (f g : Nat → List α) (E : List α)
    (h : ∀ i, i < n → f i = g i ++ if i + 1 = n then E else []) :
    (List.range n).flatMap f = (List.range n).flatMap g ++ E := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.flatMap_singleton, h m (by omega), if_pos rfl, List.append_assoc]
  congr 1
  apply List.flatMap_congr
  intro i hi
  have := List.mem_range.mp hi
  rw [h i (by omega), if_neg (by omega), List.append_nil]

/-- a step in the upper half of a level-`(d+1)` block -/
theorem step_upper (d s i : Nat) (hs : 2 ^ (d + 1) ∣ s) (hi : i < 2 ^ d) :
    stepA aw anc msb D leaf rec (d + 1) (s + i) i =
      stepA aw anc msb D leaf rec d (s + i) i ++
        (if i + 1 = 2 ^ d then atoms (togCell (dim := dim) anc msb D d) ++ ladA aw anc msb D d
          else []) := by
  have hm : ∀ k, k ≤ d + 1 → (s + i + 1) % 2 ^ k = (i + 1) % 2 ^ k := fun k hk ↦ by
    rw [Nat.add_assoc, mod_shift (dvd_trans (Nat.pow_dvd_pow 2 hk) hs)]
  have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
  have hlt : i + 1 < 2 ^ (d + 1) := by omega
  unfold stepA
  rw [relA_succ, togA_succ, recA_succ, hm (d + 1) le_rfl, hm d (by omega), Nat.mod_eq_of_lt hlt]
  by_cases hlast : i + 1 = 2 ^ d
  · have h0 : (i + 1) % 2 ^ d = 0 := by rw [hlast, Nat.mod_self]
    have hall : ∀ k, k < d → (s + i + 1) % 2 ^ (k + 1) = 0 := fun k hk ↦ by
      rw [hm (k + 1) (by omega), hlast]; exact dvd_mod_zero (dvd_refl _) (by omega)
    rw [togA_nil anc msb D d (s + i) hall, recA_all aw anc msb D d (s + i) hall]
    split_ifs <;> first | contradiction | omega | simp only [List.append_nil, List.nil_append, List.append_assoc]
  · have h1 : (i + 1) % 2 ^ d = i + 1 := Nat.mod_eq_of_lt (by omega)
    split_ifs <;> first | contradiction | omega | simp only [List.append_nil, List.nil_append, List.append_assoc]

/-- a step in the lower half of a level-`(d+1)` block -/
theorem step_lower (d s i : Nat) (hs : 2 ^ (d + 1) ∣ s) (hi : i < 2 ^ d) :
    stepA aw anc msb D leaf rec (d + 1) (s + 2 ^ d + i) (2 ^ d + i) =
      stepA aw anc msb D leaf rec d (s + 2 ^ d + i) i ++
        (if i + 1 = 2 ^ d then atoms (relStep (dim := dim) aw anc msb D rec d (s + 2 ^ d + i))
          else []) := by
  have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
  have hs' : 2 ^ d ∣ s + 2 ^ d :=
    Nat.dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hs) (dvd_refl _)
  have hm : ∀ k, k ≤ d → (s + 2 ^ d + i + 1) % 2 ^ k = (i + 1) % 2 ^ k := fun k hk ↦ by
    rw [Nat.add_assoc, mod_shift (dvd_trans (Nat.pow_dvd_pow 2 hk) hs')]
  have hm1 : (s + 2 ^ d + i + 1) % 2 ^ (d + 1) = (2 ^ d + i + 1) % 2 ^ (d + 1) := by
    rw [Nat.add_assoc s, Nat.add_assoc s, mod_shift hs, Nat.add_assoc]
  unfold stepA
  rw [relA_succ, togA_succ, recA_succ, hm1, hm d le_rfl]
  by_cases hlast : i + 1 = 2 ^ d
  · have h0 : (2 ^ d + i + 1) % 2 ^ (d + 1) = 0 := by
      rw [Nat.add_assoc, hlast, ← hp, Nat.mod_self]
    have h1 : (i + 1) % 2 ^ d = 0 := by rw [hlast, Nat.mod_self]
    split_ifs <;> first | contradiction | omega | simp only [List.append_nil, List.nil_append, List.append_assoc]
  · have h0 : (2 ^ d + i + 1) % 2 ^ (d + 1) = 2 ^ d + i + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : (i + 1) % 2 ^ d = i + 1 := Nat.mod_eq_of_lt (by omega)
    split_ifs <;> first | contradiction | omega | simp only [List.append_nil, List.nil_append, List.append_assoc]

/-- ★ **a level-`d` lookup is a block of `2^d` flat steps**, its ladder below `d` first -/
theorem block_atoms : ∀ (d : Nat), d ≤ D → ∀ (base cb : Nat), 2 ^ d ∣ base →
    base + 2 ^ d ≤ 2 ^ (D + 1) →
    atoms (qromCom aw anc leaf (flatRecOf D rec) d (ctlQ anc msb D d) base cb) =
      ladA (dim := dim) aw anc msb D d ++ (List.range (2 ^ d)).flatMap
        (fun i ↦ stepA aw anc msb D leaf rec d (2 ^ (D + 1) - base - 2 ^ d + i) i)
  | 0, _, base, cb, _, hb => by
      simp only [qromCom, ladA, stepA, relA, pow_zero, List.range_zero, List.flatMap_nil,
        List.nil_append, Nat.lt_irrefl, if_false, List.append_nil, List.range_one,
        List.flatMap_singleton, Nat.add_zero, zero_add]
      rw [show 2 ^ (D + 1) - 1 - (2 ^ (D + 1) - base - 1) = base by omega]
  | d + 1, hd, base, cb, hdv, hb => by
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hdD : d < D := by omega
      have hc : anc + d = ctlQ anc msb D d := by simp [ctlQ, hdD]
      obtain ⟨q, hq⟩ := hdv
      have hdv1 : 2 ^ d ∣ base + 2 ^ d :=
        Nat.dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ⟨q, hq⟩) (dvd_refl _)
      have hdv0 : 2 ^ d ∣ base := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ⟨q, hq⟩
      have hs : 2 ^ (d + 1) ∣ 2 ^ (D + 1) - base - 2 ^ (d + 1) :=
        Nat.dvd_sub (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) ⟨q, hq⟩) (dvd_refl _)
      obtain ⟨s, hsdef⟩ : ∃ s, s = 2 ^ (D + 1) - base - 2 ^ (d + 1) := ⟨_, rfl⟩
      rw [← hsdef] at hs
      have IH1 := block_atoms d (by omega) (base + 2 ^ d) cb hdv1 (by omega)
      have IH0 := block_atoms d (by omega) base (cb + 2 ^ d - 1) hdv0 (by omega)
      rw [show 2 ^ (D + 1) - (base + 2 ^ d) - 2 ^ d = s by omega, ← hc] at IH1
      rw [show 2 ^ (D + 1) - base - 2 ^ d = s + 2 ^ d by omega, ← hc] at IH0
      have hU : (List.range (2 ^ d)).flatMap (fun i ↦ stepA aw anc msb D leaf rec (d + 1) (s + i) i) =
          (List.range (2 ^ d)).flatMap (fun i ↦ stepA aw anc msb D leaf rec d (s + i) i) ++
            (atoms (togCell (dim := dim) anc msb D d) ++ ladA aw anc msb D d) :=
        flatMap_last (Nat.two_pow_pos d) _ _ _
          (fun i hi ↦ step_upper aw anc msb D leaf rec d s i hs hi)
      have hL : (List.range (2 ^ d)).flatMap
          (fun i ↦ stepA aw anc msb D leaf rec (d + 1) (s + (2 ^ d + i)) (2 ^ d + i)) =
          (List.range (2 ^ d)).flatMap (fun i ↦ stepA aw anc msb D leaf rec d (s + 2 ^ d + i) i) ++
            atoms (relStep (dim := dim) aw anc msb D rec d (s + 2 ^ d + (2 ^ d - 1))) :=
        flatMap_last (Nat.two_pow_pos d) _ _ _ (fun i hi ↦ by
          rw [show s + (2 ^ d + i) = s + 2 ^ d + i by omega,
            step_lower aw anc msb D leaf rec d s i hs hi]
          by_cases hl : i + 1 = 2 ^ d
          · rw [if_pos hl, if_pos hl, show i = 2 ^ d - 1 by omega]
          · rw [if_neg hl, if_neg hl])
      have hrec : flatRecOf D rec d base cb = rec d (s + 2 ^ d + (2 ^ d - 1)) := by
        unfold flatRecOf
        congr 1
        omega
      have hR : (List.range (2 ^ (d + 1))).flatMap
          (fun i ↦ stepA aw anc msb D leaf rec (d + 1) (2 ^ (D + 1) - base - 2 ^ (d + 1) + i) i) =
          (List.range (2 ^ d)).flatMap (fun i ↦ stepA aw anc msb D leaf rec (d + 1) (s + i) i) ++
            (List.range (2 ^ d)).flatMap
              (fun i ↦ stepA aw anc msb D leaf rec (d + 1) (s + (2 ^ d + i)) (2 ^ d + i)) := by
        rw [← hsdef, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d from hp, List.range_add, List.flatMap_append,
          List.flatMap_map]
      simp only [qromCom, atoms]
      rw [IH1, IH0, ladA_succ, hR, hU, hL, hrec]
      simp only [relStep, ladCell, togCell, atoms, List.append_assoc, List.cons_append,
        List.nil_append, List.singleton_append]

theorem atoms_flatStep (t : Nat) :
    atoms (flatStep aw anc msb D leaf rec t) =
      atoms (leaf (ctlQ anc msb D 0) (2 ^ (D + 1) - 1 - t)) ++
        (relA aw anc msb D rec D t ++
          ((if (t + 1) % 2 ^ D = 0 then [Com.embedU (BaseUCom.X msb)] else []) ++
            (togA (dim := dim) anc msb D D t ++
              (if (t + 1) % 2 ^ (D + 1) ≠ 0 then recA aw anc msb D D t else [])))) := by
  simp only [flatStep, atoms, atoms_comAsc, atoms_ite, relA, togA, recA]

/-- ★★★ **the flat unary iteration has the split lookup's atoms**, its records grouped by level -/
theorem flat_atoms (cb : Nat) :
    atoms (flatCom aw anc msb D leaf rec) =
      atoms (splitCom aw anc leaf (flatRecOf D rec) D msb cb) := by
  have hp : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [pow_succ]; omega
  have hpos := Nat.two_pow_pos D
  have hcD : ctlQ anc msb D D = msb := by simp [ctlQ]
  have hU := block_atoms aw anc msb D leaf rec D le_rfl (2 ^ D) cb (dvd_refl _) (by omega)
  have hL := block_atoms aw anc msb D leaf rec D le_rfl 0 (cb + 2 ^ D - 1) (dvd_zero _) (by omega)
  rw [hcD, show 2 ^ (D + 1) - 2 ^ D - 2 ^ D = 0 by omega] at hU
  rw [hcD, show 2 ^ (D + 1) - 0 - 2 ^ D = 2 ^ D by omega] at hL
  have h1 : ∀ i, i < 2 ^ D → atoms (flatStep aw anc msb D leaf rec (0 + i)) =
      stepA aw anc msb D leaf rec D (0 + i) i ++
        (if i + 1 = 2 ^ D then [Com.embedU (BaseUCom.X msb)] ++ ladA aw anc msb D D else []) := by
    intro i hi
    rw [Nat.zero_add, atoms_flatStep]
    unfold stepA
    have hlt : (i + 1) % 2 ^ (D + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hlt]
    by_cases hl : i + 1 = 2 ^ D
    · have hall : ∀ k, k < D → (i + 1) % 2 ^ (k + 1) = 0 := fun k hk ↦ by
        rw [hl]; exact dvd_mod_zero (dvd_refl _) (by omega)
      rw [togA_nil anc msb D D i hall, recA_all aw anc msb D D i hall,
        show (i + 1) % 2 ^ D = 0 by rw [hl, Nat.mod_self]]
      split_ifs <;> first | contradiction | omega |
        simp only [List.append_nil, List.nil_append, List.append_assoc]
    · have h0 : (i + 1) % 2 ^ D = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h0]
      split_ifs <;> first | contradiction | omega |
        simp only [List.append_nil, List.nil_append, List.append_assoc]
  have h2 : ∀ i, i < 2 ^ D → atoms (flatStep aw anc msb D leaf rec (2 ^ D + i)) =
      stepA aw anc msb D leaf rec D (2 ^ D + i) i ++
        (if i + 1 = 2 ^ D then [Com.embedU (BaseUCom.X msb)] else []) := by
    intro i hi
    rw [atoms_flatStep]
    unfold stepA
    have hm : (2 ^ D + i + 1) % 2 ^ D = (i + 1) % 2 ^ D := by
      rw [Nat.add_assoc, mod_shift (dvd_refl _)]
    rw [hm]
    by_cases hl : i + 1 = 2 ^ D
    · have hall : ∀ k, k < D → (2 ^ D + i + 1) % 2 ^ (k + 1) = 0 := fun k hk ↦ by
        rw [Nat.add_assoc, hl, ← hp]; exact dvd_mod_zero (dvd_refl _) (by omega)
      rw [togA_nil anc msb D D (2 ^ D + i) hall,
        show (i + 1) % 2 ^ D = 0 by rw [hl, Nat.mod_self],
        show (2 ^ D + i + 1) % 2 ^ (D + 1) = 0 by rw [Nat.add_assoc, hl, ← hp, Nat.mod_self]]
      split_ifs <;> first | contradiction | omega |
        simp only [List.append_nil, List.nil_append, List.append_assoc]
    · have h0 : (i + 1) % 2 ^ D = i + 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : (2 ^ D + i + 1) % 2 ^ (D + 1) = 2 ^ D + i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h0, h3]
      split_ifs <;> first | contradiction | omega |
        simp only [List.append_nil, List.nil_append, List.append_assoc]
  have hF : (List.range (2 ^ (D + 1))).flatMap (fun t ↦ atoms (flatStep aw anc msb D leaf rec t)) =
      ((List.range (2 ^ D)).flatMap (fun i ↦ stepA aw anc msb D leaf rec D (0 + i) i) ++
        ([Com.embedU (BaseUCom.X msb)] ++ ladA aw anc msb D D)) ++
      ((List.range (2 ^ D)).flatMap (fun i ↦ stepA aw anc msb D leaf rec D (2 ^ D + i) i) ++
        [Com.embedU (BaseUCom.X msb)]) := by
    rw [hp, List.range_add, List.flatMap_append, List.flatMap_map]
    congr 1
    · rw [← flatMap_last (Nat.two_pow_pos D) _ _ _ h1]
      apply List.flatMap_congr
      intro i _
      rw [Nat.zero_add]
    · exact flatMap_last (Nat.two_pow_pos D) _ _ _ h2
  simp only [flatCom, splitCom, atoms, atoms_comAsc]
  rw [hF, hU, hL]
  simp only [ladA, List.append_assoc]

/-- ★★★ **the flat unary iteration is the split lookup**, as a channel -/
theorem flat_eq_split (cb : Nat) (ρ : DensityMat dim) :
    c_eval (flatCom aw anc msb D leaf rec) ρ =
      c_eval (splitCom aw anc leaf (flatRecOf D rec) D msb cb) ρ :=
  c_eval_eq_of_atoms (flat_atoms aw anc msb D leaf rec cb) ρ

end Flat

#verify_clean block_atoms
#verify_clean flat_atoms
#verify_clean flat_eq_split

end FormalRV.Audit.Shared.UnaryQROM
