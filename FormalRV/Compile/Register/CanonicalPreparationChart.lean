import FormalRV.Compile.Preparation.CanonicalPreparation
import FormalRV.Compile.Register.WireObservationChart
import FormalRV.Compile.Register.Partial.PartialLogicalShadow

/-!
# Bit laws of the contiguous source reset partition

This module proves exact bit laws for the independently defined contiguous source reset partition: the low and
high source wires are spectators and the middle destination is the active port (`ports`). It builds the wire
observation chart `certificate` from the basis equivalence `index` and the spectator equivalence `hidden`
(`canonical_index`), and `fromBound` and `boundedPorts` state it for a destination within a declared width.
-/

namespace FormalRV.Compile.CanonicalPreparationChart

open SystemTensorEmbedding

variable (start count extra : Nat)

def ports (i : Fin count) : Fin (start + count + extra) := (i.natAdd start).castAdd extra

def index : ((Fin (2 ^ extra) × Fin (2 ^ start)) × Fin (2 ^ count)) ≃
    Fin (2 ^ (start + count + extra)) where
  toFun x := paddingIndex (start + count) extra (paddingIndex start count (x.1.2, x.2), x.1.1)
  invFun x :=
    let high := (paddingIndex (start + count) extra).symm x
    let low := (paddingIndex start count).symm high.1
    ((high.2, low.1), low.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def raw : WireObservationChart.Certificate (ports start count extra)
    (Fin (2 ^ extra) × Fin (2 ^ start)) where
  index := index start count extra
  selected := by
    intro h l i
    change finFunctionFinEquiv.symm (paddingIndex (start + count) extra
      (paddingIndex start count (h.2, l), h.1)) ((i.natAdd start).castAdd extra) = _
    rw [PartialLogicalShadow.padding_low, PartialLogicalShadow.padding_high]
  inactive := by
    intro wire
    refine Fin.addCases ?_ ?_ wire
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro i outside h a b
        change finFunctionFinEquiv.symm (paddingIndex (start + count) extra
          (paddingIndex start count (h.2, a), h.1)) ((i.castAdd count).castAdd extra) =
          finFunctionFinEquiv.symm (paddingIndex (start + count) extra
            (paddingIndex start count (h.2, b), h.1)) ((i.castAdd count).castAdd extra)
        rw [PartialLogicalShadow.padding_low, PartialLogicalShadow.padding_low,
          PartialLogicalShadow.padding_low, PartialLogicalShadow.padding_low]
      · intro i outside h a b
        exact False.elim (outside i rfl)
    · intro i outside h a b
      change finFunctionFinEquiv.symm (paddingIndex (start + count) extra
        (paddingIndex start count (h.2, a), h.1)) (i.natAdd (start + count)) =
        finFunctionFinEquiv.symm (paddingIndex (start + count) extra
          (paddingIndex start count (h.2, b), h.1)) (i.natAdd (start + count))
      rw [PartialLogicalShadow.padding_high, PartialLogicalShadow.padding_high]

def hidden : (Fin (2 ^ extra) × Fin (2 ^ start)) ≃
    Fin (2 ^ (start + count + extra - start - count) * 2 ^ start) :=
  (Equiv.prodCongr (finCongr (congrArg (2 ^ ·) (by omega))) (Equiv.refl _)).trans
    finProdFinEquiv

theorem canonical_index (h : Fin (2 ^ extra) × Fin (2 ^ start)) (l : Fin (2 ^ count)) :
    (CanonicalPreparation.partition (start + count + extra) start count (by omega)).symm
        (hidden start count extra h, l) = index start count extra (h, l) := by
  apply Fin.ext
  simp [CanonicalPreparation.partition, CanonicalPreparation.middleLast, hidden, index,
    paddingIndex, finProdFinEquiv_apply_val, pow_add]
  simp [Nat.mul_comm]

def certificate : WireObservationChart.Certificate (ports start count extra)
    (Fin (2 ^ (start + count + extra - start - count) * 2 ^ start)) where
  index := (CanonicalPreparation.partition (start + count + extra) start count (by omega)).symm
  selected := by
    intro h l i
    obtain ⟨old, rfl⟩ := (hidden start count extra).surjective h
    rw [canonical_index]
    exact (raw start count extra).selected old l i
  inactive := by
    intro wire outside h a b
    obtain ⟨old, rfl⟩ := (hidden start count extra).surjective h
    rw [canonical_index, canonical_index]
    exact (raw start count extra).inactive wire outside old a b

def boundedPorts (width start count : Nat) (bounds : start + count ≤ width)
    (i : Fin count) : Fin width :=
  ⟨start + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt start) bounds⟩

def fromBound (width start count : Nat) (bounds : start + count ≤ width) :
    WireObservationChart.Certificate (boundedPorts width start count bounds)
      (Fin (2 ^ (width - start - count) * 2 ^ start)) where
  index := (CanonicalPreparation.partition width start count bounds).symm
  selected := by
    intro h l i
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bounds
    exact (certificate start count extra).selected h l i
  inactive := by
    intro wire outside h a b
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bounds
    exact (certificate start count extra).inactive wire outside h a b

#verify_clean fromBound
#verify_clean raw
#verify_clean canonical_index
#verify_clean certificate

end FormalRV.Compile.CanonicalPreparationChart
