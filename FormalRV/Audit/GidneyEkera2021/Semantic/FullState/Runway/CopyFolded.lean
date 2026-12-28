import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.CopyFoldedWords
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunwaysCall

/-!
# `geCopyFoldedWindow` from its own CX gates

This module parses the `geCopyFoldedWindow` gadget of `GE2021.prog` (`rwCopy`) and lowers it to its
own gates: window `k` of the folded source's virtual word is copied into the address band by three
CX loops, over the non-top pieces' low `gSep` wires, the top piece, and the fold carries. `cxLoop`
is one CX loop as the lowering emits it; `cf_lower` shows the parsed call elaborates to the three
unrolled loops (`cfCom`), `cf_gates` that their gates are the virtual window's gates, and `cf_pair`
that the loops copy the virtual window into the address band.
-/

set_option autoImplicit false

/-! ## `geCopyFoldedWindow` from its own CX gates

Window `k` of the folded source's virtual word is copied into the address band by three CX
loops: non-top pieces' low `gSep` wires, then the top piece, then the fold carries. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
qparmspec_def rwCopy from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geCopyFoldedWindow"

/-! ### One CX loop -/

/-- a loop of CX gates `(src i, tgt i)`, `i < n`, as the lowering emits it -/
noncomputable def cxLoop (dim : Nat) (src tgt : Nat → Nat) (n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc i ↦ Com.useq acc (gateCom dim (Gate.CX (src i) (tgt i)))) Com.cskip

theorem cxLoop_lower (aenv : ArrEnv) (dim : Nat) (venv : List (String × Nat)) (src tgt : Nat → Nat)
    (n : Nat) :
    (unrollAsc (fun i ↦ Circ.CX (GExpr.lit (src i)) (GExpr.lit (tgt i))) n).toBaseCom aenv dim
      venv 0 = some (cxLoop dim src tgt n) := by
  refine toBaseCom_unrollAsc aenv dim venv 0 _ _ ?_ n
  intro i
  show some (Com.embedU (BaseUCom.CNOT (0 + src i) (0 + tgt i))) = _
  simp only [Nat.zero_add]
  rfl

theorem foldl_cxStep (src tgt : Nat → Nat) : ∀ n z,
    foldWord (fun i w ↦ cxStep (src i) (tgt i) w) n z =
      cxList ((List.range n).map (fun i ↦ (src i, tgt i))) z := by
  intro n z
  unfold foldWord cxList
  rw [List.foldl_map]

theorem cxLoop_pair {dim : Nat} (src tgt : Nat → Nat) (n : Nat)
    (hs : ∀ i < n, src i < dim) (ht : ∀ i < n, tgt i < dim) (hne : ∀ i < n, src i ≠ tgt i) :
    PairAction (cxLoop dim src tgt n) id
      (fun z ↦ word dim (cxList ((List.range n).map (fun i ↦ (src i, tgt i))) z)) := by
  have h := PairAction.range (fun i ↦ gateCom dim (Gate.CX (src i) (tgt i)))
    (fun i w ↦ cxStep (src i) (tgt i) w) n
    (fun i hi ↦ gate_pairAction dim (Gate.CX (src i) (tgt i)) ⟨hs i hi, ht i hi, hne i hi⟩ _
      (fun z q _ ↦ by rw [cx_gate_bits]; rfl))
    (fun i z hi hz ↦ by
      show cxStep (src i) (tgt i) z < 2 ^ dim
      unfold cxStep
      split
      · exact xor_pow_lt hz (ht i hi)
      · exact hz)
  exact h.congr (fun z _ ↦ by rw [foldl_cxStep])

/-! ### The three loops -/

section Loops

variable (bits G L R W k addr : Nat)

/-- the parsed bounds: `min` and `max` as the parser's `ifLt` -/
def cfHi1 : Nat := if (k + 1) * W < ((bits + G - 1) / G - 1) * G then (k + 1) * W
  else ((bits + G - 1) / G - 1) * G
def cfLo2 : Nat := if k * W < ((bits + G - 1) / G - 1) * G then ((bits + G - 1) / G - 1) * G
  else k * W
def cfHi2 : Nat := if (k + 1) * W < ((bits + G - 1) / G - 1) * G + L then (k + 1) * W
  else ((bits + G - 1) / G - 1) * G + L
def cfLo3 : Nat := if k * W < ((bits + G - 1) / G - 1) * G + L then
  ((bits + G - 1) / G - 1) * G + L else k * W
def cfHi3 : Nat := if (k + 1) * W < ((bits + G - 1) / G - 1) * (G + 1) + L then (k + 1) * W
  else ((bits + G - 1) / G - 1) * (G + 1) + L

def cfS1 (i : Nat) : Nat := R + (k * W + i) / G * L + (k * W + i) % G
def cfT1 (i : Nat) : Nat := addr + (k * W + i) - k * W
def cfS2 (i : Nat) : Nat :=
  R + ((bits + G - 1) / G - 1) * L + (cfLo2 bits G W k + i) - ((bits + G - 1) / G - 1) * G
def cfT2 (i : Nat) : Nat := addr + (cfLo2 bits G W k + i) - k * W
def cfS3 (i : Nat) : Nat := R + (bits + G - 1) / G * L +
  (cfLo3 bits G L W k + i - ((bits + G - 1) / G - 1) * G - L)
def cfT3 (i : Nat) : Nat := addr + (cfLo3 bits G L W k + i) - k * W

/-- the lowered command: the three loops in sequence -/
noncomputable def cfCom (dim : Nat) : BaseCom dim :=
  Com.useq (cxLoop dim (cfS1 G L R W k) (cfT1 W k addr) (cfHi1 bits G W k - k * W))
    (Com.useq (cxLoop dim (cfS2 bits G L R W k) (cfT2 bits G W k addr)
        (cfHi2 bits G L W k - cfLo2 bits G W k))
      (cxLoop dim (cfS3 bits G L R W k) (cfT3 bits G L W k addr)
        (cfHi3 bits G L W k - cfLo3 bits G L W k)))

end Loops

/-- the parsed call elaborates to the three unrolled loops -/
theorem cf_lower (F dim bits G L R W k addr : Nat) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 5) env
      (Circ.call "geCopyFoldedWindow" [GExpr.lit bits, GExpr.lit G, GExpr.lit L, GExpr.lit R,
        GExpr.lit W, GExpr.lit k, GExpr.lit addr] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (cfCom bits G L R W k addr dim) := by
  have helab : elabAt geGadgets aenv (F + 5) env
      (Circ.call "geCopyFoldedWindow" [GExpr.lit bits, GExpr.lit G, GExpr.lit L, GExpr.lit R,
        GExpr.lit W, GExpr.lit k, GExpr.lit addr] MapExpr.idM) =
      Circ.seq
        (unrollAsc (fun i ↦ Circ.CX (GExpr.lit (cfS1 G L R W k i))
          (GExpr.lit (cfT1 W k addr i))) (cfHi1 bits G W k - k * W))
        (Circ.seq
          (unrollAsc (fun i ↦ Circ.CX (GExpr.lit (cfS2 bits G L R W k i))
            (GExpr.lit (cfT2 bits G W k addr i))) (cfHi2 bits G L W k - cfLo2 bits G W k))
          (unrollAsc (fun i ↦ Circ.CX (GExpr.lit (cfS3 bits G L R W k i))
            (GExpr.lit (cfT3 bits G L W k addr i))) (cfHi3 bits G L W k - cfLo3 bits G L W k))) :=
    rfl
  rw [helab]
  exact toBaseCom_seq aenv venv 0 _ _ _ _ (cxLoop_lower aenv dim venv _ _ _)
    (toBaseCom_seq aenv venv 0 _ _ _ _ (cxLoop_lower aenv dim venv _ _ _)
      (cxLoop_lower aenv dim venv _ _ _))

/-- the lowered gates are the virtual window's gates -/
theorem cf_gates (bits G L R W k addr : Nat) :
    (List.range (cfHi1 bits G W k - k * W)).map (fun i ↦ (cfS1 G L R W k i, cfT1 W k addr i)) ++
      (List.range (cfHi2 bits G L W k - cfLo2 bits G W k)).map
        (fun i ↦ (cfS2 bits G L R W k i, cfT2 bits G W k addr i)) ++
      (List.range (cfHi3 bits G L W k - cfLo3 bits G L W k)).map
        (fun i ↦ (cfS3 bits G L R W k i, cfT3 bits G L W k addr i)) =
      cfGates ((bits + G - 1) / G) G L R W k addr := by
  have e1 : cfHi1 bits G W k = min ((k + 1) * W) (((bits + G - 1) / G - 1) * G) := by
    unfold cfHi1; split <;> omega
  have e2 : cfLo2 bits G W k = max (k * W) (((bits + G - 1) / G - 1) * G) := by
    unfold cfLo2; split <;> omega
  have e3 : cfHi2 bits G L W k = min ((k + 1) * W) (((bits + G - 1) / G - 1) * G + L) := by
    unfold cfHi2; split <;> omega
  have e4 : cfLo3 bits G L W k = max (k * W) (((bits + G - 1) / G - 1) * G + L) := by
    unfold cfLo3; split <;> omega
  have e5 : cfHi3 bits G L W k = min ((k + 1) * W) (((bits + G - 1) / G - 1) * (G + 1) + L) := by
    unfold cfHi3; split <;> omega
  unfold cfGates cfS1 cfT1 cfS2 cfT2 cfS3 cfT3
  rw [e1, e2, e3, e4, e5]

/-- the three loops copy the virtual window into the address band -/
theorem cf_pair {dim bits G L R W k addr : Nat} (hb : 0 < bits) (hG : 0 < G) (hGL : G ≤ L)
    (hsep : R + (bits + G - 1) / G * (L + 1) ≤ addr) (hfit : addr + W ≤ dim) :
    PairAction (cfCom bits G L R W k addr dim) id
      (fun z ↦ word dim (xorRegN z addr W
        (vwWindowN ((bits + G - 1) / G) G L R W k z))) := by
  have hP : 0 < (bits + G - 1) / G := Nat.div_pos (by omega) hG
  -- every gate's wires, from the gate list's membership
  have hmem : ∀ g ∈ cfGates ((bits + G - 1) / G) G L R W k addr,
      g.1 < dim ∧ g.2 < dim ∧ g.1 ≠ g.2 := by
    intro g hg
    obtain ⟨i, hi, hv, rfl⟩ := (mem_cfGates g).mp hg
    have := vwPos_lt (R := R) hP hG hGL hv
    simp only
    omega
  have hg1 := fun i (hi : i < cfHi1 bits G W k - k * W) ↦ hmem _ (by
    rw [← cf_gates]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨i, List.mem_range.mpr hi, rfl⟩)))
  have hg2 := fun i (hi : i < cfHi2 bits G L W k - cfLo2 bits G W k) ↦ hmem _ (by
    rw [← cf_gates]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨i, List.mem_range.mpr hi, rfl⟩)))
  have hg3 := fun i (hi : i < cfHi3 bits G L W k - cfLo3 bits G L W k) ↦ hmem _ (by
    rw [← cf_gates]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have p1 := cxLoop_pair (dim := dim) (cfS1 G L R W k) (cfT1 W k addr) _
    (fun i hi ↦ (hg1 i hi).1) (fun i hi ↦ (hg1 i hi).2.1) (fun i hi ↦ (hg1 i hi).2.2)
  have p2 := cxLoop_pair (dim := dim) (cfS2 bits G L R W k) (cfT2 bits G W k addr) _
    (fun i hi ↦ (hg2 i hi).1) (fun i hi ↦ (hg2 i hi).2.1) (fun i hi ↦ (hg2 i hi).2.2)
  have p3 := cxLoop_pair (dim := dim) (cfS3 bits G L R W k) (cfT3 bits G L W k addr) _
    (fun i hi ↦ (hg3 i hi).1) (fun i hi ↦ (hg3 i hi).2.1) (fun i hi ↦ (hg3 i hi).2.2)
  have hlt : ∀ (gs : List (Nat × Nat)), (∀ g ∈ gs, g.2 < dim) → ∀ z, z < 2 ^ dim →
      cxList gs z < 2 ^ dim := by
    intro gs
    induction gs with
    | nil => intro _ z hz; exact hz
    | cons g gs ih =>
      intro h z hz
      show cxList gs (cxStep g.1 g.2 z) < 2 ^ dim
      apply ih (fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'))
      unfold cxStep
      split
      · exact xor_pow_lt hz (h g (List.mem_cons_self ..))
      · exact hz
  have q := (p1.pre id (fun z hz ↦ hz)).then ((p2.precomp _ (fun z hz ↦ hlt _ (fun g hg ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact (hg1 i (List.mem_range.mp hi)).2.1) z hz)).then
    (p3.precomp _ (fun z hz ↦ hlt _ (fun g hg ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact (hg2 i (List.mem_range.mp hi)).2.1) _ (hlt _ (fun g hg ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        exact (hg1 i (List.mem_range.mp hi)).2.1) z hz))))
  refine q.congr (fun z _ ↦ ?_)
  show word dim (cxList _ (cxList _ (cxList _ z))) = _
  rw [← cxList_append, ← cxList_append, ← List.append_assoc, cf_gates,
    cf_word hP hG hGL hsep (cfGates_nodup _ _ _ _ _ _ _)]

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.cf_pair
