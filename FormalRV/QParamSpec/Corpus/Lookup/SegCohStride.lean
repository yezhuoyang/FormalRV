/-
  **TARGET B — THE ASSEMBLY AT AN ARBITRARY `posStride`.**

  `SegCohGenLayout` closes all three `40_Lookup.prog` rows at a general SEPARATED layout, with one
  pin left: `posStride = 1`.  Two things in `SegCohAssemble` assume the CONTIGUOUS target band —
  `leafMatG_basis` (through `htgt : ∀ m < W . leafTgt … m = posB + m`) and `XCov_leafComG` (through
  the support predicate `S w := ¬(posB ≤ w ∧ w < posB + W)`).  Those two are TARGET A.

  This file ASSUMES them, as the two self-contained `Prop`s `LeafActsStrided` (§0b) and
  `LeafXCovStrided` (§0c), and rebuilds EVERYTHING downstream at an arbitrary `posStride`:
  the data map (§1), the realiser (§2), the depth-`d` run (§3), the WHOLE spec side (§4–§5), the
  residual `SegCohInclusion` consumes (§6), the `unaryQROMSegCoh` row (§7), all three rows (§8) and
  the `lookup` row against `lkProgC`'s OWN `toBaseCom` (§8b).

  §9 controls: the two assumed `Prop`s are THEOREMS at `posStride = 1` (§9a/§9b), the assembly
  REPROVES `SegCohAssemble.lkSeg_row_at_a_general_separated_layout` verbatim (§9c), it FIRES at
  `posStride = 2` at a gapped layout against a non-constant table (§9d), and `0 < posStride` is
  shown to be load-bearing rather than decorative (§9e).

  §10 additionally DISCHARGES §0b and §0c outright, so §9d's witness is unconditional.  The two
  `def`s remain the interface: a sibling Target A lemma substitutes for §10 by name.

  No `sorry`, no `axiom`, no `native_decide`.  ⚠ NEW HYPOTHESIS vs `SegCohGenLayout`:
  `0 < posStride`, and the ordered bound is `posBase + posStride*W ≤ ctlW` (which at
  `posStride = 1` is the shipped `posBase + W ≤ ctlW`).
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohGenLayout
import FormalRV.QParamSpec.Corpus.Lookup.SegCohInclusion
import FormalRV.QParamSpec.Corpus.Lookup.LookupChannel
import FormalRV.QParamSpec.Corpus.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.StrideAssembly

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.CorpusLookup.SegCohGeneric
open FormalRV.QParamSpec.CorpusLookup.SegCohNonConst
open FormalRV.QParamSpec.CorpusLookup.SegCohLowering
open FormalRV.QParamSpec.CorpusLookup.SegCohSpecSide
open FormalRV.QParamSpec.CorpusLookup.RealiserGeneric
open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble
open FormalRV.QParamSpec.CorpusLookup.SegCohInclusion
open FormalRV.QParamSpec.CorpusRail (strideWires strideWires_length writeBits_stride_at
  writeBits_stride_off)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_skip)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §0a THE STRIDED POSITION BAND — vocabulary, off `Corpus/Rail.lean` §11 -/

theorem mem_strideWires (posB posS W w : Nat) :
    w ∈ strideWires posB posS W ↔ ∃ m, m < W ∧ w = posB + posS * m := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem mem_strideWires_at (posB posS W m : Nat) (hm : m < W) :
    posB + posS * m ∈ strideWires posB posS W := (mem_strideWires posB posS W _).mpr ⟨m, hm, rfl⟩

/-- ★ at a POSITIVE stride every named position wire is below `posB + posS*W`.  ⚠ FALSE at
    `posS = 0`, where the band is the single wire `posB` and `posB + 0*W = posB`. -/
theorem strideWires_lt (posB posS W w : Nat) (hps : 0 < posS)
    (hw : w ∈ strideWires posB posS W) : posB ≤ w ∧ w < posB + posS * W := by
  obtain ⟨m, hm, rfl⟩ := (mem_strideWires posB posS W w).mp hw
  have h1 : posS * (m + 1) ≤ posS * W := Nat.mul_le_mul_left posS hm
  have h2 : posS * (m + 1) = posS * m + posS := by ring
  omega

/-- ★ …so a wire OUTSIDE `[posB, posB + posS*W)` is named by no cell. -/
theorem not_mem_strideWires (posB posS W w : Nat) (hps : 0 < posS)
    (h : w < posB ∨ posB + posS * W ≤ w) : w ∉ strideWires posB posS W := by
  intro hw
  have := strideWires_lt posB posS W w hps hw
  omega

/-- cell `m` of the strided band carries bit `m` of the word.  `strideBit` is the resulting
    "does wire `w` carry a SET bit of `z`?" test — written as a `List.any` so that no division by
    a VARIABLE stride ever appears (`omega` cannot see through one). -/
def strideBit (posB posS W z w : Nat) : Bool :=
  (List.range W).any (fun m => (w == posB + posS * m) && Nat.testBit z m)

theorem strideBit_eq_true (posB posS W z w : Nat) :
    strideBit posB posS W z w = true ↔ ∃ m, m < W ∧ w = posB + posS * m ∧ Nat.testBit z m := by
  simp only [strideBit, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]

/-- ★★★★★ **THE READ AT A CELL.**  ⚠ `0 < posS` is what makes the cells DISTINCT. -/
theorem strideBit_at (posB posS W z j : Nat) (hps : 0 < posS) (hj : j < W) :
    strideBit posB posS W z (posB + posS * j) = Nat.testBit z j := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, hm, he, hb⟩ := (strideBit_eq_true posB posS W z _).mp h
    have : m = j := Nat.eq_of_mul_eq_mul_left hps (by omega)
    subst this; exact hb
  · exact (strideBit_eq_true posB posS W z _).mpr ⟨j, hj, rfl, h⟩

/-- ★★★★★ …and OFF the band nothing is carried. -/
theorem strideBit_off (posB posS W z w : Nat) (hw : w ∉ strideWires posB posS W) :
    strideBit posB posS W z w = false := by
  rcases hb : strideBit posB posS W z w with _ | _
  · rfl
  · obtain ⟨m, hm, he, -⟩ := (strideBit_eq_true posB posS W z w).mp hb
    exact absurd ((mem_strideWires posB posS W w).mpr ⟨m, hm, he⟩) hw

/-- ★ **CONTROL — AT `posS = 1` THIS IS THE CONTIGUOUS TEST.** -/
theorem strideBit_one (posB W z w : Nat) :
    strideBit posB 1 W z w = decide ((posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB)) := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, hm, he, hb⟩ := (strideBit_eq_true posB 1 W z w).mp h
    refine decide_eq_true ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show w - posB = m from by omega]; exact hb
  · have h' := of_decide_eq_true h
    exact (strideBit_eq_true posB 1 W z w).mpr ⟨w - posB, by omega, by omega, h'.2⟩

/-- the strided QROM write of the Nat word `z`: XOR the cell that carries each SET bit.
    ★ the `posS = 1` instance is `RealiserGeneric.xorBand` (§0a control below). -/
def xorStride (posB posS W z : Nat) (f : BasisFn) : BasisFn :=
  fun w => if strideBit posB posS W z w = true then !f w else f w

theorem xorStride_one (posB W z : Nat) : xorStride posB 1 W z = xorBand posB W z := by
  funext f w
  show (if strideBit posB 1 W z w = true then !f w else f w)
      = (if (posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB) then !f w else f w)
  rw [strideBit_one]
  by_cases h : (posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB)
  · rw [if_pos (decide_eq_true h), if_pos h]
  · rw [if_neg (by simp [h]), if_neg h]

/-- the leaf write family of an arbitrary Nat table, at an arbitrary stride. -/
def tableWordS (posB posS W : Nat) (T : Nat → Nat) : Nat → BasisFn → BasisFn :=
  fun wb => xorStride posB posS W (T wb)

theorem tableWordS_one (posB W : Nat) (T : Nat → Nat) :
    tableWordS posB 1 W T = tableWord posB W T := by
  funext wb; exact xorStride_one posB W (T wb)

/-! ## §0b ⚠ TARGET A, PIECE 1 — THE LEAF'S BASIS ACTION AT AN ARBITRARY STRIDE

`SegCohAssemble.leafMatG_basis` is stated under
`htgt : ∀ m < W . leafTgt posB posS segL segS m = posB + m`, which forces `posS = 1`.  At an
arbitrary stride the targets are `posB + posS*m` and the conclusion is the one below (the
`n = W` instance, which is the ONLY one anything downstream uses). -/

/-- ⚠ **THE FIRST ASSUMED PIECE.**  Kept as a named `def` so a Target A lemma can discharge it
    by name.  The three leading hypotheses are exactly `leafMatG_basis`'s own, with `htgt`
    replaced by its STRIDED form and `¬(posB ≤ ctl ∧ ctl < posB + W)` by `ctl ∉ strideWires`.
    §9a proves it at `posS = 1` from the shipped `leafMatG_basis`, so the bundle is SATISFIABLE
    and nothing below is vacuous. -/
def LeafActsStrided (dim W posB posS segL segS : Nat) : Prop :=
  ∀ (ctl z : Nat) (f : BasisFn),
    (∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m) →
    posB + posS * W ≤ dim → ctl < dim → ctl ∉ strideWires posB posS W →
    leafMatG dim W posB posS segL segS ctl z W * f_to_vec dim f
      = f_to_vec dim (fun w => if strideBit posB posS W z w = true
                                then xor (f w) (f ctl) else f w)

/-! ## §0c ⚠ TARGET A, PIECE 2 — THE LEAF IS INVISIBLE OFF THE STRIDED BAND -/

/-- ⚠ **THE SECOND ASSUMED PIECE.**  `SegCohAssemble.XCov_leafComG` at the STRIDED support set
    `S w := w ∉ strideWires posB posS W`.  §9b proves it at `posS = 1`. -/
def LeafXCovStrided (dim W posB posS segL segS : Nat) : Prop :=
  ∀ (w ct' z : Nat),
    (∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m) →
    posB + posS * W ≤ dim → w < dim → w ∉ strideWires posB posS W → ct' < dim →
    ct' ∉ strideWires posB posS W → w ≠ ct' →
    XCov dim w (leafComG dim W posB posS segL segS ct' z W)

/-! ## §1 THE DATA MAP AT AN ARBITRARY STRIDE — `LocalMap` AND `Blind`, WITH NO `htgt` -/

theorem LocalMap_xorStride (dim posB posS W z : Nat) : LocalMap dim (xorStride posB posS W z) := by
  intro f g hfg i hi
  show (if strideBit posB posS W z i = true then !f i else f i)
      = (if strideBit posB posS W z i = true then !g i else g i)
  rw [hfg i hi]

theorem Blind_xorStride (posB posS W z w : Nat) (hw : w ∉ strideWires posB posS W) :
    Blind (xorStride posB posS W z) w := by
  intro f x
  funext u
  show (if strideBit posB posS W z u = true then !(update f w x) u else (update f w x) u)
      = (update (fun v => if strideBit posB posS W z v = true then !f v else f v) w x) u
  by_cases hu : u = w
  · subst hu
    rw [if_neg (by rw [strideBit_off posB posS W z u hw]; exact Bool.false_ne_true),
      update_eq, update_eq]
  · rw [update_neq _ _ _ _ hu, update_neq _ _ _ _ hu]

theorem Blind_tableWordS (posB posS W : Nat) (T : Nat → Nat) :
    ∀ wb w, w ∉ strideWires posB posS W → Blind (tableWordS posB posS W T wb) w :=
  fun wb w hw => Blind_xorStride posB posS W (T wb) w hw

/-! ## §2 THE REALISER AT AN ARBITRARY STRIDE -/

/-- `SegCohAssemble.QopG` with the STRIDED data map at every depth.  ⚠ the depth-0 slot is the
    leaf's OWN matrix, exactly as there — that is what makes `hleafPure` dischargeable. -/
noncomputable def QopS (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat) :
    Nat → Nat → Nat → Square dim
  | 0,     ct', wb' => leafMatG dim W posB posS segL segS ct' (T wb') W
  | e + 1, ct', wb' => ctlMat dim ct' (wordMap addrB (tableWordS posB posS W T) (e + 1) wb')

/-- ★★★★★★ **THE LEAF'S MATRIX IS THE CONTROLLED STRIDED WRITE** — the strided
    `leafMatG_is_ctlMat`, from the ASSUMED §0b and nothing else. -/
theorem leafMatG_is_ctlMat_strided (dim W posB posS segL segS ctl z : Nat)
    (hA : LeafActsStrided dim W posB posS segL segS)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m)
    (hpos : posB + posS * W ≤ dim) (hctl : ctl < dim)
    (hne : ctl ∉ strideWires posB posS W) :
    leafMatG dim W posB posS segL segS ctl z W = ctlMat dim ctl (xorStride posB posS W z) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [hA ctl z f htgt hpos hctl hne,
    CtlOp_ctlMat dim ctl (xorStride posB posS W z) hctl (LocalMap_xorStride dim posB posS W z) f]
  refine f_to_vec_congr dim _ _ (fun i _ => ?_)
  show (if strideBit posB posS W z i = true then xor (f i) (f ctl) else f i)
      = (cond (f ctl) (xorStride posB posS W z f) f) i
  by_cases hct : f ctl = true
  · rw [hct, cond_true]
    show _ = (if strideBit posB posS W z i = true then !f i else f i)
    by_cases hin : strideBit posB posS W z i = true
    · rw [if_pos hin, if_pos hin, Bool.xor_true]
    · rw [if_neg hin, if_neg hin]
  · have hcf : f ctl = false := by simpa using hct
    rw [hcf, cond_false]
    by_cases hin : strideBit posB posS W z i = true
    · rw [if_pos hin, Bool.xor_false]
    · rw [if_neg hin]

/-- …and on the register `QopS` IS the generic realiser at EVERY depth. -/
theorem QopS_is_ctlMat (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat)
    (hA : LeafActsStrided dim W posB posS segL segS)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m)
    (hpos : posB + posS * W ≤ dim) :
    ∀ (e ct' wb' : Nat), ct' < dim → ct' ∉ strideWires posB posS W →
      QopS dim W posB posS segL segS addrB T e ct' wb'
        = ctlMat dim ct' (wordMap addrB (tableWordS posB posS W T) e wb')
  | 0,     ct', wb', hct, hne => by
      show leafMatG dim W posB posS segL segS ct' (T wb') W = _
      rw [leafMatG_is_ctlMat_strided dim W posB posS segL segS ct' (T wb') hA htgt hpos hct hne]
      rfl
  | _ + 1, _, _, _, _ => rfl

/-- ★ `segChan_run_gen`'s `hQop`, at an ARBITRARY stride. -/
theorem hQopS_holds (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat)
    (hA : LeafActsStrided dim W posB posS segL segS)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m)
    (hpos : posB + posS * W ≤ dim)
    (d : Nat) (haddr : ∀ j, j < d → addrB + j < dim) :
    ∀ e ct' wb', e ≤ d → ct' < dim → ct' ∉ strideWires posB posS W →
      CtlOp dim ct' (QopS dim W posB posS segL segS addrB T e ct' wb')
        (wordMap addrB (tableWordS posB posS W T) e wb') := by
  intro e ct' wb' he hct hne
  rw [QopS_is_ctlMat dim W posB posS segL segS addrB T hA htgt hpos e ct' wb' hct hne]
  exact CtlOp_ctlMat dim ct' _ hct
    (wordMap_local dim addrB (tableWordS posB posS W T)
      (fun wb => LocalMap_xorStride dim posB posS W (T wb)) e wb'
      (fun j hj => haddr j (by omega)))

/-! ## §3 ★★★★★★★ THE DEPTH-`d` RUN AT AN ARBITRARY STRIDE

⚠ WHICH OF `segChan_run_gen`'s 15 HYPOTHESES DEPEND ON THE **STRIDE** (as opposed to on the
layout ORDERING, which `SegCohGenLayout` §5b already answered)?

| hypothesis                        | stride-dependent? | how it moves                                   |
|-----------------------------------|-------------------|------------------------------------------------|
| `hword` (`Blind (word wb) w`)     | **YES**           | `Blind_tableWord` → `Blind_tableWordS`; the
                                                        support set becomes `∉ strideWires`      |
| `hleafPure`                       | NO                | `leafComG_pure` never mentions `posS`          |
| `hleafXCov`                       | **YES**           | TARGET A §0c                                   |
| `hQop`                            | **YES**           | through `leafMatG_is_ctlMat` — TARGET A §0b    |
| the six ORDER facts (1–6)         | NO                | pure `omega` on `addrB/ancB/posB/ct/cb/dim`    |
| `S ct`, `S (ancB+j)`, `S (addrB+j)`, `S r` | **YES**  | `¬(posB ≤ w ∧ w < posB+W)` → `w ∉ strideWires`;
                                                        `S ct` and `S r` need `0 < posS`         |
| `hanc`, `hrec`                    | NO                | about the INPUT STATE only                     |

★ SO: the ORDERING moves nothing; exactly the four `S`-facts, `hword`, `hleafXCov` and `hQop`
move — and only the first four of those need `0 < posS`.

⚠⚠ `0 < posS` IS LOAD-BEARING AND CANNOT BE DROPPED.  At `posS = 0` the band `strideWires posB 0 W`
is the SINGLE wire `posB` (repeated `W` times), so the ordered bound `posB + posS * W = posB ≤ ct`
no longer separates `ct` from it — and the leaf still emits one `CX` per set bit, all onto `posB`,
while the `ensures` names NO position wire at all.  §9e exhibits both halves of that collapse. -/

theorem segChanS_run (d W addrB ancB posB posS sl ss ct cb wb dim : Nat) (tv : ℕ → ℕ)
    (hA1 : LeafActsStrided dim W posB posS sl ss)
    (hA2 : LeafXCovStrided dim W posB posS sl ss)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hanc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v = v)
    (hrec : ∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v = v) :
    c_eval (segChanG dim addrB ancB (leafFamT dim W posB posS sl ss tv) d ct cb wb) (v * vᴴ)
      = mix dim (recBand cb d)
          (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
            ((QopS dim W posB posS sl ss addrB tv d ct wb * v)
              * (QopS dim W posB posS sl ss addrB tv d ct wb * v)ᴴ)) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hpd : posB + posS * W ≤ dim := by omega
  refine segChan_run_gen (dim := dim) (addrB := addrB) (ancB := ancB)
    (leaf := leafFamT dim W posB posS sl ss tv)
    (word := tableWordS posB posS W tv)
    (Qop := QopS dim W posB posS sl ss addrB tv)
    (S := fun w => w ∉ strideWires posB posS W)
    (fun wb' w hw => Blind_tableWordS posB posS W tv wb' w hw)
    (fun ct' wb' x => leafComG_pure dim W posB posS sl ss ct' (tv wb') W x)
    (fun w ct' wb' hw hS hct' hSc hne => hA2 w ct' (tv wb') htgt hpd hw hS hct' hSc hne)
    d ct cb wb v
    (fun e ct' wb' he _hle hct' hSc =>
      hQopS_holds dim W posB posS sl ss addrB tv hA1 htgt hpd d
        (fun j hj => by omega) e ct' wb' he hct' hSc)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (not_mem_strideWires posB posS W ct hps (Or.inr (by omega)))
    (fun j hj => not_mem_strideWires posB posS W _ hps (Or.inl (by omega)))
    (fun j hj => not_mem_strideWires posB posS W _ hps (Or.inl (by omega)))
    ?_ hanc hrec
  · intro r hr
    have hb := recBand_bounds cb d r hr
    exact not_mem_strideWires posB posS W r hps (Or.inr (by omega))

/-! ## §4 THE SPEC SIDE AT AN ARBITRARY STRIDE

★ the CONTEXT is `SegCohInclusion.segCtxAtGen` — the corpus's own thirteen-parameter context,
already used there for the inclusion, so nothing below is about a lookalike. -/

/-- …with the `Σ k` binder bound as well. -/
noncomputable def sCK (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) : Ctx :=
  (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g).withVar "k"
    ((j : Nat) : ℂ)

section Lookups
variable (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
  (jy ju : Nat) (g : ℕ → ℂ) (j : Nat)

theorem s_d : (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "d"
    = ((d:Nat):ℂ) := rfl
theorem s_W : (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "W"
    = ((W:Nat):ℂ) := rfl
theorem s_addrBase :
    (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "addrBase"
      = ((addrB:Nat):ℂ) := rfl
theorem s_ancBase :
    (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "ancBase"
      = ((ancB:Nat):ℂ) := rfl
theorem s_posBase :
    (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "posBase"
      = ((posB:Nat):ℂ) := rfl
theorem s_posStride :
    (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "posStride"
      = ((posS:Nat):ℂ) := rfl
theorem s_ctlW :
    (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "ctlW"
      = ((ct:Nat):ℂ) := rfl
theorem s_base :
    (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "base"
      = ((base:Nat):ℂ) := rfl
theorem s_tOff :
    (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "tOff"
      = ((tOff:Nat):ℂ) := rfl
theorem s_y : (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "y"
    = ((jy:Nat):ℂ) := rfl
theorem s_u : (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "u"
    = ((ju:Nat):ℂ) := rfl
theorem s_k : (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupVar "k"
    = ((j:Nat):ℂ) := rfl
theorem s_T : (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupArr "T"
    = tf := rfl
theorem s_alpha : (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j).lookupAmp "α"
    = g := rfl

/-! ### §4a THE FOUR BANDS — THREE CONTIGUOUS, ONE **STRIDED** -/

theorem s_addr_wires :
    Band.wires lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
        (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d")))
      = bandOf addrB d := by
  rw [gen_range_wires _ "addrBase" addrB d (s_addrBase ..) (s_d ..)]

theorem s_anc_wires :
    Band.wires lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
        (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))
      = bandOf ancB d := by
  rw [gen_range_wires _ "ancBase" ancB d (s_ancBase ..) (s_d ..)]

/-- ★★★★★ **THE POSITION BAND IS `strideWires posB posS W`** — `Corpus/Rail.lean`'s own notion,
    which at `posS = 1` is `bandOf posB W`.  ⚠ `0 < posS` is needed for the CELL COUNT. -/
theorem s_pos_wires (hps : 0 < posS) :
    Band.wires lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
        SegCohD2Run.posBand
      = strideWires posB posS W :=
  gen_pos_wires _ posB posS W hps (s_posBase ..) (s_posStride ..) (s_W ..)

theorem s_ctl_wires :
    Band.wires lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
        (Band.one .q (.var "ctlW"))
      = bandOf ct 1 :=
  gen_ctl_wires _ ct (s_ctlW ..)

end Lookups

/-! ### §4b THE BASIS ASSIGNMENT A `wrapW e` WRITES, AT A STRIDED POSITION BAND -/

/-- the value the strided position write leaves on wire `w`. -/
def strideRead (posB posS W v w : Nat) : Bool :=
  writeBits (strideWires posB posS W) v (fun _ => false) w

theorem strideRead_at (posB posS W v m : Nat) (hps : 0 < posS) (hm : m < W) :
    strideRead posB posS W v (posB + posS * m) = Nat.testBit v m :=
  writeBits_stride_at posB posS v hps W _ m hm

theorem strideRead_off (posB posS W v w : Nat) (hw : w ∉ strideWires posB posS W) :
    strideRead posB posS W v w = false :=
  writeBits_stride_off posB posS v W _ w
    (fun i hi hc => hw ((mem_strideWires posB posS W w).mpr ⟨i, hi, hc⟩))

/-- address `av` on `[addrB, addrB+d)`, word `pv` on the STRIDED cells
    `posB, posB+posS, …, posB+posS*(W-1)`, ancillas `|0⟩` on `[ancB, ancB+d)`, control `cv` on the
    single wire `ct`, everything else `|0⟩`.  ⚠ written in the writer's PRIORITY order
    (`ctl > anc > pos > addr`, later wins), so no separation hypothesis is needed for it to be
    the assignment the writer really produces. -/
def sBasisAt (d W addrB ancB posB posS ct av pv cv : Nat) : BasisFn := fun i =>
  if i = ct then Nat.testBit cv 0
  else if ancB ≤ i ∧ i < ancB + d then false
  else if i ∈ strideWires posB posS W then strideRead posB posS W pv i
  else if addrB ≤ i ∧ i < addrB + d then Nat.testBit av (i - addrB)
  else false

section Basis
variable (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
  (jy ju : Nat) (g : ℕ → ℂ) (j : Nat)

theorem s_wrapW_basis (hps : 0 < posS) (e : SExpr) (i : Nat) :
    basisOf lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
        (SegCohD2Run.wrapW e) (fun _ => false) i
      = sBasisAt d W addrB ancB posB posS ct j
          (toN (SExpr.evalF lkDefs 64
            (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j) e)) ju i := by
  have hkv : toN (SExpr.evalF lkDefs 64
      (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "k"))
      = j := by simp only [SExpr.evalF, s_k]; exact toN_natCast j
  have huv : toN (SExpr.evalF lkDefs 64
      (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "u"))
      = ju := by simp only [SExpr.evalF, s_u]; exact toN_natCast ju
  simp only [SegCohD2Run.wrapW, basisOf, s_addr_wires, s_pos_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ hps, s_anc_wires, s_ctl_wires, hkv, huv]
  by_cases hct : i = ct
  · subst hct
    rw [writeBits_bandOf_hit' i 1 ju i ⟨by omega, by omega⟩]
    simp [sBasisAt]
  · rw [writeBits_bandOf_miss ct 1 ju i _ (by omega)]
    by_cases hanc : ancB ≤ i ∧ i < ancB + d
    · rw [foldConst_mem false (bandOf ancB d) _ i ((mem_bandOf ancB d i).mpr hanc)]
      simp only [sBasisAt, if_neg hct, if_pos hanc]
    · rw [foldConst_notMem false (bandOf ancB d) _ i
        (fun hm => hanc ((mem_bandOf ancB d i).mp hm))]
      by_cases hpos : i ∈ strideWires posB posS W
      · obtain ⟨m, hm, hie⟩ := (mem_strideWires posB posS W i).mp hpos
        subst hie
        rw [writeBits_stride_at posB posS _ hps W _ m hm]
        simp only [sBasisAt, if_neg hct, if_neg hanc, if_pos hpos]
        rw [strideRead_at posB posS W _ m hps hm]
      · rw [writeBits_stride_off posB posS _ W _ i
          (fun m hm hc => hpos ((mem_strideWires posB posS W i).mpr ⟨m, hm, hc⟩))]
        by_cases hadr : addrB ≤ i ∧ i < addrB + d
        · rw [writeBits_bandOf_hit' addrB d j i hadr]
          simp only [sBasisAt, if_neg hct, if_neg hanc, if_neg hpos, if_pos hadr]
        · rw [writeBits_bandOf_miss addrB d j i _ hadr]
          simp only [sBasisAt, if_neg hct, if_neg hanc, if_neg hpos, if_neg hadr]

end Basis

/-! ### §4c THE BAND READS OF `sBasisAt`, UNDER THE SEPARATION HYPOTHESES -/

theorem sBasisAt_ctl (d W addrB ancB posB posS ct av pv cv : Nat) :
    sBasisAt d W addrB ancB posB posS ct av pv cv ct = Nat.testBit cv 0 := by
  unfold sBasisAt; rw [if_pos rfl]

theorem sBasisAt_pos (d W addrB ancB posB posS ct av pv cv m : Nat) (hps : 0 < posS)
    (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct) (hm : m < W) :
    sBasisAt d W addrB ancB posB posS ct av pv cv (posB + posS * m) = Nat.testBit pv m := by
  have hmem : posB + posS * m ∈ strideWires posB posS W := mem_strideWires_at posB posS W m hm
  have hlt := strideWires_lt posB posS W _ hps hmem
  unfold sBasisAt
  rw [if_neg (by omega), if_neg (by omega), if_pos hmem, strideRead_at posB posS W pv m hps hm]

theorem sBasisAt_addr (d W addrB ancB posB posS ct av pv cv i : Nat) (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct) (hi : i < d) :
    sBasisAt d W addrB ancB posB posS ct av pv cv (addrB + i) = Nat.testBit av i := by
  have hoff : addrB + i ∉ strideWires posB posS W :=
    not_mem_strideWires posB posS W _ hps (Or.inl (by omega))
  unfold sBasisAt
  rw [if_neg (by omega), if_neg (by omega), if_neg hoff, if_pos (by omega)]
  congr 1
  omega

theorem sBasisAt_off_pos (d W addrB ancB posB posS ct av pv pv' cv i : Nat)
    (h : i ∉ strideWires posB posS W) :
    sBasisAt d W addrB ancB posB posS ct av pv cv i
      = sBasisAt d W addrB ancB posB posS ct av pv' cv i := by
  unfold sBasisAt
  by_cases h1 : i = ct
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : ancB ≤ i ∧ i < ancB + d
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h, if_neg h]

theorem sBasisAt_eq_false (d W addrB ancB posB posS ct av pv cv i : Nat)
    (h1 : i ≠ ct) (h2 : i ∉ strideWires posB posS W) (h3 : ¬(addrB ≤ i ∧ i < addrB + d)) :
    sBasisAt d W addrB ancB posB posS ct av pv cv i = false := by
  unfold sBasisAt
  rw [if_neg h1]
  by_cases ha : ancB ≤ i ∧ i < ancB + d
  · rw [if_pos ha]
  · rw [if_neg ha, if_neg h2, if_neg h3]

/-! ### §4d THE SPEC STATES AT AN ARBITRARY STRIDE AND AN ARBITRARY Nat-VALUED TABLE

⚠ The table index is `T[tOff + base + k]`, exactly as the parse spells it. -/

section Assembly
variable (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
  (jy ju : Nat) (g : ℕ → ℂ)

theorem s_nK :
    toN (SExpr.evalF lkDefs 64
      (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
      ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 ^ d := by
  simp only [SExpr.evalF,
    show (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g).lookupVar "d"
      = ((d:Nat):ℂ) from rfl]
  exact toN_pow2 d

theorem s_alphaCoef (j : Nat) :
    SExpr.evalF lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
      (SExpr.amp "α" (.var "k")) = g j := by
  simp only [SExpr.evalF, s_k, toN_natCast, s_alpha]

theorem s_yE_val (j : Nat) :
    toN (SExpr.evalF lkDefs 64
      (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
      (SExpr.var "y")) = jy := by
  simp only [SExpr.evalF, s_y]
  exact toN_natCast jy

/-- ★★★★★★ **`xorLow(W, y, u·T[tOff+base+k])` AT AN ARBITRARY STRIDE.**  ⚠ `W + 2 ≤ 64` is the
    evaluator's FUEL BOUND; the stride never enters an `SExpr`. -/
theorem s_xorE_val (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) (j : Nat) :
    toN (SExpr.evalF lkDefs 64
        (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j) SegCohD2Run.xorE)
      = xorLowN W jy (ju * tv (tOff + base + j)) := by
  have hWv : SExpr.evalF lkDefs 63
      (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "W")
      = ((W:Nat):ℂ) := by simp only [SExpr.evalF, s_W]
  have hyv : SExpr.evalF lkDefs 63
      (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "y")
      = ((jy:Nat):ℂ) := by simp only [SExpr.evalF, s_y]
  have harg : SExpr.evalF lkDefs 63
      (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
      (SExpr.mul (.var "u")
        (SExpr.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "k"))))
      = ((ju * tv (tOff + base + j) : Nat):ℂ) := by
    simp only [SExpr.evalF, s_u, s_tOff, s_base, s_k, cast_add, toN_natCast, s_T]
    rw [htf (tOff + base + j), cast_mul]
  have htop : SExpr.evalF lkDefs 64
      (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j) SegCohD2Run.xorE
      = ((xorLowN W jy (ju * tv (tOff + base + j)) : Nat):ℂ) :=
    xorLow_app_of_body W 63 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
      _ _ _ jy (ju * tv (tOff + base + j)) hWv hyv harg
      (fun c2 h1 h2 h3 => xorLow_body W 63 (by omega) c2 jy (ju * tv (tOff + base + j)) h1 h2 h3)
  rw [htop]
  exact toN_natCast _

theorem s_preBasis_eq (hps : 0 < posS) (j : Nat) :
    basisOf lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
        SegCohD2Run.preW (fun _ => false)
      = sBasisAt d W addrB ancB posB posS ct j jy ju :=
  funext (fun i => by
    rw [SegCohD2Run.preW,
      s_wrapW_basis d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j hps,
      s_yE_val])

theorem s_postBasis_eq (hps : 0 < posS) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (j : Nat) :
    basisOf lkDefs 64 (sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j)
        SegCohD2Run.postW (fun _ => false)
      = sBasisAt d W addrB ancB posB posS ct j
          (xorLowN W jy (ju * tv (tOff + base + j))) ju :=
  funext (fun i => by
    rw [SegCohD2Run.postW,
      s_wrapW_basis d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j hps,
      s_xorE_val d W addrB ancB posB posS sl ss ct base tOff cb dim tf tv jy ju g htf hW j])

/-- the `assumes` state, normalised: `Σ_{k<2^d} α(k) · |k⟩|y⟩|0⟩|u⟩`. -/
theorem s_inVec_nf (hps : 0 < posS) :
    Assertion.toVec lkDefs 64
        (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
      = ((List.range (2^d)).map
          (fun j => g j • f_to_vec dim (sBasisAt d W addrB ancB posB posS ct j jy ju))).sum := by
  rw [Assertion.toVec, SegCohD2.lkSegPre_ket, SegCohD2Run.preKet_pin,
    SegCohD2Run.toVec_sumBasis lkDefs 64
      (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g) dim "k" _ "α" _
      SegCohD2Run.preW SegCohD2Run.preW_isBasis (2^d)
      (s_nK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [show (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g).withVar "k"
      ((j:Nat):ℂ) = sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j from rfl,
    s_alphaCoef, s_preBasis_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hps, mul_one]

/-- the `ensures` state, normalised — the STRIDED cells carry `xorLow(W, y, u·T[tOff+base+k])`. -/
theorem s_outVec_nf (hps : 0 < posS) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    Ket.toVec lkDefs 64
        (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g) dim lkSegKet
      = ((List.range (2^d)).map
          (fun j => g j • f_to_vec dim
            (sBasisAt d W addrB ancB posB posS ct j
              (xorLowN W jy (ju * tv (tOff + base + j))) ju))).sum := by
  rw [SegCohD2Run.postKet_pin,
    SegCohD2Run.toVec_sumBasis lkDefs 64
      (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g) dim "k" _ "α" _
      SegCohD2Run.postW SegCohD2Run.postW_isBasis (2^d)
      (s_nK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [show (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g).withVar "k"
      ((j:Nat):ℂ) = sCK d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g j from rfl,
    s_alphaCoef,
    s_postBasis_eq d W addrB ancB posB posS sl ss ct base tOff cb dim tf tv jy ju g hps htf hW,
    mul_one]

/-- ★ **THE `assumes` STATE IS CLEAN OFF THE NAMED BANDS** — at an arbitrary stride. -/
theorem s_inVec_supp (hps : 0 < posS) (w : Nat) (hw : w < dim) (h1 : w ≠ ct)
    (h2 : w ∉ strideWires posB posS W) (h3 : ¬(addrB ≤ w ∧ w < addrB + d)) :
    BaseUCom.proj w dim false
        * Assertion.toVec lkDefs 64
            (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
            dim lkSegPre
      = Assertion.toVec lkDefs 64
          (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
          dim lkSegPre := by
  rw [s_inVec_nf d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g hps]
  exact proj_false_mapG dim w hw _ _ _
    (fun j _ => sBasisAt_eq_false d W addrB ancB posB posS ct j jy ju w h1 h2 h3)

end Assembly

/-! ## §5 ★★★★★★★ THE REALISER MOVES TERM `k` BY **ITS OWN** TABLE ROW, AT AN ARBITRARY STRIDE

★ `SegCohGenLayout` factors this through `cxFold` (`g_segTerm_is_cxFold` then `g_QopG_term`).  At a
strided band `cxFold` is the WRONG intermediate — it is a fold over `pb + m` — so the two steps are
done in ONE here, straight off `ctlMat`'s basis action.  No strided `cxFold` is needed anywhere.

⚠ `u < 2` IS LOAD-BEARING at exactly one place: `mul_testBit_of_lt_two`.  The ctl band is the ONE
wire `ctlW`, so the circuit can only ever see `testBit u 0`. -/

theorem s_QopS_term (d W addrB ancB posB posS sl ss ct wb dim : Nat) (tv : ℕ → ℕ)
    (hA1 : LeafActsStrided dim W posB posS sl ss)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct) (hcd : ct < dim)
    (jy ju : Nat) (hju : ju < 2) (j : Nat) (hj : j < 2 ^ d) :
    QopS dim W posB posS sl ss addrB tv d ct wb
        * f_to_vec dim (sBasisAt d W addrB ancB posB posS ct j jy ju)
      = f_to_vec dim (sBasisAt d W addrB ancB posB posS ct j
          (xorLowN W jy (ju * tv (wb + j))) ju) := by
  have hpd : posB + posS * W ≤ dim := by omega
  have hctOff : ct ∉ strideWires posB posS W :=
    not_mem_strideWires posB posS W ct hps (Or.inr (by omega))
  have hdisp : wordMap addrB (tableWordS posB posS W tv) d wb
        (sBasisAt d W addrB ancB posB posS ct j jy ju)
      = xorStride posB posS W (tv (wb + j)) (sBasisAt d W addrB ancB posB posS ct j jy ju) := by
    rw [wordMap_addrVal addrB (tableWordS posB posS W tv) d wb
        (sBasisAt d W addrB ancB posB posS ct j jy ju),
      addrVal_of_testBit addrB (sBasisAt d W addrB ancB posB posS ct j jy ju) d j
        (fun i hi => sBasisAt_addr d W addrB ancB posB posS ct j jy ju i hps haa hap hpc hi),
      Nat.mod_eq_of_lt hj]
    rfl
  rw [QopS_is_ctlMat dim W posB posS sl ss addrB tv hA1 htgt hpd d ct wb (by omega) hctOff,
    CtlOp_ctlMat dim ct _ (by omega)
      (wordMap_local dim addrB (tableWordS posB posS W tv)
        (fun wb' => LocalMap_xorStride dim posB posS W (tv wb')) d wb
        (fun i hi => by omega)) (sBasisAt d W addrB ancB posB posS ct j jy ju),
    sBasisAt_ctl, hdisp]
  refine f_to_vec_congr _ _ _ (fun i _ => ?_)
  by_cases hin : i ∈ strideWires posB posS W
  · obtain ⟨m, hm, hie⟩ := (mem_strideWires posB posS W i).mp hin
    subst hie
    have hf : sBasisAt d W addrB ancB posB posS ct j jy ju (posB + posS * m)
        = Nat.testBit jy m :=
      sBasisAt_pos d W addrB ancB posB posS ct j jy ju m hps hap hpc hm
    rw [sBasisAt_pos d W addrB ancB posB posS ct j (xorLowN W jy (ju * tv (wb + j))) ju m
        hps hap hpc hm,
      xorLowN_testBit, decide_eq_true hm, Bool.true_and,
      mul_testBit_of_lt_two ju (tv (wb + j)) m hju]
    by_cases hu : Nat.testBit ju 0 = true
    · rw [hu, cond_true, Bool.and_true]
      show (if strideBit posB posS W (tv (wb + j)) (posB + posS * m) = true
              then !(sBasisAt d W addrB ancB posB posS ct j jy ju (posB + posS * m))
              else sBasisAt d W addrB ancB posB posS ct j jy ju (posB + posS * m)) = _
      rw [strideBit_at posB posS W (tv (wb + j)) m hps hm, hf]
      by_cases hb : Nat.testBit (tv (wb + j)) m = true
      · rw [if_pos hb, hb, Bool.xor_true]
      · have hb' : Nat.testBit (tv (wb + j)) m = false := by simpa using hb
        rw [if_neg hb, hb', Bool.xor_false]
    · have hu' : Nat.testBit ju 0 = false := by simpa using hu
      rw [hu', cond_false, Bool.and_false, Bool.xor_false, hf]
  · have hoff := sBasisAt_off_pos d W addrB ancB posB posS ct j
      (xorLowN W jy (ju * tv (wb + j))) jy ju i hin
    rw [hoff]
    by_cases hu : Nat.testBit ju 0 = true
    · rw [hu, cond_true]
      show (if strideBit posB posS W (tv (wb + j)) i = true
              then !(sBasisAt d W addrB ancB posB posS ct j jy ju i)
              else sBasisAt d W addrB ancB posB posS ct j jy ju i) = _
      rw [if_neg (by rw [strideBit_off posB posS W (tv (wb + j)) i hin]
                     exact Bool.false_ne_true)]
    · have hu' : Nat.testBit ju 0 = false := by simpa using hu
      rw [hu', cond_false]

/-- ★★★★★★★ **…SO THE REALISER CARRIES THE WHOLE `assumes` TO THE WHOLE `ensures`**, at an
    arbitrary stride, an arbitrary separated layout, a symbolic depth and an ARBITRARY table. -/
theorem s_QopS_inVec_is_outVec (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (hA1 : LeafActsStrided dim W posB posS sl ss)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct) (hcd : ct < dim)
    (jy ju : Nat) (hju : ju < 2) (g : ℕ → ℂ) :
    QopS dim W posB posS sl ss addrB tv d ct (tOff + base)
        * Assertion.toVec lkDefs 64
            (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
            dim lkSegPre
      = Ket.toVec lkDefs 64
          (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
          dim lkSegKet := by
  rw [s_inVec_nf d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g hps, mul_map_sum,
    s_outVec_nf d W addrB ancB posB posS sl ss ct base tOff cb dim tf tv jy ju g hps htf hW]
  refine congrArg List.sum (List.map_congr_left (fun j hj => ?_))
  rw [s_QopS_term d W addrB ancB posB posS sl ss ct (tOff + base) dim tv hA1 htgt hps haa hap hpc
    hcd jy ju hju j (List.mem_range.mp hj)]

/-! ## §6 ★★★★★★★ THE RESIDUAL `SegCohInclusion` CONSUMES, DISCHARGED AT AN ARBITRARY STRIDE

`SegCohInclusion.lkSegResidualGen` is stated at ARBITRARY `posStride` already — it is the
`SegCohInclusion.lkSeg_row_at_a_general_layout_of_residual` bridge's own hypothesis.  §6 proves it. -/

theorem lkSegResidualGen_holds_at_an_arbitrary_stride
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (hA1 : LeafActsStrided dim W posB posS sl ss)
    (hA2 : LeafXCovStrided dim W posB posS sl ss)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : ∀ ρ, c_eval C ρ
        = c_eval (segChanG dim addrB ancB (leafFamT dim W posB posS sl ss tv)
            d ct cb (tOff + base)) ρ) :
    lkSegResidualGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf C := by
  intro jy hjy ju hju g
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hanc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false
        * Assertion.toVec lkDefs 64
            (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
            dim lkSegPre
      = Assertion.toVec lkDefs 64
          (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
          dim lkSegPre :=
    fun j hj => s_inVec_supp d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g hps
      (ancB + j) (by omega) (by omega)
      (not_mem_strideWires posB posS W _ hps (Or.inl (by omega))) (by omega)
  have hrec : ∀ r ∈ recBand cb d, BaseUCom.proj r dim false
        * Assertion.toVec lkDefs 64
            (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
            dim lkSegPre
      = Assertion.toVec lkDefs 64
          (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
          dim lkSegPre := by
    intro r hr
    have hb := recBand_bounds cb d r hr
    exact s_inVec_supp d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g hps r
      (by omega) (by omega)
      (not_mem_strideWires posB posS W r hps (Or.inr (by omega))) (by omega)
  rw [hC, segChanS_run d W addrB ancB posB posS sl ss ct cb (tOff + base) dim tv hA1 hA2 hps
      haa hap hpc hcc hcd htgt _ hanc hrec,
    s_QopS_inVec_is_outVec d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf htf hW
      hA1 htgt hps haa hap hpc (by omega) jy ju hju g]
  rfl

/-! ## §7 ★★★★★★★ **THE `unaryQROMSegCoh` ROW AT AN ARBITRARY `posStride`** -/

/-- ★★★★★★★ **THE SEGMENT ROW AT A SEPARATED LAYOUT AND AN ARBITRARY POSITIVE `posStride`**,
    generic in the depth `d`, the word width `W` (up to the evaluator's fuel), the FOUR band bases,
    BOTH segment slack parameters, the control wire, the table offsets, the record base, `dim` and
    an ARBITRARY Nat-valued table — with the channel the REAL lowering of `40_Lookup.prog`'s own
    body (`segChanG_is_the_lowering_at_generic` carries NO hypothesis and is already generic in all
    thirteen parameters, `posStride` included).

    ⚠ Assumes TARGET A (§0b, §0c) and `0 < posStride`; everything else is proved here. -/
theorem lkSeg_row_at_an_arbitrary_stride
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ) (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64)
    (hA1 : LeafActsStrided dim W posB posS sl ss)
    (hA2 : LeafXCovStrided dim W posB posS sl ss)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64
      (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C := by
  obtain ⟨C', hC', hCe⟩ := segChanG_is_the_lowering_at_generic (aenvOf tv) extra d W addrB ancB
    posB posS sl ss ct base tOff cb dim
  have hCC : C' = C := Option.some.inj (hC'.symm.trans hC)
  rw [hCC] at hCe
  have hCe' : ∀ ρ, c_eval C ρ
      = c_eval (segChanG dim addrB ancB (leafFamT dim W posB posS sl ss tv)
          d ct cb (tOff + base)) ρ := hCe
  exact lkSeg_row_at_a_general_layout_of_residual d W addrB ancB posB posS sl ss ct base tOff cb
    dim tf haa hap hpc hcc hcd C
    (lkSegResidualGen_holds_at_an_arbitrary_stride d W addrB ancB posB posS sl ss ct base tOff cb
      dim tf tv htf hW hA1 hA2 hps haa hap hpc hcc hcd htgt C hCe')

/-! ## §8 ★★★★★★★ ALL THREE `40_Lookup.prog` ROWS AT AN ARBITRARY `posStride`

`SegToCoh.lkCoh_row_of_lkSeg_row_generic` and `SegToCoh.lookup_row_of_lkSeg_row_generic` are
generic in `c : Ctx` and `dim` and mention no band at all, so they carry the segment row to the
other two rows with NO stride content added. -/

/-- the `htgt` the CALLER supplies: `unaryQROMCoh` passes `segLen := W`, `segStride := 0`, and at
    those arguments `leafTgt` IS `posBase + posStride*m` — at every stride. -/
theorem htgt_at_segLen_W (posB posS W : Nat) :
    ∀ m, m < W → leafTgt posB posS W 0 m = posB + posS * m := by
  intro m hm
  show posB + 0 * (m / W) + posS * (m % W) = posB + posS * m
  rw [Nat.mod_eq_of_lt hm, Nat.zero_mul, Nat.add_zero]

/-- ★★★★★★★ **THE THREE ROWS, GENERIC IN THE FOUR BAND BASES, THE STRIDE, BOTH SEGMENT SLACK
    PARAMETERS, THE CONTROL WIRE, THE RECORD BASE, THE DIMENSION, THE DEPTH, THE WORD WIDTH AND
    THE TABLE.**

⚠ THE `lookup` ROW — AND ONLY IT — ADDITIONALLY NEEDS `tOff = base = 0`:
`SegToCoh.lookup_row_of_lkSeg_row_generic` reads those two scalars off the caller's `Ctx`.  The
`unaryQROMSegCoh` and `unaryQROMCoh` rows carry no such restriction — §7 is stated at arbitrary
`base`/`tOff`. -/
theorem all_three_rows_at_an_arbitrary_stride
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct cb dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64)
    (hA1 : LeafActsStrided dim W posB posS sl ss)
    (hA2 : LeafXCovStrided dim W posB posS sl ss)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct 0 0 cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct 0 0 cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64
        (segCtxGen d W addrB ancB posB posS sl ss ct 0 0 cb dim tf) dim C
      ∧ specTriple lkCohReq lkDefs 64
          (segCtxGen d W addrB ancB posB posS sl ss ct 0 0 cb dim tf) dim C
      ∧ specTriple lkLookupReq lkDefs 64
          (segCtxGen d W addrB ancB posB posS sl ss ct 0 0 cb dim tf) dim
          (Com.useq (Com.embedU (BaseUCom.X ct)) C) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hseg := lkSeg_row_at_an_arbitrary_stride extra d W addrB ancB posB posS sl ss ct 0 0 cb dim
    tv tf htf hW hA1 hA2 hps haa hap hpc hcc hcd htgt C hC
  refine ⟨hseg, ?_, ?_⟩
  · exact FormalRV.QParamSpec.CorpusLookup.SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64 dim
      _ C FormalRV.QParamSpec.CorpusLookup.SegToCoh.lkDefs_u_fresh (by norm_num) hseg
  · exact FormalRV.QParamSpec.CorpusLookup.SegToCoh.lookup_row_of_lkSeg_row_generic lkDefs 64 dim
      ct _ C FormalRV.QParamSpec.CorpusLookup.SegToCoh.lkDefs_u_fresh (by norm_num) (by omega)
      (toN_natCast ct) Nat.cast_zero Nat.cast_zero hseg

/-! ## §8b ★★★★★★★ …AND THE `lookup` ROW ABOUT `lkProgC`'s **OWN** `toBaseCom`

`LookupChannel.lkupC_split_at_a_general_layout` is already stated at an ARBITRARY `posStride` (it
is a `rfl` peel plus `segB_lowering_gen`, neither of which mentions the layout).  Chaining it with
§6 gives `LookupChannel.lookup_row_generic_against_its_own_lowering`'s SHAPE at arbitrary stride:
the `= some C` is about the parse of the `program lookup` block, not about a hand-built channel.

⚠ The PROGRAM pins `segLen = W`, `segStride = 0`, `base = tOff = 0` and `cb = ctlW + 1` (the reader
injects the last one), so those four are not free here — the stride, the four band bases, the
control wire, `dim`, `d`, `W` and the table are. -/
theorem lookup_row_at_an_arbitrary_stride_against_its_own_lowering
    (extra : VarEnv) (d W addrB ancB posB posS ct dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64)
    (hA1 : LeafActsStrided dim W posB posS W 0)
    (hA2 : LeafXCovStrided dim W posB posS W 0)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcd : ct + 1 + 2 ^ d ≤ dim + 1) :
    ∃ C : BaseCom dim,
      (elabAt lkGadgets (aenvOf tv) (6 * d + 10)
          (LookupChannel.lkProgEnv extra d W addrB ancB posB posS ct) lkProgC).toBaseCom
          (aenvOf tv) dim (LookupChannel.lkProgEnv extra d W addrB ancB posB posS ct) 0 = some C
        ∧ specTriple lkLookupReq lkDefs 64
            (segCtxGen d W addrB ancB posB posS W 0 ct 0 0 (ct + 1) dim tf) dim C := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  obtain ⟨C, -, hprog, hCe⟩ :=
    LookupChannel.lkupC_split_at_a_general_layout extra d W addrB ancB posB posS ct dim tv
  refine ⟨Com.useq (Com.embedU (BaseUCom.X ct)) C, hprog, ?_⟩
  have hseg : specTriple lkSegReq lkDefs 64
      (segCtxGen d W addrB ancB posB posS W 0 ct 0 0 (ct + 1) dim tf) dim C :=
    lkSeg_row_at_a_general_layout_of_residual d W addrB ancB posB posS W 0 ct 0 0 (ct + 1) dim tf
      haa hap hpc (by omega) hcd C
      (lkSegResidualGen_holds_at_an_arbitrary_stride d W addrB ancB posB posS W 0 ct 0 0 (ct + 1)
        dim tf tv htf hW hA1 hA2 hps haa hap hpc (by omega) hcd (htgt_at_segLen_W posB posS W)
        C hCe)
  exact FormalRV.QParamSpec.CorpusLookup.SegToCoh.lookup_row_of_lkSeg_row_generic lkDefs 64 dim
    ct _ C FormalRV.QParamSpec.CorpusLookup.SegToCoh.lkDefs_u_fresh (by norm_num) (by omega)
    (toN_natCast ct) Nat.cast_zero Nat.cast_zero hseg

/-! ## §9 ⚠⚠ THE CONTROLS

§9a/§9b: the two ASSUMED pieces are THEOREMS at `posStride = 1`, so the hypothesis bundle is
SATISFIABLE and §3–§8 are not vacuous.  §9c: the whole assembly SUBSUMES `SegCohGenLayout` — it
reproves `SegCohAssemble.lkSeg_row_at_a_general_separated_layout` verbatim.  §9d: it FIRES at
`posStride = 2`, at a gapped layout, against a non-constant table. -/

theorem mem_strideWires_one (posB W w : Nat) :
    w ∈ strideWires posB 1 W ↔ (posB ≤ w ∧ w < posB + W) := by
  rw [mem_strideWires]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro h; exact ⟨w - posB, by omega, by omega⟩

theorem strideBit_one_iff (posB W z w : Nat) :
    strideBit posB 1 W z w = true ↔ ((posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB)) := by
  rw [strideBit_eq_true]
  constructor
  · rintro ⟨m, hm, rfl, hb⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show posB + 1 * m - posB = m from by omega]; exact hb
  · rintro ⟨⟨h1, h2⟩, hb⟩; exact ⟨w - posB, by omega, by omega, hb⟩

/-! ### §9a THE FIRST ASSUMED PIECE IS A THEOREM AT `posStride = 1` -/

theorem leafActsStrided_at_stride_one (dim W posB sl ss : Nat) :
    LeafActsStrided dim W posB 1 sl ss := by
  intro ctl z f htgt hpos hctl hne
  have htgt' : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + m := fun m hm => by
    rw [htgt m hm]; omega
  have hpos' : posB + W ≤ dim := by omega
  have hne' : ¬(posB ≤ ctl ∧ ctl < posB + W) :=
    fun h => hne ((mem_strideWires_one posB W ctl).mpr h)
  rw [leafMatG_basis dim W posB 1 sl ss ctl z hctl hpos' hne' htgt' W le_rfl f]
  refine f_to_vec_congr dim _ _ (fun i _ => ?_)
  by_cases h : (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB)
  · rw [if_pos ⟨h.1, by omega, h.2⟩, if_pos ((strideBit_one_iff posB W z i).mpr h)]
  · rw [if_neg (fun hc => h ⟨hc.1, hc.2.2⟩),
      if_neg (fun hc => h ((strideBit_one_iff posB W z i).mp hc))]

/-! ### §9b …AND SO IS THE SECOND -/

theorem leafXCovStrided_at_stride_one (dim W posB sl ss : Nat) :
    LeafXCovStrided dim W posB 1 sl ss := by
  intro w ct' z htgt hpos hw hS hct hSc hne
  have htgt' : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + m := fun m hm => by
    rw [htgt m hm]; omega
  exact XCov_leafComG dim W posB 1 sl ss (by omega) htgt' w ct' z hw
    (fun h => hS ((mem_strideWires_one posB W w).mpr h)) hct
    (fun h => hSc ((mem_strideWires_one posB W ct').mpr h)) hne W le_rfl

/-! ### §9c ★★★★★★★ THE ASSEMBLY SUBSUMES `SegCohGenLayout` -/

/-- ★★★★★★★ **THE STRIDE ASSEMBLY REPROVES `SegCohAssemble`'s RESIDUAL VERBATIM.**  So §7 is a
    strict generalisation of `SegCohGenLayout.lkSeg_row_at_a_general_separated_layout_holds`, not a
    differently-shaped statement that happens to compile. -/
theorem general_separated_layout_via_the_stride_assembly :
    SegCohAssemble.lkSeg_row_at_a_general_separated_layout := by
  intro extra d W addrB ancB posB sl ss ct base tOff cb dim tv tf htf hW _hW1
    haa hap hpc hcc hcd htgt C hC
  have htgt' : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + 1 * m := fun m hm => by
    rw [htgt m hm]; omega
  have hpc' : posB + 1 * W ≤ ct := by omega
  exact lkSeg_row_at_an_arbitrary_stride extra d W addrB ancB posB 1 sl ss ct base tOff cb dim
    tv tf htf hW (leafActsStrided_at_stride_one dim W posB sl ss)
    (leafXCovStrided_at_stride_one dim W posB sl ss) (by norm_num)
    haa hap hpc' hcc hcd htgt' C hC

/-! ### §9d ⚠⚠ ANTI-VACUITY — THE ASSEMBLY FIRES **OFF** THE CONTIGUOUS POINT

`d = 1`, `W = 2`, `addrBase = 0`, `ancBase = 2`, `posBase = 5`, **`posStride = 2`**, `segLen = 2`,
`segStride = 0`, `ctlW = 12`, `cb = 14`, `dim = 16`, `T = tvNC` (non-constant).
The position band is `{5, 7}` — wire `6` is a GAP *inside* it — and every band is separated by a
further gap (`1`; `3, 4`; `8 … 11`; `13`). -/

/-- ★ the position band at this point is STRIDED, not contiguous: it misses wire `6`, which
    `bandOf 5 2` contains.  So the instance really is off `SegCohGenLayout`'s pin. -/
theorem the_position_band_is_strided_not_contiguous :
    strideWires 5 2 2 = [5, 7] ∧ bandOf 5 2 = [5, 6]
      ∧ strideWires 5 2 2 ≠ bandOf 5 2 ∧ (6:Nat) ∉ strideWires 5 2 2 := by
  refine ⟨rfl, rfl, by decide, by decide⟩

/-- ★ …and the point is not the packed layout either. -/
theorem the_stride_two_point_is_not_the_packed_one :
    ¬ ((2:Nat) = 1 ∧ (2:Nat) = 1 ∧ (5:Nat) = 2*1 ∧ (12:Nat) = 2*1 + 2
        ∧ (14:Nat) = 2*1 + 2 + 1 ∧ (16:Nat) = 2*1 + 2 + 2^1) := by
  rintro ⟨h, -, -, -, -, -⟩
  exact absurd h (by norm_num)

/-- ★ the two table rows the block actually reads are `T[0] = 1` and `T[1] = 2` — DIFFERENT, and
    they differ INSIDE the two-bit window, so the two address branches write different cells. -/
theorem the_stride_two_point_reads_a_nonconstant_slice :
    tvNC (0 + 0 + 0) ≠ tvNC (0 + 0 + 1)
      ∧ Nat.testBit (tvNC 0) 0 ≠ Nat.testBit (tvNC 1) 0 := by
  refine ⟨by decide, by decide⟩

/-- ★★★★★★★ **ALL THREE ROWS AT `posStride = 2`, A GAPPED LAYOUT AND A NON-CONSTANT TABLE** —
    the `∃ C` discharged by `segChanG_is_the_lowering_at_generic`, which carries NO hypothesis.
    ⚠ conditional on TARGET A at that point, and on nothing else. -/
theorem all_three_rows_at_posStride_two
    (hA1 : LeafActsStrided 16 2 5 2 2 0) (hA2 : LeafXCovStrided 16 2 5 2 2 0) :
    ∃ C : BaseCom 16,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody).toBaseCom
          (aenvOf tvNC) 16 (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16 C
        ∧ specTriple lkCohReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16 C
        ∧ specTriple lkLookupReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16
            (Com.useq (Com.embedU (BaseUCom.X 12)) C) := by
  obtain ⟨C, hC, -⟩ :=
    segChanG_is_the_lowering_at_generic (aenvOf tvNC) [] 1 2 0 2 5 2 2 0 12 0 0 14 16
  obtain ⟨h1, h2, h3⟩ := all_three_rows_at_an_arbitrary_stride [] 1 2 0 2 5 2 2 0 12 14 16
    tvNC tfNC tfNC_is_tvNC (by norm_num) hA1 hA2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (htgt_at_segLen_W 5 2 2) C hC
  exact ⟨C, hC, h1, h2, h3⟩

/-- ★ …and at a NON-ZERO `base`/`tOff` too (the `unaryQROMSegCoh` row alone — the `lookup` row is
    the one that pins them to `0`). -/
theorem lkSeg_row_at_posStride_two_and_nonzero_offsets
    (hA1 : LeafActsStrided 16 2 5 2 2 0) (hA2 : LeafXCovStrided 16 2 5 2 2 0) :
    ∃ C : BaseCom 16,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 3 3 14) lkSegBody).toBaseCom
          (aenvOf tvNC) 16 (segEnv [] 1 2 0 2 5 2 2 0 12 3 3 14) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 3 3 14 16 tfNC) 16 C := by
  obtain ⟨C, hC, -⟩ :=
    segChanG_is_the_lowering_at_generic (aenvOf tvNC) [] 1 2 0 2 5 2 2 0 12 3 3 14 16
  exact ⟨C, hC, lkSeg_row_at_an_arbitrary_stride [] 1 2 0 2 5 2 2 0 12 3 3 14 16
    tvNC tfNC tfNC_is_tvNC (by norm_num) hA1 hA2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (htgt_at_segLen_W 5 2 2) C hC⟩

/-! ### §9e ⚠⚠⚠ WHY `0 < posStride` IS NOT DECORATION

At `posStride = 0` the SPEC and the CIRCUIT disagree about the position band, in BOTH directions:

* the `ensures` names **no** position wire — `Band.wires` guards the division, so the band is `[]`;
* the CIRCUIT still targets `leafTgt posB 0 segLen segStride 0 = posB` on every set bit;
* and the ordered separation bound the whole assembly runs on, `posBase + posStride*W ≤ ctlW`,
  degenerates to `posBase ≤ ctlW` — which does NOT put `ctlW` outside `strideWires posB 0 W`.

So `0 < posStride` is not a convenience: without it `S ct` (`segChan_run_gen`'s hypothesis 7) is
unavailable and the row's two halves are about different wires. -/

theorem at_posStride_zero_the_ensures_names_no_position_wire
    (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) :
    Band.wires lkDefs 64 (sCK d W addrB ancB posB 0 sl ss ct base tOff cb dim tf jy ju g j)
        SegCohD2Run.posBand = []
      ∧ leafTgt posB 0 W 0 0 = posB := by
  refine ⟨gen_pos_wires_zero _ posB W (s_posBase ..) (s_posStride ..) (s_W ..), ?_⟩
  show posB + 0 * (0 / W) + 0 * (0 % W) = posB
  omega

/-- ⚠ …and the ordered bound stops separating: `5 + 0*2 ≤ 5` holds while `5 ∈ strideWires 5 0 2`. -/
theorem at_posStride_zero_the_ordered_bound_does_not_separate :
    (5:Nat) + 0 * 2 ≤ 5 ∧ (5:Nat) ∈ strideWires 5 0 2 ∧ strideWires 5 0 2 = [5, 5] :=
  ⟨by norm_num, by decide, rfl⟩

/-! ## §10 ⚠ TARGET A, PROVED HERE TOO — SO §9d IS **NOT** CONDITIONAL

A sibling lane owns §0b/§0c.  They are re-proved here so that `all_three_rows_at_posStride_two`
has NO hypothesis left: an anti-vacuity witness that itself rests on an unproved `Prop` would prove
nothing.  If the sibling's forms land, either discharges §0b/§0c — the `def`s are the interface. -/

/-- the cells the FIRST `n` trips of the table loop have written — `leafMatG`'s OWN recursion,
    so the induction below never has to re-derive the trip order.  ⚠ trip `k` writes cell
    `W - 1 - k`, i.e. the loop runs MSB-first. -/
def strideAcc (posB posS W z : Nat) : Nat → Nat → Bool
  | 0,     _ => false
  | n + 1, w => ((w == posB + posS * (W - 1 - n)) && Nat.testBit z (W - 1 - n))
                  || strideAcc posB posS W z n w

theorem strideAcc_eq_true (posB posS W z : Nat) : ∀ (n w : Nat),
    strideAcc posB posS W z n w = true
      ↔ ∃ k, k < n ∧ w = posB + posS * (W - 1 - k) ∧ Nat.testBit z (W - 1 - k)
  | 0,     w => by
      simp only [strideAcc, Bool.false_eq_true, false_iff, not_exists]
      rintro k ⟨hk, -, -⟩; omega
  | n + 1, w => by
      rw [show strideAcc posB posS W z (n+1) w
            = (((w == posB + posS * (W - 1 - n)) && Nat.testBit z (W - 1 - n))
                || strideAcc posB posS W z n w) from rfl,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, strideAcc_eq_true posB posS W z n w]
      constructor
      · rintro (⟨he, hb⟩ | ⟨k, hk, he, hb⟩)
        · exact ⟨n, by omega, he, hb⟩
        · exact ⟨k, by omega, he, hb⟩
      · rintro ⟨k, hk, he, hb⟩
        rcases Nat.lt_or_ge k n with h | h
        · exact Or.inr ⟨k, h, he, hb⟩
        · have : k = n := by omega
          subst this
          exact Or.inl ⟨he, hb⟩

/-- ★ at the TOP of the loop the accumulator IS `strideBit` — the reindexing `m = W - 1 - k`. -/
theorem strideAcc_top (posB posS W z w : Nat) :
    strideAcc posB posS W z W w = strideBit posB posS W z w := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk, he, hb⟩ := (strideAcc_eq_true posB posS W z W w).mp h
    exact (strideBit_eq_true posB posS W z w).mpr ⟨W - 1 - k, by omega, he, hb⟩
  · obtain ⟨m, hm, he, hb⟩ := (strideBit_eq_true posB posS W z w).mp h
    refine (strideAcc_eq_true posB posS W z W w).mpr ⟨W - 1 - m, by omega, ?_, ?_⟩
    · rw [show W - 1 - (W - 1 - m) = m from by omega]; exact he
    · rw [show W - 1 - (W - 1 - m) = m from by omega]; exact hb

/-- ★★★★★★★ **TARGET A, PIECE 1 — `leafMatG_basis` AT AN ARBITRARY STRIDE.**  Same induction as
    `SegCohAssemble.leafMatG_basis`; the two things that move are the target wire
    (`posB + m` → `posB + posS*m`) and the "already written" predicate (an interval → `strideAcc`).
    ⚠ `0 < posS` is what makes the `W` targets DISTINCT, hence what makes trip `n+1` land on a
    wire the first `n` trips have not touched. -/
theorem leafMatG_basis_strided (dim W posB posS segL segS ctl z : Nat)
    (hps : 0 < posS) (hctl : ctl < dim) (hdim : posB + posS * W ≤ dim)
    (hne : ctl ∉ strideWires posB posS W)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m) :
    ∀ n, n ≤ W → ∀ f : BasisFn,
      leafMatG dim W posB posS segL segS ctl z n * f_to_vec dim f
        = f_to_vec dim (fun w => if strideAcc posB posS W z n w = true
                                  then xor (f w) (f ctl) else f w) := by
  intro n
  induction n with
  | zero =>
      intro _ f
      rw [leafMatG_zero, Matrix.one_mul]
      refine f_to_vec_congr dim _ _ (fun i _ => ?_)
      rw [if_neg (show ¬ (strideAcc posB posS W z 0 i = true) from Bool.false_ne_true)]
  | succ n ih =>
      intro hn f
      have hIH := ih (by omega) f
      have hm : W - 1 - n < W := by omega
      have htg : leafTgt posB posS segL segS (W - 1 - n) = posB + posS * (W - 1 - n) := htgt _ hm
      have hmem : posB + posS * (W - 1 - n) ∈ strideWires posB posS W :=
        mem_strideWires_at posB posS W (W - 1 - n) hm
      have hbnd := strideWires_lt posB posS W _ hps hmem
      have htlt : posB + posS * (W - 1 - n) < dim := by omega
      have hctne : ctl ≠ posB + posS * (W - 1 - n) := fun hc => hne (by rw [hc]; exact hmem)
      set gm : BasisFn := fun w => if strideAcc posB posS W z n w = true
                                    then xor (f w) (f ctl) else f w with hgm
      have hnotn : ∀ y, strideAcc posB posS W z n y = true →
          ∃ k, k < n ∧ y = posB + posS * (W - 1 - k) ∧ Nat.testBit z (W - 1 - k) :=
        fun y hy => (strideAcc_eq_true posB posS W z n y).mp hy
      have hgctl : gm ctl = f ctl := by
        simp only [hgm]
        refine if_neg (fun hc => ?_)
        obtain ⟨k, hk, he, -⟩ := hnotn ctl hc
        exact hne (by rw [he]; exact mem_strideWires_at posB posS W (W - 1 - k) (by omega))
      have hgtgt : gm (posB + posS * (W - 1 - n)) = f (posB + posS * (W - 1 - n)) := by
        simp only [hgm]
        refine if_neg (fun hc => ?_)
        obtain ⟨k, hk, he, -⟩ := hnotn _ hc
        have hkk : W - 1 - k = W - 1 - n := Nat.eq_of_mul_eq_mul_left hps (by omega)
        omega
      have hstep : ∀ i, i ≠ posB + posS * (W - 1 - n) →
          strideAcc posB posS W z (n + 1) i = strideAcc posB posS W z n i := by
        intro i hi
        rw [show strideAcc posB posS W z (n+1) i
              = (((i == posB + posS * (W - 1 - n)) && Nat.testBit z (W - 1 - n))
                  || strideAcc posB posS W z n i) from rfl,
          beq_eq_false_iff_ne.mpr hi, Bool.false_and, Bool.false_or]
      rw [leafMatG_succ, Matrix.mul_assoc, hIH, htg]
      by_cases hb : Nat.testBit z (W - 1 - n)
      · have hhit : strideAcc posB posS W z (n + 1) (posB + posS * (W - 1 - n)) = true := by
          show (((posB + posS * (W - 1 - n) == posB + posS * (W - 1 - n))
                  && Nat.testBit z (W - 1 - n))
                || strideAcc posB posS W z n (posB + posS * (W - 1 - n))) = true
          simp [hb]
        rw [if_pos hb,
          f_to_vec_CNOT_proved dim ctl (posB + posS * (W - 1 - n)) gm hctl htlt hctne]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        by_cases hi : i = posB + posS * (W - 1 - n)
        · subst hi
          rw [update_eq, hgctl, hgtgt, if_pos hhit]
        · rw [update_neq _ _ _ _ hi, hstep i hi]
      · have hbf : Nat.testBit z (W - 1 - n) = false := Bool.eq_false_iff.mpr hb
        have hmiss : strideAcc posB posS W z (n + 1) (posB + posS * (W - 1 - n))
            = strideAcc posB posS W z n (posB + posS * (W - 1 - n)) := by
          show (((posB + posS * (W - 1 - n) == posB + posS * (W - 1 - n))
                  && Nat.testBit z (W - 1 - n))
                || strideAcc posB posS W z n (posB + posS * (W - 1 - n))) = _
          simp [hbf]
        rw [if_neg hb, Matrix.one_mul]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        by_cases hi : i = posB + posS * (W - 1 - n)
        · subst hi; rw [hmiss]
        · rw [hstep i hi]

/-- ★★★★★★★ **TARGET A, PIECE 1 — DISCHARGED.** -/
theorem leafActsStrided_holds (dim W posB posS segL segS : Nat) (hps : 0 < posS) :
    LeafActsStrided dim W posB posS segL segS := by
  intro ctl z f htgt hdim hctl hne
  rw [leafMatG_basis_strided dim W posB posS segL segS ctl z hps hctl hdim hne htgt W le_rfl f]
  exact f_to_vec_congr dim _ _ (fun i _ => by rw [strideAcc_top])

/-- ★★★★★★★ **TARGET A, PIECE 2 — DISCHARGED.**  Same induction as
    `SegCohAssemble.XCov_leafComG`, with the target wire strided. -/
theorem leafXCovStrided_holds (dim W posB posS segL segS : Nat) (hps : 0 < posS) :
    LeafXCovStrided dim W posB posS segL segS := by
  intro w ct' z htgt hdim hw hS hct hSc hne
  have key : ∀ n, n ≤ W → XCov dim w (leafComG dim W posB posS segL segS ct' z n) := by
    intro n
    induction n with
    | zero => intro _; exact XCov_skip dim w
    | succ n ih =>
        intro hn
        rw [leafComG_succ]
        refine XCov_useq dim w _ _ (ih (by omega)) ?_
        have hm : W - 1 - n < W := by omega
        have hmem : posB + posS * (W - 1 - n) ∈ strideWires posB posS W :=
          mem_strideWires_at posB posS W (W - 1 - n) hm
        have hbnd := strideWires_lt posB posS W _ hps hmem
        by_cases hb : Nat.testBit z (W - 1 - n)
        · rw [if_pos hb, htgt (W - 1 - n) hm]
          exact XCov_CNOT dim w ct' (posB + posS * (W - 1 - n)) hw hct (by omega)
            (fun hc => hSc (by rw [hc]; exact hmem)) hne
            (fun hc => hS (by rw [hc]; exact hmem))
        · rw [if_neg hb]; exact XCov_skip dim w
  exact key W le_rfl

/-! ### §10a ★★★★★★★ …SO §9d IS UNCONDITIONAL -/

theorem all_three_rows_at_posStride_two_unconditional :
    ∃ C : BaseCom 16,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody).toBaseCom
          (aenvOf tvNC) 16 (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16 C
        ∧ specTriple lkCohReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16 C
        ∧ specTriple lkLookupReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16
            (Com.useq (Com.embedU (BaseUCom.X 12)) C) :=
  all_three_rows_at_posStride_two (leafActsStrided_holds 16 2 5 2 2 0 (by norm_num))
    (leafXCovStrided_holds 16 2 5 2 2 0 (by norm_num))

theorem lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional :
    ∃ C : BaseCom 16,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 3 3 14) lkSegBody).toBaseCom
          (aenvOf tvNC) 16 (segEnv [] 1 2 0 2 5 2 2 0 12 3 3 14) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 3 3 14 16 tfNC) 16 C :=
  lkSeg_row_at_posStride_two_and_nonzero_offsets (leafActsStrided_holds 16 2 5 2 2 0 (by norm_num))
    (leafXCovStrided_holds 16 2 5 2 2 0 (by norm_num))

/-! ### §10b ★★★★★★★ **THE THREE ROWS AT AN ARBITRARY POSITIVE `posStride`, UNCONDITIONALLY** -/

theorem all_three_rows_at_an_arbitrary_positive_stride
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct cb dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct 0 0 cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct 0 0 cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64
        (segCtxGen d W addrB ancB posB posS sl ss ct 0 0 cb dim tf) dim C
      ∧ specTriple lkCohReq lkDefs 64
          (segCtxGen d W addrB ancB posB posS sl ss ct 0 0 cb dim tf) dim C
      ∧ specTriple lkLookupReq lkDefs 64
          (segCtxGen d W addrB ancB posB posS sl ss ct 0 0 cb dim tf) dim
          (Com.useq (Com.embedU (BaseUCom.X ct)) C) :=
  all_three_rows_at_an_arbitrary_stride extra d W addrB ancB posB posS sl ss ct cb dim tv tf htf hW
    (leafActsStrided_holds dim W posB posS sl ss hps) (leafXCovStrided_holds dim W posB posS sl ss hps)
    hps haa hap hpc hcc hcd htgt C hC

theorem lookup_row_at_an_arbitrary_positive_stride
    (extra : VarEnv) (d W addrB ancB posB posS ct dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcd : ct + 1 + 2 ^ d ≤ dim + 1) :
    ∃ C : BaseCom dim,
      (elabAt lkGadgets (aenvOf tv) (6 * d + 10)
          (LookupChannel.lkProgEnv extra d W addrB ancB posB posS ct) lkProgC).toBaseCom
          (aenvOf tv) dim (LookupChannel.lkProgEnv extra d W addrB ancB posB posS ct) 0 = some C
        ∧ specTriple lkLookupReq lkDefs 64
            (segCtxGen d W addrB ancB posB posS W 0 ct 0 0 (ct + 1) dim tf) dim C :=
  lookup_row_at_an_arbitrary_stride_against_its_own_lowering extra d W addrB ancB posB posS ct dim
    tv tf htf hW (leafActsStrided_holds dim W posB posS W 0 hps)
    (leafXCovStrided_holds dim W posB posS W 0 hps) hps haa hap hpc hcd

/-- ★ **AND THE LOWERING REALLY TARGETS THE STRIDED CELLS**: trip `0` writes wire `5`, trip `1`
    writes wire **`7`** — it SKIPS wire `6`.  So the `posStride = 2` instance is not the
    contiguous circuit under another name. -/
theorem the_lowering_targets_the_strided_cells :
    leafTgt 5 2 2 0 0 = 5 ∧ leafTgt 5 2 2 0 1 = 7 ∧ leafTgt 5 1 2 0 1 = 6 := ⟨rfl, rfl, rfl⟩

/-- ★★★★★★ **AND THE ELABORATED BODY REALLY IS A DIFFERENT CIRCUIT.**  At the SAME layout, the
    `posStride = 2` elaborate is not the `posStride = 1` one — it emits `CX(anc, 7)` on the `ad = 1`
    branch (`T[1] = 2`, bit `1` set → cell `1` → wire `5 + 2*1 = 7`) and `CX(anc, 5)` on the
    `ad = 0` branch (`T[0] = 1`, bit `0` set → cell `0` → wire `5`).  Wire `6` is never touched.
    It is GROUND and it records from `cb = 14`, so the `∃ C` of §9d is not met by a `cskip`. -/
theorem the_stride_two_elaboration_is_not_the_stride_one_one :
    elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody
        ≠ elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 2 0 2 5 1 2 0 12 0 0 14) lkSegBody
      ∧ isGround (elabAt lkGadgets (aenvOf tvNC) (6*1+7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody) = true
      ∧ recLits (elabAt lkGadgets (aenvOf tvNC) (6*1+7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody) = [14] :=
  ⟨by decide, rfl, rfl⟩

#print axioms strideAcc_top
#print axioms leafMatG_basis_strided
#print axioms leafActsStrided_holds
#print axioms leafXCovStrided_holds
#print axioms all_three_rows_at_posStride_two_unconditional
#print axioms lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional
#print axioms all_three_rows_at_an_arbitrary_positive_stride
#print axioms lookup_row_at_an_arbitrary_positive_stride
#print axioms the_position_band_is_strided_not_contiguous
#print axioms the_lowering_targets_the_strided_cells
#print axioms the_stride_two_elaboration_is_not_the_stride_one_one
#print axioms the_stride_two_point_is_not_the_packed_one
#print axioms the_stride_two_point_reads_a_nonconstant_slice

#print axioms segChanS_run
#print axioms s_QopS_term
#print axioms lkSegResidualGen_holds_at_an_arbitrary_stride
#print axioms lkSeg_row_at_an_arbitrary_stride
#print axioms all_three_rows_at_an_arbitrary_stride
#print axioms lookup_row_at_an_arbitrary_stride_against_its_own_lowering
#print axioms leafActsStrided_at_stride_one
#print axioms leafXCovStrided_at_stride_one
#print axioms general_separated_layout_via_the_stride_assembly
#print axioms all_three_rows_at_posStride_two
#print axioms lkSeg_row_at_posStride_two_and_nonzero_offsets

end FormalRV.QParamSpec.CorpusLookup.StrideAssembly
