/-
  FormalRV.QParamSpec.SpecTripleMeasFrame —
  ★★★★★★ **THE CALL / FRAME RULE FOR A *MEASURING* CALLEE.**

  ## §0 THE GAP THIS FILE CLOSES

  `SpecTripleCallFrame.lean` composes a callee's row into its caller's row through

      IsPairChannel dim C π  :=  ∀ f g, c_eval C (outerOf dim f g) = outerOf dim (π f) (π g)

  and EVERY rule in that table takes it (`CellStep.ofCall`, `.seq`, `.ofCallLocal`, `.ofCallCells`,
  `CellStep.ofRow` / `.ofFrame`, and `SpecTriple.seqBasisWriter` through `ChainFrame`).  **A pair
  channel maps a coherence to a coherence; a MEASUREMENT maps it to a MIXTURE**, so a measuring
  callee — the GE2021 unlookup, the Gidney carry-free adder, every `release` — has no entry in it.

  `Basis/MeasChainBasis.lean` supplies the calculus a measuring callee DOES satisfy: the ledger
  `MxLC dim base k C F` ("on a clean record band `[base, base+k)`, `C` sends `pureOf f` to the
  `2^k`-fold band mixture `bandMix dim base k (F f)`"), its two composition rules `MxLC_seq'` /
  `MxLC_pure_seq`, and the row driver `specTriple_of_writer_support`.  What was still missing is the
  pair of arrows between a ROW and that ledger:

  | direction | unitary callee | measuring callee |
  |---|---|---|
  | row ⟶ cells | `CallFrame.specTriple_meets` | **`specTriple_meets_mx`** (§6, NEW) |
  | cells ⟶ row | `CallFrame.specTriple_of_cellStep` | **`specTriple_of_mxStep`** (§5, NEW) |
  | the Hoare step | `CellStep` / `.seq` / `.ofCall` | **`MxStep` / `.seq` / `.pureSeq`** (§4, NEW) |

  and both of those arrows factor through ONE fact, which is §3:

      satCells dim L (bandMix dim base k g)  ↔  ∀ p ∈ L, g p.1 = p.2      (`L` off the band)

  The `←` direction is `BasisMeasChain.bandMix_support` strengthened from "`P` reads only BELOW the
  band" to "`P` reads only OFF the band", and from `P * ρ = ρ` to the two-sided `P * ρ * Pᴴ = ρ`
  that `satisfiesWriter` actually asks for.  The `→` direction is **the converse of
  `bandMix_support`**, which is what a caller needs to read a measuring callee's `ensures` back out
  of the mixture the callee produced, and which did not exist anywhere in the tree.

  ★ **BOTH DIRECTIONS ARE ONE LEMMA** — §2's `bandMix_conj_of_scalarAction`:

      P scales basis vectors by χ,  χ blind to the band
        ⟹  P * bandMix dim base k g * Pᴴ = (χ g * star (χ g)) • bandMix dim base k g

  Read at `χ g = 1` it is the support statement; read at `χ g = 0` it says the mixture is `0`, which
  `bandMix_ne_zero` refutes.  ⚠ The route suggested by the analysis — the DIAGONAL ENTRY at the
  label `g`, whose `bandMix` value is `2^-k ≠ 0` — also works, but it has to rule out cancellation
  among the `2^k` summands, i.e. it needs the entries' POSITIVITY, which over `ℂ` costs a detour
  through `ℝ`.  The trace does the same job with no case split at all, because EVERY summand has
  trace exactly `1`: see §1.

  ⚠ **NOTHING HERE ASKS FOR `IsPairChannel`, AND NOTHING HERE COULD BE DERIVED FROM IT.**

  ## §0a WHAT MOVED, AND FROM WHERE

  `trace_bandMix` was `Audit/GidneyEkera2021/Semantic/UnlookPhaseup.lean:707` — a general `bandMix`
  fact stranded in a lane file, three imports ABOVE the rail, with one consumer (`slot_reads_half`).
  It is MOVED here, not copied; `UnlookPhaseup.lean` now `open`s it from this module and its
  `#verify_clean` line for it moved with it (§7).  It is not in `Basis/MeasChainBasis.lean` because
  it needs `CircBornRail` (`trace_pureOf`), and this file — the only consumer of the nonvanishing —
  is the cheapest place to pay that import.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.
-/
import FormalRV.QParamSpec.Triple.SpecTripleCallFrame
import FormalRV.QParamSpec.Basis.MeasChainBasis
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.MeasFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §1 THE BAND MIXTURE IS A STATE — IT IS NEVER `0`

⚠ THIS IS THE ONLY ANALYTIC INPUT TO THE CONVERSE, AND IT IS NOT ANALYTIC.  `bandMix` is a
`2^k`-fold average of pure basis states; each has trace `1` (`CircBornRail.trace_pureOf`), and the
weights sum to `1` by construction, so the trace is `1` at every width with no positivity argument
and no case split on which summands coincide. -/

/-- `Tr (bandMix dim cb m g) = 1` — the band mixture is normalised at every width.

⚠ MOVED from `Audit/GidneyEkera2021/Semantic/UnlookPhaseup.lean:707` (namespace
`…GidneyEkera2021.SemanticProof`), which is a LANE file above the rail; its one consumer,
`slot_reads_half`, now reads it from here.  `grep` for the definition finds exactly one site. -/
theorem trace_bandMix (dim cb : Nat) : ∀ (m : Nat) (g : BasisFn),
    Matrix.trace (bandMix dim cb m g) = 1 := by
  intro m
  induction m with
  | zero =>
      intro g
      exact FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf dim g
  | succ m ih =>
      intro g
      show Matrix.trace (((1 : ℂ) / 2) • (bandMix dim cb m g
          + bandMix dim cb m (update g (cb + m) true))) = 1
      rw [Matrix.trace_smul, Matrix.trace_add, ih g, ih (update g (cb + m) true)]
      norm_num

/-- ★ **A BAND MIXTURE IS NEVER THE ZERO MATRIX.**  This is the whole content of the converse: a
projector that KILLS the mixture cannot have been a projector the mixture satisfies. -/
theorem bandMix_ne_zero (dim cb m : Nat) (g : BasisFn) : bandMix dim cb m g ≠ 0 := by
  intro h
  have ht := trace_bandMix dim cb m g
  rw [h, Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-! ## §2 ★★★★★★ THE CONJUGATION LAW — ONE LEMMA, BOTH DIRECTIONS

`cellsProj` scales every basis vector by its indicator (`cellsProj_mul_f_to_vec`), so a cell list
acts on `bandMix` by a SCALAR.  The band is where the mixture spreads, so the scalar is well defined
only when the indicator does not look there — that is `hχ`, and it is exactly the disjointness side
condition every use site below carries. -/

/-- an indicator reads its cells and nothing else. -/
theorem cellsInd_congr (L : List (Nat × Bool)) (f f' : BasisFn)
    (h : ∀ p ∈ L, f p.1 = f' p.1) : cellsInd L f = cellsInd L f' := by
  by_cases hf : ∀ p ∈ L, f p.1 = p.2
  · rw [(cellsInd_eq_one_iff L f).mpr hf,
      (cellsInd_eq_one_iff L f').mpr (fun p hp => by rw [← h p hp]; exact hf p hp)]
  · rw [cellsInd_eq_zero_of_ne_one L f
        (fun h1 => hf ((cellsInd_eq_one_iff L f).mp h1)),
      cellsInd_eq_zero_of_ne_one L f'
        (fun h1 => hf (fun p hp => by
          rw [h p hp]; exact (cellsInd_eq_one_iff L f').mp h1 p hp))]

/-- **★★★★★★ A PROJECTOR BLIND TO THE RECORD BAND CONJUGATES THE BAND MIXTURE BY A SCALAR.**

`hP` is the scalar action (`cellsProj_mul_f_to_vec` for a cell list, `bandProj`/`Writer.proj` for a
parsed writer); `hχ` says the scalar does not change when a record slot is written, which is what
"the post's wires are disjoint from `[base, base+k)`" buys.

★ Read at `χ g = 1` this is the two-sided strengthening of `BasisMeasChain.bandMix_support`
(which gives one-sided `P * ρ = ρ` and demands `P` read only STRICTLY BELOW the band); read at
`χ g = 0` it says `P` annihilates the mixture, which §1 refutes.  Everything in §3–§6 is one of
those two readings. -/
theorem bandMix_conj_of_scalarAction (dim base : Nat) (P : Square dim) (χ : BasisFn → ℂ)
    (hP : ∀ f, P * f_to_vec dim f = χ f • f_to_vec dim f) :
    ∀ (k : Nat) (g : BasisFn),
      (∀ (h : BasisFn) (i : Nat), i < k → χ (update h (base + i) true) = χ h) →
      P * bandMix dim base k g * Pᴴ = (χ g * star (χ g)) • bandMix dim base k g := by
  intro k
  induction k with
  | zero =>
      intro g _
      exact conj_outerOf_of_scalarAction dim P χ hP g g
  | succ k ih =>
      intro g hχ
      show P * (((1 : ℂ) / 2) • (bandMix dim base k g
          + bandMix dim base k (update g (base + k) true))) * Pᴴ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        ih g (fun h i hi => hχ h i (by omega)),
        ih (update g (base + k) true) (fun h i hi => hχ h i (by omega)),
        hχ g k (by omega), ← smul_add, smul_comm]
      rfl

/-! ## §3 ★★★★★★ THE CONVERSE OF `bandMix_support`, AS AN IFF -/

/-- **★★★★★★ A CELL LIST OFF THE RECORD BAND IS SATISFIED BY THE MIXTURE IFF IT IS SATISFIED BY
THE CORE.**

`→` is **the converse of `BasisMeasChain.bandMix_support`** — the arrow a caller needs: the callee
handed back a MIXTURE, and the caller must read the callee's `ensures` cells off the mixture's core
`g`.  `←` is the support direction, in the two-sided `satCells` form.

⚠ `hdisj` IS NOT DECORATION, AND IT IS THE `←` DIRECTION IT PROTECTS.  A cell INSIDE the band is a
claim about the band's DISTRIBUTION, which the core cannot make: at `k = 1` and `L = [(base, false)]`
the core `g` with `g base = false` meets `L`, while `bandMix dim base 1 g` is the EVEN mixture of `g`
and `update g base true` and carries weight `1/2` on `base = 1`.  Mechanically, `hdisj` is exactly
what supplies §2's `hχ` — without it the cell indicator reads the band and §2's scalar is not even
well defined. -/
theorem satCells_bandMix_iff (dim base k : Nat) (L : List (Nat × Bool))
    (hLdim : ∀ p ∈ L, p.1 < dim)
    (hdisj : ∀ p ∈ L, ∀ i, i < k → p.1 ≠ base + i)
    (g : BasisFn) :
    satCells dim L (bandMix dim base k g) ↔ ∀ p ∈ L, g p.1 = p.2 := by
  have hconj := bandMix_conj_of_scalarAction dim base (cellsProj dim L) (cellsInd L)
    (cellsProj_mul_f_to_vec dim L hLdim) k g
    (fun h i hi => cellsInd_congr L _ _ (fun p hp =>
      update_neq h (base + i) p.1 true (hdisj p hp i hi)))
  constructor
  · intro hsat
    by_contra hne
    have h0 : cellsInd L g = 0 :=
      cellsInd_eq_zero_of_ne_one L g (fun h1 => hne ((cellsInd_eq_one_iff L g).mp h1))
    have hz : bandMix dim base k g = 0 := by
      have h1 : cellsProj dim L * bandMix dim base k g * (cellsProj dim L)ᴴ
          = bandMix dim base k g := hsat
      rw [hconj, h0, star_zero, mul_zero, zero_smul] at h1
      exact h1.symm
    exact bandMix_ne_zero dim base k g hz
  · intro hmeet
    show cellsProj dim L * bandMix dim base k g * (cellsProj dim L)ᴴ = bandMix dim base k g
    rw [hconj, (cellsInd_eq_one_iff L g).mpr hmeet, star_one, one_mul, one_smul]

/-- ★ **THE CONVERSE, AT THE PARSED WRITER.**  From `satisfiesWriter post (bandMix …)` with `post`'s
wires off the record band, the core meets `post`'s cells. -/
theorem meets_of_satisfiesWriter_bandMix (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim base k : Nat) (w : Writer) (hw : isBasisWriter w = true)
    (hdim : ∀ p ∈ writerCells de fuel c w, p.1 < dim)
    (hdisj : ∀ p ∈ writerCells de fuel c w, ∀ i, i < k → p.1 ≠ base + i)
    (g : BasisFn) (h : satisfiesWriter de fuel c dim w (bandMix dim base k g)) :
    ∀ p ∈ writerCells de fuel c w, g p.1 = p.2 :=
  (satCells_bandMix_iff dim base k _ hdim hdisj g).mp
    ((satisfiesWriter_iff_satCells de fuel c dim w hw _).mp h)

/-- ★ **AND THE SUPPORT DIRECTION, AT THE PARSED WRITER.**  This is the arrow every measured row
proves by hand today (`ge2021UnlookPhaseup_correct` spends ~20 lines on it through
`bandMix_support`); it is the `←` half of §3. -/
theorem satisfiesWriter_bandMix_of_meets (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim base k : Nat) (w : Writer) (hw : isBasisWriter w = true)
    (hdim : ∀ p ∈ writerCells de fuel c w, p.1 < dim)
    (hdisj : ∀ p ∈ writerCells de fuel c w, ∀ i, i < k → p.1 ≠ base + i)
    (g : BasisFn) (h : ∀ p ∈ writerCells de fuel c w, g p.1 = p.2) :
    satisfiesWriter de fuel c dim w (bandMix dim base k g) :=
  (satisfiesWriter_iff_satCells de fuel c dim w hw _).mpr
    ((satCells_bandMix_iff dim base k _ hdim hdisj g).mpr h)

/-! ## §4 ★★★★★★ `MxStep` — THE HOARE STEP OF A MEASURING CALLEE, AND ITS `.seq`

The measuring twin of `CallFrame.CellStep`.  ⚠ THE TWO HALVES HAVE DIFFERENT QUANTIFIER SCOPE, AND
THAT IS FORCED, not a design choice: the CHANNEL half must hold at EVERY clean input, because
composing two of them pushes the second callee through the first one's whole band mixture
(`MxL_push'` inside `MxLC_seq'`) and therefore evaluates it at every branch label; the CELL half is
the Hoare part and is stated only on the caller's precondition `L`.  `CellStep` has the same split —
there the channel half is `IsPairChannel`, likewise global. -/

/-- ★ `C` writes the record band `[base, base+k)` with core action `F`, and carries the caller's
cells `L` into `M`. -/
def MxStep (dim base k : Nat) (C : BaseCom dim) (F : BasisFn → BasisFn)
    (L M : List (Nat × Bool)) : Prop :=
  MxLC dim base k C F ∧ ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) → ∀ p ∈ M, F f p.1 = p.2

/-- **★★★★★★ TWO MEASURING CALLEES OVER *ADJACENT* RECORD BANDS COMPOSE.**  `A` runs first and
writes `[base, base+m)`; `B` runs second and writes `[base+m, base+m+k)`.  The channel half is
`MxLC_seq'` (ascending slot convention: first in time writes the BOTTOM slots); the cell half is
function application, exactly as in `CellStep.seq`.

★ `N` is threaded with `hN : m + k = N` for the same reason `MxLC_seq'` threads it: use sites need
the total in the form `j+2`, and `1 + (j+1)` is not defeq to `j+2`. -/
theorem MxStep.seq {dim : Nat} (Bw base m k N : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (L M P : List (Nat × Bool))
    (hBw : Bw ≤ base) (hN : m + k = N)
    (hFa : Frames Bw Fa) (hFb : Frames Bw Fb)
    (ha : MxStep dim base m A Fa L M) (hb : MxStep dim (base + m) k B Fb M P) :
    MxStep dim base N (Com.useq A B) (fun f => Fb (Fa f)) L P :=
  ⟨MxLC_seq' Bw base m k N A B Fa Fb hBw hN ha.1 hb.1 hFa hFb,
   fun f hf => hb.2 (Fa f) (ha.2 f hf)⟩

/-- ★ A MEASUREMENT-FREE prefix meeting a measuring tail: `A` writes no record slot, so there is no
band for the composition order to be wrong about (`MxLC_pure_seq`). -/
theorem MxStep.pureSeq {dim : Nat} (Bw base m : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (L M P : List (Nat × Bool)) (hBw : Bw ≤ base)
    (hFa : Frames Bw Fa)
    (ha : ∀ f, c_eval A (pureOf dim f) = pureOf dim (Fa f))
    (haC : ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) → ∀ p ∈ M, Fa f p.1 = p.2)
    (hb : MxStep dim base m B Fb M P) :
    MxStep dim base m (Com.useq A B) (fun f => Fb (Fa f)) L P :=
  ⟨MxLC_pure_seq Bw base m A B Fa Fb hBw ha hb.1 hFa,
   fun f hf => hb.2 (Fa f) (haC f hf)⟩

/-- the rule of consequence, post side — free, because the cell half is universally quantified over
the post list's membership. -/
theorem MxStep.weakenPost {dim base k : Nat} {C : BaseCom dim} {F : BasisFn → BasisFn}
    {L M : List (Nat × Bool)} (M' : List (Nat × Bool))
    (h : MxStep dim base k C F L M) (hsub : ∀ p ∈ M', p ∈ M) :
    MxStep dim base k C F L M' :=
  ⟨h.1, fun f hf p hp => h.2 f hf p (hsub p hp)⟩

/-- the rule of consequence, pre side. -/
theorem MxStep.strengthenPre {dim base k : Nat} {C : BaseCom dim} {F : BasisFn → BasisFn}
    {L M : List (Nat × Bool)} (L' : List (Nat × Bool))
    (h : MxStep dim base k C F L M) (hsub : ∀ p ∈ L, p ∈ L') :
    MxStep dim base k C F L' M :=
  ⟨h.1, fun f hf => h.2 f (fun p hp => hf p (hsub p hp))⟩

/-- ★ an `MxStep` whose cell half is vacuous — the ledger alone.  This is how a callee that says
nothing about the caller's cells (a pure release) still composes. -/
theorem MxStep.ofMxLC {dim base k : Nat} {C : BaseCom dim} {F : BasisFn → BasisFn}
    (L : List (Nat × Bool)) (h : MxLC dim base k C F) : MxStep dim base k C F L [] :=
  ⟨h, fun _ _ _p hp => absurd hp (List.not_mem_nil)⟩

/-! ## §5 THE ROW, FROM AN `MxStep` — the measuring twin of `specTriple_of_cellStep` -/

/-- **★★★★★★ A CALLER'S ROW FROM A MEASURING CHAIN.**  The input is the parsed `assumes`
(consistent), the output the parsed `ensures`; the step is whatever §4 produced.

The three side conditions are all about the PARSED `ensures`: its wires are in range, its wires are
OFF the record band (`hdisj` — without it the row would be claiming something about the record
distribution, which §3's warning shows is false), and the parsed `assumes` starts the band clean.

⚠ `specTriple_of_basis_relabel` cannot be used here and never could: it bakes in
`c_eval C (pureOf …) = pureOf (act …)`, which a mixture can never meet.  The driver underneath is
`BasisMeasChain.specTriple_of_writer_support`, which is that theorem MINUS that conjunct. -/
theorem specTriple_of_mxStep
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer) (base k : Nat) (F : BasisFn → BasisFn)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpreB : isBasisWriter pre = true) (hpostB : isBasisWriter post = true)
    (h : underBinders de fuel b.binders c (fun c' =>
        (∀ p ∈ writerCells de fuel c' post, p.1 < dim) ∧
        (∀ p ∈ writerCells de fuel c' post, ∀ i, i < k → p.1 ≠ base + i) ∧
        Consistent (writerCells de fuel c' pre) ∧
        (∀ i, i < k → basisOf de fuel c' pre (fun _ => false) (base + i) = false) ∧
        MxStep dim base k C F (writerCells de fuel c' pre) (writerCells de fuel c' post))) :
    specTriple b de fuel c dim C := by
  refine specTriple_of_writer_support b de fuel c dim C pre post hA hE hpreB ?_
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ h
  rintro c' ⟨hdim, hdisj, hcons, hclean, hstep⟩
  rw [hstep.1 (basisOf de fuel c' pre (fun _ => false)) hclean]
  exact satisfiesWriter_bandMix_of_meets de fuel c' dim base k post hpostB hdim hdisj _
    (hstep.2 _ (basisOf_meets de fuel c' pre hpreB hcons (fun _ => false)))

/-! ## §6 ★★★★★★ THE MISSING TWIN — A MEASURING CALLEE'S *ROW*, READ AS CELLS

`CallFrame.specTriple_meets` turns a callee's row into `∀ p ∈ cells(post), π g₀ p.1 = p.2` for a
UNITARY callee, and every call rule consumes it as `hpostW`.  There was no such arrow for a
measuring callee: `specTriple_meets` opens the row with `hpair.pure`, i.e. it needs the output to be
a PURE state, and a measured output is not one.

This is that arrow.  The row is opened with the callee's own `MxLC` instead, and the mixture is read
by §3's converse. -/
theorem specTriple_meets_mx {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C : BaseCom dim} {pre post : Assertion} {wpre wpost : Writer} {F : BasisFn → BasisFn}
    (base k : Nat)
    (hA : B.assumes = some pre) (hK : pre.ket = .w wpre) (hB : isBasisWriter wpre = true)
    (hE : B.ensures = some post) (hK' : post.ket = .w wpost) (hB' : isBasisWriter wpost = true)
    (hmx : MxLC dim base k C F)
    (hrow : specTriple B de fuel c dim C) :
    underBinders de fuel B.binders c (fun cc =>
      (∀ p ∈ writerCells de fuel cc wpost, p.1 < dim) →
      (∀ p ∈ writerCells de fuel cc wpost, ∀ i, i < k → p.1 ≠ base + i) →
      (∀ i, i < k → basisOf de fuel cc wpre (fun _ => false) (base + i) = false) →
      ∀ p ∈ writerCells de fuel cc wpost,
        F (basisOf de fuel cc wpre (fun _ => false)) p.1 = p.2) := by
  unfold specTriple at hrow
  refine underBinders_mp1 de fuel B.binders c _ _ ?_ hrow
  intro cc h hdim hdisj hclean
  simp only [hA, hE, asWriter_of_ket hK'] at h
  have hvec : Assertion.toVec de fuel cc dim pre
      = f_to_vec dim (basisOf de fuel cc wpre (fun _ => false)) := by
    unfold Assertion.toVec; rw [hK]; exact toVec_of_isBasis de fuel cc dim wpre hB
  rw [hvec] at h
  have h2 : satisfiesWriter de fuel cc dim wpost
      (c_eval C (pureOf dim (basisOf de fuel cc wpre (fun _ => false)))) := h
  rw [hmx _ hclean] at h2
  exact meets_of_satisfiesWriter_bandMix de fuel cc dim base k wpost hB' hdim hdisj _ h2

/-! ## §7 THE GATE -/

#verify_clean FormalRV.QParamSpec.MeasFrame.trace_bandMix
#verify_clean FormalRV.QParamSpec.MeasFrame.bandMix_ne_zero
#verify_clean FormalRV.QParamSpec.MeasFrame.cellsInd_congr
#verify_clean FormalRV.QParamSpec.MeasFrame.bandMix_conj_of_scalarAction
#verify_clean FormalRV.QParamSpec.MeasFrame.satCells_bandMix_iff
#verify_clean FormalRV.QParamSpec.MeasFrame.meets_of_satisfiesWriter_bandMix
#verify_clean FormalRV.QParamSpec.MeasFrame.satisfiesWriter_bandMix_of_meets
#verify_clean FormalRV.QParamSpec.MeasFrame.MxStep.seq
#verify_clean FormalRV.QParamSpec.MeasFrame.MxStep.pureSeq
#verify_clean FormalRV.QParamSpec.MeasFrame.MxStep.weakenPost
#verify_clean FormalRV.QParamSpec.MeasFrame.MxStep.strengthenPre
#verify_clean FormalRV.QParamSpec.MeasFrame.MxStep.ofMxLC
#verify_clean FormalRV.QParamSpec.MeasFrame.specTriple_of_mxStep
#verify_clean FormalRV.QParamSpec.MeasFrame.specTriple_meets_mx

end FormalRV.QParamSpec.MeasFrame
