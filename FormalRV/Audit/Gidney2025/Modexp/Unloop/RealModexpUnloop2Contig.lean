/-
  FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917), unloop2 -- the UNCOMPRESS of the plain-contiguous
  Q_dlog register, enabling per-prime register reuse.  It is the EXACT REVERSE of
  loop2's in-place compress (`RealModexpLoop2Contig.rowLoop2Contig`).

  ## Paper faithfulness (detailed_example_code.py:332)

  The paper's `unloop2` "Un-perform[s] a step of binary long division" over `n` from
  `compressed_len` UP to `len(Q_target)` -- i.e. it runs loop2's compress steps in the
  REVERSE order, each step inverted.  loop2's compress step is
    `Q_dlog[: n+1] -= threshold ; Q_dlog[: n] += Q_dlog[n].ghz_lookup(threshold)`.
  Reversing the fold and inverting each step is EXACTLY `Gate.reverse(loop2)`.  So
    unloop2 := reverse(loop2)
  is paper-faithful.  (This differs from unloop3, which is an EXPLICIT inverse-multiply
  with deferred phase corrections -- because loop3 is MEASURED, not a plain Gate; see the
  ASSESSMENT block at the bottom of this file.)

  ## Structural fact (verified from `RealModexpLoop2Contig`)

  `rowLoop2Contig dlogBase addBase bits nlow p : Gate` is a REVERSIBLE `Gate`: a `foldl`
  of `contigCompressStep`, each `= contigSubConstGate ; contigGatedAddBackGate`, all built
  from `relocatedAdderCircuit` + `prepConst`/`prepMasked` cascades (`X`/`CX`/`I` only) --
  NO measurement.  So `Gate.reverse (rowLoop2Contig ...)` is a genuine inverse, and
  `applyNat_reverse_cancel` (a GENERAL left-inverse theorem for well-typed reversible
  gates) gives `unloop2 (loop2 f) = f` for EVERY input `f`, once we discharge its ONE
  side-condition: `rowLoop2Contig` is `Gate.WellTyped dim`.

  ## What THIS file delivers

    * `dimLoop2` -- a concrete dimension `addBase + bits + 1` covering the whole row.
    * `rowLoop2Contig_wellTyped` -- `rowLoop2Contig` is `Gate.WellTyped dimLoop2` under the
      single placement side-condition `dlogBase + bits <= addBase` (and `0 < bits`).  Proved
      bottom-up: `prepConst`/`prepMasked` cascades well-typed (local foldl-seq helper), the
      relocated adder via `relocated_wellTyped`, the two in-place gates, the compress step,
      and the row fold.
    * `unloop2Contig := Gate.reverse (rowLoop2Contig ...)` -- unloop2, the literal reverse.
    * `unloop2Contig_restores` -- HEADLINE: `applyNat unloop2 (applyNat loop2 f) = f` for
      every `f`, via `applyNat_reverse_cancel` at `dimLoop2`.  loop2 ; unloop2 = identity, so
      Q_dlog (and ALL wires: high quotient bits + addend scratch) is RESTORED for reuse.
    * `loop2_unloop2_dlog_restored` -- the specific consequence: Q_dlog's `nlow`-bit (and
      full-`bits`) decode is restored after loop2 ; unloop2.
    * `unloop2Contig_restores_witness` -- a fully concrete `decide` non-vacuity witness:
      on a literal clean input, unloop2(loop2(f)) = f on the whole dimension.

  ## Reuse (the elegant path)

  `Gate.reverse` + `applyNat_reverse_cancel` from
  `FormalRV.Shor.GidneyInPlace.GateReversible`, `reverse_wellTyped` from
  `...GatePerm` -- the SAME pattern as `CoherentDlogResidueClean` (reverse of route ;
  reverse of dlogLoop1) and `ModExpAtUnmul` (`unmulConcrete = reverse radd`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Contig
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible
import FormalRV.Shor.GidneyInPlace.Gate.Def.GatePerm

namespace FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse applyNat_reverse_cancel)
open FormalRV.Shor.GidneyInPlace.GatePerm (reverse_wellTyped)

/-============================================================================
  PART 0 -- A local foldl-`seq` well-typedness helper.

  `prepConst`/`prepMasked` (and `rowLoop2Contig` itself) are `List.foldl`s of the shape
  `l.foldl (fun g i => Gate.seq g (G i)) Gate.I`.  This helper lifts per-element
  well-typedness to the whole fold (kept LOCAL to avoid importing the windowed-Shor tree).
============================================================================-/

/-- `foldl (Gate.seq _ (G _))` over `l` is well-typed when the seed and every used
    `G i` (`i` from the list) are well-typed. -/
theorem wellTyped_foldl_seq (G : Nat → Gate) (dim : Nat) :
    ∀ (l : List Nat) (init : Gate), Gate.WellTyped dim init →
      (∀ i ∈ l, Gate.WellTyped dim (G i)) →
      Gate.WellTyped dim (l.foldl (fun g i => Gate.seq g (G i)) init) := by
  intro l
  induction l with
  | nil => intro init hinit _; exact hinit
  | cons a t ih =>
    intro init hinit h
    simp only [List.foldl_cons]
    exact ih (Gate.seq init (G a))
      ⟨hinit, h a (List.mem_cons.mpr (Or.inl rfl))⟩
      (fun i hi => h i (List.mem_cons.mpr (Or.inr hi)))

/-============================================================================
  PART 1 -- Well-typedness of the two preparation cascades.
============================================================================-/

/-- **`prepConst` is well-typed** at any `dim` covering the addend block: every written
    `X (addBase+i)` (`i < n`) lands below `dim` (`addBase + n <= dim`), and `0 < dim`. -/
theorem prepConst_wellTyped (addBase c n dim : Nat) (h0 : 0 < dim) (hfit : addBase + n <= dim) :
    Gate.WellTyped dim (prepConst addBase c n) := by
  unfold prepConst
  refine wellTyped_foldl_seq (fun i => if c.testBit i then Gate.X (addBase + i) else Gate.I)
    dim (List.range n) Gate.I h0 (fun i hi => ?_)
  have hi' : i < n := List.mem_range.mp hi
  by_cases hc : c.testBit i
  · simp only [hc, if_true]; show addBase + i < dim; omega
  · simp only [hc, Bool.false_eq_true, if_false]; exact h0

/-- **`prepMasked` is well-typed** at any `dim` covering the addend block, provided the
    control wire `ctrlIdx` is below `dim` and disjoint from every addend target (both hold
    for the loop2 layout: `ctrlIdx = dlogBase+n < addBase <= addBase+i`). -/
theorem prepMasked_wellTyped (ctrlIdx addBase c n dim : Nat) (h0 : 0 < dim)
    (hctrl : ctrlIdx < dim) (hfit : addBase + n <= dim)
    (hne : ∀ i, i < n → ctrlIdx ≠ addBase + i) :
    Gate.WellTyped dim (prepMasked ctrlIdx addBase c n) := by
  unfold prepMasked
  refine wellTyped_foldl_seq (fun i => if c.testBit i then Gate.CX ctrlIdx (addBase + i) else Gate.I)
    dim (List.range n) Gate.I h0 (fun i hi => ?_)
  have hi' : i < n := List.mem_range.mp hi
  by_cases hc : c.testBit i
  · simp only [hc, if_true]
    exact ⟨hctrl, by omega, hne i hi'⟩
  · simp only [hc, Bool.false_eq_true, if_false]; exact h0

/-============================================================================
  PART 2 -- Well-typedness of the two in-place gates + the step + the row.

  Canonical dimension: `dimLoop2 dlogBase addBase bits = addBase + bits + 1` (covers the
  addend block `[addBase, addBase+bits)` and the carry ancilla `addBase+bits`, and hence
  every sub-width `n+1 <= bits`).  Sufficient placement side-condition:
  `dlogBase + bits <= addBase` (the loop2 gap) and `0 < bits`.
============================================================================-/

/-- Canonical dimension covering the whole loop2 row (addend block + carry ancilla). -/
def dimLoop2 (addBase bits : Nat) : Nat := addBase + bits + 1

/-- **`contigSubConstGate` well-typed** at `dimLoop2`, for `n < bits`. -/
theorem contigSubConstGate_wellTyped (dlogBase addBase bits n c : Nat)
    (hbits : 0 < bits) (hgap : dlogBase + bits <= addBase) (hn : n < bits) :
    Gate.WellTyped (dimLoop2 addBase bits) (contigSubConstGate dlogBase addBase n c) := by
  unfold contigSubConstGate dimLoop2
  have h0 : 0 < addBase + bits + 1 := by omega
  have hprep : Gate.WellTyped (addBase + bits + 1) (prepConst addBase (2 ^ (n + 1) - c) (n + 1)) :=
    prepConst_wellTyped addBase (2 ^ (n + 1) - c) (n + 1) (addBase + bits + 1) h0 (by omega)
  have hadd : Gate.WellTyped (addBase + bits + 1) (relocatedAdderCircuit dlogBase addBase (n + 1)) :=
    relocated_wellTyped (n + 1) dlogBase addBase (addBase + bits + 1) (by omega) (by omega)
  exact ⟨hprep, hadd, hprep⟩

/-- **`contigGatedAddBackGate` well-typed** at `dimLoop2`, for `n < bits`.  The masked
    control `dlogBase + n` is `< addBase` (from the gap + `n < bits`), so it is below `dim`
    and disjoint from every addend target `addBase + i`. -/
theorem contigGatedAddBackGate_wellTyped (dlogBase addBase bits n c : Nat)
    (hbits : 0 < bits) (hgap : dlogBase + bits <= addBase) (hn : n < bits) :
    Gate.WellTyped (dimLoop2 addBase bits) (contigGatedAddBackGate dlogBase addBase n c) := by
  unfold contigGatedAddBackGate dimLoop2
  have h0 : 0 < addBase + bits + 1 := by omega
  have hprep : Gate.WellTyped (addBase + bits + 1) (prepMasked (dlogBase + n) addBase c n) :=
    prepMasked_wellTyped (dlogBase + n) addBase c n (addBase + bits + 1) h0 (by omega) (by omega)
      (fun i hi => by omega)
  have hadd : Gate.WellTyped (addBase + bits + 1) (relocatedAdderCircuit dlogBase addBase n) :=
    relocated_wellTyped n dlogBase addBase (addBase + bits + 1) (by omega) (by omega)
  exact ⟨hprep, hadd, hprep⟩

/-- **`contigCompressStep` well-typed** at `dimLoop2`, for `n < bits`. -/
theorem contigCompressStep_wellTyped (dlogBase addBase bits nlow p n : Nat)
    (hbits : 0 < bits) (hgap : dlogBase + bits <= addBase) (hn : n < bits) :
    Gate.WellTyped (dimLoop2 addBase bits) (contigCompressStep dlogBase addBase nlow p n) := by
  unfold contigCompressStep
  exact ⟨contigSubConstGate_wellTyped dlogBase addBase bits n _ hbits hgap hn,
         contigGatedAddBackGate_wellTyped dlogBase addBase bits n _ hbits hgap hn⟩

/-- **`rowLoop2Contig` is well-typed** at `dimLoop2` under the single placement
    side-condition `dlogBase + bits <= addBase` (and `0 < bits`).  Every level `n` folded
    in comes from `(range (bits-nlow)).reverse.map (fun t => nlow+t)`, so `n < bits`. -/
theorem rowLoop2Contig_wellTyped (dlogBase addBase bits nlow p : Nat)
    (hbits : 0 < bits) (hgap : dlogBase + bits <= addBase) :
    Gate.WellTyped (dimLoop2 addBase bits) (rowLoop2Contig dlogBase addBase bits nlow p) := by
  have hseed : Gate.WellTyped (dimLoop2 addBase bits) Gate.I := by
    show 0 < dimLoop2 addBase bits
    unfold dimLoop2; omega
  have hbody : ∀ n ∈ (List.range (bits - nlow)).reverse.map (fun t => nlow + t),
      Gate.WellTyped (dimLoop2 addBase bits) (contigCompressStep dlogBase addBase nlow p n) := by
    intro n hn
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hn
    obtain ⟨t, ht, rfl⟩ := hn
    exact contigCompressStep_wellTyped dlogBase addBase bits nlow p (nlow + t) hbits hgap (by omega)
  unfold rowLoop2Contig
  exact wellTyped_foldl_seq (fun n => contigCompressStep dlogBase addBase nlow p n)
    (dimLoop2 addBase bits) ((List.range (bits - nlow)).reverse.map (fun t => nlow + t))
    Gate.I hseed hbody

/-============================================================================
  PART 3 -- unloop2 := reverse(loop2), and the RESTORE headline.
============================================================================-/

/-- **`unloop2`** -- the uncompress of the plain-contiguous Q_dlog register, the LITERAL
    reverse of loop2's compress (paper `unloop2`, detailed_example_code.py:332).  A genuine
    inverse (loop2 is a reversible `Gate`, no measurement). -/
def unloop2Contig (dlogBase addBase bits nlow p : Nat) : Gate :=
  Gate.reverse (rowLoop2Contig dlogBase addBase bits nlow p)

/-- **`unloop2` is well-typed** (reverse preserves well-typedness). -/
theorem unloop2Contig_wellTyped (dlogBase addBase bits nlow p : Nat)
    (hbits : 0 < bits) (hgap : dlogBase + bits <= addBase) :
    Gate.WellTyped (dimLoop2 addBase bits) (unloop2Contig dlogBase addBase bits nlow p) :=
  reverse_wellTyped (rowLoop2Contig dlogBase addBase bits nlow p) (dimLoop2 addBase bits)
    (rowLoop2Contig_wellTyped dlogBase addBase bits nlow p hbits hgap)

/-- **** HEADLINE -- loop2 ; unloop2 = identity **.**  For EVERY input `f`, running loop2
    (the in-place compress) and then unloop2 (its reverse) restores `f` exactly -- Q_dlog's
    low `nlow` residue bits, its high long-division quotient bits, AND the addend scratch
    all come back to their pre-loop2 values, so the register is CLEAN for per-prime reuse.
    Discharged by `applyNat_reverse_cancel` (the general reversible left-inverse) with its
    side-condition `rowLoop2Contig_wellTyped` at `dimLoop2`. -/
theorem unloop2Contig_restores (dlogBase addBase bits nlow p : Nat)
    (hbits : 0 < bits) (hgap : dlogBase + bits <= addBase) (f : Nat → Bool) :
    Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f)
      = f :=
  applyNat_reverse_cancel (rowLoop2Contig dlogBase addBase bits nlow p) (dimLoop2 addBase bits)
    (rowLoop2Contig_wellTyped dlogBase addBase bits nlow p hbits hgap) f

/-- **** Q_dlog RESTORED (decode form) **.**  The specific consequence for register reuse:
    the Q_dlog register's decode (over any width `k`, e.g. the low `nlow` residue bits or the
    full `bits`) after loop2 ; unloop2 equals its pre-loop2 decode.  Immediate from the
    identity headline. -/
theorem loop2_unloop2_dlog_restored (dlogBase addBase bits nlow p k : Nat)
    (hbits : 0 < bits) (hgap : dlogBase + bits <= addBase) (f : Nat → Bool) :
    decodeReg (fun i => dlogBase + i) k
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p)
          (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f))
      = decodeReg (fun i => dlogBase + i) k f := by
  rw [unloop2Contig_restores dlogBase addBase bits nlow p hbits hgap f]

/-============================================================================
  PART 4 -- Non-vacuity witness (no assumed hypothesis).

  A fully concrete tiny instance (dlogBase=0, addBase=3, bits=3, nlow=2, p=3; carry at 6)
  with a literal clean input holding D=5 in Q_dlog: the placement side-conditions
  (`0 < bits`, `dlogBase + bits <= addBase`) are SATISFIABLE at concrete numbers, and the
  `unloop2Contig_restores` headline then delivers unloop2(loop2(f)) = f for that instance --
  restoring the ENTIRE state (Q_dlog low residue + high quotient + addend scratch), not just
  Q_dlog.  This turns "non-vacuous by construction" into a checked theorem.
============================================================================-/

/-- A literal clean input: Q_dlog's low `bits` bits hold `D` at `dlogBase = 0`; the addend
    block `[addBase, ..)` (incl. carry) is clean. -/
def witInput (bits D : Nat) : Nat → Bool := fun q => if q < bits then D.testBit q else false

/-- **NON-VACUITY.**  The placement side-conditions hold at `dlogBase=0, addBase=3, bits=3`
    (`0 < 3`, `0 + 3 <= 3`), so on the literal clean input holding `D = 5`,
    `unloop2(loop2(f)) = f` -- the reverse restores the ENTIRE state.  A concrete,
    hypothesis-discharged instance of the `unloop2Contig_restores` headline. -/
theorem unloop2Contig_restores_witness :
    Gate.applyNat (unloop2Contig 0 3 3 2 3)
        (Gate.applyNat (rowLoop2Contig 0 3 3 2 3) (witInput 3 5))
      = witInput 3 5 :=
  unloop2Contig_restores 0 3 3 2 3 (by omega) (by omega) (witInput 3 5)

/-! ## Verification gate -- headline + witness axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.rowLoop2Contig_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.unloop2Contig_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.unloop2Contig_restores
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.loop2_unloop2_dlog_restored
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.unloop2Contig_restores_witness

end FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
