/-
  FormalRV.QParamSpec.Basis.RelocAdderBasis — ★★★★★★ **THE SEPARATED-BAND ADDER, SHARED.**

  ⚠⚠ `relocAdder`, `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ` and `cuccaroUMA` are
  **BYTE-IDENTICAL** in `80_CainXu2026.prog` and `60_GE2021.prog`.  This module holds everything
  about them that does not mention a gadget table, so the second paper costs seven `rfl`s rather
  than a second copy of 530 lines.  A paper lane must never import another paper lane; a SHARED
  rail module is how two papers reuse one proof.

  ★ WHAT IS HERE: the transport from the prior design's INTERLEAVED Cuccaro to the corpus's
  SEPARATED bands (§12–§12b), the two `Gate` families the `.prog` cells denote (§12c), the action
  bridge (§12d), and the encoding facts the row reads (§12e).

  ⚠ THE LOWERINGS ARE NOT HERE and cannot be: they are `rfl` about a PARTICULAR gadget table.
  §12c′ below states them over an arbitrary `genv` with those `rfl`s as hypotheses, which is the
  honest split — everything a lane must supply is a fact about its own parse.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Basis.Rail
-- ⚠ the SEPARATED-band adder and the register-decode bridge.  Both are `#verify_clean` where they
--   live; re-proving either here would be a second rail.
import FormalRV.Arithmetic.Adder.RelocatedTransport
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisRelocAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ## §12 ★★★★★★ `relocAdder` — THE PRIOR DESIGN ALREADY PROVES ITS ARITHMETIC

⚠⚠⚠ **A CORRECTION TO THIS LANE'S OWN RECORD.**  It was written down that `relocAdder` needed the
Cuccaro correctness RE-DERIVED, because `FormalRV/Arithmetic/Cuccaro/` proves the INTERLEAVED
layout (`cuccaro_input_F`, wires `base + 2i`) while `relocAdder` uses SEPARATED bands.  **That is
wrong.**  `FormalRV/Arithmetic/Adder/RelocatedTransport.lean` proves exactly the separated layout:

    relocatedAdderCircuit accBase addBase n
      = relabelGate (relocate accBase addBase n) (cuccaro_n_bit_adder_full n accBase)

    relocated_sumCorrect      accumulator holds `(x + y) % 2^n`
    relocated_addendRestored  the addend band is returned unchanged
    relocated_ancRestored     the carry at `addBase + n` is returned clean
    relocated_frame           everything outside `[accBase, addBase+n]` is untouched
    relocated_wellTyped       the `Gate.WellTyped` §12c asks for

Those four are the four conjuncts of `spec relocAdder`'s `ensures`, verbatim.  ⇒ **The arithmetic
is DONE; what `relocAdder` still owes is the SHAPE bridge** — that the `.prog`'s fold IS that
`Gate` — which is §12b/§12c's business and not new mathematics.

★★ AND THE `.prog` WAS AUTHORED AGAINST THIS LAYER.  `relocate` sends

    carry-in  `accBase`        ↦ `addBase + n`
    augend i  `accBase+2i+1`   ↦ `accBase + i`
    addend i  `accBase+2i+2`   ↦ `addBase + i`

so the relabelled MAJ of trip `k` lands on `(addBase+n, accBase, addBase)` at `k = 0` and on
`(addBase+k-1, accBase+k, addBase+k)` after — which is CHARACTER FOR CHARACTER what
`80_CainXu2026.prog` writes:

    if k = 0: cuccaroMAJ(addBase + n, accBase, addBase)
    else:     cuccaroMAJ(addBase + k - 1, accBase + k, addBase + k)

⚠ THAT CORRESPONDENCE IS DERIVED BY HAND ABOVE AND **KERNEL-CHECKED BELOW**, because a hand
derivation over a four-branch `if` with `%` and `/` is exactly the kind that is plausible and
wrong.  `corpus-gates-are-not-term-equal-to-arithmetic-legacy` is this tree's record of a name
match that was not a term match. -/

/-- ★★★★★★ **THE INDEX CORRESPONDENCE, BY KERNEL.**  `relocate` carries Cuccaro's interleaved trip
`k` onto exactly the three wires `relocMajChain`/`relocUmaChainRev` name.

⚠ The `k = 0` case is genuinely different — it is the CARRY, not an addend — which is why the
`.prog` has an `if k = 0` at all.  Both branches are checked. -/
theorem relocate_cuccaro_trip (accBase addBase n k : Nat)
    (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.BQAlgo.relocate accBase addBase n (accBase + 2*k)
        = (if k = 0 then addBase + n else addBase + (k - 1))
      ∧ FormalRV.BQAlgo.relocate accBase addBase n (accBase + 2*k + 1) = accBase + k
      ∧ FormalRV.BQAlgo.relocate accBase addBase n (accBase + 2*k + 2) = addBase + k := by
  -- ⚠ `split_ifs <;> omega` throughout: `relocate` is a four-branch `if` over `%` and `/` by the
  --   LITERAL 2, which `omega` handles natively.  Reducing the modulus by hand first (`simp only`
  --   on the `% 2 = 0` fact) leaves an `if 0 = 1` that `simp` does not discharge.
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : k = 0
    · subst h0
      simp only [Nat.mul_zero, Nat.add_zero, if_pos rfl]
      unfold FormalRV.BQAlgo.relocate
      split_ifs <;> omega
    · rw [if_neg h0]
      unfold FormalRV.BQAlgo.relocate
      split_ifs <;> omega
  · unfold FormalRV.BQAlgo.relocate
    split_ifs <;> omega
  · unfold FormalRV.BQAlgo.relocate
    split_ifs <;> omega

/-! ### §12a THE CELL TIDY — `relabelGate σ` of Cuccaro's trip `k` IS the `.prog`'s cell

★ §12b‴ says the per-family work in a transplant is exactly ONE fact about ONE CELL, stated in a
hypothesis rather than inside an induction.  This is that fact, for both halves.

⚠ `relabelGate σ (cuccaro_MAJ a b c) = cuccaro_MAJ (σ a) (σ b) (σ c)` is `rfl`: `relabelGate`
distributes over `seq` definitionally and maps each leaf's wires, and `cuccaro_MAJ` is three
leaves.  So the whole content is `relocate_cuccaro_trip`, which is already kernel-checked. -/

theorem relocMajCell_eq (accBase addBase n k : Nat) (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
        (FormalRV.BQAlgo.cuccaro_MAJ (accBase + 2*k) (accBase + 2*k + 1) (accBase + 2*k + 2))
      = FormalRV.BQAlgo.cuccaro_MAJ
          (if k = 0 then addBase + n else addBase + (k - 1)) (accBase + k) (addBase + k) := by
  obtain ⟨h0, h1, h2⟩ := relocate_cuccaro_trip accBase addBase n k hk hv
  show FormalRV.BQAlgo.cuccaro_MAJ _ _ _ = _
  rw [h0, h1, h2]

theorem relocUmaCell_eq (accBase addBase n k : Nat) (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
        (FormalRV.BQAlgo.cuccaro_UMA (accBase + 2*k) (accBase + 2*k + 1) (accBase + 2*k + 2))
      = FormalRV.BQAlgo.cuccaro_UMA
          (if k = 0 then addBase + n else addBase + (k - 1)) (accBase + k) (addBase + k) := by
  obtain ⟨h0, h1, h2⟩ := relocate_cuccaro_trip accBase addBase n k hk hv
  show FormalRV.BQAlgo.cuccaro_UMA _ _ _ = _
  rw [h0, h1, h2]

/-- ⚠⚠ **AND THE `.prog`'s CELL IS THAT, VERBATIM — CHECKED AT A CONCRETE TRIP, NOT ASSERTED.**

`80_CainXu2026.prog` writes

    if k = 0: cuccaroMAJ(addBase + n, accBase, addBase)
    else:     cuccaroMAJ(addBase + k - 1, accBase + k, addBase + k)

and the two branches of `relocMajCell_eq`'s right-hand side are exactly those two triples.  At
`accBase = 0, addBase = 4, n = 3` the four trips are pinned below.  ⚠ A hand reading of a
four-branch `if` over `%` and `/` is precisely what
`corpus-gates-are-not-term-equal-to-arithmetic-legacy` records going wrong, so it is `decide`d. -/
theorem relocMajCell_matches_the_prog_text :
    (FormalRV.BQAlgo.relocate 0 4 3 0, FormalRV.BQAlgo.relocate 0 4 3 1,
     FormalRV.BQAlgo.relocate 0 4 3 2) = (4 + 3, 0, 4)
  ∧ (FormalRV.BQAlgo.relocate 0 4 3 2, FormalRV.BQAlgo.relocate 0 4 3 3,
     FormalRV.BQAlgo.relocate 0 4 3 4) = (4 + 0, 0 + 1, 4 + 1)
  ∧ (FormalRV.BQAlgo.relocate 0 4 3 4, FormalRV.BQAlgo.relocate 0 4 3 5,
     FormalRV.BQAlgo.relocate 0 4 3 6) = (4 + 1, 0 + 2, 4 + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold FormalRV.BQAlgo.relocate; norm_num)

/-! ### §12b THE TWO CHAIN FOLDS — and they need DIFFERENT nestings, which is the point

★★ MEASURED OFF THE LEGACY DEFINITIONS, not assumed:

    cuccaro_maj_chain (n+1) q         = seq (MAJ q …) (cuccaro_maj_chain n (q+2))
    cuccaro_uma_chain_reverse (n+1) q = seq (cuccaro_uma_chain_reverse n (q+2)) (UMA q …)

The MAJ chain is RIGHT-nested with the cell FIRST — `headGate`'s shape.  The UMA chain is
LEFT-nested with the cell LAST and the indices DESCENDING — which is `ascGate`'s shape with the
cell family REVERSED.  So:

* the MAJ half needs §12b⁗'s nesting bridge (the `.prog` loop is ascending, the legacy is head-first);
* the UMA half needs NO bridge at all — `ascGate (fun k => cell (n-1-k)) n` IS the legacy term.

⚠ AND THE `.prog` ALREADY REVERSES ITS UMA INDICES: `relocUmaChainRev`'s trip `k` fires at Cuccaro
index `n-1-k` (`if n - 1 - k = 0` … `addBase + n - 2 - k`, `accBase + n - 1 - k`).  Substituting
`i := n-1-k` into §12a's cell turns those two branches into §12a's two branches exactly.  That the
artifact reverses where the legacy reverses is the second independent sign it was authored against
this layer. -/

/-- ★★★★★★ the MAJ chain, relabelled, IS the head-first tree over §12a's cells.
⚠ The induction generalises the BASE (`q ↦ q+2`), because the legacy recursion shifts it. -/
theorem relabel_majChain_eq_headGate (σ : Nat → Nat) :
    ∀ (n q : Nat) (gt : Nat → FormalRV.Framework.Gate),
      (∀ k, k < n → gt k = FormalRV.BQAlgo.relabelGate σ
        (FormalRV.BQAlgo.cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2))) →
      FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_maj_chain n q) = headGate gt n := by
  intro n
  induction n with
  | zero => intro q gt _; rfl
  | succ m ih =>
      intro q gt h
      show FormalRV.Framework.Gate.seq
             (FormalRV.BQAlgo.relabelGate σ
               (FormalRV.BQAlgo.cuccaro_MAJ q (q+1) (q+2)))
             (FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_maj_chain m (q+2)))
           = FormalRV.Framework.Gate.seq (gt 0) (headGate (fun k => gt (k+1)) m)
      have h0 : gt 0 = FormalRV.BQAlgo.relabelGate σ
          (FormalRV.BQAlgo.cuccaro_MAJ q (q+1) (q+2)) := by
        have := h 0 (by omega); simpa using this
      -- ⚠ the shifted family arrives as an UNAPPLIED lambda; `show` beta-reduces it, and the
      --   index identity is rewritten rather than left to `congr`, which does not reach through
      --   `relabelGate ∘ cuccaro_MAJ` to the three arguments.
      rw [h0, ih (q+2) (fun k => gt (k+1)) (fun k hk => by
        show gt (k+1) = _
        have e : q + 2*(k+1) = q + 2 + 2*k := by omega
        rw [h (k+1) (by omega), e])]

/-- ★★★★★★ the REVERSED UMA chain, relabelled, IS the ASCENDING tree over the REVERSED cells —
no nesting bridge needed. -/
theorem relabel_umaChainRev_eq_ascGate (σ : Nat → Nat) :
    ∀ (n q : Nat) (gt : Nat → FormalRV.Framework.Gate),
      (∀ k, k < n → gt k = FormalRV.BQAlgo.relabelGate σ
        (FormalRV.BQAlgo.cuccaro_UMA (q + 2*(n-1-k)) (q + 2*(n-1-k) + 1) (q + 2*(n-1-k) + 2))) →
      FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_uma_chain_reverse n q)
        = ascGate gt n := by
  intro n
  induction n with
  | zero => intro q gt _; rfl
  | succ m ih =>
      intro q gt h
      show FormalRV.Framework.Gate.seq
             (FormalRV.BQAlgo.relabelGate σ
               (FormalRV.BQAlgo.cuccaro_uma_chain_reverse m (q+2)))
             (FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_UMA q (q+1) (q+2)))
           = FormalRV.Framework.Gate.seq (ascGate gt m) (gt m)
      have hlast : gt m = FormalRV.BQAlgo.relabelGate σ
          (FormalRV.BQAlgo.cuccaro_UMA q (q+1) (q+2)) := by
        have e : m + 1 - 1 - m = 0 := by omega
        rw [h m (by omega), e]
        norm_num
      rw [hlast, ih (q+2) gt (fun k hk => by
        have e : q + 2*(m + 1 - 1 - k) = q + 2 + 2*(m - 1 - k) := by omega
        rw [h k (by omega), e])]

/-- ⚠⚠ ANTI-VACUITY for §12b: both hypotheses are INHABITED at the real cell family, so neither
fold lemma is discharging an empty premise.  Instantiated at the identity relabel, where the two
sides are still genuinely different trees. -/
theorem relabel_chain_hyps_are_satisfiable (q : Nat) :
    FormalRV.BQAlgo.relabelGate id (FormalRV.BQAlgo.cuccaro_maj_chain 2 q)
      = headGate (fun k => FormalRV.BQAlgo.relabelGate id
          (FormalRV.BQAlgo.cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2))) 2
  ∧ FormalRV.BQAlgo.relabelGate id (FormalRV.BQAlgo.cuccaro_uma_chain_reverse 2 q)
      = ascGate (fun k => FormalRV.BQAlgo.relabelGate id
          (FormalRV.BQAlgo.cuccaro_UMA (q + 2*(2-1-k)) (q + 2*(2-1-k) + 1)
            (q + 2*(2-1-k) + 2))) 2 :=
  ⟨relabel_majChain_eq_headGate id 2 q _ (fun _ _ => rfl),
   relabel_umaChainRev_eq_ascGate id 2 q _ (fun _ _ => rfl)⟩

/-! ### §12c THE CIRCUIT — the parse IS the two ascending folds

★ `gateCom` distributes over `seq` DEFINITIONALLY, so all of `relocAdder` lowers to ONE `Gate`:
`Gate.seq (ascGate majGt n) (ascGate umaGt n)` — the term §12d's transplant is handed.

⚠⚠ **`elab_call` SUBSTITUTES THE PARAMETERS INTO THE BODY; IT DOES NOT EXTEND THE ENVIRONMENT.**
`Elab.lean:221` is `d.body.substE (d.params.zip (args.map …))` elaborated in the SAME `env`.  So the
cell's environment is just `("k", lo + k) :: env` — the loop binder and nothing else — and the
gadget's own `n`/`accBase`/`addBase` appear as LITERALS inside the substituted body, not as
bindings.  Guessing an extended environment here is the natural mistake and it costs a build.

⚠ FUEL `F+9`, a chain of nine consumers with none skippable: `.call relocAdder`, the body's `.seq`,
`.call relocMajChain`, `elab_forRange`, the cell's `.ite`, `.call cuccaroMAJ`, then the callee's two
`.seq`s and its leaves. -/

/-- the MAJ cell family the `.prog` writes, as a `Gate` — §12a's right-hand side. -/
def relocMajGt (n accBase addBase : Nat) (k : Nat) : FormalRV.Framework.Gate :=
  if k = 0 then FormalRV.BQAlgo.cuccaro_MAJ (addBase + n) accBase addBase
  else FormalRV.BQAlgo.cuccaro_MAJ (addBase + k - 1) (accBase + k) (addBase + k)

/-- the UMA cell family, at the `.prog`'s REVERSED index. -/
def relocUmaGt (n accBase addBase : Nat) (k : Nat) : FormalRV.Framework.Gate :=
  if n - 1 - k = 0 then FormalRV.BQAlgo.cuccaro_UMA (addBase + n) accBase addBase
  else FormalRV.BQAlgo.cuccaro_UMA (addBase + n - 2 - k) (accBase + n - 1 - k)
         (addBase + n - 1 - k)

/-! ### §12d ★★★★★★ THE ACTION BRIDGE — the parse's `Gate` and the legacy `Gate` are the SAME MAP

⚠⚠ THEY ARE **NOT** THE SAME TERM, and this is the whole reason §12b⁷ exists.  The parse gives
`Gate.seq (ascGate majGt n) (ascGate umaGt n)`; the legacy is
`relabelGate σ (cuccaro_n_bit_adder_full n accBase)`, whose MAJ half is RIGHT-nested.  As `Gate`s
they differ (checked below).  As `BasisFn → BasisFn` they agree, because `applyNat (seq a b) f` is
`applyNat b (applyNat a f)` and composition is associative.

⚠ THE CELL FAMILIES NEED A SHAPE STEP FIRST.  `relocMajGt` puts its `if` OUTSIDE `cuccaro_MAJ`
(choosing between two whole gates, which is how the `.prog` reads); §12a's cell lemma puts it INSIDE
the first argument (which is how `relocate` produces it).  Those are equal but not syntactically —
at `k = 0` one says `accBase` where the other says `accBase + 0`. -/

/-- ★ `relocMajGt`, with the `if` pushed INSIDE — §12a's shape. -/
theorem relocMajGt_eq (n accBase addBase k : Nat) :
    relocMajGt n accBase addBase k
      = FormalRV.BQAlgo.cuccaro_MAJ (if k = 0 then addBase + n else addBase + (k - 1))
          (accBase + k) (addBase + k) := by
  unfold relocMajGt
  by_cases h : k = 0
  · subst h; simp
  · rw [if_neg h, if_neg h, show addBase + k - 1 = addBase + (k - 1) from by omega]

/-- ★ the same for `relocUmaGt`, at the REVERSED index `n-1-k`. -/
theorem relocUmaGt_eq (n accBase addBase k : Nat) :
    relocUmaGt n accBase addBase k
      = FormalRV.BQAlgo.cuccaro_UMA
          (if n - 1 - k = 0 then addBase + n else addBase + (n - 1 - k - 1))
          (accBase + (n - 1 - k)) (addBase + (n - 1 - k)) := by
  unfold relocUmaGt
  by_cases h : n - 1 - k = 0
  · rw [if_pos h, if_pos h, h]; simp
  · rw [if_neg h, if_neg h,
        show addBase + n - 2 - k = addBase + (n - 1 - k - 1) from by omega,
        show accBase + n - 1 - k = accBase + (n - 1 - k) from by omega,
        show addBase + n - 1 - k = addBase + (n - 1 - k) from by omega]

/-- ★★★★★★ **THE BRIDGE.**  Everything in it is assembly of pieces already proved:
§12a the cell tidy, §12b the two chain folds, §12b⁷ the nesting bridge, and `relabelGate`
distributing over `seq` (definitional). -/
theorem relocAdder_applyNat (accBase addBase n : Nat) (hv : accBase + n ≤ addBase)
    (f : Nat → Bool) :
    FormalRV.BQAlgo.Gate.applyNat
        (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
          (ascGate (relocUmaGt n accBase addBase) n)) f
      = FormalRV.BQAlgo.Gate.applyNat
          (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase n) f := by
  have hmaj : FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
      (FormalRV.BQAlgo.cuccaro_maj_chain n accBase)
      = headGate (relocMajGt n accBase addBase) n := by
    refine relabel_majChain_eq_headGate _ n accBase _ (fun k hk => ?_)
    rw [relocMajGt_eq]
    exact (relocMajCell_eq accBase addBase n k hk hv).symm
  have huma : FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
      (FormalRV.BQAlgo.cuccaro_uma_chain_reverse n accBase)
      = ascGate (relocUmaGt n accBase addBase) n := by
    refine relabel_umaChainRev_eq_ascGate _ n accBase _ (fun k hk => ?_)
    rw [relocUmaGt_eq]
    exact (relocUmaCell_eq accBase addBase n (n - 1 - k) (by omega) hv).symm
  show FormalRV.BQAlgo.Gate.applyNat (ascGate (relocUmaGt n accBase addBase) n)
        (FormalRV.BQAlgo.Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) f) = _
  rw [← huma, applyNat_ascGate_eq_headGate (relocMajGt n accBase addBase) n f, ← hmaj]
  rfl

/-- ⚠⚠ ANTI-VACUITY for §12d: the two `Gate`s really ARE different terms, so the bridge is not a
restatement of `rfl`.  At `n = 2, accBase = 0, addBase = 4` — the smallest width where the MAJ
chain has two cells and its nesting can differ — they are checked unequal. -/
theorem relocAdder_gate_ne_legacy_as_terms :
    FormalRV.Framework.Gate.seq (ascGate (relocMajGt 2 0 4) 2) (ascGate (relocUmaGt 2 0 4) 2)
      ≠ FormalRV.BQAlgo.relocatedAdderCircuit 0 4 2 := by decide

/-! ### §12e THE ROW — §12c's transplant, with the arithmetic quoted and none re-proved

★ The `assumes` assignment: two contiguous bands and a clean carry.  ⚠ `RelocatedTransport`'s
theorems take an ARBITRARY `f` with `f (addBase+n) = false`, so — unlike `50_Shor.prog`'s adder row,
which had to match `cuccaro_input_F` wire for wire — there is NO legacy encoding to hit.  The
corpus's own assignment IS the `f` those theorems are about. -/

/-- the `assumes` assignment, named.  ⚠ The trailing `|0⟩_q[addBase+n]` factor is a NO-OP on it —
the two band writes never touch that wire — which is what Rail §11b's peel formalises. -/
def encReloc (n accBase addBase x y : Nat) : BasisFn :=
  writeBits (strideWires addBase 1 n) y (writeBits (strideWires accBase 1 n) x (fun _ => false))

theorem encReloc_acc (n accBase addBase x y j : Nat) (hj : j < n) (hv : accBase + n ≤ addBase) :
    encReloc n accBase addBase x y (accBase + j) = Nat.testBit x j := by
  unfold encReloc
  rw [writeBits_stride_off addBase 1 y n _ (accBase + j) (fun i hi he => by omega),
      show accBase + j = accBase + 1 * j from by omega,
      writeBits_stride_at accBase 1 x (by omega) n _ j hj]

theorem encReloc_add (n accBase addBase x y j : Nat) (hj : j < n) :
    encReloc n accBase addBase x y (addBase + j) = Nat.testBit y j := by
  unfold encReloc
  rw [show addBase + j = addBase + 1 * j from by omega,
      writeBits_stride_at addBase 1 y (by omega) n _ j hj]

theorem encReloc_carry (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) :
    encReloc n accBase addBase x y (addBase + n) = false := by
  unfold encReloc
  rw [writeBits_stride_off addBase 1 y n _ (addBase + n) (fun i hi he => by omega),
      writeBits_stride_off accBase 1 x n _ (addBase + n) (fun i hi he => by omega)]

/-- ★ the two register decodes of the `assumes` assignment, quoted through
`decodeReg_eq_mod_of_testBit`.  ⚠ The binder bounds `x, y < 2^n` are what turn `% 2^n` into the
value itself. -/
theorem encReloc_decodes (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase)
    (hx : x < 2^n) (hy : y < 2^n) :
    FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n (encReloc n accBase addBase x y) = x
  ∧ FormalRV.BQAlgo.decodeReg (fun i => addBase + i) n (encReloc n accBase addBase x y) = y := by
  refine ⟨?_, ?_⟩
  · rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n x _
      (fun i hi => encReloc_acc n accBase addBase x y i hi hv)]
    exact Nat.mod_eq_of_lt hx
  · rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n y _
      (fun i hi => encReloc_add n accBase addBase x y i hi)]
    exact Nat.mod_eq_of_lt hy

/-- ★ `Gate.WellTyped` for the parse's own term — §12b″'s `ascGate_wellTyped` over a per-cell
bound.  ⚠ BOUNDED at `k < n`: a cell above the trip count is never built. -/
theorem relocAdder_wellTyped (dim n accBase addBase : Nat)
    (hv : accBase + n ≤ addBase) (hdim : addBase + n + 1 ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim
      (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
        (ascGate (relocUmaGt n accBase addBase) n)) := by
  -- ⚠ `Gate.WellTyped` and `cuccaro_MAJ` are both `def`s that whnf, so the anonymous constructor
  --   reaches the six wire facts directly; `simp only […, if_pos, if_neg]` does NOT fire (those
  --   need their hypothesis as an argument) and leaves the goal in a shape `refine` cannot match.
  refine ⟨ascGate_wellTyped _ (by omega) n (fun k hk => ?_),
          ascGate_wellTyped _ (by omega) n (fun k hk => ?_)⟩
  · rw [relocMajGt_eq]
    by_cases h0 : k = 0
    · subst h0
      rw [if_pos rfl]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
             by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg h0]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
             by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [relocUmaGt_eq]
    by_cases h0 : n - 1 - k = 0
    · rw [if_pos h0]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
    · rw [if_neg h0]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

/-- the trailing `|0⟩_q[addBase+n]` factor of the `assumes` is a NO-OP on the two band writes —
which is exactly what makes `encReloc` (with no carry write in it) the writer's `basisOf`. -/
theorem encReloc_setAt (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) :
    setAt (encReloc n accBase addBase x y) (addBase + n) false
      = encReloc n accBase addBase x y := by
  funext w
  unfold setAt
  by_cases hw : w = addBase + n
  · subst hw
    simp only [beq_self_eq_true, if_true]
    exact (encReloc_carry n accBase addBase x y hv).symm
  · simp only [beq_iff_eq, if_neg hw]

/-! ### §12c′ THE LOWERING, OVER AN ARBITRARY GADGET TABLE

⚠⚠ **THE SEVEN HYPOTHESES BELOW ARE EACH `rfl` AT A CONCRETE `genv`, AND THAT IS THE WHOLE POINT.**
A lowering is a fact about a PARTICULAR gadget table — `elabAt genv … (Circ.call "cuccaroMAJ" …)`
reduces only when `genv.find` computes — so it cannot be proved once for all tables.  What CAN be
shared is everything after: the `if k = 0` split, `toBaseCom_unrollAsc_gate`, and the index
arithmetic.  So the table facts are hypotheses and the reasoning is here.

★ A lane supplies them with `rfl`, `rfl`, `fun _ => rfl`, … — see either paper's `RelocAdder.lean`. -/

theorem relocMajChain_lower_gen (genv : GadgetEnv) (dim n accBase addBase F : Nat)
    (env venv : List (String × Nat))
    (hcall : elabAt genv [] (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => elabAt genv [] (F+5) (("k", 0 + k) :: env)
            (Circ.ite (GPred.isZero (GExpr.var "k"))
              (Circ.call "cuccaroMAJ"
                [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase,
                 GExpr.lit addBase] MapExpr.idM)
              (Circ.call "cuccaroMAJ"
                [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
                 GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
                 GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM)))
          (n - 0))
    (hcell0 : (elabAt genv [] (F+4) (("k", 0 + 0) :: env)
        (Circ.call "cuccaroMAJ"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + accBase)))
            (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + (addBase + n))))
              (Com.embedU (BaseUCom.CCX (0 + (addBase + n)) (0 + accBase) (0 + addBase))))))
    (hcellK : ∀ k : Nat, (elabAt genv [] (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroMAJ"
          [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
           GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
           GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CNOT (0 + (addBase + (0 + k))) (0 + (accBase + (0 + k)))))
            (Com.useq
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + (0 + k))) (0 + (addBase + (0 + k) - 1))))
              (Com.embedU (BaseUCom.CCX (0 + (addBase + (0 + k) - 1)) (0 + (accBase + (0 + k)))
                (0 + (addBase + (0 + k)))))))) :
    (elabAt genv [] (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)) := by
  rw [hcall, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (relocMajGt n accBase addBase) ?_ n
  intro k
  unfold relocMajGt
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have hp : (GPred.isZero (GExpr.var "k")).eval (("k", 0 + 0) :: env) [] = true := by
      simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
    rw [FormalRV.QParam.elab_ite, hp, if_pos rfl, hcell0]
    simp only [Nat.zero_add]
    rfl
  · rw [if_neg hk]
    have hp : (GPred.isZero (GExpr.var "k")).eval (("k", 0 + k) :: env) [] = false := by
      simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hk]
    rw [FormalRV.QParam.elab_ite, hp, if_neg (by decide), hcellK k]
    simp only [Nat.zero_add]
    rfl


/-- ★ the UMA half, over an arbitrary table.  ⚠ Its predicate is `n - 1 - k = 0`, not `k = 0` —
the `.prog` fires the BOUNDARY cell on the LAST trip, because the reversed chain's index is
`n-1-k`.  That asymmetry is the `.prog`'s, and it survives the generalisation unchanged. -/
theorem relocUmaChainRev_lower_gen (genv : GadgetEnv) (dim n accBase addBase F : Nat)
    (env venv : List (String × Nat))
    (hcall : elabAt genv [] (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => elabAt genv [] (F+5) (("k", 0 + k) :: env)
            (Circ.ite (GPred.isZero
                (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))
              (Circ.call "cuccaroUMA"
                [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase,
                 GExpr.lit addBase] MapExpr.idM)
              (Circ.call "cuccaroUMA"
                [GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 2))
                   (GExpr.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit accBase) (GExpr.lit n)) (GExpr.lit 1))
                   (GExpr.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 1))
                   (GExpr.var "k")] MapExpr.idM)))
          (n - 0))
    (hcellB : ∀ k : Nat, (elabAt genv [] (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroUMA"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CCX (0 + (addBase + n)) (0 + accBase) (0 + addBase)))
            (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + (addBase + n))))
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n)) (0 + accBase))))))
    (hcellK : ∀ k : Nat, (elabAt genv [] (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroUMA"
          [GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 2))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit accBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k")] MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CCX (0 + (addBase + n - 2 - (0 + k)))
              (0 + (accBase + n - 1 - (0 + k))) (0 + (addBase + n - 1 - (0 + k)))))
            (Com.useq
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n - 1 - (0 + k)))
                (0 + (addBase + n - 2 - (0 + k)))))
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n - 2 - (0 + k)))
                (0 + (accBase + n - 1 - (0 + k)))))))) :
    (elabAt genv [] (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) := by
  rw [hcall, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (relocUmaGt n accBase addBase) ?_ n
  intro k
  unfold relocUmaGt
  by_cases hk : n - 1 - k = 0
  · rw [if_pos hk]
    have hp : (GPred.isZero
        (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))).eval
        (("k", 0 + k) :: env) [] = true := by
      simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hk]
    rw [FormalRV.QParam.elab_ite, hp, if_pos rfl, hcellB k]
    simp only [Nat.zero_add]
    rfl
  · rw [if_neg hk]
    have hp : (GPred.isZero
        (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))).eval
        (("k", 0 + k) :: env) [] = false := by
      simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hk]
    rw [FormalRV.QParam.elab_ite, hp, if_neg (by decide), hcellK k]
    simp only [Nat.zero_add]
    rfl

/-- ★★★★★★ **THE WHOLE `relocAdder`, LOWERED, OVER AN ARBITRARY TABLE.**
`gateCom` distributes over `seq` definitionally, so the two folds compose into ONE `Gate`.

★ This one takes the two CHAIN lowerings as hypotheses rather than their seven table facts, so a
lane discharges it with the two theorems it just proved plus one `rfl` for the `seq`. -/
theorem relocAdder_lower_gen (genv : GadgetEnv) (dim n accBase addBase F : Nat)
    (env venv : List (String × Nat))
    (hseq : elabAt genv [] (F+9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
      = Circ.seq
          (elabAt genv [] (F+7) env
            (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt genv [] (F+7) env
            (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM)))
    (hmaj : (elabAt genv [] (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)))
    (huma : (elabAt genv [] (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n))) :
    (elabAt genv [] (F+9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (FormalRV.Framework.Gate.seq
                (ascGate (relocMajGt n accBase addBase) n)
                (ascGate (relocUmaGt n accBase addBase) n))) := by
  rw [hseq]
  exact toBaseCom_seq [] venv 0 _ _ _ _ hmaj huma


end FormalRV.QParamSpec.BasisRelocAdder

-- reparse-2026-08-29

