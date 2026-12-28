import FormalRV.QParamSpec.Basis.Rail
-- the separated-band adder and the register-decode bridge.  Both are `#verify_clean` where they
--   live; re-proving either here would be a second rail.
import FormalRV.Arithmetic.Adder.RelocatedTransport
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue

/-!
# Shared separated-band ripple adder

This module proves the parts of `relocAdder`, `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ` and
`cuccaroUMA`, which `CainXu2026.prog` and `GE2021.prog` share, that mention no gadget table. It
transports the interleaved Cuccaro adder to separated bands (`relocate_cuccaro_trip`,
`relabel_majChain_eq_headGate`), defines the `Gate` families the cells denote (`relocMajGt`,
`relocUmaGt`) with the action bridge `relocAdder_applyNat`, and gives the encoding facts a row reads
(`encReloc_decodes`). The lowerings are stated over an arbitrary gadget table
(`relocAdder_lower_gen`).
-/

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

/-! ## §12 `relocAdder` — the existing Cuccaro development proves its arithmetic

`relocAdder` does not need the Cuccaro correctness re-derived.  `FormalRV/Arithmetic/Cuccaro/`
proves the interleaved layout (`cuccaro_input_F`, wires `base + 2i`) while `relocAdder` uses
separated bands, and `FormalRV/Arithmetic/Adder/RelocatedTransport.lean` proves exactly the
separated layout:

    relocatedAdderCircuit accBase addBase n
      = relabelGate (relocate accBase addBase n) (cuccaro_n_bit_adder_full n accBase)

    relocated_sumCorrect      accumulator holds `(x + y) % 2^n`
    relocated_addendRestored  the addend band is returned unchanged
    relocated_ancRestored     the carry at `addBase + n` is returned clean
    relocated_frame           everything outside `[accBase, addBase+n]` is untouched
    relocated_wellTyped       the `Gate.WellTyped` §12c asks for

Those four are the four conjuncts of `spec relocAdder`'s `ensures`, verbatim.  ⇒ **The arithmetic
is done; what `relocAdder` still owes is the shape bridge** — that the `.prog`'s fold is that
`Gate` — which is §12b/§12c's business and not new mathematics.

And the `.prog` was authored against this layer.  `relocate` sends

    carry-in  `accBase`        ↦ `addBase + n`
    augend i  `accBase+2i+1`   ↦ `accBase + i`
    addend i  `accBase+2i+2`   ↦ `addBase + i`

so the relabelled MAJ of trip `k` lands on `(addBase+n, accBase, addBase)` at `k = 0` and on
`(addBase+k-1, accBase+k, addBase+k)` after — which is character for character what
`CainXu2026.prog` writes:

    if k = 0: cuccaroMAJ(addBase + n, accBase, addBase)
    else:     cuccaroMAJ(addBase + k - 1, accBase + k, addBase + k)

That correspondence is derived by hand above and **kernel-checked below**, because a hand
derivation over a four-branch `if` with `%` and `/` is exactly the kind that is plausible and
wrong.  `corpus-gates-are-not-term-equal-to-arithmetic-legacy` is this tree's record of a name
match that was not a term match. -/

/-- **The index correspondence, by kernel.**  `relocate` carries Cuccaro's interleaved trip
`k` onto exactly the three wires `relocMajChain`/`relocUmaChainRev` name.

The `k = 0` case is genuinely different — it is the carry, not an addend — which is why the
`.prog` has an `if k = 0` at all.  Both branches are checked. -/
theorem relocate_cuccaro_trip (accBase addBase n k : Nat)
    (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.Arithmetic.relocate accBase addBase n (accBase + 2*k)
        = (if k = 0 then addBase + n else addBase + (k - 1))
      ∧ FormalRV.Arithmetic.relocate accBase addBase n (accBase + 2*k + 1) = accBase + k
      ∧ FormalRV.Arithmetic.relocate accBase addBase n (accBase + 2*k + 2) = addBase + k := by
  -- `split_ifs <;> omega` throughout: `relocate` is a four-branch `if` over `%` and `/` by the
  --   Literal 2, which `omega` handles natively.  Reducing the modulus by hand first (`simp only`
  --   on the `% 2 = 0` fact) leaves an `if 0 = 1` that `simp` does not discharge.
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : k = 0
    · subst h0
      simp only [Nat.mul_zero, Nat.add_zero]
      unfold FormalRV.Arithmetic.relocate
      split_ifs <;> omega
    · rw [ite_eq_right h0]
      unfold FormalRV.Arithmetic.relocate
      split_ifs <;> omega
  · unfold FormalRV.Arithmetic.relocate
    split_ifs <;> omega
  · unfold FormalRV.Arithmetic.relocate
    split_ifs <;> omega

/-! ### §12a The cell tidy — `relabelGate σ` of Cuccaro's trip `k` is the `.prog`'s cell

§12b‴ says the per-family work in a transplant is exactly one fact about one cell, stated in a
hypothesis rather than inside an induction.  This is that fact, for both halves.

`relabelGate σ (cuccaro_MAJ a b c) = cuccaro_MAJ (σ a) (σ b) (σ c)` is `rfl`: `relabelGate`
distributes over `seq` definitionally and maps each leaf's wires, and `cuccaro_MAJ` is three
leaves.  So the whole content is `relocate_cuccaro_trip`, which is already kernel-checked. -/

theorem relocMajCell_eq (accBase addBase n k : Nat) (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.Arithmetic.relabelGate (FormalRV.Arithmetic.relocate accBase addBase n)
        (FormalRV.Arithmetic.cuccaro_MAJ (accBase + 2*k) (accBase + 2*k + 1) (accBase + 2*k + 2))
      = FormalRV.Arithmetic.cuccaro_MAJ
          (if k = 0 then addBase + n else addBase + (k - 1)) (accBase + k) (addBase + k) := by
  obtain ⟨h0, h1, h2⟩ := relocate_cuccaro_trip accBase addBase n k hk hv
  show FormalRV.Arithmetic.cuccaro_MAJ _ _ _ = _
  rw [h0, h1, h2]

theorem relocUmaCell_eq (accBase addBase n k : Nat) (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.Arithmetic.relabelGate (FormalRV.Arithmetic.relocate accBase addBase n)
        (FormalRV.Arithmetic.cuccaro_UMA (accBase + 2*k) (accBase + 2*k + 1) (accBase + 2*k + 2))
      = FormalRV.Arithmetic.cuccaro_UMA
          (if k = 0 then addBase + n else addBase + (k - 1)) (accBase + k) (addBase + k) := by
  obtain ⟨h0, h1, h2⟩ := relocate_cuccaro_trip accBase addBase n k hk hv
  show FormalRV.Arithmetic.cuccaro_UMA _ _ _ = _
  rw [h0, h1, h2]

/-- **And the `.prog`'s cell is that, verbatim — checked at a concrete trip, not asserted.**

`CainXu2026.prog` writes

    if k = 0: cuccaroMAJ(addBase + n, accBase, addBase)
    else:     cuccaroMAJ(addBase + k - 1, accBase + k, addBase + k)

and the two branches of `relocMajCell_eq`'s right-hand side are exactly those two triples.  At
`accBase = 0, addBase = 4, n = 3` the four trips are pinned below.  A hand reading of a
four-branch `if` over `%` and `/` is precisely what
`corpus-gates-are-not-term-equal-to-arithmetic-legacy` records going wrong, so it is `decide`d. -/
theorem relocMajCell_matches_the_prog_text :
    (FormalRV.Arithmetic.relocate 0 4 3 0, FormalRV.Arithmetic.relocate 0 4 3 1,
     FormalRV.Arithmetic.relocate 0 4 3 2) = (4 + 3, 0, 4)
  ∧ (FormalRV.Arithmetic.relocate 0 4 3 2, FormalRV.Arithmetic.relocate 0 4 3 3,
     FormalRV.Arithmetic.relocate 0 4 3 4) = (4 + 0, 0 + 1, 4 + 1)
  ∧ (FormalRV.Arithmetic.relocate 0 4 3 4, FormalRV.Arithmetic.relocate 0 4 3 5,
     FormalRV.Arithmetic.relocate 0 4 3 6) = (4 + 1, 0 + 2, 4 + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold FormalRV.Arithmetic.relocate; norm_num)

/-! ### §12b The two chain folds — and they need different nestings, which is the point

Measured off the legacy definitions, not assumed:

    cuccaro_maj_chain (n+1) q         = seq (MAJ q …) (cuccaro_maj_chain n (q+2))
    cuccaro_uma_chain_reverse (n+1) q = seq (cuccaro_uma_chain_reverse n (q+2)) (UMA q …)

The MAJ chain is right-nested with the cell first — `headGate`'s shape.  The UMA chain is
left-nested with the cell last and the indices descending — which is `ascGate`'s shape with the
cell family reversed.  So:

* the MAJ half needs §12b⁗'s nesting bridge (the `.prog` loop is ascending, the legacy is
  head-first);
* the UMA half needs no bridge at all — `ascGate (fun k => cell (n-1-k)) n` is the legacy term.

And the `.prog` already reverses its UMA indices: `relocUmaChainRev`'s trip `k` fires at Cuccaro
index `n-1-k` (`if n - 1 - k = 0` … `addBase + n - 2 - k`, `accBase + n - 1 - k`).  Substituting
`i := n-1-k` into §12a's cell turns those two branches into §12a's two branches exactly.  That the
artifact reverses where the legacy reverses is the second independent sign it was authored against
this layer. -/

/-- the MAJ chain, relabelled, is the head-first tree over §12a's cells.
The induction generalises the base (`q ↦ q+2`), because the legacy recursion shifts it. -/
theorem relabel_majChain_eq_headGate (σ : Nat → Nat) :
    ∀ (n q : Nat) (gt : Nat → FormalRV.Framework.Gate),
      (∀ k, k < n → gt k = FormalRV.Arithmetic.relabelGate σ
        (FormalRV.Arithmetic.cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2))) →
      FormalRV.Arithmetic.relabelGate σ (FormalRV.Arithmetic.cuccaro_maj_chain n q) =
      headGate gt n := by
  intro n
  induction n with
  | zero => intro q gt _; rfl
  | succ m ih =>
      intro q gt h
      show FormalRV.Framework.Gate.seq
             (FormalRV.Arithmetic.relabelGate σ
               (FormalRV.Arithmetic.cuccaro_MAJ q (q+1) (q+2)))
             (FormalRV.Arithmetic.relabelGate σ (FormalRV.Arithmetic.cuccaro_maj_chain m (q+2)))
           = FormalRV.Framework.Gate.seq (gt 0) (headGate (fun k => gt (k+1)) m)
      have h0 : gt 0 = FormalRV.Arithmetic.relabelGate σ
          (FormalRV.Arithmetic.cuccaro_MAJ q (q+1) (q+2)) := by
        have := h 0 (by omega); simpa using this
      -- the shifted family arrives as an unapplied lambda; `show` beta-reduces it, and the
      --   index identity is rewritten rather than left to `congr`, which does not reach through
      --   `relabelGate ∘ cuccaro_MAJ` to the three arguments.
      rw [h0, ih (q+2) (fun k => gt (k+1)) (fun k hk => by
        show gt (k+1) = _
        have e : q + 2*(k+1) = q + 2 + 2*k := by omega
        rw [h (k+1) (by omega), e])]

/-- the reversed UMA chain, relabelled, is the ascending tree over the reversed cells —
no nesting bridge needed. -/
theorem relabel_umaChainRev_eq_ascGate (σ : Nat → Nat) :
    ∀ (n q : Nat) (gt : Nat → FormalRV.Framework.Gate),
      (∀ k, k < n → gt k = FormalRV.Arithmetic.relabelGate σ
        (FormalRV.Arithmetic.cuccaro_UMA (q + 2*(n-1-k)) (q + 2*(n-1-k) + 1) (q + 2*(n-1-k) + 2))) →
      FormalRV.Arithmetic.relabelGate σ (FormalRV.Arithmetic.cuccaro_uma_chain_reverse n q)
        = ascGate gt n := by
  intro n
  induction n with
  | zero => intro q gt _; rfl
  | succ m ih =>
      intro q gt h
      show FormalRV.Framework.Gate.seq
             (FormalRV.Arithmetic.relabelGate σ
               (FormalRV.Arithmetic.cuccaro_uma_chain_reverse m (q+2)))
             (FormalRV.Arithmetic.relabelGate σ (FormalRV.Arithmetic.cuccaro_UMA q (q+1) (q+2)))
           = FormalRV.Framework.Gate.seq (ascGate gt m) (gt m)
      have hlast : gt m = FormalRV.Arithmetic.relabelGate σ
          (FormalRV.Arithmetic.cuccaro_UMA q (q+1) (q+2)) := by
        have e : m + 1 - 1 - m = 0 := by omega
        rw [h m (by omega), e]
        norm_num
      rw [hlast, ih (q+2) gt (fun k hk => by
        have e : q + 2*(m + 1 - 1 - k) = q + 2 + 2*(m - 1 - k) := by omega
        rw [h k (by omega), e])]

/-- Anti-vacuity for §12b: both hypotheses are inhabited at the real cell family, so neither
fold lemma is discharging an empty premise.  Instantiated at the identity relabel, where the two
sides are still genuinely different trees. -/
theorem relabel_chain_hyps_are_satisfiable (q : Nat) :
    FormalRV.Arithmetic.relabelGate id (FormalRV.Arithmetic.cuccaro_maj_chain 2 q)
      = headGate (fun k => FormalRV.Arithmetic.relabelGate id
          (FormalRV.Arithmetic.cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2))) 2
  ∧ FormalRV.Arithmetic.relabelGate id (FormalRV.Arithmetic.cuccaro_uma_chain_reverse 2 q)
      = ascGate (fun k => FormalRV.Arithmetic.relabelGate id
          (FormalRV.Arithmetic.cuccaro_UMA (q + 2*(2-1-k)) (q + 2*(2-1-k) + 1)
            (q + 2*(2-1-k) + 2))) 2 :=
  ⟨relabel_majChain_eq_headGate id 2 q _ (fun _ _ => rfl),
   relabel_umaChainRev_eq_ascGate id 2 q _ (fun _ _ => rfl)⟩

/-! ### §12c The circuit — the parse is the two ascending folds

`gateCom` distributes over `seq` definitionally, so all of `relocAdder` lowers to one `Gate`:
`Gate.seq (ascGate majGt n) (ascGate umaGt n)` — the term §12d's transplant is handed.

**`elab_call` substitutes the parameters into the body; it does not extend the environment.**
`elab_call` in `FormalRV/QParam/Elab.lean` is `d.body.substE (d.params.zip (args.map …))` elaborated
in the same `env`.  So the cell's environment is just `("k", lo + k) :: env` — the loop binder and
nothing else — and the gadget's own `n`/`accBase`/`addBase` appear as literals inside the
substituted body, not as bindings.  Guessing an extended environment here is the natural mistake and
it costs a build.

Fuel `F+9`, a chain of nine consumers with none skippable: `.call relocAdder`, the body's `.seq`,
`.call relocMajChain`, `elab_forRange`, the cell's `.ite`, `.call cuccaroMAJ`, then the callee's two
`.seq`s and its leaves. -/

/-- the MAJ cell family the `.prog` writes, as a `Gate` — §12a's right-hand side. -/
def relocMajGt (n accBase addBase : Nat) (k : Nat) : FormalRV.Framework.Gate :=
  if k = 0 then FormalRV.Arithmetic.cuccaro_MAJ (addBase + n) accBase addBase
  else FormalRV.Arithmetic.cuccaro_MAJ (addBase + k - 1) (accBase + k) (addBase + k)

/-- the UMA cell family, at the `.prog`'s reversed index. -/
def relocUmaGt (n accBase addBase : Nat) (k : Nat) : FormalRV.Framework.Gate :=
  if n - 1 - k = 0 then FormalRV.Arithmetic.cuccaro_UMA (addBase + n) accBase addBase
  else FormalRV.Arithmetic.cuccaro_UMA (addBase + n - 2 - k) (accBase + n - 1 - k)
         (addBase + n - 1 - k)

/-! ### §12d The action bridge — the parse's `Gate` and the legacy `Gate` are the same map

They are **not** the same term, and this is the whole reason §12b⁷ exists.  The parse gives
`Gate.seq (ascGate majGt n) (ascGate umaGt n)`; the legacy is
`relabelGate σ (cuccaro_n_bit_adder_full n accBase)`, whose MAJ half is right-nested.  As `Gate`s
they differ (checked below).  As `BasisFn → BasisFn` they agree, because `applyNat (seq a b) f` is
`applyNat b (applyNat a f)` and composition is associative.

The cell families need a shape step first.  `relocMajGt` puts its `if` outside `cuccaro_MAJ`
(choosing between two whole gates, which is how the `.prog` reads); §12a's cell lemma puts it inside
the first argument (which is how `relocate` produces it).  Those are equal but not syntactically —
at `k = 0` one says `accBase` where the other says `accBase + 0`. -/

/-- `relocMajGt`, with the `if` pushed inside — §12a's shape. -/
theorem relocMajGt_eq (n accBase addBase k : Nat) :
    relocMajGt n accBase addBase k
      = FormalRV.Arithmetic.cuccaro_MAJ (if k = 0 then addBase + n else addBase + (k - 1))
          (accBase + k) (addBase + k) := by
  unfold relocMajGt
  by_cases h : k = 0
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right h, show addBase + k - 1 = addBase + (k - 1) from by omega]

/-- the same for `relocUmaGt`, at the reversed index `n-1-k`. -/
theorem relocUmaGt_eq (n accBase addBase k : Nat) :
    relocUmaGt n accBase addBase k
      = FormalRV.Arithmetic.cuccaro_UMA
          (if n - 1 - k = 0 then addBase + n else addBase + (n - 1 - k - 1))
          (accBase + (n - 1 - k)) (addBase + (n - 1 - k)) := by
  unfold relocUmaGt
  by_cases h : n - 1 - k = 0
  · rw [ite_eq_left h, ite_eq_left h, h]; simp
  · rw [ite_eq_right h, ite_eq_right h,
        show addBase + n - 2 - k = addBase + (n - 1 - k - 1) from by omega,
        show accBase + n - 1 - k = accBase + (n - 1 - k) from by omega,
        show addBase + n - 1 - k = addBase + (n - 1 - k) from by omega]

/-- **The bridge.**  Everything in it is assembly of pieces already proved:
§12a the cell tidy, §12b the two chain folds, §12b⁷ the nesting bridge, and `relabelGate`
distributing over `seq` (definitional). -/
theorem relocAdder_applyNat (accBase addBase n : Nat) (hv : accBase + n ≤ addBase)
    (f : Nat → Bool) :
    FormalRV.Arithmetic.Gate.applyNat
        (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
          (ascGate (relocUmaGt n accBase addBase) n)) f
      = FormalRV.Arithmetic.Gate.applyNat
          (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase n) f := by
  have hmaj : FormalRV.Arithmetic.relabelGate (FormalRV.Arithmetic.relocate accBase addBase n)
      (FormalRV.Arithmetic.cuccaro_maj_chain n accBase)
      = headGate (relocMajGt n accBase addBase) n := by
    refine relabel_majChain_eq_headGate _ n accBase _ (fun k hk => ?_)
    rw [relocMajGt_eq]
    exact (relocMajCell_eq accBase addBase n k hk hv).symm
  have huma : FormalRV.Arithmetic.relabelGate (FormalRV.Arithmetic.relocate accBase addBase n)
      (FormalRV.Arithmetic.cuccaro_uma_chain_reverse n accBase)
      = ascGate (relocUmaGt n accBase addBase) n := by
    refine relabel_umaChainRev_eq_ascGate _ n accBase _ (fun k hk => ?_)
    rw [relocUmaGt_eq]
    exact (relocUmaCell_eq accBase addBase n (n - 1 - k) (by omega) hv).symm
  show FormalRV.Arithmetic.Gate.applyNat (ascGate (relocUmaGt n accBase addBase) n)
        (FormalRV.Arithmetic.Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) f) = _
  rw [← huma, applyNat_ascGate_eq_headGate (relocMajGt n accBase addBase) n f, ← hmaj]
  rfl

/-- Anti-vacuity for §12d: the two `Gate`s really are different terms, so the bridge is not a
restatement of `rfl`.  At `n = 2, accBase = 0, addBase = 4` — the smallest width where the MAJ
chain has two cells and its nesting can differ — they are checked unequal. -/
theorem relocAdder_gate_ne_legacy_as_terms :
    FormalRV.Framework.Gate.seq (ascGate (relocMajGt 2 0 4) 2) (ascGate (relocUmaGt 2 0 4) 2)
      ≠ FormalRV.Arithmetic.relocatedAdderCircuit 0 4 2 := by decide

/-! ### §12e The row — §12c's transplant, with the arithmetic quoted and none re-proved

The `assumes` assignment: two contiguous bands and a clean carry.  `RelocatedTransport`'s
theorems take an arbitrary `f` with `f (addBase+n) = false`, so — unlike `Shor.prog`'s adder row,
which had to match `cuccaro_input_F` wire for wire — there is no legacy encoding to hit.  The
corpus's own assignment is the `f` those theorems are about. -/

/-- the `assumes` assignment, named.  The trailing `|0⟩_q[addBase+n]` factor is a no-op on it —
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

/-- the two register decodes of the `assumes` assignment, quoted through
`decodeReg_eq_mod_of_testBit`.  The binder bounds `x, y < 2^n` are what turn `% 2^n` into the
value itself. -/
theorem encReloc_decodes (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase)
    (hx : x < 2^n) (hy : y < 2^n) :
    FormalRV.Arithmetic.decodeReg (fun i => accBase + i) n (encReloc n accBase addBase x y) = x
  ∧ FormalRV.Arithmetic.decodeReg (fun i => addBase + i) n (encReloc n accBase addBase x y) =
    y := by
  refine ⟨?_, ?_⟩
  · rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ n x _
      (fun i hi => encReloc_acc n accBase addBase x y i hi hv)]
    exact Nat.mod_eq_of_lt hx
  · rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ n y _
      (fun i hi => encReloc_add n accBase addBase x y i hi)]
    exact Nat.mod_eq_of_lt hy

/-- `Gate.WellTyped` for the parse's own term — §12b″'s `ascGate_wellTyped` over a per-cell
bound.  Bounded at `k < n`: a cell above the trip count is never built. -/
theorem relocAdder_wellTyped (dim n accBase addBase : Nat)
    (hv : accBase + n ≤ addBase) (hdim : addBase + n + 1 ≤ dim) :
    FormalRV.Arithmetic.Gate.WellTyped dim
      (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
        (ascGate (relocUmaGt n accBase addBase) n)) := by
  -- `Gate.WellTyped` and `cuccaro_MAJ` are both `def`s that whnf, so the anonymous constructor
  --   reaches the six wire facts directly; `simp only […, ite_eq_left, ite_eq_right]` does not fire
  --   (those need their hypothesis as an argument) and leaves the goal in a shape `refine` cannot
  --   match.
  refine ⟨ascGate_wellTyped _ (by omega) n (fun k hk => ?_),
          ascGate_wellTyped _ (by omega) n (fun k hk => ?_)⟩
  · rw [relocMajGt_eq]
    by_cases h0 : k = 0
    · subst h0
      rw [ite_eq_left rfl]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
             by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [ite_eq_right h0]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
             by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [relocUmaGt_eq]
    by_cases h0 : n - 1 - k = 0
    · rw [ite_eq_left h0]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
    · rw [ite_eq_right h0]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

/-- the trailing `|0⟩_q[addBase+n]` factor of the `assumes` is a no-op on the two band writes —
which is exactly what makes `encReloc` (with no carry write in it) the writer's `basisOf`. -/
theorem encReloc_setAt (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) :
    setAt (encReloc n accBase addBase x y) (addBase + n) false
      = encReloc n accBase addBase x y := by
  funext w
  unfold setAt
  by_cases hw : w = addBase + n
  · subst hw
    simp only [beq_self_eq_true, ite_true]
    exact (encReloc_carry n accBase addBase x y hv).symm
  · simp only [beq_iff_eq, ite_eq_right hw]

/-! ### §12c′ The lowering, over an arbitrary gadget table

**The seven hypotheses below are each `rfl` at a concrete `genv`, and that is the whole point.**
A lowering is a fact about a particular gadget table — `elabAt genv … (Circ.call "cuccaroMAJ" …)`
reduces only when `genv.find` computes — so it cannot be proved once for all tables.  What can be
shared is everything after: the `if k = 0` split, `toBaseCom_unrollAsc_gate`, and the index
arithmetic.  So the table facts are hypotheses and the reasoning is here.

A lane supplies them with `rfl`, `rfl`, `fun _ => rfl`, … — see either paper's `RelocAdder.lean`. -/

theorem relocMajChain_lower_gen {aenv : ArrEnv}
    (genv : GadgetEnv) (dim n accBase addBase F : Nat)
    (env venv : List (String × Nat))
    (hcall : elabAt genv aenv (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => elabAt genv aenv (F+5) (("k", 0 + k) :: env)
            (Circ.ite (GPred.isZero (GExpr.var "k"))
              (Circ.call "cuccaroMAJ"
                [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase,
                 GExpr.lit addBase] MapExpr.idM)
              (Circ.call "cuccaroMAJ"
                [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
                 GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
                 GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM)))
          (n - 0))
    (hcell0 : (elabAt genv aenv (F+4) (("k", 0 + 0) :: env)
        (Circ.call "cuccaroMAJ"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
        = some (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + accBase)))
            (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + (addBase + n))))
              (Com.embedU (BaseUCom.CCX (0 + (addBase + n)) (0 + accBase) (0 + addBase))))))
    (hcellK : ∀ k : Nat, (elabAt genv aenv (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroMAJ"
          [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
           GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
           GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM)).toBaseCom aenv dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CNOT (0 + (addBase + (0 + k))) (0 + (accBase + (0 + k)))))
            (Com.useq
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + (0 + k))) (0 + (addBase + (0 + k) - 1))))
              (Com.embedU (BaseUCom.CCX (0 + (addBase + (0 + k) - 1)) (0 + (accBase + (0 + k)))
                (0 + (addBase + (0 + k)))))))) :
    (elabAt genv aenv (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)) := by
  rw [hcall, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate aenv venv 0 _ (relocMajGt n accBase addBase) ?_ n
  intro k
  unfold relocMajGt
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    have hp : (GPred.isZero (GExpr.var "k")).eval (("k", 0 + 0) :: env) aenv = true := by
      simp [GPred.eval, nexpr_eval]
    rw [FormalRV.QParam.elab_ite, hp, ite_eq_left rfl, hcell0]
    simp only [Nat.zero_add]
    rfl
  · rw [ite_eq_right hk]
    have hp : (GPred.isZero (GExpr.var "k")).eval (("k", 0 + k) :: env) aenv = false := by
      simp [GPred.eval, nexpr_eval, hk]
    rw [FormalRV.QParam.elab_ite, hp, ite_eq_right (by decide), hcellK k]
    simp only [Nat.zero_add]
    rfl


/-- the UMA half, over an arbitrary table.  Its predicate is `n - 1 - k = 0`, not `k = 0` —
the `.prog` fires the boundary cell on the last trip, because the reversed chain's index is
`n-1-k`.  That asymmetry is the `.prog`'s, and it survives the generalisation unchanged. -/
theorem relocUmaChainRev_lower_gen {aenv : ArrEnv}
    (genv : GadgetEnv) (dim n accBase addBase F : Nat)
    (env venv : List (String × Nat))
    (hcall : elabAt genv aenv (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => elabAt genv aenv (F+5) (("k", 0 + k) :: env)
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
    (hcellB : ∀ k : Nat, (elabAt genv aenv (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroUMA"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CCX (0 + (addBase + n)) (0 + accBase) (0 + addBase)))
            (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + (addBase + n))))
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n)) (0 + accBase))))))
    (hcellK : ∀ k : Nat, (elabAt genv aenv (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroUMA"
          [GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 2))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit accBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k")] MapExpr.idM)).toBaseCom aenv dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CCX (0 + (addBase + n - 2 - (0 + k)))
              (0 + (accBase + n - 1 - (0 + k))) (0 + (addBase + n - 1 - (0 + k)))))
            (Com.useq
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n - 1 - (0 + k)))
                (0 + (addBase + n - 2 - (0 + k)))))
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n - 2 - (0 + k)))
                (0 + (accBase + n - 1 - (0 + k)))))))) :
    (elabAt genv aenv (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) := by
  rw [hcall, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate aenv venv 0 _ (relocUmaGt n accBase addBase) ?_ n
  intro k
  unfold relocUmaGt
  by_cases hk : n - 1 - k = 0
  · rw [ite_eq_left hk]
    have hp : (GPred.isZero
        (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))).eval
        (("k", 0 + k) :: env) aenv = true := by
      simp [GPred.eval, nexpr_eval, hk]
    rw [FormalRV.QParam.elab_ite, hp, ite_eq_left rfl, hcellB k]
    simp only [Nat.zero_add]
    rfl
  · rw [ite_eq_right hk]
    have hp : (GPred.isZero
        (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))).eval
        (("k", 0 + k) :: env) aenv = false := by
      simp [GPred.eval, nexpr_eval, hk]
    rw [FormalRV.QParam.elab_ite, hp, ite_eq_right (by decide), hcellK k]
    simp only [Nat.zero_add]
    rfl

/-- **The whole `relocAdder`, lowered, over an arbitrary table.**
`gateCom` distributes over `seq` definitionally, so the two folds compose into one `Gate`.

This one takes the two chain lowerings as hypotheses rather than their seven table facts, so a
lane discharges it with the two theorems it just proved plus one `rfl` for the `seq`. -/
theorem relocAdder_lower_gen {aenv : ArrEnv}
    (genv : GadgetEnv) (dim n accBase addBase F : Nat)
    (env venv : List (String × Nat))
    (hseq : elabAt genv aenv (F+9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
      = Circ.seq
          (elabAt genv aenv (F+7) env
            (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt genv aenv (F+7) env
            (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM)))
    (hmaj : (elabAt genv aenv (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)))
    (huma : (elabAt genv aenv (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n))) :
    (elabAt genv aenv (F+9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (FormalRV.Framework.Gate.seq
                (ascGate (relocMajGt n accBase addBase) n)
                (ascGate (relocUmaGt n accBase addBase) n))) := by
  rw [hseq]
  exact toBaseCom_seq aenv venv 0 _ _ _ _ hmaj huma


end FormalRV.QParamSpec.BasisRelocAdder
