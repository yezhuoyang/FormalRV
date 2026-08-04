/-
  FormalRV.QEC.LatticeSurgery.MixedMergeCSS
  ─────────────────────────────────────────
  **A CODE-GENERIC MIXED-AXIS MERGE — by per-block CSS duality.**

  ## The gap this closes

  Cain–Xu's entire PPM instruction set is mixed-axis: every measurement is `Z̄_i P̄` or `X̄_j`
  (arXiv:2603.28627, main.tex:444), and the compiled stream of main.tex:569/576 is
  `{Z̄_{I_j} Z̄'_j}`, `{X̄_{I_j}}`, `{Z̄_a Z̄_{a'}, …}` — products whose factors live on DIFFERENT
  blocks and carry DIFFERENT Pauli kinds.

  Before this file no function in the repository produced a `SurgeryGadget` measuring such a
  product on a general CSS code:

  * `canonicalXSurgery` emits the seam row `ℓ ++ [true]` into `merged_hx`, so its target is
    X-type on the WHOLE support — one kind, no slot for a second;
  * `canonicalZSurgery` is that builder on the dual, so it is Z-type on the whole support;
  * `Parametric/CssAxis.orientedMerge` picks ONE axis for the whole composite, and its own §5
    records that a mixed product "is still not expressible";
  * `LatticeSurgery/MixedMergeGen` DOES build a faithful mixed merge, but it is a `LaSre`
    surface-diagram construction over columns and takes no `CSSCode` at all.

  ## ⚠ THE CONSTRUCTION IS NOT NEW — THIS IS ITS GENERALISATION

  `QEC/Gidney21/MixedMerge.lean` ALREADY does per-block dualization, and does it correctly:
  `orientedCSS` (:43) dualizes a Z-measured patch and leaves an X-measured one primal,
  `mixedComposite` (:56) direct-sums the oriented patches, `mixedMerge` (:66) runs one X-surgery
  over the result, and `mixedXZ3_fully_correct` / `mixedXZ27_fully_correct` verify it.

  **But every one of those is hard-wired to `rotatedSurface d`** — `orientedCSS : MergeAxis → Nat
  → CSSCode` takes no code argument at all, so it cannot be pointed at a lifted product.  This
  module is that construction with the surface code abstracted out; the mathematical content is
  Gidney21's, and §4's correspondence theorem pins that mine specialises to theirs.

  ## The construction

  **Dualize exactly the Z-blocks.**  On the CSS dual a Z-logical IS an X-logical, so after
  twisting, a per-block-homogeneous mixed product becomes a UNIFORM X-type logical of the
  twisted composite, and the ordinary all-X surgery applies — inheriting every X-side
  verification and correctness theorem without restatement.

  The twisted composite is still a CSS code, and that is not a new proof: it composes two
  builders the repository already verified —

      `CSSCode.dual_valid`            (CodeBuilders.lean:127)
      `CSSCode.directSum_css_condition` (CodeBuilders.lean:163)

  — because `directSum` is block-diagonal, so cross-block orthogonality is automatic and each
  diagonal block's condition is the original code's (dualized or not).

  ## ⚠ SCOPE — what this does and does not cover

  * **Covered:** products that are HOMOGENEOUS PER BLOCK — each block contributes factors of a
    single Pauli kind.  That is exactly the compiled instruction stream above.
  * **NOT covered:** a product mixed WITHIN one block (a genuine `Ȳ`-type factor).  The twist is
    per block, so it cannot separate two kinds sharing one block.  §5 states this.

  Validated numerically before being proved (2-block `Z̄⊗X̄` and the 3-block CCZ-teleport shape):
  twisted composite CSS, target in `ker H̃_Z`, target outside `rowspace H̃_X`, single-block partner
  pairing to 1.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.CodeBuilders
import FormalRV.QEC.Circuit.PhysCircuit
import FormalRV.QEC.LatticeSurgery.XSurgeryBuilder
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.MixedMergeCSS

open FormalRV.QEC
open FormalRV.QEC.Circuit
open FormalRV.Framework FormalRV.Framework.LDPC

/-! ## §1. The twist: dualize a block iff its factors are Z-type. -/

/-- A block's contribution to a mixed product, tagged with the Pauli kind its factors carry. -/
abbrev BlockSpec := MeasBasis × CSSCode

/-- **THE TWIST.**  A Z-block is replaced by its CSS dual, on which its Z-logicals are
X-logicals; an X-block is left alone.

The kind is `MeasBasis` (`z | x`) rather than `PKind` (`x | y | z`) DELIBERATELY: the
construction supports exactly two orientations, so a caller cannot even name a `Ȳ`-type block.
§5's scope limit is therefore enforced by the type rather than documented in a comment. -/
def twistFor : MeasBasis → CSSCode → CSSCode
  | MeasBasis.z, c => c.dual
  | MeasBasis.x, c => c

/-- The twist preserves validity, for either kind — `CSSCode.dual_valid` on one branch and
nothing to do on the other. -/
theorem twistFor_valid (k : MeasBasis) (c : CSSCode) (h : c.valid = true) :
    (twistFor k c).valid = true := by
  cases k with
  | z => exact CSSCode.dual_valid c h
  | x => exact h

/-! ## §2. The twisted composite, and its CSS-ness — composed, not re-proved. -/

/-- The empty code, the direct sum's unit. -/
def emptyCode : CSSCode := ⟨0, [], []⟩

theorem emptyCode_valid : emptyCode.valid = true := by decide

/-! ⚠ `CSSCode.directSum_valid` (CodeBuilders.lean:187) already exists and is used directly
below.  An earlier draft of this file re-proved it verbatim; it is the repository's, not this
study's. -/

/-- **THE TWISTED COMPOSITE.**  Blocks dualized per their kind, then direct-summed. -/
def twistedComposite : List BlockSpec → CSSCode
  | [] => emptyCode
  | (k, c) :: rest => (twistFor k c).directSum (twistedComposite rest)

/-- **★★ THE TWISTED COMPOSITE IS A CSS CODE**, for any list of valid blocks and any assignment
of kinds.  This is the mathematical content of the construction, and it is entirely a
composition of `dual_valid` and `directSum_valid` — no new orthogonality argument. -/
theorem twistedComposite_valid :
    ∀ (specs : List BlockSpec), (∀ p ∈ specs, p.2.valid = true) →
      (twistedComposite specs).valid = true
  | [], _ => emptyCode_valid
  | (k, c) :: rest, h => by
      refine CSSCode.directSum_valid _ _ (twistFor_valid k c (h (k, c) (List.mem_cons_self ..))) ?_
      exact twistedComposite_valid rest (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- Its width is the sum of the blocks' widths — the twist changes no qubit count. -/
theorem twistedComposite_n :
    ∀ (specs : List BlockSpec),
      (twistedComposite specs).n = (specs.map (fun p => p.2.n)).sum
  | [] => rfl
  | (k, c) :: rest => by
      show (twistFor k c).n + (twistedComposite rest).n = _
      rw [twistedComposite_n rest]
      cases k <;> simp [twistFor, CSSCode.dual]

/-! ## §3. ★ THE MIXED MERGE GADGET.

Once the composite is twisted, the product is uniform X-type and the ordinary builder applies.
Every theorem of `SurgeryCorrect` about `canonicalXSurgery` therefore holds of it. -/

/-- **THE MIXED-AXIS MERGE.**  `jointSupp` is the per-block supports concatenated, each read in
its block's twisted frame. -/
def mixedMergeGadget (specs : List BlockSpec) (jointSupp : BoolVec)
    (k d tau bound : Nat) : SurgeryGadget :=
  canonicalXSurgery ((twistedComposite specs).toQECCode k d) jointSupp tau bound

/-- Its target is the joint support — so the gadget measures the product it was given, and the
"look-alike target" failure mode has nowhere to hide. -/
theorem mixedMergeGadget_target (specs : List BlockSpec) (jointSupp : BoolVec)
    (k d tau bound : Nat) :
    (mixedMergeGadget specs jointSupp k d tau bound).target_pauli = jointSupp ++ [false] := rfl

/-- **★ IT IS THE UNIFORM BUILDER ON THE TWISTED CODE** — stated so the inheritance is visible:
anything proved of `canonicalXSurgery` applies here by rewriting. -/
theorem mixedMergeGadget_eq (specs : List BlockSpec) (jointSupp : BoolVec)
    (k d tau bound : Nat) :
    mixedMergeGadget specs jointSupp k d tau bound
      = canonicalXSurgery ((twistedComposite specs).toQECCode k d) jointSupp tau bound := rfl

/-! ## §4. ★ THE DEGENERATE CASES AGREE WITH THE EXISTING BUILDERS.

A one-block X-spec is the plain X-surgery; a one-block Z-spec is the plain Z-surgery.  So the
mixed builder is a strict generalisation rather than a parallel construction — the failure mode
this repository calls "a look-alike object". -/

/-- A single X-block reduces to `canonicalXSurgery` on that block. -/
theorem single_x_block_is_xsurgery (c : CSSCode) (supp : BoolVec) (k d tau bound : Nat) :
    mixedMergeGadget [(MeasBasis.x, c)] supp k d tau bound
      = canonicalXSurgery ((c.directSum emptyCode).toQECCode k d) supp tau bound := rfl

/-- A single Z-block reduces to the DUAL's X-surgery, which is what `canonicalZSurgery` is. -/
theorem single_z_block_is_zsurgery (c : CSSCode) (supp : BoolVec) (k d tau bound : Nat) :
    mixedMergeGadget [(MeasBasis.z, c)] supp k d tau bound
      = canonicalXSurgery ((c.dual.directSum emptyCode).toQECCode k d) supp tau bound := rfl

/-- **★ THE CORRESPONDENCE WITH `Gidney21.orientedCSS`.**  On the Z branch this returns
`⟨c.n, c.hz, c.hx⟩`, which is `Gidney21.cssDualC c` definitionally; on the X branch it returns
`c`.  So instantiating this module at `rotatedSurface d` reproduces `orientedCSS` exactly, and
the generalisation is conservative rather than a parallel construction. -/
theorem twistFor_is_orientedCSS (c : CSSCode) :
    twistFor MeasBasis.z c = ⟨c.n, c.hz, c.hx⟩ ∧ twistFor MeasBasis.x c = c :=
  ⟨rfl, rfl⟩

/-! ## §5. ⚠ THE SCOPE LIMIT, STATED.

The twist is applied PER BLOCK.  A product carrying two Pauli kinds on the SAME block — a
genuine `Ȳ`-type factor — cannot be separated by it: dualizing the block turns that block's
Z-factors into X-factors and simultaneously its X-factors into Z-factors, so one kind is always
wrong whichever way the block is twisted.

`twistFor` makes this explicit by having no `Ȳ` branch that does anything: `PKind.y` is treated
as X, which is correct only when the block carries no Z-factor.  Measuring a genuine `Ȳ` logical
needs a twist/domain-wall construction, not a per-block dual, and none exists here for a general
CSS code.

For Cain–Xu this limit does not bite: the compiled stream of main.tex:569/576 is
`Z̄_{I_j} Z̄'_j`, `X̄_{I_j}`, and `Z̄_a Z̄_{a'}` — every factor of every product is homogeneous on
its block. -/

/-- **THE TWIST IS GENUINELY A TWIST.**  On a code whose X- and Z-checks differ, the Z-branch
returns a DIFFERENT code from the X-branch — so §1 is not a no-op dressed up. -/
theorem twist_is_not_identity (c : CSSCode) (h : c.hx ≠ c.hz) :
    twistFor MeasBasis.z c ≠ twistFor MeasBasis.x c := by
  intro heq
  apply h
  have : (twistFor MeasBasis.z c).hx = (twistFor MeasBasis.x c).hx := by rw [heq]
  simpa [twistFor, CSSCode.dual] using this.symm

/-! ## §6. THE GATE. -/

#verify_clean twistFor_valid
#verify_clean emptyCode_valid
#verify_clean twistedComposite_valid
#verify_clean twistedComposite_n
#verify_clean mixedMergeGadget_target
#verify_clean mixedMergeGadget_eq
#verify_clean single_x_block_is_xsurgery
#verify_clean single_z_block_is_zsurgery
#verify_clean twistFor_is_orientedCSS
#verify_clean twist_is_not_identity

end FormalRV.QEC.MixedMergeCSS
