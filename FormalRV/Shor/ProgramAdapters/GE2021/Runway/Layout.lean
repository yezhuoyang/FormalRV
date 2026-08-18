/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Layout
  ──────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **`Contract.LayoutSafe`** (via `CircIR.confinedTo`) for GE2021's
  carry-runway adder, at ALL parameters and with no `decide`.  Nothing else.

  ## What this module DELIBERATELY does not import

  * `GE2021/Runway/Anchor.lean` — the layout column needs no lowering, no `Represents`, no
    `Equiv`, and no `CircGateBridge`.  Its whole dependency is the AST in `Runway/Base.lean`.
  * `GE2021/Runway/Cost.lean`, `Functional.lean`, `ValueGate.lean`, `Value.lean`, `Witness.lean`.
  * `FormalRV.Arithmetic.AdderContract` / `AdderContractBackends` — the family is indexed by
    `Unit`, so no contract call-site record is needed.
  * `FormalRV.Shor.RunwayWindowed.RunwayLayout`'s value theory.

  * `FormalRV.Contract.Instances.CircIR` — the `Circ` SEMANTICS.  A footprint claim is a property
    of the emitted term, so it imports the SYNTAX tier (`CircSyntax`) and stops there.  The
    predicate is still spelled `CircIR.confinedTo`: both files share one namespace.

  Verified in isolation: this exact import list compiles all five theorems.

  Moved verbatim from `GE2021RunwayCertificate` §4.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## THE LAYOUT COLUMN — at ALL parameters, with no `decide`

Measured before proving: at eight `(bits, gSep, pieceLen, q)` tuples the piece supports are
pairwise disjoint and EXACTLY tile `[q, q + pieceCount·(2·pieceLen+1))` — `|wires|` is
`pieceCount·(2·pieceLen+1)` on the nose.  The bound is NUMERICALLY the pre-repair one, because
the accumulator bands contribute `pieceCount·pieceLen` and the addend+carry bands
`pieceCount·(pieceLen+1)`.

⚠ WHAT THE CONTIGUOUS REPAIR CHANGED, AND WHAT IT DID NOT.  `gRunwayAdd_confined` and
`gRunwayAdd_layoutSafe` keep their statements verbatim.  But the pre-repair docstrings claimed
"stride equals span and consecutive pieces are flush" and "piece `p` occupies
`[q+p·(2L+1), q+(p+1)·(2L+1))`", and BOTH are now FALSE: a piece is TWO intervals, not one.
Measured at `(6,3,4,0)`: piece 0 = `{0,1,2,3} ∪ {8,…,12}`, piece 1 = `{4,5,6,7} ∪ {13,…,17}` —
still disjoint, still an exact tiling of `[0,18)`, but interleaved AS BLOCKS.  That is precisely
what a carry runway needs: the two accumulator bands are adjacent, so the register is contiguous,
while each piece's carry stays inside its own addend block.

The other structural change is the body: the relocated MAJ/UMA cells are `Circ.ite`s, and
`Circ.wires` on `.ite` returns the CHOSEN branch's list (`CircSyntax.lean:770-774`), so no single
wire equation is correct in every environment.  Each body therefore gets TWO `rfl` lemmas, one per
branch, and they are combined by `confinedTo_ite`. -/

theorem lit0_eval (env : VarEnv) (aenv : ArrEnv) : (GExpr.lit 0).eval env aenv = 0 := rfl

/-! ### The missing structural rule

`CircIR.confinedTo_ite` DOES NOT EXIST — `Contract/Instances/CircSyntax.lean:760` records that
`grep confinedTo_ite|_cif|_ctrl` returns 0 and that only the `confinedIn` version exists (at :764).
It is authored HERE rather than there so the repair's blast radius stays inside the GE2021 column;
if a second consumer appears it should move next to `confinedIn_ite`. -/

theorem confinedTo_ite (env : VarEnv) (aenv : ArrEnv) (lo hi : Unit → Nat) (c : Unit)
    (pe : GPred) (a b : Circ)
    (ha : CircIR.confinedTo env aenv lo hi c a) (hb : CircIR.confinedTo env aenv lo hi c b) :
    CircIR.confinedTo env aenv lo hi c (Circ.ite pe a b) := by
  intro w hw
  by_cases h : pe.eval env aenv = true
  · rw [show (Circ.ite pe a b).wires env aenv = a.wires env aenv from by
          simp only [Circ.wires]; rw [if_pos h]] at hw
    exact ha w hw
  · rw [show (Circ.ite pe a b).wires env aenv = b.wires env aenv from by
          simp only [Circ.wires]; rw [if_neg h]] at hw
    exact hb w hw

/-! ### The four branch wire lists, all `rfl`

Read them against `anc/estimate_costs.py:164-166`: the accumulator wire is `q + k·pieceLen + j`
and the addend wire is `q + pieceCount·pieceLen + k·(pieceLen+1) + j`.

Note the descending index `pieceLen - 1 - j` in the UMA pair: the shipped `relocUmaChainRev` does
NOT use `forRangeDown`, it hand-encodes descent as `pieceLen - 1 - k` over an ASCENDING `forRange`
(`GidneyPrograms.lean:631-638`), so writing it that way is FAITHFUL rather than a re-derivation,
and is what makes the lemma close by `rfl`.  Truncated `Nat` subtraction is safe because the
confinement proof needs only an UPPER bound and `x - 1 ≤ x`. -/

/-- MAJ body, the `k ≠ 0` branch. -/
theorem relocMajBody_hi_wires (bits gSep pieceLen q k j : Nat) (aenv : ArrEnv) :
    (Circ.seq (.CX (.add rwAddBaseE (.var "k")) (.add rwAccBaseE (.var "k")))
      (.seq (.CX (.add rwAddBaseE (.var "k")) (.add rwAddBaseE (.sub (.var "k") (.lit 1))))
        (.CCX (.add rwAddBaseE (.sub (.var "k") (.lit 1))) (.add rwAccBaseE (.var "k"))
              (.add rwAddBaseE (.var "k"))))).wires
        (("k", j) :: ("p", k) :: rwEnvOf bits gSep pieceLen q) aenv
      = [ q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + j, q + k * pieceLen + j
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + j
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + (j - 1)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + (j - 1)
        , q + k * pieceLen + j
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + j ] := rfl

/-- MAJ body, the `k = 0` branch (the carry-in cell at `addBase + pieceLen`). -/
theorem relocMajBody_lo_wires (bits gSep pieceLen q k j : Nat) (aenv : ArrEnv) :
    (Circ.seq (.CX rwAddBaseE rwAccBaseE)
      (.seq (.CX rwAddBaseE (.add rwAddBaseE (.var "pieceLen")))
        (.CCX (.add rwAddBaseE (.var "pieceLen")) rwAccBaseE rwAddBaseE))).wires
        (("k", j) :: ("p", k) :: rwEnvOf bits gSep pieceLen q) aenv
      = [ q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1), q + k * pieceLen
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + pieceLen
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + pieceLen
        , q + k * pieceLen
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) ] := rfl

/-- UMA body, the `pieceLen-1-k ≠ 0` branch. -/
theorem relocUmaBody_hi_wires (bits gSep pieceLen q k j : Nat) (aenv : ArrEnv) :
    (Circ.seq
      (.CCX (.add rwAddBaseE (.sub (.sub (.sub (.var "pieceLen") (.lit 1)) (.var "k")) (.lit 1)))
            (.add rwAccBaseE (.sub (.sub (.var "pieceLen") (.lit 1)) (.var "k")))
            (.add rwAddBaseE (.sub (.sub (.var "pieceLen") (.lit 1)) (.var "k"))))
      (.seq (.CX (.add rwAddBaseE (.sub (.sub (.var "pieceLen") (.lit 1)) (.var "k")))
                 (.add rwAddBaseE
                   (.sub (.sub (.sub (.var "pieceLen") (.lit 1)) (.var "k")) (.lit 1))))
        (.CX (.add rwAddBaseE
               (.sub (.sub (.sub (.var "pieceLen") (.lit 1)) (.var "k")) (.lit 1)))
             (.add rwAccBaseE (.sub (.sub (.var "pieceLen") (.lit 1)) (.var "k")))))).wires
        (("k", j) :: ("p", k) :: rwEnvOf bits gSep pieceLen q) aenv
      = [ q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + (pieceLen - 1 - j - 1)
        , q + k * pieceLen + (pieceLen - 1 - j)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + (pieceLen - 1 - j)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + (pieceLen - 1 - j)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + (pieceLen - 1 - j - 1)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + (pieceLen - 1 - j - 1)
        , q + k * pieceLen + (pieceLen - 1 - j) ] := rfl

/-- UMA body, the `pieceLen-1-k = 0` branch. -/
theorem relocUmaBody_lo_wires (bits gSep pieceLen q k j : Nat) (aenv : ArrEnv) :
    (Circ.seq (.CCX (.add rwAddBaseE (.var "pieceLen")) rwAccBaseE rwAddBaseE)
      (.seq (.CX rwAddBaseE (.add rwAddBaseE (.var "pieceLen")))
        (.CX (.add rwAddBaseE (.var "pieceLen")) rwAccBaseE))).wires
        (("k", j) :: ("p", k) :: rwEnvOf bits gSep pieceLen q) aenv
      = [ q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + pieceLen
        , q + k * pieceLen
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1)
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + pieceLen
        , q + pieceCount bits gSep * pieceLen + k * (pieceLen + 1) + pieceLen
        , q + k * pieceLen ] := rfl

/-- **★ THE FOOTPRINT, AT EVERY PARAMETER.**  The whole carry-runway adder touches only
`[q, q + pieceCount·(2·pieceLen+1))`.  Piece `p` occupies TWO intervals — its accumulator
`[q + p·L, q + (p+1)·L)` inside `[q, q + pieceCount·L)`, and its addend+carry
`[A + p·(L+1), A + (p+1)·(L+1))` inside `[A, A + pieceCount·(L+1))` with
`A = q + pieceCount·L` — and the two families each tile their half FLUSH, which is what lets each
piece's `AdderContract.restoresBorrowed` leave the other pieces' results alone. -/
theorem gRunwayAdd_confined (bits gSep pieceLen q : Nat) (aenv : ArrEnv) :
    CircIR.confinedTo (rwEnvOf bits gSep pieceLen q) aenv
      (fun _ : Unit => q) (fun _ => q + pieceCount bits gSep * (2 * pieceLen + 1)) () rwAdder := by
  rw [rwAdder_eq]
  apply CircIR.confinedTo_forRange
  intro k hk
  have hk' : k < pieceCount bits gSep := hk
  have hacc : k * pieceLen + pieceLen ≤ pieceCount bits gSep * pieceLen := by
    calc k * pieceLen + pieceLen = (k + 1) * pieceLen := by ring
      _ ≤ pieceCount bits gSep * pieceLen := Nat.mul_le_mul_right _ (by omega)
  have hadd : k * (pieceLen + 1) + (pieceLen + 1) ≤ pieceCount bits gSep * (pieceLen + 1) := by
    calc k * (pieceLen + 1) + (pieceLen + 1) = (k + 1) * (pieceLen + 1) := by ring
      _ ≤ pieceCount bits gSep * (pieceLen + 1) := Nat.mul_le_mul_right _ (by omega)
  have hspan : pieceCount bits gSep * pieceLen + pieceCount bits gSep * (pieceLen + 1)
      = pieceCount bits gSep * (2 * pieceLen + 1) := by ring
  apply CircIR.confinedTo_seq
  · apply CircIR.confinedTo_forRange
    intro j hj
    have hj' : j < pieceLen := hj
    apply confinedTo_ite
    · intro w hw
      simp only [lit0_eval, Nat.zero_add] at hw
      rw [relocMajBody_hi_wires] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      dsimp only
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> omega
    · intro w hw
      simp only [lit0_eval, Nat.zero_add] at hw
      rw [relocMajBody_lo_wires] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      dsimp only
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> omega
  · apply CircIR.confinedTo_forRange
    intro j hj
    have hj' : j < pieceLen := hj
    apply confinedTo_ite
    · intro w hw
      simp only [lit0_eval, Nat.zero_add] at hw
      rw [relocUmaBody_hi_wires] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      dsimp only
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> omega
    · intro w hw
      simp only [lit0_eval, Nat.zero_add] at hw
      rw [relocUmaBody_lo_wires] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      dsimp only
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> omega

/-- `LayoutSafe` for the footprint predicate: it holds unconditionally, so `Pre` is `True`. -/
theorem gRunwayAdd_layoutSafe (bits gSep pieceLen q : Nat) (aenv : ArrEnv) :
    LayoutSafe
      (CircIR.confinedTo (rwEnvOf bits gSep pieceLen q) aenv
        (fun _ : Unit => q) (fun _ => q + pieceCount bits gSep * (2 * pieceLen + 1)))
      (fun _ => True) (fun _ => rwAdder) :=
  fun _ _ => gRunwayAdd_confined bits gSep pieceLen q aenv

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.lit0_eval
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.confinedTo_ite
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocMajBody_hi_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocMajBody_lo_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocUmaBody_hi_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocUmaBody_lo_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_confined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_layoutSafe
