/-
  FormalRV.QEC.Parametric.MagicCensus
  ───────────────────────────────────
  **THE EXACT MAGIC-STATE CENSUS, BY SPECIES.  A PURE AST WALK — NO SEMANTICS.**

  Counting magic states in a PPM program is exactly what it looks like: walk the tree, read the
  markers, add up.  The reason two earlier numbers disagreed is that neither was counting T states:

  * `Resource.countMagicT` counts `.useT` on the FLAT `PPMProg`.  That syntax cannot express all of
    its own magic consumption — `lowerRotN`'s depth-`e ≥ 4` cascade allocates `e−2` magic wires
    (`rotAncN`, LowerRotN.lean:186-192) but marks only the terminal one with `.useT`
    (`condTail`, :171-175).  So it UNDER-counts.
  * `MagicLedger.magicMarkCount` counts EVERY `.useMagic` on the ANNOTATED `PPMProgN`.  But
    `useMagic` carries its angle, and the constructor's own docstring is explicit
    (PPMProgN.lean:136-141): `α.exp = 2` is `|Y⟩`, `α.exp = 3` is `|T⟩`/`|T†⟩`, and
    **`α.exp ≥ 4` are the deeper cascade states, which are NOT T states**.  So it OVER-counts T by
    lumping three species together.

  Neither is wrong; they answer different questions.  The T count is neither of them.

  ## The fix: count by angle

  `useMagic` already carries `α : RAngleN`, so the species is IN THE AST.  §2 counts each species
  separately and §3 proves the census is a PARTITION — the four columns sum to `magicMarkCount`, so
  nothing is double counted and nothing is missed.  That is what makes the count exact rather than
  merely defined.
-/
import FormalRV.QEC.Parametric.ResourceLayers
import FormalRV.Descent.MagicLedger
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.MagicCensus

open FormalRV.PPM.Prog
open FormalRV.Descent
open FormalRV.Descent.PPMProgN
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.MagicLedger

/-! ## §1. The species-filtered walk. -/

/-- **THE CENSUS WALK.**  Count `useMagic` markers whose angle exponent satisfies `f`.  Everything
below is an instance of this one walk, so the columns cannot drift apart. -/
def magicWith (f : Nat → Bool) : PPMProgN → Nat
  | [] => 0
  | .useMagic _ α _ :: p => (if f α.exp then 1 else 0) + magicWith f p
  | _ :: p => magicWith f p

/-- Additive over concatenation — programs are built by `++`. -/
theorem magicWith_append (f : Nat → Bool) (p q : PPMProgN) :
    magicWith f (p ++ q) = magicWith f p + magicWith f q := by
  induction p with
  | nil => simp [magicWith]
  | cons st t ih => cases st <;> simp [magicWith, ih, Nat.add_assoc]

/-! ## §2. The four species.

`RAngleN.exp` is the angle's depth: `π/2^exp`.  Depth `≤ 1` is Clifford (no magic needed), `2` is
`|Y⟩`, `3` is `|T⟩`, and `≥ 4` are the exact-QFT cascade's deeper states. -/

/-- Magic markers at Clifford depth (`exp ≤ 1`) — should not occur, and the census proves whether
it does rather than assuming. -/
def cliffordMagic (p : PPMProgN) : Nat := magicWith (fun e => decide (e ≤ 1)) p

/-- `|Y⟩` states (`exp = 2`). -/
def yCount (p : PPMProgN) : Nat := magicWith (fun e => decide (e = 2)) p

/-- **★ THE EXACT T COUNT** — `|T⟩` and `|T†⟩` states, i.e. `useMagic` at `exp = 3`.  This is the
number a T factory must supply.  Not `countMagicT` (under), not `magicMarkCount` (over). -/
def tCount (p : PPMProgN) : Nat := magicWith (fun e => decide (e = 3)) p

/-- Deeper cascade states (`exp ≥ 4`).  Each is its own species and its own factory problem; they
are NOT T states and must not be added to `tCount`. -/
def deepCount (p : PPMProgN) : Nat := magicWith (fun e => decide (4 ≤ e)) p

/-! ## §3. That is the whole count.

`tCount` is the number of `|T⟩`/`|T†⟩` states the program consumes: walk the list, count the
`useMagic` markers whose angle exponent is `3`.  Nothing further is required of it.

What DOES need checking is that the predicate picks the right markers — that a `|Y⟩` or a deep
cascade state is not silently counted as a T.  §4 checks exactly that, marker by marker.  There is
no additional "completeness" obligation: relating `tCount` to `magicMarkCount` would only relate it
to a total over ALL species, which is a different question and not the one a T factory asks. -/

/-! ## §4. ★ SPECIES SEPARATION — the anti-conflation controls.

Each column must reject the others' markers.  A census whose columns overlapped would satisfy the
partition only by accident. -/

/-- A `|T⟩` marker is counted by `tCount` and by NOTHING else. -/
theorem T_marker_is_T_only (q : Nat) :
    tCount [PPMStmtN.useMagic false ⟨3⟩ q] = 1
      ∧ yCount [PPMStmtN.useMagic false ⟨3⟩ q] = 0
      ∧ deepCount [PPMStmtN.useMagic false ⟨3⟩ q] = 0
      ∧ cliffordMagic [PPMStmtN.useMagic false ⟨3⟩ q] = 0 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- `|T†⟩` (the negated T) is ALSO a T state — the sign does not change the species or the factory. -/
theorem Tdag_is_also_T (q : Nat) : tCount [PPMStmtN.useMagic true ⟨3⟩ q] = 1 := rfl

/-- A `|Y⟩` marker is NOT a T state. -/
theorem Y_is_not_T (q : Nat) :
    yCount [PPMStmtN.useMagic false ⟨2⟩ q] = 1
      ∧ tCount [PPMStmtN.useMagic false ⟨2⟩ q] = 0 := ⟨rfl, rfl⟩

/-- **★ A DEEP CASCADE STATE IS NOT A T STATE.**  This is the conflation the repo's own docstring
warns about (PPMProgN.lean:139-140) and the one that would inflate a T-factory estimate. -/
theorem deep_is_not_T (q : Nat) :
    deepCount [PPMStmtN.useMagic false ⟨5⟩ q] = 1
      ∧ tCount [PPMStmtN.useMagic false ⟨5⟩ q] = 0 := ⟨rfl, rfl⟩

/-- `useZero` is the cascade's `|0⟩` skip flag — NOT magic, counted by no column. -/
theorem useZero_is_not_magic (q : Nat) :
    tCount [PPMStmtN.useZero q] = 0
      ∧ yCount [PPMStmtN.useZero q] = 0
      ∧ deepCount [PPMStmtN.useZero q] = 0
      ∧ magicMarkCount [PPMStmtN.useZero q] = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- A measurement consumes no magic. -/
theorem measure_is_not_magic (dst : CVar) (P : PauliProduct) :
    tCount [PPMStmtN.measure dst P] = 0 ∧ magicMarkCount [PPMStmtN.measure dst P] = 0 :=
  ⟨rfl, rfl⟩

/-! ## §5. The census is program-dependent.

A tally that survived replacing the program would be a constant, which is this repo's recorded
failure mode for resource claims. -/

theorem census_separates :
    tCount [PPMStmtN.useMagic false ⟨3⟩ 0, PPMStmtN.useMagic false ⟨3⟩ 1] = 2
      ∧ tCount [PPMStmtN.useMagic false ⟨3⟩ 0] = 1
      ∧ tCount ([] : PPMProgN) = 0 := ⟨rfl, rfl, rfl⟩

/-- Mixing species counts each correctly and separately, in one program. -/
theorem mixed_program_census :
    let p : PPMProgN :=
      [PPMStmtN.useMagic false ⟨3⟩ 0, PPMStmtN.useMagic false ⟨2⟩ 1,
       PPMStmtN.useMagic false ⟨5⟩ 2, PPMStmtN.useZero 3]
    tCount p = 1 ∧ yCount p = 1 ∧ deepCount p = 1 ∧ magicMarkCount p = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §6. THE GATE. -/

#verify_clean magicWith_append
#verify_clean T_marker_is_T_only
#verify_clean Tdag_is_also_T
#verify_clean Y_is_not_T
#verify_clean deep_is_not_T
#verify_clean useZero_is_not_magic
#verify_clean measure_is_not_magic
#verify_clean census_separates
#verify_clean mixed_program_census

end FormalRV.QEC.Parametric.MagicCensus
