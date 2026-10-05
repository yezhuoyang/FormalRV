import FormalRV.Descent.LowerRotN
import FormalRV.Descent.CoherentPPM
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★★ THE EMITTER'S GADGETS ARE THE PROVED LOWERING — the local rules, verified

## The gap this closes

There are TWO lowerings of a Pauli-product rotation in this tree, and only one of them is proved.

  * `Descent.LowerRotN.lowerRotN` — the GROUND rule.  `lowerRotN_denote_deep` and
    `lowerFlatN_denote` say what it means, as a matrix, at every depth.
  * `CoherentPPM.quarterRot` / `injectTRot` — what the EMITTER actually produces, through
    `rotToPPM`.  Its evidence was numeric (`scripts/validation/validate_ppm_numeric.py`) and nothing more.

So every matrix theorem in the PPM lane was about a program the compiler does not emit.  That is the
same shape of gap as the `lowerFlatN` twin: a theorem naming one constant while the emitter names
another.

## What is proved here

The two lowerings of a π/4 rotation differ in exactly two ways, and BOTH are semantically inert:

  1. the emitter interleaves `record` statements, which are the identity on the quantum state; and
  2. the emitter splits the correction — `correct [c] P` then `correct [c+1] P` — where `lowerRotN`
     writes ONE `correct [c, c+1] P` on the XOR parity.

§2 proves the split agrees with the XOR, and the reason is exactly that **a Pauli squares to the
identity**: on the branch where both outcomes are 1 the XOR fires nothing, and the split fires `P`
twice.  §3 puts the two together, so `progDenote` of the emitter's block IS `progDenote` of the
proved one — and every theorem about `lowerRotN` transfers to what the compiler emits.

⚠⚠ **§4 IS WHAT STOPS THIS BEING ABOUT A LOOK-ALIKE.**  §3's `quarterBlockEmitted` is a
hand-written list; a proof about it would say nothing unless that list really is what `lower`
produces.  §4 pins it against `lower` itself, by `decide`, on a concrete rotation.
-/

namespace FormalRV.Descent.EmitterGadgetSoundness

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.AngleDepth
open FormalRV.Shor.Program.GateLang (Circ)
open Matrix

set_option autoImplicit false

/-! ## §1. A `record` IS TRANSPARENT.

It copies an already-bound PPM outcome into the higher program's record register: classical
bookkeeping, no projector, no unitary, and it binds no slot — so it cannot even shift the outcome
trace the statements after it read. -/

theorem progDenote_record (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (dst src : Nat) (p : PPMProg) :
    progDenote d ω outs (.record dst src :: p) = progDenote d ω outs p := by
  show progDenote d ω (outs ++ List.replicate 0 (ω outs.length)) p
        * stmtDenote d outs (ω outs.length) (.record dst src) = _
  simp [stmtDenote]

/-! ## §2. ★★★★★★ **THE SPLIT CORRECTION IS THE XOR CORRECTION.**

⚠ THE LOAD-BEARING FACT IS `P · P = 1`.  On the branch where both outcomes are `1` the XOR parity
is `0`, so `lowerRotN` applies NOTHING — while the emitter applies `P` twice.  These agree only
because a Pauli product is an involution.  Without that the two lowerings would differ on a quarter
of the branches, which is exactly the kind of defect a spot check at one outcome misses. -/

/-- ★★★★★★ **THE CORE IDENTITY.**  Two single-outcome corrections by `P` compose to the ONE
XOR-parity correction by `P`.  ⚠ THE LOAD-BEARING FACT IS `P · P = 1`: on the branch where both
outcomes are `1` the XOR parity is `0`, so the combined form applies NOTHING while the split form
applies `P` twice.  They agree only because a Pauli product is an involution. -/
theorem stmtDenote_correct_split (d : Nat) (outs : List Bool) (b : Bool)
    (c c' : Nat) (P : PauliProduct) :
    stmtDenote d outs b (.correct [c'] P []) * stmtDenote d outs b (.correct [c] P [])
      = stmtDenote d outs b (.correct [c, c'] P []) := by
  -- ⚠ `axisMat d [] = 1` holds by DEFEQ through `kindFn [] = fun _ => .I`; this is the idiom
  --   `ToPPM/Embed.lean:89` and `TensorHigh.lean:226` already use, not a second proof of it.
  have hnil : axisMat d ([] : PauliProduct) = 1 := opsMat_one d
  have hx : xorParity outs [c, c'] = (xorParity outs [c] ^^ xorParity outs [c']) := by
    simp [xorParity]
  simp only [stmtDenote, hx]
  cases h1 : xorParity outs [c] <;> cases h2 : xorParity outs [c'] <;>
    simp [hnil, axisMat_mul_self]

/-- The same, with an arbitrary tail: a correction binds no slot, so the outcome trace the tail
reads is untouched by either form. -/
theorem progDenote_correct_split (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (c c' : Nat) (P : PauliProduct) (p : PPMProg) :
    progDenote d ω outs (.correct [c] P [] :: .correct [c'] P [] :: p)
      = progDenote d ω outs (.correct [c, c'] P [] :: p) := by
  simp only [progDenote, PPMStmt.binds, List.replicate_zero, List.append_nil]
  rw [mul_assoc, stmtDenote_correct_split]

/-- Congruence through one statement: equal tails give equal programs. -/
theorem progDenote_cons_congr (d : Nat) (ω : Nat → Bool) (st : PPMStmt) (p q : PPMProg)
    (h : ∀ outs, progDenote d ω outs p = progDenote d ω outs q) (outs : List Bool) :
    progDenote d ω outs (st :: p) = progDenote d ω outs (st :: q) := by
  simp only [progDenote, h]

/-! ## §3. ★★★★★★ **THE EMITTER'S π/4 BLOCK IS `lowerRotN`'s.** -/

/-- The block `rotToPPM`'s depth-2 arm produces, once `events` and `alloc` have grounded it: the
same two measurements, each followed by its record export, then the correction SPLIT across the two
outcomes, then the sign frame. -/
def quarterBlockEmitted (a c r₀ r₁ : Nat) (P : PauliProduct) (neg : Bool) : PPMProg :=
  [.measure c (P ++ [⟨a, .z⟩]), .record r₀ c,
   .measure (c + 1) [⟨a, .x⟩],  .record r₁ (c + 1),
   .correct [c] P [], .correct [c + 1] P []]
  ++ (if neg then [PPMStmt.frame P] else [])

/-- ★★★★★★ **THE LOCAL RULE, VERIFIED.**  What the emitter produces for a π/4 rotation denotes
exactly what the proved ground lowering does — so `lowerRotN_denote_deep` and everything above it
now say something about the compiler's own output. -/
theorem quarterBlock_denote (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (a c r₀ r₁ : Nat) (P : PauliProduct) (neg : Bool) :
    progDenote d ω outs (quarterBlockEmitted a c r₀ r₁ P neg)
      = progDenote d ω outs (lowerRotN a c ⟨neg, ⟨2⟩, P⟩) := by
  have inner : ∀ (tl : PPMProg) (o : List Bool),
      progDenote d ω o (PPMStmt.record r₀ c :: .measure (c + 1) [⟨a, .x⟩]
                        :: .record r₁ (c + 1) :: .correct [c] P [] :: .correct [c + 1] P [] :: tl)
        = progDenote d ω o (.measure (c + 1) [⟨a, .x⟩] :: .correct [c, c + 1] P [] :: tl) := by
    intro tl o
    rw [progDenote_record]
    exact progDenote_cons_congr d ω _ _ _
      (fun o' => by rw [progDenote_record, progDenote_correct_split]) o
  cases neg <;>
    simp only [quarterBlockEmitted, lowerRotN, List.append_assoc, List.cons_append,
      List.nil_append, if_true, if_false] <;>
    exact progDenote_cons_congr d ω _ _ _ (fun o => inner _ o) outs

/-! ## §4. ⚠⚠ THE PIN — `quarterBlockEmitted` IS WHAT `lower` PRODUCES.

Without this §3 is a theorem about a hand-written list.  `Rz q 1` is `rzRotSym q 1`, a NEGATIVE
rotation at depth `1 + 1 = 2`, so it takes the `neg` arm. -/

#guard (FormalRV.QParamPPM.lower [] [] 1 (Circ.Rz (.lit 0) (.lit 1))).getD []
        == quarterBlockEmitted 2 0 0 1 [⟨0, .z⟩] true

-- ⚠ AND THE PIN IS DISCRIMINATING: the POSITIVE block is a different program, so §4 is not
--   satisfied by any block whatever.
#guard quarterBlockEmitted 2 0 0 1 [⟨0, .z⟩] true
        != quarterBlockEmitted 2 0 0 1 [⟨0, .z⟩] false

/-! ## §5. ⚠ ANTI-VACUITY — the two lowerings really are DIFFERENT PROGRAMS.

If they were equal as lists, §3 would be `rfl` and would have proved nothing about the split. -/

#guard quarterBlockEmitted 2 0 0 1 [⟨0, .z⟩] true
        != lowerRotN 2 0 (⟨true, ⟨2⟩, [⟨0, .z⟩]⟩ : RotN)

-- ★ and the difference is exactly the two things §1 and §2 are about: the emitter's block is
--   LONGER (two records) and its corrections are SPLIT.
#guard (quarterBlockEmitted 2 0 0 1 [⟨0, .z⟩] true).length
        > (lowerRotN 2 0 (⟨true, ⟨2⟩, [⟨0, .z⟩]⟩ : RotN)).length

/-! ## §6. ★★★ THE TWO CLIFFORD-FREE RULES — depth 0 and depth 1.

`rotToPPM` sends depth 0 to `.nop` and depth 1 to `.frameP`.  `lowerRotN` sends them to `[]` and
`[.frame axis]`.  These agree on the nose, and the point of proving it is that the AGREEMENT is what
transfers the ground theorems — not that either side is individually obvious.

⚠ DEPTH 0 DROPS A GLOBAL PHASE ON BOTH SIDES.  `exp(∓iπP) = −I`, and neither lowering emits
anything for it.  That is a real (if harmless) loss, and what matters here is that the two lowerings
lose exactly the same thing — a compiler that dropped it on one rail and kept it on the other would
disagree by a sign. -/

theorem depthZero_denote (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (a c : Nat) (P : PauliProduct) (neg : Bool) :
    progDenote d ω outs (lowerRotN a c ⟨neg, ⟨0⟩, P⟩) = 1 := rfl

/-- ★★★ The emitter's depth-1 block IS `lowerRotN`'s — the same single frame update. -/
theorem depthOne_denote (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (a c : Nat) (P : PauliProduct) (neg : Bool) :
    progDenote d ω outs [PPMStmt.frame P]
      = progDenote d ω outs (lowerRotN a c ⟨neg, ⟨1⟩, P⟩) := rfl

-- ⚠ THE PIN: `Rz q 0` is `rzRotSym q 0`, depth `0 + 1 = 1`, so this is the depth-1 rule and the
--   emitter really does compile it to one frame update and nothing else.
#guard (FormalRV.QParamPPM.lower [] [] 1 (Circ.Rz (.lit 0) (.lit 0))).getD []
        == [PPMStmt.frame [⟨0, .z⟩]]

-- ⚠ AND THE SIGN IS DROPPED AT DEPTH 1, ON BOTH RAILS.  `frameP` carries no sign field, so the
--   positive and negative depth-1 rotations compile to the SAME program.  Recorded rather than
--   hidden: it is a ±i global phase, and `lowerRotN` drops it too (`depthOne_denote` holds for
--   every `neg`), so the two lowerings still agree — which is all this file claims.
#guard lowerRotN 2 0 (⟨true, ⟨1⟩, [⟨0, .z⟩]⟩ : RotN)
        == lowerRotN 2 0 (⟨false, ⟨1⟩, [⟨0, .z⟩]⟩ : RotN)

/-! ## §7. ⚠⚠ WHAT IS NOT PROVED HERE — the π/8 rule's INJECTION IDENTITY.

The depth-3 lowerings are not bookkeeping variants of each other; they are DIFFERENT ALGORITHMS.

    lowerRotN:  useT a ⨾ measure (P ++ Z_a) ⨾ measureSel [c] (Y_a | X_a) ⨾ correct …   (4 stmts)
    emitter:    a plain Z/X injection, then a CONDITIONAL `quarterRot` gated on the first outcome,
                then an unconditional `quarterRot` for the sign — 18 ground statements

★ TWO OF THE EMITTER'S THREE THIRDS ARE NOW COVERED.  The final `quarterRot` is §3 verbatim, and
the gated middle third is §9 (`quarterBlockGated_denote_on`): with its gate on it denotes the same
thing as the ungated block, hence the same as `lowerRotN`'s π/4 lowering.

⚠ WHAT REMAINS IS THE INJECTION IDENTITY ITSELF: `lowerRotN` measures a TWISTED basis (`Y_a`,
selected by the first outcome) where the emitter measures `X_a` and repairs with the S-gadget.  The
claim "measuring `Y_a` ≡ measuring `X_a` then applying the quarter rotation" is a fact about the
`|T⟩` RESOURCE STATE, not about statement bookkeeping — `progDenote` alone cannot state it, because
it quantifies over all inputs while the identity holds only on states whose resource site carries
`|T⟩`.  It needs the `stateOver`/`ancAmps` machinery `lowerFlat_denote` uses.  That is the one
remaining local rule, and it is named here rather than implied. -/

/-! ## §8. THE GATING LEMMAS — what a `cond`-wrapped gadget becomes on the ground rail.

`alloc` renders `cond m (…)` by GATING each inner statement: a measurement becomes a `measureSel`
selecting between the real axis and the FLAG wire, and a correction becomes a `correctQ` whose
monomial is the gate ANDed with the original outcome.  These four lemmas say what those denote, and
they are unconditional — no state hypothesis, no branch assumption. -/

theorem stmtDenote_measureSel_pos (d : Nat) (outs : List Bool) (b : Bool)
    (sel : List Nat) (dst : Nat) (Pt Pe : PauliProduct) (h : xorParity outs sel = true) :
    stmtDenote d outs b (.measureSel sel dst Pt Pe) = stmtDenote d outs b (.measure dst Pt) := by
  simp [stmtDenote, h]

theorem stmtDenote_measureSel_neg (d : Nat) (outs : List Bool) (b : Bool)
    (sel : List Nat) (dst : Nat) (Pt Pe : PauliProduct) (h : xorParity outs sel = false) :
    stmtDenote d outs b (.measureSel sel dst Pt Pe) = stmtDenote d outs b (.measure dst Pe) := by
  simp [stmtDenote, h]

/-- ★★ **A GATED CORRECTION, WITH THE GATE ON.**  `alloc` turns `cond g (cond m (frame P))` into
`correctQ [[g, m]] P []`, whose monomial is the AND.  With `g` true that is exactly the plain
single-outcome correction — which is what lets §2's split identity apply to a gated block. -/
theorem stmtDenote_correctQ_gate_on (d : Nat) (outs : List Bool) (b : Bool)
    (g c : Nat) (P : PauliProduct) (h : outs.getD g false = true) :
    stmtDenote d outs b (.correctQ [[g, c]] P []) = stmtDenote d outs b (.correct [c] P []) := by
  -- ⚠ `simp` normalises `List.getD` to the `getElem?` form, so the hypothesis has to be moved
  --   into that form or it simply does not fire.
  have h' : outs[g]?.getD false = true := by simpa [List.getD] using h
  simp [stmtDenote, qParity, andParity, xorParity, h', List.all_cons, List.all_nil]

/-- ★★ **AND WITH THE GATE OFF IT IS THE IDENTITY.**  Nothing is corrected, because nothing ran. -/
theorem stmtDenote_correctQ_gate_off (d : Nat) (outs : List Bool) (b : Bool)
    (g c : Nat) (P : PauliProduct) (h : outs.getD g false = false) :
    stmtDenote d outs b (.correctQ [[g, c]] P []) = 1 := by
  have hnil : axisMat d ([] : PauliProduct) = 1 := opsMat_one d
  have h' : outs[g]?.getD false = false := by simpa [List.getD] using h
  simp [stmtDenote, qParity, andParity, h', hnil, List.all_cons, List.all_nil]

/-! ## §9. ★★★★★ **THE GATED QUARTER-ROTATION, ON THE BRANCH WHERE ITS GATE FIRES.**

This is the middle third of the emitter's π/8 block.  With the gate on, it denotes exactly what the
proved quarter block denotes — so the T rule's Clifford repair is covered by §3 rather than needing
its own argument. -/

/-- The gated form `alloc` emits for `cond g (quarterRot …)`. -/
def quarterBlockGated (g a c r₀ r₁ flag : Nat) (P : PauliProduct) : PPMProg :=
  [.measureSel [g] c (P ++ [⟨a, .z⟩]) [⟨flag, .z⟩], .record r₀ c,
   .measureSel [g] (c + 1) [⟨a, .x⟩] [⟨flag, .z⟩],  .record r₁ (c + 1),
   .correctQ [[g, c]] P [], .correctQ [[g, c + 1]] P []]

/-- ★★★★★ With the gate ON at every point the block reads it, the gated block denotes the UNGATED
one — and §3 already identified that with `lowerRotN`'s.

⚠ `hg` IS STATED OVER EVERY EXTENSION OF THE TRACE, not just `outs`, because the block BINDS TWO
SLOTS as it runs: statements after the first measurement read a longer trace.  The hypothesis is
what a caller has anyway — the gate is a slot bound EARLIER, so extending the trace cannot change
it — but stating it this way keeps the proof free of list-index arithmetic. -/
theorem quarterBlockGated_denote_on (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (g a c r₀ r₁ flag : Nat) (P : PauliProduct)
    (hg : ∀ ext : List Bool, (outs ++ ext).getD g false = true) :
    progDenote d ω outs (quarterBlockGated g a c r₀ r₁ flag P)
      = progDenote d ω outs (quarterBlockEmitted a c r₀ r₁ P false) := by
  have hx : ∀ ext : List Bool, xorParity (outs ++ ext) [g] = true := by
    intro ext
    -- ⚠ `simp` normalises `List.getD` to `getElem?`; the hypothesis must be moved into that form
    --   or it does not fire.  Same trap as §8.
    have h' : (outs ++ ext)[g]?.getD false = true := by simpa [List.getD] using hg ext
    simp [xorParity, List.getD, h']
  have hx0 : xorParity outs [g] = true := by simpa using hx []
  simp only [quarterBlockGated, quarterBlockEmitted, Bool.false_eq_true, if_false,
    List.append_nil, progDenote, PPMStmt.binds, List.replicate_zero, List.replicate_one,
    List.append_assoc]
  rw [stmtDenote_measureSel_pos _ _ _ _ _ _ _ hx0,
      stmtDenote_measureSel_pos _ _ _ _ _ _ _ (hx _),
      stmtDenote_correctQ_gate_on _ _ _ _ _ _ (hg _),
      stmtDenote_correctQ_gate_on _ _ _ _ _ _ (hg _)]

/-! ## §10. ★★★★★★ **THE π/8 RULE — WHY THE EMITTER'S EXTRA GADGET IS NECESSARY, AND WHY IT WORKS.**

`CoherentPPM`'s `injectTRot` cannot measure the twisted basis `lowerRot` uses: the parametric AST
has `cond` but no NEGATED `cond`, so it cannot select between two axes.  It measures `X` on both
branches instead and repairs the difference with a gated `quarterRot`.

`TBlock`'s two new branch lemmas say what measuring `X` on the `a = 1` branch actually gives —
`rotOf (−π/8)`, the rotation with the WRONG SIGN — and §10a is the repair:

    rotOf (π/4) P · rotOf (−π/8) P = rotOf (π/8) P

So the `a = 0` branch (`tBlock_branch_00`, `rotOf (π/8)`) and the `a = 1` branch (wrong sign, then
the gated π/4) **land on the same rotation**.  That is the content of the π/8 local rule, and it is
now a theorem rather than a numeric observation. -/

/-- ★★★★★★ **THE SIGN REPAIR.**  A π/4 rotation about the same axis turns the `a = 1` branch's
`rotOf (−π/8)` into the `rotOf (π/8)` the `a = 0` branch already has.  ⚠ `hM` — the axis is an
involution — is the same hypothesis §2's split correction needs; a Pauli product satisfies it by
`axisMat_mul_self`. -/
theorem eighth_sign_repair {N : Nat} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M * M = 1) :
    rotOf (Real.pi / 4) M * rotOf (-(Real.pi / 8)) M = rotOf (Real.pi / 8) M := by
  rw [rotOf_mul_same hM]
  norm_num
  ring_nf

/-- ★★★★★ **THE TWO BRANCHES AGREE.**  Stated over an arbitrary Pauli axis, so it is the rule and
not an instance: whatever the first outcome was, the emitter's block performs `exp(−i(π/8)P)`. -/
theorem eighth_branches_agree (n : Nat) (P : PauliProduct) (ψ : Fin (2 ^ n) → ℂ) :
    (rotOf (Real.pi / 4) (axisMat n P)).mulVec
        ((rotOf (-(Real.pi / 8)) (axisMat n P)).mulVec ψ)
      = (rotOf (Real.pi / 8) (axisMat n P)).mulVec ψ := by
  rw [Matrix.mulVec_mulVec, eighth_sign_repair (axisMat_mul_self n P)]

/-! ### §10a. ⚠ ANTI-VACUITY — the repair is not the identity, and the sign really is inverted. -/

/-- ★ THE REPAIR IS NOT A NO-OP, AND IT ADDS EXACTLY THE RIGHT ANGLE.  If the `a = 1` branch's
angle already equalled the `a = 0` branch's, the gated gadget would be dead weight — it does not,
and the π/4 the gadget contributes is precisely the difference. -/
theorem eighth_repair_moves_the_angle :
    Real.pi / 4 + -(Real.pi / 8) = Real.pi / 8 ∧ -(Real.pi / 8) ≠ Real.pi / 8 := by
  refine ⟨by ring, ?_⟩
  intro h
  have := Real.pi_pos
  linarith

/-! ## §11. ★★★★★★ **THE π/8 BASE INJECTION, END TO END.**

§10 identified the pieces; this composes the FIRST of them into a single statement about the block
the emitter actually emits, on the state it is entitled to assume: data tensored with `|T⟩`.

The four branches are §`TBlock`'s four lemmas — two of which (`_10_X`, `_11_X`) had to be proved
because the emitter measures `X` where `lowerRot` measures the twisted `Y`.  The emitted
`correct [c+1] P` cleans up the `P` that the `b = 1` branches carry, and `P · P = 1` is what makes
that work — the same involution §2 needed. -/

/-- The angle the base injection lands on: the intended `π/8` when the joint outcome is `0`, and the
INVERTED `−π/8` when it is `1`.  §10's gated `quarterRot` repairs the second. -/
noncomputable def eighthAngle (o₀ : Bool) : ℝ := if o₀ then -(Real.pi / 8) else Real.pi / 8

/-- The branch scalar the base injection carries. -/
noncomputable def eighthScalar (o₀ o₁ : Bool) : ℂ :=
  (if o₀ && o₁ then -(2⁻¹ : ℂ) else (2⁻¹ : ℂ)) * phaseC (Real.pi / 8)

/-- The resource site's collapsed amplitude. -/
noncomputable def eighthAncOut (o₁ : Bool) : ℂ := if o₁ then -1 else 1

/-- The base injection `rotToPPM`'s depth-3 arm emits, grounded: measure `P ⊗ Z_a`, measure `X_a`,
correct by `P` on the second outcome — with the two record exports interleaved. -/
def eighthBaseEmitted (a c r₀ r₁ : Nat) (P : PauliProduct) : PPMProg :=
  [.measure c (P ++ [⟨a, .z⟩]), .record r₀ c,
   .measure (c + 1) [⟨a, .x⟩],  .record r₁ (c + 1),
   .correct [c + 1] P []]

/-- ★★★★★★ **THE BASE INJECTION IS EXACTLY A ±π/8 ROTATION, ON EVERY BRANCH.**  The sign depends on
the joint outcome — which is the whole reason the emitter carries a gated repair gadget. -/
theorem eighthBase_denote (n : Nat) (P : PauliProduct)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ n)
    (hk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (ω : Nat → Bool) (outs : List Bool) (r₀ r₁ : Nat) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (n + 1) ω outs (eighthBaseEmitted n outs.length r₀ r₁ P)).mulVec
        (tensorHigh n 1 (phaseC (Real.pi / 4)) ψ)
      = eighthScalar (ω outs.length) (ω (outs.length + 1))
          • tensorHigh n 1 (eighthAncOut (ω (outs.length + 1)))
              ((rotOf (eighthAngle (ω outs.length)) (axisMat n P)).mulVec ψ) := by
  have hnil : axisMat (n + 1) ([] : PauliProduct) = 1 := opsMat_one (n + 1)
  simp only [eighthBaseEmitted, eighthScalar, eighthAncOut, eighthAngle, progDenote,
    PPMStmt.binds, List.replicate_zero, List.replicate_one, List.append_nil, stmtDenote,
    Matrix.one_mul, Matrix.mul_one]
  -- ⚠ the traces the later statements read must be normalised BEFORE the branch lemmas can fire:
  --   `(outs ++ [x]).length` is `outs.length + 1`, and the parity is over a two-element extension.
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, xorParity_single, getD_two_snd]
  cases ho₀ : ω outs.length <;> cases ho₁ : ω (outs.length + 1) <;>
    simp only [Bool.false_eq_true, if_false, if_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.and_self, hnil, Matrix.one_mulVec]
  · rw [tBlock_branch_00 n P hs hw hk ψ]
  · rw [tBlock_branch_01 n P hs hw hk ψ, Matrix.mulVec_smul,
        mulVec_axis_tensorHigh' n P hs hw,
        Matrix.mulVec_mulVec, axisMat_mul_self, Matrix.one_mulVec]
  · rw [tBlock_branch_10_X n P hs hw hk ψ]
  · rw [tBlock_branch_11_X n P hs hw hk ψ, Matrix.mulVec_smul,
        mulVec_axis_tensorHigh' n P hs hw,
        Matrix.mulVec_mulVec, axisMat_mul_self, Matrix.one_mulVec]

/-- ★★★★★★ **THE π/8 LOCAL RULE, IN ONE LINE.**  The base injection lands on `eighthAngle o₀` —
`π/8` when the joint outcome is `0`, the INVERTED `−π/8` when it is `1`.  The emitter's gadget
applies a `π/4` rotation exactly on the second branch (that is what the `cond` gates), and the two
branches then agree: the block performs `exp(−i(π/8)P)` whatever was measured.

★ THIS IS WHY THE GATE IS A GATE.  Applying the repair unconditionally would over-rotate the `o₀ = 0`
branch by `π/4`; not applying it would leave the `o₀ = 1` branch at the wrong sign.  The conditional
is load-bearing, and `rotOf 0 = 1` is the whole content of the `else`. -/
theorem eighth_rule (o₀ : Bool) (n : Nat) (P : PauliProduct) (ψ : Fin (2 ^ n) → ℂ) :
    (rotOf (if o₀ then Real.pi / 4 else 0) (axisMat n P)).mulVec
        ((rotOf (eighthAngle o₀) (axisMat n P)).mulVec ψ)
      = (rotOf (Real.pi / 8) (axisMat n P)).mulVec ψ := by
  cases o₀ with
  | false => simp [eighthAngle]
  | true  => simpa [eighthAngle] using eighth_branches_agree n P ψ

/-- ⚠ ANTI-VACUITY — the gate really does distinguish the branches.  If the repair were applied on
the `o₀ = 0` branch too, that branch would land on `3π/8`, not `π/8`. -/
theorem eighth_rule_gate_is_load_bearing :
    Real.pi / 4 + (Real.pi / 8) ≠ Real.pi / 8 := by
  intro h
  have := Real.pi_pos
  linarith

#verify_clean progDenote_record
#verify_clean stmtDenote_correct_split
#verify_clean progDenote_correct_split
#verify_clean progDenote_cons_congr
#verify_clean quarterBlock_denote
#verify_clean depthZero_denote
#verify_clean depthOne_denote
#verify_clean stmtDenote_measureSel_pos
#verify_clean stmtDenote_measureSel_neg
#verify_clean stmtDenote_correctQ_gate_on
#verify_clean stmtDenote_correctQ_gate_off
#verify_clean quarterBlockGated_denote_on
#verify_clean eighth_sign_repair
#verify_clean eighth_branches_agree
#verify_clean eighth_repair_moves_the_angle
#verify_clean eighthBase_denote
#verify_clean eighth_rule
#verify_clean eighth_rule_gate_is_load_bearing
#verify_clean FormalRV.PauliRotation.tBlock_branch_10_X
#verify_clean FormalRV.PauliRotation.tBlock_branch_11_X

end FormalRV.Descent.EmitterGadgetSoundness
