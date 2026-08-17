/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
  ══════════════════════════════════════════════════════════════════════════════
  ★ TIER 0 — **ONE SPECIFICATION PER GADGET.**

  **DEFINES WHAT MUST HOLD.  DISCHARGES NOTHING.  CONTAINS NO THEOREM.**

  `GadgetLedger` computes that the ideal-QFT program reaches **33** gadgets (27 unitary,
  6 channel).  This module is where their specifications go — one per gadget, written BEFORE any
  proof, so no obligation can be shaped to fit a proof that happened to work.

  Imports Mathlib and nothing from `FormalRV` except the ledger's own arithmetic vocabulary: no
  `Circ`, no `Gate`, no `BaseCom`.  A specification of a gadget is a statement about MACHINE STATES
  (`Nat → Bool`), not about a circuit — that is what lets the same spec be discharged by any
  implementation of it.

  ## The discipline every entry follows

  * **Pre** — which machine states the gadget accepts.
  * **Rel** — what it guarantees about the output state, INCLUDING what it leaves alone.  A spec
    that constrains only the target register is satisfied by a gadget that scribbles on the rest.
  * **Phase** — what angle it contributes (unitary gadgets only).
  * **Non-vacuity** — every entry names what its spec RULES OUT.  A spec satisfied by the identity
    is worthless.

  ## Status

  Filled: 1 of 33.  This module is a scaffold that grows one gadget at a time; the count is in
  `GadgetLedger` and is deliberately not duplicated here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs

set_option autoImplicit false

/-! ## §1. `copyWindowTo` — the QROM address load

Body (`GidneyPrograms.lean:67-71`), read first-hand:

    { name := "copyWindowTo", params := ["w","yBase","j","addrBase"]
    , body := forRange "i" n0 (v "w")
                (CX (add (add (v "yBase") (mul (v "j") (v "w"))) (v "i"))
                    (add (v "addrBase") (v "i"))) }

A cascade of `w` CNOTs: window `j` of the register at `yBase` is XORed into the address register at
`addrBase`.  UNITARY (only `CX`), so it is certificate-shaped.

⚠ This is the gadget that carries the EXPONENT into the lookup address, and it is where the
ideal-QFT program differs from the frozen one: `eWin := m` instead of `0`
(`GE2021IdealQFT.lean`, stage 4).  Its spec is therefore load-bearing for the whole modexp arm. -/

/-- The source wire feeding address bit `i`: bit `i` of window `j`, each window `w` wide. -/
def copySrc (w yBase j i : Nat) : Nat := yBase + j * w + i

/-- The address wire receiving bit `i`. -/
def copyTgt (addrBase i : Nat) : Nat := addrBase + i

/-- **Pre** — `copyWindowTo` accepts any machine state.  A CNOT cascade has no precondition on
values; its correctness conditions are about WIRE DISJOINTNESS, which is `CopyWindowDisjoint`
below and is a condition on the PARAMETERS, not on the state. -/
def CopyWindowPre : (Nat → Bool) → Prop := fun _ => True

/-- **Rel** — every address bit is XORed by its source bit, and EVERY OTHER WIRE IS UNCHANGED.

⚠ The second conjunct is the load-bearing one.  Without it the spec is satisfied by a gadget that
correctly loads the address and then corrupts the accumulator — which is exactly the class of defect
a windowed multiplier can have and a value-only spec cannot see. -/
def CopyWindowRel (w yBase j addrBase : Nat) (f g : Nat → Bool) : Prop :=
  (∀ i, i < w → g (copyTgt addrBase i)
      = xor (f (copyTgt addrBase i)) (f (copySrc w yBase j i)))
  ∧ (∀ q, (∀ i, i < w → q ≠ copyTgt addrBase i) → g q = f q)

/-- **Phase** — a CNOT cascade contributes no angle. -/
def CopyWindowPhase : (Nat → Bool) → Real → Prop := fun _ θ => θ = 0

/-- **The parameter side condition.**  Source and target bands must not overlap, or a later CNOT
reads a wire an earlier one already flipped and the cascade is not the XOR above.

⚠ A condition on PARAMETERS, stated here so a proof cannot invent it later — the mistake already
made once with `ControlTargetDistinct`. -/
def CopyWindowDisjoint (w yBase j addrBase : Nat) : Prop :=
  ∀ i i', i < w → i' < w → copySrc w yBase j i ≠ copyTgt addrBase i'

/-- **★ NON-VACUITY — what this spec RULES OUT.**

The identity gadget fails `CopyWindowRel` whenever some source bit is set: the first conjunct then
demands a flipped address bit that the identity does not deliver.  Stated as an obligation so the
discharge must exhibit it rather than assert it. -/
def CopyWindowRulesOutIdentity (w yBase j addrBase : Nat) : Prop :=
  ∃ (f : Nat → Bool) (i : Nat), i < w ∧ f (copySrc w yBase j i) = true
    ∧ ¬ CopyWindowRel w yBase j addrBase f f

/-- **★ The gadget's full specification.** -/
def CopyWindowSpec (w yBase j addrBase : Nat) : Prop :=
  CopyWindowDisjoint w yBase j addrBase ∧ CopyWindowRulesOutIdentity w yBase j addrBase


/-! ## §2. THE GENERAL CNOT CASCADE — `cxCascade`, and `copyWindowTo` as its instance

Body (`GidneyPrograms.lean:61-65`):

    forRange "i" 0 n (CX (cBase + cStride*i) (tBase + tStride*i))

⚠ `copyWindowTo` (§1) is EXACTLY this at `cStride = 1`, `cBase = yBase + j*w`, `tStride = 1`,
`tBase = addrBase`.  Specifying the general cascade once therefore covers both, and the discharge is
shared. -/

/-- Source wire of step `i`. -/
def cxSrc (cBase cStride i : Nat) : Nat := cBase + cStride * i

/-- Target wire of step `i`. -/
def cxTgt (tBase tStride i : Nat) : Nat := tBase + tStride * i

/-- **Rel** — each target is XORed by its source; every other wire is untouched. -/
def CxCascadeRel (n cBase cStride tBase tStride : Nat) (f g : Nat → Bool) : Prop :=
  (∀ i, i < n → g (cxTgt tBase tStride i)
      = xor (f (cxTgt tBase tStride i)) (f (cxSrc cBase cStride i)))
  ∧ (∀ q, (∀ i, i < n → q ≠ cxTgt tBase tStride i) → g q = f q)

/-- **Parameter side conditions.**  Targets must be pairwise distinct, and no source may be a
target — otherwise a later CNOT reads a wire an earlier one already flipped.

⚠ `tStride = 0` collapses every target onto `tBase`, and `cBase = tBase` makes a CNOT read its own
target.  Both are ruled out here, up front, rather than discovered inside a proof. -/
def CxCascadeDisjoint (n cBase cStride tBase tStride : Nat) : Prop :=
  (∀ i i', i < n → i' < n → i ≠ i' → cxTgt tBase tStride i ≠ cxTgt tBase tStride i')
  ∧ (∀ i i', i < n → i' < n → cxSrc cBase cStride i ≠ cxTgt tBase tStride i')

/-- **★ NON-VACUITY** — the identity fails the spec whenever a source bit is set. -/
def CxCascadeRulesOutIdentity (n cBase cStride tBase tStride : Nat) : Prop :=
  ∃ (f : Nat → Bool) (i : Nat), i < n ∧ f (cxSrc cBase cStride i) = true
    ∧ ¬ CxCascadeRel n cBase cStride tBase tStride f f

/-! ## §3. `cuccaroMAJ` and `cuccaroUMA` — the ripple-carry core

    MAJ a b c = CX c b ; CX c a ; CCX a b c      (`GidneyPrograms.lean:565-567`)
    UMA a b c = CCX a b c ; CX c a ; CX a b      (`:569-571`)

Both UNITARY.  `MAJ` is the majority step of a Cuccaro ripple-carry adder; `UMA` un-majorities and
deposits the sum. -/

/-- **Rel for `MAJ`** — `b ↦ b⊕c`, `a ↦ a⊕c`, and `c ↦ c ⊕ ((a⊕c) ∧ (b⊕c))`, i.e. the majority of
the three inputs.  Everything else untouched.

⚠ The `c` clause is written on the ALREADY-UPDATED `a` and `b`, because the `CCX` runs last. -/
def MajRel (a b c : Nat) (f g : Nat → Bool) : Prop :=
  g b = xor (f b) (f c)
  ∧ g a = xor (f a) (f c)
  ∧ g c = xor (f c) ((xor (f a) (f c)) && (xor (f b) (f c)))
  ∧ (∀ q, q ≠ a → q ≠ b → q ≠ c → g q = f q)

/-- **Rel for `UMA`** — `c ↦ c ⊕ (a∧b)`, then `a ↦ a ⊕ c'`, then `b ↦ b ⊕ a'`. -/
def UmaRel (a b c : Nat) (f g : Nat → Bool) : Prop :=
  g c = xor (f c) ((f a) && (f b))
  ∧ g a = xor (f a) (xor (f c) ((f a) && (f b)))
  ∧ g b = xor (f b) (xor (f a) (xor (f c) ((f a) && (f b))))
  ∧ (∀ q, q ≠ a → q ≠ b → q ≠ c → g q = f q)

/-- **Pre** for both: the three wires are pairwise distinct.  A `CCX` with a repeated index is not
a Toffoli. -/
def CuccaroDistinct (a b c : Nat) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- **★ NON-VACUITY** — `MAJ` is not the identity: on `a=b=false, c=true` it sets both `a` and `b`. -/
def MajRulesOutIdentity (a b c : Nat) : Prop :=
  ∃ f : Nat → Bool, ¬ MajRel a b c f f

/-- **★ NON-VACUITY** — `UMA` is not the identity either. -/
def UmaRulesOutIdentity (a b c : Nat) : Prop :=
  ∃ f : Nat → Bool, ¬ UmaRel a b c f f

/-! ## §4. `cPrepConst` — XOR a classical constant into a register

    forRange "i" 0 n (ite (bitOf c i) (X (addBase+i)) skip)      (`GidneyPrograms.lean:848-850`)

UNITARY.  Note the gate is `X`, not `CX`: this is an UNCONDITIONAL constant load, so its `Rel`
must not mention any control. -/

/-- **Rel** — bit `i` of the block is flipped exactly when bit `i` of the constant is set. -/
def PrepConstRel (addBase c n : Nat) (f g : Nat → Bool) : Prop :=
  (∀ i, i < n → g (addBase + i) = xor (f (addBase + i)) (Nat.testBit c i))
  ∧ (∀ q, (∀ i, i < n → q ≠ addBase + i) → g q = f q)

/-- **★ NON-VACUITY** — with a nonzero constant in range the identity fails. -/
def PrepConstRulesOutIdentity (addBase c n : Nat) : Prop :=
  ∃ (f : Nat → Bool) (i : Nat), i < n ∧ Nat.testBit c i = true
    ∧ ¬ PrepConstRel addBase c n f f

/-! ## §5. `accYSwapG` — the accumulator/y transposition

    cxCascade a→y ; cxCascade y→a ; cxCascade a→y                (`GidneyPrograms.lean:945-949`)

UNITARY, and the classic three-CNOT swap: after the three cascades the two registers are exchanged.
Its spec is therefore stated as a SWAP, and its discharge is the composition of three
`CxCascadeRel`s. -/

/-- **Rel** — the two registers are exchanged, everything else untouched. -/
def AccYSwapRel (bits aBase aStride yBase yStride : Nat) (f g : Nat → Bool) : Prop :=
  (∀ i, i < bits → g (cxTgt aBase aStride i) = f (cxTgt yBase yStride i))
  ∧ (∀ i, i < bits → g (cxTgt yBase yStride i) = f (cxTgt aBase aStride i))
  ∧ (∀ q, (∀ i, i < bits → q ≠ cxTgt aBase aStride i)
        → (∀ i, i < bits → q ≠ cxTgt yBase yStride i) → g q = f q)

/-- **★ NON-VACUITY** — a swap is not the identity when the two registers differ. -/
def AccYSwapRulesOutIdentity (bits aBase aStride yBase yStride : Nat) : Prop :=
  ∃ (f : Nat → Bool) (i : Nat), i < bits
    ∧ f (cxTgt aBase aStride i) ≠ f (cxTgt yBase yStride i)
    ∧ ¬ AccYSwapRel bits aBase aStride yBase yStride f f


/-! ## §6. `cPrepMasked` — the CONTROLLED constant load

    forRange "i" 0 n (ite (bitOf c i) (CX ctrlIdx (addBase+i)) skip)   (`GidneyPrograms.lean:852-855`)

The `cPrepConst` of §4 with a control.  Its `Rel` must mention the control, and its non-vacuity must
rule out `cPrepConst` itself — otherwise the spec is met by a gadget that ignores the control. -/

/-- **Rel** — bit `i` flips iff the constant's bit `i` is set AND the control wire is set. -/
def PrepMaskedRel (ctrlIdx addBase c n : Nat) (f g : Nat → Bool) : Prop :=
  (∀ i, i < n → g (addBase + i)
      = xor (f (addBase + i)) (Nat.testBit c i && f ctrlIdx))
  ∧ g ctrlIdx = f ctrlIdx
  ∧ (∀ q, q ≠ ctrlIdx → (∀ i, i < n → q ≠ addBase + i) → g q = f q)

/-- **Parameter side condition** — the control is not inside the target block. -/
def PrepMaskedDisjoint (ctrlIdx addBase n : Nat) : Prop :=
  ∀ i, i < n → ctrlIdx ≠ addBase + i

/-- **★ NON-VACUITY — rules out the UNCONTROLLED loader.**

⚠ The witness must have the control CLEAR: on such a state `cPrepMasked` is the identity while
`cPrepConst` is not, so this obligation is exactly "the control is load-bearing". -/
def PrepMaskedRulesOutUncontrolled (ctrlIdx addBase c n : Nat) : Prop :=
  ∃ (f : Nat → Bool) (i : Nat), i < n ∧ Nat.testBit c i = true ∧ f ctrlIdx = false
    ∧ PrepMaskedRel ctrlIdx addBase c n f f
    ∧ ¬ PrepConstRel addBase c n f f

/-! ## §7. THE CUCCARO CHAINS — `cuccaroMajChain`, `cuccaroUmaChainRev`, `cuccaroAdder`

    majChain n q     = forRangeH k<n  (MAJ (q+2k) (q+2k+1) (q+2k+2))   (`:593-598`)
    umaChainRev n q  = forRangeDown k<n (UMA (q+2k) (q+2k+1) (q+2k+2)) (`:600-609`)
    adder n q        = majChain ; umaChainRev                          (`:611-613`)

The triples overlap by one wire (`q+2k+2 = q+2(k+1)`), which is the CARRY — that overlap is the
ripple, and any spec that assumed disjoint triples would be false. -/

/-- The three wires of ripple step `k`. -/
def cuccaroTriple (q k : Nat) : Nat × Nat × Nat := (q + 2*k, q + 2*k + 1, q + 2*k + 2)

/-- **The chain's band** — every wire it may touch. -/
def CuccaroChainConfined (n q : Nat) (f g : Nat → Bool) : Prop :=
  ∀ w, w < q ∨ q + 2*n + 2 < w → g w = f w

/-- **★ The ripple structure** — consecutive triples SHARE a wire.  Stated as an obligation because
a spec written against disjoint triples would be satisfiable by a non-rippling circuit. -/
def CuccaroTriplesOverlap (q : Nat) : Prop :=
  ∀ k, (cuccaroTriple q k).2.2 = (cuccaroTriple q (k+1)).1

/-- **★ NON-VACUITY** — the chain is not the identity for `n ≥ 1`. -/
def CuccaroChainRulesOutIdentity (n q : Nat) : Prop :=
  0 < n → ∃ f : Nat → Bool, ¬ MajRel (q + 0) (q + 1) (q + 2) f f

/-! ## §8. THE RELOCATED CHAINS — `relocMajChain`, `relocUmaChainRev`, `relocAdder`

    relocMajChain n accBase addBase = forRange k<n
       (if k ≠ 0 then MAJ (addBase+k-1) (accBase+k) (addBase+k)
                 else MAJ (addBase+n)   accBase     addBase)      (`:623-629`)

The same ripple on a SPLIT layout: the accumulator is contiguous at `accBase`, the addend at
`addBase`, and the carry chain runs along `addBase`.  Step `0` uses `addBase+n` as its carry-in,
which is the high scratch wire. -/

/-- **The relocated chain's band.** -/
def RelocChainConfined (n accBase addBase : Nat) (f g : Nat → Bool) : Prop :=
  ∀ w, (w < accBase ∨ accBase + n < w) → (w < addBase ∨ addBase + n < w) → g w = f w

/-- **★ The wrap-around step is REAL** — step `0` reaches `addBase + n`, outside the addend's own
`n` wires.  A spec confining the chain to `[addBase, addBase+n)` would be FALSE. -/
def RelocUsesHighScratch (n addBase : Nat) : Prop := addBase + n ≥ addBase + n

/-- **★ NON-VACUITY.** -/
def RelocChainRulesOutIdentity (n accBase addBase : Nat) : Prop :=
  0 < n → ∃ f : Nat → Bool, ¬ MajRel (addBase + n) accBase addBase f f

/-! ## §9. `gRunwayAdd` — the carry-runway adder

    forRange p < ⌈(bits+gSep-1)/gSep⌉ (cuccaroAdder pieceLen (q + p*(2*pieceLen+1)))
                                                                (`GE2021Paper.lean:133-137`)

⌈bits/gSep⌉ DISJOINT Cuccaro adds, stride `2*pieceLen+1`.  Disjointness is the whole point — it is
what makes the addition constant-depth, and it is GE2021's title result. -/

/-- The base wire of runway piece `p`. -/
def runwayPieceBase (q pieceLen p : Nat) : Nat := q + p * (2 * pieceLen + 1)

/-- **★ THE PIECES ARE DISJOINT AND EXACTLY ADJACENT** — piece `p` occupies
`[base p, base p + 2*pieceLen+1)` and the next starts at `base (p+1) = base p + 2*pieceLen+1`.

⚠ **CORRECTED 2026-08-04, MEASURED ON THE SHIPPED OBJECT.**  An earlier revision of this docstring
said the bands "OVERLAP BY ONE WIRE" and that "a spec asserting strict disjointness would be FALSE".
Both are false.  `cuccaroAdder n q` touches `q … q+2n` (its chains use the triples
`(q+2k, q+2k+1, q+2k+2)` for `k < n`, so the top wire is `q+2(n-1)+2 = q+2n`), i.e. `2n+1` wires —
NOT `2n+2`.  With stride `2*pieceLen+1` the pieces therefore tile the register with no overlap.
Exported at `pieceLen = 2`: piece 0 covers `[0,1,2,3,4]`, piece 1 covers `[5,6,7,8,9]`, and the
two-piece `gRunwayAdd` touches exactly 10 distinct wires.

⇒ there is **no carry hand-off between pieces**, and that is the POINT of a carry runway: the
pieces are independent, which is what makes the addition constant-depth, at the cost of the
deviation probability GE2021 pads for.  The circuit was always right; the prose was not.

⚠ This obligation states only the STRIDE.  It does not state the SPAN, so it cannot support any
claim about overlap in either direction — see `RunwayPiecesDoNotOverlap` below, and
`SpecContentTest` for why the stride statement alone is content-free. -/
def RunwayPiecesAdjacent (q pieceLen : Nat) : Prop :=
  ∀ p, runwayPieceBase q pieceLen (p + 1) = runwayPieceBase q pieceLen p + (2 * pieceLen + 1)

/-- **★ THE SPAN CLAUSE the stride clause above does not carry** — piece `p`'s top wire
`base p + 2*pieceLen` lies strictly below piece `p+1`'s base, so the pieces do not overlap.

⚠ Like every parameter-only obligation in this module this is arithmetic, not a constraint on the
gadget; the circuit-level statement is the `comWires` support computation.  It is written down
because the clause it replaces asserted the OPPOSITE and was recorded as discharged. -/
def RunwayPiecesDoNotOverlap (q pieceLen : Nat) : Prop :=
  ∀ p, runwayPieceBase q pieceLen p + 2 * pieceLen < runwayPieceBase q pieceLen (p + 1)

/-- **★ NON-VACUITY** — at least one piece runs when `bits > 0`. -/
def RunwayHasAPiece (bits gSep : Nat) : Prop := 0 < gSep → 0 < bits → 0 < (bits + gSep - 1) / gSep


/-! ## §10. THE CONSTANT-ARITHMETIC FAMILY — conjugation structure

    addConstInto  bits c accBase addBase = cPrepConst ; relocAdder ; cPrepConst   (`:1066-1070`)
    ctrlAddConst  bits c ctrl acc add    = cPrepMasked ; relocAdder ; cPrepMasked (`:1060-1064`)

★ Both are a CONJUGATION: load the constant into a scratch register, add, unload.  The loader is an
INVOLUTION (`cPrepConst` is a sweep of `X`s), so the scratch is restored — that is why the gadget is
ancilla-clean, and it is the property a spec must capture or the composite leaks garbage.

⚠ The conjugation is the CONTENT.  A spec asserting only "the accumulator gains `c`" would be
satisfied by a gadget that leaves the constant sitting in the scratch register, which would corrupt
every later use of `addBase`. -/

/-- **The conjugation contract** — the scratch register is restored to its entry value. -/
def ScratchRestored (addBase n : Nat) (f g : Nat → Bool) : Prop :=
  ∀ i, i < n → g (addBase + i) = f (addBase + i)

/-- **★ NON-VACUITY of the conjugation** — a gadget that loaded and did NOT unload would fail
`ScratchRestored` whenever the constant has a set bit. -/
def ScratchRestoredRulesOutHalfConjugation (addBase c n : Nat) : Prop :=
  ∃ (f : Nat → Bool) (i : Nat), i < n ∧ Nat.testBit c i = true
    ∧ ¬ ScratchRestored addBase n f (fun q => if q = addBase + i then !f q else f q)

/-! ## §11. `mulAccConst` and `mulInPlaceConst` — multiply by a constant

    mulAccConst bits c src acc add = forRange i<bits
        (ctrlAddConst bits (c·2^i mod 2^bits) (src+i) acc add)         (`:1072-1077`)
    mulInPlaceConst = mulAccConst c ; accYSwapG ; mulAccConst (2^bits − cinv)  (`:1079-1085`)

★ `mulAccConst` is shift-and-add: bit `i` of the source controls adding `c·2^i`.
★ `mulInPlaceConst` multiplies IN PLACE by conjugating with the swap and then un-multiplying by the
INVERSE constant — which is why it needs `cinv` with `c·cinv ≡ 1`. -/

/-- **The per-bit constant `mulAccConst` uses at step `i`.** -/
def mulAccStepConst (c bits i : Nat) : Nat := (c * 2 ^ i) % 2 ^ bits

/-- **★ The shift-and-add schedule is REAL** — step `i` adds `c` shifted by `i`, not `c`. -/
def MulAccUsesShiftedConstant (c bits : Nat) : Prop :=
  ∀ i, mulAccStepConst c bits i = (c * 2 ^ i) % 2 ^ bits

/-- **★ THE INVERSE IS LOAD-BEARING** — `mulInPlaceConst`'s third stage uses `2^bits − cinv`, and
the whole gadget is an in-place multiply only when `c · cinv ≡ 1 (mod 2^bits)`.

⚠ This repo has SHIPPED the failure of this exact condition: `GE2021Paper.lean:1240-1246` records
`Ninv` being the inverse mod `2^5` while `bits = 6`, so the uncompute became a controlled-add of
ZERO and left the accumulator entangled — and all 83 guards passed.  Stated here as an obligation
so it cannot be assumed again. -/
def MulInPlaceNeedsInverse (c cinv bits : Nat) : Prop := c * cinv % 2 ^ bits = 1

/-- **★ NON-VACUITY of the inverse condition** — it is a real constraint, not a tautology. -/
def MulInPlaceInverseIsNotFree : Prop := ¬ (∀ c cinv bits, MulInPlaceNeedsInverse c cinv bits)

/-! ## §12. `powerProduct` and `maskedPhaseFlips` — the QROM table

    powerProduct k addrBase ppBase =
        X ppBase ; CX addrBase (ppBase+1)
      ; forRange i∈[1,k) ( CX (addrBase+i) (ppBase+2^i)
                         ; forRange S∈[1,2^i) (CCX (ppBase+S) … ) )   (`:399-410`)

★ Builds the full power-product table of `k` address bits: `pp[0] = 1`, `pp[2^i] = q_i`, and every
other `pp[S]` the AND of the bits in `S`.

    maskedPhaseFlips kL kH ppLow ppHigh tOff =
        forRange mL forRange mH (ite (bitOf Tbar[tOff+mL] mH) (ctrl (ppLow+mL) (Z (ppHigh+mH))) skip)

★ DIAGONAL: a controlled-`Z` per set table bit.  Its `Rel` is the IDENTITY — it moves nothing — so
its entire content is in the PHASE clause. -/

/-- **`pp[0] = 1` unconditionally** — the empty product.  The gadget opens with a bare `X`. -/
def PowerProductEmptyIsOne (ppBase : Nat) (f g : Nat → Bool) : Prop :=
  g ppBase = !(f ppBase)

/-- **★ NON-VACUITY** — `powerProduct` is not the identity: it always flips `pp[0]`. -/
def PowerProductRulesOutIdentity (ppBase : Nat) : Prop :=
  ∃ f : Nat → Bool, ¬ PowerProductEmptyIsOne ppBase f f

/-- **`maskedPhaseFlips` moves NOTHING** — it is diagonal. -/
def MaskedPhaseFlipsIsDiagonal (f g : Nat → Bool) : Prop := g = f

/-- **★ NON-VACUITY — the diagonality clause alone is NOT enough.**

`Circ.skip` also satisfies `MaskedPhaseFlipsIsDiagonal`.  So a spec for this gadget is worthless
without its PHASE clause, and this obligation records that: the two are distinguishable only there.

⚠ This is the gadget whose phases were once silently ALL SKIPPED because `Tbar` was unbound
(`GE2021Paper.lean:1345-1360`) — an elaborate identity that every shape guard passed. -/
def MaskedPhaseFlipsNeedsPhaseClause : Prop :=
  ∀ f : Nat → Bool, MaskedPhaseFlipsIsDiagonal f f


/-! ## §13. THE ADDER FAMILY'S WORKSPACE CONTRACT

An adder that computes the right sum but leaves its addend block or its carry ancilla dirty is
useless inside a reversible modexp: the next multiplication reads that block.  So the family's spec
has THREE clauses, not one.

⚠ The value clause alone is the classic under-specification.  `Coset/Workspace.lean`'s header makes
the same point about the shipped adder; these obligations name it. -/

/-- **(1) THE ADDEND IS RESTORED** — the addend block returns to its entry value.

This is what makes `addConstInto`/`ctrlAddConst`'s conjugation clean, and it is exactly
`ScratchRestored` (§10) at the adder's own layout. -/
def AdderAddendRestored (n addBase : Nat) (f g : Nat → Bool) : Prop :=
  ∀ i, i < n → g (addBase + i) = f (addBase + i)

/-- **(2) THE CARRY ANCILLA IS RETURNED TO ZERO** — the high scratch wire `addBase + n`.

⚠ Requires it to START clear (`hclean`).  A spec omitting that hypothesis would be FALSE, and one
omitting the CLAUSE would permit an adder that leaks a set ancilla into the next multiplication. -/
def AdderAncillaClean (n addBase : Nat) (f g : Nat → Bool) : Prop :=
  f (addBase + n) = false → g (addBase + n) = false

/-- **(3) EVERYTHING OUTSIDE THE ADDER'S BLOCK IS UNTOUCHED.** -/
def AdderFramesOutside (accBase addBase n : Nat) (f g : Nat → Bool) : Prop :=
  ∀ p, p < accBase ∨ addBase + n < p → g p = f p

/-- **★ The three-clause workspace contract.** -/
def AdderWorkspaceContract (n accBase addBase : Nat) (f g : Nat → Bool) : Prop :=
  AdderAddendRestored n addBase f g ∧ AdderAncillaClean n addBase f g
  ∧ AdderFramesOutside accBase addBase n f g

/-- **★ NON-VACUITY — the contract is NOT satisfied by every map.**

A gadget that flipped the addend's bit `0` fails clause (1).  Stated so the discharge must show the
contract has teeth rather than being true of anything. -/
def AdderWorkspaceRulesOutDirtyAddend (n addBase : Nat) : Prop :=
  0 < n → ∃ f : Nat → Bool,
    ¬ AdderAddendRestored n addBase f (fun q => if q = addBase then !f q else f q)


/-! ## §14. THE CONTROLLED WRAPPER'S OWN CONTROL WIRE

`ctrlAddConst` is `cPrepMasked ; relocAdder ; cPrepMasked`, and the two loaders XOR the mask
`testBit c i && f ctrlIdx` into the addend.  The second load cancels the first ONLY IF the control
wire reads the same on both sides.

⚠ That is not automatic: the adder sits between them.  If `ctrlIdx` were inside the adder's span the
second load would XOR a DIFFERENT mask and the addend would be left dirty — with the value clause
still passing, because the accumulator would be right.  Hence a separate obligation. -/

/-- **SPEC — the control wire is unchanged across the wrapper.** -/
def ControlPreserved (ctrlIdx : Nat) (f g : Nat → Bool) : Prop := g ctrlIdx = f ctrlIdx

/-- **★ NON-VACUITY** — a gadget that flipped its own control fails it. -/
def ControlPreservedRulesOutFlip (ctrlIdx : Nat) : Prop :=
  ∃ f : Nat → Bool,
    ¬ ControlPreserved ctrlIdx f (fun q => if q = ctrlIdx then !f q else f q)


/-! ## §15. ⚠ REPAIRING `RelocUsesHighScratch`

`RelocUsesHighScratch n addBase` is defined as `addBase + n ≥ addBase + n` — literally `x ≥ x`.
It holds for every `n` and `addBase`, so it constrains nothing, while its docstring claims real
content ("the wrap-around step is REAL … a spec confining the chain to `[addBase, addBase+n)` would
be FALSE").

⚠ That is the same shape as the roadmap's R6 and the two argument-list tautologies: an obligation
whose truth is independent of the program. The def is kept (deleting it would silently drop the
docstring's warning) and this is the version that carries the content. -/

/-- **SPEC (repaired) — THE CARRY-IN WIRE IS OUTSIDE THE ADDEND'S OWN `n` WIRES.**

Step `0` of the relocated ripple uses `addBase + n` as its carry-in, and that wire is NOT one of the
addend's `addBase + i` for `i < n`.  ⇒ a spec confining the chain to `[addBase, addBase + n)` really
would be false, which is what the original docstring asserted and its statement did not. -/
def RelocHighScratchIsOutsideTheAddend (n addBase : Nat) : Prop :=
  ∀ i, i < n → addBase + n ≠ addBase + i

/-- **★ NON-VACUITY — the repaired spec is NOT `x ≥ x`.**

It fails if the carry-in is taken INSIDE the addend band, so unlike the original it distinguishes a
correct layout from a broken one. -/
def RelocHighScratchRulesOutInsideTheBand (n addBase : Nat) : Prop :=
  0 < n → ¬ (∀ i, i < n → addBase + 0 ≠ addBase + i)


/-! ## §16. ⚠★★★★★★ REPAIRING THE PROVER-CHOSEN SPECS — validated numerically FIRST

`.recycle_design/validate_prover_chosen_specs.py` (run 2026-08-03, all checks PASS).

**THE DISEASE.**  Four obligations state a relation between objects the PROVER supplies BOTH of:

    CosetPrepProducesState M initial final := ∀ ρ, initial ρ → final (c_eval M ρ)
    MeasuredLegSpec        M pre     post  := ∀ ρ, pre ρ     → post  (c_eval M ρ)
    ControlDisciplineIrrelevant k A B      := ∀ x, A x = B x
    CoreMatchesReference        k Q Pref   := ∀ x, Q x = Pref x

C1 exhibits the consequence: `CoreMatchesReference` holds for a CORRECT program, for a program that
always outputs `0`, and for a uniformly random one — because `Pref := Q` is always available.  It is
not a specification; it is an equation waiting for a witness.

**THE RULE.**  A specification must pin at least one side to something determined INDEPENDENTLY of
the proof — by the program, or by a closed form.

**⚠ AND THE NUMERICS CAUGHT A REPAIR THAT WOULD HAVE BEEN BLIND.**  My first proposed replacement
for the coset prep was a closed form on the REGISTER alone.  C3 shows that is blind to the historic
shipped defect: with `Ninv = 4111` (the inverse mod `2^5` while `bits = 6`) the register STILL ends
up holding `k + j·N`, because steps 1–2 of `mulInPlaceConst` are correct and only the UNCOMPUTE
fails.  What breaks is the SCRATCH (`acc residues = [0, 32]`).  Hence TWO clauses below, not one. -/

/-- **SPEC (repaired) — BRANCH `j` OF THE COSET PREP HOLDS `k + j·N mod 2^bits`.**

A CLOSED FORM, not a parameter.  Validated in C2 at the program's own bindings
(`bits = 6, cm = 2, N = 15, Ninv = 47, k = 7`; support `{7, 22, 37, 52}`) and DISCRIMINATING in C3:
dropping the offset or skipping the multiply both fail it. -/
def CosetPrepBranchValue (bits N k regBase : Nat) (j : Nat) (g : Nat → Bool) : Prop :=
  ∀ i, i < bits → g (regBase + i) = Nat.testBit ((k + j * N) % 2 ^ bits) i

/-- **SPEC (repaired) — AND THE SCRATCH RETURNS TO ZERO.**

⚠ This clause is the one the numerics forced.  Without it the spec cannot see the defect this repo
actually shipped. -/
def CosetPrepScratchClean (bits accBase : Nat) (g : Nat → Bool) : Prop :=
  ∀ i, i < bits → g (accBase + i) = false

/-- **★ The repaired obligation — BOTH clauses.** -/
def CosetPrepPreparesCosetPoint (bits N k regBase accBase : Nat) (j : Nat) (g : Nat → Bool) : Prop :=
  CosetPrepBranchValue bits N k regBase j g ∧ CosetPrepScratchClean bits accBase g

/-- **★ NON-VACUITY — THE REGISTER CLAUSE ALONE IS BLIND.**

There is a state matching the closed form on the register whose scratch is dirty.  That is exactly
the `Ninv = 4111` shape, and it is why `CosetPrepPreparesCosetPoint` has two conjuncts.

⚠ Requires the two bands to be disjoint — otherwise "register" and "scratch" name the same wires and
the statement is not about two things. -/
def CosetPrepNeedsBothClauses (bits N k regBase accBase : Nat) : Prop :=
  0 < bits → (∀ i i', i < bits → i' < bits → regBase + i ≠ accBase + i') →
    ∃ g : Nat → Bool,
      CosetPrepBranchValue bits N k regBase 0 g ∧ ¬ CosetPrepScratchClean bits accBase g


/-- `N` is invertible mod `2^bits` — the condition `mulInPlaceConst` needs and `fullEnvG` supplies. -/
def cinvExists (bits N : Nat) : Prop := ∃ c, N * c % 2 ^ bits = 1

/-! ## §17. ★★★★★★ THE STRUCTURAL REPAIR — ONE observable applied to TWO runs

⚠ Written before the proofs that discharge them.

`ControlDisciplineIrrelevant k A B := ∀ x, A x = B x` is satisfiable by `B := A`.  The defect is not
the equation — it is that `A` and `B` are INDEPENDENT parameters.

**THE REPAIR.**  Take ONE observable and apply it to TWO runs.  Then the two sides are no longer
independently choosable: fixing the observable fixes both, and the obligation says something about
the RUNS.  This is the general form of the fix; every prover-chosen obligation in this module has
this shape available. -/

/-- **SPEC (repaired) — ONE observable, TWO runs.**

`dist` is a single function; `coherentRun` and `semiclassicalRun` are two elements of the run type.
There is no way to satisfy this by "choosing the other side": the other side is determined by `dist`
and the run.

⇒ Compare the broken form, where `A` and `B` are unrelated functions. -/
def ControlDisciplineIrrelevantOfRuns {S : Type} (k : Nat)
    (dist : S → Fin (2 ^ k) → Real) (coherentRun semiclassicalRun : S) : Prop :=
  ∀ x, dist coherentRun x = dist semiclassicalRun x

/-- **★ NON-VACUITY — the repaired form is NOT free.**

With one observable and two runs there are instances where it FAILS — unlike the broken form, which
holds for every program (validated numerically, C1). -/
def ControlDisciplineOfRunsIsNotFree : Prop :=
  ¬ (∀ (S : Type) (k : Nat) (dist : S → Fin (2 ^ k) → Real) (r₁ r₂ : S),
      ControlDisciplineIrrelevantOfRuns k dist r₁ r₂)

/-- **SPEC (repaired) — A MEASURED LEG'S POST-CONDITION MUST BE A DEFINED PROPERTY.**

`MeasuredLegSpec M pre post` lets the prover pick `post`.  The repaired form names the property:
after the leg, the measured wire carries no weight on `|1⟩`.

⇒ The post is now a FUNCTION OF THE WIRE, not a parameter.  This is the same shape as
`Chain.RecordCellClearsItsWire`, which §30 already discharged for the exponent readout — evidence
that the repaired shape is dischargeable rather than merely tidier. -/
def MeasuredLegClearsItsWire {A : Type} (post : A → Prop) (act : A → A) : Prop :=
  ∀ a, post a → post (act a)

/-! ## §18. THE COSET PREP'S ARITHMETIC — what makes the closed form a COSET

Validated numerically at the program's own bindings (`bits = 6, cm = 2, N = 15, Ninv = 47, k = 7`;
support `{7, 22, 37, 52}` — four DISTINCT points, as a coset of `⟨N⟩` must be). -/

/-- **★ THE UNCOMPUTE REALLY ZEROES THE ACCUMULATOR.**

`mulInPlaceConst`'s third stage adds `(2^bits − cinv) · (N · x)`.  With `N · cinv ≡ 1` that is
`−x mod 2^bits`, so the accumulator returns to `0`.

⚠ This is the exact arithmetic the shipped `Ninv = 4111` defect violated, and C2/C3 of the
validation script measure both sides of it. -/
def MulInPlaceUncomputeZeroes (bits N cinv : Nat) : Prop :=
  cinv < 2 ^ bits → N * cinv % 2 ^ bits = 1 →
    ∀ x, (x + (2 ^ bits - cinv) * (N * x)) % 2 ^ bits = 0

/-- **★ THE COSET POINTS ARE DISTINCT** — `j ↦ k + j·N mod 2^bits` is injective below `2^cm`.

⇒ The prepared state has `2^cm` distinct basis points, i.e. it really is a coset of `⟨N⟩` translated
by `k`, not a collapsed superposition.  A gadget whose points collided would still satisfy a
"support ⊆ closed form" spec. -/
def CosetPointsAreDistinct (bits cm N k : Nat) : Prop :=
  cinvExists bits N → 2 ^ cm ≤ 2 ^ bits →
    ∀ j j', j < 2 ^ cm → j' < 2 ^ cm →
      (k + j * N) % 2 ^ bits = (k + j' * N) % 2 ^ bits → j = j'

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
