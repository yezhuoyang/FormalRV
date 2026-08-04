/-
  FormalRV.Descent.PPMProgN
  ─────────────────────────
  **M-ITEM-1 — `useMagic` AND PROGRAM-DERIVED ANCILLA AMPLITUDES.**

  ## The defect this file removes

  `PauliRotation/Compiler/ToPPM/Lowering.lean:46 stmtDenote` gives every `PPMStmt` a matrix
  denotation EXCEPT the two magic markers: `useT _ ↦ 1`, `useCCZ _ _ _ ↦ 1`.  Magic injection is
  therefore semantically INERT, and the injected state's amplitude lives OUTSIDE the program:

    * `Induction.lean:219 ancAmps  : List Rot → List ℂ`  walks the ROTATION LIST;
    * `Resource/PPMCount.lean:63 countMagicT : PPMProg → Nat`  walks the PPMProg.

  Both are derived from the same rotation list upstream, but once you hold a `PPMProg` the
  connection is gone: perturbing the `useT` markers does not move the denotation, and perturbing
  `ancAmps` does not move the count.  They are properties of DIFFERENT DATA, so no theorem can tie
  "costs N magic states" to "implements U".

  The fix is NOT to make `stmtDenote` prepare a state (preparation is not a unitary on the same
  register — that is precisely why `useT` is inert).  The fix is to make the amplitude list
  **derivable from the program**.  This file does that:

    §1  `PPMStmtN` — the parallel statement type, with `useMagic` (an ANGLE-TYPED magic marker) and
        `useZero` (a `|0⟩` flag marker) in place of `useT`, and `useCCZ` kept SEPARATE (a 3-qubit
        magic state is a different KIND of resource, not an angle).  `PPMProgN := List PPMStmtN`.
    §2  The embedding `ofPPMStmt : PPMStmt → PPMStmtN` (`useT q ↦ useMagic false ⟨3⟩ q`, π/8 = T),
        the partial inverse `toPPMStmt?`, the round trip, and the TRUNCATION theorem: the existing
        IR is exactly the `π/8`-only, positive-chirality, flag-free part of this one.  Every
        readout (`bindsN`, `wfAtN`, `wfN`, `cwidthN`, `widthN`) agrees along the embedding.
    §3  `stmtDenoteN` / `progDenoteN` reusing `projHalf`/`axisMat`/`xorParity`/`qParity` VERBATIM,
        and the CONSERVATIVE-EXTENSION theorem
        `progDenoteN d ω outs (p.map ofPPMStmt) = progDenote d ω outs p`.
    §4  Marker erasure: markers bind no slot and denote `1`, so erasing them changes NOTHING
        (`progDenoteN_eraseMarks`).  This is the lever that makes annotation semantically free.
    §5  **`ancAmpsOfProg : PPMProgN → List ℂ`** — the ancilla input-amplitude list read OFF THE
        PROGRAM's own markers (`useMagic neg α _ ↦ e^{2iθ}` with `θ = ±α.val`, `useZero _ ↦ 0`),
        and the honest statement about the OLD IR: the image of `ofPPMStmt` can only ever produce
        `countMagicT p` copies of the single T amplitude `e^{iπ/4}`.
    §6  `countMagic (α : RAngleN) : PPMProgN → Nat` — the angle-typed count, with
        `countMagic ⟨3⟩ (p.map ofPPMStmt) = Resource.countMagicT p`, so the shared `Resource/` API
        is RECOVERED as the T-level special case, not replaced.  Ditto `countMagicCCZN`.
    §7  `lowerRotNM` / `lowerFlatNM` — the magic-ANNOTATED lowering, and the two theorems the
        milestone hinges on:
          * `lowerFlatNM_progDenoteN` : annotating changes NO semantics — the annotated program has
            exactly `lowerFlatN`'s branch denotation;
          * **`ancAmpsOfProg_lowerFlatNM` (★★★★★ THE CRUX)** :
                `ancAmpsOfProg (lowerFlatNM a c rs) = ExactShorPPM.ancAmpsN rs`
            at every `a`, `c` and every `rs`, with no side condition and no depth ceiling.
        and the capstone `lowerFlatNM_denote`, which is `ExactShorPPM.lowerFlatN_denote` restated
        with the ancilla register built from `ancAmpsOfProg` OF THE PROGRAM — one program object now
        determines both the cost ledger (`countMagicN`) and the state the semantics runs on.
        `countMagicN_lowerFlatNM` gives the closed-form per-depth ledger, and
        `countMagicN_three_lowerRotNM` pins it to `Resource.countMagicT` at the T level.
    §8  The amplitude inequalities that make the controls bite, the NEGATIVE CONTROLS, and the two
        theorems that show the item's *suggested* crux shape
            `ancAmpsOfProg ((lowerFlatN a c rs).map ofPPMStmt) = ancAmpsN rs`
        is FALSE — `unsigned_T_marker_loses_the_chirality` (depth 3, `neg = true`) and
        `T_marker_loses_the_deep_states_and_the_flag` (every depth `≥ 4`, wrong LENGTH).  Then 46
        `#guard`s on the computable marker shadow.

  ## ⚠ HONEST SCOPE — read before citing anything here

  * **`useMagic` carries a SIGN (`neg : Bool`).**  The item was specified as
    `useMagic (α : RAngleN) (q : Nat)`.  An UNSIGNED marker cannot work: the repo's own lowering
    consumes the `|T†⟩` chirality for a negative π/8 rotation (`RotStep.lean:57 ancInAmp`), whose
    amplitude is `e^{−iπ/4} ≠ e^{+iπ/4}` — proved here as `magicAmp_chirality_ne`.  With an
    unsigned marker the crux theorem is FALSE at every `neg = true` rotation.  The sign is one bit
    and it is the difference between a theorem and a counterexample.
  * **`useZero` is an extra constructor beyond the specified list.**  `ancAmpsN`'s depth-`≥ 4`
    entry is `0 :: tAmps …` (`ExactShorPPM.lean:134`): the cascade's shared `|0⟩` FLAG wire is an
    ancilla with amplitude `0`, and no angle names it.  Same reasoning as keeping `useCCZ` separate:
    a `|0⟩` flag is a different KIND of ancilla, not an angle.  Without it the crux theorem holds
    only up to depth 3.
  * **The denotation still does not read the markers.**  `stmtDenoteN` sends `useMagic`/`useZero`/
    `useCCZ` to `1`, exactly as `stmtDenote` does, and `progDenoteN_marker_blind` states that
    bluntly.  The coupling this file delivers runs through the INPUT STATE: the crux theorem makes
    `stateOver (ancAmpsOfProg p) …` a function of the program, so the composite
    `progDenoteN … p |>.mulVec (stateOver (ancAmpsOfProg p) … ψ)` does depend on every marker.
    Making injection itself a denotational primitive would need a non-square (isometry) semantics
    and is NOT attempted here.
  * **`lowerRotNM` hoists a rotation's markers to the FRONT of its block** rather than interleaving
    one marker per teleport block.  The ancilla preparations are independent of everything before
    them, so this is a legitimate schedule, and it is what makes `eraseMarks`-agreement with
    `lowerRotN` hold by construction; but it does mean the marker POSITION is not the wire's first
    use.  The wire INDEX in the marker is exact.
  * **`countMagicN ⟨2⟩` is a STATE-PREP ledger, not a distillation ledger.**  The `|Y⟩` states it
    counts are Clifford-preparable; `Resource.countMagicT` reports `0` for them and is right to.
    Conversely `countMagicN ⟨d⟩` for `d ≥ 4` counts states that are NOT T states and whose
    production cost this file does not price — that remains `LowerRotN.deepMagicDepths`' named
    distillation obligation, undischarged.
  * **No new physics.**  Every matrix identity used is `LowerRotN`'s or `RotStep`'s; this file adds
    no block semantics and reproves none.  In particular `lowerFlatNM_denote` is
    `ExactShorPPM.lowerFlatN_denote` transported, not a new correctness proof, and it inherits that
    theorem's side conditions verbatim (`sortedStrict`, width, `Z`/`X`-only axes).
  * **Not in `FormalRV.lean`** — a leaf; the lead wires imports.
-/
import FormalRV.Descent.ExactShorPPM
import FormalRV.Verifier.ProofGate

-- The item specifies BOTH the namespace `…Descent.PPMProgN` and the program type `PPMProgN`
-- (mirroring `PPM.Prog.PPMProg`), so the duplicated component is intended.
set_option linter.dupNamespace false

namespace FormalRV.Descent.PPMProgN

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.BQCode
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.ExactQFTInPPM
open Matrix

/-! ## §1. `PPMStmtN` — the parallel statement type.

Constructor for constructor `PPMStmt` (`PPM/Syntax/Program.lean:66`), with `useT (q)` replaced by
the ANGLE-TYPED `useMagic (neg) (α) (q)` and one new `useZero (q)`.  `useCCZ` is untouched and
stays a separate KIND: a 3-qubit magic state is not an angle. -/

/-- One statement of the angle-typed PPM IR. -/
inductive PPMStmtN where
  /-- `c<dst> = Measure P` — as `PPMStmt.measure`. -/
  | measure (dst : CVar) (P : PauliProduct)
  /-- Selective-destruction measurement — as `PPMStmt.measureSel`. -/
  | measureSel (sel : List CVar) (dst : CVar) (Pthen Pels : PauliProduct)
  /-- Four-way selective destruction — as `PPMStmt.measureSel2`. -/
  | measureSel2 (sel1 sel2 : List CVar) (dst : CVar) (P00 P01 P10 P11 : PauliProduct)
  /-- `frame P` — as `PPMStmt.frame`. -/
  | frame (P : PauliProduct)
  /-- Parity-conditioned correction — as `PPMStmt.correct`. -/
  | correct (parity : List CVar) (thn els : PauliProduct)
  /-- AND-monomial-conditioned correction — as `PPMStmt.correctQ`. -/
  | correctQ (mons : List (List CVar)) (thn els : PauliProduct)
  /-- **`useMagic[neg, α, q]`** — inject (consume) the one-qubit magic state
  `(1, e^{2iθ})` on logical qubit `q`, where `θ = −α.val` if `neg` and `θ = α.val`
  otherwise.  `useMagic false ⟨3⟩` is the `|T⟩` state and `useMagic true ⟨3⟩` the `|T†⟩`
  state; `useMagic false ⟨2⟩` is `|Y⟩`; `α.exp ≥ 4` are the DEEPER states the exact-QFT
  cascade consumes (`LowerRotN.tAmps`), which are NOT T states. -/
  | useMagic (neg : Bool) (α : RAngleN) (q : Nat)
  /-- **`useZero[q]`** — allocate the `|0⟩` ancilla on logical qubit `q` (the cascade's shared
  skip FLAG, `LowerRotN`'s header).  Amplitude pair `(1, 0)`: not a magic state, and no angle
  names it, so it gets its own marker. -/
  | useZero (q : Nat)
  /-- `useCCZ[a,b,c]` — as `PPMStmt.useCCZ`.  A 3-qubit magic state is a different KIND of
  resource from an angle-typed 1-qubit state and is deliberately NOT folded into `useMagic`. -/
  | useCCZ (a b c : Nat)
  deriving Repr, DecidableEq

/-- A program of the angle-typed IR. -/
abbrev PPMProgN := List PPMStmtN

/-- Classical slots bound — verbatim `PPMStmt.binds` (`Program.lean:116`). -/
def PPMStmtN.bindsN : PPMStmtN → Nat
  | .measure ..     => 1
  | .measureSel ..  => 1
  | .measureSel2 .. => 1
  | _               => 0

/-- Statement well-formedness — verbatim `PPMStmt.wfAt` (`Program.lean:125`), with the two
markers unconstrained/`useCCZ`-style. -/
def PPMStmtN.wfAtN (bound : Nat) : PPMStmtN → Bool
  | .measure dst P       => decide (dst = bound) && sortedStrict P && !P.isEmpty
  | .measureSel sel dst Pt Pe =>
      decide (dst = bound) && !sel.isEmpty
        && sel.all (fun c => decide (c < bound))
        && sortedStrict Pt && !Pt.isEmpty && sortedStrict Pe && !Pe.isEmpty
  | .measureSel2 sel1 sel2 dst P00 P01 P10 P11 =>
      decide (dst = bound) && !sel1.isEmpty && !sel2.isEmpty
        && sel1.all (fun c => decide (c < bound))
        && sel2.all (fun c => decide (c < bound))
        && sortedStrict P00 && !P00.isEmpty
        && sortedStrict P01 && !P01.isEmpty
        && sortedStrict P10 && !P10.isEmpty
        && sortedStrict P11 && !P11.isEmpty
  | .frame P             => sortedStrict P && !P.isEmpty
  | .correct par thn els =>
      !par.isEmpty && par.all (fun c => decide (c < bound))
        && sortedStrict thn && !thn.isEmpty && sortedStrict els
  | .correctQ mons thn els =>
      !mons.isEmpty
        && mons.all (fun mon =>
            !mon.isEmpty && mon.all (fun c => decide (c < bound)))
        && sortedStrict thn && !thn.isEmpty && sortedStrict els
  | .useMagic _ _ _      => true
  | .useZero _           => true
  | .useCCZ a b c        => decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)

/-- Quantum width of a statement — verbatim `PPMStmt.width` (`Program.lean:163`). -/
def PPMStmtN.widthN : PPMStmtN → Nat
  | .measure _ P       => P.width
  | .measureSel _ _ Pt Pe => max Pt.width Pe.width
  | .measureSel2 _ _ _ P00 P01 P10 P11 =>
      max (max P00.width P01.width) (max P10.width P11.width)
  | .frame P           => P.width
  | .correct _ thn els => max thn.width els.width
  | .correctQ _ thn els => max thn.width els.width
  | .useMagic _ _ q    => q + 1
  | .useZero q         => q + 1
  | .useCCZ a b c      => max (a + 1) (max (b + 1) (c + 1))

/-- Program well-formedness from a starting slot count. -/
def PPMProgN.wfFromN : Nat → PPMProgN → Bool
  | _,     []     => true
  | bound, s :: p => s.wfAtN bound && PPMProgN.wfFromN (bound + s.bindsN) p

/-- Program well-formedness. -/
def PPMProgN.wfN (p : PPMProgN) : Bool := PPMProgN.wfFromN 0 p

/-- Quantum width of a program. -/
def PPMProgN.widthN : PPMProgN → Nat
  | []     => 0
  | s :: p => max s.widthN (PPMProgN.widthN p)

/-- Classical width of a program. -/
def PPMProgN.cwidthN : PPMProgN → Nat
  | []     => 0
  | s :: p => s.bindsN + PPMProgN.cwidthN p

/-! ### §1.1 Structural laws (the `Program.lean:186-222` trio, at the new type). -/

theorem PPMProgN.wfFromN_append (b : Nat) (p q : PPMProgN) :
    PPMProgN.wfFromN b (p ++ q)
      = (PPMProgN.wfFromN b p && PPMProgN.wfFromN (b + PPMProgN.cwidthN p) q) := by
  induction p generalizing b with
  | nil => simp [PPMProgN.wfFromN, PPMProgN.cwidthN]
  | cons s t ih =>
      show (s.wfAtN b && PPMProgN.wfFromN (b + s.bindsN) (t ++ q)) = _
      rw [ih]
      show (s.wfAtN b && (PPMProgN.wfFromN (b + s.bindsN) t
              && PPMProgN.wfFromN (b + s.bindsN + PPMProgN.cwidthN t) q)) = _
      have h : b + s.bindsN + PPMProgN.cwidthN t = b + PPMProgN.cwidthN (s :: t) := by
        show _ = b + (s.bindsN + PPMProgN.cwidthN t); omega
      rw [h, ← Bool.and_assoc]
      rfl

theorem PPMProgN.widthN_append (p q : PPMProgN) :
    PPMProgN.widthN (p ++ q) = max (PPMProgN.widthN p) (PPMProgN.widthN q) := by
  induction p with
  | nil => simp [PPMProgN.widthN]
  | cons s t ih =>
      show max s.widthN (PPMProgN.widthN (t ++ q)) = _
      rw [ih]
      show max s.widthN (max (PPMProgN.widthN t) (PPMProgN.widthN q))
          = max (max s.widthN (PPMProgN.widthN t)) (PPMProgN.widthN q)
      omega

theorem PPMProgN.cwidthN_append (p q : PPMProgN) :
    PPMProgN.cwidthN (p ++ q) = PPMProgN.cwidthN p + PPMProgN.cwidthN q := by
  induction p with
  | nil => simp [PPMProgN.cwidthN]
  | cons s t ih =>
      show s.bindsN + PPMProgN.cwidthN (t ++ q) = _
      rw [ih]
      show s.bindsN + (PPMProgN.cwidthN t + PPMProgN.cwidthN q)
          = s.bindsN + PPMProgN.cwidthN t + PPMProgN.cwidthN q
      omega

/-! ## §2. The embedding, its partial inverse, and the truncation theorem. -/

/-- **THE EMBEDDING.**  `useT q ↦ useMagic false ⟨3⟩ q`: the T state is the POSITIVE-chirality
`π/8` magic state (`RotStep.lean:57`, `ancInAmp` at `piEighth` with `neg = false`). -/
def ofPPMStmt : PPMStmt → PPMStmtN
  | .measure dst P                        => .measure dst P
  | .measureSel sel dst Pt Pe             => .measureSel sel dst Pt Pe
  | .measureSel2 s1 s2 dst P00 P01 P10 P11 => .measureSel2 s1 s2 dst P00 P01 P10 P11
  | .frame P                              => .frame P
  | .correct par thn els                  => .correct par thn els
  | .correctQ mons thn els                => .correctQ mons thn els
  | .useT q                               => .useMagic false ⟨3⟩ q
  | .useCCZ a b c                         => .useCCZ a b c

/-- The partial inverse.  A statement comes back into the existing IR iff it is not a `useZero`
and any `useMagic` it carries is the POSITIVE `π/8` one — i.e. iff it is a T marker. -/
def toPPMStmt? : PPMStmtN → Option PPMStmt
  | .measure dst P                        => some (.measure dst P)
  | .measureSel sel dst Pt Pe             => some (.measureSel sel dst Pt Pe)
  | .measureSel2 s1 s2 dst P00 P01 P10 P11 => some (.measureSel2 s1 s2 dst P00 P01 P10 P11)
  | .frame P                              => some (.frame P)
  | .correct par thn els                  => some (.correct par thn els)
  | .correctQ mons thn els                => some (.correctQ mons thn els)
  | .useMagic neg α q                     =>
      if neg then none else (if α.exp = 3 then some (.useT q) else none)
  | .useZero _                            => none
  | .useCCZ a b c                         => some (.useCCZ a b c)

theorem toPPMStmt?_ofPPMStmt (s : PPMStmt) : toPPMStmt? (ofPPMStmt s) = some s := by
  cases s <;> rfl

theorem ofPPMStmt_injective {s t : PPMStmt} (h : ofPPMStmt s = ofPPMStmt t) : s = t := by
  have := toPPMStmt?_ofPPMStmt s
  rw [h, toPPMStmt?_ofPPMStmt t] at this
  exact (Option.some.injEq _ _).mp this.symm

/-- **★★ THE TRUNCATION THEOREM.**  The existing `PPMStmt` IR is EXACTLY the part of `PPMStmtN`
that carries no `|0⟩` flag and no magic angle other than the positive `π/8` — the `useMagic`
analogue of `AngleDepth.RAngleN_representable_iff` (`AngleDepth.lean:155`). -/
theorem toPPMStmt?_isSome_iff (s : PPMStmtN) :
    (toPPMStmt? s).isSome = true
      ↔ (∀ q, s ≠ .useZero q) ∧ (∀ neg α q, s = .useMagic neg α q → neg = false ∧ α.exp = 3) := by
  cases s with
  | useZero q => simp [toPPMStmt?]
  | useMagic neg α q =>
      cases neg with
      | false =>
          by_cases h : α.exp = 3 <;> simp [toPPMStmt?, h]
      | true => simp [toPPMStmt?]
  | _ => simp [toPPMStmt?]

/-! ### §2.1 Every readout agrees along the embedding. -/

theorem bindsN_ofPPMStmt (s : PPMStmt) : (ofPPMStmt s).bindsN = s.binds := by
  cases s <;> rfl

theorem wfAtN_ofPPMStmt (b : Nat) (s : PPMStmt) : (ofPPMStmt s).wfAtN b = s.wfAt b := by
  cases s <;> rfl

theorem widthN_ofPPMStmt (s : PPMStmt) : (ofPPMStmt s).widthN = s.width := by
  cases s <;> rfl

theorem cwidthN_map (p : PPMProg) : PPMProgN.cwidthN (p.map ofPPMStmt) = PPMProg.cwidth p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      show (ofPPMStmt s).bindsN + PPMProgN.cwidthN (t.map ofPPMStmt) = _
      rw [ih, bindsN_ofPPMStmt]
      rfl

theorem widthN_map (p : PPMProg) : PPMProgN.widthN (p.map ofPPMStmt) = PPMProg.width p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      show max (ofPPMStmt s).widthN (PPMProgN.widthN (t.map ofPPMStmt)) = _
      rw [ih, widthN_ofPPMStmt]
      rfl

theorem wfFromN_map (p : PPMProg) :
    ∀ (b : Nat), PPMProgN.wfFromN b (p.map ofPPMStmt) = PPMProg.wfFrom b p := by
  induction p with
  | nil => intro b; rfl
  | cons s t ih =>
      intro b
      show ((ofPPMStmt s).wfAtN b
        && PPMProgN.wfFromN (b + (ofPPMStmt s).bindsN) (t.map ofPPMStmt)) = _
      rw [bindsN_ofPPMStmt, ih, wfAtN_ofPPMStmt]
      rfl

theorem wfN_map (p : PPMProg) : PPMProgN.wfN (p.map ofPPMStmt) = PPMProg.wf p :=
  wfFromN_map p 0

/-! ## §3. The semantics, and the conservative extension.

Every arm is `Lowering.lean:46 stmtDenote`'s arm VERBATIM — same `projHalf`, same `axisMat`, same
`xorParity`/`qParity`.  This is a conservative extension, not a parallel semantics. -/

/-- Per-outcome-branch matrix denotation of ONE statement of the angle-typed IR. -/
noncomputable def stmtDenoteN (d : Nat) (outs : List Bool) (outcome : Bool) :
    PPMStmtN → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ
  | .measure _ P => projHalf (axisMat d P) outcome
  | .measureSel sel _ Pt Pe =>
      projHalf (axisMat d (if xorParity outs sel then Pt else Pe)) outcome
  | .measureSel2 sel1 sel2 _ P00 P01 P10 P11 =>
      projHalf (axisMat d
        (if xorParity outs sel1 then
          (if xorParity outs sel2 then P11 else P10)
         else (if xorParity outs sel2 then P01 else P00))) outcome
  | .frame P => axisMat d P
  | .correct par thn els =>
      if xorParity outs par then axisMat d thn else axisMat d els
  | .correctQ mons thn els =>
      if qParity outs mons then axisMat d thn else axisMat d els
  | .useMagic _ _ _ => 1
  | .useZero _ => 1
  | .useCCZ _ _ _ => 1

/-- Per-outcome-branch denotation of a program of the angle-typed IR (later statements act on
the LEFT), verbatim `Lowering.lean:67 progDenote`. -/
noncomputable def progDenoteN (d : Nat) (ω : Nat → Bool) :
    List Bool → PPMProgN → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ
  | _, [] => 1
  | outs, st :: p =>
      progDenoteN d ω (outs ++ List.replicate st.bindsN (ω outs.length)) p
        * stmtDenoteN d outs (ω outs.length) st

theorem stmtDenoteN_ofPPMStmt (d : Nat) (outs : List Bool) (o : Bool) (s : PPMStmt) :
    stmtDenoteN d outs o (ofPPMStmt s) = stmtDenote d outs o s := by
  cases s <;> rfl

/-- **★★★ THE CONSERVATIVE-EXTENSION THEOREM.**  On the image of the embedding the new branch
semantics IS the existing one, at every width, every outcome stream and every trace. -/
theorem progDenoteN_ofPPMProg (d : Nat) (ω : Nat → Bool) :
    ∀ (p : PPMProg) (outs : List Bool),
      progDenoteN d ω outs (p.map ofPPMStmt) = progDenote d ω outs p := by
  intro p
  induction p with
  | nil => intro outs; rfl
  | cons s t ih =>
      intro outs
      show progDenoteN d ω (outs ++ List.replicate (ofPPMStmt s).bindsN (ω outs.length))
            (t.map ofPPMStmt) * stmtDenoteN d outs (ω outs.length) (ofPPMStmt s) = _
      rw [bindsN_ofPPMStmt, ih, stmtDenoteN_ofPPMStmt]
      rfl

/-! ## §4. Marker erasure — annotation is semantically FREE.

A marker binds no classical slot and denotes `1`.  Erasing every marker therefore leaves the
branch denotation, the classical width and the well-formedness UNCHANGED.  This is the lever that
lets §7 annotate the existing lowering without touching a single matrix identity. -/

/-- Is this statement an ancilla-ALLOCATION marker (`useMagic`/`useZero`)?  `useCCZ` is NOT: it
consumes a 3-qubit state on wires that already exist in the program. -/
def isMark : PPMStmtN → Bool
  | .useMagic .. => true
  | .useZero ..  => true
  | _            => false

/-- Delete every allocation marker. -/
def eraseMarks : PPMProgN → PPMProgN
  | []      => []
  | st :: p => if isMark st then eraseMarks p else st :: eraseMarks p

theorem bindsN_eq_zero_of_isMark {st : PPMStmtN} (h : isMark st = true) : st.bindsN = 0 := by
  cases st <;> first | rfl | simp [isMark] at h

theorem wfAtN_eq_true_of_isMark {st : PPMStmtN} (h : isMark st = true) (b : Nat) :
    st.wfAtN b = true := by
  cases st <;> first | rfl | simp [isMark] at h

theorem stmtDenoteN_eq_one_of_isMark {st : PPMStmtN} (h : isMark st = true)
    (d : Nat) (outs : List Bool) (o : Bool) :
    stmtDenoteN d outs o st = 1 := by
  cases st <;> first | rfl | simp [isMark] at h

theorem isMark_ofPPMStmt_eq_false {s : PPMStmt} (h : ∀ q, s ≠ .useT q) :
    isMark (ofPPMStmt s) = false := by
  cases s with
  | useT q => exact absurd rfl (h q)
  | _ => rfl

theorem eraseMarks_append (p q : PPMProgN) :
    eraseMarks (p ++ q) = eraseMarks p ++ eraseMarks q := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show (if isMark st then eraseMarks (t ++ q) else st :: eraseMarks (t ++ q)) = _
      rw [ih]
      by_cases h : isMark st = true <;> simp [h, eraseMarks]

theorem eraseMarks_idem (p : PPMProgN) : eraseMarks (eraseMarks p) = eraseMarks p := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      by_cases h : isMark st = true
      · rw [show eraseMarks (st :: t) = eraseMarks t from by simp [eraseMarks, h]]
        exact ih
      · simp only [Bool.not_eq_true] at h
        rw [show eraseMarks (st :: t) = st :: eraseMarks t from by simp [eraseMarks, h]]
        show (if isMark st then eraseMarks (eraseMarks t) else st :: eraseMarks (eraseMarks t))
            = st :: eraseMarks t
        simp [h, ih]

theorem cwidthN_eraseMarks (p : PPMProgN) :
    PPMProgN.cwidthN (eraseMarks p) = PPMProgN.cwidthN p := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show PPMProgN.cwidthN (if isMark st then eraseMarks t else st :: eraseMarks t)
          = st.bindsN + PPMProgN.cwidthN t
      by_cases h : isMark st = true
      · rw [bindsN_eq_zero_of_isMark h]
        simp only [h, if_true, Nat.zero_add]
        exact ih
      · simp only [Bool.not_eq_true] at h
        simp only [h, Bool.false_eq_true, if_false]
        show st.bindsN + PPMProgN.cwidthN (eraseMarks t) = _
        rw [ih]

theorem wfFromN_eraseMarks (p : PPMProgN) :
    ∀ (b : Nat), PPMProgN.wfFromN b (eraseMarks p) = PPMProgN.wfFromN b p := by
  induction p with
  | nil => intro b; rfl
  | cons st t ih =>
      intro b
      show PPMProgN.wfFromN b (if isMark st then eraseMarks t else st :: eraseMarks t)
          = (st.wfAtN b && PPMProgN.wfFromN (b + st.bindsN) t)
      by_cases h : isMark st = true
      · rw [wfAtN_eq_true_of_isMark h, bindsN_eq_zero_of_isMark h]
        simp only [h, if_true, Nat.add_zero, Bool.true_and]
        exact ih b
      · simp only [Bool.not_eq_true] at h
        simp only [h, Bool.false_eq_true, if_false]
        show (st.wfAtN b && PPMProgN.wfFromN (b + st.bindsN) (eraseMarks t)) = _
        rw [ih]

/-- **★★ ERASING THE MARKERS CHANGES NOTHING.**  The branch denotation of a program is the branch
denotation of its marker-free skeleton — because a marker binds no slot (so the outcome-trace
indexing is untouched) and denotes `1`. -/
theorem progDenoteN_eraseMarks (d : Nat) (ω : Nat → Bool) :
    ∀ (p : PPMProgN) (outs : List Bool),
      progDenoteN d ω outs (eraseMarks p) = progDenoteN d ω outs p := by
  intro p
  induction p with
  | nil => intro outs; rfl
  | cons st t ih =>
      intro outs
      show progDenoteN d ω outs (if isMark st then eraseMarks t else st :: eraseMarks t)
          = progDenoteN d ω (outs ++ List.replicate st.bindsN (ω outs.length)) t
              * stmtDenoteN d outs (ω outs.length) st
      by_cases h : isMark st = true
      · rw [stmtDenoteN_eq_one_of_isMark h, bindsN_eq_zero_of_isMark h]
        simp only [h, if_true, List.replicate, List.append_nil, Matrix.mul_one]
        exact ih outs
      · simp only [Bool.not_eq_true] at h
        simp only [h, Bool.false_eq_true, if_false]
        show progDenoteN d ω (outs ++ List.replicate st.bindsN (ω outs.length))
              (eraseMarks t) * stmtDenoteN d outs (ω outs.length) st = _
        rw [ih]

/-! ## §5. ★ `ancAmpsOfProg` — THE ANCILLA AMPLITUDES, READ OFF THE PROGRAM.

The convention is the repo's own, `RotStep.lean:54 ancInAmp`: a magic state for the rotation
`e^{∓iθP}` is the pair `(1, e^{2iθ})` — `piQuarter ↦ I = e^{2i(π/4)}`, `piEighth ↦ e^{±iπ/4} =
e^{2i(±π/8)}`.  `useZero` contributes `0`, i.e. the pair `(1, 0) = |0⟩`. -/

/-- The SIGNED angle a magic marker names. -/
noncomputable def magicTheta (neg : Bool) (α : RAngleN) : ℝ := if neg then -α.val else α.val

/-- **The amplitude of the magic state a marker names**: `e^{2iθ}`, `θ = ±α.val`. -/
noncomputable def magicAmp (neg : Bool) (α : RAngleN) : ℂ := phaseC (2 * magicTheta neg α)

/-- The ancilla amplitudes ONE statement allocates (at most one). -/
noncomputable def ancAmpOf : PPMStmtN → List ℂ
  | .useMagic neg α _ => [magicAmp neg α]
  | .useZero _        => [0]
  | _                 => []

/-- **★★★★★ THE PROGRAM-DERIVED ANCILLA AMPLITUDE LIST.**  A structural walk over the program's
OWN markers, in allocation order — the object whose absence was the root cause of "no independent
resource proof". -/
noncomputable def ancAmpsOfProg : PPMProgN → List ℂ
  | []      => []
  | st :: p => ancAmpOf st ++ ancAmpsOfProg p

theorem ancAmpsOfProg_append (p q : PPMProgN) :
    ancAmpsOfProg (p ++ q) = ancAmpsOfProg p ++ ancAmpsOfProg q := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show ancAmpOf st ++ ancAmpsOfProg (t ++ q) = _
      rw [ih]
      show _ = ancAmpOf st ++ ancAmpsOfProg t ++ ancAmpsOfProg q
      rw [List.append_assoc]

theorem ancAmpOf_eq_nil_of_not_isMark {st : PPMStmtN} (h : isMark st = false) :
    ancAmpOf st = [] := by
  cases st <;> first | rfl | simp [isMark] at h

/-- Erasing the markers erases exactly the amplitudes: the two walks see the same statements. -/
theorem ancAmpsOfProg_eraseMarks (p : PPMProgN) : ancAmpsOfProg (eraseMarks p) = [] := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show ancAmpsOfProg (if isMark st then eraseMarks t else st :: eraseMarks t) = []
      by_cases h : isMark st = true
      · simp only [h, if_true]; exact ih
      · simp only [Bool.not_eq_true] at h
        simp only [h, Bool.false_eq_true, if_false]
        show ancAmpOf st ++ ancAmpsOfProg (eraseMarks t) = []
        rw [ancAmpOf_eq_nil_of_not_isMark h, ih]
        rfl

/-! ### §5.1 A COMPUTABLE shadow, so the `#guard`s in §8 are about the real object.

`ancAmpsOfProg` is noncomputable (it lands in `ℂ` through `Real.pi`), so it cannot be `#guard`ed
directly.  `ancMarksOfProg` records exactly the DATA each amplitude is computed from — `none` for a
`|0⟩` flag, `some (neg, exp)` for a magic state — and `ancAmpsOfProg_eq_map_marks` says the
amplitude list is a pointwise function of it.  Guarding the shadow therefore guards the object. -/

/-- The marker DATA one statement allocates. -/
def ancMarkOf : PPMStmtN → List (Option (Bool × Nat))
  | .useMagic neg α _ => [some (neg, α.exp)]
  | .useZero _        => [none]
  | _                 => []

/-- The computable shadow of `ancAmpsOfProg`. -/
def ancMarksOfProg : PPMProgN → List (Option (Bool × Nat))
  | []      => []
  | st :: p => ancMarkOf st ++ ancMarksOfProg p

/-- The wires the markers name, in allocation order (the SPACE side of the same ledger). -/
def markWiresOfProg : PPMProgN → List Nat
  | []      => []
  | st :: p =>
      (match st with
       | .useMagic _ _ q => [q]
       | .useZero q      => [q]
       | _               => []) ++ markWiresOfProg p

/-- The amplitude a marker datum denotes. -/
noncomputable def amplitudeOfMark : Option (Bool × Nat) → ℂ
  | none          => 0
  | some (neg, e) => magicAmp neg ⟨e⟩

/-- **The amplitude list IS a pointwise function of the computable marker list.** -/
theorem ancAmpsOfProg_eq_map_marks (p : PPMProgN) :
    ancAmpsOfProg p = (ancMarksOfProg p).map amplitudeOfMark := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show ancAmpOf st ++ ancAmpsOfProg t = _
      rw [ih]
      show _ = (ancMarkOf st ++ ancMarksOfProg t).map amplitudeOfMark
      rw [List.map_append]
      cases st <;> rfl

theorem ancAmpsOfProg_length (p : PPMProgN) :
    (ancAmpsOfProg p).length = (ancMarksOfProg p).length := by
  rw [ancAmpsOfProg_eq_map_marks, List.length_map]

/-! ### §5.2 What the OLD IR can express — the honest bound.

Every marker in the image of `ofPPMStmt` is the SAME T state, so the amplitude list derivable from
an existing `PPMProg` is `countMagicT` copies of `e^{iπ/4}` and nothing else.  That is the precise
sense in which `useT` cannot carry the exact QFT's magic states, and the reason `useMagic` is
angle-typed. -/

theorem magicAmp_three : magicAmp false ⟨3⟩ = phaseC (Real.pi / 4) := by
  have h : (2 : ℝ) * magicTheta false ⟨3⟩ = Real.pi / 4 := by
    show (2 : ℝ) * (if false then -((⟨3⟩ : RAngleN).val) else (⟨3⟩ : RAngleN).val) = _
    simp only [Bool.false_eq_true, if_false, RAngleN.val]
    ring
  rw [magicAmp, h]

theorem ancAmpOf_ofPPMStmt (s : PPMStmt) :
    ancAmpOf (ofPPMStmt s) = List.replicate (Resource.countMagicTS s) (phaseC (Real.pi / 4)) := by
  cases s with
  | useT q => show [magicAmp false ⟨3⟩] = _; rw [magicAmp_three]; rfl
  | _ => rfl

/-- **The existing IR's derivable amplitudes are ALL-T.**  `countMagicT p` copies of `e^{iπ/4}`,
never anything else — no chirality, no deeper angle, no flag. -/
theorem ancAmpsOfProg_map_ofPPMStmt (p : PPMProg) :
    ancAmpsOfProg (p.map ofPPMStmt)
      = List.replicate (Resource.countMagicT p) (phaseC (Real.pi / 4)) := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      show ancAmpOf (ofPPMStmt s) ++ ancAmpsOfProg (t.map ofPPMStmt) = _
      rw [ih, ancAmpOf_ofPPMStmt]
      show List.replicate (Resource.countMagicTS s) (phaseC (Real.pi / 4))
            ++ List.replicate (Resource.countMagicT t) (phaseC (Real.pi / 4))
          = List.replicate (Resource.countMagicTS s + Resource.countMagicT t) _
      rw [List.replicate_add]

/-! ## §6. `countMagic` — the ANGLE-TYPED magic ledger. -/

/-- Magic states of angle `α` a statement consumes.  BOTH chiralities count: `|T⟩` and `|T†⟩` are
the same distillation product, so the resource ledger must not distinguish them. -/
def countMagicS (α : RAngleN) : PPMStmtN → Nat
  | .useMagic _ β _ => if β = α then 1 else 0
  | _               => 0

/-- **The angle-typed magic count.** -/
def countMagicN (α : RAngleN) : PPMProgN → Nat
  | []      => 0
  | st :: p => countMagicS α st + countMagicN α p

/-- CCZ magic states, verbatim `Resource.countMagicCCZ`. -/
def countMagicCCZN : PPMProgN → Nat
  | []      => 0
  | st :: p => (match st with | .useCCZ .. => 1 | _ => 0) + countMagicCCZN p

theorem countMagicN_append (α : RAngleN) (p q : PPMProgN) :
    countMagicN α (p ++ q) = countMagicN α p + countMagicN α q := by
  induction p with
  | nil => simp [countMagicN]
  | cons st t ih =>
      show countMagicS α st + countMagicN α (t ++ q) = _
      rw [ih]
      show _ = countMagicS α st + countMagicN α t + countMagicN α q
      omega

theorem countMagicCCZN_append (p q : PPMProgN) :
    countMagicCCZN (p ++ q) = countMagicCCZN p + countMagicCCZN q := by
  induction p with
  | nil => simp [countMagicCCZN]
  | cons st t ih =>
      show (match st with | .useCCZ .. => 1 | _ => 0) + countMagicCCZN (t ++ q) = _
      rw [ih]
      show _ = (match st with | .useCCZ .. => 1 | _ => 0) + countMagicCCZN t + countMagicCCZN q
      omega

/-- **★★ THE SHARED `Resource/` API IS THE T-LEVEL SPECIAL CASE.**  `countMagicT` is not replaced:
it is `countMagicN ⟨3⟩` read on the image of the embedding. -/
theorem countMagicN_three_map (p : PPMProg) :
    countMagicN ⟨3⟩ (p.map ofPPMStmt) = Resource.countMagicT p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      show countMagicS ⟨3⟩ (ofPPMStmt s) + countMagicN ⟨3⟩ (t.map ofPPMStmt) = _
      rw [ih]
      show _ = Resource.countMagicTS s + Resource.countMagicT t
      cases s <;> rfl

theorem countMagicCCZN_map (p : PPMProg) :
    countMagicCCZN (p.map ofPPMStmt) = Resource.countMagicCCZ p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      show (match ofPPMStmt s with | .useCCZ .. => 1 | _ => 0)
          + countMagicCCZN (t.map ofPPMStmt) = _
      rw [ih]
      show _ = Resource.countMagicCCZS s + Resource.countMagicCCZ t
      cases s <;> rfl

/-! ## §7. ★★★★★ THE MAGIC-ANNOTATED LOWERING, AND THE CRUX.

`lowerRotNM` is `LowerRotN.lowerRotN` with an allocation-marker PREFIX: one `useMagic` per magic
state the block consumes, at the correct signed angle and on the correct wire, preceded by a
`useZero` for the cascade's shared skip flag when there is one.  Nothing else changes — the body is
literally the existing lowering with its `useT` marker erased (the annotated prefix supersedes it,
and at `neg = true` it *corrects* it, see `unsigned_T_marker_loses_the_chirality`).

The two theorems: annotating is semantically FREE (`lowerFlatNM_progDenoteN`), and the amplitudes
are RECOVERABLE (`ancAmpsOfProg_lowerFlatNM`). -/

/-- The `k` magic markers of a `k`-block cascade tail, deepest angle first on ascending wires —
the marker twin of `LowerRotN.tAmps` (`LowerRotN.lean:892`). -/
def magicMarksT (neg : Bool) : Nat → Nat → PPMProgN
  | 0,       _ => []
  | (j + 1), q => .useMagic neg ⟨j + 3⟩ q :: magicMarksT neg j (q + 1)

/-- Every ancilla a depth-`e` rotation allocates, as markers, in allocation order — the marker
twin of `ExactShorPPM.rotAmpsN` (`ExactShorPPM.lean:128`).  Depth `2` is the `|Y⟩` state (whose
amplitude `i` does NOT depend on the sign — the negative `π/4` is absorbed by an extra `frame`,
`Lowering.lean:99`), depth `3` is `|T⟩`/`|T†⟩`, depth `e ≥ 4` is the `|0⟩` flag followed by the
`e − 2` cascade states at depths `e, e−1, …, 3`. -/
def magicMarks (neg : Bool) (e a : Nat) : PPMProgN :=
  match e with
  | 0       => []
  | 1       => []
  | 2       => [.useMagic false ⟨2⟩ a]
  | 3       => [.useMagic neg ⟨3⟩ a]
  | (k + 4) => .useZero a :: magicMarksT neg (k + 2) (a + 1)

/-- **THE MAGIC-ANNOTATED LOWERING of ONE rotation.** -/
def lowerRotNM (a c : Nat) (r : RotN) : PPMProgN :=
  magicMarks r.neg r.angle.exp a ++ eraseMarks ((lowerRotN a c r).map ofPPMStmt)

/-- **THE MAGIC-ANNOTATED LOWERING of a rotation SEQUENCE** — same counter threading as
`ExactShorPPM.lowerFlatN` (`ExactShorPPM.lean:158`). -/
def lowerFlatNM (a c : Nat) : List RotN → PPMProgN
  | []      => []
  | r :: rs => lowerRotNM a c r ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs

/-! ### §7.1 The markers are exactly markers: erasure agreement, hence semantics agreement. -/

theorem isMark_all_magicMarksT (neg : Bool) :
    ∀ (j q : Nat), eraseMarks (magicMarksT neg j q) = []
  | 0,       _ => rfl
  | (j + 1), q => by
      show (if isMark (PPMStmtN.useMagic neg ⟨j + 3⟩ q) then eraseMarks (magicMarksT neg j (q + 1))
              else _) = []
      rw [show isMark (PPMStmtN.useMagic neg ⟨j + 3⟩ q) = true from rfl]
      simpa using isMark_all_magicMarksT neg j (q + 1)

theorem eraseMarks_magicMarks (neg : Bool) (e a : Nat) : eraseMarks (magicMarks neg e a) = [] := by
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | (k + 4) =>
      show (if isMark (PPMStmtN.useZero a) then eraseMarks (magicMarksT neg (k + 2) (a + 1))
              else _) = []
      rw [show isMark (PPMStmtN.useZero a) = true from rfl]
      simpa using isMark_all_magicMarksT neg (k + 2) (a + 1)

theorem cwidthN_magicMarksT (neg : Bool) :
    ∀ (j q : Nat), PPMProgN.cwidthN (magicMarksT neg j q) = 0
  | 0,       _ => rfl
  | (j + 1), q => by
      show (PPMStmtN.useMagic neg ⟨j + 3⟩ q).bindsN
          + PPMProgN.cwidthN (magicMarksT neg j (q + 1)) = 0
      rw [cwidthN_magicMarksT neg j (q + 1)]
      rfl

theorem cwidthN_magicMarks (neg : Bool) (e a : Nat) :
    PPMProgN.cwidthN (magicMarks neg e a) = 0 := by
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | (k + 4) =>
      show (PPMStmtN.useZero a).bindsN
          + PPMProgN.cwidthN (magicMarksT neg (k + 2) (a + 1)) = 0
      rw [cwidthN_magicMarksT neg (k + 2) (a + 1)]
      rfl

theorem wfFromN_magicMarksT (neg : Bool) :
    ∀ (j q b : Nat), PPMProgN.wfFromN b (magicMarksT neg j q) = true
  | 0,       _, _ => rfl
  | (j + 1), q, b => by
      show ((PPMStmtN.useMagic neg ⟨j + 3⟩ q).wfAtN b
          && PPMProgN.wfFromN (b + (PPMStmtN.useMagic neg ⟨j + 3⟩ q).bindsN)
              (magicMarksT neg j (q + 1))) = true
      rw [wfFromN_magicMarksT neg j (q + 1)]
      rfl

theorem wfFromN_magicMarks (neg : Bool) (e a b : Nat) :
    PPMProgN.wfFromN b (magicMarks neg e a) = true := by
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | (k + 4) =>
      show ((PPMStmtN.useZero a).wfAtN b
          && PPMProgN.wfFromN (b + (PPMStmtN.useZero a).bindsN)
              (magicMarksT neg (k + 2) (a + 1))) = true
      rw [wfFromN_magicMarksT neg (k + 2) (a + 1)]
      rfl

/-- The annotated block and the existing block have the SAME marker-free skeleton. -/
theorem eraseMarks_lowerRotNM (a c : Nat) (r : RotN) :
    eraseMarks (lowerRotNM a c r) = eraseMarks ((lowerRotN a c r).map ofPPMStmt) := by
  show eraseMarks (magicMarks r.neg r.angle.exp a ++ eraseMarks _) = _
  rw [eraseMarks_append, eraseMarks_magicMarks, eraseMarks_idem]
  rfl

theorem eraseMarks_lowerFlatNM (a c : Nat) :
    ∀ (rs : List RotN),
      eraseMarks (lowerFlatNM a c rs) = eraseMarks ((lowerFlatN a c rs).map ofPPMStmt)
  | []      => rfl
  | r :: rs => by
      show eraseMarks (lowerRotNM a c r
          ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [eraseMarks_append, eraseMarks_lowerRotNM,
          eraseMarks_lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs]
      show _ = eraseMarks (((lowerRotN a c r
          ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rs)).map ofPPMStmt)
      rw [List.map_append, eraseMarks_append]

/-- **★★★ ANNOTATION IS SEMANTICALLY FREE.**  The magic-annotated program has EXACTLY the branch
denotation of the existing lowering, at every width, outcome stream and trace.  So everything
`ExactShorPPM` proves about `lowerFlatN` transfers verbatim — nothing is re-derived. -/
theorem lowerFlatNM_progDenoteN (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (a c : Nat) (rs : List RotN) :
    progDenoteN d ω outs (lowerFlatNM a c rs) = progDenote d ω outs (lowerFlatN a c rs) := by
  rw [← progDenoteN_eraseMarks d ω (lowerFlatNM a c rs) outs, eraseMarks_lowerFlatNM,
      progDenoteN_eraseMarks, progDenoteN_ofPPMProg]

/-! ### §7.2 Slot and space bookkeeping of the annotated program. -/

theorem cwidthN_lowerRotNM (a c : Nat) (r : RotN) :
    PPMProgN.cwidthN (lowerRotNM a c r) = rotSlotsN r := by
  show PPMProgN.cwidthN (magicMarks r.neg r.angle.exp a ++ eraseMarks _) = _
  rw [PPMProgN.cwidthN_append, cwidthN_magicMarks, cwidthN_eraseMarks, cwidthN_map,
      lowerRotN_cwidth]
  omega

theorem cwidthN_lowerFlatNM (a c : Nat) :
    ∀ (rs : List RotN), PPMProgN.cwidthN (lowerFlatNM a c rs) = (rs.map rotSlotsN).sum
  | []      => rfl
  | r :: rs => by
      show PPMProgN.cwidthN (lowerRotNM a c r
          ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [PPMProgN.cwidthN_append, cwidthN_lowerRotNM,
          cwidthN_lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs]
      rfl

/-- **The annotated program is WELL-FORMED at every depth**, from `ExactShorPPM.lowerFlatN_wfFrom`
plus the fact that markers bind no slot. -/
theorem wfFromN_lowerFlatNM :
    ∀ (rs : List RotN) (a c : Nat), (∀ r ∈ rs, RotOKN a r) →
      PPMProgN.wfFromN c (lowerFlatNM a c rs) = true
  | [],      _, _, _ => rfl
  | r :: rs, a, c, h => by
      show PPMProgN.wfFromN c (lowerRotNM a c r
          ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs) = true
      rw [PPMProgN.wfFromN_append, cwidthN_lowerRotNM,
          wfFromN_lowerFlatNM rs (a + rotAncN r) (c + rotSlotsN r)
            (fun r' hr' => (h r' (List.mem_cons_of_mem _ hr')).mono (Nat.le_add_right _ _)),
          Bool.and_true]
      obtain ⟨hs, hw, hne⟩ := h r (List.mem_cons_self ..)
      show PPMProgN.wfFromN c (magicMarks r.neg r.angle.exp a ++ eraseMarks _) = true
      rw [PPMProgN.wfFromN_append, cwidthN_magicMarks, wfFromN_magicMarks,
          Nat.add_zero, wfFromN_eraseMarks, wfFromN_map,
          lowerRotN_wf a c r hs (FormalRV.Descent.ShorCapstone.isEmpty_eq_false_of_ne hne) hw]
      rfl

theorem wfN_lowerFlatNM (rs : List RotN) (a : Nat) (h : ∀ r ∈ rs, RotOKN a r) :
    PPMProgN.wfN (lowerFlatNM a 0 rs) = true :=
  wfFromN_lowerFlatNM rs a 0 h

/-! ### §7.3 ★★★★★ THE CRUX — the amplitudes ARE recoverable from the program. -/

/-- Depth `2`: the `|Y⟩` amplitude `i`.  Note the marker is UNSIGNED here on purpose — `ancInAmp`
at `piQuarter` is `I` for both signs (`RotStep.lean:56`), the negative `π/4` being absorbed by the
appended `frame`. -/
theorem magicAmp_two : magicAmp false ⟨2⟩ = Complex.I := by
  have h : (2 : ℝ) * magicTheta false ⟨2⟩ = Real.pi / 2 := by
    show (2 : ℝ) * (if false then -((⟨2⟩ : RAngleN).val) else (⟨2⟩ : RAngleN).val) = _
    simp only [Bool.false_eq_true, if_false, RAngleN.val]
    ring
  rw [magicAmp, h, phaseC_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Depth `3`: the marker's amplitude IS the repo's `ancInAmp`, BOTH chiralities. -/
theorem magicAmp_three_eq_ancInAmp (neg : Bool) (P : PauliProduct) :
    magicAmp neg ⟨3⟩ = ancInAmp (⟨neg, RAngle.piEighth, P⟩ : Rot) := by
  cases neg
  · show phaseC (2 * (⟨3⟩ : RAngleN).val) = phaseC (Real.pi / 4)
    rw [show (2 : ℝ) * (⟨3⟩ : RAngleN).val = Real.pi / 4 from by rw [RAngleN.val]; ring]
  · show phaseC (2 * -((⟨3⟩ : RAngleN).val)) = phaseC (-(Real.pi / 4))
    rw [show (2 : ℝ) * -((⟨3⟩ : RAngleN).val) = -(Real.pi / 4) from by rw [RAngleN.val]; ring]

/-- Depth `≥ 4`: the cascade markers reproduce `LowerRotN.tAmps` exactly. -/
theorem ancAmpsOfProg_magicMarksT (neg : Bool) :
    ∀ (j q : Nat), ancAmpsOfProg (magicMarksT neg j q) = tAmps neg j
  | 0,       _ => rfl
  | (j + 1), q => by
      show ancAmpOf (PPMStmtN.useMagic neg ⟨j + 3⟩ q)
          ++ ancAmpsOfProg (magicMarksT neg j (q + 1)) = _
      rw [ancAmpsOfProg_magicMarksT neg j (q + 1)]
      show magicAmp neg ⟨j + 3⟩ :: tAmps neg j = phaseC (2 * tTheta neg (j + 1)) :: tAmps neg j
      rfl

/-- **The marker prefix of one rotation reproduces `ExactShorPPM.rotAmpsN`.** -/
theorem ancAmpsOfProg_magicMarks (neg : Bool) (e a : Nat) (P : PauliProduct) :
    ancAmpsOfProg (magicMarks neg e a) = rotAmpsN (⟨neg, ⟨e⟩, P⟩ : RotN) := by
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 =>
      show [magicAmp false ⟨2⟩] = [ancInAmp (⟨neg, RAngle.piQuarter, P⟩ : Rot)]
      rw [magicAmp_two]
      rfl
  | 3 =>
      show [magicAmp neg ⟨3⟩] = [ancInAmp (⟨neg, RAngle.piEighth, P⟩ : Rot)]
      rw [magicAmp_three_eq_ancInAmp neg P]
  | (k + 4) =>
      show ancAmpOf (PPMStmtN.useZero a) ++ ancAmpsOfProg (magicMarksT neg (k + 2) (a + 1))
          = 0 :: tAmps neg (k + 2)
      rw [ancAmpsOfProg_magicMarksT neg (k + 2) (a + 1)]
      rfl

theorem ancAmpsOfProg_lowerRotNM (a c : Nat) (r : RotN) :
    ancAmpsOfProg (lowerRotNM a c r) = rotAmpsN r := by
  obtain ⟨neg, ⟨e⟩, ax⟩ := r
  show ancAmpsOfProg (magicMarks neg e a ++ eraseMarks _) = _
  rw [ancAmpsOfProg_append, ancAmpsOfProg_eraseMarks, List.append_nil,
      ancAmpsOfProg_magicMarks neg e a ax]

/-- **★★★★★ THE CRUX THEOREM.**  The ancilla input-amplitude list that `ExactShorPPM.ancAmpsN`
computes by walking the ROTATION LIST is recovered EXACTLY by walking the PROGRAM's own markers.

This is what the milestone hinges on: resource (the `countMagicN` ledger of §6) and semantics (the
input state of the capstone below) are now properties of the SAME DATA — a `PPMProgN`. -/
theorem ancAmpsOfProg_lowerFlatNM (a c : Nat) :
    ∀ (rs : List RotN), ancAmpsOfProg (lowerFlatNM a c rs) = ancAmpsN rs
  | []      => rfl
  | r :: rs => by
      show ancAmpsOfProg (lowerRotNM a c r
          ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [ancAmpsOfProg_append, ancAmpsOfProg_lowerRotNM,
          ancAmpsOfProg_lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs]
      rfl

/-! ### §7.4 ★★★ THE CAPSTONE — one program object, both readouts.

`ExactShorPPM.lowerFlatN_denote` (`ExactShorPPM.lean:542`) is stated with the input ancilla state
built from `ancAmpsN rs` — data that lives OUTSIDE the program.  The same theorem, restated with the
ancilla register built from `ancAmpsOfProg` OF THE PROGRAM: the state the semantics runs on is now
a function of the program object whose `countMagicN` ledger prices it. -/

theorem lowerFlatNM_denote (rs : List RotN) (m : Nat) (ψ : Fin (2 ^ m) → ℂ)
    (ω : Nat → Bool) (outs : List Bool)
    (h1 : ∀ r ∈ rs, sortedStrict r.axis = true)
    (h2 : ∀ r ∈ rs, PauliProduct.width r.axis ≤ m)
    (h3 : ∀ r ∈ rs, ∀ f ∈ r.axis, f.kind = PKind.z ∨ f.kind = PKind.x) :
    (progDenoteN (ampsWidth m (ancAmpsOfProg (lowerFlatNM m outs.length rs))) ω outs
        (lowerFlatNM m outs.length rs)).mulVec
      (stateOver (ancAmpsOfProg (lowerFlatNM m outs.length rs))
        (ancAmpsOfProg (lowerFlatNM m outs.length rs)) m ψ)
      = branchScalarN ω rs outs.length
          • stateOver (ancAmpsOfProg (lowerFlatNM m outs.length rs))
              (ancOutAmpsN ω rs outs.length) m
              ((FormalRV.Descent.RotN.denoteSeq m rs).mulVec ψ) := by
  rw [ancAmpsOfProg_lowerFlatNM, lowerFlatNM_progDenoteN]
  exact lowerFlatN_denote rs m ψ ω outs h1 h2 h3

/-! ### §7.5 The angle-typed ledger of the annotated program.

`Resource.countMagicT` sees ONE T state per depth-`≥ 3` rotation and is blind to the deeper
cascade states (`LowerRotN`'s honest scope, `ExactShorPPM.lowerFlatN_magicT`).  `countMagicN` sees
each depth separately, off the same program. -/

theorem countMagicS_useMagic (d e : Nat) (neg : Bool) (q : Nat) :
    countMagicS ⟨d⟩ (PPMStmtN.useMagic neg ⟨e⟩ q) = if e = d then 1 else 0 := by
  show (if (⟨e⟩ : RAngleN) = ⟨d⟩ then 1 else 0) = _
  by_cases h : e = d
  · subst h; simp
  · rw [if_neg (by simpa using h), if_neg h]

theorem countMagicN_eraseMarks (α : RAngleN) (p : PPMProgN) :
    countMagicN α (eraseMarks p) = 0 := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      by_cases h : isMark st = true
      · rw [show eraseMarks (st :: t) = eraseMarks t from by simp [eraseMarks, h]]
        exact ih
      · simp only [Bool.not_eq_true] at h
        rw [show eraseMarks (st :: t) = st :: eraseMarks t from by simp [eraseMarks, h]]
        show countMagicS α st + countMagicN α (eraseMarks t) = 0
        rw [ih, show countMagicS α st = 0 from by
          cases st <;> first | rfl | simp [isMark] at h]

/-- The `k`-block cascade tail consumes exactly one state at each depth `3 … k+2`. -/
theorem countMagicN_magicMarksT (d : Nat) (neg : Bool) :
    ∀ (j q : Nat),
      countMagicN ⟨d⟩ (magicMarksT neg j q) = if 3 ≤ d ∧ d ≤ j + 2 then 1 else 0
  | 0,       _ => by
      show (0 : Nat) = _
      rw [if_neg (by omega)]
  | (j + 1), q => by
      show countMagicS ⟨d⟩ (PPMStmtN.useMagic neg ⟨j + 3⟩ q)
          + countMagicN ⟨d⟩ (magicMarksT neg j (q + 1)) = _
      rw [countMagicN_magicMarksT d neg j (q + 1), countMagicS_useMagic]
      by_cases h1 : j + 3 = d
      · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : 3 ≤ d ∧ d ≤ j + 2
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]

/-- **THE PER-DEPTH MAGIC LEDGER OF ONE ROTATION**, read off the program: a depth-`2` rotation
consumes one `|Y⟩` and nothing else; a depth-`e ≥ 3` rotation consumes exactly one state at each
depth `3 … e`.  ⚠ It does NOT price them: producing a depth-`≥ 4` state is the distillation
obligation `LowerRotN.deepMagicDepths` names and does not discharge. -/
theorem countMagicN_magicMarks (d : Nat) (neg : Bool) (e a : Nat) :
    countMagicN ⟨d⟩ (magicMarks neg e a)
      = if (e = 2 ∧ d = 2) ∨ (3 ≤ e ∧ 3 ≤ d ∧ d ≤ e) then 1 else 0 := by
  match e with
  | 0 => show (0 : Nat) = _; rw [if_neg (by omega)]
  | 1 => show (0 : Nat) = _; rw [if_neg (by omega)]
  | 2 =>
      show countMagicS ⟨d⟩ (PPMStmtN.useMagic false ⟨2⟩ a) + 0 = _
      rw [countMagicS_useMagic, Nat.add_zero]
      by_cases h : (2 : Nat) = d
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
  | 3 =>
      show countMagicS ⟨d⟩ (PPMStmtN.useMagic neg ⟨3⟩ a) + 0 = _
      rw [countMagicS_useMagic, Nat.add_zero]
      by_cases h : (3 : Nat) = d
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
  | (k + 4) =>
      show countMagicS ⟨d⟩ (PPMStmtN.useZero a)
          + countMagicN ⟨d⟩ (magicMarksT neg (k + 2) (a + 1)) = _
      rw [show countMagicS (⟨d⟩ : RAngleN) (PPMStmtN.useZero a) = 0 from rfl, Nat.zero_add,
          countMagicN_magicMarksT d neg (k + 2) (a + 1)]
      by_cases h : 3 ≤ d ∧ d ≤ k + 4
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

theorem countMagicN_lowerRotNM (d a c : Nat) (r : RotN) :
    countMagicN ⟨d⟩ (lowerRotNM a c r)
      = if (r.angle.exp = 2 ∧ d = 2) ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp)
        then 1 else 0 := by
  show countMagicN ⟨d⟩ (magicMarks r.neg r.angle.exp a ++ eraseMarks _) = _
  rw [countMagicN_append, countMagicN_magicMarks, countMagicN_eraseMarks, Nat.add_zero]

/-- **THE T-LEVEL LEDGER IS UNCHANGED**: the annotated program's `⟨3⟩`-count is the shared
`Resource.countMagicT` of the existing lowering — one T state per depth-`≥ 3` rotation, at every
depth.  So `Resource/PPMCount.lean` is RECOVERED, not replaced. -/
theorem countMagicN_three_lowerRotNM (a c : Nat) (r : RotN) :
    countMagicN ⟨3⟩ (lowerRotNM a c r) = Resource.countMagicT (lowerRotN a c r) := by
  rw [countMagicN_lowerRotNM, lowerRotN_magicT]
  by_cases h : 3 ≤ r.angle.exp
  · rw [if_pos (by omega), if_pos (by simpa using h)]
  · rw [if_neg (by omega), if_neg (by simpa using h)]

/-- **THE DEEP LEDGER `Resource.countMagicT` CANNOT SEE.**  A depth-`e` rotation consumes exactly
one magic state at EACH depth `3 … e`, and `countMagicN` reads every one of them off the program —
whereas `countMagicT` reports `1` for the whole cascade (`LowerRotN.lowerRotN_magicT`). -/
theorem countMagicN_lowerRotNM_deep (a c d : Nat) (r : RotN) (hd : 3 ≤ d) (hde : d ≤ r.angle.exp) :
    countMagicN ⟨d⟩ (lowerRotNM a c r) = 1 := by
  rw [countMagicN_lowerRotNM, if_pos (by omega)]

theorem countMagicN_lowerFlatNM (d a c : Nat) :
    ∀ (rs : List RotN),
      countMagicN ⟨d⟩ (lowerFlatNM a c rs)
        = rs.countP (fun r => decide ((r.angle.exp = 2 ∧ d = 2)
            ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp)))
  | []      => rfl
  | r :: rs => by
      show countMagicN ⟨d⟩ (lowerRotNM a c r
          ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [countMagicN_append, countMagicN_lowerRotNM,
          countMagicN_lowerFlatNM d (a + rotAncN r) (c + rotSlotsN r) rs, List.countP_cons]
      by_cases h : (r.angle.exp = 2 ∧ d = 2) ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp)
      · rw [if_pos h, if_pos (by simpa using h)]
        omega
      · rw [if_neg h, if_neg (by simpa using h)]
        omega

/-! ## §8. THE AMPLITUDE INEQUALITIES — what makes the negative controls bite.

A negative control is worthless unless the two sides are PROVABLY different.  These three
inequalities are the ones the controls need: chirality matters, depth matters, and a magic state is
never the `|0⟩` flag. -/

theorem phaseC_re' (θ : ℝ) : (phaseC θ).re = Real.cos θ := by
  rw [phaseC_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem phaseC_im' (θ : ℝ) : (phaseC θ).im = Real.sin θ := by
  rw [phaseC_eq]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem magicAmp_three_neg : magicAmp true ⟨3⟩ = phaseC (-(Real.pi / 4)) := by
  show phaseC (2 * -((⟨3⟩ : RAngleN).val)) = _
  rw [show (2 : ℝ) * -((⟨3⟩ : RAngleN).val) = -(Real.pi / 4) from by rw [RAngleN.val]; ring]

theorem magicAmp_ne_zero (neg : Bool) (α : RAngleN) : magicAmp neg α ≠ 0 := by
  show phaseC (2 * magicTheta neg α) ≠ 0
  rw [phaseC]
  exact Complex.exp_ne_zero _

/-- **★ CHIRALITY IS NOT RECOVERABLE FROM AN UNSIGNED MARKER.**  `|T⟩` and `|T†⟩` have different
amplitudes, so `useMagic` MUST carry the sign — the item's specified `useMagic (α) (q)` would make
the crux theorem false at every `neg = true` rotation, of which the exact inverse-QFT ladder has
many (`exactIQFTRots 3` contains six). -/
theorem magicAmp_chirality_ne : magicAmp false ⟨3⟩ ≠ magicAmp true ⟨3⟩ := by
  rw [magicAmp_three, magicAmp_three_neg]
  intro h
  have h2 := congrArg Complex.im h
  rw [phaseC_im', phaseC_im', Real.sin_neg, Real.sin_pi_div_four] at h2
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **★ DEPTH IS NOT RECOVERABLE FROM AN UNTYPED MARKER.**  `|Y⟩` and `|T⟩` differ, so a single
`useT` constructor cannot name the cascade's deeper states either. -/
theorem magicAmp_depth_ne : magicAmp false ⟨2⟩ ≠ magicAmp false ⟨3⟩ := by
  rw [magicAmp_two, magicAmp_three]
  intro h
  have h2 := congrArg Complex.re h
  rw [Complex.I_re, phaseC_re', Real.cos_pi_div_four] at h2
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### §8.1 THE NEGATIVE CONTROLS — the decoupling is genuinely gone.

The defect was that the amplitude and the program were properties of DIFFERENT data.  The controls
below show the amplitude list now MOVES when the program's markers move — and, honestly, that the
denotation alone still does not (which is why the coupling runs through the input state). -/

theorem ancAmpsOfProg_useMagic (neg : Bool) (α : RAngleN) (q : Nat) :
    ancAmpsOfProg [PPMStmtN.useMagic neg α q] = [magicAmp neg α] := rfl

theorem ancAmpsOfProg_useZero (q : Nat) : ancAmpsOfProg [PPMStmtN.useZero q] = [0] := rfl

/-- **★★ PERTURBING A MARKER PERTURBS THE DERIVED AMPLITUDES** — chirality, depth, and
magic-vs-flag are all visible to `ancAmpsOfProg`.  This is exactly the coupling the item adds. -/
theorem ancAmpsOfProg_sees_marker_perturbation :
    ancAmpsOfProg [PPMStmtN.useMagic false ⟨3⟩ 0]
        ≠ ancAmpsOfProg [PPMStmtN.useMagic true ⟨3⟩ 0]
    ∧ ancAmpsOfProg [PPMStmtN.useMagic false ⟨3⟩ 0]
        ≠ ancAmpsOfProg [PPMStmtN.useMagic false ⟨2⟩ 0]
    ∧ ancAmpsOfProg [PPMStmtN.useMagic false ⟨3⟩ 0] ≠ ancAmpsOfProg [PPMStmtN.useZero 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : magicAmp false ⟨3⟩ = magicAmp true ⟨3⟩ := by
      simpa [ancAmpsOfProg_useMagic] using h
    exact magicAmp_chirality_ne h'
  · intro h
    have h' : magicAmp false ⟨3⟩ = magicAmp false ⟨2⟩ := by
      simpa [ancAmpsOfProg_useMagic] using h
    exact magicAmp_depth_ne h'.symm
  · intro h
    have h' : magicAmp false ⟨3⟩ = 0 := by
      simpa [ancAmpsOfProg_useMagic, ancAmpsOfProg_useZero] using h
    exact magicAmp_ne_zero false ⟨3⟩ h'

/-- ⚠ **THE HONEST OTHER HALF.**  `progDenoteN` alone is still marker-BLIND: markers denote `1`, as
in the existing `stmtDenote`.  This file does not make injection a denotational primitive (that
needs a non-square isometry semantics); it makes the ancilla REGISTER a function of the program, so
the composite `progDenoteN … |>.mulVec (stateOver (ancAmpsOfProg p) …)` is marker-sensitive. -/
theorem progDenoteN_marker_blind (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (n n' : Bool) (α α' : RAngleN) (q q' : Nat) :
    progDenoteN d ω outs [PPMStmtN.useMagic n α q]
      = progDenoteN d ω outs [PPMStmtN.useMagic n' α' q'] := rfl

/-- **★★ …AND THE COMPOSITE DOES SEE IT.**  The program-derived ancilla register itself changes
when a marker changes, so the state the branch semantics runs on is a function of the markers. -/
theorem stateOver_sees_marker_perturbation :
    stateOver (ancAmpsOfProg [PPMStmtN.useMagic false ⟨3⟩ 0])
        (ancAmpsOfProg [PPMStmtN.useMagic false ⟨3⟩ 0]) 0 (fun _ => 1)
      ≠ stateOver (ancAmpsOfProg [PPMStmtN.useMagic true ⟨3⟩ 0])
        (ancAmpsOfProg [PPMStmtN.useMagic true ⟨3⟩ 0]) 0 (fun _ => 1) := by
  intro h
  have h1 := congrFun h (1 : Fin (2 ^ 1))
  have hval : ∀ x : ℂ, tensorHigh 0 1 x (fun _ => 1) (1 : Fin (2 ^ 1)) = x := by
    intro x
    show (if ((1 : Fin (2 ^ 1)) : Nat).testBit 0 then x else 1) * 1 = x
    norm_num
  rw [show stateOver (ancAmpsOfProg [PPMStmtN.useMagic false ⟨3⟩ 0])
        (ancAmpsOfProg [PPMStmtN.useMagic false ⟨3⟩ 0]) 0 (fun _ => 1)
      = tensorHigh 0 1 (magicAmp false ⟨3⟩) (fun _ => 1) from rfl,
      show stateOver (ancAmpsOfProg [PPMStmtN.useMagic true ⟨3⟩ 0])
        (ancAmpsOfProg [PPMStmtN.useMagic true ⟨3⟩ 0]) 0 (fun _ => 1)
      = tensorHigh 0 1 (magicAmp true ⟨3⟩) (fun _ => 1) from rfl,
      hval, hval] at h1
  exact magicAmp_chirality_ne h1

/-! ### §8.2 ★ WHY THE TWO DEVIATIONS FROM THE SPECIFIED SIGNATURE ARE FORCED.

Two theorems, both about the EXISTING lowering read through the EXISTING `useT` marker: it loses
the chirality, and it loses the deep states and the flag.  These are the counterexamples that make
`useMagic`'s `neg` field and the `useZero` constructor necessary rather than decorative — and they
are the precise form in which the item's suggested crux statement
`ancAmpsOfProg ((lowerFlatN n c rs).map ofPPMStmt) = ancAmpsN rs` is FALSE. -/

theorem tAmps_length (neg : Bool) : ∀ (k : Nat), (tAmps neg k).length = k
  | 0       => rfl
  | (k + 1) => by
      show (tAmps neg k).length + 1 = k + 1
      rw [tAmps_length neg k]

/-- **THE SUGGESTED CRUX IS FALSE AT `neg = true`, DEPTH 3.**  The embedded `useT` marker reports
the `|T⟩` amplitude for a rotation whose lowering actually consumes `|T†⟩`. -/
theorem unsigned_T_marker_loses_the_chirality (a c : Nat) (P : PauliProduct) :
    ancAmpsOfProg ((lowerRotN a c (⟨true, ⟨3⟩, P⟩ : RotN)).map ofPPMStmt)
      ≠ ancAmpsN [(⟨true, ⟨3⟩, P⟩ : RotN)] := by
  rw [ancAmpsOfProg_map_ofPPMStmt,
      show FormalRV.Resource.countMagicT (lowerRotN a c (⟨true, ⟨3⟩, P⟩ : RotN)) = 1 from by
        rw [lowerRotN_magicT]; norm_num,
      show ancAmpsN [(⟨true, ⟨3⟩, P⟩ : RotN)] = [ancInAmp (⟨true, RAngle.piEighth, P⟩ : Rot)]
        from rfl,
      ← magicAmp_three_eq_ancInAmp true P]
  intro h
  exact magicAmp_chirality_ne (by
    rw [magicAmp_three]
    simpa using h)

/-- **THE SUGGESTED CRUX IS FALSE AT EVERY DEPTH `≥ 4`.**  A depth-4 rotation allocates THREE
ancillas (flag + two magic states) but emits ONE `useT`, so the embedded program's derivable
amplitude list has the wrong LENGTH — no amount of chirality bookkeeping fixes it, which is why
`useZero` and the angle field both have to exist. -/
theorem T_marker_loses_the_deep_states_and_the_flag (a c : Nat) (P : PauliProduct) :
    ancAmpsOfProg ((lowerRotN a c (⟨false, ⟨4⟩, P⟩ : RotN)).map ofPPMStmt)
      ≠ ancAmpsN [(⟨false, ⟨4⟩, P⟩ : RotN)] := by
  intro h
  have hlen := congrArg List.length h
  rw [ancAmpsOfProg_map_ofPPMStmt, List.length_replicate,
      show FormalRV.Resource.countMagicT (lowerRotN a c (⟨false, ⟨4⟩, P⟩ : RotN)) = 1 from by
        rw [lowerRotN_magicT]; norm_num,
      show ancAmpsN [(⟨false, ⟨4⟩, P⟩ : RotN)] = (0 : ℂ) :: tAmps false 2 from rfl,
      List.length_cons, tAmps_length] at hlen
  omega

/-! ### §8.3 `#guard` VALIDATION on the COMPUTABLE shadow.

`ancAmpsOfProg` is noncomputable, so the guards run on `ancMarksOfProg` / `markWiresOfProg`, which
`ancAmpsOfProg_eq_map_marks` proves determine it.  The ORACLE is the physics, not the definition: a
depth-`e` rotation must consume one state at each of the depths `e, e−1, …, 3` plus one `|0⟩` flag,
on consecutive wires from the block's base — that is `LowerRotN`'s construction read independently
off the paper's gate-teleportation cascade. -/

private def dR (neg : Bool) (e : Nat) : RotN := ⟨neg, ⟨e⟩, [⟨0, PKind.z⟩]⟩

-- the embedding round-trips on a mixed program
#guard (([PPMStmt.useT 3, PPMStmt.measure 0 [⟨0, PKind.z⟩], PPMStmt.useCCZ 1 2 4,
          PPMStmt.correct [0] [⟨1, PKind.x⟩] []] : PPMProg).map ofPPMStmt).map toPPMStmt?
        == [some (PPMStmt.useT 3), some (PPMStmt.measure 0 [⟨0, PKind.z⟩]),
            some (PPMStmt.useCCZ 1 2 4), some (PPMStmt.correct [0] [⟨1, PKind.x⟩] [])]
-- the truncation: EXACTLY the positive π/8 marker comes back, nothing else
#guard toPPMStmt? (PPMStmtN.useMagic false ⟨3⟩ 7) == some (PPMStmt.useT 7)
#guard toPPMStmt? (PPMStmtN.useMagic true ⟨3⟩ 7) == none
#guard toPPMStmt? (PPMStmtN.useMagic false ⟨2⟩ 7) == none
#guard toPPMStmt? (PPMStmtN.useMagic false ⟨4⟩ 7) == none
#guard toPPMStmt? (PPMStmtN.useZero 7) == none
-- the readouts agree along the embedding, on the REAL exact-IQFT program
#guard PPMProgN.wfN ((lowerFlatN 6 0 (exactIQFTRots 3)).map ofPPMStmt)
        == PPMProg.wf (lowerFlatN 6 0 (exactIQFTRots 3))
#guard PPMProgN.cwidthN ((lowerFlatN 6 0 (exactIQFTRots 3)).map ofPPMStmt) == 42
#guard PPMProgN.widthN ((lowerFlatN 6 0 (exactIQFTRots 3)).map ofPPMStmt)
        == PPMProg.width (lowerFlatN 6 0 (exactIQFTRots 3))
#guard countMagicN ⟨3⟩ ((lowerFlatN 6 0 (exactIQFTRots 3)).map ofPPMStmt)
        == FormalRV.Resource.countMagicT (lowerFlatN 6 0 (exactIQFTRots 3))

-- THE CRUX, at toy size, against the physics oracle (states at depths e … 3, plus one flag)
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 0]) == []
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 1]) == []
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 2]) == [some (false, 2)]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR true 2]) == [some (false, 2)]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 3]) == [some (false, 3)]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR true 3]) == [some (true, 3)]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 4]) == [none, some (false, 4), some (false, 3)]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR true 4]) == [none, some (true, 4), some (true, 3)]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 6])
        == [none, some (false, 6), some (false, 5), some (false, 4), some (false, 3)]
-- the markers name CONSECUTIVE wires from the block's base, and there is one per ancilla
#guard markWiresOfProg (lowerFlatNM 1 0 [dR false 6]) == [1, 2, 3, 4, 5]
#guard markWiresOfProg (lowerFlatNM 1 0 [dR false 3]) == [1]
#guard (List.range 9).all (fun e =>
    (ancMarksOfProg (lowerFlatNM 1 0 [dR false e])).length == rotAncN (dR false e)) == true
-- a two-rotation program: the second block's wires start where the first block's end
#guard markWiresOfProg (lowerFlatNM 1 0 [dR false 4, dR false 3]) == [1, 2, 3, 4]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 4, dR true 3])
        == [none, some (false, 4), some (false, 3), some (true, 3)]

-- NEGATIVE CONTROL (a): the OLD IR LOSES the chirality — T† is reported as T
#guard ancMarksOfProg ((lowerRotN 1 0 (dR true 3)).map ofPPMStmt) == [some (false, 3)]
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR true 3]) == [some (true, 3)]
-- NEGATIVE CONTROL (b): the OLD IR LOSES the deep states and the flag — ONE T marker at any depth
#guard [3, 4, 5, 6].map (fun e => ancMarksOfProg ((lowerRotN 1 0 (dR false e)).map ofPPMStmt))
        == [[some (false, 3)], [some (false, 3)], [some (false, 3)], [some (false, 3)]]
-- NEGATIVE CONTROL (c): the OLD IR cannot see the |Y⟩ ancilla at all
#guard ancMarksOfProg ((lowerRotN 1 0 (dR false 2)).map ofPPMStmt) == []
#guard ancMarksOfProg (lowerFlatNM 1 0 [dR false 2]) == [some (false, 2)]
-- NEGATIVE CONTROL (d): perturbing a marker CHANGES the derived list
#guard (ancMarksOfProg [PPMStmtN.useMagic false ⟨3⟩ 0]
        == ancMarksOfProg [PPMStmtN.useMagic true ⟨3⟩ 0]) == false
#guard (ancMarksOfProg [PPMStmtN.useMagic false ⟨3⟩ 0]
        == ancMarksOfProg [PPMStmtN.useMagic false ⟨4⟩ 0]) == false
#guard (ancMarksOfProg [PPMStmtN.useMagic false ⟨3⟩ 0]
        == ancMarksOfProg [PPMStmtN.useZero 0]) == false

-- inertness, validated: the annotated program's SKELETON is the embedded one's
#guard eraseMarks (lowerFlatNM 6 0 (exactIQFTRots 3))
        == eraseMarks ((lowerFlatN 6 0 (exactIQFTRots 3)).map ofPPMStmt)
-- NEGATIVE CONTROL on that: the annotated program is NOT the embedded one (annotation is real)
#guard (lowerFlatNM 6 0 (exactIQFTRots 3) == (lowerFlatN 6 0 (exactIQFTRots 3)).map ofPPMStmt)
        == false
-- slots and well-formedness of the annotated program are unchanged
#guard PPMProgN.cwidthN (lowerFlatNM 6 0 (exactIQFTRots 3)) == 42
#guard PPMProgN.wfN (lowerFlatNM 6 0 (exactIQFTRots 3)) == true

-- ★ THE PER-DEPTH LEDGER on the exact 3-wire inverse-QFT ladder, off the PROGRAM.
-- `countMagicT` reports 9 (one per depth-≥3 rotation) and is blind to everything else;
-- `countMagicN` splits that into 9 T states PLUS 3 depth-4 states PLUS 9 |Y⟩ states.
#guard [2, 3, 4, 5, 6].map (fun d => countMagicN ⟨d⟩ (lowerFlatNM 6 0 (exactIQFTRots 3)))
        == [9, 9, 3, 0, 0]
#guard FormalRV.Resource.countMagicT (lowerFlatN 6 0 (exactIQFTRots 3)) == 9
#guard countMagicN ⟨3⟩ (lowerFlatNM 6 0 (exactIQFTRots 3))
        == FormalRV.Resource.countMagicT (lowerFlatN 6 0 (exactIQFTRots 3))
-- NEGATIVE CONTROL on the ledger: the BANDED ladder has NO depth-4 states, so the `3` above is a
-- property of the EXACT object and not an artefact of the counter.
#guard [2, 3, 4].map (fun d => countMagicN ⟨d⟩ (lowerFlatNM 6 0 ((aqft2Rots 3).map ofRot)))
        == [18, 6, 0]
-- the exact ladder DOES contain both chiralities, so the sign field is exercised
#guard ((exactIQFTRots 3).countP (fun r => r.neg)) == 6
#guard ((exactIQFTRots 3).countP (fun r => !r.neg)) == 12

/-! ## §9. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.PPMProgN.PPMProgN.wfFromN_append
#verify_clean FormalRV.Descent.PPMProgN.PPMProgN.widthN_append
#verify_clean FormalRV.Descent.PPMProgN.PPMProgN.cwidthN_append
#verify_clean FormalRV.Descent.PPMProgN.toPPMStmt?_ofPPMStmt
#verify_clean FormalRV.Descent.PPMProgN.ofPPMStmt_injective
#verify_clean FormalRV.Descent.PPMProgN.toPPMStmt?_isSome_iff
#verify_clean FormalRV.Descent.PPMProgN.bindsN_ofPPMStmt
#verify_clean FormalRV.Descent.PPMProgN.wfAtN_ofPPMStmt
#verify_clean FormalRV.Descent.PPMProgN.widthN_ofPPMStmt
#verify_clean FormalRV.Descent.PPMProgN.cwidthN_map
#verify_clean FormalRV.Descent.PPMProgN.widthN_map
#verify_clean FormalRV.Descent.PPMProgN.wfFromN_map
#verify_clean FormalRV.Descent.PPMProgN.wfN_map
#verify_clean FormalRV.Descent.PPMProgN.stmtDenoteN_ofPPMStmt
#verify_clean FormalRV.Descent.PPMProgN.progDenoteN_ofPPMProg
#verify_clean FormalRV.Descent.PPMProgN.bindsN_eq_zero_of_isMark
#verify_clean FormalRV.Descent.PPMProgN.wfAtN_eq_true_of_isMark
#verify_clean FormalRV.Descent.PPMProgN.stmtDenoteN_eq_one_of_isMark
#verify_clean FormalRV.Descent.PPMProgN.isMark_ofPPMStmt_eq_false
#verify_clean FormalRV.Descent.PPMProgN.eraseMarks_append
#verify_clean FormalRV.Descent.PPMProgN.eraseMarks_idem
#verify_clean FormalRV.Descent.PPMProgN.cwidthN_eraseMarks
#verify_clean FormalRV.Descent.PPMProgN.wfFromN_eraseMarks
#verify_clean FormalRV.Descent.PPMProgN.progDenoteN_eraseMarks
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_append
#verify_clean FormalRV.Descent.PPMProgN.ancAmpOf_eq_nil_of_not_isMark
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_eraseMarks
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_eq_map_marks
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_length
#verify_clean FormalRV.Descent.PPMProgN.magicAmp_three
#verify_clean FormalRV.Descent.PPMProgN.ancAmpOf_ofPPMStmt
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_map_ofPPMStmt
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_append
#verify_clean FormalRV.Descent.PPMProgN.countMagicCCZN_append
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_three_map
#verify_clean FormalRV.Descent.PPMProgN.countMagicCCZN_map
#verify_clean FormalRV.Descent.PPMProgN.isMark_all_magicMarksT
#verify_clean FormalRV.Descent.PPMProgN.eraseMarks_magicMarks
#verify_clean FormalRV.Descent.PPMProgN.cwidthN_magicMarksT
#verify_clean FormalRV.Descent.PPMProgN.cwidthN_magicMarks
#verify_clean FormalRV.Descent.PPMProgN.wfFromN_magicMarksT
#verify_clean FormalRV.Descent.PPMProgN.wfFromN_magicMarks
#verify_clean FormalRV.Descent.PPMProgN.eraseMarks_lowerRotNM
#verify_clean FormalRV.Descent.PPMProgN.eraseMarks_lowerFlatNM
#verify_clean FormalRV.Descent.PPMProgN.lowerFlatNM_progDenoteN
#verify_clean FormalRV.Descent.PPMProgN.cwidthN_lowerRotNM
#verify_clean FormalRV.Descent.PPMProgN.cwidthN_lowerFlatNM
#verify_clean FormalRV.Descent.PPMProgN.wfFromN_lowerFlatNM
#verify_clean FormalRV.Descent.PPMProgN.wfN_lowerFlatNM
#verify_clean FormalRV.Descent.PPMProgN.magicAmp_two
#verify_clean FormalRV.Descent.PPMProgN.magicAmp_three_eq_ancInAmp
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_magicMarksT
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_magicMarks
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_lowerRotNM
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_lowerFlatNM
#verify_clean FormalRV.Descent.PPMProgN.lowerFlatNM_denote
#verify_clean FormalRV.Descent.PPMProgN.countMagicS_useMagic
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_eraseMarks
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_magicMarksT
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_magicMarks
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_lowerRotNM
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_three_lowerRotNM
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_lowerRotNM_deep
#verify_clean FormalRV.Descent.PPMProgN.countMagicN_lowerFlatNM
#verify_clean FormalRV.Descent.PPMProgN.phaseC_re'
#verify_clean FormalRV.Descent.PPMProgN.phaseC_im'
#verify_clean FormalRV.Descent.PPMProgN.magicAmp_three_neg
#verify_clean FormalRV.Descent.PPMProgN.magicAmp_ne_zero
#verify_clean FormalRV.Descent.PPMProgN.magicAmp_chirality_ne
#verify_clean FormalRV.Descent.PPMProgN.magicAmp_depth_ne
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_useMagic
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_useZero
#verify_clean FormalRV.Descent.PPMProgN.ancAmpsOfProg_sees_marker_perturbation
#verify_clean FormalRV.Descent.PPMProgN.progDenoteN_marker_blind
#verify_clean FormalRV.Descent.PPMProgN.stateOver_sees_marker_perturbation
#verify_clean FormalRV.Descent.PPMProgN.tAmps_length
#verify_clean FormalRV.Descent.PPMProgN.unsigned_T_marker_loses_the_chirality
#verify_clean FormalRV.Descent.PPMProgN.T_marker_loses_the_deep_states_and_the_flag

end FormalRV.Descent.PPMProgN
