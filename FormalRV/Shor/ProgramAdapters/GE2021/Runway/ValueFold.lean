/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueFold
  ─────────────────────────────────────────────────────
  CERTIFICATE tier.  THE SEMANTIC COLUMN for the shipped carry-runway adder, on the WHOLE
  multi-piece register — and the `Contract.FunctionalCorrect` for a COMPOSITE GE2021 program
  object rather than a leaf.

  ## What this says that `Runway/Value.lean` does not

  `gRunwayAdd_piece_value` is a **per-piece** statement: for each `m`, piece `m`'s register holds
  `a_m + b_m`.  That is not the adder's arithmetic meaning.  A carry-runway adder's whole point is
  that the `k` pieces together represent ONE integer in a redundant place-value encoding, and the
  theorem that matters is about the decode across all of them:

      relocContigDecode L q k (output)
        = relocContigAugend L q k f + relocContigAddend L A k f

  i.e. **the shipped program adds the two multi-piece numbers**.  Per-piece exactness does not give
  this — the pieces' runway bits are what absorb the carries, and assembling `Σ a_m·2^(m·(L-1))`
  from `k` separate statements is the induction `relocContigDecode_of_pieces` performs.

  ## ⚠ TWO TERMINOLOGIES CALLED "CONTIGUOUS", ON DIFFERENT AXES

  * `RunwayAdderContiguous` (the repo) means contiguous PLACE VALUE: each piece's runway carry
    lands at the next piece's low place, so the inter-piece carry-fold is done by place value.
  * The GE2021 repair means contiguous WIRE LAYOUT: the accumulator bands tile `[q, q+k·L)` flush.

  They are ORTHOGONAL, and the place-value argument survives the relocation VERBATIM with only the
  index family swapped — which is why this module's headline reads the same as before.  The next
  reader must not conclude from the word "contiguous" in `RunwayAdderContiguous` that the repo's
  theory already covered the repair; it did not, and its `contiguousDecode` reads INTERLEAVED
  wires.

  ## What the repair DELETED here

  `kClean_shift_of_kCleanAt` (the "at base q" → "base 0" bridge) is GONE.  It existed only to feed
  `runwayAddK_contiguous`, which is stated at base 0 in the interleaved layout.  The relocated
  adder takes `accBase` and `addBase` as free `Nat`s, so the whole relocated theory is stated at
  `(L, q, A)` directly and there IS no base-0 form to shift into.  Keeping it would be carrying a
  scar with no wound.

  No `sorry`, no `native_decide`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Value
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Contract

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §1. ★★★ THE ADDER'S ARITHMETIC MEANING, ON THE SHIPPED PROGRAM, AT EVERY PARAMETER -/

/-- **★★★ THE SHIPPED CARRY-RUNWAY ADDER ADDS.**

Run the frozen GE2021 `gRunwayAdd` on any state whose pieces are clean; the contiguous decode of
the accumulator afterwards is exactly `augend + addend`, as integers, across all `pieceCount`
pieces — where "the accumulator" is now the paper's own flush band `[q, q + pieceCount·pieceLen)`.

This is `Circ.applyNat` of the program the paper ships — no `flatC`, no `#guard`, no
single-configuration `decide`, and no per-piece hedge.

★ THE `(j + q)` DOWN-SHIFT WRAPPERS ARE GONE from both sides.  They existed only because the
base-0 repo theory had to be re-based; `relocContigDecode` carries `q` in the index, so the
statement reads the wires directly. -/
theorem gRunwayAdd_value (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) (f : Nat → Bool)
    (hclean : relocKCleanAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                (pieceCount bits gSep) f) :
    relocContigDecode pieceLen q (pieceCount bits gSep)
        (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f)
      = relocContigAugend pieceLen q (pieceCount bits gSep) f
        + relocContigAddend pieceLen (q + pieceCount bits gSep * pieceLen)
            (pieceCount bits gSep) f := by
  rw [gRunwayAdd_represents bits gSep pieceLen q f]
  exact relocRunwayAddAt_contiguous pieceLen q (q + pieceCount bits gSep * pieceLen) hL
    (pieceCount bits gSep) (le_refl _) f hclean

/-! ## §2. ★ The FOLD's version — from an `IterReady` state, not a clean one

Between windows the runways CARRY the deferred carries, so the fold's adds do not start from
`relocKCleanAt`.  This is the version stated at `relocIterReadyAt` plus a per-piece no-overflow
side condition, and it is the shape Arm A's window fold needs.

⚠ TWO SYNTACTIC CHANGES THAT BREAK CALLERS.  (1) The vestigial `1 *` is dropped — it was the
`t = 1` residue of `runwayAddK_iter_contiguous`'s `t · addend`.  (2) The `(fun j => … (j + q))`
wrappers are gone.  (3) The no-overflow bound is written `< 2 ^ pieceLen` rather than
`< 2 ^ ((pieceLen-1)+1)`; it is the same proposition, and under the repair the `% 2^n` it disposes
of is EXPLICIT in `relocated_sumCorrect` rather than hidden, so its job is visible on the page. -/

/-- **★ The shipped adder ACCUMULATES**, from any `relocIterReadyAt` state: the contiguous decode
goes up by the addend.  This is the statement a fold consumes; `gRunwayAdd_value` is the entry
point that establishes it. -/
theorem gRunwayAdd_accumulates (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) (f : Nat → Bool)
    (hready : relocIterReadyAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                (pieceCount bits gSep) f)
    (hno : ∀ m, m < pieceCount bits gSep →
      relocSegRegAt pieceLen q m f
        + relocSegAddendAt pieceLen (q + pieceCount bits gSep * pieceLen) m f
        < 2 ^ pieceLen) :
    relocContigDecode pieceLen q (pieceCount bits gSep)
        (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f)
      = relocContigDecode pieceLen q (pieceCount bits gSep) f
        + relocContigAddend pieceLen (q + pieceCount bits gSep * pieceLen)
            (pieceCount bits gSep) f := by
  rw [gRunwayAdd_represents bits gSep pieceLen q f]
  exact relocRunwayAddAt_iter pieceLen q (q + pieceCount bits gSep * pieceLen) hL
    (pieceCount bits gSep) (le_refl _) f hready hno

/-! ## §3. ★★ THE CONTRACT OBLIGATION

`FunctionalCorrect φ Pre decode eval impl` is `∀ c, Pre c → decode c (φ.out impl c) = eval c`.  At
`decode := the contiguous decode` and `eval := augend + addend` this IS §1 — so the shipped
carry-runway adder is a certified gadget in the repo's own vocabulary, with the same obligation
name every other gadget uses.  The obligation name, the `CircIR.interp` skeleton, `RwCfg` and
`fun _ => rwAdder` are all UNCHANGED by the repair: only the three function arguments move, and
they move exactly as §1 does. -/

/-- The configuration this certificate is stated over: the four GE2021 parameters plus the entry
state.  `Cfg` carries the state because `Interp`'s `inState` is a function of it.

★ THE ONLY LAYOUT-AGNOSTIC DECLARATION IN THIS FILE — it survives the repair verbatim. -/
structure RwCfg where
  bits : Nat
  gSep : Nat
  pieceLen : Nat
  q : Nat
  f : Nat → Bool

/-- **★★ `FunctionalCorrect` for the shipped carry-runway adder, at every parameter tuple.** -/
theorem gRunwayAdd_functionalCorrect (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) :
    FunctionalCorrect
      (CircIR.interp (rwEnvOf bits gSep pieceLen q) (fun c : RwCfg => c.f))
      (fun c => relocKCleanAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                  (pieceCount bits gSep) c.f)
      (fun _ g => relocContigDecode pieceLen q (pieceCount bits gSep) g)
      (fun c => relocContigAugend pieceLen q (pieceCount bits gSep) c.f
              + relocContigAddend pieceLen (q + pieceCount bits gSep * pieceLen)
                  (pieceCount bits gSep) c.f)
      (fun _ => rwAdder) :=
  fun c hc => gRunwayAdd_value bits gSep pieceLen q hL c.f hc

/-! ## §4. ANTI-VACUITY

The certificate is guarded by `relocKCleanAt`.  A guard nobody satisfies makes it empty, and the
conclusion is an equation between two decodes — which would also be empty if both sides were
always `0`.  Both are ruled out, and so is a third hole the pre-repair file left open. -/

/-- **`relocKCleanAt` is SATISFIABLE** — the all-zero state satisfies it at every parameter. -/
theorem kCleanAt_zero (pieceLen q A k : Nat) :
    relocKCleanAt pieceLen q A k (fun _ => false) :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-- **…and it is NOT trivial**: a state with a piece's RUNWAY bit set refutes it, through the
runway clause specifically (`.2.1`), which is what makes the refutation ATTRIBUTABLE.  At
`(pieceLen, q, A, k) = (4, 0, 8, 1)` the three guarded wires are carry-in `12`, runway `3` and
addend-top `11`; wire `3` is DISTINCT from both, so this cannot be passing by hitting the wrong
clause. -/
theorem kCleanAt_not_trivial :
    ¬ relocKCleanAt 4 0 8 1 (fun p => decide (p = 3)) := by
  intro h
  have := (h 0 (by omega)).2.1
  simp [rwAccBase] at this

/-- …and the OTHER two clauses are individually non-trivial too, through `.1` (carry-in, wire 12)
and `.2.2` (addend-top, wire 11).  Three separate refutations at three distinct wires is what
"attributable negative control" means here. -/
theorem kCleanAt_not_trivial_carry :
    ¬ relocKCleanAt 4 0 8 1 (fun p => decide (p = 12)) := by
  intro h
  have := (h 0 (by omega)).1
  simp [rwAddBase] at this

theorem kCleanAt_not_trivial_addend_top :
    ¬ relocKCleanAt 4 0 8 1 (fun p => decide (p = 11)) := by
  intro h
  have := (h 0 (by omega)).2.2
  simp [rwAddBase] at this

/-- **★ The conclusion is not `0 = 0`, and the configuration is not DEGENERATE.**

⚠ Found by measuring: at `pieceLen = 1` the payload width is `pieceLen - 1 = 0`, so every payload
register is ZERO BITS WIDE and both sides of §1 are `0` at every state.  A witness there would
have been exactly the kind of vacuity `#verify_clean` cannot see.

This one uses `pieceLen = 2` (payload width 1), `bits = gSep = 1` (one piece), `q = 0`.  With
`pieceCount 1 1 = 1` the addend band starts at `A = q + 1·2 = 2`: the accumulator is `[0,2)` with
payload wire `0` and runway wire `1`; the addend is `[2,4)` with payload wire `2` and top wire `3`;
the carry-in is wire `4`.  Entry state `{0, 2}`: augend `1`, addend `1`, and the accumulator
afterwards decodes to `2`.  The adder really added. -/
theorem gRunwayAdd_value_witness :
    relocContigDecode 2 0 (pieceCount 1 1)
        (Circ.applyNat (rwEnvOf 1 1 2 0) rwAdder (fun p => decide (p = 0 ∨ p = 2))) = 2
      ∧ relocContigAugend 2 0 (pieceCount 1 1) (fun p => decide (p = 0 ∨ p = 2)) = 1
      ∧ relocContigAddend 2 2 (pieceCount 1 1) (fun p => decide (p = 0 ∨ p = 2)) = 1
      ∧ (1 : Nat) + 1 = 2 := by
  refine ⟨?_, by decide, by decide, rfl⟩
  rw [gRunwayAdd_represents 1 1 2 0]
  decide

/-- …and the entry state really satisfies the guard, so the witness is an INSTANCE of §1 rather
than a separate computation that happens to agree.  The guard is satisfied NON-TRIVIALLY: the two
payload wires 0 and 2 are SET while the three guarded wires 4, 1, 3 are clear. -/
theorem gRunwayAdd_value_witness_pre :
    relocKCleanAt 2 0 2 (pieceCount 1 1) (fun p => decide (p = 0 ∨ p = 2)) := by
  intro j hj
  have hj1 : j < 1 := hj
  have : j = 0 := Nat.lt_one_iff.mp hj1
  subst this
  exact ⟨by decide, by decide, by decide⟩

/-- **★★ A NON-DEGENERATE witness: TWO pieces, a live runway carry, and a real place-value fold.**

`gRunwayAdd_value_witness` runs at `pieceCount = 1` and payload width `1`, so its
`relocContigDecode` is a ONE-TERM sum: the `2^(m·(pieceLen-1))` place value is never exercised and
no carry ever crosses a piece.  The pre-repair file shipped exactly that hole one axis over from
the `pieceLen = 1` hole it warns about, and the repair is the moment to close it.

This uses `(bits, gSep, pieceLen, q) = (6, 3, 4, 0)` — the SAME tuple `Runway/Witness.lean` pins —
so `pieceCount = 2`, payload width `3`, `A = 8`.  Piece 0's accumulator is `[0,4)`, its addend
`[8,12)` and its carry-in wire `12`; piece 1's are `[4,8)`, `[13,17)` and wire `17`.  Augend `3`
(wires 0,1) plus addend `6` (wires 9,10) is `9 ≥ 2^3`, so THE CARRY GENUINELY LANDS IN THE RUNWAY
(wire 3). -/
theorem gRunwayAdd_value_witness_two_pieces :
    relocContigDecode 4 0 (pieceCount 6 3)
        (Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder
          (fun i => i == 0 || i == 1 || i == 9 || i == 10)) = 9
      ∧ relocContigAugend 4 0 (pieceCount 6 3)
          (fun i => i == 0 || i == 1 || i == 9 || i == 10) = 3
      ∧ relocContigAddend 4 8 (pieceCount 6 3)
          (fun i => i == 0 || i == 1 || i == 9 || i == 10) = 6
      ∧ (3 : Nat) + 6 = 9 := by
  refine ⟨?_, by decide, by decide, rfl⟩
  rw [gRunwayAdd_represents 6 3 4 0]
  decide

/-- **⚠ The `pieceLen = 1` corner IS degenerate** — stated so nobody witnesses there again.  With
payload width `pieceLen - 1 = 0` the payload decode is identically `0`, so §1 holds trivially and
says nothing, and `hL : 0 < pieceLen` does NOT exclude it.

Two improvements the repair makes possible: it is stated at the PROGRAM's `pieceLen = 1` rather
than at the repo's `gSep = 0`, so no re-parameterisation has to be run in the reader's head; and it
is quantified over `q` and `A`, making explicit that the degeneracy has nothing to do with where
the bands sit. -/
theorem pieceLen_one_is_degenerate (q A : Nat) (f : Nat → Bool) :
    relocContigAugend 1 q (pieceCount 1 1) f = 0
      ∧ relocContigAddend 1 A (pieceCount 1 1) f = 0 :=
  ⟨rfl, rfl⟩

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_accumulates
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_functionalCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kCleanAt_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kCleanAt_not_trivial
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kCleanAt_not_trivial_carry
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kCleanAt_not_trivial_addend_top
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_value_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_value_witness_pre
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_value_witness_two_pieces
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceLen_one_is_degenerate
