/-
  FormalRV.Shor.Program.GE2021QCLA — THE GE2021 PROGRAM WITH THE ADDER REPLACED.

  ## What this is

  Cain–Xu 2026 App. F costs their time-efficient RSA architecture by taking the Gidney–Ekerå 2019
  compilation and *substituting* a carry-lookahead adder for its ripple-carry adder, then treating
  the adder-level speedup as a proxy for the whole circuit (main.tex:751).  They do not perform the
  substitution on a circuit.

  This file performs it.

  The frozen GE2021 program adds through exactly one gadget — `GE2021Paper.gRunwayAdd`, which is
  `⌈bits/gSep⌉` disjoint `cuccaroAdder`s of width `pieceLen` at stride `2·pieceLen+1`.  Replacing
  the adder therefore means replacing one `GadgetDef`.  Because `GadgetEnv.find` returns the FIRST
  match, a shim of the same name and the same parameter list, prepended to the environment, shadows
  the original at every call site with no change to any caller and no change to the program term.

  **The sibling program is the SAME `Circ` term.**  `ge2021FullShorQCLA` is literally
  `GE2021Paper.ge2021FullShor`; only the environment it is instantiated against differs.  So no
  argument about "is this still the paper's circuit?" is needed — it is, by construction, and the
  delta is confined to what the adder gadget expands to.

  ## What the substitution actually costs (measured, at the repository's `fullEnvG` setting)

      bits = 6, gSep = 3, pieceLen = 4  ⇒  2 runway pieces, 12 runway-add calls

      quantity                  ripple (frozen)   QCLA (sibling)    delta
      Toffolis                              600              888    1.48×
      Clifford                            2 785            2 977    1.07×
      wires touched                         901              917      +16
      per runway-add Toffolis                16               40      2.5×
      adder share of Toffolis               32 %             54 %

  Two things to take from the table.

  **Space.**  Cuccaro needs ONE carry ancilla per piece, already inside the piece's own span; QCLA
  needs `2·pieceLen+1` fresh wires per piece (`Z` = pieceLen+1 carries, `X` = pieceLen
  propagate-tree nodes).  Summed over the pieces that is `pieceCount·(2·pieceLen+1)` — **exactly
  the width of the coset register itself**.  The substitution doubles the accumulator footprint,
  and it does so per runway PIECE, not once per adder.

  **The proxy.**  The whole-circuit Toffoli count rises 1.48×, not 2.5×, because at this setting the
  adder is only 32 % of the Toffolis before the swap — the lookups are the rest.  Cain–Xu price the
  whole circuit by the adder's speedup (main.tex:751); whether that is sound turns on the adder's
  share, which is a property of the compilation and is now a measurable quantity here rather than
  an assumption.  (At RSA-2048 parameters the repository already measures the split as ≈50/50 —
  `Audit/CainXu2026/ResourceCheck.cainxu_50_50_supported_by_full_schedule`.)

  That is a different quantity from the one App. F budgets.  App. F adds `n − 2log(n)` logical
  qubits for the adder, with `n` the key size (main.tex:774) — 2026 wires at RSA-2048.  The frozen
  GE2021 circuit does not add at the key size: it adds in `⌈bits/c_sep⌉` runway pieces of width
  `c_sep + c_pad`, and each piece carries its own tree.  Pricing that difference on the real
  program is what this file exists to make possible; the arithmetic at RSA-2048 parameters belongs
  in the audit ledger, not here.

  ## Status

  §3 is a DIFFERENTIAL test: the original adder gadget and its QCLA shim are run on the same
  states and required to agree with each other AND with `(x + y) mod 2^pieceLen`, per piece, with
  the QCLA ancilla zone returned to |0⟩.  Checking against the reference as well as against each
  other matters — two circuits that agree can still both be wrong.

  §4 pins the resource deltas as `#guard`s so they cannot drift silently.

  These are `#guard`s: compiled-code regression tests, not proofs.  Nothing here is claimed proved.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.Program.QCLA

namespace FormalRV.Shor.Program.GE2021QCLA

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open GExpr Circ

private def v (s : String) : GExpr := var s

/-! ## §1. The substitution — one `GadgetDef`. -/

/-- **The shim.**  Same name, same parameter list, same piece decomposition as
    `GE2021Paper.gRunwayAdd`; the body calls `QCLA.qclaRunwayAdd` instead of `cuccaroAdder`.

    `lg = ⌊log₂ pieceLen⌋` and `ancBase` are baked in as literals rather than threaded through the
    caller chain.  Both are genuine compile-time constants of a compilation — the piece width is
    fixed by `(c_sep, c_pad)` and the ancilla zone is a fixed region of the layout — so passing
    them as parameters would add plumbing to eight gadgets to express nothing new.  The cost of
    this choice is that the environment is specific to one `pieceLen`, which `#guard`s in §3 check
    rather than assume. -/
def qclaRunwayShim (lg ancBase : Nat) : GadgetDef :=
  { name   := "gRunwayAdd"
  , params := ["bits","gSep","pieceLen","q"]
  , doc    := "QCLA SUBSTITUTION: ⌈bits/gSep⌉ disjoint carry-lookahead adds of width pieceLen"
  , body   := Circ.call "qclaRunwayAdd"
                [ v "bits", v "gSep", v "pieceLen", lit lg, v "q", lit ancBase ] MapExpr.idM }

/-- The sibling environment: the shim shadows `gRunwayAdd`, the QCLA library supplies what it
    calls, and everything else is the frozen GE2021 environment, unmodified. -/
def qclaEnv (lg ancBase : Nat) : GadgetEnv :=
  qclaRunwayShim lg ancBase :: (QCLA.qclaGadgets ++ GE2021Paper.env)

/-! ## §2. The sibling program.

Not a re-derivation, not a re-transcription: the same term. -/

/-- **The QCLA-compiled GE2021 program.**  Definitionally `GE2021Paper.ge2021FullShor`. -/
def ge2021FullShorQCLA : Circ := GE2021Paper.ge2021FullShor

/-- `⌊log₂ pieceLen⌋` at the repository's `fullEnvG` setting (`pieceLen = 4`). -/
def fullLg : Nat := QCLA.lgOf 4

/-- The QCLA ancilla zone sits above the frozen program's entire footprint (901 wires at
    `fullEnvG`), so the substitution cannot collide with anything the paper's circuit uses.
    §4 checks the frozen bound really is 901, so this constant cannot go stale silently. -/
def fullAncBase : Nat := 901

/-- The sibling program, instantiated at `fullEnvG`. -/
def instQCLA : Circ :=
  Circ.instantiate (qclaEnv fullLg fullAncBase) arrs 60000 GE2021Paper.fullEnvG ge2021FullShorQCLA

/-! ## §3. DIFFERENTIAL VALIDATION of the substitution. -/

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-- Pieces in a runway addition. -/
def pieceCount (bits gSep : Nat) : Nat := (bits + gSep - 1) / gSep

/-- Stride between runway pieces. -/
def pieceStride (pieceLen : Nat) : Nat := 2 * pieceLen + 1

/-- The frozen `gRunwayAdd`, instantiated at `q = 0`. -/
def origRunwayAdd (bits gSep pieceLen : Nat) : Circ :=
  Circ.instantiate GE2021Paper.env arrs 400000 []
    (Circ.call "gRunwayAdd" [lit bits, lit gSep, lit pieceLen, lit 0] MapExpr.idM)

/-- The QCLA shim, instantiated at `q = 0` with the ancilla zone directly above the operand block. -/
def qclaRunwayAdd (bits gSep pieceLen : Nat) : Circ :=
  Circ.instantiate (qclaEnv (QCLA.lgOf pieceLen) (pieceCount bits gSep * pieceStride pieceLen))
    arrs 400000 [] (Circ.call "gRunwayAdd" [lit bits, lit gSep, lit pieceLen, lit 0] MapExpr.idM)

/-- Operand-block width of a runway addition. -/
def operandSpan (bits gSep pieceLen : Nat) : Nat := pieceCount bits gSep * pieceStride pieceLen

/-- Total width the QCLA sibling needs: the operand block plus an equal-sized ancilla zone. -/
def qclaSpan (bits gSep pieceLen : Nat) : Nat := 2 * operandSpan bits gSep pieceLen

/-! ### The CONTIGUOUS wire map

⚠ These three used to encode the INTERLEAVED layout (piece `p` based at `p·(2·pieceLen+1)`, carry at
the base, `x` at `+2i+1`, `y` at `+2i+2`).  `gRunwayAdd` has since been relocated onto GE2021's own
CONTIGUOUS register (`main.tex:541`, `anc/estimate_costs.py:164-166`), and this harness reads the
frozen adder LIVE out of `GE2021Paper.env` — so a stale map here does not fail loudly, it silently
probes wires the adder never touches.  It reported `0+0 → ripple=2/3/0`.

The map below is not a re-derivation: it is read off the relocated adder's own measured per-piece
supports, `piece0 = {0,1,2,3, 8,9,10,11,12}` and `piece1 = {4,5,6,7, 13,14,15,16,17}` at
`(bits,gSep,pieceLen) = (6,3,4)`.  Note `operandSpan` is UNCHANGED:
`pc·pieceLen + pc·(pieceLen+1) = pc·(2·pieceLen+1)`. -/

/-- Accumulator wire of piece `p`, bit `i` — the accumulator band is `[0, pc·pieceLen)`, one
contiguous block per piece.  This band IS GE2021's register (`reg_len`). -/
def accWire (pieceLen p i : Nat) : Nat := p * pieceLen + i

/-- Addend wire of piece `p`, bit `i` — the addend band sits directly above the accumulator band,
with one extra slot per piece for that piece's carry-in. -/
def addWire (pieceLen pc p i : Nat) : Nat := pc * pieceLen + p * (pieceLen + 1) + i

/-- Carry-in wire of piece `p` — the top slot of its addend block.  Per-piece, which is exactly
what confines carries and makes the pieces independent. -/
def carryWire (pieceLen pc p : Nat) : Nat := pc * pieceLen + p * (pieceLen + 1) + pieceLen

/-- Pack per-piece operand pairs into the CONTIGUOUS runway layout. -/
def packRunway (pieceLen : Nat) (ops : List (Nat × Nat)) : Nat :=
  let pc := ops.length
  (ops.zipIdx).foldl
    (fun acc (op, p) =>
      acc + (List.range pieceLen).foldl
        (fun a i => a + (if op.1.testBit i then 2 ^ (accWire pieceLen p i) else 0)
                      + (if op.2.testBit i then 2 ^ (addWire pieceLen pc p i) else 0)) 0)
    0

/-- Read piece `p`'s `(sum register, preserved register, carry wire)`. -/
def readPiece (out : List Bool) (pieceLen pc p : Nat) : Nat × Nat × Nat :=
  ( (List.range pieceLen).foldl
      (fun a i => a + if out.getD (accWire pieceLen p i) false then 2 ^ i else 0) 0
  , (List.range pieceLen).foldl
      (fun a i => a + if out.getD (addWire pieceLen pc p i) false then 2 ^ i else 0) 0
  , if out.getD (carryWire pieceLen pc p) false then 1 else 0 )

/-- Read the QCLA ancilla zone as one number — must be 0 on exit. -/
def readAnc (out : List Bool) (bits gSep pieceLen : Nat) : Nat :=
  let lo := operandSpan bits gSep pieceLen
  (List.range lo).foldl (fun a i => a + if out.getD (lo + i) false then 2 ^ i else 0) 0

/-- **The differential check.**  For one parameter setting and one list of per-piece operand pairs:
    run the frozen adder and the QCLA shim on the same state, and require

      1. the frozen adder agrees with `(x + y) mod 2^pieceLen` on every piece   (reference check)
      2. the QCLA shim agrees with it too                                       (reference check)
      3. the two agree with each other on the WHOLE operand block               (differential check)
      4. the QCLA ancilla zone comes back to |0⟩                                (cleanliness)

    (1) is not redundant with (3): without it, two circuits that are wrong the same way pass. -/
def runwayDiff (bits gSep pieceLen : Nat) (ops : List (Nat × Nat)) : Bool :=
  let dim  := qclaSpan bits gSep pieceLen
  let st   := packRunway pieceLen ops
  let oOut := Circ.runOn [] arrs dim st (origRunwayAdd bits gSep pieceLen)
  let qOut := Circ.runOn [] arrs dim st (qclaRunwayAdd bits gSep pieceLen)
  let pcs  := pieceCount bits gSep
  let perPiece := (List.range pcs).all fun p =>
    let (osum, okeep, oq) := readPiece oOut pieceLen pcs p
    let (qsum, qkeep, qq) := readPiece qOut pieceLen pcs p
    let (x, y) := ops.getD p (0, 0)
    rep s!"runway piece {p} (bits={bits} gSep={gSep} len={pieceLen}) {x}+{y}: ripple={osum}/{okeep}/{oq} qcla={qsum}/{qkeep}/{qq} want {(x+y) % 2^pieceLen}/{y}/0"
      (osum == (x + y) % 2 ^ pieceLen && okeep == y && oq == 0
        && qsum == (x + y) % 2 ^ pieceLen && qkeep == y && qq == 0)
  let blockAgrees := (List.range (operandSpan bits gSep pieceLen)).all fun i =>
    oOut.getD i false == qOut.getD i false
  let ancClean := readAnc qOut bits gSep pieceLen == 0
  perPiece && rep "runway operand blocks agree bit-for-bit" blockAgrees
            && rep "qcla ancilla zone clean" ancClean

/-- Every per-piece operand pair, at a two-piece setting of width `pieceLen`. -/
def runwayExhaustive (bits gSep pieceLen : Nat) : Bool :=
  (List.range (2 ^ pieceLen)).all fun x0 =>
    (List.range (2 ^ pieceLen)).all fun y0 =>
      runwayDiff bits gSep pieceLen ((List.range (pieceCount bits gSep)).map fun p =>
        ((x0 + p) % 2 ^ pieceLen, (y0 + 3 * p) % 2 ^ pieceLen))

-- ★★★ THE SUBSTITUTION IS SEMANTICS-PRESERVING — exhaustive over every operand pair at the
--     repository's own `fullEnvG` runway shape (bits = 6, gSep = 3, pieceLen = 4, 2 pieces),
--     and at a 3-piece and a non-power-of-two-width shape.
#guard runwayExhaustive 6 3 4
#guard runwayExhaustive 9 3 3
#guard runwayExhaustive 6 3 5

-- ★ The shim really is arity- and name-compatible: the frozen program's calls are still
--   well-formed against the sibling environment, so nothing silently failed to resolve.
#guard rep "sibling env resolves every call in the frozen program"
  (ge2021FullShorQCLA.callsWellFormed (qclaEnv fullLg fullAncBase))

-- ★ NON-VACUITY: the shim is genuinely a different circuit — it emits strictly more Toffolis than
--   the gadget it shadows.  Without this, an env that failed to shadow would pass everything above.
#guard
  rep s!"shim shadows: ripple={(Circ.cost [] arrs (origRunwayAdd 6 3 4)).toff} qcla={(Circ.cost [] arrs (qclaRunwayAdd 6 3 4)).toff}"
    ((Circ.cost [] arrs (origRunwayAdd 6 3 4)).toff
      < (Circ.cost [] arrs (qclaRunwayAdd 6 3 4)).toff)

/-! ## §4. The measured resource delta.

Pinned as `#guard`s so a future edit that changes the substitution's price cannot pass unnoticed. -/

-- ★ Toffolis in one runway addition, ripple vs QCLA, at `fullEnvG`'s shape.
#guard
  rep s!"per runway-add: ripple={(Circ.cost [] arrs (origRunwayAdd 6 3 4)).toff} qcla={(Circ.cost [] arrs (qclaRunwayAdd 6 3 4)).toff}"
    ((Circ.cost [] arrs (origRunwayAdd 6 3 4)).toff == 16
      && (Circ.cost [] arrs (qclaRunwayAdd 6 3 4)).toff == 40)

-- ★ The frozen program's footprint really is 901 wires, so `fullAncBase` is above it.
#guard
  rep s!"frozen footprint = {Circ.wireBound GE2021Paper.fullEnvG arrs GE2021Paper.ge2021FullShorInst}"
    (Circ.wireBound GE2021Paper.fullEnvG arrs GE2021Paper.ge2021FullShorInst == 901
      && fullAncBase == 901)

-- ★★★ THE WHOLE-PROGRAM DELTA.  Same term, same parameters, adder swapped.
--
--     Toffolis 600 → 888, Clifford 2785 → 2977, footprint 901 → 917 wires.
--
--     The Toffoli delta is exactly `12 · (40 − 16)`: the frozen program makes 12 runway-add calls,
--     and each costs 24 more.  That number is worth staring at.  The adder is 12·16 = 192 of the
--     600 Toffolis before the swap (32 %) and 12·40 = 480 of 888 after (54 %) — so at this
--     parameter setting MOST of the Toffoli budget was never in the adder at all.  Cain–Xu's
--     proxy (main.tex:751) prices the whole circuit by the adder's speedup; whether that is sound
--     turns on the adder's share, which is a property of the compilation, not of the adder.
--     Pinning the share here is what makes that testable at RSA-2048 parameters later.
#guard
  let cOld := Circ.cost GE2021Paper.fullEnvG arrs GE2021Paper.ge2021FullShorInst
  let cNew := Circ.cost GE2021Paper.fullEnvG arrs instQCLA
  let wOld := Circ.wireBound GE2021Paper.fullEnvG arrs GE2021Paper.ge2021FullShorInst
  let wNew := Circ.wireBound GE2021Paper.fullEnvG arrs instQCLA
  rep s!"whole program: toff {cOld.toff} → {cNew.toff}, cliff {cOld.cliff} → {cNew.cliff}, wires {wOld} → {wNew} (+{wNew - wOld})"
    (cOld.toff == 600 && cNew.toff == 888
      && cOld.cliff == 2785 && cNew.cliff == 2977
      && wOld == 901 && wNew == 917
      -- the delta is 12 runway-add calls at 24 extra Toffolis each
      && cNew.toff - cOld.toff == 12 * (40 - 16))

-- ★★ ALLOCATED vs TOUCHED ancilla.  The substitution CLAIMS `pieceCount·(2·pieceLen+1) = 18`
--    wires; it TOUCHES 16 of them.  The gap is the propagate-tree nodes this construction
--    allocates but never reads — the same pruning Draper performs and we do not (see `QCLA.lean`'s
--    header: our Toffoli counts run 0.2–0.35 % above his for the same reason).  Recording both
--    numbers keeps a later "we need n − 2log n ancillas" claim honest about which one it means.
#guard
  let wOld := Circ.wireBound GE2021Paper.fullEnvG arrs GE2021Paper.ge2021FullShorInst
  let wNew := Circ.wireBound GE2021Paper.fullEnvG arrs instQCLA
  rep s!"ancilla allocated={pieceCount 6 3 * pieceStride 4} touched={wNew - wOld}"
    (pieceCount 6 3 * pieceStride 4 == 18 && wNew - wOld == 16)

-- ★ Both programs instantiate fully — no un-inlined call survives on either side.
#guard
  rep "both sides fully inlined"
    (!GE2021Paper.ge2021FullShorInst.hasCall && !instQCLA.hasCall)

end FormalRV.Shor.Program.GE2021QCLA
