/-
  FormalRV.Shor.Program.GE2021IdealQFT
  ══════════════════════════════════════════════════════════════════════════════
  SYNTAX tier.  ★★★★★ **THE IDEAL-QFT SIBLING OF THE FROZEN GE2021 PROGRAM.**

  **This module contains a PROGRAM AND NOTHING ELSE.**  No theorem, no `Prop`, no obligation, no
  semantic claim.  Its correctness is stated and proved in a SEPARATE module
  (`ProgramAdapters/GE2021/IdealQFT/`), per the owner directive that the proof be completely
  separate from the program.  The `#guard`s below are compiled-code regression tests, not proofs:
  `#guard` uses Lean's untrusted evaluator, creates no declaration, and is invisible to
  `#verify_clean`.

  ## Why this program exists

  GE2021 (`Library/1905.09749/source/main.tex`) COSTS one circuit and ANALYSES another:

  * `main.tex:533` — *"when we analyze the success probabilities of Shor's algorithms, and the
    various derivatives, we **assume the use of an ideal QFT** even though the implemented QFT is
    technically an approximation."*
  * `main.tex:530` — the implemented QFT **recycles** control qubits: only the window currently
    being processed needs to be live.
  * `main.tex:78`/`:212` — the reported space, **3n + 0.002 n lg n** logical qubits, therefore
    EXCLUDES the exponent register (`:604-608` is the breakdown; the exponent gets only `O(lg n)`).
  * `main.tex:482` — that register is **n_e = 3m = 1.5n + O(1)** qubits.

  ⚠ VERIFIED FIRST-HAND against `Library/1905.09749/source/main.tex`, not inherited: `:533` is
  verbatim and is the ONLY occurrence of "ideal QFT"; `:530` is the recycling sentence; `:531` is the
  synthesis sentence and the ONLY line carrying "precision", so the paper states no value for the
  synthesised rotations' error while asserting "the cost of implementing the QFT is negligible"; and
  `:603` is `3n + O(lg n)`, NOT the `0.002 n lg n` figure — that string occurs only at `:78`/`:212`.

  An ideal (coherent) QFT cannot act on qubits that have already been measured and reused.  So the
  costed circuit and the analysed circuit are DIFFERENT OBJECTS.  `GE2021Paper.ge2021FullShor` is
  the costed one (semi-classical, recycled).  This module is the analysed one.

  ⚠ `GE2021Paper.ge2021FullShor` is NOT modified, NOT deleted, and NOT deprecated.  It remains the
  paper-faithful RESOURCE object.  This is a sibling, so that the resource delta between the two is
  a comparison of two programs in one repo rather than a program against a prose ledger.

  ## ★★★★★ THE DIFF IS ONE CONSTRUCTOR

  GateLang defines the two controls as the SAME gate under different control disciplines
  (`GateLang.lean:204,206`):

      def Circ.cphase  (a b k) : Circ := .ctrl a (.Rz b k)   -- control = a LIVE QUBIT
      def Circ.cphaseC (c b k) : Circ := .cif  c (.Rz b k)   -- control = a MEASURED RECORD SLOT

  That is exactly the Griffiths–Niu semi-classical/coherent correspondence.  The shipped read
  (`GE2021Paper.lean:506-516`, gadget `gExpWindowRead`) and `gIdealIQFTRead` below differ ONLY by:

    1. `cphaseC (recBase + t)`  →  `cphase (expWire + t)`     — the QFT change proper;
    2. target `expWire + i`     →  `expWire + (m·wExp + i)`   — the register is no longer recycled,
                                                                 so group `m` lives at its own slot;
    3. the trailing `mzRecord` is DROPPED                      — nothing is measured mid-circuit.

  **The loop bounds and the angle index are BYTE-IDENTICAL to the shipped ladder.**

  ⚠ A docstring at `ProgramAdapters/GE2021/ExpArm/Bodies.lean:53-57` alleges the shipped angle index
  is `((m·wExp + i) − t) + 1`, "the gap PLUS ONE ... a factor-2 phase error".  That allegation is
  FALSE of the code beneath it: `GE2021Paper.lean:513` computes
  `sub (add (mul m wExp) i) t` = the gap, with no `+1`.  Measured in
  `.recycle_design/validate_idealqft_swap.py`: the gap convention reproduces the closed-form IQFT
  exactly (0.000e+00 off-target mass at every eigenstate, widths 2–5), while a gap+1 ladder loses
  ~30% of the outcome mass.  **Do not "repair" the shipped ladder.**  The angle is carried across
  unchanged here for that reason.

  ## The second change: the exponent register stops being recycled

  `gMultiplicationRwLoaded` already takes an exponent-window index `eWin`, and
  `gModExpRwLoaded` pins it to `0` — because with recycling there is only ever ONE live group, at
  `expWire` (`GE2021Paper.lean:531-532` says so).  `copyWindowTo` (`GidneyPrograms.lean:67-71`)
  reads the address qubits as `CX (eBase + eWin·wExp + i)`, so passing `m` instead of `0` is
  precisely what makes group `m` live at its own wires.  That is the whole of stage (4)'s change.

  ## Structure, against the frozen program

  | stage | `ge2021FullShor` | `ge2021IdealQFTFullShor` |
  |---|---|---|
  | 1 | `cosetPrepFromZero` ×2 | **identical** |
  | 2 | *(none — groups introduced inside the modexp)* | ★ `hadamards expWire (numMults·wExp)` |
  | 3 | `Circ.X ctrl` | **identical** |
  | 4 | `gModExpRwLoaded` (prep ⨾ multiply ⨾ read, `eWin := 0`) | ★ `gModExpIdealLoaded` (multiply only, `eWin := m`) |
  | 5 | *(the read is interleaved in stage 4)* | ★ `gIdealIQFT` — the coherent ladder, once, at the end |
  | 6 | *(exponent already measured per window)* | ★ `gExpAllMeasure` |
  | 7 | `forRange … Circ.mz …` (accumulator) | **identical** |

  Stages 2/5/6 are the ideal QFT; stage 4 differs by one argument.  Everything else is transcribed
  unchanged, which is what makes this "the same algorithm with a different QFT" rather than a new
  circuit.

  ## Resource consequence (the point of the exercise)

  Live exponent qubits go from `wExp` (recycled) to `numMults · wExp = n_e` (coherent), a delta of
  `n_e − wExp`.

  At the paper's n = 2048 row (`main.tex:1155`: risk 31%, `g_exp = g_mul = 5`, `g_sep = 1024`) with
  the exponent-length formula `n_e = 3(n/2 − 1) − 40` (`main.tex:1153`, the table's `\multirow`),
  that is `n_e = 3029` and `g_exp = 5`, hence a delta of **+3024 logical qubits** — the register the
  `3n` figure at `main.tex:78`/`:603` excludes.

  ⚠ HONESTY ON THE CITATION: `3029` is COMPUTED from the paper's own formula, not printed anywhere —
  the string "3029" does not occur in `main.tex`.  The formula and the row are quoted; the
  arithmetic (`3·1023 − 40`) is ours.

  ⚠ AND ON THE STATUS: the delta above is measured at the TOY environment by `#eval`/`#guard`
  (exponent band `2 → 6` wires, total `82 → 86`), which is Lean's untrusted evaluator.  **There is
  no parametric resource THEOREM about this program yet.**  Do not quote the n = 2048 figure as
  machine-checked.
-/
import FormalRV.Shor.Program.GE2021Paper

namespace FormalRV.Shor.Program.GE2021IdealQFT

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open GExpr Circ

set_option autoImplicit false

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
private def n0 : GExpr := lit 0

/-- `#guard` reporter, same shape as `GE2021Paper`'s (which is `private` there). -/
private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The ideal-QFT gadgets

Four gadgets.  Three of them replace the recycled exponent arm; the fourth is the modexp with the
exponent-window index unpinned.  Nothing else in the gadget library is touched. -/

def ge2021IdealQFTGadgets : GadgetEnv :=
    -- ★★★★★ ONE GROUP'S COHERENT LADDER — the `cphaseC → cphase` swap.
    --
    -- Transcribed from `GE2021Paper.lean:497-505` (`gExpWindowRead`) with exactly the three
    -- differences listed in this module's header.  The `t` lower bound
    -- `(m·wExp / nA)·nA` is the 2026-07-31 cross-block repair, carried over verbatim: GE2021's
    -- control register is TWO registers (e1 of `nA` bits, e2 of `nB`), and the paper-faithful read
    -- is `IQFT_a ⊗ IQFT_b`, so a ladder must never reach into the other block.  Exact provided
    -- `nA % wExp = 0` and `nB ≤ nA`, both of which hold at the GE2021 schedule.
    --
    -- ⚠ The ANGLE INDEX `(m·wExp + i) − t` is unchanged from the shipped ladder and is CORRECT;
    -- see the header on the false `+1` allegation.
  [ { name := "gIdealIQFTRead", params := ["wExp","expWire","m","nA"]
    , doc := "one exponent group's COHERENT inverse-QFT ladder (quantum-controlled) and closing H"
    , body := forRange "i" n0 (v "wExp")
                ( forRange "t" (mul (div (mul (v "m") (v "wExp")) (v "nA")) (v "nA"))
                      (add (mul (v "m") (v "wExp")) (v "i"))
                    (Circ.cphase (add (v "expWire") (v "t"))
                                 (add (v "expWire") (add (mul (v "m") (v "wExp")) (v "i")))
                                 (sub (add (mul (v "m") (v "wExp")) (v "i")) (v "t")))
                  ⨾ Circ.H (add (v "expWire") (add (mul (v "m") (v "wExp")) (v "i"))) ) }

    -- The whole coherent inverse QFT: every group's ladder, in order, ONCE, after every multiply.
    --
    -- Why it may sit after the entire modexp: each ladder is DIAGONAL in the exponent register's
    -- computational basis, and the multiplications are controlled BY that register, hence also
    -- diagonal on it -- so ladders and multiplies commute.  The closing `H`s do not commute with
    -- the multiplies, which is exactly why they must all come after them.  (In the semi-classical
    -- program the same H sits inside the window, because that window's qubit is about to be
    -- measured and reused.)
  , { name := "gIdealIQFT", params := ["wExp","expWire","numMults","nA"]
    , doc := "★ the IDEAL (coherent) inverse QFT over the full n_e exponent register"
    , body := forRange "m" n0 (v "numMults")
                (gc "gIdealIQFTRead" [ v "wExp", v "expWire", v "m", v "nA" ]) }

    -- The exponent readout, once, at the end.  In the recycled program this is spread across the
    -- windows (`gExpWindowMeasure`) because the qubits must be freed; here nothing is freed, so the
    -- whole register is read together.
  , { name := "gExpAllMeasure", params := ["wExp","expWire","recBase","numMults"]
    , doc := "measure and record the whole exponent register, after the coherent QFT"
    , body := forRange "g" n0 (mul (v "numMults") (v "wExp"))
                (Circ.mzRecord (add (v "expWire") (v "g"))
                               (add (v "recBase") (v "g"))) }

    -- ★ The modexp with the exponent-window index UNPINNED.
    --
    -- Identical to `gModExpRwLoaded` (`GE2021Paper.lean:527-542`) except: the per-window
    -- `gExpWindowPrep` / `gExpWindowRead` calls are gone (the QFT is no longer interleaved), and
    -- `eWin` is `m` rather than `0`, so window `m` addresses `expWire + m·wExp + i` instead of the
    -- single recycled slot `expWire + i`.  The parameter list is kept identical to
    -- `gModExpRwLoaded`'s so the two are diffable side by side.
  , { name := "gModExpIdealLoaded"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone"
                ,"expWire","recBase","numMults","numWin","numWinMul","tSize","ctrl","cb","nA"]
    , doc := "★ GE2021's modular exponentiation against a NON-RECYCLED exponent register"
      -- ⚠ 2026-08-13: `numWinMul` threaded through with `numWin` — see the parameter-split note on
      -- `gMultiplyAddRwLoaded` (`GE2021Paper.lean:385`).  The parameter list is still IDENTICAL to
      -- `gModExpRwLoaded`'s, which is the property that keeps the two diffable side by side.
    , body := forRange "m" n0 (v "numMults")
                (gc "gMultiplicationRwLoaded"
                  [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase"
                  , v "wBase", v "addrZone", v "expWire", v "m", v "m", v "numWin"
                  , v "numWinMul", v "tSize", v "ctrl", v "cb" ]) }
  ]

/-- The gadget environment for the ideal-QFT program.

`GadgetEnv.find` is `List.find?` (`GateLang.lean:408-409`), so the FIRST match wins.  The four new
gadget names do not occur in `GE2021Paper.env`, and `ge2021FullShor` never calls them, so prepending
cannot change the meaning of the frozen program. -/
def idealEnv : GadgetEnv :=
  ge2021IdealQFTGadgets ++ FormalRV.Shor.Program.GE2021Paper.env

/-! ## §2. ★★★★★ THE PROGRAM -/

/-- **★★★★★ GE2021's algorithm with the IDEAL (coherent) QFT.**

Stage for stage this is `GE2021Paper.ge2021FullShor`; see the table in the module header for the
diff.  Stages (1), (3) and (7) are transcribed unchanged from the frozen program. -/
def ge2021IdealQFTFullShor : Circ :=
  -- (1) the coset/runway input, as a circuit from |0…0⟩ — IDENTICAL to `ge2021FullShor`.
  -- main.tex:1007-1009: two registers, storing zero and one, in the coset representation with
  -- oblivious carry runways.
    gc "cosetPrepFromZero"
      [ v "bits", v "cm", v "N", v "Ninv", lit 1, v "pBase", v "accBase", v "addBase" ]
  ⨾ gc "cosetPrepFromZero"
      [ v "bits", v "cm", v "N", v "Ninv", n0, v "wBase", v "accBase", v "addBase" ]
  -- (2) ★ THE IDEAL QFT, PART ONE — the WHOLE exponent register into uniform superposition, up
  --     front.  The recycled program has no such stage: it introduces `wExp` qubits at a time
  --     inside the modexp (`gExpWindowPrep`) because it is about to measure and reuse them.
  --     `hadamards` is the pre-existing library gadget (`GidneyPrograms.lean:73-75`).
  ⨾ gc "hadamards" [ v "expWire", mul (v "numMults") (v "wExp") ]
  -- (3) hold the lookup control at |1⟩ — IDENTICAL to `ge2021FullShor`.
  ⨾ Circ.X (v "ctrl")
  -- (4) the windowed carry-runway modular exponentiation, addressed from the LIVE exponent
  --     register (`eWin := m`, not `0`).  Same arithmetic, same windows, same table slices.
  ⨾ gc "gModExpIdealLoaded"
      [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
      , v "tSize", v "ctrl", v "cb", v "nA" ]
  -- (5) ★ THE IDEAL QFT, PART TWO — the coherent inverse QFT, once, over the full register.
  ⨾ gc "gIdealIQFT" [ v "wExp", v "expWire", v "numMults", v "nA" ]
  -- (6) ★ read the exponent register.  In the recycled program this happened per window.
  ⨾ gc "gExpAllMeasure" [ v "wExp", v "expWire", v "recBase", v "numMults" ]
  -- (7) measure the accumulation register — IDENTICAL to `ge2021FullShor`'s stage (5).
  -- main.tex:1019-1021: "it is more efficient to simply measure the entire register and perform
  -- the decoding classically".  Each multiplication swaps the registers, so the product is in `p`
  -- when `numMults` is even and in `w` when it is odd.
  ⨾ forRange "i" n0
      (mul (div (sub (add (v "bits") (v "gSep")) (lit 1)) (v "gSep"))
           (add (mul (lit 2) (v "pieceLen")) (lit 1)))
      (Circ.mz (add (add (v "pBase")
                         (mul (mod (v "numMults") (lit 2)) (sub (v "wBase") (v "pBase"))))
                    (v "i")))

/-! ## §3. The instantiation

⚠ The variable environment is `GE2021Paper.fullEnvG` **verbatim** — the same toy parameters the
frozen program is instantiated at.  That is deliberate: a wire-count comparison between the two
programs is only meaningful if both are read at the same environment.

At `fullEnvG`: `wExp = 2`, `numMults = 3`, so `n_e = 6 = nExp`, and the exponent register spans
`expWire = 400 … 405` where the recycled program uses only `400, 401`.  `nA = 4` splits the two
Ekerå–Håstad registers (e1 = bits 0–3, e2 = bits 4–5), so groups `m = 0,1` lie in block A and
`m = 2` in block B — the cross-block ladder boundary is genuinely exercised, not degenerate. -/
def idealEnvG : VarEnv := FormalRV.Shor.Program.GE2021Paper.fullEnvG

def ge2021IdealQFTFullShorInst : Circ :=
  Circ.instantiate idealEnv arrs 60000 idealEnvG ge2021IdealQFTFullShor

/-! ## §4. Regression guards

⚠ `#guard` is a compiled-code regression test, NOT a proof: it runs Lean's untrusted evaluator,
creates no declaration, and is invisible to `#verify_clean`.  Real statements about this program
live in `ProgramAdapters/GE2021/IdealQFT/`.  These guards exist to catch a program that silently
degenerates to `skip`, which is the failure mode this repo has shipped before. -/

-- The calls resolve, with the right arities, so `instantiate` takes its real branch.
#guard rep "the ideal-QFT program's calls are well-formed"
  (ge2021IdealQFTFullShor.callsWellFormed idealEnv)

-- Every name the program reads is bound by `idealEnvG`.
#guard rep "the ideal-QFT program is well-scoped"
  (ge2021IdealQFTFullShor.wellScoped
    ["w","wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","qStart",
     "numMults","numWin","numWinMul","tSize","cb","ctrl","cm","N","Ninv","kOff","regBase","accBase",
     "addBase","expWire","recBase","nExp","regWidth","nA"] ["T"])

-- ⚠ NON-DEGENERACY.  The program must EMIT.  An empty wire set is the signature of a gadget whose
-- body collapsed to `skip` — the "elaborate identity" defect class this repo has shipped twice.
#guard rep "the ideal-QFT program EMITS gates (not an identity)"
  (!(Circ.wires idealEnvG arrs ge2021IdealQFTFullShorInst).isEmpty)

-- ★★★★★ THE RESOURCE CLAIM, as a regression test.  The coherent program must touch STRICTLY MORE
-- exponent wires than the recycled one: `numMults·wExp = 6` against `wExp = 2`.  If this ever
-- reports equality the `eWin := m` change has been lost and the register is recycled again.
#guard rep "the coherent exponent register is WIDER than the recycled one"
  (let ws := Circ.wires idealEnvG arrs ge2021IdealQFTFullShorInst
   let expLive := ws.filter (fun q => 400 ≤ q && q < 406)
   let wsOld := Circ.wires FormalRV.Shor.Program.GE2021Paper.fullEnvG arrs
                  FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst
   let expLiveOld := wsOld.filter (fun q => 400 ≤ q && q < 406)
   expLiveOld.eraseDups.length < expLive.eraseDups.length)

-- The frozen program is untouched by this module: prepending the new gadgets cannot change it,
-- because it calls none of them.
#guard rep "prepending the ideal gadgets does not disturb the frozen program"
  (FormalRV.Shor.Program.GE2021Paper.ge2021FullShor.callsWellFormed idealEnv)

end FormalRV.Shor.Program.GE2021IdealQFT
