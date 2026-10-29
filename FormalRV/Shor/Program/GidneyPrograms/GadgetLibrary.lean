import FormalRV.QParam.GateLang

/-!
# The GE2021 and Gidney 2025 gadget library

The test harness (`chk`, `chk!`, `inst`) and construction shorthands; the measured AND-uncompute
release cell `measANDNRelease`, an X-basis measurement with a conditional phase fixup, with its
negative controls `zBasisReleaseControl` and `measNoFixupRelease`; and the gadget library
`gidneyGadgets`, which builds the formerly opaque operations from `X`, `CX`, `CCX`, `H`, `Rz`,
measurement and classical feedback. The GE2021 order-finding design note and the acceptance
criterion for a top-level program follow it.
-/

namespace FormalRV.Shor.Program.GidneyPrograms

open FormalRV.Shor.Program.GateLang
open GExpr Circ

/-! ## §1. Harness + shorthands -/

def chk (name : String) (ok : Bool) : String :=
  (if ok then "  PASS  " else "  ****FAIL****  ") ++ name

/-- BUILD-FAILING form of `chk`, for use with `#guard` (`#eval chk …` prints "FAIL" but still
    builds green, so a broken check would never be noticed).  On failure this prints `chk`'s
    report and then returns `false`, which makes `#guard` a build error carrying that report. -/
def chk! (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace chk name ok; false

def fuel : Nat := 400

/-- Instantiate a parametric program at a concrete environment. -/
def inst (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (c : Circ) : Circ :=
  Circ.instantiate genv aenv fuel env c

def v (s : String) : GExpr := var s
def n0 : GExpr := lit 0
def n1 : GExpr := lit 1
def n2 : GExpr := lit 2
def n3 : GExpr := lit 3
/-- A gadget call AT THE IDENTITY PLACEMENT (construction-only; never a pattern). -/
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
/-- `bit b of c` — the language's parameter predicate (unfolds to `Nat.testBit`). -/
def bitOf (c b : GExpr) : GPred := GPred.testBit c b
/-- `e ≠ 0` — the generic compile-time branch. -/
private def nz (e : GExpr) : GPred := GPred.nonzero e

/-! ## §2. The gadget library

Wire conventions follow the repo: the Gidney adder at base 0 has read `3i`, target `3i+1`,
carry `3i+2`.  `cb` is the base index of the CLASSICAL bit register a gadget may use. -/

/-! ### §2.0 The measured and-uncompute release cell

Gidney's measured uncomputation is an **X-BASIS** measurement followed by a **CONDITIONAL PHASE
FIXUP** — never a computational-basis measure-and-reset.  Both papers say so in the repo's own
`Library/`:

  * `Library/1905.07682/source/main.tex:200` (Gidney 2019, *Windowed quantum arithmetic* — the
    paper GE2021 `main.tex:595` cites for the technique):
      "To uncompute a table lookup using measurement based uncomputation, start by measuring all
       of the output qubits in the **X basis**.  This will produce random measurement results and
       negate the phase of random computational basis states in the address register."
  * `Library/2505.15917/source/main.tex:1290` (Gidney 2025):
      "For each qubit in the quint, these methods measure the qubit in the **X basis** then either
       clear the qubit to |0⟩ or deallocate it."
    and `:1368`, on this very adder:
      "After the sum is computed, either of the inputs can be uncomputed using measurement based
       uncomputation as shown on the right hand side of fig:adder-circuit."
    — whose Quirk listing shows `H` columns immediately before `Measure` columns, then
    outcome-conditioned corrections.
  * `Library/1905.09749/source/main.tex:597` (GE2021) names the technique and its cost but gives
    no circuit: "it starts by measuring away n logical qubits of the lookup output register".

PROVENANCE CAVEAT, stated not hidden: Gidney 2018 *Halving the cost of quantum addition*
(arXiv:1709.06648) is CITED at `Library/1905.09749/source/refs.bib:266-271` but its source is NOT
in `Library/`, so nothing here is quoted from it.

WHY THE FIXUP IS `X t ⨾ CZ r t ⨾ X t` AND NOT A BARE `CZ r t`.  At each carry's fire time —
AFTER `forward ⨾ finalCxCascade`, where `target_j = a_j ⊕ b_j` — the measured carry holds
`read ∧ ¬target`, NOT `read ∧ target` (at `a=1, b=0, c=0`, for example, the fire value is `0`
while `read ⊕ target = 1`).  So the residual phase to cancel is `(-1)^(r ∧ ¬t)`, implemented
Clifford-ly — no `Z` gate — as `X t ; CZ r t ; X t`.
So the PLAIN `measANDUncompute` (`Shor/MeasuredANDUncompute.lean`) is the wrong cell here.

THIS CELL IS THE MEASURED ANDN-UNCOMPUTE, WRITTEN IN `GateLang`:

    H c ; meas c (X t ; CZ r t ; X t ; X c) cskip

and the property the corrected adder rests on is: on `Σ αᵢ |gᵢ⟩` with `gᵢ c = gᵢ r ∧ ¬(gᵢ t)` on
the support, the channel returns the PURE density of `Σ αᵢ |gᵢ with c cleared⟩`: coefficients
intact, ancilla released as |0⟩, ZERO Toffoli.  It needs only `r,t,c < dim`, `r ≠ t`, `r ≠ c`,
`t ≠ c`, and the ANDN constraint held INDEPENDENTLY by each branch — in particular NO
branch-agreement on the measured carry, which the superseded `Circ.mz` cell cannot deliver.

SPELL THE CORRECTION AS `Circ.CZ`, NOT AS `H t ⨾ CX r t ⨾ H t`.  Two independent reasons:

 (A) THE BIT-VALUE RAIL.  `Circ.runAt`/`Circ.applyNat` map `.H` to the IDENTITY
     (`GateLang.lean:949`, `:260`).  With the `H ; CX ; H` spelling the fixup would evaluate on the
     value rail as a BARE `CX r t` under the `cif`, silently XOR-ing read into target whenever the
     carry fires — breaking every `applyNat` weld.  With `Circ.CZ = ctrl r (Rz t 0)`, `runAt` gives `ctrl → Rz → identity`, so
     `X t ⨾ CZ r t ⨾ X t` is EXACTLY the identity on bit values and the whole release has
     bit-for-bit the same value semantics as the `Circ.mz` it replaces.  Every value-level guard
     survives unchanged — which is also why no value test could ever have caught the old defect.
 (B) THE REASON THE CORRECTED QROM READER USED `H ; CX ; H` IS GONE.  `:261-267` below warns that
     `Circ.CZ` lowers to a five-gate `controlled_Rz` at `λ = -π`, leaving
     `controlled_Rz(-π) ≡ BaseUCom.CZ` to prove.  `QParamSpec/Basis/CZBasis.lean` has it:
     `toBaseCom_cz` is what `Circ.CZ` lowers to, and `f_to_vec_cz` shows that term acts as `CZ`
     on basis states at distinct in-range wires.

THE PARENTHESES ARE LOAD-BEARING.  `⨾` is `infixr:25` (`FormalRV/QParam/GateLang/CircAndGadgets.lean`), so the `cif` body
must be written `(P) ⨾ X c` — i.e. `seq P (X c)`, with `X c` LAST at the TOP `seq`.  That is
exactly `Semantics/Measured/CircMzFragment.mxRzCell q P` (`:154`), which is the ONLY shape
`isMxRz` (`:160`) recognises, and it is byte-identical to
`GE2021/Unlookup/MeasuredRelease.measStep` (`:135`).  Writing it right-nested instead would make
every `c_equiv` proof about the adapter's shape a proof about a LOOKALIKE — the mistake recorded
at `:268-274` below. -/

/-- **Gidney's measured AND-uncompute of a carry `c` whose fire value is `r ∧ ¬t`.**

    X-basis measure (`H` then `measure`), then on outcome 1 the Clifford phase fixup
    `X t ⨾ CZ r t ⨾ X t` and the reset `X c`.  This is
    measured ANDN-uncompute written in `GateLang`; the association is
    `CircMzFragment.mxRzCell`'s (`X c` LAST, at the top `seq`), which is what `isMxRz` recognises
    and what `Unlookup/MeasuredRelease.measStep` builds.  All Clifford: no `T`, no Toffoli, no `Z`
    — so no resource claim moves. -/
-- `s` is the CLASSICAL RECORD SLOT the outcome is written to, and it is a real slot now: the
-- lowering honours `Circ.measure`'s second index, so the release no longer has to alias the record
-- to the ancilla it is about to reset.  `s` must start at 0 and be written once (`checkFile`).
def measANDNRelease (r t c s : GExpr) : Circ :=
  H c ⨾ measure c s ⨾ cif s ((X t ⨾ Circ.CZ r t ⨾ X t) ⨾ X c)

/-- NEGATIVE CONTROL 1 — the SUPERSEDED release: a COMPUTATIONAL-BASIS measure-and-reset with no
    `H` and no fixup at all.  `Circ.mz c` unfolds to `measure c c ⨾ cif c (X c)`
    (`FormalRV/QParam/GateLang/CircAndGadgets.lean`).  Kept as a named object so the regression pin below can say WHICH
    change it detects; it is called by nothing. -/
def zBasisReleaseControl (c : GExpr) : Circ := Circ.mz c

/-- NEGATIVE CONTROL 2 — X-basis measure and reset with the PHASE FIXUP DELETED (`P := skip`).
    This isolates the FIXUP from the BASIS change: it differs from `measANDNRelease` in the fixup
    ALONE, so a pin that separates them is attributable to the fixup and not to the `H`. -/
def measNoFixupRelease (c : GExpr) : Circ :=
  H c ⨾ measure c c ⨾ cif c (skip ⨾ X c)

def gidneyGadgets : GadgetEnv :=
  [ -- ═══ plumbing ═══
    { name := "cxCascade", params := ["n","cStride","cBase","tStride","tBase"]
    , doc := "CX from a source register to a target register, arbitrary strides"
    , body := forRange "i" n0 (v "n")
                (CX (add (v "cBase") (mul (v "cStride") (v "i")))
                    (add (v "tBase") (mul (v "tStride") (v "i")))) }

  , { name := "copyWindowTo", params := ["w","yBase","j","addrBase"]
    , doc := "copy exponent window j into the lookup address register"
    , body := forRange "i" n0 (v "w")
                (CX (add (add (v "yBase") (mul (v "j") (v "w"))) (v "i"))
                    (add (v "addrBase") (v "i"))) }

  , { name := "hadamards", params := ["base","n"]
    , doc := "npar_H — was a `prim`, is a loop of H"
    , body := forRange "i" n0 (v "n") (H (add (v "base") (v "i"))) }

  , { name := "measureAll", params := ["base","n","cb"]
    , doc := "measure_phase — was a `prim`, is a loop of `measure`"
    , body := forRange "i" n0 (v "n")
                (measure (add (v "base") (v "i")) (add (v "base") (v "i"))) }

    -- ═══ Gidney logical-AND ripple adder ═══
  , { name := "gidneyFirst", params := []
    , body := (CCX (lit 0) (lit 1) (lit 2) ⨾ CX (lit 2) (lit 3)) ⨾ CX (lit 2) (lit 4) }

  , { name := "gidneyInterior", params := ["i"]
    , body := ((CCX (mul n3 (v "i")) (add (mul n3 (v "i")) n1) (add (mul n3 (v "i")) n2)
                ⨾ CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2))
                ⨾ CX (add (mul n3 (v "i")) n2) (mul n3 (add (v "i") n1)))
                ⨾ CX (add (mul n3 (v "i")) n2) (add (mul n3 (add (v "i") n1)) n1) }

    -- Truncation guard.  `3·(i-1)+2` is `Nat` subtraction, so at `i = 0` it truncates to `2`, the
    -- same wire as `3·i+2`, and this gadget is called at `i = 0` (by `gidneyForward` at `n = 1`);
    -- unguarded, it would emit `CX(2, 2)`, a CNOT whose control is its target.  At `i = 0` there is
    -- no incoming carry to XOR in (`c₀ = 0`), so the `n = 1` forward sweep is the bare
    -- `CCX(0,1,2)`.  For every `i ≥ 1` the guard selects the `CX`.
  , { name := "gidneyLast", params := ["i"]
    , body := CCX (mul n3 (v "i")) (add (mul n3 (v "i")) n1) (add (mul n3 (v "i")) n2)
                ⨾ ite (nz (v "i"))
                    (CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)) skip }

  , { name := "gidneyForwardProp", params := ["m"]
    , body := forRange "i" n0 (v "m")
                (ite (nz (v "i")) (gc "gidneyInterior" [v "i"]) (gc "gidneyFirst" [])) }

  , { name := "gidneyForward", params := ["n"]
    , doc := "forward carry sweep of an n-bit Gidney adder (n Toffoli)"
    , body := gc "gidneyForwardProp" [sub (v "n") n1] ⨾ gc "gidneyLast" [sub (v "n") n1] }

  , { name := "finalCxCascade", params := ["n"]
    , body := forRange "i" n0 (v "n") (CX (mul n3 (v "i")) (add (mul n3 (v "i")) n1)) }

    -- The measured carry release.
    --
    -- Gidney's adder releases each AND ancilla by an X-basis measurement plus a conditional phase
    -- fixup.  `Circ.mz q = measure q q ⨾ cif q (X q)` (`GateLang.lean`) is a computational-basis
    -- measure-and-reset, with no `H`, no `CZ` and no phase fixup, and it is a different channel: a
    -- `Com.meas` sends |f₁⟩⟨f₂| to 0 when the branches disagree on the measured wire, and two
    -- branches can both satisfy the carry constraint `c = r ∧ ¬t` while disagreeing on the carry.
    -- A Z-basis release computes `a+b` correctly on every computational-basis input and is wrong
    -- on superpositions.
    --
    -- The release is `measANDNRelease read target carry` (§2.0), Gidney's X-basis measured
    -- AND-uncompute with the negated-input Clifford fixup `X t ; CZ r t ; X t`.  See §2.0 for the
    -- paper quotes, for why the fixup is negated-input rather than a bare `CZ`, for why it is
    -- spelled `Circ.CZ` rather than `H ; CX ; H`, and for the parenthesisation.  The fixup is
    -- Clifford, so it adds no Toffoli or T gate.
  , { name := "gidneyMeasLastRev", params := ["i","cb"]
      -- same `3·(i-1)+2` truncation guard as `gidneyLast`, and for the same reason: this cell is
      -- called at `i = n-1`, so `n = 1` reaches `i = 0`, where an unguarded term emits `CX(2, 2)`.
    , body := ite (nz (v "i"))
                  (CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)) skip
                ⨾ measANDNRelease (mul n3 (v "i")) (add (mul n3 (v "i")) n1)
                    (add (mul n3 (v "i")) n2) (v "cb") }

  , { name := "gidneyMeasInteriorRev", params := ["i","cb"]
      -- the caller (`gidneyMeasReverse`'s loop, `i = n-2-k` with `k < n-2`) keeps `i ≥ 1`, so the
      -- `3·(i-1)+2` here is never truncated and needs no guard.
    , body := CX (add (mul n3 (v "i")) n2) (add (mul n3 (add (v "i") n1)) n1)
                ⨾ CX (add (mul n3 (v "i")) n2) (mul n3 (add (v "i") n1))
                ⨾ CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)
                ⨾ measANDNRelease (mul n3 (v "i")) (add (mul n3 (v "i")) n1)
                    (add (mul n3 (v "i")) n2) (v "cb") }

  , { name := "gidneyMeasFirstRev", params := ["cb"]
      -- `i = 0`: read `0`, target `1`, carry `2`.  `c₀ = 0`, so the first carry fires with
      -- `a₀ ∧ b₀`, which on the post-finalCx wires is `read₀ ∧ ¬target₀` — the same ANDN cell.
    , body := CX n2 (lit 4) ⨾ CX n2 n3 ⨾ measANDNRelease n0 n1 n2 (v "cb") }

  , { name := "gidneyMeasReverse", params := ["n","cb"]
    , doc := "Last(n-1) ; Interior(n-2..1) descending ; First — Toffoli-free"
      -- Slots are allocated in time order, not by cell index.  The reverse pass runs cell `n-1`
      -- first and cell `0` last, and the record index grows 0,1,2 in time order, so the caller
      -- hands each cell the slot it writes (not a base).  Slot k is written by cell `n-1-k`:
      -- Last gets `cb`, the interior trip `k` gets `cb+1+k`, First gets `cb+n-1`.
    , body := gc "gidneyMeasLastRev" [sub (v "n") n1, v "cb"]
                ⨾ forRange "k" n0 (sub (v "n") n2)
                    (gc "gidneyMeasInteriorRev"
                       [sub (sub (v "n") n2) (v "k"), add (add (v "cb") n1) (v "k")])
                ⨾ gc "gidneyMeasFirstRev" [sub (add (v "cb") (v "n")) n1] }

  , { name := "gidneyAddMeasured", params := ["n","cb"]
    , doc := "THE measured Gidney adder: forward ; finalCx ; measured reverse (n Toffoli)"
    , body := gc "gidneyForward" [v "n"] ⨾ gc "finalCxCascade" [v "n"]
                ⨾ gc "gidneyMeasReverse" [v "n", v "cb"] }

    -- ═══ Babbush unary-iteration QROM — recursive, but still just a circuit ═══
    --
    -- GENERALIZED to a SEGMENTED output layout.  The read's target for word bit `i` is
    --
    --     posBase + segStride * (i / segLen) + posStride * (i % segLen)
    --
    -- i.e. the output word is laid out SEGMENT-MAJOR: `segLen` bits at stride `posStride` inside
    -- each segment, segments themselves at stride `segStride`.  Setting `segLen := W` (and any
    -- `segStride`) recovers the flat layout exactly, because `i / W = 0` and `i % W = i` for every
    -- `i < W` -- so `unaryQROM` below is a literal special case and every existing weld against it
    -- is unaffected.
    --
    -- This exists for GE2021, whose accumulator is SPLIT INTO CARRY-RUNWAY PIECES: one lookup
    -- writes an `n`-bit word into `pieceCount` disjoint Cuccaro blocks, so a single uniform stride
    -- cannot address it.  The recursion -- and therefore the `2^d - 1` Toffoli cost -- is untouched.
  , { name := "unaryQROMSeg"
    , params := ["d","W","addrBase","ancBase","posBase","posStride","segLen","segStride"
                ,"ctrl","base","tOff","cb"]
    , doc := "unary-iteration QROM read onto a SEGMENT-MAJOR output layout; 2^d - 1 Toffoli"
    , body :=
        ite (nz (v "d"))
          -- node: split on address bit d-1
          ( CCX (v "ctrl") (add (v "addrBase") (sub (v "d") n1))
                (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROMSeg"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1)
                , add (v "base") (pow n2 (sub (v "d") n1)), v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROMSeg"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1), v "base", v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            -- Z-basis release.  Here the ancilla holds `ctrl AND addr_{d-1}` (the `CCX` above wrote
            -- it, the two `CX ctrl` restored it), and `Circ.mz` is a computational-basis
            -- measure-and-reset (`measure ; cif -> X`, no Hadamard).  Measuring this
            -- address-dependent wire in the Z basis measures the address bit and collapses the
            -- address superposition.  `unaryQROMSegCoh` below is this gadget with the X-basis
            -- release `H c ; measure c c ; cif c (CZ ctrl addr_{d-1} ; X c)`, which
            -- `MeasuredANDUncompute.measANDUncompute_perfect` (`Shor/MeasuredANDUncompute.lean`)
            -- proves coherent on arbitrary superpositions.  This body lowers to `EGate`
            -- (`Shor/MeasUncomputeAt.unaryQROMAt`), which has `mz` but no `H` and no `CZ`.
            ⨾ Circ.mz (add (v "ancBase") (sub (v "d") n1)) )
          -- leaf: emit the word CNOTs for the covered constant `base`.
          -- DESCENDING j: the repo's `cx_gates_from_indices` is
          -- `tgt :: xs => seq (recurse xs) (CX ctrl tgt)`, which emits the index list back to
          -- front.  These CNOTs share a control and hit distinct targets so they commute, but
          -- syntactic identity with the repo term requires matching the order.
          ( forRange "j" n0 (v "W")
              (ite (bitOf (idx "T" (add (v "tOff") (v "base"))) (sub (sub (v "W") n1) (v "j")))
                (CX (v "ctrl")
                    (add (add (v "posBase")
                              (mul (v "segStride")
                                   (div (sub (sub (v "W") n1) (v "j")) (v "segLen"))))
                         (mul (v "posStride")
                              (mod (sub (sub (v "W") n1) (v "j")) (v "segLen"))))) skip) ) }

    -- The coherent read: Gidney's measured AND-uncompute.
    --
    -- Identical to `unaryQROMSeg` except for the ancilla release, which is the X-basis
    -- measurement-based AND-uncompute of `gidney2018addition` (the paper GE2021 cites) instead of
    -- the computational-basis `Circ.mz`:
    --
    --     H c ⨾ measure c c ⨾ cif c (CZ ctrl addr_{d-1} ⨾ X c)      where c = ancBase + d - 1
    --
    -- The ancilla holds `ctrl AND addr_{d-1}`, so the Z-basis reset in `unaryQROMSeg` measures the
    -- address; `MeasuredANDUncompute.measANDUncompute_perfect` shows that this release keeps every
    -- coefficient and cross-branch coherence.  The release is Clifford (`H`, `CZ`, `X` and a
    -- measurement), so it adds no Toffoli or T gate.  This body does not lower to `EGate`
    -- (`Shor/MeasUncompute.lean`: `{base, mz, seq}`, no `H`, no `CZ`).
  , { name := "unaryQROMSegCoh"
    , params := ["d","W","addrBase","ancBase","posBase","posStride","segLen","segStride"
                ,"ctrl","base","tOff","cb"]
    , doc := "unary-iteration QROM read, X-basis AND-uncompute release (coherence-preserving)"
    , body :=
        ite (nz (v "d"))
          ( CCX (v "ctrl") (add (v "addrBase") (sub (v "d") n1))
                (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROMSegCoh"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1)
                , add (v "base") (pow n2 (sub (v "d") n1)), v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            -- SECOND SUBTREE GETS A DISJOINT SLOT RANGE.  Level `d` performs
            -- `T(d) = 2·T(d-1) + 1 = 2^d - 1` measurements, so subtree 1 occupies
            -- `[cb, cb + 2^(d-1) - 1)` and subtree 2 must start where it ends.
            -- WITHOUT THIS both sub-calls write the SAME slot: a record write is
            -- `rec := rec XOR outcome`, so slot `cb+j` would end up holding the PARITY of a whole
            -- subtree's outcomes and the X-basis fixup would fire on the wrong condition.
            ⨾ gc "unaryQROMSegCoh"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1), v "base", v "tOff"
                , sub (add (v "cb") (pow n2 (sub (v "d") n1))) n1 ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            -- the repair, in place of `Circ.mz`
            ⨾ H (add (v "ancBase") (sub (v "d") n1))
            -- Records into slot `cb + 2^d - 2`: the two subtrees run first and fill
            -- `[cb, cb + 2^d - 2)`, so this release is the last of the level's `2^d - 1`
            -- measurements.
            ⨾ measure (add (v "ancBase") (sub (v "d") n1))
                        (sub (add (v "cb") (pow n2 (v "d"))) n2)
            -- the CZ correction, written as the framework's own definition of CZ
            --   (`Core/QuantumGate.lean`: `CZ m n := H n ; CNOT m n ; H n`), not as
            --   `Circ.CZ = ctrl (Rz 0)`.  Both are the same operator, but `Circ.CZ` lowers through
            --   `toBaseCom`'s `.ctrl (.Rz _)` arm to a five-gate `controlled_Rz` at `lam = -pi`,
            --   and identifying that with `BaseUCom.CZ` is an extra `uc_eval` obligation.  Written
            --   this way the lowering collapses to `embedU (BaseUCom.CZ ctrl addr)` by two uses of
            --   `DensitySem.c_equiv_useq_embedU_embedU` — the residual disappears by construction.
            -- The parentheses matter.  `⨾` is `infixr:25` (`GateLang.lean`), so
            --   `H ⨾ CX ⨾ H ⨾ X` is `seq H (seq CX (seq H X))`, fully right-nested, whereas the
            --   adapter's `measStep q body` builds `cif q (seq body (X q))` with
            --   `body = seq H (seq CX H)`, left-nested at the top.  Those are different terms; the
            --   release below is written in the adapter's shape, which
            --   `Unlookup/MeasuredRelease.qromSegCohBody_is_library` pins by `rfl`.
            ⨾ cif (sub (add (v "cb") (pow n2 (v "d"))) n2)
                  ( ( H (add (v "addrBase") (sub (v "d") n1))
                      ⨾ CX (v "ctrl") (add (v "addrBase") (sub (v "d") n1))
                      ⨾ H (add (v "addrBase") (sub (v "d") n1)) )
                    ⨾ X (add (v "ancBase") (sub (v "d") n1)) ) )
          ( forRange "j" n0 (v "W")
              (ite (bitOf (idx "T" (add (v "tOff") (v "base"))) (sub (sub (v "W") n1) (v "j")))
                (CX (v "ctrl")
                    (add (add (v "posBase")
                              (mul (v "segStride")
                                   (div (sub (sub (v "W") n1) (v "j")) (v "segLen"))))
                         (mul (v "posStride")
                              (mod (sub (sub (v "W") n1) (v "j")) (v "segLen"))))) skip) ) }

    -- The FLAT layout: `segLen := W`, so every word bit lands in segment 0 and the segment term
    -- vanishes.  Kept as its own gadget because every existing weld names it.
  , { name := "unaryQROM", params := ["d","W","addrBase","ancBase","posBase","posStride","ctrl","base","tOff","cb"]
    , doc := "unary-iteration QROM read; 2^d - 1 Toffoli.  The TABLE is an array parameter."
    , body := gc "unaryQROMSeg"
                [ v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "W", n0, v "ctrl", v "base", v "tOff", v "cb" ] }

    -- THE CORRECTED FLAT READ — `unaryQROM` with Gidney's AND-uncompute release.
    --
    -- `unaryQROM` is `unaryQROMSeg` at `segLen := W, segStride := 0` (the flat layout, where every
    -- word bit lands in segment 0 and `posSeg posBase 0 posStride W j = posBase + posStride*j`).
    -- This is the same specialisation of the CORRECTED reader, so its semantic correctness is an
    -- instantiation of `QROM/CoherentReader.qromXCoh_channel_parametric`, not a new proof.
    --
    -- `Gidney2025Paper.lean` reaches the DEFECTIVE `unaryQROM` at eight sites (`:199, :265, :268,
    -- :271, :300, :303, :306, :387`).  This is their repair target.
  , { name := "unaryQROMCoh"
    , params := ["d","W","addrBase","ancBase","posBase","posStride","ctrl","base","tOff","cb"]
    , doc := "flat unary-iteration QROM read, X-basis AND-uncompute release (coherence-preserving)"
    , body := gc "unaryQROMSegCoh"
                [ v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "W", n0, v "ctrl", v "base", v "tOff", v "cb" ] }

    -- ═══ the semi-classical inverse QFT — was `prim "QFTinv"` ═══
    -- This is the REAL thing: measure each wire, then feed the outcome forward as a classical
    -- control on the remaining rotations.  Only expressible because `measure`/`cif` exist.
  , { name := "scStage", params := ["base","w","k","cb"]
    , doc := "classically-controlled phase rungs into base+k, then H, then measure into slot cb+k"
      -- Stage `k` measures `base+k` into slot `cb+k`, and its phase rungs are classically
      -- controlled on `cb+j` for `j > k` (`cphaseC c b k = cif c (Rz b k)`).  Stages run
      -- k = w-1 .. 0 (`scIQFT`), so every slot a stage reads was written by an earlier stage.
    , body := forRange "j" (add (v "k") n1) (v "w")
                (Circ.cphaseC (add (v "cb") (v "j")) (add (v "base") (v "k")) (sub (v "j") (v "k")))
                ⨾ H (add (v "base") (v "k"))
                ⨾ measure (add (v "base") (v "k")) (add (v "cb") (v "k")) }

  , { name := "scIQFT", params := ["base","w","cb"]
    , doc := "semi-classical inverse QFT on [base, base+w): stages k = w-1 .. 0"
    , body := forRange "t" n0 (v "w")
                (gc "scStage" [v "base", v "w", sub (sub (v "w") n1) (v "t"), v "cb"]) }

    -- The Berry split phaseup -- was `prim "phaseup"`, now a transcription of the repo's
    -- `splitPhaseLookupSkeleton` = oneHotRead ; phaseWalkSkeleton ; oneHotRead.
    -- Frame: ctrl = 0, address bit i at 1+2i, AND-ancilla i at 2i+2.
  , { name := "enterSeg", params := ["i","parent"]
    , doc := "X(addr i) ; CCX(parent, addr i, and i) ; X(addr i)"
    , body := X (add n1 (mul n2 (v "i")))
                ⨾ CCX (v "parent") (add n1 (mul n2 (v "i"))) (add (mul n2 (v "i")) n2)
                ⨾ X (add n1 (mul n2 (v "i"))) }

  , { name := "grayWalkOneHot", params := ["d","i","parent","vPrefix","w1","w2","base"]
    , doc := "grayWalk with the one-hot table 2^(vPrefix / 2^w2), writing into base + h"
    , body :=
        ite (nz (v "d"))
          ( gc "enterSeg" [v "i", v "parent"]
            ⨾ gc "grayWalkOneHot"
                  [ sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2
                  , v "vPrefix", v "w1", v "w2", v "base" ]
            ⨾ CX (v "parent") (add (mul n2 (v "i")) n2)
            ⨾ gc "grayWalkOneHot"
                  [ sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2
                  , add (v "vPrefix") (pow n2 (v "i")), v "w1", v "w2", v "base" ]
            ⨾ CCX (v "parent") (add n1 (mul n2 (v "i"))) (add (mul n2 (v "i")) n2) )
          ( gc "wordCnotsRev"
              [ pow n2 (v "w1"), v "base", n1, v "parent"
              , pow n2 (div (v "vPrefix") (pow n2 (v "w2"))) ] ) }

  , { name := "oneHotRead", params := ["w1","w2","base"]
    , body := gc "grayWalkOneHot" [v "w1", v "w2", n0, n0, v "w1", v "w2", v "base"] }

  , { name := "phaseWalkSkel", params := ["d","i","parent"]
    , doc := "the CZ-leaf phase walk skeleton (its CZ leaves are Clifford, so T-free)"
    , body :=
        ite (nz (v "d"))
          ( gc "enterSeg" [v "i", v "parent"]
            ⨾ gc "phaseWalkSkel" [sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2]
            ⨾ CX (v "parent") (add (mul n2 (v "i")) n2)
            ⨾ gc "phaseWalkSkel" [sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2]
            ⨾ CCX (v "parent") (add n1 (mul n2 (v "i"))) (add (mul n2 (v "i")) n2) )
          skip }

    -- ═══════════════════════════════════════════════════════════════════════════════════
    -- THE PAPER'S PHASEUP — power products + masked phase flips.
    --
    -- Gidney 2025 §"Phaseup Operation" (main.tex:1455-1462) states the construction and, with it,
    -- the REGISTER CONVENTION:
    --
    --   "splitting the register into a low half L (with the n//2 least significant qubits) and a
    --    high half H (with the n - n//2 most significant qubits) ... Each half-register would then
    --    be expanded into its power product: a register storing every possible product that can be
    --    formed out of the original register's qubits.  For example, if L was a three-qubit
    --    register storing |c,b,a> then its power product L* is |cba, cb, ca, c, ab, b, a, 1>.
    --    Power products can be computed with a series of AND gates ... Once the power products are
    --    computed, they can implement the phaseup operation using a series of masked phase flips."
    --
    -- CONVENTION (all bases are PARAMETERS -- nothing is at an absolute wire):
    --   address   [addrBase, addrBase + n)      input, PRESERVED; L = low n//2, H = high n - n//2
    --   L*        [ppLow,  ppLow  + 2^|L|)      power product of the low half
    --   H*        [ppHigh, ppHigh + 2^|H|)      power product of the high half
    --   entry `S` of a power product lives at `ppBase + S`, `S` read as a bitmask over the half.
    --
    -- COST: a power product over `k` qubits costs `2^k - k - 1` Toffoli -- the empty product is the
    -- constant 1 and the singletons are the address qubits themselves, so only the `|S| >= 2`
    -- entries need an AND.  Masked phase flips are CZ (Clifford).  The uncompute is measurement
    -- based (`mz`), hence free.  At `n = 6` that is `(8-3-1) + (8-3-1) = 8`, which is exactly the
    -- "8 CCZ states" the paper quotes at main.tex:1209 -- and `2*(2^(n/2) - n/2 - 1)` is the
    -- `sqrt(2^n)` of its cost model.
    --
    -- This REPLACES `oneHotRead`/`grayWalkOneHot`, which cost `4(2^w1-1) + 2(2^w2-1)` = 42 at
    -- n = 6 and whose tree indices (`2i+1`, `2i+2`, root `parent = 0`) were ABSOLUTE -- so its
    -- address was hardcoded at wire 0 regardless of `base`, and in GE2021 (product register at
    -- `pBase = 0`) every phaseup read and clobbered the product.
  , { name := "powerProduct", params := ["k","addrBase","ppBase"]
    , doc := "pp[S] = prod_{i in S} addr[i], for every subset S of the k address bits; 2^k - k - 1 Toffoli"
    , body :=
        X (v "ppBase")                                            -- pp[empty] = 1
        ⨾ CX (v "addrBase") (add (v "ppBase") n1)                 -- pp[{0}] = q_0
        ⨾ forRange "i" n1 (v "k")
            ( CX (add (v "addrBase") (v "i"))
                 (add (v "ppBase") (pow n2 (v "i")))              -- pp[{i}] = q_i  (free)
              ⨾ forRange "S" n1 (pow n2 (v "i"))
                  (CCX (add (v "ppBase") (v "S"))
                       (add (v "addrBase") (v "i"))
                       (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))) ) }

    -- THE PAPER'S RELEASE (2505.15917 main.tex:1502 circuit; :1514/:1520 text).
    --
    -- REPLACES a Z-basis `Circ.mz` sweep over ALL 2^k wires with no corrections.  That was fatal,
    -- not merely imprecise: `pp[2^j]` holds a CX COPY of the live address bit `addr[j]`, so
    -- Z-measuring it projectively measured the address register the phaseup exists to leave in
    -- superposition.  The gadget was therefore not diagonal, hence not a phaseup at all.
    --
    -- The paper uncomputes by MEASUREMENT-BASED uncomputation: "On the right, the power products
    -- are uncomputed using measurement based uncomputation", and ":1520 Only the uncomputation
    -- needs to be corrected layer by layer."  In the shipped Quirk circuit that reads
    -- H -> Measure -> outcome-conditioned CZ, in two layers, on the |S|>=2 ancillas ONLY; the
    -- address is never measured.
    --
    -- Structure here.  `pp[S + 2^i]` was built as `pp[S] AND addr[i]` (see `powerProduct`), so
    -- X-basis measuring it leaves a phase error exactly when the outcome is 1, corrected by
    -- `CZ(pp[S], addr[i])` -- Gidney's measurement-based AND uncomputation, Toffoli-free.  The
    -- loop `i` descending, `S in [1,2^i)` enumerates every mask with >= 2 bits EXACTLY ONCE (high
    -- bit `i`, nonzero remainder `S`) and in reverse build order, so each fixup's operands are
    -- still live when it fires.  The `k` singleton copies and the `|1>` slot are Clifford and come
    -- off exactly, by the CX/X that made them -- no measurement, so the address is untouched.
    --
    -- LAYOUT SLACK, recorded not hidden: the paper optimizes the `|1>` slot and the `k`
    -- singletons out of the workspace entirely (address qubits ARE the singleton entries, in
    -- place), giving 2^k - k - 1 workspace wires per half.  This block is still 2^k wide, i.e.
    -- k+1 wires per half wider than the paper.  The AND count -- the paper's actual cost claim,
    -- 2(2^(n/2) - n/2 - 1) -- is unaffected, and so is the semantics.  Compacting the block needs
    -- a rank function over |S|>=2 masks, which `GExpr` cannot express (no bitwise ops).
  , { name := "powerProductRelease", params := ["k","addrBase","ppBase"]
    , doc := "paper-faithful uncompute: X-basis measure each |S|>=2 product with its CZ fixup; Clifford for the copies"
    , body :=
        forRangeDown "i" (v "k")
          ( forRange "S" n1 (pow n2 (v "i"))
              ( H (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                ⨾ measure (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                          (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                ⨾ cif (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                    ( Circ.CZ (add (v "ppBase") (v "S")) (add (v "addrBase") (v "i"))
                      ⨾ X (add (add (v "ppBase") (v "S")) (pow n2 (v "i"))) ) ) )
        ⨾ forRange "i" n0 (v "k")
            (CX (add (v "addrBase") (v "i")) (add (v "ppBase") (pow n2 (v "i"))))
        ⨾ X (v "ppBase") }

    -- The masked phase flips: one CZ between L*[mL] and H*[mH] for each set entry of the EXOR
    -- polynomial table `Tbar`.  Clifford, so Toffoli-free.
  , { name := "maskedPhaseFlips", params := ["kL","kH","ppLow","ppHigh","tOff"]
    , doc := "CZ(L*[mL], H*[mH]) for each set bit of Tbar; Clifford"
    , body := forRange "mL" n0 (pow n2 (v "kL"))
                (forRange "mH" n0 (pow n2 (v "kH"))
                  (ite (bitOf (idx "Tbar" (add (v "tOff") (v "mL"))) (v "mH"))
                    (Circ.ctrl (add (v "ppLow") (v "mL")) (Circ.Z (add (v "ppHigh") (v "mH"))))
                    skip)) }

    -- The power-product phaseup: Gidney2025's construction (2505.15917 main.tex:1455-1459: split
    -- into halves, expand each into its "power product", then masked phase flips), the only
    -- phaseup family either paper describes.  Its release, `powerProductRelease`, is the paper's
    -- (main.tex:1502 circuit, :1514/:1520): `H` on the |S|>=2 ancillas, measurement in the X basis
    -- and outcome-conditioned CZ corrections, layer by layer,
    --     forRangeDown i < k. forRange S in [1, 2^i). H(pp+S+2^i) ; measure ; cif -> (CZ ; X)
    -- so the address is never measured.
    --
    -- GE2021 (1905.09749) has no phaseup.  A GE2021 program calling this imports Gidney2025's
    -- gadget, and GE2021 main.tex:597-598 charges zero net ancillae because its fixup recycles the
    -- measured output register, whereas this allocates 2^(n/2) + 2^(n-n/2) fresh wires.
  , { name := "phaseupPP", params := ["n","addrBase","ppLow","ppHigh","tOff"]
    , doc := "Gidney2025 power-product phaseup (UNREACHABLE; see the corrected note above)"
    , body :=
        gc "powerProduct" [div (v "n") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProduct" [sub (v "n") (div (v "n") n2)
                            , add (v "addrBase") (div (v "n") n2), v "ppHigh"]
        ⨾ gc "maskedPhaseFlips" [div (v "n") n2, sub (v "n") (div (v "n") n2)
                                , v "ppLow", v "ppHigh", v "tOff"]
        ⨾ gc "powerProductRelease" [div (v "n") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProductRelease" [sub (v "n") (div (v "n") n2)
                                   , add (v "addrBase") (div (v "n") n2), v "ppHigh"] }

    -- ═══ coset representation prep — was `prim "cosetPrep"` ═══
  , { name := "cosetPrep", params := ["base","cm","N","flag"]
    , doc := "Hadamards on the runway band, then a controlled modular offset load"
    , body := gc "hadamards" [v "base", v "cm"]
                ⨾ forRange "i" n0 (v "cm")
                    (ctrl (add (v "base") (v "i"))
                      (forRange "b" n0 (v "cm")
                        (ite (bitOf (v "N") (v "b")) (X (add (v "flag") (v "b"))) skip))) }

    -- ═══ Gidney 2025 ═══
    -- Cuccaro adder (the repo's other adder; GE2021's Bennett lookup-add uses it)
  , { name := "cuccaroMAJ", params := ["a","b","c"]
    , doc := "MAJ a b c = CX c b ; CX c a ; CCX a b c"
    , body := CX (v "c") (v "b") ⨾ CX (v "c") (v "a") ⨾ CCX (v "a") (v "b") (v "c") }

  , { name := "cuccaroUMA", params := ["a","b","c"]
    , doc := "UMA a b c = CCX a b c ; CX c a ; CX a b"
    , body := CCX (v "a") (v "b") (v "c") ⨾ CX (v "c") (v "a") ⨾ CX (v "a") (v "b") }

    -- LOOP-CONSTRUCTOR CHOICE IS A PROVABILITY DECISION, not a style one.
    --
    -- These two carry the SAME ACTION under any of the three loop constructors -- `applyNat`'s
    -- `forRange` and `forRangeH` arms are literally the same `(List.range …).foldl` (GateLang.lean
    -- :256-261), and `forRangeDown` folds over the reversed range, which is what the `n-1-k` index
    -- arithmetic below used to encode by hand.  What the constructor DOES change is the `Gate.seq`
    -- ASSOCIATION that `Circ.toGate`/`Circ.instantiate` emit, and that is precisely what decides
    -- whether the repo's already-proved equivalence lemmas apply.
    --
    -- The repo recurses head-first for MAJ (`cuccaro_maj_chain`, `FormalRV/Arithmetic/Cuccaro/CuccaroAdderDef.lean`) and
    -- tail-first for UMA (`cuccaro_uma_chain_reverse`, :52-56).  With `forRange` for both, NEITHER
    -- `ProgramAdapters.Equiv.toGate_forRangeH` (:163) nor `toGate_forRangeDown` (:359) applied, so
    -- `Equiv.adder_toGate` (:423) did not hold of this library and the Cuccaro adder -- the leaf of
    -- GE2021's `gRunwayAdd` -- had no route to a Prop at all.  Matching the constructors to the
    -- repo's recursion shapes makes `adder_toGate` apply VERBATIM, at the term level, with no new
    -- lemmas.  `FormalRV/Shor/ProgramAdapters/Equiv.lean` records that this same edit was already made once for
    -- `shorGadgets`' `majChain` and closed the last divergence there.
    --
    -- The emitted INSTRUCTION LIST is unchanged (flattening erases association), so the welds and
    -- resource guards are indifferent -- verified, not assumed, by rebuilding all of them.
  , { name := "cuccaroMajChain", params := ["n","q"]
    , doc := "MAJ on the triple at q+2k, ascending; HEAD-FIRST to match cuccaro_maj_chain"
    , body := forRangeH "k" n0 (v "n")
                (gc "cuccaroMAJ" [ add (v "q") (mul n2 (v "k"))
                                 , add (add (v "q") (mul n2 (v "k"))) n1
                                 , add (add (v "q") (mul n2 (v "k"))) n2 ]) }

  , { name := "cuccaroUmaChainRev", params := ["n","q"]
    , doc := "UMA on the triple at q+2k, DESCENDING k; matches cuccaro_uma_chain_reverse's tail-first recursion"
      -- `forRangeDown` binds `k` to the DESCENDING index directly, so the body is `q+2k` rather
      -- than the `q+2(n-1-k)` encoding this used to carry.  Same triples, same order, and now the
      -- body is `hi`-independent -- which is exactly the precondition `toGate_forRangeDown` needs.
    , body := forRangeDown "k" (v "n")
                (gc "cuccaroUMA"
                  [ add (v "q") (mul n2 (v "k"))
                  , add (add (v "q") (mul n2 (v "k"))) n1
                  , add (add (v "q") (mul n2 (v "k"))) n2 ]) }

  , { name := "cuccaroAdder", params := ["n","q"]
    , doc := "the n-bit Cuccaro adder: forward MAJ chain, then reverse UMA chain"
    , body := gc "cuccaroMajChain" [v "n", v "q"] ⨾ gc "cuccaroUmaChainRev" [v "n", v "q"] }

    -- The RELOCATED Cuccaro adder: contiguous accumulator + contiguous addend.
    -- The repo obtains this by RELABELLING the interleaved adder through a permutation sigma
    -- (`relocate accBase addBase n`).  Written here directly in the target layout, which is
    -- what sigma computes: accumulator at accBase+k, addend at addBase+k, carry-in addBase+n.
    --   sigma(accBase)      = addBase + n
    --   sigma(accBase+2k)   = addBase + k - 1   (k >= 1)
    --   sigma(accBase+2k+1) = accBase + k
    --   sigma(accBase+2k+2) = addBase + k
  , { name := "relocMajChain", params := ["n","accBase","addBase"]
    , body := forRange "k" n0 (v "n")
                (ite (nz (v "k"))
                  (gc "cuccaroMAJ" [ add (v "addBase") (sub (v "k") n1)
                                   , add (v "accBase") (v "k")
                                   , add (v "addBase") (v "k") ])
                  (gc "cuccaroMAJ" [ add (v "addBase") (v "n"), v "accBase", v "addBase" ])) }

  , { name := "relocUmaChainRev", params := ["n","accBase","addBase"]
    , body := forRange "k" n0 (v "n")
                (ite (nz (sub (sub (v "n") n1) (v "k")))
                  (gc "cuccaroUMA"
                    [ add (v "addBase") (sub (sub (sub (v "n") n1) (v "k")) n1)
                    , add (v "accBase") (sub (sub (v "n") n1) (v "k"))
                    , add (v "addBase") (sub (sub (v "n") n1) (v "k")) ])
                  (gc "cuccaroUMA" [ add (v "addBase") (v "n"), v "accBase", v "addBase" ])) }

  , { name := "relocAdder", params := ["n","accBase","addBase"]
    , doc := "relocatedAdderCircuit: Cuccaro on a contiguous accumulator + contiguous addend"
    , body := gc "relocMajChain" [v "n", v "accBase", v "addBase"]
                ⨾ gc "relocUmaChainRev" [v "n", v "accBase", v "addBase"] }

    -- measured constant / conditional adds (Gidney 2025 loop2 + loop4)
  , { name := "loadConst", params := ["W","d"]
    , doc := "unconditional X on the read positions where d has a bit set"
    , body := forRange "b" n0 (v "W")
                (ite (bitOf (v "d") (v "b")) (X (mul n3 (v "b"))) skip) }

  , { name := "prepMaskedP", params := ["W","p","flag"]
    , doc := "CX from the flag onto the read positions where p has a bit set"
    , body := forRange "b" n0 (v "W")
                (ite (bitOf (v "p") (v "b")) (CX (v "flag") (mul n3 (v "b"))) skip) }

  , { name := "addConstMeasured", params := ["W","d","cb"]
    , doc := "target += d mod 2^W: load ; measured adder ; unload"
    , body := gc "loadConst" [v "W", v "d"] ⨾ gc "gidneyAddMeasured" [v "W", v "cb"]
                ⨾ gc "loadConst" [v "W", v "d"] }

  , { name := "conditionalAddP", params := ["W","flag","p","cb"]
    , doc := "target += (flag ? p : 0): masked load ; measured adder ; unload"
    , body := gc "prepMaskedP" [v "W", v "p", v "flag"] ⨾ gc "gidneyAddMeasured" [v "W", v "cb"]
                ⨾ gc "prepMaskedP" [v "W", v "p", v "flag"] }

  , { name := "gidneyModAddFixup", params := ["bits","p","c","cb"]
    , doc := "subtract (p-c) ; copy underflow to the flag ; conditional +p ; release the flag"
    , body := gc "addConstMeasured"
                [ add (v "bits") n1
                , sub (pow n2 (add (v "bits") n1)) (sub (v "p") (v "c")), v "cb" ]
                ⨾ CX (add (mul n3 (v "bits")) n1) (add (mul n3 (add (v "bits") n1)) n2)
                ⨾ gc "conditionalAddP"
                    [ add (v "bits") n1, add (mul n3 (add (v "bits") n1)) n2, v "p", v "cb" ]
                ⨾ Circ.mz (add (mul n3 (add (v "bits") n1)) n2) }

    -- measurement release in the repo's order
  , { name := "mzDescending", params := ["W","base","stride","cb"]
    , doc := "mzList: `q::qs => seq (mzList qs) (mz q)` releases the list back to front"
    , body := forRange "k" n0 (v "W")
                (Circ.mz (add (v "base") (mul (v "stride") (sub (sub (v "W") n1) (v "k"))))) }

    -- GE2021'S OWN UNLOOKUP (Gidney2019 1905.07682:200-209, cited by GE2021 main.tex:583).
    --
    -- "To uncompute a table lookup using measurement based uncomputation, start by measuring all of
    --  the output qubits in the X BASIS.  This will produce random measurement results and negate
    --  the phase of random computational basis states in the address register. ... Fixing the state
    --  negations is done using a lookup over a significantly smaller table."
    --
    -- The three stages below are exactly that sentence:
    --  (1) X-BASIS measure every output wire (H, then measure).  `mzDescending` measures in the Z
    --      basis, and the output register is ENTANGLED with the address after a lookup, so a
    --      Z-basis measurement COLLAPSES the address -- the same fatal bug the power-product
    --      release had.  The outcome is left ON the wire so `cif` can read it (slot = wire, the
    --      convention `Circ.mz` already uses).
    --  (2) The fixup.  The residual phase at address a is (-1)^(m . T[a]), so outcome bit k
    --      contributes the phase pattern of T's COLUMN k.  That is a phaseup with a STATIC table --
    --      the outcome selects WHICH band to apply, it does not change any band -- so band k is
    --      `Tbar` rows `k * 2^(w/2) ...`, which is exactly `tbarGE`'s row layout.
    --  (3) Reset the measured wires to |0>.
    --
    -- Output layout is segment-major, matching what `unaryQROMSeg` wrote: wire `i` lives at
    -- `posBase + segStride*(i/segLen) + posStride'*(i%segLen)`.
    -- Paper deviation.  This gadget's fixup (stages 2-4 below) is Gidney2025's power-product
    -- phaseup.  GE2021 (1905.09749) does not contain it, and the deviation is in space, the
    -- quantity that paper bounds.
    --
    --   main.tex:595  "Using measurement-based uncomputation (appendix C of berry2019qubitization),
    --                  uncomputing each table lookup has a Toffoli count and measurement depth of
    --                  2 sqrt(2^(gmul+gexp))"
    --   main.tex:597  "The measurement-based uncomputation uses max(0, sqrt(2^(gmul+gexp)) - n)
    --                  ancillae (it starts by measuring away n logical qubits of the lookup output
    --                  register)."
    --   main.tex:598  "This ancillae count is always zero for the reasonable values ... we consider."
    --   anc/estimate_costs.py:292-293   lookup_depth = 2**(exp_window+mul_window) - 1
    --                                   unlookup_depth = 2 * math.sqrt(lookup_depth)
    --   main.tex has no occurrence of "power product", "masked phase" or "phaseup".
    --
    -- | | paper | here |
    -- |---|---|---|
    -- | Toffoli | 2*sqrt(2^w) | 2*(2^(w/2) - w/2 - 1) -- matches to leading order |
    -- | ancillae | max(0, sqrt(2^w) - n) = 0 at the paper's parameters | 2^floor(w/2) + 2^ceil(w/2) fresh |
    --
    -- GE2021's construction is Berry appendix C's select-swap (sqrt-cost) word release: measure
    -- all W word bits, then one select-swap `phaseupPos` fixup whose one-hot register is the freed
    -- word positions.  That one-hot register is the just-measured output register, hence
    -- `max(0, sqrt(2^w) - n)` ancillae, zero at the paper's parameters.  This gadget is not that
    -- construction.
  , { name := "ge2021Unlookup"
    , params := ["W","posBase","posStride","segLen","segStride","w","addrBase","ppLow","ppHigh"
                ,"tOff"]
    , doc := "GE2021/Gidney2019 measured unlookup: X-basis measure the output, then the outcome-conditioned phase fixup, AT THE TABLE SLICE `tOff` THE READ USED"
    , body :=
        -- (1) X-BASIS measure of every output wire.  Outcome stays ON the wire so `cif` can read
        --     it (slot = wire, the convention `Circ.mz` already uses).
        forRange "i" n0 (v "W")
          ( H (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen"))))
            ⨾ measure (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen")))) (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen")))) )
        -- (2) the power products, computed ONCE -- not once per outcome bit.  This is where the
        --     Toffoli cost lives: 2*(2^(w/2) - w/2 - 1).
        ⨾ gc "powerProduct" [div (v "w") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProduct" [sub (v "w") (div (v "w") n2)
                            , add (v "addrBase") (div (v "w") n2), v "ppHigh"]
        -- (3) THE FIXUP.  Residual phase at address a is (-1)^(m . T[tOff + a]) -- the table the
        --     READ actually used.  Outcome bit i contributes that table's COLUMN i, so the fixup is
        --     static GIVEN THE SLICE: the outcome selects WHICH band of `Tbar` to apply
        --     (band i = rows i*2^(w/2) …), never the band itself.
        --
        -- THIS LINE CARRIED THE BUG.  It used to read `T[a]`, dropping `tOff`, and passed
        --     `maskedPhaseFlips` a row base of `i*2^(w/2)` with no slice in it.  `Tbar` was one
        --     global built from slice 0, so every window but the first un-read with the WRONG
        --     fixup: of the 12 live sites, 2 exact, 1 wrong by a global phase, 9 leaving an
        --     address-dependent residual.  Measured 64/128 (m,a) pairs wrong at every nonzero
        --     slice; 0/128 after this repair (.recycle_design/validate_unlookup_slice_fix.py).
        --
        -- WHOSE BUG: OURS.  GE2021 states no fixup circuit at all -- it gives a cost claim
        --     (1905.09749 main.tex:595) and delegates to Gidney 2019 at :583.  Gidney 2019's own
        --     API takes the table as an explicit argument (`DelLookup(lvalue, table, address)`,
        --     Lookup.qs:163-169), so the slice is structurally unlosable there.  We lost it.
        --
        --     Row layout: `row = tOff*(W*2^(w/2)) + i*2^(w/2) + l`, decoded by `tbarFamGE`.
        ⨾ forRange "i" n0 (v "W")
            ( cif (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen"))))
                (gc "maskedPhaseFlips"
                  [ div (v "w") n2, sub (v "w") (div (v "w") n2), v "ppLow", v "ppHigh"
                  , add (mul (v "tOff") (mul (v "W") (pow n2 (div (v "w") n2))))
                        (mul (v "i") (pow n2 (div (v "w") n2))) ]) )
        -- (4) release, ONCE, by the paper-faithful X-basis measurement-based uncompute.
        ⨾ gc "powerProductRelease" [div (v "w") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProductRelease" [sub (v "w") (div (v "w") n2)
                                   , add (v "addrBase") (div (v "w") n2), v "ppHigh"]
        -- (5) return the measured output wires to |0>.
        ⨾ forRange "i" n0 (v "W")
            ( cif (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen")))) (X (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen"))))) ) }

    -- GE2021's Bennett read-add-release
    -- THE CONNECTED GIDNEY LOOKUP-ADD (the missing piece).
    --
    -- `babbushLookupAdd` below writes the Babbush read onto the CUCCARO addend (`q+2`, stride 2)
    -- and adds with a Cuccaro adder — connected, but at `2n` Toffoli per add, where the paper
    -- charges `n − 1` (main.tex:1196).  The repo's `loop1BodyPlain` instead writes the Cuccaro
    -- addend and then applies the GIDNEY measured adder, whose triples are at stride 3 — so the
    -- read lands on wires the adder never reads, and `gidneyAdderMeasured (n _q_start)` discards
    -- its base on top of that.  Nothing connected them.
    --
    -- The missing index is derivable from the adder itself, not from any repo function:
    -- `gidneyInterior i` acts on the triple `(3i, 3i+1, 3i+2)` and `finalCxCascade` does
    -- `CX(3i, 3i+1)` — source `3i`, target `3i+1`.  So `3i` is the ADDEND, `3i+1` accumulates,
    -- `3i+2` is the carry ancilla (measured away by `gidneyMeasReverse`).  Hence the Gidney
    -- addend index for word bit `j` is `q + 3j`: posBase `q`, posStride `3`.
    --
    -- `embed q` then places the adder itself at `q`, which the language already supports and
    -- which is the only way to position it, since the gadget's leaf is the literal `CCX(0,1,2)`.
    -- `Circ.feeds` verifies the connection instead of asserting it.
  , { name := "gidneyLookupAddAt", params := ["w","reg","addrBase","ancBase","q","ctrl","tOff","cb"]
    , doc := "CONNECTED: Babbush read onto the GIDNEY addend wires (q+3j), then the measured adder at q"
      -- `ctrl` is a PARAMETER, not the hardcoded wire 0 it used to be.  Two reasons, both found
      -- by running the circuit rather than inspecting it: (a) the unary-iteration tree is gated on
      -- `ctrl`, so from |0…0⟩ a `ctrl` that is never set means the lookup writes NOTHING — the
      -- read is silently a no-op; (b) at `q = 0` wire 0 IS the first addend wire, so hardcoding
      -- `ctrl = 0` also aliased the control onto the data.  The caller must hold `ctrl` at |1⟩ for
      -- an unconditional lookup.
    , body := gc "unaryQROM"
                [ v "w", v "reg", v "addrBase", v "ancBase", v "q", n3, v "ctrl", n0
                , v "tOff", v "cb" ]
              ⨾ Circ.embed (v "q") (gc "gidneyAddMeasured" [v "reg", v "cb"]) }

  , { name := "babbushLookupAdd", params := ["w","W","bits","addrBase","ancBase","q","ctrl","tOff","cb"]
    , doc := "QROM onto the Cuccaro addend (q+2j+2), Cuccaro add, then measure-release"
      -- `tOff` selects WHICH table row family this lookup reads.  Without it the gadget reads
      -- row 0 always, so every window of every multiply-add would read the same table -- the
      -- `tOff = 0` defect again.  GE2021's `modExpAt` needs `Tfam m k` per window.
      -- `tOff = 0` reproduces the previous behaviour, so the existing weld still holds.
    , body := gc "unaryQROM" [ v "w", v "W", v "addrBase", v "ancBase"
                             , add (v "q") n2, n2, v "ctrl", n0, v "tOff", v "cb" ]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "mzDescending" [v "W", add (v "q") n2, n2, v "cb"] }

  , { name := "contigWindowAddStep"
    , params := ["w","bits","dlogBase","addBase","ancBase","addrBase","yBase","j","tOff","cb"]
    , doc := "Gidney-2025 loop1 step: copy ; QROM ; relocated add ; release addend ; uncopy"
    , body := gc "copyWindowTo" [v "w", v "yBase", v "j", v "addrBase"]
                ⨾ gc "unaryQROM"
                    [v "w", v "bits", v "addrBase", v "ancBase", v "addBase", n1, n0, n0, v "tOff", v "cb"]
                ⨾ gc "relocAdder" [v "bits", v "dlogBase", v "addBase"]
                ⨾ gc "mzDescending" [v "bits", v "addBase", n1, v "cb"]
                ⨾ gc "copyWindowTo" [v "w", v "yBase", v "j", v "addrBase"] }

    -- Gidney-2025 loop1 ROW: seqAll over the window steps, window j reading table family j.
  , { name := "rowLoop1", params := ["w","bits","dlogBase","addBase","ancBase","addrBase","yBase","numWin","tBase","cb"]
    , doc := "seqAll ((range numWin).map (contigWindowAddStep .. (Tfam j) j))"
    , body := forRange "j" n0 (v "numWin")
                (gc "contigWindowAddStep"
                  [ v "w", v "bits", v "dlogBase", v "addBase", v "ancBase", v "addrBase"
                  , v "yBase", v "j", add (v "tBase") (mul (v "j") (pow n2 (v "w"))), v "cb" ]) }

    -- Gidney-2025 loop2: contiguous prepConst / prepMasked over the addend block.
  , { name := "cPrepConst", params := ["addBase","c","n"]
    , body := forRange "i" n0 (v "n")
                (ite (bitOf (v "c") (v "i")) (X (add (v "addBase") (v "i"))) skip) }

  , { name := "cPrepMasked", params := ["ctrlIdx","addBase","c","n"]
    , body := forRange "i" n0 (v "n")
                (ite (bitOf (v "c") (v "i"))
                  (CX (v "ctrlIdx") (add (v "addBase") (v "i"))) skip) }

  , { name := "contigSubConst", params := ["dlogBase","addBase","n","c"]
    , doc := "two's-complement subtract of c from the low n+1 contiguous bits"
    , body := gc "cPrepConst" [v "addBase", sub (pow n2 (add (v "n") n1)) (v "c"), add (v "n") n1]
                ⨾ gc "relocAdder" [add (v "n") n1, v "dlogBase", v "addBase"]
                ⨾ gc "cPrepConst" [v "addBase", sub (pow n2 (add (v "n") n1)) (v "c"), add (v "n") n1] }

  , { name := "contigGatedAddBack", params := ["dlogBase","addBase","n","c"]
    , doc := "add c back into the low n bits, gated on Q_dlog bit n"
    , body := gc "cPrepMasked" [add (v "dlogBase") (v "n"), v "addBase", v "c", v "n"]
                ⨾ gc "relocAdder" [v "n", v "dlogBase", v "addBase"]
                ⨾ gc "cPrepMasked" [add (v "dlogBase") (v "n"), v "addBase", v "c", v "n"] }

  , { name := "contigCompressStep", params := ["dlogBase","addBase","nlow","p","n"]
    , body := gc "contigSubConst"
                [ v "dlogBase", v "addBase", v "n"
                , mul (sub (v "p") n1) (pow n2 (sub (v "n") (v "nlow"))) ]
                ⨾ gc "contigGatedAddBack"
                [ v "dlogBase", v "addBase", v "n"
                , mul (sub (v "p") n1) (pow n2 (sub (v "n") (v "nlow"))) ] }

    -- GE2021's OTHER QROM: the X-flip enumeration lookup (not the AND tree).  Layout is the
    -- fixed unary-lookup frame: ctrl = 0, address bit i at 1+2i, AND-ancilla i at 1+2i+1.
  , { name := "prefixAndStep", params := ["i"]
    , doc := "CCX(parent, addr i, and i); parent = ctrl at i=0 else and (i-1)"
    , body := ite (nz (v "i"))
                (CCX (add (add n1 (mul n2 (sub (v "i") n1))) n1)
                     (add n1 (mul n2 (v "i")))
                     (add (add n1 (mul n2 (v "i"))) n1))
                (CCX n0 n1 n2) }

  , { name := "prefixAndCascade", params := ["n"]
    , doc := "step 0, 1, .., n-1 (ascending)"
    , body := forRange "i" n0 (v "n") (gc "prefixAndStep" [v "i"]) }

  , { name := "prefixAndUncompute", params := ["n"]
    , doc := "step n-1, n-2, .., 0 (descending)"
    , body := forRange "i" n0 (v "n") (gc "prefixAndStep" [sub (sub (v "n") n1) (v "i")]) }

  , { name := "addrFlipsX", params := ["w","val"]
    , doc := "X on address wires where val has a 0 bit; x_gates_from_indices reverses the list"
    , body := forRange "i" n0 (v "w")
                (ite (bitOf (v "val") (sub (sub (v "w") n1) (v "i")))
                  skip
                  (X (add n1 (mul n2 (sub (sub (v "w") n1) (v "i")))))) }

  , { name := "wordCnotsRev", params := ["W","posBase","posStride","ctrl","val"]
    , doc := "CX ctrl -> pos j for each set bit j of val, DESCENDING (cx_gates_from_indices)"
    , body := forRange "j" n0 (v "W")
                (ite (bitOf (v "val") (sub (sub (v "W") n1) (v "j")))
                  (CX (v "ctrl")
                      (add (v "posBase")
                           (mul (v "posStride") (sub (sub (v "W") n1) (v "j"))))) skip) }

  , { name := "unaryLookupIter", params := ["w","W","posBase","posStride","val","tOff"]
    , doc := "flips ; cascade ; word CNOTs ; uncompute ; flips"
    , body := gc "addrFlipsX" [v "w", v "val"]
                ⨾ gc "prefixAndCascade" [v "w"]
                ⨾ gc "wordCnotsRev" [ v "W", v "posBase", v "posStride"
                                      , mul n2 (v "w")
                                      , idx "T" (add (v "tOff") (v "val")) ]
                ⨾ gc "prefixAndUncompute" [v "w"]
                ⨾ gc "addrFlipsX" [v "w", v "val"] }

  , { name := "lookupReadAt", params := ["w","W","posBase","posStride","tOff"]
    , doc := "enumerate every address value; unary_lookup_multi_iteration runs them BACKWARDS"
    , body := forRange "u" n0 (pow n2 (v "w"))
                (gc "unaryLookupIter"
                  [ v "w", v "W", v "posBase", v "posStride"
                  , sub (sub (pow n2 (v "w")) n1) (v "u"), v "tOff" ]) }

    -- GE2021's windowed multiplier over the Cuccaro adder.
  , { name := "copyWindowStrided", params := ["w","yBase","j","addrBase","addrStride"]
    , doc := "copyWindow: y window j into the address register (address stride 2)"
    , body := forRange "i" n0 (v "w")
                (CX (add (add (v "yBase") (mul (v "j") (v "w"))) (v "i"))
                    (add (v "addrBase") (mul (v "addrStride") (v "i")))) }

  , { name := "lookupAddAt", params := ["w","W","bits","qStart","tOff"]
    , doc := "lookupAddAtOf: read (onto the Cuccaro addend) ; add ; unread"
    , body := gc "lookupReadAt" [v "w", v "W", add (v "qStart") n2, n2, v "tOff"]
                ⨾ gc "cuccaroAdder" [v "bits", v "qStart"]
                ⨾ gc "lookupReadAt" [v "w", v "W", add (v "qStart") n2, n2, v "tOff"] }

  , { name := "windowStep", params := ["w","W","bits","qStart","yBase","j","tOff"]
    , body := gc "copyWindowStrided" [v "w", v "yBase", v "j", n1, n2]
                ⨾ gc "lookupAddAt" [v "w", v "W", v "bits", v "qStart", v "tOff"]
                ⨾ gc "copyWindowStrided" [v "w", v "yBase", v "j", n1, n2] }

  , { name := "accYSwapG", params := ["bits","aBase","aStride","yBase","yStride"]
    , doc := "accYSwap: three CX cascades transposing the accumulator with the y register"
    , body := gc "cxCascade" [v "bits", v "aStride", v "aBase", v "yStride", v "yBase"]
                ⨾ gc "cxCascade" [v "bits", v "yStride", v "yBase", v "aStride", v "aBase"]
                ⨾ gc "cxCascade" [v "bits", v "aStride", v "aBase", v "yStride", v "yBase"] }

  , { name := "copyWindowAt", params := ["w","srcBase","j","aOff"]
    , doc := "copy window j of src into address wires 1+2*(aOff+i)"
    , body := forRange "i" n0 (v "w")
                (CX (add (add (v "srcBase") (mul (v "j") (v "w"))) (v "i"))
                    (add n1 (mul n2 (add (v "aOff") (v "i"))))) }

  , { name := "expWindowStep", params := ["wE","wM","bits","qStart","yBase","eBase","k","j","tOff"]
    , doc := "copy mul-window ; copy exp-window ; lookup-add ; uncopy ; uncopy"
    , body := gc "copyWindowAt" [v "wM", v "yBase", v "j", n0]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "lookupAddAt"
                      [ add (v "wE") (v "wM"), v "bits", v "bits", v "qStart", v "tOff" ]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "copyWindowAt" [v "wM", v "yBase", v "j", n0] }

  , { name := "expWindowPass", params := ["wE","wM","bits","qStart","yBase","eBase","k","numWin","tBase","tSize"]
    , doc := "fold the exponent-window step over the mul-windows, table family per j"
    , body := forRange "j" n0 (v "numWin")
                (gc "expWindowStep"
                  [ v "wE", v "wM", v "bits", v "qStart", v "yBase", v "eBase", v "k", v "j"
                  , add (v "tBase") (mul (v "j") (v "tSize")) ]) }

  , { name := "expWindowInPlace", params := ["wE","wM","bits","numWin","k","span","tSize","tBase"]
    , doc := "one in-place windowed round: forward pass ; acc<->y swap ; uncompute pass"
      -- `tBase` is an OUTER table origin, added to the k-dependent offsets below.  Without it the
      -- family has no table parameter at all, so GE2021's TWO exponent registers would read the
      -- SAME rows -- the `tOff = 0` defect one level up.  The forward and uncompute passes keep
      -- their DISTINCT offsets (2k vs 2k+1 blocks); `tBase = 0` reproduces the welded behaviour
      -- exactly, which is why the existing weld against `windowedExpInPlaceQ` still holds.
    , body :=
        gc "expWindowPass"
          [ v "wE", v "wM", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span")
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span"))
                (mul (v "numWin") (v "wM"))
          , v "k", v "numWin"
          , add (v "tBase") (mul (mul (mul n2 (v "k")) (v "numWin")) (v "tSize"))
          , v "tSize" ]
        ⨾ gc "accYSwapG"
          [ v "bits", add (add n1 (mul n2 (add (v "wE") (v "wM")))) n1, n2
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span"), n1 ]
        ⨾ gc "expWindowPass"
          [ v "wE", v "wM", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span")
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span"))
                (mul (v "numWin") (v "wM"))
          , v "k", v "numWin"
          , add (v "tBase") (mul (add (mul n2 (v "k")) n1) (mul (v "numWin") (v "tSize")))
          , v "tSize" ] }

  , { name := "windowedExpInPlace", params := ["wE","wM","bits","numWin","nE","span","tSize","tBase"]
    , doc := "windowedExpInPlaceQ: the nE-fold chain of in-place quantum-selected rounds"
    , body := forRange "k" n0 (v "nE")
                (gc "expWindowInPlace"
                  [ v "wE", v "wM", v "bits", v "numWin", v "k", v "span", v "tSize"
                  , v "tBase" ]) }

  , { name := "windowedMul", params := ["w","W","bits","qStart","yBase","numWin","tSize"]
    , doc := "windowedMulOf: a fold of window steps, window j reading table family j"
    , body := forRange "j" n0 (v "numWin")
                (gc "windowStep"
                  [ v "w", v "W", v "bits", v "qStart", v "yBase", v "j"
                  , mul (v "j") (v "tSize") ]) }

    -- Gidney-2025 loop4: lookup-SUBTRACT (via the complement table) then a modular reduce.
  , { name := "contigReduceGate", params := ["accBase","addBase","flagPos","n","trunc","cb"]
    , doc := "copy the borrow bit to the flag ; masked add-back of trunc ; release the flag"
    , body := CX (add (v "accBase") (v "n")) (v "flagPos")
                ⨾ gc "cPrepMasked" [v "flagPos", v "addBase", v "trunc", add (v "n") n1]
                ⨾ gc "relocAdder" [add (v "n") n1, v "accBase", v "addBase"]
                ⨾ gc "cPrepMasked" [v "flagPos", v "addBase", v "trunc", add (v "n") n1]
                ⨾ Circ.mz (v "flagPos") }

  , { name := "contigLookupSubStep"
    , params := ["w4","n","accBase","addBase","ancBase","addrBase","residBase","flagPos","trunc","j","tOff","cb"]
    , doc := "one loop4 window: windowed add of the COMPLEMENT table, then the reduce gate"
    , body := gc "contigWindowAddStep"
                [ v "w4", add (v "n") n1, v "accBase", v "addBase", v "ancBase"
                , v "addrBase", v "residBase", v "j", v "tOff", v "cb" ]
                ⨾ gc "contigReduceGate"
                [ v "accBase", v "addBase", v "flagPos", v "n", v "trunc", v "cb" ] }

  , { name := "rowLoop4"
    , params := ["w4","n","accBase","addBase","ancBase","addrBase","residBase","flagPos","trunc","numWin4","tSize","tBase","cb"]
    , doc := "seqAll over the loop4 windows, window j reading table family j"
    , body := forRange "j" n0 (v "numWin4")
                (gc "contigLookupSubStep"
                  [ v "w4", v "n", v "accBase", v "addBase", v "ancBase", v "addrBase"
                  , v "residBase", v "flagPos", v "trunc", v "j"
                  , add (v "tBase") (mul (v "j") (v "tSize")), v "cb" ]) }

    -- ============================================================================
    -- THE COSET / RUNWAY PREP, AS AN ACTUAL CIRCUIT FROM |0..0>.
    --
    -- Target (Zalka/Gidney):  cosetState dim N cm k = (1/sqrt 2^cm) * sum_{j<2^cm} |k + j*N>.
    --
    -- The repo builds this with `cosetStatePrep = npar_H cm ; permGate (prepPerm ..)`, where
    -- `permGate` is Mathlib's GENERIC `Equiv.Perm.swapFactors` decomposition of a permutation
    -- of `Fin (2^(cm+rest))`.  That is correct but (a) noncomputable and (b) up to
    -- `2^(cm+rest) - 1` transpositions -- about 2^2048 gates at GE2021 scale -- and NO resource
    -- theorem exists for it (checked: no tcount/toffoli lemma anywhere, and no prep term in the
    -- GE2021 ledger).
    --
    -- Written as an actual circuit it is cheap, because k + j*N is an in-place affine map and
    -- RSA's N is ODD, hence invertible mod 2^bits:
    --     H^cm on the low cm wires        -> sum_j |j>
    --     in-place multiply by N          -> sum_j |j*N>
    --     add the constant k              -> sum_j |k + j*N>
    -- The in-place multiply is the repo's own compute ; swap ; uncompute-with-inverse pattern.
  , { name := "ctrlAddConst", params := ["bits","c","ctrlIdx","accBase","addBase"]
    , doc := "acc += c iff ctrlIdx: masked load ; relocated add ; unload"
    , body := gc "cPrepMasked" [v "ctrlIdx", v "addBase", v "c", v "bits"]
                ⨾ gc "relocAdder" [v "bits", v "accBase", v "addBase"]
                ⨾ gc "cPrepMasked" [v "ctrlIdx", v "addBase", v "c", v "bits"] }

  , { name := "addConstInto", params := ["bits","c","accBase","addBase"]
    , doc := "acc += c (unconditional): load ; relocated add ; unload"
    , body := gc "cPrepConst" [v "addBase", v "c", v "bits"]
                ⨾ gc "relocAdder" [v "bits", v "accBase", v "addBase"]
                ⨾ gc "cPrepConst" [v "addBase", v "c", v "bits"] }

  , { name := "mulAccConst", params := ["bits","c","srcBase","accBase","addBase"]
    , doc := "acc += c * src  (shift-and-add over the source bits)"
    , body := forRange "i" n0 (v "bits")
                (gc "ctrlAddConst"
                  [ v "bits", mod (mul (v "c") (pow n2 (v "i"))) (pow n2 (v "bits"))
                  , add (v "srcBase") (v "i"), v "accBase", v "addBase" ]) }

  , { name := "mulInPlaceConst", params := ["bits","c","cinv","regBase","accBase","addBase"]
    , doc := "reg := c * reg mod 2^bits, in place (needs c odd): compute ; swap ; uncompute"
    , body := gc "mulAccConst" [v "bits", v "c", v "regBase", v "accBase", v "addBase"]
                ⨾ gc "accYSwapG" [v "bits", v "regBase", n1, v "accBase", n1]
                ⨾ gc "mulAccConst"
                      [ v "bits", mod (sub (pow n2 (v "bits")) (v "cinv")) (pow n2 (v "bits"))
                      , v "regBase", v "accBase", v "addBase" ] }

  , { name := "cosetPrepFromZero", params := ["bits","cm","N","Ninv","k","regBase","accBase","addBase"]
    , doc := "|0..0> -> (1/sqrt 2^cm) sum_{j<2^cm} |k + j*N>  -- the runway prep, as a circuit"
    , body := gc "hadamards" [v "regBase", v "cm"]
                ⨾ gc "mulInPlaceConst"
                      [ v "bits", v "N", v "Ninv", v "regBase", v "accBase", v "addBase" ]
                ⨾ gc "addConstInto" [v "bits", v "k", v "regBase", v "addBase"] }

    -- loop3: the per-prime windowed modular exponentiation `pow(g_i, Q_dlog, p)`.
    -- STRUCTURALLY a windowed accumulate like loop1, but the repo's object is
    -- `rowLoop3QuantumModPE = measWindowedExpModPE ..`, which we have NOT transcribed.
    -- So this gadget is the right SHAPE but is NOT welded -- flagged, not claimed.
  , { name := "rowLoop3", params := ["w","bits","dlogBase","addBase","ancBase","addrBase","yBase","numWin","cb"]
    , doc := "loop3 (NOT WELDED): windowed modexp mod p, same window-step shape as loop1"
    , body := forRange "j" n0 (v "numWin")
                (gc "contigWindowAddStep"
                  [ v "w", v "bits", v "dlogBase", v "addBase", v "ancBase", v "addrBase"
                  , v "yBase", v "j", mul (v "j") (pow n2 (v "w")), v "cb" ]) }

    -- ================= Gidney-2025 loop3: the measured mod-p windowed modexp =================
    -- Chain (repo): rowLoop3QuantumModPE = measWindowedExpModPE
    --   = fold_k measExpWindowModPInPlaceOfE
    --   = pass(Tfwd) ; accYSwap cuccaroAdder ; pass(Tinv)
    --   pass = fold_j measExpWindowModPStepOf = measExpWindowModNStepOf
    --        = copyWindowAt(wM,y,j,0) ; copyWindowAt(wE,e,k,wM) ; measModNLookupAddStep
    --        ; copyWindowAt(wE,e,k,wM) ; copyWindowAt(wM,y,j,0)
  , { name := "cucPrepConstRead", params := ["bits","q","c"]
    , doc := "cuccaro_prepareConstRead: X on read wires q+2i+2 where c has a bit"
    , body := forRange "i" n0 (v "bits")
                (ite (bitOf (v "c") (v "i"))
                  (X (add (add (v "q") (mul n2 (v "i"))) n2)) skip) }

  , { name := "sqirPrepMaskedRead", params := ["bits","q","c","flagPos"]
    , doc := "sqir_prepareMaskedConstRead: CX flag -> q+2i+2 where c has a bit"
    , body := forRange "i" n0 (v "bits")
                (ite (bitOf (v "c") (v "i"))
                  (CX (v "flagPos") (add (add (v "q") (mul n2 (v "i"))) n2)) skip) }

  , { name := "cuccaroMAJinv", params := ["a","b","c"]
    , doc := "MAJ_inv a b c = CCX a b c ; CX c a ; CX c b"
    , body := CCX (v "a") (v "b") (v "c") ⨾ CX (v "c") (v "a") ⨾ CX (v "c") (v "b") }

  , { name := "cuccaroMajChainInv", params := ["n","q"]
    , doc := "MAJ_inv on the triple at q+2(n-1-k), DESCENDING (repo recurses tail-first)"
    , body := forRange "k" n0 (v "n")
                (gc "cuccaroMAJinv"
                  [ add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))
                  , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n1
                  , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n2 ]) }

  , { name := "targetComplement", params := ["bits","q"]
    , doc := "X on every target wire q+2i+1, ascending"
    , body := forRange "i" n0 (v "bits") (X (add (add (v "q") (mul n2 (v "i"))) n1)) }

  , { name := "sqirCompareConst", params := ["bits","q","N","flagPos"]
    , doc := "sqir_style_compareConst_candidate"
    , body := gc "cucPrepConstRead" [v "bits", v "q", sub (pow n2 (v "bits")) (v "N")]
                ⨾ gc "cuccaroMajChain" [v "bits", v "q"]
                ⨾ CX (add (v "q") (mul n2 (v "bits"))) (v "flagPos")
                ⨾ gc "cuccaroMajChainInv" [v "bits", v "q"]
                ⨾ gc "cucPrepConstRead" [v "bits", v "q", sub (pow n2 (v "bits")) (v "N")] }

  , { name := "sqirCondAddConst", params := ["bits","q","N","flagPos"]
    , doc := "sqir_conditionalAddConstGate: masked read ; cuccaro add ; masked read"
    , body := gc "sqirPrepMaskedRead" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "sqirPrepMaskedRead" [v "bits", v "q", v "N", v "flagPos"] }

  , { name := "modNReduceFlag", params := ["bits","q","N","flagPos"]
    , doc := "compare vs N into the flag, then conditional subtract of N"
    , body := gc "sqirCompareConst" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "sqirCondAddConst"
                      [ v "bits", v "q", sub (pow n2 (v "bits")) (v "N"), v "flagPos" ] }

  , { name := "regCompareXor", params := ["bits","q","flagPos"]
    , body := gc "targetComplement" [v "bits", v "q"]
                ⨾ gc "cuccaroMajChain" [v "bits", v "q"]
                ⨾ CX (add (v "q") (mul n2 (v "bits"))) (v "flagPos")
                ⨾ gc "cuccaroMajChainInv" [v "bits", v "q"]
                ⨾ gc "targetComplement" [v "bits", v "q"] }

  , { name := "measModNLookupAddStep", params := ["w","bits","N","q","flagPos","tOff","cb"]
    , doc := "read ; add ; measure-clear ; mod-N reduce ; read ; compare ; measure-clear"
    , body := gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "mzDescending" [v "bits", add (v "q") n2, n2, v "cb"]
                ⨾ gc "modNReduceFlag" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "regCompareXor" [v "bits", v "q", v "flagPos"]
                ⨾ gc "mzDescending" [v "bits", add (v "q") n2, n2, v "cb"] }

  , { name := "measExpWindowModNStep"
    , params := ["wE","wM","bits","N","q","yBase","eBase","flagPos","k","j","tOff","cb"]
    , body := gc "copyWindowAt" [v "wM", v "yBase", v "j", n0]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "measModNLookupAddStep"
                      [ add (v "wE") (v "wM"), v "bits", v "N", v "q", v "flagPos"
                      , v "tOff", v "cb" ]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "copyWindowAt" [v "wM", v "yBase", v "j", n0] }

  , { name := "measWindowedExpModPPass"
    , params := ["wE","wM","p","bits","q","yBase","eBase","flagPos","k","numWin","tBase","tSize","cb"]
    , body := forRange "j" n0 (v "numWin")
                (gc "measExpWindowModNStep"
                  [ v "wE", v "wM", v "bits", v "p", v "q", v "yBase", v "eBase", v "flagPos"
                  , v "k", v "j", add (v "tBase") (mul (v "j") (v "tSize")), v "cb" ]) }

    -- one in-place round: pass(Tfwd) ; accYSwap cuccaroAdder ; pass(Tinv).
    -- Layout is the repo's: q = 1+2(wE+wM), yBase = q + (2*bits+1),
    -- flagPos = yBase + numWin*wM + numExpWin*wE.
  , { name := "measExpWindowModPInPlace"
    , params := ["wE","wM","p","bits","numWin","numExpWin","eBase","k","tSize","tBase","cb"]
    , body :=
        gc "measWindowedExpModPPass"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (mul (mul n2 (v "k")) (v "numWin")) (v "tSize"))
          , v "tSize", v "cb" ]
        ⨾ gc "accYSwapG"
          [ v "bits", add (add n1 (mul n2 (add (v "wE") (v "wM")))) n1, n2
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1), n1 ]
        ⨾ gc "measWindowedExpModPPass"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (add (mul n2 (v "k")) n1) (mul (v "numWin") (v "tSize")))
          , v "tSize", v "cb" ] }

  , { name := "rowLoop3QuantumModPE"
    , params := ["w3","p","bits","numWin","numExpWin","eBase","tSize","tBase","cb"]
    , doc := "THE loop3 object: the nE-fold chain of in-place mod-p windowed rounds"
    , body := forRange "k" n0 (v "numExpWin")
                (gc "measExpWindowModPInPlace"
                  [ v "w3", v "w3", v "p", v "bits", v "numWin", v "numExpWin", v "eBase"
                  , v "k", v "tSize", v "tBase", v "cb" ]) }

    -- The REVERSIBLE twin of loop3 (`rowLoop3Rev` = measWindowedExpModPERev).  Identical to the
    -- measured chain except the two measure-clears become full reversible un-reads, so the step
    -- has FOUR `lookupReadAt`s.  `unloop3Contig` is `Gate.reverse` of this twin, not of the
    -- measured object -- they are different circuits by construction.
  , { name := "modNLookupAddStep", params := ["w","bits","N","q","flagPos","tOff"]
    , body := gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "modNReduceFlag" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "regCompareXor" [v "bits", v "q", v "flagPos"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"] }

  , { name := "expWindowModNStepRev"
    , params := ["wE","wM","bits","N","q","yBase","eBase","flagPos","k","j","tOff"]
    , body := gc "copyWindowAt" [v "wM", v "yBase", v "j", n0]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "modNLookupAddStep"
                      [ add (v "wE") (v "wM"), v "bits", v "N", v "q", v "flagPos", v "tOff" ]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "copyWindowAt" [v "wM", v "yBase", v "j", n0] }

  , { name := "expModPPassRev"
    , params := ["wE","wM","p","bits","q","yBase","eBase","flagPos","k","numWin","tBase","tSize"]
    , body := forRange "j" n0 (v "numWin")
                (gc "expWindowModNStepRev"
                  [ v "wE", v "wM", v "bits", v "p", v "q", v "yBase", v "eBase", v "flagPos"
                  , v "k", v "j", add (v "tBase") (mul (v "j") (v "tSize")) ]) }

  , { name := "expWindowModPInPlaceRev"
    , params := ["wE","wM","p","bits","numWin","numExpWin","eBase","k","tSize","tBase"]
    , body :=
        gc "expModPPassRev"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (mul (mul n2 (v "k")) (v "numWin")) (v "tSize")), v "tSize" ]
        ⨾ gc "accYSwapG"
          [ v "bits", add (add n1 (mul n2 (add (v "wE") (v "wM")))) n1, n2
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1), n1 ]
        ⨾ gc "expModPPassRev"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (add (mul n2 (v "k")) n1) (mul (v "numWin") (v "tSize"))), v "tSize" ] }

  , { name := "rowLoop3Rev", params := ["w3","p","bits","numWin","numExpWin","eBase","tSize","tBase"]
    , doc := "the reversible twin of loop3; unloop3Contig = Gate.reverse of THIS"
    , body := forRange "k" n0 (v "numExpWin")
                (gc "expWindowModPInPlaceRev"
                  [ v "w3", v "w3", v "p", v "bits", v "numWin", v "numExpWin", v "eBase"
                  , v "k", v "tSize", v "tBase" ]) }

  , { name := "perPrimeBody"
    , params := ["w1","reg","dlogBase","addBase","ancBase","addrBase","yBase","numWin1","tBase1"
                ,"nlow","p"
                ,"w3","bits3","numWin3","numExpWin3","eBase3","tSize3","tBase3"
                ,"w4","n4","accBase","addBase4","ancBase4","addrBase4","srcBase","qResBase"
                ,"flagPos4","trunc","numWin4","tSize4","tBase4","cb"]
    , doc := "the paper's per-prime loop body == the repo's `perPrimeBodyEGate`"
    , body :=
        gc "rowLoop1" [ v "w1", v "reg", v "dlogBase", v "addBase", v "ancBase", v "addrBase"
                      , v "yBase", v "numWin1", v "tBase1", v "cb" ]
        ⨾ gc "rowLoop2" [v "dlogBase", v "addBase", v "reg", v "nlow", v "p"]
        ⨾ gc "rowLoop3QuantumModPE"
            [ v "w3", v "p", v "bits3", v "numWin3", v "numExpWin3", v "eBase3"
            , v "tSize3", v "tBase3", v "cb" ]
        ⨾ gc "copyResidueUp" [mul (v "numWin4") (v "w4"), v "srcBase", v "qResBase"]
        ⨾ gc "rowLoop4"
            [ v "w4", v "n4", v "accBase", v "addBase4", v "ancBase4", v "addrBase4"
            , v "qResBase", v "flagPos4", v "trunc", v "numWin4", v "tSize4", v "tBase4"
            , v "cb" ]
        ⨾ gc "copyResidueUp" [mul (v "numWin4") (v "w4"), v "srcBase", v "qResBase"]
        ⨾ Circ.callRev "rowLoop3Rev"
            [ v "w3", v "p", v "bits3", v "numWin3", v "numExpWin3", v "eBase3"
            , v "tSize3", v "tBase3" ] MapExpr.idM
        ⨾ Circ.callRev "rowLoop2" [v "dlogBase", v "addBase", v "reg", v "nlow", v "p"]
            MapExpr.idM }

  , { name := "copyResidueUp", params := ["W","srcBase","qResBase"]
    , doc := "copyWindowTo W srcBase 0 (qResBase + k) -- lift the residue to the loop4 register"
    , body := forRange "i" n0 (v "W")
                (CX (add (v "srcBase") (v "i")) (add (v "qResBase") (v "i"))) }

    -- The Griffiths-Niu semi-classical QFT stage for ONE exponent bit, INTERLEAVED with the
    -- multiplications and using a single RECYCLED wire.  GE2021 sec. "the QFT can be
    -- implemented semi-classically and interleaved with the controlled modular
    -- multiplications" (main.tex:528); "the exponent qubits must be phased according to
    -- measurements on previous exponent qubits" (main.tex:1013).
  , { name := "scPhaseFromPrior", params := ["eWire","i","Le","recBase"]
    , doc := "classically-controlled Rz into eWire from every RECORDED higher bit"
      -- The control is `recBase + j`, the RECORD WIRE of exponent bit `j` -- not a classical slot
      -- index.  On a recycled wire there is no other way: bit `j` was measured on `eWire`, which
      -- has since been reset, so the outcome exists only where `mzRecord` copied it.
    , body := forRange "t" n0 (sub (sub (v "Le") n1) (v "i"))
                (Circ.cphaseC (add (v "recBase") (sub (sub (v "Le") n1) (v "t")))
                              (v "eWire")
                              (sub (sub (sub (v "Le") n1) (v "t")) (v "i"))) }

  , { name := "scRecycledStage", params := ["eWire","i","Le","recBase"]
    , doc := "phase from RECORDED bits ; H ; measure-record-reset (the wire is recycled)"
      -- Three things have to hold at once here, and only the first was true before.
      --
      -- (1) The read must RESET.  `eWire` is the single recycled exponent wire and the next stage
      --     starts with `H` on it; a bare `measure` leaves it collapsed, so later stages would
      --     prepare `H|1>` half the time.
      -- (2) The outcome must SURVIVE the reset.  `scPhaseFromPrior` phases this bit by every
      --     already-measured HIGHER bit -- but those bits were on THIS SAME WIRE, which has since
      --     been reset and reused.  Nothing remembers them.  `Com` has no classical memory, so
      --     the only place an outcome can live is another wire.
      -- (3) The feed-forward must READ that wire.  `cif c` lowers to `Com.meas c`, i.e. it
      --     measures wire `c`; with `c` a bare slot index it measures whatever data wire sits
      --     there.  So `recBase + j` must be a real, distinct record wire.
      --
      -- `mzRecord` does (1) and (2) together -- measure, and on outcome 1 copy to `recBase+i`
      -- and flip back -- and naming the parameter `recBase` rather than `cb` makes (3) the
      -- caller's stated obligation instead of an accident.
    , body := gc "scPhaseFromPrior" [v "eWire", v "i", v "Le", v "recBase"]
                ⨾ H (v "eWire")
                ⨾ Circ.mzRecord (v "eWire") (add (v "recBase") (v "i")) }

  , { name := "rowLoop2", params := ["dlogBase","addBase","bits","nlow","p"]
    , doc := "fold contigCompressStep over n from bits-1 DOWN to nlow"
    , body := forRange "t" n0 (sub (v "bits") (v "nlow"))
                (gc "contigCompressStep"
                  [ v "dlogBase", v "addBase", v "nlow", v "p"
                  , sub (sub (v "bits") n1) (v "t") ]) }
  ]

/-! ## §3. GE2021 — Ekera-Hastad order finding (20M noisy qubits)

Two exponent registers of variable per-window widths.  The widths and the register offsets are
ARRAY PARAMETERS (`w[·]`, `off[·]`) — a prefix sum is just another array supplied by the
environment, which is why no summation operator is needed in the language. -/

/- **GE2021 -- Ekera-Hastad order finding with an interleaved, recycled semi-classical QFT.**

    main.tex:478  two exponents of lengths 2m and m
    main.tex:485  each register initialized to a uniform superposition
    main.tex:528  "the QFT can be implemented semi-classically and interleaved with the
                   controlled modular multiplications"
    main.tex:1013 "the exponent qubits must be phased according to measurements on previous
                   exponent qubits"
    main.tex:572/608  the exponent qubits are recycled -- only O(lg n) are live at a time

    So the exponent register is not held whole and QFT'd at the end.  One recycled wire per
    register is prepared in |+>, used as the control for its multiplication round, phased from
    the already-measured higher bits, then H'd and measured.  That recycling is what buys the
    20M-qubit figure, so a trailing-QFT version would misrepresent the paper's headline claim.
    The multiplications are uncontrolled and per window, with the exponent entering the lookups
    as address qubits (main.tex:590, :1015, Fig. 2).

    The Griffiths-Niu stage gadgets (`scPhaseFromPrior`, `scRecycledStage`) are the paper's
    semi-classical recycled read (main.tex:528/1013); they record each outcome on its own wire
    via `Circ.mzRecord`, so the reset does not destroy it. -/

/-! ## §4. No top-level programs

This file holds the gadget library only, with no top-level Gidney 2025 or GE2021 program.  A
top-level program must meet the acceptance criterion in `Gidney2025PaperCost.lean`: the paper's
own tbl:subroutine-tallies, evaluated at the paper's parameters. -/

end FormalRV.Shor.Program.GidneyPrograms
