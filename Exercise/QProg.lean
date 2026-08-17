/-
  Exercise.QProg — THE `.qprog` SURFACE SYNTAX: a parser for `Circ.pretty`'s output.
  ══════════════════════════════════════════════════════════════════════════════════
  Programs are STORED as `.qprog` text (`Exercise/programs/*.qprog`) in exactly the format
  `Circ.pretty` renders, and PARSED back by `parse` below.  The round-trip contract, pinned by
  `#guard`s in `Exercise/Programs.lean`:      parse (pretty p) = .ok p
  for every stored program (with its prim vocabulary).

  ⚠ THE FORMAT IS LOSSY IN FOUR KNOWN PLACES — the parser's conventions, stated up front:
    1. `.prim` and `.call` render identically as `name(args)`.  `parse` takes a `prims` list;
       names on it become `.prim`, all others `.call`.
    2. `.forRange` and `.forRangeH` render identically (`for v in lo ..< hi do`).  `parse`
       yields `.forRange` canonically — the repo proved the two have the same channel, unitary,
       cost and wires; a program whose IDENTITY depends on the `H`-spelling cannot live in
       `.qprog` form.
    3. `.skip` renders as nothing.  An empty block is a PARSE ERROR (the zero-trip vacuity
       lesson: silence must never denote a program).
    4. `a + (b − c)` renders as `a+b-c`, which re-associates on parse.  Stored ASTs therefore
       use the LEFT-ASSOCIATED normal form; the round-trip guard is what enforces it.

  The elaborator `qprogFile% "path"` embeds a file's text at COMPILE TIME (path relative to the
  package root, where `lake` runs).  ⚠ Lake does not track the `.qprog` as a dependency: after
  editing one, touch the importing `.lean` file.  The round-trip `#guard`s make silent drift a
  BUILD FAILURE, not a mystery.
-/
import FormalRV.Shor.Program.GateLang
import Lean

namespace Exercise.QProg

open FormalRV.Shor.Program.GateLang (GExpr GPred Circ)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1 Expression parser — the exact `GExpr.prettyP` grammar

    expr   := term  (('+' | '-') term)*                 (