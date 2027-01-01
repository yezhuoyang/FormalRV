import FormalRV.QParamSpec.Parser.Declarations
import FormalRV.QParamSpec.Parser.Expressions
import FormalRV.QParamSpec.Parser.StatementsAndSpecs
import FormalRV.QParamSpec.Parser.FileAndChecks

/-!
# Parser for the `.prog` surface syntax

This module is the one concrete syntax of `Circ`: it parses `.prog` text directly into `Circ` and
`GadgetDef`s, with no intermediate AST. It reads the declarations of a file (`GadgetDecl`,
`ProgramDecl`, `ProgFile`), index expressions (`parseExpr`), spec propositions (`parseSProp`),
predicates (`parsePred`), wire maps, statements and whole files with their `spec` blocks. Its checks
make the `q:` and `c:` widths and the names binding, so a violation is a parse error.

It accepts the programs that the compiler accepts and gives them the same meaning
(`FormalRV/QParamSpec/QParam/GRAMMAR.md` §9), except that it refuses `uncompute` of a gadget that
contains an `Rz`.

## The canonical path

There is no surface type and no elaboration step between text and `Circ`, so every `.prog` program
travels one path: `Circ`, instantiated, then `Circ.toBaseCom` to `BaseCom`, then `c_eval`. Consumers
enter through `parseChecked`, which is `parseFile` followed by `checkFile`.

## Statement forms (§5)

- Loops: `for lo <= v < hi:` (`Circ.forRange`), `for lo <= v < hi headfirst:` (`Circ.forRangeH`) and
  `for hi > v >= 0:` (`Circ.forRangeDown`); both bounds are always written. The head-first and
  descending forms exist because the shared gadgets of `Shor/Program/Gadgets.lean` (`majChain`,
  `majChainInv`, `umaChainRev`) are built from them.
- `if p:` / `if not p:`, with an optional `else:`, is the compile-time conditional; `when c[k]:` is
  the runtime branch on a classical register slot; `ctrl q:` is quantum control.
- Every gadget call carries a placement, `g(args) @ map(margs)` (`@ id()` for the identity), and a
  pure `@ shift(b)` desugars to `Circ.embed`. Reversal exists only on a call,
  `uncompute g(args) @ m(args)`; an `inv:` block and a placed block are refused.
- `measure q -> c[k]` writes both the measured qubit and the record slot.
- `Rz(q, k)` takes the depth `k`; the phase `exp(−iπ/2^k)` is documentation, not syntax.

## What `checkFile` decides (§7)

Every call names a `gadget` of the file, with as many arguments as it has formals
(`Err.unknownGadget`, `Err.gadgetArity`); every name is a parameter, a formal or a loop variable
(`Err.freeName`); no wire and no record slot lies outside the declared register at every size
(`Err.wireOutOfWidth`, `Err.slotOutOfWidth`); no slot is written twice (`Err.slotWrittenTwice`,
`Err.slotWrittenInEveryRound`); a gadget that uses records takes one base for them
(`Err.recordAtFixedSlot`, `Err.recBaseAmbiguous`). A wire or a slot that is outside its register
only for some parameters is not reported.

## Parts

`Declarations` holds the string helpers, the declarations a file carries and the refusal type.
`Expressions` holds the parsers of expressions, spec propositions, predicates and wire maps, and the
renaming of loop variables. `StatementsAndSpecs` parses statements, headers, `spec` blocks and
`assumes`/`ensures` lines. `FileAndChecks` holds `parseFile`, the checks, the record base across
calls, `checkFile`, `parseChecked` and `seq` normalisation. `Fixtures` holds small programs with the
result that the reader must give.
-/
