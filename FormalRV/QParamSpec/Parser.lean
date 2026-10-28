import FormalRV.QParamSpec.Parser.Declarations
import FormalRV.QParamSpec.Parser.Expressions
import FormalRV.QParamSpec.Parser.StatementsAndFile
import FormalRV.QParamSpec.Parser.DeclarationChecks
import FormalRV.QParamSpec.Parser.RecordBand

/-!
# Parser for the `.prog` surface syntax

This module is the one concrete syntax of `Circ`: it parses `.prog` text directly into `Circ` and
`GadgetDef`s, with no intermediate AST. It reads the declarations of a file (`GadgetDecl`, `ProgramDecl`,
`ProgFile`), expands `define` as a macro, and parses index expressions (`parseExpr`), spec propositions
(`parseSProp`), predicates (`parsePred`), wire maps, statements and whole files with their `spec` blocks
and `define` declarations. Its declaration checks make the `q:` and `c:` widths and call names binding,
so a violation is a parse error.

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

Every call resolves against the file's own `gadget` blocks at the declared arity
(`Err.unknownGadget`, `Err.gadgetArity`); no body has more measurement sites than its `c:` declares
(`Err.tooManyRecords`); every wire expression is compared with the enclosing `q:`, decided when both
are closed and returned as an obligation otherwise, never assumed.

## Parts

`Declarations` holds the string helpers, the declarations a file carries and the refusal type.
`Expressions` holds the `define` macro and the parsers of expressions, spec propositions,
predicates and wire maps. `StatementsAndFile` parses statements, headers, `spec` and `define`
declarations, `assumes`/`ensures` lines and whole files. `DeclarationChecks` holds the declaration checks and the
record base across calls. `RecordBand` holds the record band across calls, `checkFile`,
`parseChecked` and `seq` normalisation.
-/
