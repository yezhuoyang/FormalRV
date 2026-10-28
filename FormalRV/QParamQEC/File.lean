import FormalRV.QParamQEC.File.Declarations
import FormalRV.QParamQEC.File.Addresses
import FormalRV.QParamQEC.File.Checks
import FormalRV.QParamQEC.File.Reader
import FormalRV.QParamQEC.File.FileReader
import FormalRV.QParamQEC.File.Pins

/-!
# The parametric `.qec` reader

Text in, a `QECProg` out, with loops kept as loops. `ParserProgram.parseProgram` reads a `.qec`
into a flat `List QECStmt`, which cannot reach the cost columns of `Kernel/Resource.lean`
(`progCycles`, `progMerges`, `progMagic`, ...), each with an exact loop arm over `forRange`; this
reader (`parseQecSource`, `parseQecFile`) produces a `QECProg` that does.

`QECProg` gains no constructors. `if g:` is a `forRange` over a 0/1 bound, an Iverson bracket in
`IdxExpr` arithmetic, so `cost (if g: A) = g * cost A`; a gadget call `g(e₁,…,e_k)` is `k` nested
one-trip `forRange`s binding the formals under `k` more that snapshot the arguments, so its cost
is the cost of its body with the formals bound. A new constructor would leave every
`ShorD25.Column` instance unconstrained on that arm. Desugared binders are named `#g<line>`,
`#a<line>$<k>`, ...; `clean` strips everything from `#` to the end of a line, so no source line
can name one.

Under a loop, `c:`/`anc:` totals and address ranges are `IdxExpr`s, and normalising two of them to
compare them is unsound (`.sub` is truncated), so those checks are done by evaluation at the
file's declared `witness` points, of which a file must declare at least one.

The parts, in order: `Declarations` (the splitter, stabilizer declarations, typed registers),
`Addresses` (symbolic addresses, ranges, control flow, the file record, witness points, families
and register bases), `Checks` (the obligations checked at witness points, and the parallel seam's
physical support), `Reader` (line readers, the reader's state, leaf statements, the block
reader), `FileReader` (the top-level reader, `resolve`, the `resource` obligation), `Pins` (the
`#guard` pins).
-/
