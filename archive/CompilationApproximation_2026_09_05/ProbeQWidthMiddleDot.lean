import FormalRV.QParamSpecPPM.SpecParse

/-! Read-only probe isolating one hypothesis: `parseQWidth` is the only expression reader in the
`.qppm` path that does not normalise the renderer's `·` to `*`, so a machine-rendered program
header whose qubit width contains a multiplication is refused. Nothing is changed here. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeQWidthMiddleDot

open FormalRV.QParamSpec.QParamSpec

private def pc : Parser.PCtx := {}

/-- The actual `MeasAdder.qppm` header, verbatim (renderer spelling, with `·`). -/
private def rendered : String := "program[q: 3·n, c: 3·n+n]:"

/-- The same header with the multiplication spelled `*`. -/
private def starred : String := "program[q: 3*n, c: 3*n+n]:"

/-- A header with no multiplication at all, as DJ/Grover/Lookup/Pauli have. -/
private def noMult : String := "program[q: rec+n, c: rec+n+n]:"

private def readable (s : String) : Bool :=
  (Parser.parseQWidth pc "program" [s]).isSome

#eval IO.println s!"rendered  (dot) readable = {readable rendered}"
#eval IO.println s!"starred   (*)   readable = {readable starred}"
#eval IO.println s!"no-mult         readable = {readable noMult}"
#eval IO.println s!"normOps applied readable = {readable (FormalRV.QParamSpecPPM.SpecParse.normOps rendered)}"
#eval IO.println s!"normOps rendered = {FormalRV.QParamSpecPPM.SpecParse.normOps rendered}"

end FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeQWidthMiddleDot
