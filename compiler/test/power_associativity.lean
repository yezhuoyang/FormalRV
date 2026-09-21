import FormalRV.QParamPPM.Parser

/- Runtime compatibility controls for the shared, partial program-expression reader.
Kernel-checked raw-file equations live in CompilerExport.PowerAssociativity. -/
open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang

#eval show IO Unit from do
  for (text, expected) in [("2^3^2", 512), ("(2^3)^2", 64), ("2^(3^2)", 512),
      ("2^(3)^(2)", 512), ("2*3^2", 18), ("2^3*2", 16), ("20-3-2", 15),
      ("64/4/2", 8), ("(if 1 < 2 then 2 else 3)^3^2", 512)] do
    let .ok expr := Parser.parseExpr text
      | throw (IO.userError ("power expression refused: " ++ text))
    unless expr.eval [] [] = expected do
      throw (IO.userError ("wrong power value: " ++ text))
  let .ok symbolic := Parser.parseExpr "a^b^c"
    | throw (IO.userError "symbolic power refused")
  unless symbolic = GExpr.pow (.var "a") (.pow (.var "b") (.var "c")) do
    throw (IO.userError "wrong symbolic association")
  for text in ["2^", "^2", "2^^3", "2^(3"] do
    match Parser.parseExpr text with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError ("malformed power accepted: " ++ text))
  IO.println "Lean source powers: right association, explicit grouping and precedence checked"
