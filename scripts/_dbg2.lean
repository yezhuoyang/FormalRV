import FormalRV.QParamSpec.Parser
open FormalRV.Shor.Program.GateLang
open Exercise.Parser

def prodSrc : String :=
  "params n\nmap id()(i) = i\n\ngadget prod[q: tb+3*wd, c: mb+st*wd](mb, st, wd, tb):\n  for 0 <= b < wd:\n    measure tb + 3*b -> c[mb + st*b]\n    when c[mb + st*b]:\n      X(tb + 3*b)\n"

def main : IO Unit := do
  match parseFile prodSrc with
  | .error e => IO.eprintln s!"parse error {e}"
  | .ok f =>
      for d in f.gadgets do
        IO.eprintln s!"{d.name} body:\n{repr d.body}"
        IO.eprintln s!"  recWrites = {(recWrites d.body).map (fun e => e.pretty)}"
        IO.eprintln s!"  recReads  = {(recReads d.body).map (fun e => e.pretty)}"
      let rb := recBaseTable f.gadgets
      let ct := calleeTable f.gadgets rb
      let isCons := consumerTable ct rb f.gadgets
      IO.eprintln s!"  rb prod = {rb "prod"}  isCons = {isCons.map (fun q => q.1)}"
      for d in f.gadgets do
        let seed := consumerSeed ct rb d
        IO.eprintln s!"  seed bands = {seed.bands.length}"
        IO.eprintln s!"  fUR = {(firstUnwrittenReadX ct isCons seed d.body).map (fun e => e.pretty)}"
      match checkFile f with
      | .error e => IO.eprintln s!"  checkFile: {e.pretty}"
      | .ok _ => IO.eprintln "  checkFile: accepted"
