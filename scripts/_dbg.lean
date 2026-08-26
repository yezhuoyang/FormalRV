import FormalRV.QParamSpec.Parser
open Exercise.Parser

def tag : Err -> String
  | .slotReadBeforeWrite g k      => s!"slotReadBeforeWrite `{g}` c[{k.pretty}]"
  | .slotWrittenTwice ..          => "slotWrittenTwice"
  | .slotOutOfOrder ..            => "slotOutOfOrder"
  | .slotOutOfWidth ..            => "slotOutOfWidth"
  | .slotsDoNotStartAtZero ..     => "slotsDoNotStartAtZero"
  | .recBaseNotOwn ..             => "recBaseNotOwn"
  | .recBaseDoesNotStartAtBase .. => "recBaseDoesNotStartAtBase"
  | .recBaseAmbiguous ..          => "recBaseAmbiguous"
  | .recOriginLoopInvariant ..    => "recOriginLoopInvariant"
  | .recOriginsCollide ..         => "recOriginsCollide"
  | .undeclaredRecords ..         => "undeclaredRecords"
  | .tooManyRecords ..            => "tooManyRecords"
  | .wireOutOfWidth ..            => "wireOutOfWidth"
  | e                             => e.pretty

def verdictOf (src : String) : String :=
  match parseFile src with
  | .error _ => "parse error"
  | .ok f    => match checkFile f with
                | .error e => tag e
                | .ok _    => "accepted"

def hd : String := "params n\nmap id()(i) = i\n\n"
def wrSrc : String := "gadget wr[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n\n"
def consSrc : String :=
  "gadget cons[q: tb+3*wd, c: mb+st*wd](mb, st, wd, tb):\n  for 0 <= b < wd:\n    when c[mb + st*b]:\n      X(tb + 3*b)\n\n"
def prodSrc : String :=
  "gadget prod[q: tb+3*wd, c: mb+st*wd](mb, st, wd, tb):\n  for 0 <= b < wd:\n    measure tb + 3*b -> c[mb + st*b]\n    when c[mb + st*b]:\n      X(tb + 3*b)\n\n"

def go (why src : String) : IO Unit := IO.eprintln s!"  {verdictOf src}   <- {why}"

def main : IO Unit := do
  go "A1 c[0] after wr(4), c:10" (hd ++ wrSrc ++ "program[q: 4, c: 10]:\n  wr(4) @ id()\n  when c[0]:\n    X(1)\n")
  go "A1 c[0] after wr(4), c:1"  (hd ++ wrSrc ++ "program[q: 4, c: 1]:\n  wr(4) @ id()\n  when c[0]:\n    X(1)\n")
  go "A2 c[9] after wr(4), c:10" (hd ++ wrSrc ++ "program[q: 4, c: 10]:\n  wr(4) @ id()\n  when c[9]:\n    X(1)\n")
  go "A3 c[0] BEFORE wr(4), c:10" (hd ++ wrSrc ++ "program[q: 4, c: 10]:\n  when c[0]:\n    X(1)\n  wr(4) @ id()\n")
  go "A4 symbolic cb+500"        (hd ++ wrSrc ++ "gadget far[q: 3, c: cb+600](cb):\n  wr(cb) @ id()\n  when c[cb+500]:\n    X(1)\n")
  go "B1 consumer"               (hd ++ consSrc)
  go "B0 producer alone"         (hd ++ prodSrc)
  go "B2 program same read"      (hd ++ "program[q: 4, c: 8]:\n  when c[4]:\n    X(1)\n")
  go "B2' program read c[0]"     (hd ++ "program[q: 4, c: 8]:\n  when c[0]:\n    X(1)\n")
  go "B3 literal base gadget"    (hd ++ "gadget cons0[q: 3, c: 4](k):\n  when c[0]:\n    X(1)\n")
  go "C1 caller of consumer"     (hd ++ consSrc ++ "gadget use[q: 3, c: cb+9](cb):\n  cons(cb, 1, 3, 0) @ id()\n")
  go "C2 caller of producer"     (hd ++ prodSrc ++ "gadget use[q: 3, c: cb+9](cb):\n  prod(cb, 1, 3, 0) @ id()\n")
