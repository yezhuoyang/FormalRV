/-
EXPORT SNIPPET for `.recycle_design/validate_tiling_choice.py`.

Run through the lean-lsp `lean_run_code` tool.  Writes
`.recycle_design/tiling_choice_export.tsv`: "ENV_<name><TAB>k=v,..." and "<name><TAB>s-expr".

Exports `Circ.instantiate GE2021Paper.env GidneyPrograms.arrs 60000 <env> ge2021FullShor`
at the FOUR tilings of `bits = 6` that the ADVERSARIAL review compares:

    shipped  w=3 wMul=1 numWin=2   numWin*wMul = 2  (UNDER-WINDOWED -- the defect)
    tilingA  w=1 wMul=1 numWin=6   numWin*wMul = 6  paper-faithful
    tilingB  w=2 wMul=2 numWin=3   numWin*wMul = 6  paper-faithful  <-- CHEAPEST
    tilingC  w=3 wMul=3 numWin=2   numWin*wMul = 6  paper-faithful  <-- the design under attack

CALL / PRIM / ITE / FOR / FORH / FORD are printed as explicit nodes, so under-fuelling cannot be
silent: the validator ASSERTS none of them survives.
-/
import FormalRV.Shor.Program.GE2021Paper

open FormalRV.Shor.Program
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper

namespace TilingChoiceExport

/-- Scope-preserving S-expression.  `E`/`A` are used to EVALUATE the GExpr operands to numerals;
the instantiated circuit is already closed, so every operand is a literal. -/
partial def sx (E : VarEnv) (A : ArrEnv) : Circ → String
  | .skip           => "(SKIP)"
  | .X q            => s!"(X {q.eval E A})"
  | .CX a b         => s!"(CX {a.eval E A} {b.eval E A})"
  | .CCX a b c      => s!"(CCX {a.eval E A} {b.eval E A} {c.eval E A})"
  | .H q            => s!"(H {q.eval E A})"
  | .Rz q k         => s!"(RZ {q.eval E A} {k.eval E A})"
  | .measure q c    => s!"(MEASURE {q.eval E A} {c.eval E A})"
  | .cif c b        => s!"(CIF {c.eval E A} {sx E A b})"
  | .ctrl c b       => s!"(CTRL {c.eval E A} {sx E A b})"
  | .embed off b    => s!"(EMBED {off.eval E A} {sx E A b})"
  | .seq a b        => s!"(SEQ {sx E A a} {sx E A b})"
  | .inv b          => s!"(INV {sx E A b})"
  -- RESIDUALS: printed, never silently dropped
  | .call n _       => s!"(CALL {n})"
  | .prim n _       => s!"(PRIM {n})"
  | .ite _ _ _      => "(ITE)"
  | .forRange _ _ _ _     => "(FOR)"
  | .forRangeH _ _ _ _    => "(FORH)"
  | .forRangeDown _ _ _   => "(FORD)"

def envSet (e : VarEnv) (ks : List (String × Nat)) : VarEnv :=
  ks.foldl (fun acc kv => acc.map (fun p => if p.1 == kv.1 then (p.1, kv.2) else p)) e

def mk (w wMul numWin : Nat) : VarEnv := envSet fullEnvG [("w",w),("wMul",wMul),("numWin",numWin)]

def instAt (e : VarEnv) : Circ := Circ.instantiate env arrs 60000 e ge2021FullShor

def envLine (e : VarEnv) : String :=
  String.intercalate "," (e.map fun p => s!"{p.1}={p.2}")

def cases : List (String × VarEnv) :=
  [ ("shipped", mk 3 1 2), ("tilingA", mk 1 1 6), ("tilingB", mk 2 2 3), ("tilingC", mk 3 3 2) ]

def dump : IO Unit := do
  let mut out := ""
  for (nm, e) in cases do
    let c := instAt e
    let k := Circ.cost e arrs c
    out := out ++ s!"ENV_{nm}\t{envLine e}\n"
    out := out ++ s!"COST_{nm}\ttoff={k.toff},cliff={k.cliff},rot={k.rot},meas={k.meas},wireBound={Circ.wireBound e arrs c}\n"
    out := out ++ s!"{nm}\t{sx e arrs c}\n"
  IO.FS.writeFile
    "C:/Users/yezhu/Documents/FormalRV/.recycle_design/tiling_choice_export.tsv" out

#eval dump

end TilingChoiceExport
