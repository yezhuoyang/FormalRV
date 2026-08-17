/-
  Exercise.Emit — regenerate the `.qprog` files FROM the canonical Lean terms.

  ⚠ SELF-CONTAINMENT IS THE POINT.  Each file gets the TRANSITIVE CLOSURE of every gadget its
  program calls, written out as `gadget` blocks.  Reading one `.qprog` tells you exactly what
  circuit runs, with nothing deferred to an external environment.

  The files are a review surface, produced here and verified by `Exercise/ParserCheck.lean`, so
  hand-editing drift is impossible.
-/
import Exercise.Programs

namespace Exercise.Emit

open FormalRV.Shor.Program.GateLang
open Exercise.Programs

/-- Every gadget name a circuit calls, directly. -/
private partial def directCalls : Circ → List String
  | .call n _ _          => [n]
  | .seq a b             => directCalls a ++ directCalls b
  | .ite _ a b           => directCalls a ++ directCalls b
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => directCalls b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => directCalls b
  | _                    => []

/-- Transitive closure of the gadgets `c` needs.

⚠ MARK BEFORE RECURSING. The gadget environment contains genuinely RECURSIVE gadgets —
`unaryQROMSeg` recurses on its address width — so a closure that marks a node *after* visiting its
callees does not terminate. (It didn't: the first version hung on `Lookup`.) Inlining the
DEFINITIONS is still well-defined for recursive gadgets; it is only call EXPANSION that would not
terminate, which is exactly why elaboration is fuel-indexed. -/
private partial def closure (env : GadgetEnv) (c : Circ) : List String :=
  let rec visit (seen : List String) (n : String) : List String :=
    if seen.contains n then seen
    else
      let seen := seen ++ [n]                       -- ← mark FIRST: cycles are real here
      match env.find? (fun d => d.name == n) with
      | none   => seen                              -- undefined: ParserCheck refuses it downstream
      | some d => (directCalls d.body).foldl visit seen
  (directCalls c).foldl visit []

private def gadgetBlock (d : GadgetDef) : String :=
  "gadget " ++ d.name ++ "(" ++ String.intercalate ", " d.params ++ "):\n"
    ++ String.intercalate "\n" (Circ.render "  " d.body) ++ "\n"

private def emit (file comment params arrays : String) (env : GadgetEnv) (c : Circ) : IO Unit := do
  let names := closure env c
  let defs  := names.filterMap (fun n => env.find? (fun d => d.name == n))
  let hdr :=
    comment ++ "\nparams " ++ params
      ++ (if arrays == "" then "" else "\narrays " ++ arrays)
      ++ "\ncalls " ++ String.intercalate ", " names ++ "\n\n"
  let body := String.intercalate "\n" (defs.map gadgetBlock) ++ "\nprogram\n" ++ Circ.pretty c ++ "\n"
  IO.FS.writeFile ("Exercise/programs/" ++ file) (hdr ++ body)
  IO.println s!"  wrote {file}  ({names.length} gadget definition(s) inlined)"

/-- The full environment the exercises draw on: our own oracles, the Gidney library, and the
    vanilla-Shor gadgets (`modMulMCP` and its tree). If a called name is missing from here the
    emitted file lists it under `calls` with no `gadget` block, and the parser REFUSES the file —
    which is how incompleteness is caught rather than shipped. -/
def fullEnv : GadgetEnv :=
  Exercise.Oracles.exerciseGadgets
    ++ FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets
    ++ FormalRV.Shor.Program.Gadgets.shorGadgets

#eval show IO Unit from do
  IO.println "═══ regenerating .qprog (self-contained: gadget closure inlined) ═══"
  emit "DJ.qprog"
    "# Deutsch-Jozsa, parametric in n.  Spec: Exercise/SPECS.md §1.  Maths: TUTORIAL.tex §1.\n\
     # Wires: inputs [0,n), target n.  Records [rec, rec+n).\n\
     # SELF-CONTAINED: the oracle is DEFINED below.  f_a(x) = a·x mod 2 — a linear functional on\n\
     # F_2^n, hence CONSTANT iff a = 0 and BALANCED iff a ≠ 0.  No `prim` anywhere."
    "n, a, rec" "" fullEnv dj
  emit "Grover.qprog"
    "# Grover, one solution s, parametric in n and iteration count k.\n\
     # Spec: Exercise/SPECS.md §2.  Maths: TUTORIAL.tex §2.\n\
     # Wires: inputs [0,n); AND-chain ancillas [anc, anc+n-2).  Records [rec, rec+n).\n\
     # SELF-CONTAINED: oracle, multi-controlled Z and the AND chain are all DEFINED below.\n\
     # Multi-control is a GADGET built from CCX + ancillas, uncomputed by `reverse:` — not a primitive."
    "n, k, s, anc, rec" "" fullEnv grover
  emit "MeasAdder.qprog"
    "# Gidney's measurement-based-uncomputation adder, parametric in n.\n\
     # Spec: Exercise/SPECS.md §3.  Maths: TUTORIAL.tex §3.\n\
     # Layout: a_i, b_i, and_i at wires 3i, 3i+1, 3i+2.\n\
     # SELF-CONTAINED: the whole gadget tree is inlined below — forward AND pass, then the\n\
     # MEASURED reverse pass (X-basis release + conditional phase fixup)."
    "n, cb" "" fullEnv measAdder
  emit "Lookup.qprog"
    "# Windowed table lookup (QROM), parametric in address width d and word width W.\n\
     # Spec: Exercise/SPECS.md §4.  Maths: TUTORIAL.tex §4.\n\
     # The table is the ARRAY parameter T, read coherently by unary iteration.\n\
     # SELF-CONTAINED: the unary-iteration tree is inlined below."
    "d, W, addrBase, ancBase, posBase, posStride, ctrl, cb" "T" fullEnv lookup
  emit "Shor.qprog"
    "# Vanilla Shor, parametric in m (phase register) and bits (arithmetic register).\n\
     # Spec: FormalRV/Lang/SPECS_SHOR.md §I, cited via Exercise/SPECS.md §5.  Maths: TUTORIAL.tex §5.\n\
     # ⚠ NOT the frozen shorProgram: its three `prim`s (npar_H, QFTinv, measure_phase) are\n\
     # REPLACED BY THEIR DEFINITIONS, inlined below, so the program contains NO prim and travels\n\
     # the canonical path.  qftInv includes the BIT REVERSAL (three CNOTs per swap)."
    "m, bits, N, a, ainv, rec" "" fullEnv shor

end Exercise.Emit
