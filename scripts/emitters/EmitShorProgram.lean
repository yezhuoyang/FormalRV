/-
  scripts/emitters/EmitShorProgram.lean — generate the full Shor program specification document.

  Run:  lake env lean scripts/emitters/EmitShorProgram.lean > FormalRV/Shor/Program/SHOR_PROGRAM.md

  Everything below is printed FROM THE LEAN DEFINITIONS — the document cannot drift from the spec.
-/
import FormalRV.Shor.Program.ShorFull

open FormalRV.Shor.Program FormalRV.Shor.Program.GateLang FormalRV.Shor.Program.Gadgets

def hdr (s : String) : String := "\n## " ++ s ++ "\n"

def main : IO Unit := do
  IO.println "# The Parametric Shor Program — full specification"
  IO.println ""
  IO.println "*Generated from the Lean definitions by `scripts/emitters/EmitShorProgram.lean`. Do not hand-edit.*"
  IO.println ""
  IO.println "Everything is **parametric**: `m` (phase qubits), `bits` (data width), `N` (modulus),"
  IO.println "`a` (base), `ainv` (its inverse mod `N`). Nothing is unrolled to a concrete instance."
  IO.println ""
  IO.println "**Register layout.** Phase register = qubits `[0, m)`. The arithmetic workspace starts"
  IO.println "at `m`: within a multiplier at offset `off`, `off+1` is the flag, `off+2` starts the"
  IO.println "Cuccaro block (read/target interleaved: target bit `i` at `off+2+2i+1`), and the"
  IO.println "multiplier register begins at `off+2+2·bits+1`."
  IO.println ""
  IO.println "**Primitives** (`npar_H`, `QFTinv`, `measure_phase`) are *named* unitaries, not opaque"
  IO.println "escape hatches: the repo does not gate-decompose the inverse QFT for vanilla Shor, and"
  IO.println "the phase measurement is the Born-rule step. All ARITHMETIC is fully expanded below."
  IO.println (hdr "1. The top-level program")
  IO.println "```"
  IO.println (Circ.prettyG shorGadgets shorProgram)
  IO.println "```"
  IO.println ""
  IO.println "Matching the repo's definition (`QuantumPrimitives.lean:157`):"
  IO.println "`QPE_var = npar_H m ; controlled_powers (map_qubits (·+m) ∘ f) m ; QFTinv m`, with"
  IO.println "`QPE_var_lsb m anc f = QPE_var m anc (fun j => f (revIndex m j))`, `revIndex m j = m-1-j`"
  IO.println "— which is why the exponent at phase qubit `j` is `2^(m-1-j)`."
  IO.println (hdr "2. The gadget library (each gadget defined exactly once)")
  IO.println "Gadgets are listed bottom-up: each is defined only in terms of the ones above it,"
  IO.println "bottoming out in the elementary gates `X`, `CX` (CNOT), `CCX` (Toffoli)."
  IO.println ""
  IO.println "```"
  IO.println (GadgetEnv.pretty shorGadgets)
  IO.println "```"
  IO.println (hdr "3. Fully expanded to elementary gates")
  IO.println "`Circ.expand shorGadgets 16 shorProgram` inlines every gadget call. The readable"
  IO.println "program above and this elementary circuit are the SAME object."
  IO.println ""
  IO.println "```"
  IO.println (Circ.pretty shorProgramExpanded)
  IO.println "```"
