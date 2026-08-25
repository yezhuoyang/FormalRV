/-
  scripts/ge_probe_modexp.lean — ⚠ PROBE for §23/§24.  Prints the PARSE of the two gadget bodies
  and the three `laChain` `define`s, so the `*_defines` / `*_lookup` pins below are read off the
  artifact rather than guessed.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000000

namespace GeProbeModExp

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env pG from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
qparmspec_defs pD from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

#eval (GadgetEnv.find pG "gMultiplicationRwLoaded").map (fun d => (d.params, reprStr d.body))
#eval (GadgetEnv.find pG "gModExpIdealLoaded").map (fun d => (d.params, reprStr d.body))
#eval (pD.find? (fun p => p.1 == "toffLaChain")).map (fun p => (p.2.params, reprStr p.2.body))
#eval (pD.find? (fun p => p.1 == "measLaChain")).map (fun p => (p.2.params, reprStr p.2.body))
#eval (pD.find? (fun p => p.1 == "cliffLaChain")).map (fun p => (p.2.params, reprStr p.2.body))

end GeProbeModExp
