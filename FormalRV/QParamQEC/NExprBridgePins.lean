/-
  FormalRV.QParamQEC.NExprBridgePins — the proof gate on the two bridges, and the ROUND-TRIP pins:
  the canonical re-spelling of an expression, printed by the layer's own printer, is read back by
  the layer's own parser as the same tree.

  That is the property the emitters of `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.7 need: a
  `.sysprog` listing must re-print character for character in CI (`#sys_roundtrip`), and a
  `.qppm` header must re-parse to what was printed.  A canonical form that the frozen printers
  cannot spell unambiguously — a power of a power, say — would fail here first.
-/
import FormalRV.QParamQEC.NExprOfGExpr
import FormalRV.QParamQEC.NExprOfIdxExpr
import FormalRV.QParamQEC.IdxRead
import FormalRV.QParamSpec.Parser
import FormalRV.Verifier.ProofGate

namespace FormalRV.Symbolic

#verify_clean GExpr.toN_eval
#verify_clean GExpr.ofN_eval
#verify_clean GExpr.canon_eval
#verify_clean GExpr.eval_eq_of_norm_eq
#verify_clean IdxExpr.toN_eval
#verify_clean IdxExpr.ofN_eval
#verify_clean IdxExpr.canon_eval
#verify_clean IdxExpr.eval_eq_of_norm_eq

open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.QEC.Parametric (IdxExpr)

/-- Parse a `.prog`/`.qppm` expression, canonicalise, print, re-parse: the same tree? -/
private def roundTripG (s : String) : Bool :=
  match Exercise.Parser.parseExpr s with
  | .error _ => false
  | .ok g =>
    match GExpr.canon g with
    | none => false
    | some c =>
      match Exercise.Parser.parseExpr c.pretty with
      | .ok c' => decide (c' = c)
      | .error _ => false

/-- Parse a `.qec`/`.sysprog` index, canonicalise, print, re-parse: the same tree? -/
private def roundTripI (s : String) : Bool :=
  match FormalRV.QParamQEC.parseIdx s with
  | none => false
  | some e =>
    match IdxExpr.canon e with
    | none => false
    | some c =>
      match FormalRV.QParamQEC.parseIdx c.pretty with
      | some c' => decide (c' = c)
      | none => false

/-- The canonical text of a `.prog` expression, for reading. -/
private def canonG (s : String) : String :=
  match Exercise.Parser.parseExpr s with
  | .error e => "parse error: " ++ e
  | .ok g => match GExpr.canon g with | some c => c.pretty | none => "refused"

private def canonI (s : String) : String :=
  match FormalRV.QParamQEC.parseIdx s with
  | none => "parse error"
  | some e => match IdxExpr.canon e with | some c => c.pretty | none => "refused"

-- The Gidney loop-1 record width and the running `cb` prefix of `gOnePrime`.
#guard roundTripG "cb + W1*(2^w1 - w1 + 2*D - 2) + (D-cl)*(D+cl-2)"
#guard roundTripG "W4*(2*(2^w4 - w4) + 5*f + 2^(w4 // 2) + 2^(w4 - w4 // 2) - w4)"
#guard roundTripG "(W3a-2)*(2*W3b*(2*(2^(2*w3) - 2*w3 - 1) + 5*ell + 5 + 2*(2^w3 - w3 - 1))) + 2*ell + 2 + 2*(2^w3 - w3 - 1)"
-- A power of a power is spelled as one power (`2^(2·w)`), which the frozen printer can print.
#guard roundTripG "(2^w)*(2^w) + 2^(2*w)"
#guard canonG "(2^w)*(2^w) + 2^(2*w)" = "2·2^(2·w)"
-- The `.qppm` resource idiom `(D-1+1-1)·106`.
#guard canonG "(D-1+1-1)·106 + (D-1)·6" = "112·(D-1)"
-- The conditional stays symbolic, and re-parses.
#guard roundTripG "if i < n then i else anc + (i - n)"

-- The Grover schedule idiom of a `.sysprog` line.
#guard roundTripI "(1 - (1 - (rec + n + 1 - 2)))*13000 + (1 - (1 - (rec + n)))*26000 + (1 - (1 - (rec + n + 1)))*26000"
#guard canonI "(1 - (1 - (rec + n + 1)))*26000 + (1 - (1 - (rec + n + 2)))*26000" = "52000"
#guard roundTripI "m*621450 + bits*44980950 + bits*((1 - (1 - (N - 1)))*(bits*234184650 + 15407925))*2 + 1876900"
#guard roundTripI "tSynth[e+1] + tablemax(tSynth, e) * 3"
#guard roundTripI "(a + b)^(9) + a^b^c"

end FormalRV.Symbolic
