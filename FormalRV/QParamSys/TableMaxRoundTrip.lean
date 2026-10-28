import FormalRV.QParamSys.FromSys
import FormalRV.Verifier.ProofGate

/-!
# Table maxima and table reads in resource-bearing lists

Resource-bearing lists share the QEC delimiter reader. This module's executable checks (`call_read`,
`sites_read`, `bands_read`, `totals_read`, `gadget_preserves_totals` and the refusal checks) show that
commas inside table maxima and brackets inside table reads do not split fields or erase gadget
capacities.
-/
namespace FormalRV.QParamSys.TableMaxRoundTrip
open Parser FormalRV.System.SysProg FormalRV.QEC.Parametric

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def maximum : IdxExpr := .tableMax "t" (.var "n")

def call_read : Bool := parseCall "@0 ns  call helper(tablemax(t, n), a[n])" ==
    some ("helper", [maximum, .arr "a" (.var "n")], ⟨.lit 0, .ns⟩)

def sites_read : Bool := parseSites "data[tablemax(t, n)], ancilla[a[n]:tablemax(t, n)]" ==
    some [⟨.data, maximum, none, none⟩,
      ⟨.anc, .arr "a" (.var "n"), some maximum, none⟩]

def bands_read : Bool := parseBands "syndrome[tablemax(t, n)], c[a[n]:tablemax(t, n)]" ==
    some [⟨maximum, maximum, .syndrome⟩,
      ⟨.arr "a" (.var "n"), maximum, .c⟩]

def totals : Totals := ⟨.arr "a" (.var "n"), maximum, .lit 0, .lit 0⟩

def totals_read : Bool :=
    parseTotals "data: a[n], ancilla: tablemax(t, n), c: 0, syndrome: 0" ==
      some totals

def gadget_preserves_totals : Bool :=
    parseGadgetHeader "gadget f[data: a[n], ancilla: tablemax(t, n), c: 0, syndrome: 0](n) spans 0 ns:" ==
      some ("f", ["n"], ⟨.lit 0, .ns⟩, some totals)

def invalid_declared_totals_refused : Bool :=
    parseGadgetHeader "gadget f[data: 1, ancilla: 0, c: 0](n) spans 0 ns:" == none

def duplicate_totals_refused : Bool :=
    parseTotals "data: 1, ancilla: 0, c: 0, syndrome: 0, ancilla: 9" == none

def malformed_lists_refused : Bool :=
    parseCall "@0 ns  call helper(tablemax(t, n, 2))" == none &&
    parseCall "@0 ns  call helper(, 1)" == none &&
    parseSites "data[tablemax(t, n)]," == none &&
    parseBands "syndrome[tablemax(t, n, 2)]" == none

#guard call_read
#guard sites_read
#guard bands_read
#guard totals_read
#guard gadget_preserves_totals
#guard invalid_declared_totals_refused
#guard duplicate_totals_refused
#guard malformed_lists_refused
end FormalRV.QParamSys.TableMaxRoundTrip
