import FormalRV.QParamSys.FromSys
import FormalRV.Verifier.ProofGate

/-!
# Chunked round-trip check of large system files

The large-file check runs the same parser and printer on each gadget, keeping every earlier
declaration. This module's executable controls (`reparseAgrees`, `inputs`, `checksAgree`) compare its
verdict and all reported counts with the whole-file check, including corruptions at chunk boundaries.
-/
namespace FormalRV.QParamSys.ChunkedRoundTrip
open RoundTrip

-- Keep a second parse in the regression oracle, not in the production check.
def reparseAgrees (src : String) : Bool :=
  match certifyText src with
  | .error _ => true
  | .ok certificate =>
    let f := certificate.file
    match Parser.parseFile (Parser.prettyFile f) with
    | .error _ => false
    | .ok f' =>
      let gadgets := fun (file : Parser.SysFile) ↦ file.gadgets.map fun g ↦
        (g.name, g.formals, g.span, g.totals, Parser.structureEvents g.body)
      f.params == f'.params && f.witness == f'.witness && f.totals == f'.totals &&
        gadgets f == gadgets f' && Parser.structureEvents f.body == Parser.structureEvents f'.body

def header := "program[data: 1, ancilla: 0, c: 1, syndrome: 0]:"
def leaf := "gadget leaf[data: 1, ancilla: 0, c: 0, syndrome: 0](n) spans 5 ns:"
def caller := "gadget caller(n) spans 5 ns:"

def inputs : List (List String × Bool) := [
  (["skip"], true),
  ([header, "  skip"], true),
  (["params  n", "witness n=2", header, "  skip"], true),
  ([leaf, "  @0 ns  H  data[0]", header, "  @0 ns  call leaf(1)"], true),
  ([leaf, "  skip", caller, "  @0 ns  call leaf(n)", header,
    "  @0 ns  call caller(1)"], true),
  ([leaf, "  @0 ns  H  data[0]", caller, "  @0 ns  S  data[0]", header,
    "  @0 ns  Z  data[0]", "  @5 ns  call leaf(1)", "  @10 ns  call caller(1)"], true),
  ([leaf, "  @0 ns  call leaf(n)", header, "  skip"], true),
  ([leaf, "  for 0 <= i < n every 5 ns:", "    @0 ns  H  data[i]",
    header, "  when c[0]:", "    @0 ns  call leaf(1)"], true),
  (["params  n", leaf, "  skip", caller,
    "  @0 ns  call leaf(tablemax(t, n))", header, "  skip"], true),
  ([], false),
  ([header], false),
  ([leaf, header, "  skip"], false),
  ([leaf, "  skip"], false),
  ([leaf, "  skip", leaf, "  skip", header, "  skip"], false),
  ([leaf, "  @0 ns  call later(n)", "gadget later(n) spans 5 ns:", "  skip",
    header, "  skip"], false),
  ([leaf, "  @0 ns  call leaf()", header, "  skip"], false),
  ([leaf, "  skip", header, "  @0 ns  call leaf(0, 1)"], false),
  ([leaf, "  skip", header, "  @0 ns  call unknown(0)"], false),
  ([leaf, "  unknown", header, "  skip"], false),
  ([leaf, "    skip", header, "  skip"], false),
  ([leaf, "  for 0 <= i < n every 5 ns:", header, "  skip"], false),
  ([leaf, "  when c[0]:", header, "  skip"], false),
  ([header, "  skip", leaf, "  skip"], false),
  ([leaf, "  skip", "params  n", header, "  skip"], false),
  (["params  n", "params  n", header, "  skip"], false),
  (["params  n", "witness missing=1", header, "  skip"], false),
  (["gadget bad[data: 1, ancilla: 0, c: 0](n) spans 5 ns:", "  skip",
    header, "  skip"], false),
  (["gadget bad(n, n) spans 5 ns:", "  skip", header, "  skip"], false),
  ([header, "  skip", "skip"], false)]

def checksAgree : Bool := inputs.all fun (ls, accepted) ↦
  let src := String.intercalate "\n" ls
  let whole := checkText src
  let chunks := checkChunks src
  whole.isOk == accepted && chunks.isOk == accepted && reparseAgrees src &&
    (match whole, chunks with | .ok a, .ok b => a == b | _, _ => true)

#guard checksAgree

-- Windows line endings and skipped declarations keep the same significant-line counts.
#guard inputs.all fun (ls, _) ↦
  let lf := "# schedule d=3\n" ++ String.intercalate "\n" ls
  let crlf := "# schedule d=3\r\n" ++ String.intercalate "\r\n" ls
  match checkChunks lf, checkChunks crlf with
  | .ok a, .ok b => a == b
  | .error _, .error _ => true
  | _, _ => false

#verify_clean Parser.parseFile_same_lines
#verify_clean TextCertificate.reparse
#verify_clean certifyText

end FormalRV.QParamSys.ChunkedRoundTrip
