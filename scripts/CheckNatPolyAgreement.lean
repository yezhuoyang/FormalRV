/-
  scripts/CheckNatPolyAgreement.lean — THE LEAN SIDE OF THE OCaml/LEAN AGREEMENT TEST.

  Reads `compiler/_scratch/nat_poly/corpus_canon.tsv` (rows `dialect<TAB>source<TAB>canonical`
  written by `compiler/test/nat_poly_agreement.ml --canon`) and checks, per row:

    values  — `norm (toN source) = norm (toN canonical)` in the VERIFIED normaliser, which by
              `eq_of_norm_eq` means the OCaml canonical text denotes the source's value in
              every environment (this is the soundness check of the unverified twin);
    bytes   — Lean's own canonical text (`GExpr.canon` / `IdxExpr.canon` through the layer's
              printer) equals the OCaml bytes, which is what byte-stable emission across the
              two implementations needs.

  Run: lake env lean scripts/CheckNatPolyAgreement.lean
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamQEC.IdxRead
import FormalRV.QParamQEC.NExprOfGExpr
import FormalRV.QParamQEC.NExprOfIdxExpr

open FormalRV.Symbolic
open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.QEC.Parametric (IdxExpr)

structure Tally where
  rows : Nat := 0
  refused : Nat := 0
  unparsedSource : Nat := 0
  unparsedCanon : Nat := 0
  noImage : Nat := 0
  valueMismatch : Nat := 0
  byteMismatch : Nat := 0
  agreed : Nat := 0
  notes : Array String := #[]

def note (t : Tally) (s : String) : Tally :=
  if t.notes.size < 12 then { t with notes := t.notes.push s } else t

def checkG (t : Tally) (src canon : String) : Tally :=
  match Exercise.Parser.parseExpr src with
  | .error e => note { t with unparsedSource := t.unparsedSource + 1 } s!"g source unparsed: {src.take 80} ({e.take 60})"
  | .ok gs =>
    match Exercise.Parser.parseExpr canon with
    | .error e => note { t with unparsedCanon := t.unparsedCanon + 1 } s!"g canonical unparsed: {canon.take 80} ({e.take 60})"
    | .ok gc =>
      match GExpr.toN gs, GExpr.toN gc with
      | some ns, some nc =>
        if norm ns != norm nc then
          note { t with valueMismatch := t.valueMismatch + 1 } s!"g VALUE mismatch: {src.take 80}  vs  {canon.take 80}"
        else
          let mine := match GExpr.canon gs with | some c => c.pretty | none => "<refused>"
          if mine != canon then
            note { t with byteMismatch := t.byteMismatch + 1 } s!"g byte mismatch:\n    ocaml {canon.take 120}\n    lean  {mine.take 120}"
          else { t with agreed := t.agreed + 1 }
      | _, _ => { t with noImage := t.noImage + 1 }

def checkI (t : Tally) (src canon : String) : Tally :=
  match FormalRV.QParamQEC.parseIdx src with
  | none => note { t with unparsedSource := t.unparsedSource + 1 } s!"i source unparsed: {src.take 80}"
  | some es =>
    match FormalRV.QParamQEC.parseIdx canon with
    | none => note { t with unparsedCanon := t.unparsedCanon + 1 } s!"i canonical unparsed: {canon.take 80}"
    | some ec =>
      if norm (IdxExpr.toN es) != norm (IdxExpr.toN ec) then
        note { t with valueMismatch := t.valueMismatch + 1 } s!"i VALUE mismatch: {src.take 80}  vs  {canon.take 80}"
      else
        let mine := match IdxExpr.canon es with | some c => c.pretty | none => "<refused>"
        if mine != canon then
          note { t with byteMismatch := t.byteMismatch + 1 } s!"i byte mismatch:\n    ocaml {canon.take 120}\n    lean  {mine.take 120}"
        else { t with agreed := t.agreed + 1 }

def checkRow (t : Tally) (line : String) : Tally :=
  match line.splitOn "\t" with
  | [d, src, canon] =>
    let t := { t with rows := t.rows + 1 }
    if canon.startsWith "REFUSED" then { t with refused := t.refused + 1 }
    else if d == "g" then checkG t src canon
    else if d == "i" then checkI t src canon
    else t
  | _ => t

def main : IO Unit := do
  let path := "compiler/_scratch/nat_poly/corpus_canon.tsv"
  let text ← IO.FS.readFile path
  let lines := ((text.splitOn "\n").map (fun l => l.dropRightWhile (· == '\r'))).filter (fun l => !l.isEmpty)
  let t := lines.foldl checkRow {}
  IO.println s!"nat_poly agreement on {path}"
  IO.println s!"  rows {t.rows}: agreed {t.agreed}, VALUE mismatches {t.valueMismatch}, byte mismatches {t.byteMismatch}"
  IO.println s!"  refused by OCaml {t.refused}, unparsed by Lean (source {t.unparsedSource}, canonical {t.unparsedCanon}), no NExpr image {t.noImage}"
  for n in t.notes do IO.println s!"  - {n}"

#eval main
