import FormalRV.Compile.Artifact.ArtifactLines
import Lean.Elab.Command
import FormalRV.QParamSpec.Core.ProgramSource

/-!
# Bounded kernel checks for artifact text

This module checks artifact text in bounded pieces: each leaf is checked separately, then the proved
newline composition rule `join_checked` (with `normalize_join` and `normalize_text`) connects every
leaf to the complete text. The commands `artifact_line_text_def` and `artifact_checked_text` produce
the checked pieces; `artifact_checked_text X of c` takes the text from a constant that a text
literal defines. File embedding has the same I/O boundary as `ArtifactText`; these commands never
certify a target syntax tree.
-/

namespace FormalRV.Compile.ArtifactTextChunks
open Lean Lean.Elab Lean.Elab.Command

def normalize (chars : List Char) : List (List Char) :=
  (chars.splitOn '\n').filterMap fun line ↦
    let content := ((line.takeWhile (· != '#')).reverse.dropWhile
      ArtifactSurface.whitespace).reverse
    if content.all ArtifactSurface.whitespace then none else some content

theorem normalize_join (left right : List Char) :
    normalize (left ++ '\n' :: right) = normalize left ++ normalize right := by
  unfold normalize
  rw [List.splitOn_append_cons_self]
  exact List.filterMap_append

theorem normalize_text (chars : List Char) :
    ArtifactSurface.significantChars (String.ofList chars) = normalize chars := by
  simp only [ArtifactSurface.significantChars, String.toList_ofList,
    ArtifactSurface.splitLines_eq_splitOn, normalize]

theorem join_checked (a b : List Char) (xs ys : List (List Char))
    (ha : normalize a = xs) (hb : normalize b = ys) :
    normalize (a ++ '\n' :: b) = xs ++ ys := by
  rw [normalize_join, ha, hb]

#verify_clean normalize_join
#verify_clean normalize_text
#verify_clean join_checked

private def addData (name : Name) (type value : Expr) : CoreM Expr := do
  Lean.addDecl (.defnDecl {
    name := name
    levelParams := []
    type := type
    value := value
    hints := .abbrev
    safety := .safe })
  modifyEnv (Lean.addNoncomputable · name)
  Lean.enableRealizationsForConst name
  return mkConst name

private def addProof (name : Name) (type value : Expr) : CoreM Expr := do
  Lean.addDecl (.thmDecl { name := name, levelParams := [], type := type, value := value })
  return mkConst name

-- Match checkedText's balanced line representation without constructing unused
-- normalization certificates. Fresh-file consumers must still prove equality.
private def lineText (name : Name) (text : String) : TermElabM Unit := do
  let lines := (text.toList.splitOn '\n').toArray
  let charTy := mkConst ``Char
  let charsTy := mkApp (mkConst ``List [Level.zero]) charTy
  let rec build (fuel lo hi : Nat) : TermElabM Expr := do
    let value ← if _h : fuel = 0 ∨ hi ≤ lo + 1 then pure (toExpr lines[lo]!) else do
      let mid := lo + (hi - lo) / 2
      let a ← build (fuel - 1) lo mid
      let b ← build (fuel - 1) mid hi
      pure (mkApp3 (mkConst ``List.append [Level.zero]) charTy a
        (mkApp3 (mkConst ``List.cons [Level.zero]) charTy (toExpr '\n') b))
    addData (name ++ Name.mkSimple s!"part_{lo}_{hi}" ++ `raw) charsTy value
  termination_by fuel
  let raw ← build lines.size 0 lines.size
  discard <| addData name (mkConst ``String) (mkApp (mkConst ``String.ofList) raw)

syntax (name := artifactLineTextDef) "artifact_line_text_def " ident " from " str : command
syntax (name := artifactLineLiteralDef) "artifact_line_text_def " ident " := " str : command

@[command_elab artifactLineTextDef, command_elab artifactLineLiteralDef]
def elabArtifactLineTextDef : CommandElab := fun stx => withEnableInfoTree false do
  let (nm, text) ← match stx with
    | `(artifact_line_text_def $nm:ident from $path:str) => do
      let bytes ← liftM (m := IO) (FormalRV.ProgramSource.readBytes path.getString)
      let some text := String.fromUTF8? bytes
        | throwError "artifact_line_text_def: invalid UTF-8 in {path.getString}"
      pure (nm, text)
    | `(artifact_line_text_def $nm:ident := $value:str) => pure (nm, value.getString)
    | _ => throwUnsupportedSyntax
  liftTermElabM <| lineText ((← getCurrNamespace) ++ nm.getId) text

private def checkedText (name : Name) (text : String) : TermElabM Unit := do
  let lines := (text.toList.splitOn '\n').toArray
  -- This guard protects the external file embedding; the normalization proof below is independent.
  unless String.ofList (List.intercalate ['\n'] lines.toList) == text do
    throwError "artifact_checked_text: line decomposition did not preserve the input"
  let charTy := mkConst ``Char
  let charsTy := mkApp (mkConst ``List [Level.zero]) charTy
  let rowsTy := mkApp (mkConst ``List [Level.zero]) charsTy
  let append (ty a b : Expr) := mkApp3 (mkConst ``List.append [Level.zero]) ty a b
  let rec build (fuel lo hi : Nat) : TermElabM (Expr × Expr × Expr) := do
    let stem := name ++ Name.mkSimple s!"part_{lo}_{hi}"
    let (raw, rows, proof) ← if _h : fuel = 0 ∨ hi ≤ lo + 1 then do
      let chars := lines[lo]!
      let raw ← addData (stem ++ `raw) charsTy (toExpr chars)
      let rows ← addData (stem ++ `rows) rowsTy (toExpr (normalize chars))
      -- The kernel can compare the computed rows directly. Building a recursive
      -- DecidableEq witness repeats that computation and constructs a large proof.
      -- addProof below still checks normalize raw = rows, not merely rows = rows.
      let proof ← Meta.mkEqRefl rows
      pure (raw, rows, proof)
    else do
      let mid := lo + (hi - lo) / 2
      let (a, xs, ha) ← build (fuel - 1) lo mid
      let (b, ys, hb) ← build (fuel - 1) mid hi
      let raw ← addData (stem ++ `raw) charsTy
        (append charTy a (mkApp3 (mkConst ``List.cons [Level.zero]) charTy (toExpr '\n') b))
      let rows ← addData (stem ++ `rows) rowsTy (append charsTy xs ys)
      pure (raw, rows, mkApp6 (mkConst ``join_checked) a b xs ys ha hb)
    let prop ← Meta.mkEq (mkApp (mkConst ``normalize) raw) rows
    let proof ← addProof (stem ++ `checked) prop proof
    Meta.resetCache
    pure (raw, rows, proof)
  termination_by fuel
  let (raw, rows, proof) ← build lines.size 0 lines.size
  let value ← addData name (mkConst ``String) (mkApp (mkConst ``String.ofList) raw)
  let rows ← addData (name ++ `rows) rowsTy rows
  let prop ← Meta.mkEq (mkApp (mkConst ``ArtifactSurface.significantChars) value) rows
  let bridge := mkApp (mkConst ``normalize_text) raw
  let proof ← Meta.mkEqTrans bridge proof
  discard <| addProof (name ++ `checked) prop proof

syntax (name := artifactCheckedText) "artifact_checked_text " ident " from " str : command
syntax (name := artifactCheckedLiteral) "artifact_checked_text " ident " := " str : command

@[command_elab artifactCheckedText, command_elab artifactCheckedLiteral]
def elabArtifactCheckedText : CommandElab := fun stx => withEnableInfoTree false do
  let (nm, text) ← match stx with
    | `(artifact_checked_text $nm:ident from $path:str) => do
      let bytes ← liftM (m := IO) (FormalRV.ProgramSource.readBytes path.getString)
      let some text := String.fromUTF8? bytes
        | throwError "artifact_checked_text: invalid UTF-8 in {path.getString}"
      pure (nm, text)
    | `(artifact_checked_text $nm:ident := $value:str) => pure (nm, value.getString)
    | _ => throwUnsupportedSyntax
  liftTermElabM <| checkedText ((← getCurrNamespace) ++ nm.getId) text

/-- The characters of a list literal of character literals. Lean elaborates a long list literal to
nested `have x := tail; a :: b :: x`; `later` holds the tails still to read. -/
private partial def literalChars? (list : Expr) (later : List Expr) (done : Array Char) :
    Option (Array Char) :=
  match list with
  | .letE _ _ tail body _ => literalChars? body (tail :: later) done
  | .mdata _ inner => literalChars? inner later done
  | .bvar 0 =>
    match later with
    | tail :: rest => literalChars? tail rest done
    | [] => none
  | _ =>
    if list.isAppOfArity ``List.nil 1 then (if later.isEmpty then some done else none)
    else if list.isAppOfArity ``List.cons 3 then
      let head := list.appFn!.appArg!
      if head.isAppOfArity ``Char.ofNat 1 then
        match head.appArg!.nat? with
        | some code => literalChars? list.appArg! later (done.push (Char.ofNat code))
        | none => none
      else none
    else none

/-- The text of a closed term that is a string literal or `String.ofList` of a list literal of
character literals. -/
private def literalText? (value : Expr) : Option String :=
  match value with
  | .lit (.strVal text) => some text
  | _ =>
    if value.isAppOfArity ``String.ofList 1 then
      (literalChars? value.appArg! [] #[]).map fun chars ↦ String.ofList chars.toList
    else none

syntax (name := artifactCheckedConstant) "artifact_checked_text " ident " of " ident : command

/-- `artifact_checked_text X of c` checks the text of the constant `c`, which a string literal or a
literal list of characters must define, and adds `X.source : X = c`. -/
@[command_elab artifactCheckedConstant]
def elabArtifactCheckedConstant : CommandElab := fun stx => withEnableInfoTree false do
  match stx with
  | `(artifact_checked_text $nm:ident of $source:ident) => do
    let constant ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
    let some text := (((← getEnv).find? constant).bind (·.value?)).bind literalText?
      | throwError "artifact_checked_text: {constant} is not defined by a text literal"
    let name := (← getCurrNamespace) ++ nm.getId
    liftTermElabM do
      checkedText name text
      let prop ← Meta.mkEq (mkConst name) (mkConst constant)
      discard <| addProof (name ++ `source) prop (← Meta.mkEqRefl (mkConst constant))
  | _ => throwUnsupportedSyntax

end FormalRV.Compile.ArtifactTextChunks
