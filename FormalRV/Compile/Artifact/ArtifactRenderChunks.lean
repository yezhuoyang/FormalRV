import FormalRV.Compile.Artifact.ArtifactTextChunks
import FormalRV.Compile.Artifact.ArtifactIndexChars

/-!
# Line-by-line kernel checks of artifact rendering

This module checks each rendered line independently in the kernel, then composes complete list
equality: `cons_checked` and `target_checked` (rendered lines equal to the significant lines give
`checkTarget`) are the composition rules, and the command `artifact_render_checked`
(`elabArtifactRenderChecked`) proposes the proof terms. `Lean.addDecl` checks every term in the
kernel.
-/

namespace FormalRV.Compile.ArtifactRenderChunks
open Lean Lean.Elab Lean.Elab.Command

theorem cons_checked (a b : List Char) (as bs : List (List Char))
    (head : a = b) (tail : as = bs) : a :: as = b :: bs := by rw [head, tail]

theorem target_checked (text : String) (target : FormalRV.QParamQEC.Syntax.File)
    (rows : List (List Char)) (ht : ArtifactSurface.significantChars text = rows)
    (hr : (ArtifactSurface.targetLines target).map String.toList = rows) :
    ArtifactSurface.checkTarget text target = true := by
  simp only [ArtifactSurface.checkTarget, ht, hr, beq_self_eq_true]

#verify_clean cons_checked
#verify_clean target_checked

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

syntax (name := artifactRenderChecked)
  "artifact_render_checked " ident " : " term " against " term : command

@[command_elab artifactRenderChecked]
def elabArtifactRenderChecked : CommandElab := fun stx => withEnableInfoTree false do
  match stx with
  | `(artifact_render_checked $nm:ident : $rendered:term against $rows:term) =>
    let name := (← getCurrNamespace) ++ nm.getId
    liftTermElabM do
      let charsTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Char)
      let rowsTy := mkApp (mkConst ``List [Level.zero]) charsTy
      let rendered ← Term.elabTermEnsuringType rendered rowsTy
      let rows ← Term.elabTermEnsuringType rows rowsTy
      Term.synthesizeSyntheticMVarsNoPostponing
      let rendered ← instantiateMVars rendered
      let rows ← instantiateMVars rows
      let mut left := rendered
      let mut right := rows
      let mut heads : Array (Expr × Expr × Expr) := #[]
      repeat
        let a ← Meta.whnf left
        let b ← Meta.whnf right
        if a.isAppOfArity ``List.nil 1 && b.isAppOfArity ``List.nil 1 then break
        unless a.isAppOfArity ``List.cons 3 && b.isAppOfArity ``List.cons 3 do
          throwError "artifact_render_checked: line count mismatch at line {heads.size + 1}"
        let aa := a.getAppArgs
        let bb := b.getAppArgs
        let leaf := name ++ Name.mkSimple s!"line_{heads.size + 1}"
        let lhs ← addData (leaf ++ `left) charsTy aa[1]!
        let rhs ← addData (leaf ++ `right) charsTy bb[1]!
        let prop ← Meta.mkEq lhs rhs
        -- A complete header can overflow kernel memory when built as one UTF-8 string.
        -- Use the proved toList/append law before checking its bounded components.
        let rawProp ← Meta.mkEq aa[1]! bb[1]!
        let proof ← withOptions (fun opts ↦ opts.setBool `linter.unusedSimpArgs false) do
          Term.elabTermEnsuringType (← `(by
            simp (maxSteps := 100000) [ArtifactIndexChars.index_correct,
              ArtifactIndexChars.pretty_correct, ArtifactSurface.statement,
              ArtifactSurface.codeOperator,
              ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor,
              ArtifactSurface.indent, ArtifactSurface.formal, ArtifactSurface.mergedLine,
              ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
              ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
              ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
              ArtifactSurface.kind, ArtifactSurface.magic, ArtifactSurface.callName,
              ArtifactSurface.region, String.join, String.intercalate, List.foldl,
              String.toList_append]
            all_goals decide +kernel)) rawProp
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        -- The error of a line that differs is reported; the line gets no theorem.
        if proof.hasSorry then throwAbortCommand
        Lean.addDecl (.thmDecl { name := leaf, levelParams := [], type := prop, value := proof })
        Meta.resetCache
        heads := heads.push (lhs, rhs, mkConst leaf)
        left := aa[2]!
        right := bb[2]!
      let mut lhs := mkApp (mkConst ``List.nil [Level.zero]) charsTy
      let mut rhs := lhs
      let mut proof ← Meta.mkEqRefl lhs
      for i in [:heads.size] do
        let (a, b, head) := heads[heads.size - 1 - i]!
        let value := mkApp6 (mkConst ``cons_checked) a b lhs rhs head proof
        let tail := name ++ Name.mkSimple s!"tail_{heads.size - i}"
        lhs ← addData (tail ++ `left) rowsTy
          (mkApp3 (mkConst ``List.cons [Level.zero]) charsTy a lhs)
        rhs ← addData (tail ++ `right) rowsTy
          (mkApp3 (mkConst ``List.cons [Level.zero]) charsTy b rhs)
        let prop ← Meta.mkEq lhs rhs
        Lean.addDecl (.thmDecl { name := tail, levelParams := [], type := prop, value := value })
        proof := mkConst tail
      -- Check the complete spine once. Intermediate proofs contain only named lines/tails,
      -- instead of repeating a large unevaluated renderer suffix at every list position.
      let leftShape := name ++ `left_shape
      let rightShape := name ++ `right_shape
      Lean.addDecl (.thmDecl {
        name := leftShape
        levelParams := []
        type := ← Meta.mkEq rendered lhs
        value := ← Meta.mkEqRefl rendered })
      Lean.addDecl (.thmDecl {
        name := rightShape
        levelParams := []
        type := ← Meta.mkEq rows rhs
        value := ← Meta.mkEqRefl rows })
      let wholeProof ← Meta.mkEqTrans (mkConst leftShape)
        (← Meta.mkEqTrans proof (← Meta.mkEqSymm (mkConst rightShape)))
      let prop ← Meta.mkEq rendered rows
      Lean.addDecl (.thmDecl { name := name, levelParams := [], type := prop, value := wholeProof })
  | _ => throwUnsupportedSyntax

end FormalRV.Compile.ArtifactRenderChunks
