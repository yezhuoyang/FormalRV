import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.ScheduledExtraction.Codes

/-!
Read the code declarations from the actual QEC input bytes independently of the OCaml AST
exporter. This checks the code section, not the reader's unsupported direct-extract program body.
-/

namespace FormalRV.Examples.ScheduledExtraction.QecInputs
open FormalRV.Compile FormalRV.QParamQEC.Syntax
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

artifact_text_def lp2One from "FormalRV/Examples/ScheduledExtraction/lp2_one.qec"
artifact_text_def lp2Two from "FormalRV/Examples/ScheduledExtraction/lp2_two.qec"
artifact_text_def lp2Slow from "FormalRV/Examples/ScheduledExtraction/lp2_slow.qec"
artifact_text_def steaneOne from "FormalRV/Examples/ScheduledExtraction/steane_one.qec"
artifact_text_def steaneTwo from "FormalRV/Examples/ScheduledExtraction/steane_two.qec"
artifact_text_def steaneSlow from "FormalRV/Examples/ScheduledExtraction/steane_slow.qec"

def readDeclarations (ls : ArtifactRead.Lines) : Option (List CodeBlock) := do
  let (0, header) :: rest := ls | none
  if !ArtifactRead.same header "codes:" then none else
    return (← ArtifactRead.readCodeDecls (ls.length + 1) [] rest).1

def declarations (text : String) := readDeclarations (ArtifactRead.lines text)

def lp2OneLines : ArtifactRead.Lines := [
    (0, ['c', 'o', 'd', 'e', 's', ':']),
    (2, ['L', 'P', '2', ' ', '[', '[', '6', ',', '2', ',', '2', ']', ']', ':']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']', 'X', '[', '2', ']', 'X', '[', '3', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '2', ']', 'X', '[', '3',
      ']', 'X', '[', '4', ']', 'X', '[', '5', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']', 'Z', '[', '2', ']', 'Z', '[', '3', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '2', ']', 'Z', '[', '3',
      ']', 'Z', '[', '4', ']', 'Z', '[', '5', ']']),
    (4, ['l', 'o', 'g', 'X', '[', '0', ']', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']']),
    (4, ['l', 'o', 'g', 'X', '[', '1', ']', ' ', 'X', '[', '1', ']', 'X', '[', '2',
      ']', 'X', '[', '4', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '0', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '2',
      ']', 'Z', '[', '4', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '1', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']']),
    (0, ['p', 'r', 'o', 'g', 'r', 'a', 'm', '[', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', ':', ' ', '1', ',', ' ', 'c', ':', ' ', '0', ',', ' ', 'a', 'n',
      'c', 'i', 'l', 'l', 'a', ':', ' ', '4', ']', ' ', '(', 'L', 'P', '2', '[',
      '1', ']', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a', 't', 'a', ')', ':']),
    (2, ['e', 'x', 't', 'r', 'a', 'c', 't', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', '[', '0', ']', '[', '0', ']', ' ', 'r', 'o', 'u', 'n', 'd', 's',
      '=', '1', ' ', 'u', 's', 'i', 'n', 'g', ' ', 'a', 'n', 'c', 'i', 'l', 'l',
      'a', '[', '0', ',', '4', ')', ' ', '-', '>', ' ', 's', 'y', 'n', 'd', 'r',
      'o', 'm', 'e', '[', '0', ',', '4', ')']),
    (2, ['d', 'e', 'c', 'o', 'd', 'e', ' ', 'r', 'o', 'u', 'n', 'd', 's', '=', '1',
      ' ', 's', 'y', 'n', 'd', 'r', 'o', 'm', 'e', '[', '0', ',', '4', ')'])]

theorem lp2One_lines : ArtifactRead.lines lp2One = lp2OneLines := by
  unfold ArtifactRead.lines ArtifactSurface.significantChars lp2One
  simp only [String.toList_ofList]
  rfl

theorem lp2One_code : declarations lp2One = some [lp2.sourceCode] := by
  unfold declarations
  rw [lp2One_lines]
  decide +kernel

def lp2TwoLines : ArtifactRead.Lines := [
    (0, ['c', 'o', 'd', 'e', 's', ':']),
    (2, ['L', 'P', '2', ' ', '[', '[', '6', ',', '2', ',', '2', ']', ']', ':']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']', 'X', '[', '2', ']', 'X', '[', '3', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '2', ']', 'X', '[', '3',
      ']', 'X', '[', '4', ']', 'X', '[', '5', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']', 'Z', '[', '2', ']', 'Z', '[', '3', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '2', ']', 'Z', '[', '3',
      ']', 'Z', '[', '4', ']', 'Z', '[', '5', ']']),
    (4, ['l', 'o', 'g', 'X', '[', '0', ']', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']']),
    (4, ['l', 'o', 'g', 'X', '[', '1', ']', ' ', 'X', '[', '1', ']', 'X', '[', '2',
      ']', 'X', '[', '4', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '0', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '2',
      ']', 'Z', '[', '4', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '1', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']']),
    (0, ['p', 'r', 'o', 'g', 'r', 'a', 'm', '[', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', ':', ' ', '1', ',', ' ', 'c', ':', ' ', '0', ',', ' ', 'a', 'n',
      'c', 'i', 'l', 'l', 'a', ':', ' ', '8', ']', ' ', '(', 'L', 'P', '2', '[',
      '1', ']', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a', 't', 'a', ')', ':']),
    (2, ['e', 'x', 't', 'r', 'a', 'c', 't', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', '[', '0', ']', '[', '0', ']', ' ', 'r', 'o', 'u', 'n', 'd', 's',
      '=', '2', ' ', 'u', 's', 'i', 'n', 'g', ' ', 'a', 'n', 'c', 'i', 'l', 'l',
      'a', '[', '0', ',', '8', ')', ' ', '-', '>', ' ', 's', 'y', 'n', 'd', 'r',
      'o', 'm', 'e', '[', '0', ',', '8', ')']),
    (2, ['d', 'e', 'c', 'o', 'd', 'e', ' ', 'r', 'o', 'u', 'n', 'd', 's', '=', '2',
      ' ', 's', 'y', 'n', 'd', 'r', 'o', 'm', 'e', '[', '0', ',', '8', ')'])]

theorem lp2Two_lines : ArtifactRead.lines lp2Two = lp2TwoLines := by
  unfold ArtifactRead.lines ArtifactSurface.significantChars lp2Two
  simp only [String.toList_ofList]
  rfl

theorem lp2Two_code : declarations lp2Two = some [lp2.sourceCode] := by
  unfold declarations
  rw [lp2Two_lines]
  decide +kernel

def lp2SlowLines : ArtifactRead.Lines := [
    (0, ['c', 'o', 'd', 'e', 's', ':']),
    (2, ['L', 'P', '2', ' ', '[', '[', '6', ',', '2', ',', '2', ']', ']', ':']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']', 'X', '[', '2', ']', 'X', '[', '3', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '2', ']', 'X', '[', '3',
      ']', 'X', '[', '4', ']', 'X', '[', '5', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']', 'Z', '[', '2', ']', 'Z', '[', '3', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '2', ']', 'Z', '[', '3',
      ']', 'Z', '[', '4', ']', 'Z', '[', '5', ']']),
    (4, ['l', 'o', 'g', 'X', '[', '0', ']', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']']),
    (4, ['l', 'o', 'g', 'X', '[', '1', ']', ' ', 'X', '[', '1', ']', 'X', '[', '2',
      ']', 'X', '[', '4', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '0', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '2',
      ']', 'Z', '[', '4', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '1', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']']),
    (0, ['p', 'r', 'o', 'g', 'r', 'a', 'm', '[', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', ':', ' ', '1', ',', ' ', 'c', ':', ' ', '0', ',', ' ', 'a', 'n',
      'c', 'i', 'l', 'l', 'a', ':', ' ', '4', ']', ' ', '(', 'L', 'P', '2', '[',
      '1', ']', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a', 't', 'a', ')', ':']),
    (2, ['e', 'x', 't', 'r', 'a', 'c', 't', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', '[', '0', ']', '[', '0', ']', ' ', 'r', 'o', 'u', 'n', 'd', 's',
      '=', '1', ' ', 'u', 's', 'i', 'n', 'g', ' ', 'a', 'n', 'c', 'i', 'l', 'l',
      'a', '[', '0', ',', '4', ')', ' ', '-', '>', ' ', 's', 'y', 'n', 'd', 'r',
      'o', 'm', 'e', '[', '0', ',', '4', ')']),
    (2, ['d', 'e', 'c', 'o', 'd', 'e', ' ', 'r', 'o', 'u', 'n', 'd', 's', '=', '1',
      ' ', 's', 'y', 'n', 'd', 'r', 'o', 'm', 'e', '[', '0', ',', '4', ')'])]

theorem lp2Slow_lines : ArtifactRead.lines lp2Slow = lp2SlowLines := by
  unfold ArtifactRead.lines ArtifactSurface.significantChars lp2Slow
  simp only [String.toList_ofList]
  rfl

theorem lp2Slow_code : declarations lp2Slow = some [lp2.sourceCode] := by
  unfold declarations
  rw [lp2Slow_lines]
  decide +kernel

def steaneOneLines : ArtifactRead.Lines := [
    (0, ['c', 'o', 'd', 'e', 's', ':']),
    (2, ['S', 't', 'e', 'a', 'n', 'e', ' ', '[', '[', '7', ',', '1', ',', '3', ']',
      ']', ':']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '3', ']', 'X', '[', '4',
      ']', 'X', '[', '5', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '1', ']', 'X', '[', '2',
      ']', 'X', '[', '5', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '0', ']', 'X', '[', '2',
      ']', 'X', '[', '4', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '3', ']', 'Z', '[', '4',
      ']', 'Z', '[', '5', ']', 'Z', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '1', ']', 'Z', '[', '2',
      ']', 'Z', '[', '5', ']', 'Z', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '0', ']', 'Z', '[', '2',
      ']', 'Z', '[', '4', ']', 'Z', '[', '6', ']']),
    (4, ['l', 'o', 'g', 'X', '[', '0', ']', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']', 'X', '[', '2', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '0', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']', 'Z', '[', '2', ']']),
    (0, ['p', 'r', 'o', 'g', 'r', 'a', 'm', '[', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', ':', ' ', '1', ',', ' ', 'c', ':', ' ', '0', ',', ' ', 'a', 'n',
      'c', 'i', 'l', 'l', 'a', ':', ' ', '6', ']', ' ', '(', 'S', 't', 'e', 'a',
      'n', 'e', '[', '1', ']', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a', 't', 'a',
      ')', ':']),
    (2, ['e', 'x', 't', 'r', 'a', 'c', 't', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', '[', '0', ']', '[', '0', ']', ' ', 'r', 'o', 'u', 'n', 'd', 's',
      '=', '1', ' ', 'u', 's', 'i', 'n', 'g', ' ', 'a', 'n', 'c', 'i', 'l', 'l',
      'a', '[', '0', ',', '6', ')', ' ', '-', '>', ' ', 's', 'y', 'n', 'd', 'r',
      'o', 'm', 'e', '[', '0', ',', '6', ')']),
    (2, ['d', 'e', 'c', 'o', 'd', 'e', ' ', 'r', 'o', 'u', 'n', 'd', 's', '=', '1',
      ' ', 's', 'y', 'n', 'd', 'r', 'o', 'm', 'e', '[', '0', ',', '6', ')'])]

theorem steaneOne_lines : ArtifactRead.lines steaneOne = steaneOneLines := by
  unfold ArtifactRead.lines ArtifactSurface.significantChars steaneOne
  simp only [String.toList_ofList]
  rfl

theorem steaneOne_code : declarations steaneOne = some [steane.sourceCode] := by
  unfold declarations
  rw [steaneOne_lines]
  decide +kernel

def steaneTwoLines : ArtifactRead.Lines := [
    (0, ['c', 'o', 'd', 'e', 's', ':']),
    (2, ['S', 't', 'e', 'a', 'n', 'e', ' ', '[', '[', '7', ',', '1', ',', '3', ']',
      ']', ':']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '3', ']', 'X', '[', '4',
      ']', 'X', '[', '5', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '1', ']', 'X', '[', '2',
      ']', 'X', '[', '5', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '0', ']', 'X', '[', '2',
      ']', 'X', '[', '4', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '3', ']', 'Z', '[', '4',
      ']', 'Z', '[', '5', ']', 'Z', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '1', ']', 'Z', '[', '2',
      ']', 'Z', '[', '5', ']', 'Z', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '0', ']', 'Z', '[', '2',
      ']', 'Z', '[', '4', ']', 'Z', '[', '6', ']']),
    (4, ['l', 'o', 'g', 'X', '[', '0', ']', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']', 'X', '[', '2', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '0', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']', 'Z', '[', '2', ']']),
    (0, ['p', 'r', 'o', 'g', 'r', 'a', 'm', '[', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', ':', ' ', '1', ',', ' ', 'c', ':', ' ', '0', ',', ' ', 'a', 'n',
      'c', 'i', 'l', 'l', 'a', ':', ' ', '1', '2', ']', ' ', '(', 'S', 't', 'e',
      'a', 'n', 'e', '[', '1', ']', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a', 't',
      'a', ')', ':']),
    (2, ['e', 'x', 't', 'r', 'a', 'c', 't', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', '[', '0', ']', '[', '0', ']', ' ', 'r', 'o', 'u', 'n', 'd', 's',
      '=', '2', ' ', 'u', 's', 'i', 'n', 'g', ' ', 'a', 'n', 'c', 'i', 'l', 'l',
      'a', '[', '0', ',', '1', '2', ')', ' ', '-', '>', ' ', 's', 'y', 'n', 'd',
      'r', 'o', 'm', 'e', '[', '0', ',', '1', '2', ')']),
    (2, ['d', 'e', 'c', 'o', 'd', 'e', ' ', 'r', 'o', 'u', 'n', 'd', 's', '=', '2',
      ' ', 's', 'y', 'n', 'd', 'r', 'o', 'm', 'e', '[', '0', ',', '1', '2', ')'])]

theorem steaneTwo_lines : ArtifactRead.lines steaneTwo = steaneTwoLines := by
  unfold ArtifactRead.lines ArtifactSurface.significantChars steaneTwo
  simp only [String.toList_ofList]
  rfl

theorem steaneTwo_code : declarations steaneTwo = some [steane.sourceCode] := by
  unfold declarations
  rw [steaneTwo_lines]
  decide +kernel

def steaneSlowLines : ArtifactRead.Lines := [
    (0, ['c', 'o', 'd', 'e', 's', ':']),
    (2, ['S', 't', 'e', 'a', 'n', 'e', ' ', '[', '[', '7', ',', '1', ',', '3', ']',
      ']', ':']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '3', ']', 'X', '[', '4',
      ']', 'X', '[', '5', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '1', ']', 'X', '[', '2',
      ']', 'X', '[', '5', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'X', '[', '0', ']', 'X', '[', '2',
      ']', 'X', '[', '4', ']', 'X', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '3', ']', 'Z', '[', '4',
      ']', 'Z', '[', '5', ']', 'Z', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '1', ']', 'Z', '[', '2',
      ']', 'Z', '[', '5', ']', 'Z', '[', '6', ']']),
    (4, ['s', 't', 'a', 'b', ' ', ' ', ' ', ' ', 'Z', '[', '0', ']', 'Z', '[', '2',
      ']', 'Z', '[', '4', ']', 'Z', '[', '6', ']']),
    (4, ['l', 'o', 'g', 'X', '[', '0', ']', ' ', 'X', '[', '0', ']', 'X', '[', '1',
      ']', 'X', '[', '2', ']']),
    (4, ['l', 'o', 'g', 'Z', '[', '0', ']', ' ', 'Z', '[', '0', ']', 'Z', '[', '1',
      ']', 'Z', '[', '2', ']']),
    (0, ['p', 'r', 'o', 'g', 'r', 'a', 'm', '[', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', ':', ' ', '1', ',', ' ', 'c', ':', ' ', '0', ',', ' ', 'a', 'n',
      'c', 'i', 'l', 'l', 'a', ':', ' ', '6', ']', ' ', '(', 'S', 't', 'e', 'a',
      'n', 'e', '[', '1', ']', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a', 't', 'a',
      ')', ':']),
    (2, ['e', 'x', 't', 'r', 'a', 'c', 't', ' ', 'L', 'o', 'g', 'i', 'c', 'D', 'a',
      't', 'a', '[', '0', ']', '[', '0', ']', ' ', 'r', 'o', 'u', 'n', 'd', 's',
      '=', '1', ' ', 'u', 's', 'i', 'n', 'g', ' ', 'a', 'n', 'c', 'i', 'l', 'l',
      'a', '[', '0', ',', '6', ')', ' ', '-', '>', ' ', 's', 'y', 'n', 'd', 'r',
      'o', 'm', 'e', '[', '0', ',', '6', ')']),
    (2, ['d', 'e', 'c', 'o', 'd', 'e', ' ', 'r', 'o', 'u', 'n', 'd', 's', '=', '1',
      ' ', 's', 'y', 'n', 'd', 'r', 'o', 'm', 'e', '[', '0', ',', '6', ')'])]

theorem steaneSlow_lines : ArtifactRead.lines steaneSlow = steaneSlowLines := by
  unfold ArtifactRead.lines ArtifactSurface.significantChars steaneSlow
  simp only [String.toList_ofList]
  rfl

theorem steaneSlow_code : declarations steaneSlow = some [steane.sourceCode] := by
  unfold declarations
  rw [steaneSlow_lines]
  decide +kernel

theorem lp2_inputs : ∀ text ∈ [lp2One, lp2Two, lp2Slow],
    declarations text = some [lp2.sourceCode] := by
  simp only [List.forall_mem_cons]
  refine ⟨lp2One_code, lp2Two_code, lp2Slow_code, ?_⟩
  intro text h
  cases h

theorem steane_inputs : ∀ text ∈ [steaneOne, steaneTwo, steaneSlow],
    declarations text = some [steane.sourceCode] := by
  simp only [List.forall_mem_cons]
  refine ⟨steaneOne_code, steaneTwo_code, steaneSlow_code, ?_⟩
  intro text h
  cases h

/-- Every parsed source code has exactly the stabilizers used by the scheduled circuit proofs. -/
theorem lp2_input_stabilizers (text : String) (h : text ∈ [lp2One, lp2Two, lp2Slow]) :
    ((declarations text).bind List.head?).bind
        (fun c ↦ (CodeInterpretation.interpretCode c).map (fun s ↦ s.checks)) =
      some lp2.code.toStabilizers := by
  rw [lp2_inputs text h]
  exact lp2.source_stabilizers

theorem steane_input_stabilizers (text : String)
    (h : text ∈ [steaneOne, steaneTwo, steaneSlow]) :
    ((declarations text).bind List.head?).bind
        (fun c ↦ (CodeInterpretation.interpretCode c).map (fun s ↦ s.checks)) =
      some steane.code.toStabilizers := by
  rw [steane_inputs text h]
  exact steane.source_stabilizers

#verify_clean lp2_inputs
#verify_clean steane_inputs
#verify_clean lp2_input_stabilizers
#verify_clean steane_input_stabilizers
end FormalRV.Examples.ScheduledExtraction.QecInputs
