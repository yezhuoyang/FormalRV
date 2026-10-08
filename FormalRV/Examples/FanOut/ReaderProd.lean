import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Verifier.ProofGate

/-!
# The reader on a printed `fuse-fanout` merge

One merge line of `compiler/_scratch/fuse-fanout-chain-20261005/cold/Gidney2025.guard.qec`
(line 32258) and its extraction: the `PROD` part is read into `MergedBlock.fan`, the extraction
copies it into `ExtractSite.efan`, and a malformed `PROD` refuses the line.
-/

namespace FormalRV.Examples.FanOut.ReaderProd

open FormalRV.Compile.ArtifactRead
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC (parseIdxChars)

def mergeLine : String :=
  "merged_operand_1 LogicDataMerged1 = merge X[LogicalAncilla[0][0]] * PROD qecSpecial37 from 0 to W if p/2^qecSpecial37%2 . X[Hot2[rv_database + qecSpecial37*3 - 1376][0]] with ancilla[31251,31252) checks ancilla[31252,31302) -> c[50,100) commuting=proved"

def extractLine : String :=
  "extract LogicDataMerged1[0][0] rounds=25 using ancilla[31302,(W + 1)*15600 + 31302) -> syndrome[31200,(W + 1)*15600 + 31200)"

theorem merge_reads_fan :
    (match readTargetLeaf 0 [] mergeLine.toList with
      | some (.mergeOp axis (some m), parents) =>
          axis == [⟨"LogicalAncilla", .lit 0, .lit 0, .x, 0⟩] &&
            m.fan.map (fun f ↦ (f.binder, f.lo, f.hi, f.factor.lfam)) ==
              some ("qecSpecial37", .lit 0, .var "W", "Hot2") &&
            parents.map (·.1) == ["LogicDataMerged1"]
      | _ => false) = true := by
  decide +kernel

theorem merge_reads_mask :
    (match readTargetLeaf 0 [] mergeLine.toList with
      | some (.mergeOp _ (some m), _) => m.fan.map (·.mask)
      | _ => none) = parseIdxChars "p/2^qecSpecial37%2".toList := by
  decide +kernel

theorem extract_copies_fan :
    (match readTargetLeaf 0 [] mergeLine.toList with
      | some (.mergeOp _ (some m), parents) =>
          match readTargetLeaf 0 parents extractLine.toList with
          | some (.extract _ (some site), _) => site.efan == m.fan && site.eparents.map List.length == some 1
          | _ => false
      | _ => false) = true := by
  decide +kernel

theorem malformed_prod_refused :
    readTargetLeaf 0 [] "m LogicDataMerged1 = merge X[LogicalAncilla[0][0]] * PROD v from 0 W if p . X[Hot2[v][0]] with ancilla[0,1) checks ancilla[1,51) -> c[0,50) commuting=proved".toList = none := by
  decide +kernel

#verify_clean merge_reads_fan
#verify_clean merge_reads_mask
#verify_clean extract_copies_fan
#verify_clean malformed_prod_refused

end FormalRV.Examples.FanOut.ReaderProd
