import FormalRV.QParamQEC.Syntax
import FormalRV.Verifier.ProofGate

/-!
# Executable equality for complete source files

This module proves `source_eq_of_beq`: executable structural equality (`==`) of two optional source files
implies equality. Large artifact association checks can use the kernel's decision procedure instead of
elaborator-level normalization.
-/

deriving instance DecidableEq for FormalRV.QParamPPM.PPMGadget
deriving instance DecidableEq for FormalRV.QParamQEC.Syntax.SourceFile

-- A Boolean comparison avoids constructing and reducing nested equality proofs
-- for every intermediate AST node during artifact checking. Lawfulness connects
-- the result back to exactly the same propositional equality.
deriving instance BEq, ReflBEq, LawfulBEq for FormalRV.QParamPPM.QParamPPMAST
deriving instance BEq, ReflBEq, LawfulBEq for FormalRV.QParamPPM.PPMGadget
deriving instance BEq, ReflBEq, LawfulBEq for FormalRV.QParamQEC.Syntax.SourceFile

namespace FormalRV.Compile.SourceFileEquality

theorem source_eq_of_beq (a b : Option FormalRV.QParamQEC.Syntax.SourceFile)
    (accepted : (a == b) = true) : a = b := beq_iff_eq.mp accepted

#verify_clean source_eq_of_beq
end FormalRV.Compile.SourceFileEquality
