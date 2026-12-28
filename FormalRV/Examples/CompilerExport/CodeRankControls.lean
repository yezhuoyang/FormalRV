import FormalRV.Compile.Code.CodeRankCertificate

/-! Rank certificates are checked against actual code supports, including redundant and Y rows. -/

namespace FormalRV.Examples.CompilerExport.CodeRankControls

open FormalRV.QParamQEC.Syntax
open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.CodeRankCertificate

def unitVector (n index : Nat) : BinaryVector n := fun j ↦ if j.val = index then 1 else 0

/-- The compiler's distance-three rotated-surface declaration, read back in execution controls. -/
def surface3 : CodeBlock :=
  { name := "Surface", n := 9, k := 1, d := 3
    stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [1, 2]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1, 3, 4]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [4, 5, 7, 8]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [6, 7]),
      (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 3]),
      (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [1, 2, 4, 5]),
      (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [3, 4, 6, 7]),
      (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [5, 8])]
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 3, 6])], logZ :=
      [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 1, 2])] }

def surface3Witness : Witness surface3 where
  rank := 8
  basisIndex := id
  dual i := unitVector 9 (![2, 0, 5, 6, 9, 10, 15, 17] i)
  coefficients i j := if i.val = j.val then 1 else 0

theorem surface3_accepts : check surface3 surface3Witness = true := by decide +kernel

def steaneWitness : Witness steane where
  rank := 6
  basisIndex := id
  dual i := unitVector 7 (![3, 1, 0, 10, 8, 7] i)
  coefficients i j := if i.val = j.val then 1 else 0

def lp2Witness : Witness lp2 where
  rank := 4
  basisIndex := id
  dual i := unitVector 6 (![0, 4, 6, 10] i)
  coefficients i j := if i.val = j.val then 1 else 0

theorem steane_accepts : check steane steaneWitness = true := by decide
theorem lp2_accepts : check lp2 lp2Witness = true := by decide

def steaneCertificate : Certificate steane := ⟨steaneWitness, steane_accepts⟩
def lp2Certificate : Certificate lp2 := ⟨lp2Witness, lp2_accepts⟩

theorem steane_actual_rank : Module.finrank (ZMod 2) (stabilizerSpan steane) = 6 :=
  steaneWitness.finrank steaneCertificate.valid

theorem lp2_actual_rank : Module.finrank (ZMod 2) (stabilizerSpan lp2) = 4 :=
  lp2Witness.finrank lp2Certificate.valid

theorem steane_logical_count :
    steane.n - Module.finrank (ZMod 2) (stabilizerSpan steane) = 1 :=
  steaneCertificate.logical_count

def underdeclared : CodeBlock :=
  { name := "Underdeclared", n := 2, k := 1, d := 1, stabs := []
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0])], logZ :=
    [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0])] }

theorem underdeclared_old_checker_accepts : checkCode underdeclared = true := by decide

theorem underdeclared_no_certificate (c : Certificate underdeclared) : False := by
  have h := c.rank_correct
  have hz : stabilizerSpan underdeclared = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _⟩
    exact Fin.elim0 i
  rw [hz] at h
  norm_num [underdeclared] at h

def inconsistent : CodeBlock :=
  { name := "Inconsistent", n := 3, k := 1, d := 1
    stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .y [0, 1]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 1])]
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [2])], logZ :=
      [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [2])] }

theorem inconsistent_old_checker_accepts : checkCode inconsistent = true := by decide
theorem inconsistent_signed_refusal : ¬ SignedConsistent inconsistent := by decide
theorem inconsistent_no_certificate (c : Certificate inconsistent) : False :=
  inconsistent_signed_refusal c.signed_consistent

def inconsistentWitness : Witness inconsistent where
  rank := 2
  basisIndex i := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  dual i := if i = 0 then unitVector 3 0 + unitVector 3 3 else unitVector 3 3
  coefficients i j := if i.val = 2 ∨ i.val = j.val then 1 else 0

theorem inconsistent_binary_witness_valid : inconsistentWitness.Valid := by decide
theorem inconsistent_rank_alone_correct :
    Module.finrank (ZMod 2) (stabilizerSpan inconsistent) + inconsistent.k = inconsistent.n := by
  rw [inconsistentWitness.finrank inconsistent_binary_witness_valid]
  decide

/-- A positive Y generator is supported; CSS shape is not required for rank/sign checking. -/
def noncss : CodeBlock :=
  { name := "YYXX", n := 3, k := 1, d := 1
    stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .y [0, 1]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1])]
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [2])], logZ :=
      [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [2])] }

def noncssWitness : Witness noncss where
  rank := 2
  basisIndex := id
  dual i := if i = 0 then unitVector 3 3 else unitVector 3 0 + unitVector 3 3
  coefficients i j := if i.val = j.val then 1 else 0

theorem noncss_accepts : check noncss noncssWitness = true := by decide

/-- Repeated checks are legal and do not inflate the rank. -/
def redundant : CodeBlock :=
  { name := "Redundant", n := 3, k := 1, d := 1
    stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 1]),
    (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1])]
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [2])], logZ :=
      [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [2])] }

def redundantWitness : Witness redundant where
  rank := 2
  basisIndex i := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  dual i := unitVector 3 (if i = 0 then 0 else 3)
  coefficients i j := if (if i.val = 1 then 1 else 0) = j.val then 1 else 0

theorem redundant_accepts : check redundant redundantWitness = true := by decide
theorem redundant_actual_rank :
    Module.finrank (ZMod 2) (stabilizerSpan redundant) = 2 :=
  redundantWitness.finrank (Certificate.valid ⟨redundantWitness, redundant_accepts⟩)

theorem wrong_dual_refused :
    check steane { steaneWitness with dual := fun _ ↦ 0 } = false := by decide
theorem wrong_reconstruction_refused :
    check redundant { redundantWitness with coefficients := fun _ _ ↦ 0 } = false := by decide

def steaneX : BinaryVector 7 :=
  supportVector 7 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1, 2])
def steaneZdual : BinaryVector 7 :=
  supportVector 7 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1, 2])

theorem steane_target_separated : separates steaneWitness steaneX steaneZdual = true := by decide
theorem stabilizer_target_not_separated :
    separates steaneWitness (row steane ⟨0, by decide⟩) steaneZdual = false := by decide

theorem steane_merged_actual_rank :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (FormalRV.Compile.MergedRank.merged (K := ZMod 2)
        steaneWitness.basis steaneX))) = 8 :=
  steaneCertificate.merged_rank steaneX steaneZdual steane_target_separated

theorem steane_merged_logical_count :
    steane.n + 1 - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (FormalRV.Compile.MergedRank.merged (K := ZMod 2)
        (row steane) steaneX))) = 0 :=
  steaneCertificate.merged_logical_count steaneX steaneZdual steane_target_separated

theorem steane_identity_preserves_logical_count :
    steane.n + 1 - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (FormalRV.Compile.MergedRank.merged (K := ZMod 2)
        (row steane) 0))) = 1 :=
  steaneCertificate.merged_stabilizer_logical_count 0 (fun _ ↦ 0) (by decide)

theorem redundant_stabilizer_preserves_logical_count :
    redundant.n + 1 - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (FormalRV.Compile.MergedRank.merged (K := ZMod 2)
        (row redundant) (row redundant ⟨0, by decide⟩)))) = 1 :=
  Certificate.merged_stabilizer_logical_count ⟨redundantWitness, redundant_accepts⟩
    (row redundant ⟨0, by decide⟩) (fun i ↦ if i.val = 0 then 1 else 0) (by decide)

#verify_clean steane_accepts
#verify_clean surface3_accepts
#verify_clean lp2_accepts
#verify_clean steane_actual_rank
#verify_clean lp2_actual_rank
#verify_clean steane_logical_count
#verify_clean underdeclared_old_checker_accepts
#verify_clean underdeclared_no_certificate
#verify_clean inconsistent_old_checker_accepts
#verify_clean inconsistent_signed_refusal
#verify_clean inconsistent_no_certificate
#verify_clean inconsistent_binary_witness_valid
#verify_clean inconsistent_rank_alone_correct
#verify_clean noncss_accepts
#verify_clean redundant_accepts
#verify_clean redundant_actual_rank
#verify_clean wrong_dual_refused
#verify_clean wrong_reconstruction_refused
#verify_clean steane_target_separated
#verify_clean stabilizer_target_not_separated
#verify_clean steane_merged_actual_rank
#verify_clean steane_merged_logical_count
#verify_clean steane_identity_preserves_logical_count
#verify_clean redundant_stabilizer_preserves_logical_count

end FormalRV.Examples.CompilerExport.CodeRankControls
