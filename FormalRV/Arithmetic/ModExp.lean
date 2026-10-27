import FormalRV.Arithmetic.ModExp.ModExpDef
import FormalRV.Arithmetic.ModExp.ModExpCorrectness
import FormalRV.Arithmetic.ModExp.ModExpResource

/-!
# Modular-exponentiation oracle family

This module re-exports the modular-exponentiation oracle family: `ModExpDef` defines the squared-power
chain of in-place modular multipliers (`our_modmult_family`, the generic `modexpOracleFamily` and its
SQIR-layout instance `modexpFamilyMCP`), `ModExpCorrectness` proves that the family is a `ModMulImpl`
and gives Shor's success-probability bound (`Shor_correct_with_verified_modexp`), and `ModExpResource`
gives exact T-counts of two count-only mod-exp-shaped multiplier chains.
-/
