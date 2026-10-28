import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue

/-!
# The numeric conditions of the preparation proof

This module states `Conditions`, the numeric input conditions the exact preparation theorem consumes:
the padding, modulus and inverse bounds and the disjointness of the registers. The caller binding
supplies scalar values only; these conditions are to be read back from the parsed source row through the
expression evaluator.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoarePreparationRequires

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1
open FormalRV.Shor.Program.GateLang
open HoareLoadedPreparation HoareSourceLayoutValue

/-- The numeric input conditions consumed by the existing exact preparation theorem. -/
structure Conditions (dim bits cm N Ninv pb wb ab db EW expBits ctrl : Nat) : Prop where
  padding : cm ≤ bits
  modulus_gt_one : 1 < N
  modulus_fits : N < 2 ^ bits
  inverse : N * Ninv % 2 ^ bits = 1
  inverse_fits : Ninv < 2 ^ bits
  work_disjoint : pb + bits ≤ wb
  work_before_scratch : wb + bits ≤ ab
  scratch_disjoint : ab + bits ≤ db
  scratch_before_exponent : db + bits + 1 ≤ EW
  exponent_before_control : EW + expBits ≤ ctrl
  control_fits : ctrl < dim
  coset_capacity : N * 2 ^ cm ≤ 2 ^ bits

end FormalRV.Audit.GidneyEkera2021.HoarePreparationRequires
