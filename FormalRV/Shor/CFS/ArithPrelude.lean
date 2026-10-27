-- Modular arithmetic + the `[MOD n]` / `[ZMOD n]` notations and ModEq lemmas.
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
-- ZMod (residues), CRT, natCast bridges.
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Int.Basic
-- Finite-field number theory: Fermat's little theorem `ZMod.pow_card_sub_one_eq_one`,
-- used by the discrete-log reduction / CRT-basis files downstream.
import Mathlib.FieldTheory.Finite.Basic
-- `Nat.dist` and `Real.sqrt` (+ sq/mul_self lemmas): the small analytic surface the
-- Ekerå success / period-finding / deviation consumers need transitively.
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
-- Finite products/sums over Finset / Fin (RNS product moduli, telescoping).
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
-- Int divisibility / order lemmas used in the no-wrap interval arguments.
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Divisibility.Basic
-- The arithmetic tactic surface (omega is core).
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Shared Mathlib import surface for the CFS residue arithmetic

This module contains no declarations: it imports the narrow union of Mathlib that the CFS
residue-arithmetic files (RNS, modular arithmetic, CRT, group residues) use, so that every file
importing it, directly or transitively, is self-sufficient without the full `Mathlib` umbrella. It
also carries the small analytic surface that the Ekerå success and period-finding consumers need
transitively (`Nat.dist`, `Real.sqrt`, the complex exponential and `Circle`). Files with heavier
file-local analysis import their own extra modules on top.
-/
