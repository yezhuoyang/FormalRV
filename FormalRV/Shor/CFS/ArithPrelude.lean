/-
  FormalRV.Shor.CFS.ArithPrelude — the shared NARROW Mathlib import surface for the CFS
  residue-arithmetic files (RNS / modular arithmetic / CRT / group residues).

  These files previously each did `import Mathlib` (the whole ~7500-module umbrella) and,
  because most CFS files carry no Mathlib import of their own, the umbrella flowed
  transitively to the whole subtree.  Narrowing an individual file broke its importers
  (they lost transitively-provided `ZMod`/`Nat.Prime`/…).  This module is the coordinated
  fix: ONE narrow union of the arithmetic Mathlib the residue component actually uses, so
  every file that imports it (directly or transitively) is self-sufficient — no file relies
  on another re-exporting the full umbrella.

  Contains NO declarations; it is purely an import surface.  Analysis-heavy CFS files
  (trigamma/Ekerå special functions) keep their own analysis imports; this is arithmetic only.
-/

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
