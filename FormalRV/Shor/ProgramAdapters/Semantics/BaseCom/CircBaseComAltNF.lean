/-
  FormalRV.Shor.ProgramAdapters.CircBaseComAltNF
  ═══════════════════════════════════════════════
  ★★★★★ **THE MEASURED-FRAGMENT COLLAPSE — STEP 3: the alternating normal form.**

  Step 1 (`CircBaseComMeasFragment`) collapses the measurement-FREE fragment to one `BaseUCom`, and
  proves no `Com.embedU` target can ever cover `Com.meas` (`meas_c_eval_is_a_branch_sum`).  Step 3
  supplies the target that can: a flat **list of atoms**, each atom either a unitary block or a
  measurement with unitary branches.

  ## Why a list, and why this is the right normal form

  Two facts make it work, and both are cheap:

  * **`useq` associativity is `rfl` on `c_eval`.**  `c_eval (useq (useq a b) c) ρ` and
    `c_eval (useq a (useq b c)) ρ` both reduce to `c_eval c (c_eval b (c_eval a ρ))`
    (`DensitySem.lean:39`).  So re-nesting a `useq` tree to the right is free — no lemma needed
    beyond `c_useq_congr`.
  * **Every `Com.meas` the frozen program emits has measurement-free branches.**
    `.measure q _` lowers to `Com.meas n cskip cskip` and `.cif c b` to `Com.meas n b' cskip`
    (`GateLangLower.lean:78-83`), and the program's two measured idioms are
    `cphaseC c b k = .cif c (.Rz b k)` and `mzRecord q rec = .seq (.measure q q) (.cif q (.CX ; .X))`
    (`GateLang.lean:206, :222`) — both with unitary bodies.  So step 1 applies to each branch.

  ⇒ `flattenSC` turns any such command into `List (Atom dim)`, and `flattenSC_sound` proves the
  chain is `c_equiv` to the original.  That is the normal form the semi-classical read needs.

  ## Scope, stated exactly

  This module normalises the SHAPE.  It does not evaluate the chain, and it does not claim the frozen
  program is in the fragment — `flattenSC` returns `Option` precisely so a caller must exhibit that.
  What it removes is the structural obstruction: after this, a measured command HAS a canonical form
  to induct over, which `Com.embedU` could never provide.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComMeasFragment
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircBaseComAltNF

open FormalRV.Framework
open FormalRV.Framework.BaseCom
  (c_eval c_equiv c_useq_congr c_meas_congr c_equiv_useq_embedU_embedU)
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment
  (measFree measFreeB flattenU measFree_collapses measFree_of_measFreeB)

set_option autoImplicit false

/-! ## §1. ATOMS AND CHAINS -/

/-- One step of the normal form: a unitary block, or a measurement with unitary branches. -/
inductive Atom (dim : Nat) : Type
  | uni : BaseUCom dim → Atom dim
  | mea : Nat → BaseUCom dim → BaseUCom dim → Atom dim

/-- The command an atom denotes. -/
def Atom.toCom {dim : Nat} : Atom dim → BaseCom dim
  | .uni u => Com.embedU u
  | .mea n a b => Com.meas n (Com.embedU a) (Com.embedU b)

/-- The right-nested chain of a list of atoms — the normal form itself. -/
def chain {dim : Nat} : List (Atom dim) → BaseCom dim
  | [] => Com.cskip
  | a :: rest => Com.useq a.toCom (chain rest)

/-- **Chains concatenate.**  `chain (x ++ y) ⩮ chain x ; chain y`.  The whole content is that `useq`
    re-nests to the right for free (`rfl` on `c_eval`), which is what makes a LIST the right target. -/
theorem chain_append {dim : Nat} :
    ∀ (x y : List (Atom dim)), c_equiv (chain (x ++ y)) (Com.useq (chain x) (chain y)) := by
  intro x
  induction x with
  | nil => intro y; rfl
  | cons a xs ih =>
      intro y
      show c_equiv (Com.useq a.toCom (chain (xs ++ y)))
        (Com.useq (Com.useq a.toCom (chain xs)) (chain y))
      exact (c_useq_congr a.toCom a.toCom (chain (xs ++ y))
        (Com.useq (chain xs) (chain y)) rfl (ih y))

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComAltNF.chain_append

/-! ## §2. THE FLATTENER

`Option`-valued: a `Com.meas` whose branches are NOT measurement-free is refused, so a caller cannot
silently normalise something outside the fragment. -/

/-- Flatten a semi-classical command into a list of atoms. -/
def flattenSC {dim : Nat} : BaseCom dim → Option (List (Atom dim))
  | Com.cskip => some []
  | Com.embedU u => some [Atom.uni u]
  | Com.useq a b =>
      match flattenSC a, flattenSC b with
      | some x, some y => some (x ++ y)
      | _, _ => none
  | Com.meas n a b =>
      if measFreeB a && measFreeB b then
        some [Atom.mea n (flattenU a) (flattenU b)]
      else none

/-! ## §3. ★★★★★ SOUNDNESS -/

/-- **★★★★★ THE NORMAL FORM IS FAITHFUL.**  Whenever `flattenSC` succeeds, the flat chain has the same
    channel as the original command.

    Induction on the command.  `cskip`/`embedU` are `rfl` up to the trailing `cskip`; `useq` is
    `c_useq_congr` then `chain_append`; `meas` replaces each branch by its named unitary using step 1's
    `measFree_collapses`, via `c_meas_congr`. -/
theorem flattenSC_sound {dim : Nat} (hd : 0 < dim) :
    ∀ (c : BaseCom dim) (l : List (Atom dim)), flattenSC c = some l → c_equiv c (chain l) := by
  intro c
  induction c with
  | cskip => intro l h; cases h; rfl
  | embedU u => intro l h; cases h; rfl
  | useq a b iha ihb =>
      intro l h
      revert h
      show (match flattenSC a, flattenSC b with
            | some x, some y => some (x ++ y) | _, _ => none) = some l → _
      cases hx : flattenSC a with
      | none => simp [hx]
      | some x =>
        cases hy : flattenSC b with
        | none => simp [hx, hy]
        | some y =>
          intro h
          have hl : x ++ y = l := by simpa [hx, hy] using h
          subst hl
          exact (c_useq_congr a (chain x) b (chain y) (iha x hx) (ihb y hy)).trans
            (chain_append x y).symm
  | meas n a b _ _ =>
      intro l h
      revert h
      show (if measFreeB a && measFreeB b then
              some [Atom.mea n (flattenU a) (flattenU b)] else none) = some l → _
      cases hm : (measFreeB a && measFreeB b) with
      | false => simp [hm]
      | true =>
        intro h
        have hl : [Atom.mea n (flattenU a) (flattenU b)] = l := by simpa [hm] using h
        subst hl
        have hab := Bool.and_eq_true_iff.mp hm
        have ha := measFree_collapses hd a (measFree_of_measFreeB a hab.1)
        have hb := measFree_collapses hd b (measFree_of_measFreeB b hab.2)
        exact c_meas_congr n ha hb

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComAltNF.flattenSC_sound

/-! ## §4. THE BOUNDARY AND THE CONTROLS -/

/-- ⚠★★★★ **THE FLATTENER REFUSES A NESTED MEASUREMENT.**  A `Com.meas` whose branch itself measures is
    outside the fragment and returns `none` — so §3 cannot be applied to it by accident. -/
theorem flattenSC_refuses_nested_meas {dim : Nat} (n m : Nat) (c₁ c₂ : BaseCom dim) :
    flattenSC (Com.meas n (Com.meas m c₁ c₂) Com.cskip) = none := by
  show (if measFreeB (Com.meas m c₁ c₂) && measFreeB (Com.cskip : BaseCom dim) then _ else _) = none
  simp [measFreeB]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComAltNF.flattenSC_refuses_nested_meas

/-- ⚠★★★ **AND IT ACCEPTS THE TWO IDIOMS THE FROZEN PROGRAM ACTUALLY EMITS.**  `.measure` lowers to
    `Com.meas n cskip cskip`, and `.cif` with a unitary body to `Com.meas n (embedU u) cskip`.  Both
    flatten, so §3 is not vacuous on the objects that matter. -/
theorem flattenSC_accepts_the_program_idioms {dim : Nat} (n : Nat) (u : BaseUCom dim) :
    (flattenSC (Com.meas n (Com.cskip : BaseCom dim) Com.cskip)).isSome = true
      ∧ (flattenSC (Com.meas n (Com.embedU u) Com.cskip)).isSome = true := by
  constructor <;> rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComAltNF.flattenSC_accepts_the_program_idioms

/-- ⚠★★★ **THE CHAIN IS NOT AN `embedU`.**  A one-atom measurement chain contains a `Com.meas` node,
    so the normal form genuinely leaves the unitary fragment — which is the whole point of step 3 and
    the reason step 1's target could not be reused. -/
theorem chain_of_measurement_is_not_unitary {dim : Nat} (n : Nat) (a b : BaseUCom dim) :
    chain [Atom.mea n a b] = Com.useq (Com.meas n (Com.embedU a) (Com.embedU b)) Com.cskip := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComAltNF.chain_of_measurement_is_not_unitary

end FormalRV.Shor.ProgramAdapters.CircBaseComAltNF
