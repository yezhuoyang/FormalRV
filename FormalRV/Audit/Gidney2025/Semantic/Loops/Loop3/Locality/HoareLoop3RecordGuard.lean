import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackSourceConditional

/-!
# Physical separation of third-loop scratch records from live data

The third loop's source guards separate physical scratch records from live data. `source_separation` shows
that both the step and its loop require the same physical separation, and `physical_separation` derives the
actual wire bound at any evaluator fuel. `admitted_layout` checks the parsed semantic guard on a witness, and
`rejects_overlap` shows that scratch base zero, which would overlap the live helper and address workspace, is
rejected. Cost equality alone is not evidence that these semantic guards are satisfiable.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop3RecordGuard

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)

qparmspec_def stepRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop3Step"
qparmspec_def loopRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop3"

def separation : SProp' := .cmp .le
  (.add (.var "ppBase") (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))) (.var "cb")

/-- Both the step and its loop now explicitly require the same physical separation. -/
theorem source_separation (F : Nat) (c : Ctx) :
    (SProp'.holds gDefs F c stepRow.requires → SProp'.holds gDefs F c separation) ∧
    (SProp'.holds gDefs F c loopRow.requires → SProp'.holds gDefs F c separation) := by
  constructor <;> intro h
  · unfold stepRow at h
    unfold separation
    repeat' first | exact h.1 | obtain ⟨_, h⟩ := h
  · unfold loopRow at h
    unfold separation
    repeat' first | exact h.1 | obtain ⟨_, h⟩ := h

/-- The source requirement yields the actual wire bound, at any evaluator fuel. -/
theorem physical_separation (F pp w cb : Nat) (c : Ctx)
    (hpp : c.lookupVar "ppBase" = (pp : ℂ)) (hw : c.lookupVar "w3" = (w : ℂ))
    (hcb : c.lookupVar "cb" = (cb : ℂ))
    (h : SProp'.holds gDefs F c stepRow.requires) : pp+2^(2*w) ≤ cb :=
  le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ pp (2^(2*w)) (valN_var _ _ _ _ _ hpp)
      (valN_pow _ _ _ _ _ 2 (2*w) (evalF_lit_any _ _ _ _)
        (evalF_mul_nat _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw))))
    (valN_var _ _ _ _ _ hcb) ((source_separation F c).1 h)

def witness (c : Ctx) (cb slot : Nat) : Ctx := { c with vars :=
  [("ell", 2), ("w3", 1), ("modulus", 2), ("j", 2), ("W3a", 3),
   ("k", 0), ("W3b", 1), ("cb", (cb : ℂ)), ("rslot", (slot : ℂ)),
   ("dlogBase", 0), ("resBase", 9), ("helpBase", 12), ("addrBase", 24), ("ppBase", 26),
   ("dim", 64), ("recTop", 64), ("top", 0)] ++ c.vars }

/-- This witness checks the parsed semantic guard itself, not just the resource column. -/
theorem admitted_layout (F : Nat) (c : Ctx) :
    SProp'.holds gDefs F (witness c 30 38) stepRow.requires := by
  unfold stepRow
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any, witness, Ctx.lookupVar,
    List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some]
  norm_num [toI, toN]

/-- Previously allowed scratch base zero overlaps the live helper and address workspace. -/
theorem rejects_overlap (F : Nat) (c : Ctx) :
    ¬ SProp'.holds gDefs F (witness c 0 8) stepRow.requires := by
  intro h
  have hsep := physical_separation F 26 1 0 (witness c 0 8) (by rfl)
    (by simp [witness, Ctx.lookupVar]) (by rfl) h
  omega

#verify_clean source_separation
#verify_clean admitted_layout
#verify_clean rejects_overlap

end FormalRV.Audit.Gidney2025.HoareLoop3RecordGuard
