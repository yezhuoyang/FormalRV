import FormalRV.Descent.Passes.SpecText

/-!
# One command for a paper's spec transport

Every paper audit states the same five facts about the `spec` blocks of its `.qppm` stage: they are
the source's rows transported by P8 (`specs_are_the_transport`), each source row is used once and
the program row is last (`source_specs_used_once`), the specified units are the artifact's gadgets
then `program` (`spec_units`), the units without a source spec are the stated ones (`bare_units`),
and the row counts (`spec_counts`). `spec_transport_audit` declares the rows (`spec_transport_def`),
runs the text check (`#spec_text_transport`) and proves the five theorems in the current namespace,
each with `#verify_clean`.
-/

namespace FormalRV.Descent.Passes.SpecText

set_option hygiene false in
/-- `spec_transport_audit x from "A.prog" to "A.qppm" artifact a bare [u, …] counts s t b`: the spec
transport of one audit. `a` is the parsed artifact (its `gadgets` are the units), `[u, …]` the units
with no source spec, and `s t b` the numbers of source rows, of artifact rows and of rows
transported with a synthesis budget. -/
macro "spec_transport_audit " x:ident " from " src:str " to " art:str
    &" artifact " a:ident " bare " "[" bs:str,* "]" &" counts " s:num t:num b:num : command => do
    let part (suffix : String) : Lean.Ident := Lean.mkIdent (x.getId.appendAfter suffix)
    let formals := part "_formals"
    let source := part "_source"
    let plan := part "_plan"
    let rows := part "_artifact"
    let gadgets := Lean.mkIdent (a.getId ++ `gadgets)
    `(spec_transport_def $x from $src to $art logical

      #spec_text_transport $src to $art logical bare []

      /-- The artifact's spec rows are the source's rows transported by P8, every gadget row with
      its own logical-error term at the artifact's formals and the program row with
      `programLterm`. -/
      theorem specs_are_the_transport :
          transportAll (some programLterm) $formals $source $plan = some $rows := by
        qppm_kernel_rfl

      /-- Every source spec row is the origin of exactly one artifact row, and only the last
      artifact row is the program's. -/
      theorem source_specs_used_once :
          usedOnce $plan ($source).length = true ∧ programLast $plan = true := by
        decide

      /-- The artifact specifies exactly its gadgets, in order, then its program. -/
      theorem spec_units : ($rows).map (·.1) = ($gadgets).map (·.name) ++ ["program"] := by
        qppm_kernel_rfl

      /-- The units with no source spec are the stated ones (each printed
      `ensures unspecified within E_u + 2 * (L_u)`), and no artifact block is without a clause. -/
      theorem bare_units :
          ($plan).filterMap (fun s ↦ match s.slot with | .bare u => some u | _ => none) = [$bs,*] ∧
          ($rows).filterMap (fun a ↦ match a.2 with | none => some a.1 | some _ => none) = [] := by
        refine ⟨?_, ?_⟩ <;> qppm_kernel_rfl

      /-- Anti-vacuity: the numbers of source rows, of artifact rows and of rows transported with a
      synthesis budget. -/
      theorem spec_counts :
          ($source).length = $s ∧ ($rows).length = $t ∧
            (($plan).filter (·.budget.isSome)).length = $b := by
        decide

      #verify_clean specs_are_the_transport
      #verify_clean source_specs_used_once
      #verify_clean spec_units
      #verify_clean bare_units
      #verify_clean spec_counts)

end FormalRV.Descent.Passes.SpecText
