import FormalRV.Audit.AliceBob.Semantic.Admission.Gadgets
import FormalRV.Audit.AliceBob.Semantic.Admission.Transfer
import FormalRV.Audit.AliceBob.Semantic.Top.TopProgram
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Top

/-!
# AliceBob admission: the library

`ab_libKP`: every gadget of `AliceBob.prog` meets its admission contract (`ABK`), with both
placements. The 47 gadgets taken from `Gidney2025.prog` meet Gidney2025's contracts by Gidney2025's
proofs (`Compilation/Admission/Top.libK`), carried to this program's table by
`libKP_transfer_placed`: the two tables agree on those names, a set closed under calls
(`Bindings/Source.ab_g25_environment`). The five gadgets written for this program are proved in
`Gadgets`; the table holds no other gadget (`ab_source_names`).

The module also checks, by kernel evaluation, what the source's execution reads of the library and
the program besides admission, as Gidney2025's `Compilation/ArtifactMeansSource` does for its
source (`source_gadgets_ok`, `source_shift_free`):

* `ab_gadgets_ok`: every call of the library is well formed and no gadget captures a global;
* `ab_shift_free`: no body uses a raw shift;
* `ab_lib_dicts`, `ab_program_dict`: every gadget body and the program body have a dictionary IR.
  Gidney2025's audit reads this off the compiled artifact; here the dictionary is evaluated on the
  source.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Semantic.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation (g25SourceGadgets)
open FormalRV.Audit.Gidney2025.Compilation.Admission (K libK)
open FormalRV.Audit.AliceBob.Semantic (abGadgets g25Names ownNames ab_g25_environment)
open FormalRV.Audit.AliceBob.Semantic.Top (abProgC)

/-! ## The contracts -/

/-- Every gadget of the table is one taken from `Gidney2025.prog` or one written for this
program. -/
theorem ab_source_names : (abGadgets.map (·.name)).all
    (fun n ↦ g25Names.contains n || ownNames.contains n) = true := by
  decide +kernel

/-- **The AliceBob library meets its admission contracts**, both placements: the 47 gadgets of
`Gidney2025.prog` by Gidney2025's proofs, the five written for this program by `Gadgets`. -/
theorem ab_libKP (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D) :
    LibKP abGadgets (SynthOK D ae) D ae (ABK Q D) := by
  refine libKP_transfer_placed (libK Q D ae hQD)
    (show CxGenvCongr.GenvAgree abGadgets g25SourceGadgets g25Names from ab_g25_environment)
    (ABK_g25 Q D) (fun g hg d hd ↦ ?_)
  have hmem : d ∈ abGadgets := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by simpa using! List.find?_some hd
  have hall := List.all_eq_true.mp ab_source_names d.name (List.mem_map_of_mem hmem)
  rw [hname] at hall
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hall
  rcases hall with hall | hall
  · exact absurd hall hg
  · simp only [ownNames, List.mem_cons, List.not_mem_nil, or_false] at hall
    rcases hall with rfl | rfl | rfl | rfl | rfl
    · exact ok_abReduce Q D ae d hd
    · exact ok_abUnreduce Q D ae d hd
    · exact ok_abOnePrime Q D ae d hd
    · exact ok_abPrimes Q D ae d hd
    · exact ok_abApprox Q D ae d hd

/-! ## The library and the program are well formed -/

/-- Every call of the library is well formed, and no gadget captures a global. -/
theorem ab_gadgets_ok : gadgetsOKB abGadgets = true := by
  decide +kernel

/-- No source body uses a raw shift. -/
theorem ab_shift_free :
    rawShiftFree abProgC = true ∧ abGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

/-- Every gadget body has a dictionary IR. -/
theorem ab_bodies_dict : abGadgets.all (fun d ↦ (dict d.body).isSome) = true := by
  decide +kernel

/-- The program body has a dictionary IR. -/
theorem ab_program_dict : ∃ R, dict abProgC = some R :=
  Option.isSome_iff_exists.mp (by decide +kernel)

/-- What the source's execution reads of each gadget: a dictionary IR and no raw shift. -/
theorem ab_lib_dicts : ∀ g d, GadgetEnv.find abGadgets g = some d →
    (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true := by
  intro g d hd
  have hmem : d ∈ abGadgets := List.mem_of_find?_eq_some hd
  exact ⟨Option.isSome_iff_exists.mp (List.all_eq_true.mp ab_bodies_dict d hmem),
    List.all_eq_true.mp ab_shift_free.2 d hmem⟩

#verify_clean ab_source_names
#verify_clean ab_libKP
#verify_clean ab_gadgets_ok
#verify_clean ab_shift_free
#verify_clean ab_program_dict
#verify_clean ab_lib_dicts

end FormalRV.Audit.AliceBob.Semantic.Admission
