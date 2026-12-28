import FormalRV.Audit.AliceBob.Semantic.Bindings.Source
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Arith
import FormalRV.Descent.Passes.Admit.AdmitContractIntro

/-!
# AliceBob admission contracts

One admission contract per gadget of `AliceBob.prog`, following Gidney2025's
`Compilation/Admission/Contracts`. The 47 gadgets taken from `Gidney2025.prog` keep Gidney2025's
contracts (`Admission.K`). Each of the five gadgets written for this program takes the contract of
the Gidney2025 gadget it stands for (`contractOf`): the reduction of the exponent and its inverse
take the second loop's and its reversal's (`gLoop2`, `gUnloop2`: the dlog register below the
quantum width and `(D-cl)*(D+cl-2)` records above it), and the body of one prime, the loop over the
primes and the approximate modexp take those of `gOnePrime`, `gPrimes` and `gApproxModexp` (the
program's register layout `Lay` and their record widths, which are the same in the two programs).

`ABK_g25`: on the shared gadgets the table is Gidney2025's.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation.Admission
open FormalRV.Audit.AliceBob.Semantic (abGadgets g25Names)

/-- The Gidney2025 gadget whose admission contract a gadget of this program takes: the gadget it
stands for, for the five written for this program, and itself otherwise. -/
def contractOf : String → String
  | "abReduce" => "gLoop2"
  | "abUnreduce" => "gUnloop2"
  | "abOnePrime" => "gOnePrime"
  | "abPrimes" => "gPrimes"
  | "abApproxModexp" => "gApproxModexp"
  | g => g

/-- **The AliceBob contracts**: Gidney2025's, read at the gadget each name stands for. `Q` is the
quantum width and `D` the data width, as in Gidney2025's table. -/
def ABK (Q D : Nat) (g : String) : Contract := K Q D (contractOf g)

/-- A Gidney2025 gadget stands for itself. -/
theorem contractOf_g25 : ∀ g ∈ g25Names, contractOf g = g := by decide

/-- On the gadgets taken from `Gidney2025.prog` the table is Gidney2025's. -/
theorem ABK_g25 (Q D : Nat) (g : String) (hg : g ∈ g25Names) : ABK Q D g = K Q D g := by
  rw [ABK, contractOf_g25 g hg]

attribute [admission] ABK contractOf
attribute [admission_library] abGadgets

#verify_clean contractOf_g25
#verify_clean ABK_g25

end FormalRV.Audit.AliceBob.Semantic.Admission
