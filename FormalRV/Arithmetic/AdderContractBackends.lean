/-
  FormalRV.Arithmetic.AdderContractBackends
  ─────────────────────────────────────────
  NON-VACUITY: the generic certificates, instantiated at the repo's two real,
  structurally different adder backends.

  `AdderContract.lean` derives the separate obligations for an ARBITRARY
  `Adder`.  That is worth nothing if no `Adder` exists, and worth little if only
  one does — a one-backend interface is a description of that backend.  This
  module discharges both concerns by instantiating at

    * `cuccaroAdder`  (`Arithmetic/Adder/Cuccaro.lean:142`) — ripple-carry, two
      ancillas, MAJ/UMA chains;
    * `gidneyAdder`   (`Arithmetic/Adder/Gidney.lean:574`) — the measured-AND
      construction, a different circuit with a different workspace,

  and proving the SAME obligations of both, at the same specification, with no
  change to the specification.  That is the plan's B2.4 acceptance criterion
  ("a second backend satisfies the same spec without changing it"), machine-
  checked rather than asserted.

  ## Kept separate on purpose

  This file exists so that `AdderContract.lean` — the obligations — does not
  drag both backends into every consumer's import closure.  A downstream module
  that needs only the frame certificate for `gidneyAdder` imports
  `AdderContract` plus `Adder/Gidney`, and never compiles Cuccaro.  That is the
  separation the whole layer is for; putting these two lines in the contract
  module would have quietly undone it.
-/
import FormalRV.Arithmetic.AdderContract
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Arithmetic.Adder.Gidney

namespace FormalRV.Arithmetic.AdderContract.Backends

open FormalRV.BQAlgo
open FormalRV.Contract

/-! ## Cuccaro -/

theorem cuccaro_functionalCorrect :
    FunctionalCorrect interp (Pre cuccaroAdder) (decode cuccaroAdder)
      (eval cuccaroAdder) (impl cuccaroAdder) :=
  functionalCorrect cuccaroAdder

theorem cuccaro_restoresBorrowed :
    RestoresBorrowed interp (Pre cuccaroAdder) (roles cuccaroAdder) (impl cuccaroAdder) :=
  restoresBorrowed cuccaroAdder

theorem cuccaro_preservesInvariant :
    PreservesInvariant interp (Pre cuccaroAdder) (ancInv cuccaroAdder) (impl cuccaroAdder) :=
  preservesInvariant cuccaroAdder

theorem cuccaro_layoutSafe :
    LayoutSafe (wt cuccaroAdder) (fun _ => True) (impl cuccaroAdder) :=
  layoutSafe cuccaroAdder

/-! ## Gidney — the same obligations, a different circuit -/

theorem gidney_functionalCorrect :
    FunctionalCorrect interp (Pre gidneyAdder) (decode gidneyAdder)
      (eval gidneyAdder) (impl gidneyAdder) :=
  functionalCorrect gidneyAdder

theorem gidney_restoresBorrowed :
    RestoresBorrowed interp (Pre gidneyAdder) (roles gidneyAdder) (impl gidneyAdder) :=
  restoresBorrowed gidneyAdder

theorem gidney_preservesInvariant :
    PreservesInvariant interp (Pre gidneyAdder) (ancInv gidneyAdder) (impl gidneyAdder) :=
  preservesInvariant gidneyAdder

theorem gidney_layoutSafe :
    LayoutSafe (wt gidneyAdder) (fun _ => True) (impl gidneyAdder) :=
  layoutSafe gidneyAdder

/-! ## The two backends agree on the SPECIFICATION

The specification `eval` is a function of the site and the backend's index
maps only — no circuit appears in it.  Where the two backends lay their
registers out identically, they therefore compute the same thing, and that is a
statement about the spec rather than about either circuit. -/

/-- Both backends' functional certificates are statements about the same
`eval`, at the same `decode`, for any site where the register layouts agree.
The specification did not have to change to admit the second backend. -/
theorem specs_agree_when_layouts_agree (c : AddSite)
    (haug : ∀ i, cuccaroAdder.augendIdx c.q i = gidneyAdder.augendIdx c.q i)
    (hadd : ∀ i, cuccaroAdder.addendIdx c.q i = gidneyAdder.addendIdx c.q i) :
    eval cuccaroAdder c = eval gidneyAdder c := by
  unfold eval
  rw [funext haug, funext hadd]

end FormalRV.Arithmetic.AdderContract.Backends

-- Axiom-cleanliness gates: instantiating at a real backend adds no axioms.
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.cuccaro_functionalCorrect
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.cuccaro_restoresBorrowed
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.cuccaro_preservesInvariant
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.cuccaro_layoutSafe
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.gidney_functionalCorrect
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.gidney_restoresBorrowed
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.gidney_preservesInvariant
#verify_clean FormalRV.Arithmetic.AdderContract.Backends.gidney_layoutSafe
