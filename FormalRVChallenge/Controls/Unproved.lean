import FormalRV.QParamSpec.Hoare

/-!
# Control: a statement left unproved

The sequencing rule with its statement as in the library and `sorry` for its proof. `lake comparator
--config FormalRVChallenge/Controls/Unproved.json` judges it as a solution of
`FormalRVChallenge.Statements.Core` and must reject it: `sorryAx` is not a permitted axiom.
-/

set_option warn.sorry false

namespace FormalRV.Headline

theorem hoare_seq : type_of% @QParamSpec.Hoare.Triple.seq := sorry

end FormalRV.Headline
