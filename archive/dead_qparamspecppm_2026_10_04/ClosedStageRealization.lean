import FormalRV.QParamSpecPPM.ClosedProductionCompile

/-! Successful pass receipts determine the actual target-stage result. This reusable
equation lets independently constructed certificates use the production staging function. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionCompile

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ProductionDraft

theorem Stage.realized {ctx : Context} {gs : PPMGadgetEnv} {saved : QParamPPMAST}
    (s : Stage ctx gs saved) : stage ctx gs saved = some s := by
  cases s with
  | mk gadgets resolved out width hl hr hs =>
      unfold stage
      split
      next hg => rw [hl] at hg; cases hg
      next gadgets' hg =>
        have he : gadgets' = gadgets := Option.some.inj (hg.symm.trans hl)
        subst gadgets'
        split
        next hh => rw [hr] at hh; cases hh
        next resolved' hh =>
          have he : resolved' = resolved := Option.some.inj (hh.symm.trans hr)
          subst resolved'
          split
          next ht => rw [hs] at ht; cases ht
          next out' width' ht =>
            cases Option.some.inj (ht.symm.trans hs)
            rfl

#verify_clean Stage.realized

end FormalRV.QParamSpecPPM.ClosedProductionCompile
