import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCallBoundary
import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm

/-!
# Call provenance for raw and printed compiler output

This module records call provenance for raw compiler output and the printed artifact normalization:
`Linked`, `Linked.of_raw` and `Linked.of_printed`. This is syntax provenance only; actual target
semantics are constructed by the producer and tied to the chosen artifact by its full scoped-execution
pin.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedProducedCalls

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

structure Linked (gs : GadgetEnv) (pgs : PPMGadgetEnv) (name : String)
    (args : List GExpr) (g : GadgetDef) (pg : PPMGadget) : Prop where
  source_lookup : gs.find name = some g
  target_lookup : pgs.find? (fun d ↦ d.name == name) = some pg
  forward : isRev name = false
  parameters : pg.params = g.params
  arity : g.params.length = args.length
  compilation : ∃ raw, Circ.toQParamPPMAST g.body = some raw ∧
    (raw = pg.body ∨ DJTransport.railNorm raw = pg.body)

theorem Linked.of_raw {gs : GadgetEnv} {pgs : PPMGadgetEnv} {name : String}
    {args : List GExpr} {g : GadgetDef} {pg : PPMGadget}
    (h : ScopedCallBoundary.Linked gs pgs name args g pg) : Linked gs pgs name args g pg :=
  ⟨h.source_lookup, h.target_lookup, h.forward, h.parameters, h.arity,
    pg.body, h.compilation, Or.inl rfl⟩

theorem Linked.of_printed {gs : GadgetEnv} {pgs : PPMGadgetEnv} {name : String}
    {args : List GExpr} {g : GadgetDef} {pg : PPMGadget}
    (hg : gs.find name = some g) (hp : pgs.find? (fun d ↦ d.name == name) = some pg)
    (hf : isRev name = false) (hparams : pg.params = g.params)
    (ha : g.params.length = args.length)
    (hc : (Circ.toQParamPPMAST g.body).map DJTransport.railNorm = some pg.body) :
    Linked gs pgs name args g pg := by
  obtain ⟨raw, hr, he⟩ := Option.map_eq_some_iff.mp hc
  exact ⟨hg, hp, hf, hparams, ha, raw, hr, Or.inr he⟩

#verify_clean Linked.of_raw
#verify_clean Linked.of_printed

end FormalRV.QParamSpecPPM.ScopedProducedCalls
