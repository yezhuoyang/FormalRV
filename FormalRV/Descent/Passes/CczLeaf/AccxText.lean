import FormalRV.Descent.Passes.CczLeaf.CcxText

/-!
# The S-ACCX template at one parameter point: its text

`Allocation.accxTelAt` is the P6 text of rule S-ACCX (OCaml `Ppmc.auto_ccx`): the Toffoli window
through one `|AutoCCZ>` state.  Nine sites (the `|CCZ>` state `s, s+1, s+2` and the routing pairs
`(s+3, s+4)`, `(s+5, s+6)`, `(s+7, s+8)`), eighteen records: surgeries `m 0 … m 2`, readouts
`m 3 … m 5`, and per routing pair the keys `(z1, x1, z2, x2) = (r, r+1, r+2, r+3)` for
`r = 6, 10, 14`.  A pair is read in `Z` under `when c:` and in `X` under `when !c:`.  Order: the
preparation, the six measurements, the three pairs, the three doubly guarded frames, the three
readout frames (last, so that every guard before them reads an ancilla and the scoper keeps the
site bindings through it).

It instantiates to `accxList` (`inst_accx`); the scoper renames its nine sites to the next nine
fresh ones and changes nothing else (`scopeL_accx`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (next next_eval axis_data axis_joint axis_anc)


/-- One routing pair as an instruction list (`Allocation.accxPairAt` instantiated): choice record
`c`, frame factors `u` (partner record `pu`) and `v` (partner record `pv`), sites `k1 k2`, keys
`m r … m (r+3)`.  `when c:` reads both sites in `Z` into `m r`, `m (r+2)` with frames
`u^(z2 + pv)`, `v^(z1 + pu)`; `when !c:` reads them in `X` into `m (r+1)`, `m (r+3)` with frames
`u^x1`, `v^x2`. -/
def accxPairList (m : Nat → GExpr) (c : GExpr) (u : PFactorS) (pu : GExpr) (v : PFactorS)
    (pv : GExpr) (k1 k2 : GExpr) (r : Nat) : List QParamPPMAST :=
  [ .cond ⟨c, .m⟩ (QParamPPMAST.seqAll
      [ .measP [⟨k1, .z, .anc⟩] ⟨m r, .m⟩
      , .measP [⟨k2, .z, .anc⟩] ⟨m (r + 2), .m⟩
      , .cond ⟨m (r + 2), .m⟩ (.frameP [u])
      , .cond ⟨pv, .m⟩ (.frameP [u])
      , .cond ⟨m r, .m⟩ (.frameP [v])
      , .cond ⟨pu, .m⟩ (.frameP [v]) ])
  , .condNot ⟨c, .m⟩ (QParamPPMAST.seqAll
      [ .measP [⟨k1, .x, .anc⟩] ⟨m (r + 1), .m⟩
      , .measP [⟨k2, .x, .anc⟩] ⟨m (r + 3), .m⟩
      , .cond ⟨m (r + 1), .m⟩ (.frameP [u])
      , .cond ⟨m (r + 3), .m⟩ (.frameP [v]) ]) ]

/-- The head of the S-ACCX template: the `|AutoCCZ>` preparation, the three surgeries (the
target through `X_t`) and the three readouts. -/
def accxHead (s m : Nat → GExpr) (a b t : GExpr) : List QParamPPMAST :=
  [ .prepAutoCcz (s 0)
  , .measP [⟨a, .z, .q⟩, ⟨s 0, .z, .anc⟩] ⟨m 0, .m⟩
  , .measP [⟨b, .z, .q⟩, ⟨s 1, .z, .anc⟩] ⟨m 1, .m⟩
  , .measP [⟨t, .x, .q⟩, ⟨s 2, .z, .anc⟩] ⟨m 2, .m⟩
  , .measP [⟨s 0, .x, .anc⟩] ⟨m 3, .m⟩
  , .measP [⟨s 1, .x, .anc⟩] ⟨m 4, .m⟩
  , .measP [⟨s 2, .x, .anc⟩] ⟨m 5, .m⟩ ]

/-- The tail: the three doubly guarded frames, then the three readout frames. -/
def accxTail (m : Nat → GExpr) (a b t : GExpr) : List QParamPPMAST :=
  [ .cond ⟨m 0, .m⟩ (.cond ⟨m 1, .m⟩ (.frameP [⟨t, .x, .q⟩]))
  , .cond ⟨m 0, .m⟩ (.cond ⟨m 2, .m⟩ (.frameP [⟨b, .z, .q⟩]))
  , .cond ⟨m 1, .m⟩ (.cond ⟨m 2, .m⟩ (.frameP [⟨a, .z, .q⟩]))
  , .cond ⟨m 3, .m⟩ (.frameP [⟨a, .z, .q⟩])
  , .cond ⟨m 4, .m⟩ (.frameP [⟨b, .z, .q⟩])
  , .cond ⟨m 5, .m⟩ (.frameP [⟨t, .x, .q⟩]) ]

/-- The S-ACCX template as an instruction list: sites `s 0 … s 8`, keys `m 0 … m 17`.  Bracketed
head, pair, pair, pair, tail — the shape `accx_allocated` decomposes with
`QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append`. -/
def accxList (s m : Nat → GExpr) (a b t : GExpr) : List QParamPPMAST :=
  accxHead s m a b t ++
    (accxPairList m (m 0) ⟨b, .z, .q⟩ (m 1) ⟨t, .x, .q⟩ (m 2) (s 3) (s 4) 6 ++
      (accxPairList m (m 1) ⟨a, .z, .q⟩ (m 0) ⟨t, .x, .q⟩ (m 2) (s 5) (s 6) 10 ++
        (accxPairList m (m 2) ⟨a, .z, .q⟩ (m 0) ⟨b, .z, .q⟩ (m 1) (s 7) (s 8) 14 ++
          accxTail m a b t)))

/-- **The S-ACCX template at a parameter point** is the instruction list at the evaluated site,
record base and operands. -/
theorem inst_accx (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (f : Nat)
    (s mb a b t : GExpr) :
    inst genv ae (f + 32) env (accxTelAt s mb a b t) =
      some (accxList (litFrom (s.eval env ae)) (litFrom (mb.eval env ae))
        (litE env ae a) (litE env ae b) (litE env ae t)) := by
  simp [accxTelAt, accxPairAt, mAt, QParamPPMAST.seqAll, inst, litE, litF, litC, accxList,
    accxHead, accxPairList, accxTail, litFrom, FormalRV.Symbolic.NExpr.eval]

/-- **The scoper on the ground S-ACCX template**: its nine sites become the next nine fresh
ones; nothing else changes.  Every guard up to the last pair reads an ancilla and prepares nothing,
so the scoper keeps the nine site bindings through it; the data-only guards of the tail end with
the empty map. -/
theorem scopeL_accx (genv : PPMGadgetEnv) (F bb A : Nat) (am : AMap) (m : Nat → GExpr)
    (a b t : GExpr) :
    scopeL genv (F + 32) (.lit bb) am (accxList (litFrom A) m a b t) =
      some (accxList (litFrom bb) m a b t, .lit (bb + 9), []) := by
  simp [accxList, accxHead, accxPairList, accxTail, scopeL, inlineAt, readsAnc,
    QParamPPMAST.seqAll, axis, factor, litFrom, addIndex_lit]

end FormalRV.Descent.Passes
