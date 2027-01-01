import FormalRV.Compile.Passes.Allocation.Resolved

/-!
# S7 — allocation, VQECᴿ → QEC, as inference rules

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.4.  OCaml twin:
`compiler/lib/qppm_to_qec/lowering/lower_alloc.ml`.

Allocation is L5's storage half.  It lays every template instance out at the cursors, advances
them, lays a loop's trips at a pitch, reserves a callee's summary, and prints each read as the
band of the definition resolution chose.  It decides no def-use question.

A unit is allocated against one interpretation `I` of its labels (`Interp`): the band each
measurement leaf wrote, the logical-ancilla cursor at each preparation, and at each call site
the caller's record and logical-ancilla cursors and the callee's own interpretation.  Each rule
checks that `I` agrees with the cursors where the label occurs; `bandOf I` and `blockOf I` then
give every definition its band and block, by the operations `Lays` applies to a band (a family
read's substitution, a call's instantiation and record base).

Every premise of a `Lays` rule that reads cursors or bands is here: widths and reservations,
pitches, the freshness of emitted binders against the cursors and against the bands of the live
bindings (which a resolved loop or branch records, `Resolve.Live`), an export's band conditions,
and a call's capture condition on the caller's record cursor.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Allocate

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.QecSemantics (surgeryBlock parentBlocks Env)
open FormalRV.Compile.PreparationExecution (arity)
open FormalRV.Compile.Passes.Layout
  (Entry PEntry Cursors Protocol RecInfo callSubst callActuals readoutBlock
  prepStmt reserved)
open FormalRV.Compile.Passes.Resolve (Def PDef DEntry DPEntry RExport ROperand RRead RLeaf RProg
  Live)

/-! ## §1. The interpretation of labels -/

/-- What a call site means to allocation: the caller's record and logical-ancilla cursors at the
call, and the callee's bands and blocks in its own frame. -/
structure CallInfo where
  base : IdxExpr
  lab : IdxExpr
  band : Def → Band
  block : PDef → IdxExpr

/-- A unit's labels, interpreted. -/
structure Interp where
  leaf : Nat → Band
  prep : Nat → IdxExpr
  call : Nat → CallInfo

def bandSubst (σ : List (String × IdxExpr)) (b : Band) : Band := ⟨b.lo.subst σ, b.hi.subst σ⟩

/-- The band a definition names (`Entry.inst` and `lookup`'s operations on a band). -/
def bandOf (I : Interp) : Def → Band
  | .leaf l => I.leaf l
  | .subst σ d => bandSubst σ (bandOf I d)
  | .call k σ d =>
      ⟨.add (I.call k).base (((I.call k).band d).lo.subst σ),
        .add (I.call k).base (((I.call k).band d).hi.subst σ)⟩

/-- The block a port definition names (`afterPrep`, `PEntry.inst`). -/
def blockOf (I : Interp) : PDef → IdxExpr
  | .prep l i => .add (I.prep l) (.lit i)
  | .call k σ p => .add (I.call k).lab (((I.call k).block p).subst σ)

/-- A resolved binding as `Lays` keeps it. -/
def toEntry (I : Interp) : DEntry → Entry
  | .bound s d => .bound s (bandOf I d)
  | .barrier s => .barrier s
  | .family s x lo hi d => .family s x lo hi (bandOf I d)

def toPEntry (I : Interp) : DPEntry → PEntry
  | .bound s p => .bound s (blockOf I p)
  | .barrier s => .barrier s
  | .mask s => .mask s

/-- A resolved operand as a target factor (`Layout.portTarget`'s factors). -/
def toFactor (I : Interp) : ROperand → LFactor
  | .data f => f
  | .port p kind => ⟨"LogicalAncilla", blockOf I p, .lit 0, kind, 0⟩

def toTarget (I : Interp) (ops : List ROperand) : LTarget := ops.map (toFactor I)

def toSel (I : Interp) : RRead → CSel
  | .bits d => .bits .cRec (bandOf I d) 0
  | .src r i => .src r i

/-- The names the live bindings mention, as `Lays` keeps them. -/
def liveFV (I : Interp) (live : Live) : List String :=
  (live.1.map (toEntry I)).flatMap Entry.freeVars ++ (live.2.map (toPEntry I)).flatMap
    PEntry.freeVars

/-! ## §2. Summaries -/

/-- What a caller's allocation knows of a gadget: its source formals, the cursors its body ends
at (from zero) and its block counter there, its own interpretation, the binders of the families it
exports, and a recursive gadget's recurrence. -/
structure ASum where
  params : List String
  finish : Cursors
  blk : Nat
  interp : Interp
  famBinders : List String
  recur : Option RecInfo

/-- The state of allocation: the cursors and the merged-block counter. -/
structure AState where
  cur : Cursors
  blk : Nat

/-- An export's band conditions (`Layout.exportOK`'s): its band is the trip's band renamed to
the export binder, mentions no `v`, and renaming it back gives the trip's band. -/
def exportBandOK (I : Interp) (v : String) (e : RExport) : Bool :=
  match e.d with
  | .subst [(v', .var x')] d =>
      decide (v' = v) && decide (x' = e.x) &&
        !((bandOf I e.d).lo.freeVars []).contains v &&
        !((bandOf I e.d).hi.freeVars []).contains v &&
        decide (FormalRV.Core.Symbolic.norm ((bandOf I e.d).lo.subst [(e.x, .var v)]) =
          FormalRV.Core.Symbolic.norm (bandOf I d).lo) &&
        decide (FormalRV.Core.Symbolic.norm ((bandOf I e.d).hi.subst [(e.x, .var v)]) =
          FormalRV.Core.Symbolic.norm (bandOf I d).hi)
  | _ => false

/-! ## §3. The rules -/

variable (fam : String) (π : Protocol) (nchecks : Nat) (asums : String → Option ASum)
  (I : Interp)

/-- **The rules of S7.**  One rule per rule of `Layout.Lays`, with its storage premises. -/
inductive Allocates : AState → RProg → Prog → AState → Prop where
  | skip {Γ : AState} : Allocates Γ .skip .skip Γ
  | seq {Γ Γ₁ Γ₂ : AState} {a b : RProg} {qa qb : Prog} :
      Allocates Γ a qa Γ₁ → Allocates Γ₁ b qb Γ₂ → Allocates Γ (.seq a b) (.seq qa qb) Γ₂
  /-- A-Measure: the surgery template at the cursors; the leaf's band is its final check pair. -/
  | measure {Γ : AState} {ops : List ROperand} {dst : CSite} {l : Nat} {store : Bool}
      (width reserve : IdxExpr)
      (hwidth : ∀ env : Env, env.eval width =
        π.rounds * ((parentBlocks (env.target (toTarget I ops))).length * nchecks))
      (hreserve : ∀ env : Env, env.eval width ≤ env.eval reserve)
      (hleaf : I.leaf l = Γ.cur.selector π) :
      Allocates Γ (.leaf (.measure ops dst l store))
        (if store then
          .seq (surgeryBlock (toTarget I ops) (Γ.cur.merged π (toTarget I ops) Γ.blk)
              (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))
            (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0)))
         else surgeryBlock (toTarget I ops) (Γ.cur.merged π (toTarget I ops) Γ.blk)
              (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))
        ⟨Γ.cur.advance π reserve, Γ.blk + 1⟩
  /-- A-Readout: the readout template at the record cursor; the leaf's band is the whole
  readout band. -/
  | readout {Γ : AState} {p : PDef} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {l : Nat}
      {store : Bool} {w : Nat}
      (hw : π.readout kind = some w) (hw0 : 0 < w) (hleaf : I.leaf l = Γ.cur.readoutBand w) :
      Allocates Γ (.leaf (.readout p kind dst l store))
        (if store then
          .seq (readoutBlock (toFactor I (.port p kind)) (Γ.cur.readoutBand w))
            (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0)))
         else readoutBlock (toFactor I (.port p kind)) (Γ.cur.readoutBand w))
        ⟨{ Γ.cur with records := .add Γ.cur.records (.lit w) }, Γ.blk⟩
  /-- A-Fused: the lattice-surgery gate at the cursors (docs §8.11). -/
  | fused {Γ : AState} {g : FormalRV.Compile.Passes.Select.FusedGate} {c : LFactor} {ts : LTarget}
      {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
        ((parentBlocks (env.target [c, Layout.ancillaFactor Γ.cur.logical .z])).length * nchecks))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
        ((parentBlocks (env.target (Layout.ancillaFactor Γ.cur.logical .x :: ts))).length *
        nchecks))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.readout .z = some w) (hw0 : 0 < w) :
      Allocates Γ (.leaf (.fused g c ts))
        (Layout.fusedBlock π c ts Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)
        ⟨Γ.cur.fused₄ π reserve₁ reserve₂ w, Γ.blk + 2⟩
  /-- A-Had: the `H` gadget at the cursors (docs §8.11). -/
  | had {Γ : AState} {q : LFactor} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
      (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
        ((parentBlocks (env.target [q.asX, Layout.ancillaFactor Γ.cur.logical .z])).length *
          nchecks))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
        ((parentBlocks (env.target [q])).length * nchecks))
      (hwidth₃ : ∀ env : Env, env.eval width₃ = π.rounds *
        ((parentBlocks (env.target [Layout.ancillaFactor Γ.cur.logical .x, q.asX])).length *
          nchecks))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hreserve₃ : ∀ env : Env, env.eval width₃ ≤ env.eval reserve₃)
      (hw : π.readout .z = some w) (hw0 : 0 < w) :
      Allocates Γ (.leaf (.had q))
        (Layout.hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)
        ⟨Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w, Γ.blk + 3⟩
  /-- A-Ccz: the teleported `CCZ` at the cursors (docs §8.12). -/
  | ccz {Γ : AState} {a b c : LFactor} {wx wz : Nat} (wd : LTarget → IdxExpr × IdxExpr)
      (hwidth : ∀ (t : LTarget) (env : Env),
        env.eval (wd t).1 = π.rounds * ((parentBlocks (env.target t)).length * nchecks))
      (hreserve : ∀ (t : LTarget) (env : Env), env.eval (wd t).1 ≤ env.eval (wd t).2)
      (hwx : π.readout .x = some wx) (hwz : π.readout .z = some wz) (hwx0 : 0 < wx)
      (hwz0 : 0 < wz) :
      Allocates Γ (.leaf (.ccz a b c)) (Layout.cczPlan π wd a b c Γ.cur Γ.blk wx wz).1
        ⟨(Layout.cczPlan π wd a b c Γ.cur Γ.blk wx wz).2, Γ.blk + 9⟩
  | frame {Γ : AState} {ops : List ROperand} :
      Allocates Γ (.leaf (.frame ops)) (.stmt (.frame (toTarget I ops))) Γ
  | condFrame {Γ : AState} {r : RRead} {ops : List ROperand} :
      Allocates Γ (.leaf (.condFrame r ops)) (.stmt (.condFrame [toSel I r] (toTarget I ops))) Γ
  | guard {Γ Γ₁ : AState} {r : RRead} {b : RProg} {q : Prog}
      (hbody : Allocates Γ b q Γ₁) :
      Allocates Γ (.guard r b) (.guard [toSel I r] q) Γ₁
  /-- A symbolic branch: its arms in one-trip loops over the reserved names, laid out one after
  the other. -/
  | ite {Γ Γ₁ Γ₂ : AState} {g : IdxExpr} {gv ev : String} {live : Live} {a b : RProg}
      {qa qb : Prog}
      (hgvΓ : gv ∉ Γ.cur.freeVars ++ liveFV I live)
      (hevΓ : ev ∉ Γ₁.cur.freeVars ++ liveFV I live)
      (ha : Allocates Γ a qa Γ₁) (hb : Allocates Γ₁ b qb Γ₂)
      (hgv₁ : gv ∉ Γ₁.cur.freeVars) (hev₂ : ev ∉ Γ₂.cur.freeVars) :
      Allocates Γ (.ite g gv ev live a b)
        (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) Γ₂
  | iteLit {Γ Γ₁ : AState} {a : RProg} {q : Prog} (ha : Allocates Γ a q Γ₁) :
      Allocates Γ (.iteLit a) q Γ₁
  /-- A-For: the trip at `v − lo` pitches past the loop's cursors, within one pitch. -/
  | forRange {Γ Γb : AState} {v : String} {lo hi : IdxExpr} {ex : List RExport} {live : Live}
      {b : RProg} {qb : Prog}
      (W : Cursors) (hvΓ : v ∉ Γ.cur.freeVars ++ liveFV I live) (hvW : v ∉ W.freeVars)
      (hbody : Allocates ⟨Γ.cur.shift (.sub (.var v) lo) W, Γ.blk⟩ b qb Γb)
      (hexb : ∀ e ∈ ex, exportBandOK I v e = true)
      (hpitch : ∀ env : Env, env.eval lo ≤ env.eval (.var v) → env.eval (.var v) < env.eval hi →
        Cursors.Within env (Γ.cur.shift (.sub (.var v) lo) W) Γb.cur W) :
      Allocates Γ (.forRange v lo hi ex live b) (.forRange v lo hi qb)
        ⟨Γ.cur.shift (.sub hi lo) W, Γb.blk⟩
  /-- A-ForDown: the counter's trip at `kv` pitches. -/
  | forDown {Γ Γb : AState} {v kv : String} {hi : IdxExpr} {live : Live} {b : RProg} {qb : Prog}
      (W : Cursors) (hvΓ : v ∉ Γ.cur.freeVars ++ liveFV I live)
      (hkΓ : kv ∉ Γ.cur.freeVars ++ liveFV I live)
      (hvW : v ∉ W.freeVars) (hkW : kv ∉ W.freeVars)
      (hbody : Allocates ⟨Γ.cur.shift (.var kv) W, Γ.blk⟩ b qb Γb)
      (hpitch : ∀ env : Env, env.eval (.var kv) < env.eval hi →
        env.eval (.var v) + env.eval (.var kv) + 1 = env.eval hi →
        Cursors.Within env (Γ.cur.shift (.var kv) W) Γb.cur W) :
      Allocates Γ (.forDown v kv hi live b)
        (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
          (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb))
        ⟨Γ.cur.shift hi W, Γb.blk⟩
  | rotate {Γ : AState} {ng : Bool} {ops : List ROperand} {exp magic al ah cl ch : IdxExpr} :
      Allocates Γ (.leaf (.rotate ng ops exp magic al ah cl ch))
        (.stmt (.ppmRot (Γ.cur.rotSpec π ng (toTarget I ops) exp magic al ah cl ch)))
        ⟨{ Γ.cur with phys := .add Γ.cur.phys ah, records := .add Γ.cur.records ch }, Γ.blk⟩
  /-- A-Prepare: fresh blocks at the logical cursor. -/
  | prepare {Γ : AState} {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr} {l : Nat}
      (hprep : I.prep l = Γ.cur.logical) :
      Allocates Γ (.leaf (.prepare sp slot l))
        (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
        (.stmt (prepStmt sp (Γ.cur.prepBand sp))))
        ⟨{ Γ.cur with logical := .add Γ.cur.logical (.lit (arity sp)) }, Γ.blk⟩
  /-- A-Call: the callee's widths at the actuals; the site records the caller's cursors. -/
  | call {Γ : AState} {g : String} {args : List IdxExpr} {δ : IdxExpr} {k : Nat} {sg : ASum}
      (hfind : asums g = some sg)
      (hsite : I.call k = ⟨Γ.cur.records, Γ.cur.logical, bandOf sg.interp, blockOf sg.interp⟩)
      (hcapture : ∀ x ∈ sg.famBinders, x ∉ Γ.cur.records.freeVars []) :
      Allocates Γ (.call g args δ k false) (.call g (callActuals fam args δ Γ.cur))
        ⟨Γ.cur.plus (sg.finish.inst (callSubst sg.params args δ)), Γ.blk⟩
  /-- A-SelfCall: the solved recurrence at the actuals, reserved at nonzero rank. -/
  | selfCall {Γ : AState} {g : String} {args : List IdxExpr} {δ : IdxExpr} {k : Nat} {sg : ASum}
      {ri : RecInfo}
      (hfind : asums g = some sg) (hrec : sg.recur = some ri) :
      Allocates Γ (.call g args δ k true) (.call g (callActuals fam args δ Γ.cur))
        ⟨Γ.cur.plus (ri.reservation (callSubst sg.params args δ)), Γ.blk⟩

end FormalRV.Compile.Passes.Allocate
