import FormalRV.Compile.Passes.Allocation.Allocated
import FormalRV.Compile.Passes.Allocation.ResolvedM

/-!
# S7 over a family table: allocation as inference rules

The multi-family form of `FormalRV/Compile/Passes/Allocation/Allocated.lean`: the same lemmas over a
family table.

`Allocates fams π ck asums I`: the rules of S7 with one protocol per surgery (`π : ProtocolM`, as in
`Lays`): a surgery's rounds, width and reservation are those of its target's families.  The labels,
interpretations and summaries are those of the single-family `Allocate`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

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
open FormalRV.Compile.Passes.Allocate

/-! ## §3. The rules -/

variable (fams : List String) (π : ProtocolM) (ck : String → Nat) (asums : String → Option ASum)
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
        (π.at (toTarget I ops)).rounds * cksum ck (parentBlocks (env.target (toTarget I ops))))
      (hreserve : ∀ env : Env, env.eval width ≤ env.eval reserve)
      (hleaf : I.leaf l = Γ.cur.selector (π.at (toTarget I ops))) :
      Allocates Γ (.leaf (.measure ops dst l store))
        (if store then
          .seq (surgeryBlock (toTarget I ops)
            (Γ.cur.merged (π.at (toTarget I ops)) (toTarget I ops) Γ.blk)
              (.lit (π.at (toTarget I ops)).rounds) (Γ.cur.syndrome width)
              (Γ.cur.parent (π.at (toTarget I ops)) width))
            (.stmt (.storeSrc dst.reg dst.idx
              (.bits .cRec (Γ.cur.selector (π.at (toTarget I ops))) 0)))
         else surgeryBlock (toTarget I ops)
           (Γ.cur.merged (π.at (toTarget I ops)) (toTarget I ops) Γ.blk)
              (.lit (π.at (toTarget I ops)).rounds) (Γ.cur.syndrome width)
              (Γ.cur.parent (π.at (toTarget I ops)) width))
        ⟨Γ.cur.advance (π.at (toTarget I ops)) reserve, Γ.blk + 1⟩
  /-- A-Readout: the readout template at the record cursor; the leaf's band is the whole
  readout band. -/
  | readout {Γ : AState} {p : PDef} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {l : Nat}
      {store : Bool} {w : Nat}
      (hw : π.base.readout kind = some w) (hw0 : 0 < w) (hleaf : I.leaf l = Γ.cur.readoutBand w) :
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
      (hwidth₁ : ∀ env : Env, env.eval width₁ =
        (π.at [c, Layout.ancillaFactor Γ.cur.logical .z]).rounds *
        cksum ck (parentBlocks (env.target [c, Layout.ancillaFactor Γ.cur.logical .z])))
      (hwidth₂ : ∀ env : Env, env.eval width₂ =
        (π.at (Layout.ancillaFactor Γ.cur.logical .x :: ts)).rounds *
        cksum ck (parentBlocks (env.target (Layout.ancillaFactor Γ.cur.logical .x :: ts))))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.base.readout .z = some w) (hw0 : 0 < w) :
      Allocates Γ (.leaf (.fused g c ts))
        (Layout.fusedBlockM (π.at [c, Layout.ancillaFactor Γ.cur.logical .z])
        (π.at (Layout.ancillaFactor Γ.cur.logical .x :: ts)) c ts Γ.cur Γ.blk width₁ reserve₁ width₂
        reserve₂ w)
        ⟨Γ.cur.fused₄M (π.at [c, Layout.ancillaFactor Γ.cur.logical .z])
          (π.at (Layout.ancillaFactor Γ.cur.logical .x :: ts)) reserve₁ reserve₂ w, Γ.blk + 2⟩
  /-- A-Had: the `H` gadget at the cursors (docs §8.11). -/
  | had {Γ : AState} {q : LFactor} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
      (hwidth₁ : ∀ env : Env, env.eval width₁ =
        (π.at [q.asX, Layout.ancillaFactor Γ.cur.logical .z]).rounds *
        cksum ck (parentBlocks (env.target [q.asX, Layout.ancillaFactor Γ.cur.logical .z])))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = (π.at [q]).rounds *
        cksum ck (parentBlocks (env.target [q])))
      (hwidth₃ : ∀ env : Env, env.eval width₃ =
        (π.at [Layout.ancillaFactor Γ.cur.logical .x, q.asX]).rounds *
        cksum ck (parentBlocks (env.target [Layout.ancillaFactor Γ.cur.logical .x, q.asX])))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hreserve₃ : ∀ env : Env, env.eval width₃ ≤ env.eval reserve₃)
      (hw : π.base.readout .z = some w) (hw0 : 0 < w) :
      Allocates Γ (.leaf (.had q))
        (Layout.hadBlockM (π.at [q.asX, Layout.ancillaFactor Γ.cur.logical .z]) (π.at [q])
        (π.at [Layout.ancillaFactor Γ.cur.logical .x, q.asX]) q Γ.cur Γ.blk width₁ reserve₁ width₂
        reserve₂ width₃ reserve₃ w)
        ⟨Γ.cur.had₅M (π.at [q.asX, Layout.ancillaFactor Γ.cur.logical .z]) (π.at [q])
          (π.at [Layout.ancillaFactor Γ.cur.logical .x, q.asX]) reserve₁ reserve₂ reserve₃ w,
          Γ.blk + 3⟩
  /-- A-Ccz: the teleported `CCZ` at the cursors (docs §8.12). -/
  | ccz {Γ : AState} {a b c : LFactor} {wx wz : Nat} (wd : LTarget → IdxExpr × IdxExpr)
      (hwidth : ∀ (t : LTarget) (env : Env),
        env.eval (wd t).1 = (π.at t).rounds * cksum ck (parentBlocks (env.target t)))
      (hreserve : ∀ (t : LTarget) (env : Env), env.eval (wd t).1 ≤ env.eval (wd t).2)
      (hwx : π.base.readout .x = some wx) (hwz : π.base.readout .z = some wz) (hwx0 : 0 < wx)
      (hwz0 : 0 < wz) :
      Allocates Γ (.leaf (.ccz a b c)) (Layout.cczPlanM π.at wd a b c Γ.cur Γ.blk wx wz).1
        ⟨(Layout.cczPlanM π.at wd a b c Γ.cur Γ.blk wx wz).2, Γ.blk + 9⟩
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
        (.stmt (.ppmRot (Γ.cur.rotSpec π.base ng (toTarget I ops) exp magic al ah cl ch)))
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
      Allocates Γ (.call g args δ k false) (.call g (callActualsM fams args δ Γ.cur))
        ⟨Γ.cur.plus (sg.finish.inst (callSubst sg.params args δ)), Γ.blk⟩
  /-- A-SelfCall: the solved recurrence at the actuals, reserved at nonzero rank. -/
  | selfCall {Γ : AState} {g : String} {args : List IdxExpr} {δ : IdxExpr} {k : Nat} {sg : ASum}
      {ri : RecInfo}
      (hfind : asums g = some sg) (hrec : sg.recur = some ri) :
      Allocates Γ (.call g args δ k true) (.call g (callActualsM fams args δ Γ.cur))
        ⟨Γ.cur.plus (ri.reservation (callSubst sg.params args δ)), Γ.blk⟩

end FormalRV.Compile.Passes.LayoutM

