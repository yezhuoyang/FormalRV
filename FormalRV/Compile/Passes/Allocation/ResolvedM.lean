import FormalRV.Compile.Passes.Allocation.Resolved
import FormalRV.Compile.Passes.Layout.LayoutRulesM

/-!
# S6 over a family table: resolution as inference rules

The multi-family form of `FormalRV/Compile/Passes/Allocation/Resolved.lean`: the same lemmas over a family table.

`Resolves fams rsums C`: the rules of S6 for a program over the families `fams` (a data operand is in
one of them).  Resolution decides def-use only, so the protocol table does not occur; the
definitions, bindings and states are those of the single-family `Resolve`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase
  toffPorts toffRecords toffV)
open FormalRV.Compile.PreparationExecution (arity)
open FormalRV.Compile.Passes.Layout (Fact FactsHold factsFV distinct siteEq sdistinct slotEq
  pdistinct litDistinct posConst famCandidates inRange portSlot reserved srcFree callWrites
  writtenBy pwrittenBy callSubst famApart opsFree)
open FormalRV.Compile.Passes.Resolve

/-! ## §5. VQECᴿ -/

/-- The operands of a request, resolved (`Layout.portTarget` without blocks): a data operand
must be in family `fams`; a port operand names its slot's latest preparation. -/
def rtarget (fams : List String) (ports : List DPEntry) : List Operand → Option (List ROperand)
  | [] => some []
  | .data f :: ops => if f.lfam ∈ fams then (rtarget fams ports ops).map (.data f :: ·) else none
  | .port e kind :: ops =>
      match dplookup e ports with
      | some p => (rtarget fams ports ops).map (.port p kind :: ·)
      | none => none

/-! ## §6. The rules -/

/-- **The rules of S6.**  One rule per rule of `Layout.Lays`, with its def-use premises: the
lookups, the barriers, the exports, the facts, the rank ceiling `C`, the kept registers, and the
fresh names' separation from the facts, the ceiling and the source expressions.  Its cursor,
width, pitch and band premises are allocation's. -/
inductive Resolves (fams : List String) (rsums : String → Option RSum) (C : IdxExpr) :
    List Fact → RState → VProg → RProg → RState → Prop where
  | skip {F : List Fact} {Δ : RState} : Resolves fams rsums C F Δ .skip .skip Δ
  | seq {F : List Fact} {Δ Δ₁ Δ₂ : RState} {a b : VProg} {ra rb : RProg} :
      Resolves fams rsums C F Δ a ra Δ₁ → Resolves fams rsums C F Δ₁ b rb Δ₂ →
      Resolves fams rsums C F Δ (.seq a b) (.seq ra rb) Δ₂
  /-- R-Measure: the slot is bound to the leaf's label. -/
  | measure {F : List Fact} {Δ : RState} {ops : List Operand} {dst : CSite}
      {rops : List ROperand}
      (hops : rtarget fams Δ.ports ops = some rops) (hfree : Layout.opsFree ops = true)
      (hdst : srcFree dst.idx = true) :
      Resolves fams rsums C F Δ (.leaf (.measure ops dst))
        (.leaf (.measure rops dst Δ.next (decide (dst.reg ∈ Δ.mirror))))
        { Δ with recs := .bound dst (.leaf Δ.next) :: Δ.recs, next := Δ.next + 1 }
  /-- R-Readout: the port's definition is read out; the slot is bound to the leaf's label, and
  the port is hidden. -/
  | readout {F : List Fact} {Δ : RState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind}
      {dst : CSite} {p : PDef}
      (hops : rtarget fams Δ.ports [.port e kind] = some [.port p kind]) (hfree : srcFree e = true)
      (hdst : srcFree dst.idx = true) :
      Resolves fams rsums C F Δ (.leaf (.readout e kind dst))
        (.leaf (.readout p kind dst Δ.next (decide (dst.reg ∈ Δ.mirror))))
        { Δ with recs := .bound dst (.leaf Δ.next) :: Δ.recs, ports := .mask e :: Δ.ports
                 next := Δ.next + 1 }
  /-- R-Fused: the gate binds none of the pattern's records and ports: barriers over the six
  record slots, masks over the three ports. -/
  | fused {F : List Fact} {Δ : RState} {g : FormalRV.Compile.Passes.Select.FusedGate}
      {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite}
      (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams)
      (hfree : opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] = true)
      (hrec : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) = true)
      (hports : (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) = true)
      (hkind : c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z))
      (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Δ.mirror.contains r.reg) = true) :
      Resolves fams rsums C F Δ (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
        (.leaf (.fused g c [t]))
        { Δ with recs := [r₀, r₁, r₂, r₃, r₄, r₅].map .barrier ++ Δ.recs
                 ports := [a₀, a₁, a₂].map .mask ++ Δ.ports }
  /-- R-FusedH: `H CX H` fused is the lattice-surgery `CZ`; it binds none of the pattern's
  eighteen records and nine ports. -/
  | fusedH {F : List Fact} {Δ : RState} {c t : LFactor}
      {h₁ p h₂ : FormalRV.Compile.Passes.Select.Trio}
      (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c, .data t] = true)
      (hpfree : (h₁.ports ++ p.ports ++ h₂.ports).all srcFree = true)
      (hrec : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) = true)
      (hdist : [h₁, p, h₂].all (fun h ↦
        sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
      (hports : [h₁, p, h₂].all (fun h ↦
        pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
      (hkind : c.lkind = .z ∧ t.lkind = .z)
      (hmir : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Δ.mirror.contains r.reg) =
        true) :
      Resolves fams rsums C F Δ (.leaf (.fusedH c t h₁ p h₂)) (.leaf (.fused .cz c [t]))
        { Δ with recs := (h₁.records ++ p.records ++ h₂.records).map .barrier ++ Δ.recs
                 ports := (h₁.ports ++ p.ports ++ h₂.ports).map .mask ++ Δ.ports }
  /-- R-FusedPair: `CX(c,t) CX(c,u)` fused is the CNOT onto `X_t X_u`; it binds none of the
  quarters' eight records and four ports. -/
  | fusedPair {F : List Fact} {Δ : RState} {c t u : LFactor}
      {p : FormalRV.Compile.Passes.Select.Trio} {a₃ : IdxExpr} {r₆ r₇ : CSite}
      (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hu : u.lfam ∈ fams)
      (hfree : opsFree [.data c, .data t, .data u] = true)
      (hpfree : (p.ports ++ [a₃]).all srcFree = true)
      (hrec : (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
        sdistinct r₆ r₇) = true)
      (hkind : c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x)
      (hmir : (p.records ++ [r₆, r₇]).all (fun r ↦ !Δ.mirror.contains r.reg) = true) :
      Resolves fams rsums C F Δ (.leaf (.fusedPair c t u p a₃ r₆ r₇)) (.leaf (.fused .cx c [t, u]))
        { Δ with recs := (p.records ++ [r₆, r₇]).map .barrier ++ Δ.recs
                 ports := (p.ports ++ [a₃]).map .mask ++ Δ.ports }
  /-- R-Had: ppmc's `H` fused is the `H` gadget; it binds none of the quarters' six records and
  three ports. -/
  | hadamard {F : List Fact} {Δ : RState} {q : LFactor} {xFirst : Bool}
      {h : FormalRV.Compile.Passes.Select.Trio}
      (hq : q.lfam ∈ fams) (hfree : opsFree [.data q] = true)
      (hpfree : h.ports.all srcFree = true)
      (hrec : h.records.all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
      (hports : (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
      (hkind : q.lkind = .z)
      (hmir : h.records.all (fun r ↦ !Δ.mirror.contains r.reg) = true) :
      Resolves fams rsums C F Δ (.leaf (.hadamard q xFirst h)) (.leaf (.had q))
        { Δ with recs := h.records.map .barrier ++ Δ.recs
                 ports := h.ports.map .mask ++ Δ.ports }
  /-- R-Ccz: ppmc's seven-injection `CCZ` fused is the teleported `CCZ`; it binds none of the
  pattern's records and ports. -/
  | ccz {F : List Fact} {Δ : RState} {a b c : LFactor} {us : List TUnit} {ns : List Quart}
      (ha : a.lfam ∈ fams) (hb : b.lfam ∈ fams) (hc : c.lfam ∈ fams)
      (hfree : opsFree [.data a, .data b, .data c] = true)
      (hpfree : (cczPorts us ns).all srcFree = true)
      (hrec : (cczRecords us ns).all (fun r ↦ srcFree r.idx) = true)
      (hdist : FormalRV.Compile.Passes.Layout.sdistinctAll (cczRecords us ns) = true)
      (hkind : a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x))
      (hlen : us.length = 7 ∧ ns.length = 3)
      (hmir : (cczRecords us ns).all (fun r ↦ !Δ.mirror.contains r.reg) = true) :
      Resolves fams rsums C F Δ (.leaf (.ccz a b c us ns)) (.leaf (.ccz a b c))
        { Δ with recs := (cczRecords us ns).map .barrier ++ Δ.recs
                 ports := (cczPorts us ns).map .mask ++ Δ.ports }
  /-- R-Toffoli: ppmc’s `CCX` pattern fused resolves as its program `toffV`; afterwards the
  pattern’s records are barriers and its ports masks. -/
  | toffoli {F : List Fact} {Δ Δ₁ : RState} {a b t : LFactor} {pre : Option Quart}
      {x₁ : Quart} {us : List TUnit} {ns : List Quart} {x₂ : Quart} {post : Option Quart}
      {rv : RProg} {rd : FormalRV.PPM.Prog.PKind → Bool}
      (ha : a.lfam ∈ fams) (hb : b.lfam ∈ fams) (ht : t.lfam ∈ fams)
      (hfree : opsFree [.data a, .data b, .data t] = true)
      (hpfree : (toffPorts pre x₁ us ns x₂ post).all srcFree = true)
      (hrec : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) = true)
      (hdist : FormalRV.Compile.Passes.Layout.sdistinctAll (toffRecords pre x₁ us ns x₂ post) = true)
      (hkind : a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z)
      (hlen : us.length = 7 ∧ ns.length = 3)
      (hmir : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Δ.mirror.contains r.reg) = true)
      (hbody : Resolves fams rsums C F Δ (Readout.toffVR rd a b t pre x₁ us ns x₂ post) rv Δ₁) :
      Resolves fams rsums C F Δ (.leaf (.toffoli a b t pre x₁ us ns x₂ post)) rv
        { Δ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Δ.recs
                  ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Δ.ports }
  | frame {F : List Fact} {Δ : RState} {ops : List Operand} {rops : List ROperand}
      (hops : rtarget fams Δ.ports ops = some rops) (hfree : Layout.opsFree ops = true) :
      Resolves fams rsums C F Δ (.leaf (.frame ops)) (.leaf (.frame rops)) Δ
  /-- R-Read: the frame reads the definition that reaches its slot. -/
  | condFrame {F : List Fact} {Δ : RState} {s : CSite} {ops : List Operand}
      {rops : List ROperand} {d : Def}
      (hops : rtarget fams Δ.ports ops = some rops) (hfree : Layout.opsFree ops = true)
      (hs : srcFree s.idx = true) (hread : dlookup F s Δ.recs = some d) :
      Resolves fams rsums C F Δ (.leaf (.condFrame s ops)) (.leaf (.condFrame (.bits d) rops)) Δ
  /-- R-ReadSrc: the frame reads the cell of a kept register. -/
  | condFrameSrc {F : List Fact} {Δ : RState} {s : CSite} {ops : List Operand}
      {rops : List ROperand}
      (hops : rtarget fams Δ.ports ops = some rops) (hfree : Layout.opsFree ops = true)
      (hs : srcFree s.idx = true) (hmir : s.reg ∈ Δ.mirror) :
      Resolves fams rsums C F Δ (.leaf (.condFrame s ops))
        (.leaf (.condFrame (.src s.reg s.idx) rops)) Δ
  | guard {F : List Fact} {Δ Δ₁ : RState} {s : CSite} {b : VProg} {rb : RProg} {d : Def}
      (hs : srcFree s.idx = true) (hread : dlookup F s Δ.recs = some d)
      (hbody : Resolves fams rsums C F Δ b rb Δ₁) :
      Resolves fams rsums C F Δ (.guard s b) (.guard (.bits d) rb)
        { Δ₁ with recs := (rwritten rsums b).map .barrier ++ Δ.recs
                  ports := rpmasks rsums b ++ Δ.ports }
  | guardSrc {F : List Fact} {Δ Δ₁ : RState} {s : CSite} {b : VProg} {rb : RProg}
      (hs : srcFree s.idx = true) (hmir : s.reg ∈ Δ.mirror)
      (hbody : Resolves fams rsums C F Δ b rb Δ₁) :
      Resolves fams rsums C F Δ (.guard s b) (.guard (.src s.reg s.idx) rb)
        { Δ₁ with recs := (rwritten rsums b).map .barrier ++ Δ.recs
                  ports := rpmasks rsums b ++ Δ.ports }
  /-- A symbolic parameter branch: both arms from the entry bindings, each under its bracket;
  afterwards the writes of both are barriers. -/
  | ite {F : List Fact} {Δ Δ₁ Δ₂ : RState} {p : GPred} {a b : VProg} {ra rb : RProg}
      (g : IdxExpr) (gv ev : String)
      (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
      (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
      (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
      (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
      (ha : Resolves fams rsums C (.nz g :: F) Δ a ra Δ₁)
      (hb : Resolves fams rsums C (.nz (.sub (.lit 1) g) :: F) { Δ with next := Δ₁.next } b rb Δ₂) :
      Resolves fams rsums C F Δ (.ite p a b) (.ite g gv ev (Δ.recs, Δ.ports) ra rb)
        { Δ₂ with recs := (rwritten rsums a ++ rwritten rsums b).map .barrier ++ Δ.recs
                  ports := (rpmasks rsums a ++ rpmasks rsums b) ++ Δ.ports }
  | iteTrue {F : List Fact} {Δ Δ₁ : RState} {p : GPred} {a b : VProg} {ra : RProg}
      (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = true)
      (ha : Resolves fams rsums C F Δ a ra Δ₁) :
      Resolves fams rsums C F Δ (.ite p a b) (.iteLit ra) Δ₁
  | iteFalse {F : List Fact} {Δ Δ₁ : RState} {p : GPred} {a b : VProg} {rb : RProg}
      (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = false)
      (hb : Resolves fams rsums C F Δ b rb Δ₁) :
      Resolves fams rsums C F Δ (.ite p a b) (.iteLit rb) Δ₁
  /-- R-For: the trip from the barriers and the families of the trips before; afterwards the
  barriers and the families of every trip. -/
  | forRange {F : List Fact} {Δ Δb : RState} {v : String} {lo hi : IdxExpr} {b : VProg}
      {rb : RProg} (ex : List RExport)
      (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true) (hhi : srcFree hi = true)
      (hvlo : v ∉ lo.freeVars []) (hvhi : v ∉ hi.freeVars []) (hvF : v ∉ factsFV F)
      (hvC : v ∉ C.freeVars [])
      (hbody : Resolves fams rsums C (.range v lo hi :: F)
        (Δ.tripX rsums b (rfamTrip ex lo v)) b rb Δb)
      (hex : ∀ e ∈ ex, exportOK rsums b v (Δ.tripX rsums b (rfamTrip ex lo v)) Δb e = true)
      (hexn : (ex.map (·.site.reg)).Nodup)
      (last : Bool) (hlast : last = true → ∀ env : QecSemantics.Env, env.eval lo < env.eval hi) :
      Resolves fams rsums C F Δ (.forRange v lo hi b) (.forRange v lo hi ex (Δ.recs, Δ.ports) rb)
        (Δ.afterLoopX rsums b Δb.next (ex.map (·.entry lo hi) ++
          rlastIf last v (.sub hi (.lit 1)) (Δ.tripX rsums b (rfamTrip ex lo v)) Δb))
  /-- R-ForDown: a reserved counter `kv` ascends, `v = hi − 1 − kv`. -/
  | forDown {F : List Fact} {Δ Δb : RState} {v kv : String} {hi : IdxExpr} {b : VProg}
      {rb : RProg}
      (hvd : v ≠ rvDatabase) (hk : reserved kv = true) (hhi : srcFree hi = true)
      (hkhi : kv ∉ hi.freeVars []) (hvhi : v ∉ hi.freeVars []) (hvk : v ≠ kv)
      (hvF : v ∉ factsFV F) (hkF : kv ∉ factsFV F)
      (hvC : v ∉ C.freeVars []) (hkC : kv ∉ C.freeVars [])
      (hbody : Resolves fams rsums C (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
        (Δ.trip rsums b) b rb Δb)
      (last : Bool) (hlast : last = true → ∀ env : QecSemantics.Env, 0 < env.eval hi) :
      Resolves fams rsums C F Δ (.forDown v hi b) (.forDown v kv hi (Δ.recs, Δ.ports) rb)
        (Δ.afterLoopX rsums b Δb.next
          ((rlastIf last v (.lit 0) (Δ.trip rsums b) Δb).map (DEntry.last kv (.sub hi (.lit 1)))))
  | rotate {F : List Fact} {Δ : RState} {ng : Bool} {ops : List Operand}
      {exp magic al ah cl ch : IdxExpr} {rops : List ROperand}
      (hops : rtarget fams Δ.ports ops = some rops) (hfree : Layout.opsFree ops = true)
      (hexp : srcFree exp = true) :
      Resolves fams rsums C F Δ (.leaf (.rotate ng ops exp magic al ah cl ch))
        (.leaf (.rotate ng rops exp magic al ah cl ch)) Δ
  /-- R-Prepare: the slots are bound to the preparation's blocks. -/
  | prepare {F : List Fact} {Δ : RState} {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr}
      (hslot : srcFree slot = true) :
      Resolves fams rsums C F Δ (.leaf (.prepare sp slot)) (.leaf (.prepare sp slot Δ.next))
        (Δ.afterPrep sp slot)
  /-- R-Call: the callee's final bindings, through this call site, above the caller's. -/
  | call {F : List Fact} {Δ : RState} {g : String} {args : List IdxExpr} {δ : IdxExpr}
      {sg : RSum}
      (hfind : rsums g = some sg) (hlen : sg.params.length = args.length)
      (hargs : args.all srcFree = true) (hδ : srcFree δ = true)
      (hrank : ∀ env : QecSemantics.Env, FactsHold env F →
        env.eval (sg.callRank args δ) < env.eval C)
      (hmir : sg.mirror = Δ.mirror) :
      Resolves fams rsums C F Δ (.call g args δ) (.call g args δ Δ.next false)
        (Δ.afterCall sg args δ)
  /-- R-SelfCall: a recursive gadget's call of itself, at nonzero rank. -/
  | selfCall {F : List Fact} {Δ : RState} {g : String} {args : List IdxExpr} {δ : IdxExpr}
      {sg : RSum} {ri : RRec}
      (hfind : rsums g = some sg) (hrec : sg.recur = some ri)
      (hlen : sg.params.length = args.length)
      (hargs : args.all srcFree = true) (hδ : srcFree δ = true)
      (hrank : ∀ env : QecSemantics.Env, FactsHold env F →
        env.eval (sg.callRank args δ) < env.eval C)
      (hpos : ∀ env : QecSemantics.Env, FactsHold env F → env.eval (.var ri.rank) ≠ 0)
      (hmir : sg.mirror = Δ.mirror) :
      Resolves fams rsums C F Δ (.call g args δ) (.call g args δ Δ.next true)
        (Δ.afterSelfCall ri)

end FormalRV.Compile.Passes.LayoutM
