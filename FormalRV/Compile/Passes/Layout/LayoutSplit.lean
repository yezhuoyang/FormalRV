import FormalRV.Compile.Passes.Layout.LayoutBridge
import FormalRV.Compile.Passes.Layout.LayoutDerive

/-!
# S6 and S7 as functions: the parts shared by every family table

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.4.  OCaml twins:
`compiler/lib/qppm_to_qec/lowering/lower_resolve.ml`,
`compiler/lib/qppm_to_qec/lowering/lower_alloc.ml`.

Resolution makes `derive`'s def-use choices on VQEC and returns VQECᴿ: the bracket of a symbolic
branch and the names of its loops (`rv_g⟨n⟩`, `rv_e⟨n⟩`), a descending loop's counter
(`rv_d⟨n⟩`), a loop's exports over `rv_x⟨n⟩` (a first resolution of the trip without exports
offers them; they are kept when a second resolution with them passes every check), and a call's
choice between a self-call and an ordinary call.  This module holds the steps that do not read a
data family (`resolveSeq`, `resolveGuard`, `resolveBranch`, `resolveIte`, `resolveFor`,
`resolveDown`, `resolveCall`, with `rrankOK_sound` and `rselfRankOK_sound`) and allocation's label
table (`Table`, `baseInterp`, `interpOf`): what the cursors were at every label, from which a loop's
pitch is measured. `LayoutSplitM` assembles them into `resolve`, `collect` and `alloc` over a
family table and proves `resolve_sound` and `alloc_sound`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Split

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Core.Symbolic (NExpr Poly)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase
  toffPorts toffRecords toffVLeaves toffV leavesV)
open FormalRV.Compile.Passes.QecSemantics (Env surgeryBlock)
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.Resolve (Def PDef DEntry DPEntry RExport ROperand RRead RLeaf RProg
  Live RSum RRec RState dlookup dplookup rtarget)

/-! ## §1. Resolution -/

abbrev ROut := Option (RProg × RState × Nat)
abbrev RRecF := List Fact → RState → Nat → ROut

variable (fam : String) (rsums : String → Option RSum) (C : IdxExpr)
  (rd : FormalRV.PPM.Prog.PKind → Bool)

def resolveSeq (ra rb : RRecF) (F : List Fact) (Δ : RState) (n : Nat) : ROut :=
  match ra F Δ n with
  | none => none
  | some (a, Δ₁, n₁) =>
      match rb F Δ₁ n₁ with
      | none => none
      | some (b, Δ₂, n₂) => some (.seq a b, Δ₂, n₂)

def resolveBase (F : List Fact) (Δ : RState) (n : Nat) : VLeaf → ROut
  | .readout e kind dst =>
      match dplookup e Δ.ports with
      | none => none
      | some p =>
          if srcFree e && srcFree dst.idx then
            some (.leaf (.readout p kind dst Δ.next (decide (dst.reg ∈ Δ.mirror))),
              { Δ with recs := .bound dst (.leaf Δ.next) :: Δ.recs, ports := .mask e :: Δ.ports
                       next := Δ.next + 1 }, n)
          else none
  | .measure ops dst =>
      match rtarget fam Δ.ports ops with
      | none => none
      | some rops =>
          if opsFree ops && srcFree dst.idx then
            some (.leaf (.measure rops dst Δ.next (decide (dst.reg ∈ Δ.mirror))),
              { Δ with recs := .bound dst (.leaf Δ.next) :: Δ.recs, next := Δ.next + 1 }, n)
          else none
  | .frame ops =>
      match rtarget fam Δ.ports ops with
      | none => none
      | some rops => if opsFree ops then some (.leaf (.frame rops), Δ, n) else none
  | .condFrame s ops =>
      match rtarget fam Δ.ports ops with
      | none => none
      | some rops =>
          if opsFree ops && srcFree s.idx then
            if s.reg ∈ Δ.mirror then some (.leaf (.condFrame (.src s.reg s.idx) rops), Δ, n)
            else
              match dlookup F s Δ.recs with
              | none => none
              | some d => some (.leaf (.condFrame (.bits d) rops), Δ, n)
          else none
  | .prepare sp slot =>
      if srcFree slot then some (.leaf (.prepare sp slot Δ.next), Δ.afterPrep sp slot, n) else none
  | .fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      if decide (c.lfam = fam) && decide (t.lfam = fam) &&
          opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] &&
          [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) &&
          (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) &&
          (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) &&
          decide (c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z)) &&
          [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.fused g c [t]),
          { Δ with recs := [r₀, r₁, r₂, r₃, r₄, r₅].map .barrier ++ Δ.recs
                   ports := [a₀, a₁, a₂].map .mask ++ Δ.ports }, n)
      else none
  | .fusedH c t h₁ p h₂ =>
      if decide (c.lfam = fam) && decide (t.lfam = fam) && opsFree [.data c, .data t] &&
          (h₁.ports ++ p.ports ++ h₂.ports).all srcFree &&
          (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) &&
          [h₁, p, h₂].all (fun h ↦
            sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) &&
          [h₁, p, h₂].all (fun h ↦
            pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) &&
          decide (c.lkind = .z ∧ t.lkind = .z) &&
          (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.fused .cz c [t]),
          { Δ with recs := (h₁.records ++ p.records ++ h₂.records).map .barrier ++ Δ.recs
                   ports := (h₁.ports ++ p.ports ++ h₂.ports).map .mask ++ Δ.ports }, n)
      else none
  | .fusedPair c t u p a₃ r₆ r₇ =>
      if decide (c.lfam = fam) && decide (t.lfam = fam) && decide (u.lfam = fam) &&
          opsFree [.data c, .data t, .data u] && (p.ports ++ [a₃]).all srcFree &&
          (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) &&
          (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ && sdistinct r₆ r₇) &&
          decide (c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x) &&
          (p.records ++ [r₆, r₇]).all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.fused .cx c [t, u]),
          { Δ with recs := (p.records ++ [r₆, r₇]).map .barrier ++ Δ.recs
                   ports := (p.ports ++ [a₃]).map .mask ++ Δ.ports }, n)
      else none
  | .ccz a b c us ns =>
      if decide (a.lfam = fam) && decide (b.lfam = fam) && decide (c.lfam = fam) &&
          opsFree [.data a, .data b, .data c] && (cczPorts us ns).all srcFree &&
          (cczRecords us ns).all (fun r ↦ srcFree r.idx) && sdistinctAll (cczRecords us ns) &&
          decide (a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x)) &&
          decide (us.length = 7 ∧ ns.length = 3) &&
          (cczRecords us ns).all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.ccz a b c),
          { Δ with recs := (cczRecords us ns).map .barrier ++ Δ.recs
                   ports := (cczPorts us ns).map .mask ++ Δ.ports }, n)
      else none
  | .hadamard q _ h =>
      if decide (q.lfam = fam) && opsFree [.data q] && h.ports.all srcFree &&
          h.records.all (fun r ↦ srcFree r.idx) &&
          (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) &&
          (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) &&
          decide (q.lkind = .z) &&
          h.records.all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.had q),
          { Δ with recs := h.records.map .barrier ++ Δ.recs
                   ports := h.ports.map .mask ++ Δ.ports }, n)
      else none
  | .rotate ng ops exp magic al ah cl ch =>
      match rtarget fam Δ.ports ops with
      | none => none
      | some rops =>
          if opsFree ops && srcFree exp then
            some (.leaf (.rotate ng rops exp magic al ah cl ch), Δ, n)
          else none
  | .toffoli _ _ _ _ _ _ _ _ _ => none

def resolveGuard (s : CSite) (b : VProg) (rb : RRecF) (F : List Fact) (Δ : RState) (n : Nat) :
    ROut :=
  if srcFree s.idx then
    if s.reg ∈ Δ.mirror then
      match rb F Δ n with
      | none => none
      | some (r, Δ₁, n₁) =>
          some (.guard (.src s.reg s.idx) r,
            { Δ₁ with recs := (Resolve.rwritten rsums b).map .barrier ++ Δ.recs,
                      ports := Resolve.rpmasks rsums b ++ Δ.ports }, n₁)
    else
      match dlookup F s Δ.recs with
      | none => none
      | some d =>
          match rb F Δ n with
          | none => none
          | some (r, Δ₁, n₁) =>
              some (.guard (.bits d) r,
                { Δ₁ with recs := (Resolve.rwritten rsums b).map .barrier ++ Δ.recs,
                          ports := Resolve.rpmasks rsums b ++ Δ.ports }, n₁)
  else none

def resolveBranch (p : GPred) (a b : VProg) (ra rb : RRecF) (F : List Fact) (Δ : RState)
    (n : Nat) : ROut :=
  let gv := "rv_g" ++ toString n
  let ev := "rv_e" ++ toString n
  if srcFree (bracket p) && reserved gv && reserved ev &&
      !(factsFV F).contains gv && !(factsFV F).contains ev &&
      !(C.freeVars []).contains gv && !(C.freeVars []).contains ev then
    match ra (.nz (bracket p) :: F) Δ (n + 1) with
    | none => none
    | some (r₁, Δ₁, n₁) =>
        match rb (.nz (.sub (.lit 1) (bracket p)) :: F) { Δ with next := Δ₁.next } n₁ with
        | none => none
        | some (r₂, Δ₂, n₂) =>
            some (.ite (bracket p) gv ev (Δ.recs, Δ.ports) r₁ r₂,
              { Δ₂ with recs := (Resolve.rwritten rsums a ++ Resolve.rwritten rsums b).map .barrier
                          ++ Δ.recs,
                        ports := (Resolve.rpmasks rsums a ++ Resolve.rpmasks rsums b) ++ Δ.ports },
              n₂)
  else none

def resolveIte (p : GPred) (a b : VProg) (ra rb : RRecF) (F : List Fact) (Δ : RState) (n : Nat) :
    ROut :=
  if ce (bracket p) = .lit 1 then (ra F Δ n).map fun (r, Δ', n') ↦ (.iteLit r, Δ', n')
  else if ce (bracket p) = .lit 0 then (rb F Δ n).map fun (r, Δ', n') ↦ (.iteLit r, Δ', n')
  else resolveBranch rsums C p a b ra rb F Δ n

/-- The records a loop over `v` may export, from a trip resolved to `stop` (`exportsOf`). -/
def rexportsOf (b : VProg) (v : String) (stop : RState) (n : Nat) : List RExport :=
  let x := "rv_x" ++ toString n
  let cand (r : FormalRV.QParamPPM.CReg) : Option RExport :=
    match (Resolve.rwritten rsums b).find? (fun w ↦ w.reg == r && !(w.idx matches .lit _)) with
    | none => none
    | some w =>
        match dlookup [] w stop.recs with
        | none => none
        | some d => some ⟨⟨w.idx.subst [(v, .var x)], r⟩, x, .subst [(v, .var x)] d⟩
  [cand .c, cand .m].filterMap id

/-- A loop with exports `ex`, from a resolution `res` of its trip with them, after the checks. -/
def finishRFor (v : String) (lo hi : IdxExpr) (b : VProg) (Δ : RState) (ex : List RExport) :
    ROut → ROut
  | none => none
  | some (rb, Δb, n₁) =>
      if ex.all (fun e ↦ Resolve.exportOK rsums b v (Δ.tripX rsums b (Resolve.rfamTrip ex lo v))
        Δb e) && decide ((ex.map (·.site.reg)).Nodup) then
        some (.forRange v lo hi ex (Δ.recs, Δ.ports) rb,
          Δ.afterLoopX rsums b Δb.next (ex.map (·.entry lo hi) ++
            Resolve.rlastIf (atLeastOnce lo hi) v (.sub hi (.lit 1))
              (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) Δb), n₁)
      else none

def resolveFor (v : String) (lo hi : IdxExpr) (b : VProg) (rb : RRecF) (F : List Fact)
    (Δ : RState) (n : Nat) : ROut :=
  if srcFree lo && srcFree hi && v != rvDatabase &&
      !(lo.freeVars []).contains v && !(hi.freeVars []).contains v &&
      !(factsFV F).contains v && !(C.freeVars []).contains v then
    match rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip [] lo v)) n with
    | none => none
    | some (r₀, Δ₀, n₀) =>
        let cands := (rexportsOf rsums b v Δ₀ n).filter fun e ↦
          Resolve.exportOK rsums b v (Δ.tripX rsums b (Resolve.rfamTrip [] lo v)) Δ₀ e
        if cands.isEmpty then finishRFor rsums v lo hi b Δ [] (some (r₀, Δ₀, n₀))
        else
          match finishRFor rsums v lo hi b Δ cands
              (rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip cands lo v)) n) with
          | some r => some r
          | none => finishRFor rsums v lo hi b Δ [] (some (r₀, Δ₀, n₀))
  else none

def resolveDown (v : String) (hi : IdxExpr) (b : VProg) (rb : RRecF) (F : List Fact) (Δ : RState)
    (n : Nat) : ROut :=
  let kv := "rv_d" ++ toString n
  if srcFree hi && v != rvDatabase && reserved kv && !(hi.freeVars []).contains kv &&
      !(hi.freeVars []).contains v && v != kv &&
      !(factsFV F).contains v && !(factsFV F).contains kv &&
      !(C.freeVars []).contains v && !(C.freeVars []).contains kv then
    match rb (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F) (Δ.trip rsums b) (n + 1) with
    | none => none
    | some (r, Δb, n₁) =>
        some (.forDown v kv hi (Δ.recs, Δ.ports) r,
          Δ.afterLoopX rsums b Δb.next
            ((Resolve.rlastIf (atLeastOnce (.lit 0) hi) v (.lit 0) (Δ.trip rsums b) Δb).map
              (Resolve.DEntry.last kv (.sub hi (.lit 1)))), n₁)
  else none

/-- `rankOK` on a resolution summary. -/
def rrankOK (sg : RSum) (args : List IdxExpr) (δ : IdxExpr) : Bool :=
  Poly.le? (Core.Symbolic.norm (.add (sg.callRank args δ) (.lit 1))) (FormalRV.Core.Symbolic.norm C)

def rselfRankOK (sg : RSum) (ri : RRec) (args : List IdxExpr) (δ : IdxExpr) : Bool :=
  decide (C = sg.ceiling) && decide (sg.depth = .var ri.rank) &&
    decide (ce ((IdxExpr.var ri.rank).subst (callSubst sg.params args δ)) =
      ce (.sub (.var ri.rank) (.lit 1)))

def rselfRec (sg : RSum) (args : List IdxExpr) (δ : IdxExpr) (F : List Fact) : Option RRec :=
  match sg.recur with
  | some ri => if rankNZ F ri.rank && rselfRankOK C sg ri args δ then some ri else none
  | none => none

def resolveCall (g : String) (args : List IdxExpr) (δ : IdxExpr) (F : List Fact) (Δ : RState)
    (n : Nat) : ROut :=
  match rsums g with
  | none => none
  | some sg =>
      if decide (sg.params.length = args.length) && args.all srcFree && srcFree δ &&
          decide (sg.mirror = Δ.mirror) then
        match rselfRec C sg args δ F with
        | some ri => some (.call g args δ Δ.next true, Δ.afterSelfCall ri, n + 1)
        | none =>
            if rrankOK C sg args δ then some
              (.call g args δ Δ.next false, Δ.afterCall sg args δ, n + 1)
            else none
      else none

theorem rrankOK_sound {sg : RSum} {args : List IdxExpr} {δ : IdxExpr}
    (h : rrankOK C sg args δ = true) (env : Env) : env.eval (sg.callRank args δ) < env.eval C := by
  have := Poly.le?_sound (env.vars ++ env.globals) env.arrays _ _ h
  rw [FormalRV.Core.Symbolic.norm_eval, FormalRV.Core.Symbolic.norm_eval] at this
  simp only [NExpr.eval] at this
  show (sg.callRank args δ).eval (env.vars ++ env.globals) env.arrays <
    C.eval (env.vars ++ env.globals) env.arrays
  omega

theorem rselfRankOK_sound {sg : RSum} {ri : RRec} {args : List IdxExpr} {δ : IdxExpr}
    (h : rselfRankOK C sg ri args δ = true) (env : Env) (hr : env.eval (.var ri.rank) ≠ 0) :
    env.eval (sg.callRank args δ) < env.eval C := by
  simp only [rselfRankOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hC, hd⟩, hs⟩ := h
  have h1 := congrArg env.eval hs
  rw [eval_ce, eval_ce] at h1
  have h2 : env.eval (sg.callRank args δ) =
      sg.rank + env.eval ((IdxExpr.var ri.rank).subst (callSubst sg.params args δ)) := by
    simp only [RSum.callRank, RSum.ceiling, hd]; rfl
  have h3 : env.eval C = sg.rank + env.eval (.var ri.rank) := by
    rw [hC]; simp only [RSum.ceiling, hd]; rfl
  have h4 : env.eval (.sub (.var ri.rank) (.lit 1)) = env.eval (.var ri.rank) - 1 := rfl
  omega

section alloc

open FormalRV.Compile.Passes.Allocate
  (Interp CallInfo bandOf blockOf toTarget toFactor toSel liveFV ASum
  AState exportBandOK Allocates)
open FormalRV.Compile.PreparationExecution (arity)

/-- What allocation found at each label, newest first: a leaf's band, a preparation's logical
cursor, a call site's record and logical cursors and callee. -/
structure Table where
  leaf : List (Nat × Band)
  prep : List (Nat × IdxExpr)
  call : List (Nat × (IdxExpr × IdxExpr × String))

def Table.empty : Table := ⟨[], [], []⟩

def defaultBand : Band := ⟨.lit 0, .lit 0⟩

/-- The interpretation of labels no table mentions. -/
def baseInterp : Interp :=
  ⟨fun _ ↦ defaultBand, fun _ ↦ .lit 0,
    fun _ ↦ ⟨.lit 0, .lit 0, fun _ ↦ defaultBand, fun _ ↦ .lit 0⟩⟩

variable (π : Protocol) (nchecks : Nat) (asums : String → Option ASum)

/-- The interpretation a table gives over `base`, a call site through its callee's own
interpretation. -/
def interpOf (base : Interp) (t : Table) : Interp :=
  { leaf := fun l ↦ (t.leaf.lookup l).getD (base.leaf l)
    prep := fun l ↦ (t.prep.lookup l).getD (base.prep l)
    call := fun k ↦ match t.call.lookup k with
      | some (cr, lab, g) =>
          match asums g with
          | some sg => ⟨cr, lab, bandOf sg.interp, blockOf sg.interp⟩
          | none => base.call k
      | none => base.call k }

end alloc

end FormalRV.Compile.Passes.Split
