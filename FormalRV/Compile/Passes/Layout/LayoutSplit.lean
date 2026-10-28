import FormalRV.Compile.Passes.Layout.LayoutBridge
import FormalRV.Compile.Passes.Layout.LayoutDerive

/-!
# S6 and S7 as functions

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.4.  OCaml twins: `compiler/lib/qppm_to_qec/lower_resolve.ml`,
`compiler/lib/qppm_to_qec/lower_alloc.ml`.

`resolve` makes `derive`'s def-use choices on VQEC and returns VQECᴿ: the bracket of a symbolic
branch and the names of its loops (`rv_g⟨n⟩`, `rv_e⟨n⟩`), a descending loop's counter
(`rv_d⟨n⟩`), a loop's exports over `rv_x⟨n⟩` (a first resolution of the trip without exports
offers them; they are kept when a second resolution with them passes every check), and a call's
choice between a self-call and an ordinary call.  `resolve_sound`: every result is a
`Resolves` derivation.

Allocation has two walks over VQECᴿ.  `collect` lays a program out without checks and records,
for every label, what the cursors were (`Table`); it is how a loop's pitch is measured, from the
loop's own cursors, as `derive`'s `pitchOf` measures it.  `alloc` lays a program out against an
interpretation and checks everything `Allocates` asks, including that the interpretation agrees
with the cursors at every label.  The interpretation comes from a first `collect` of the whole
unit and is never trusted: `alloc_sound` says every result of `alloc` is an `Allocates`
derivation, whatever interpretation it was given.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Split

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Symbolic (NExpr Poly)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase
  toffPorts toffRecords toffVLeaves toffV leavesV)
open FormalRV.Compile.Passes.QecSemantics (Env surgeryBlock)
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.Resolve (Def PDef DEntry DPEntry RExport ROperand RRead RLeaf RProg
  Live RSum RRec RState dlookup dplookup rtarget Resolves)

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

/-- Leaves in sequence, resolved as `resolve` resolves `leavesV`. -/
def resolveLeaves : List VLeaf → RRecF
  | [] => fun _ Δ n ↦ some (.skip, Δ, n)
  | l :: ls => resolveSeq (fun F Δ n ↦ resolveBase fam F Δ n l) (resolveLeaves ls)

/-- R-Toffoli: ppmc’s `CCX` pattern fused, resolved as its program `toffV` with the quarters'
ports of the kinds `rd` reads out read out (`Readout.toffVR`); afterwards the pattern’s records
are barriers and its ports masks. -/
def resolveToff (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) (F : List Fact) (Δ : RState) (n : Nat) :
    ROut :=
  if decide (a.lfam = fam) && decide (b.lfam = fam) && decide (t.lfam = fam) &&
      opsFree [.data a, .data b, .data t] && (toffPorts pre x₁ us ns x₂ post).all srcFree &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) &&
      sdistinctAll (toffRecords pre x₁ us ns x₂ post) &&
      decide (a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z) &&
      decide (us.length = 7 ∧ ns.length = 3) &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Δ.mirror.contains r.reg) then
    match resolveLeaves fam (Readout.readoutLeaves rd [] (toffVLeaves a b t pre x₁ us ns x₂ post))
        F Δ n with
    | none => none
    | some (r, Δ₁, n₁) =>
        some (r, { Δ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Δ.recs,
                            ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Δ.ports }, n₁)
  else none

def resolveLeaf (F : List Fact) (Δ : RState) (n : Nat) : VLeaf → ROut
  | .toffoli a b t pre x₁ us ns x₂ post => resolveToff fam rd a b t pre x₁ us ns x₂ post F Δ n
  | l => resolveBase fam F Δ n l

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
      if ex.all (fun e ↦ Resolve.exportOK rsums b v (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) Δb e) &&
          decide ((ex.map (·.site.reg)).Nodup) then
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
  Poly.le? (FormalRV.Symbolic.norm (.add (sg.callRank args δ) (.lit 1))) (FormalRV.Symbolic.norm C)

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
            if rrankOK C sg args δ then some (.call g args δ Δ.next false, Δ.afterCall sg args δ, n + 1)
            else none
      else none

/-- **S6 as a function.** -/
def resolve : List Fact → RState → Nat → VProg → ROut
  | _, Δ, n, .skip => some (.skip, Δ, n)
  | F, Δ, n, .seq a b =>
      resolveSeq (fun F Δ n ↦ resolve F Δ n a) (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .leaf l => resolveLeaf fam rd F Δ n l
  | F, Δ, n, .guard s b => resolveGuard rsums s b (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .ite p a b =>
      resolveIte rsums C p a b (fun F Δ n ↦ resolve F Δ n a) (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .forRange v lo hi b =>
      resolveFor rsums C v lo hi b (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .forDown v hi b => resolveDown rsums C v hi b (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .call g args δ => resolveCall rsums C g args δ F Δ n

/-! ## §2. Resolution is sound -/

def RSound (v : VProg) (rf : RRecF) : Prop :=
  ∀ F Δ n r Δ' n', rf F Δ n = some (r, Δ', n') → Resolves fam rsums C F Δ v r Δ'

theorem rrankOK_sound {sg : RSum} {args : List IdxExpr} {δ : IdxExpr}
    (h : rrankOK C sg args δ = true) (env : Env) : env.eval (sg.callRank args δ) < env.eval C := by
  have := Poly.le?_sound (env.vars ++ env.globals) env.arrays _ _ h
  rw [FormalRV.Symbolic.norm_eval, FormalRV.Symbolic.norm_eval] at this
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

theorem resolveSeq_sound {a b : VProg} {ra rb : RRecF} (ha : RSound fam rsums C a ra)
    (hb : RSound fam rsums C b rb) : RSound fam rsums C (.seq a b) (resolveSeq ra rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveSeq at h
  split at h
  · cases h
  · rename_i ra' Δ₁ n₁ h₁
    split at h
    · cases h
    · rename_i rb' Δ₂ n₂ h₂
      cases h
      exact .seq (ha _ _ _ _ _ _ h₁) (hb _ _ _ _ _ _ h₂)

theorem resolveBase_sound (l : VLeaf) :
    RSound fam rsums C (.leaf l) (fun F Δ n ↦ resolveBase fam F Δ n l) := by
  intro F Δ n r Δ' n' h
  cases l with
  | ccz a b c us ns =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨haf, hbf⟩, hcf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hlen⟩, hmir⟩ := hc
      cases h
      exact .ccz haf hbf hcf hfree hpfree hrec hdist hkind hlen hmir
  | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, hfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .fused hcf htf hfree hrec (by simpa only [Bool.and_eq_true] using hdist)
        (by simpa only [Bool.and_eq_true] using hports) hkind hmir
  | fusedH c t h₁ p h₂ =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .fusedH hcf htf hfree hpfree hrec hdist hports hkind hmir
  | fusedPair c t u p a₃ r₆ r₇ =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, huf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .fusedPair hcf htf huf hfree hpfree hrec
        (by simpa only [Bool.and_eq_true] using hdist) hkind hmir
  | hadamard q xFirst h' =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨hqf, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .hadamard hqf hfree hpfree hrec (by simpa only [Bool.and_eq_true] using hdist)
        (by simpa only [Bool.and_eq_true] using hports) hkind hmir
  | readout e kind dst =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          exact .readout (by simp [rtarget, hp]) hc.1 hc.2
        · cases h
  | measure ops dst =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          exact .measure ht hc.1 hc.2
        · cases h
  | frame ops =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          cases h
          exact .frame ht hc
        · cases h
  | condFrame s ops =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          split at h
          · rename_i hm
            cases h
            exact .condFrameSrc ht hc.1 hc.2 hm
          · split at h
            · cases h
            · rename_i d hread
              cases h
              exact .condFrame ht hc.1 hc.2 hread
        · cases h
  | prepare sp slot =>
      simp only [resolveBase] at h
      split at h
      · rename_i hs
        cases h
        exact .prepare hs
      · cases h
  | rotate ng ops exp magic al ah cl ch =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          exact .rotate ht hc.1 hc.2
        · cases h
  | toffoli => simp [resolveBase] at h

theorem resolveLeaves_sound : ∀ ls : List VLeaf,
    RSound fam rsums C (leavesV ls) (resolveLeaves fam ls)
  | [] => by
      intro F Δ n r Δ₂ n₂ h
      simp only [resolveLeaves, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | l :: ls => resolveSeq_sound fam rsums C (resolveBase_sound fam rsums C l)
      (resolveLeaves_sound ls)

theorem resolveToff_sound (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    RSound fam rsums C (.leaf (.toffoli a b t pre x₁ us ns x₂ post))
      (resolveToff fam rd a b t pre x₁ us ns x₂ post) := by
  intro F Δ n r Δ₂ n₂ h
  unfold resolveToff at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hlen⟩, hmir⟩ := hc
  split at h
  · cases h
  · rename_i r₁ Δ₁ n₁ h₁
    cases h
    exact .toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir
      (resolveLeaves_sound fam rsums C _ _ _ _ _ _ _ h₁)

theorem resolveLeaf_sound (l : VLeaf) :
    RSound fam rsums C (.leaf l) (fun F Δ n ↦ resolveLeaf fam rd F Δ n l) := by
  cases l with
  | toffoli a b t pre x₁ us ns x₂ post => exact resolveToff_sound fam rsums C rd _ _ _ _ _ _ _ _ _
  | _ => exact resolveBase_sound fam rsums C _

theorem resolveGuard_sound {s : CSite} {b : VProg} {rb : RRecF}
    (hb : RSound fam rsums C b rb) :
    RSound fam rsums C (.guard s b) (resolveGuard rsums s b rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveGuard at h
  split at h
  · rename_i hs
    split at h
    · rename_i hm
      split at h
      · cases h
      · rename_i r₁ Δ₁ n₁ h₁
        cases h
        exact .guardSrc hs hm (hb _ _ _ _ _ _ h₁)
    · split at h
      · cases h
      · rename_i d hread
        split at h
        · cases h
        · rename_i r₁ Δ₁ n₁ h₁
          cases h
          exact .guard hs hread (hb _ _ _ _ _ _ h₁)
  · cases h

theorem resolveBranch_sound {p : GPred} {a b : VProg} {ra rb : RRecF}
    (ha : RSound fam rsums C a ra) (hb : RSound fam rsums C b rb) :
    RSound fam rsums C (.ite p a b) (resolveBranch rsums C p a b ra rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveBranch at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨hg, hgv⟩, hev⟩, hgvF⟩, hevF⟩, hgvC⟩, hevC⟩ := hc
    split at h
    · cases h
    · rename_i r₁ Δ₁ n₁ h₁
      split at h
      · cases h
      · rename_i r₂ Δ₂ n₂ h₂
        cases h
        exact .ite (bracket p) _ _ (bracket_eval p) hg hgv hev (not_mem_of_contains hgvF)
          (not_mem_of_contains hevF) (not_mem_of_contains hgvC) (not_mem_of_contains hevC)
          (ha _ _ _ _ _ _ h₁) (hb _ _ _ _ _ _ h₂)
  · cases h

theorem resolveIte_sound {p : GPred} {a b : VProg} {ra rb : RRecF}
    (ha : RSound fam rsums C a ra) (hb : RSound fam rsums C b rb) :
    RSound fam rsums C (.ite p a b) (resolveIte rsums C p a b ra rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveIte at h
  split at h
  · rename_i h1
    cases hra : ra F Δ n with
    | none => simp [hra] at h
    | some res =>
        obtain ⟨r₁, Δ₁, n₁⟩ := res
        simp only [hra, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .iteTrue (fun σ aenv ↦ by
          have := bracket_eval p σ aenv
          rw [ce_lit_eval h1] at this
          by_contra hne
          simp [hne] at this) (ha _ _ _ _ _ _ hra)
  · split at h
    · rename_i _ h0
      cases hrb : rb F Δ n with
      | none => simp [hrb] at h
      | some res =>
          obtain ⟨r₁, Δ₁, n₁⟩ := res
          simp only [hrb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .iteFalse (fun σ aenv ↦ by
            have := bracket_eval p σ aenv
            rw [ce_lit_eval h0] at this
            by_contra hne
            simp only [Bool.not_eq_false] at hne
            simp [hne] at this) (hb _ _ _ _ _ _ hrb)
    · exact resolveBranch_sound fam rsums C ha hb _ _ _ _ _ _ h

theorem finishRFor_sound {v : String} {lo hi : IdxExpr} {b : VProg} {rb : RRecF}
    (hb : RSound fam rsums C b rb) {F : List Fact} {Δ : RState} {n : Nat} {ex : List RExport}
    (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true) (hhi : srcFree hi = true)
    (hvlo : v ∉ lo.freeVars []) (hvhi : v ∉ hi.freeVars []) (hvF : v ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) {res : ROut}
    (hres : ∀ rb' Δb n₁, res = some (rb', Δb, n₁) →
      rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) n = some (rb', Δb, n₁))
    {r : RProg} {Δ' : RState} {n' : Nat}
    (h : finishRFor rsums v lo hi b Δ ex res = some (r, Δ', n')) :
    Resolves fam rsums C F Δ (.forRange v lo hi b) r Δ' := by
  unfold finishRFor at h
  split at h
  · cases h
  · rename_i rb' Δb n₁
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      cases h
      exact .forRange ex hvd hlo hhi hvlo hvhi hvF hvC (hb _ _ _ _ _ _ (hres _ _ _ rfl)) hc.1 hc.2
        (atLeastOnce lo hi) (fun h env ↦ atLeastOnce_sound h env)
    · cases h

theorem resolveFor_sound {v : String} {lo hi : IdxExpr} {b : VProg} {rb : RRecF}
    (hb : RSound fam rsums C b rb) :
    RSound fam rsums C (.forRange v lo hi b) (resolveFor rsums C v lo hi b rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveFor at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hvd⟩, hvlo⟩, hvhi⟩, hvF⟩, hvC⟩ := hc
    have hsnd : ∀ (ex : List RExport) (res : ROut),
        (∀ rb' Δb n₁, res = some (rb', Δb, n₁) →
          rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) n =
            some (rb', Δb, n₁)) → ∀ (r : RProg) (Δ' : RState) (n' : Nat),
        finishRFor rsums v lo hi b Δ ex res = some (r, Δ', n') →
          Resolves fam rsums C F Δ (.forRange v lo hi b) r Δ' :=
      fun ex res hres r Δ' n' h' ↦
      finishRFor_sound fam rsums C hb hvd hlo hhi (not_mem_of_contains hvlo)
        (not_mem_of_contains hvhi) (not_mem_of_contains hvF) (not_mem_of_contains hvC) hres h'
    split at h
    · cases h
    · rename_i r₀ Δ₀ n₀ h₀
      have hplain : ∀ rb' Δb n₁, some (r₀, Δ₀, n₀) = some (rb', Δb, n₁) →
          rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip [] lo v)) n =
            some (rb', Δb, n₁) := fun _ _ _ he ↦ by rw [h₀, he]
      simp only at h
      split at h
      · exact hsnd [] _ hplain _ _ _ h
      · split at h
        · rename_i res hr
          cases h
          exact hsnd _ _ (fun _ _ _ he ↦ he) _ _ _ hr
        · exact hsnd [] _ hplain _ _ _ h
  · cases h

theorem resolveDown_sound {v : String} {hi : IdxExpr} {b : VProg} {rb : RRecF}
    (hb : RSound fam rsums C b rb) :
    RSound fam rsums C (.forDown v hi b) (resolveDown rsums C v hi b rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveDown at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhi, hvd⟩, hk⟩, hkhi⟩, hvhi⟩, hvk⟩, hvF⟩, hkF⟩, hvC⟩, hkC⟩ := hc
    split at h
    · cases h
    · rename_i r₁ Δb n₁ h₁
      cases h
      exact .forDown hvd hk hhi (not_mem_of_contains hkhi) (not_mem_of_contains hvhi) hvk
        (not_mem_of_contains hvF) (not_mem_of_contains hkF) (not_mem_of_contains hvC)
        (not_mem_of_contains hkC) (hb _ _ _ _ _ _ h₁) (atLeastOnce (.lit 0) hi)
        (fun h env ↦ by have := atLeastOnce_sound h env; simpa using this)
  · cases h

theorem resolveCall_sound (g : String) (args : List IdxExpr) (δ : IdxExpr) :
    RSound fam rsums C (.call g args δ) (fun F Δ n ↦ resolveCall rsums C g args δ F Δ n) := by
  intro F Δ n r Δ' n' h
  simp only [resolveCall] at h
  split at h
  · cases h
  · rename_i sg hsg
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hlen, hargs⟩, hδ⟩, hmir⟩ := hc
      split at h
      · rename_i ri hri
        cases h
        unfold rselfRec at hri
        split at hri
        · rename_i ri' hrec
          split at hri
          · rename_i hok
            simp only [Option.some.injEq] at hri
            subst hri
            simp only [Bool.and_eq_true] at hok
            exact .selfCall hsg hrec hlen hargs hδ
              (fun env hF ↦ rselfRankOK_sound C hok.2 env (rankNZ_sound hok.1 env hF))
              (fun env hF ↦ rankNZ_sound hok.1 env hF) hmir
          · cases hri
        · cases hri
      · split at h
        · rename_i hr
          cases h
          exact .call hsg hlen hargs hδ (fun env _ ↦ rrankOK_sound C hr env) hmir
        · cases h
    · cases h

/-- **`resolve` is sound**: every result is a `Resolves` derivation. -/
theorem resolve_sound : ∀ v : VProg,
    RSound fam rsums C v (fun F Δ n ↦ resolve fam rsums C rd F Δ n v)
  | .skip => by
      intro F Δ n r Δ' n' h
      simp only [resolve, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | .seq a b => by
      simp only [resolve]
      exact resolveSeq_sound fam rsums C (resolve_sound a) (resolve_sound b)
  | .leaf l => by
      simp only [resolve]
      exact resolveLeaf_sound fam rsums C rd l
  | .guard s b => by
      simp only [resolve]
      exact resolveGuard_sound fam rsums C (resolve_sound b)
  | .ite p a b => by
      simp only [resolve]
      exact resolveIte_sound fam rsums C (resolve_sound a) (resolve_sound b)
  | .forRange v lo hi b => by
      simp only [resolve]
      exact resolveFor_sound fam rsums C (resolve_sound b)
  | .forDown v hi b => by
      simp only [resolve]
      exact resolveDown_sound fam rsums C (resolve_sound b)
  | .call g args δ => by
      simp only [resolve]
      exact resolveCall_sound fam rsums C g args δ

/-! ## §3. Allocation -/

section alloc

open FormalRV.Compile.Passes.Allocate (Interp CallInfo bandOf blockOf toTarget toFactor toSel liveFV ASum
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
  ⟨fun _ ↦ defaultBand, fun _ ↦ .lit 0, fun _ ↦ ⟨.lit 0, .lit 0, fun _ ↦ defaultBand, fun _ ↦ .lit 0⟩⟩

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

/-- A layout without checks, recording each label's cursors: the probe that measures a loop's
pitch, and the first pass that finds a unit's interpretation. -/
def collect (base : Interp) : Table → AState → RProg → Option (AState × Table)
  | t, Γ, .skip => some (Γ, t)
  | t, Γ, .seq a b =>
      match collect base t Γ a with
      | none => none
      | some (Γ₁, t₁) => collect base t₁ Γ₁ b
  | t, Γ, .leaf (.measure ops _ l _) =>
      some (⟨Γ.cur.advance π (reserveE π nchecks (toTarget (interpOf asums base t) ops)), Γ.blk + 1⟩,
        { t with leaf := (l, Γ.cur.selector π) :: t.leaf })
  | t, Γ, .leaf (.readout _ kind _ l _) =>
      match π.readout kind with
      | some w => some (⟨{ Γ.cur with records := .add Γ.cur.records (.lit w) }, Γ.blk⟩,
          { t with leaf := (l, Γ.cur.readoutBand w) :: t.leaf })
      | none => none
  | t, Γ, .leaf (.frame _) => some (Γ, t)
  | t, Γ, .leaf (.condFrame _ _) => some (Γ, t)
  | t, Γ, .leaf (.fused _ c fs) =>
      match π.readout .z with
      | some w => some (⟨Γ.cur.fused₄ π (reserveE π nchecks [c, ancillaFactor Γ.cur.logical .z])
          (reserveE π nchecks (ancillaFactor Γ.cur.logical .x :: fs)) w, Γ.blk + 2⟩, t)
      | none => none
  | t, Γ, .leaf (.ccz a b c) =>
      match π.readout .x, π.readout .z with
      | some wx, some wz =>
          some (⟨(cczPlan π (fun t ↦ (widthE π nchecks t, reserveE π nchecks t)) a b c Γ.cur Γ.blk
            wx wz).2, Γ.blk + 9⟩, t)
      | _, _ => none
  | t, Γ, .leaf (.had q) =>
      match π.readout .z with
      | some w => some (⟨Γ.cur.had₅ π (reserveE π nchecks [q.asX, ancillaFactor Γ.cur.logical .z])
          (reserveE π nchecks [q]) (reserveE π nchecks [ancillaFactor Γ.cur.logical .x, q.asX]) w,
          Γ.blk + 3⟩, t)
      | none => none
  | t, Γ, .leaf (.prepare sp _ l) =>
      some (⟨{ Γ.cur with logical := .add Γ.cur.logical (.lit (arity sp)) }, Γ.blk⟩,
        { t with prep := (l, Γ.cur.logical) :: t.prep })
  | t, Γ, .leaf (.rotate _ _ _ _ _ ah _ ch) =>
      some (⟨{ Γ.cur with phys := .add Γ.cur.phys ah, records := .add Γ.cur.records ch }, Γ.blk⟩, t)
  | t, Γ, .guard _ b => collect base t Γ b
  | t, Γ, .ite _ _ _ _ a b =>
      match collect base t Γ a with
      | none => none
      | some (Γ₁, t₁) => collect base t₁ Γ₁ b
  | t, Γ, .iteLit a => collect base t Γ a
  | t, Γ, .forRange v lo hi _ _ b =>
      match collect base t Γ b with
      | none => none
      | some (Γp, _) =>
          match boundCursors v lo hi (cCursors (Γp.cur.since Γ.cur)) with
          | none => none
          | some W =>
              match collect base t ⟨Γ.cur.shift (.sub (.var v) lo) W, Γ.blk⟩ b with
              | none => none
              | some (Γb, tb) => some (⟨Γ.cur.shift (.sub hi lo) W, Γb.blk⟩, tb)
  | t, Γ, .forDown v kv hi _ b =>
      match collect base t Γ b with
      | none => none
      | some (Γp, _) =>
          match boundCursors v (.lit 0) hi (cCursors (Γp.cur.since Γ.cur)) with
          | none => none
          | some W =>
              match collect base t ⟨Γ.cur.shift (.var kv) W, Γ.blk⟩ b with
              | none => none
              | some (Γb, tb) => some (⟨Γ.cur.shift hi W, Γb.blk⟩, tb)
  | t, Γ, .call g args δ k self =>
      match asums g with
      | none => none
      | some sg =>
          if self then
            match sg.recur with
            | some ri => some (⟨Γ.cur.plus (ri.reservation (callSubst sg.params args δ)), Γ.blk⟩, t)
            | none => none
          else
            some (⟨Γ.cur.plus (sg.finish.inst (callSubst sg.params args δ)), Γ.blk⟩,
              { t with call := (k, (Γ.cur.records, Γ.cur.logical, g)) :: t.call })

/-- **S7 as a function**: a layout against the interpretation `interpOf base t`, checking every
premise of `Allocates`.  A loop's pitch is measured by a `collect` probe from the loop's
cursors. -/
def alloc (base : Interp) (t : Table) : AState → RProg → Option (Prog × AState)
  | Γ, .skip => some (.skip, Γ)
  | Γ, .seq a b =>
      match alloc base t Γ a with
      | none => none
      | some (qa, Γ₁) =>
          match alloc base t Γ₁ b with
          | none => none
          | some (qb, Γ₂) => some (.seq qa qb, Γ₂)
  | Γ, .leaf (.measure ops dst l store) =>
      let target := toTarget (interpOf asums base t) ops
      if (interpOf asums base t).leaf l = Γ.cur.selector π then
        some (if store then
            .seq (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
                (Γ.cur.syndrome (widthE π nchecks target)) (Γ.cur.parent π (widthE π nchecks target)))
              (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0)))
          else surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
              (Γ.cur.syndrome (widthE π nchecks target)) (Γ.cur.parent π (widthE π nchecks target)),
          ⟨Γ.cur.advance π (reserveE π nchecks target), Γ.blk + 1⟩)
      else none
  | Γ, .leaf (.readout p kind dst l store) =>
      match π.readout kind with
      | none => none
      | some w =>
          if 0 < w ∧ (interpOf asums base t).leaf l = Γ.cur.readoutBand w then
            some (if store then
                .seq (readoutBlock (toFactor (interpOf asums base t) (.port p kind)) (Γ.cur.readoutBand w))
                  (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0)))
              else readoutBlock (toFactor (interpOf asums base t) (.port p kind)) (Γ.cur.readoutBand w),
              ⟨{ Γ.cur with records := .add Γ.cur.records (.lit w) }, Γ.blk⟩)
          else none
  | Γ, .leaf (.fused _ c fs) =>
      match π.readout .z with
      | none => none
      | some w =>
          if 0 < w then
            some (fusedBlock π c fs Γ.cur Γ.blk (widthE π nchecks [c, ancillaFactor Γ.cur.logical .z])
                (reserveE π nchecks [c, ancillaFactor Γ.cur.logical .z])
                (widthE π nchecks (ancillaFactor Γ.cur.logical .x :: fs))
                (reserveE π nchecks (ancillaFactor Γ.cur.logical .x :: fs)) w,
              ⟨Γ.cur.fused₄ π (reserveE π nchecks [c, ancillaFactor Γ.cur.logical .z])
                (reserveE π nchecks (ancillaFactor Γ.cur.logical .x :: fs)) w, Γ.blk + 2⟩)
          else none
  | Γ, .leaf (.ccz a b c) =>
      match π.readout .x with
      | none => none
      | some wx =>
          match π.readout .z with
          | none => none
          | some wz =>
              if 0 < wx ∧ 0 < wz then
                some ((cczPlan π (fun t ↦ (widthE π nchecks t, reserveE π nchecks t)) a b c Γ.cur
                    Γ.blk wx wz).1,
                  ⟨(cczPlan π (fun t ↦ (widthE π nchecks t, reserveE π nchecks t)) a b c Γ.cur Γ.blk
                    wx wz).2, Γ.blk + 9⟩)
              else none
  | Γ, .leaf (.had q) =>
      match π.readout .z with
      | none => none
      | some w =>
          if 0 < w then
            some (hadBlock π q Γ.cur Γ.blk
                (widthE π nchecks [q.asX, ancillaFactor Γ.cur.logical .z])
                (reserveE π nchecks [q.asX, ancillaFactor Γ.cur.logical .z])
                (widthE π nchecks [q]) (reserveE π nchecks [q])
                (widthE π nchecks [ancillaFactor Γ.cur.logical .x, q.asX])
                (reserveE π nchecks [ancillaFactor Γ.cur.logical .x, q.asX]) w,
              ⟨Γ.cur.had₅ π (reserveE π nchecks [q.asX, ancillaFactor Γ.cur.logical .z])
                (reserveE π nchecks [q])
                (reserveE π nchecks [ancillaFactor Γ.cur.logical .x, q.asX]) w, Γ.blk + 3⟩)
          else none
  | Γ, .leaf (.frame ops) => some (.stmt (.frame (toTarget (interpOf asums base t) ops)), Γ)
  | Γ, .leaf (.condFrame r ops) =>
      some (.stmt (.condFrame [toSel (interpOf asums base t) r] (toTarget (interpOf asums base t) ops)), Γ)
  | Γ, .leaf (.prepare sp _ l) =>
      if (interpOf asums base t).prep l = Γ.cur.logical then
        some (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp))) (.stmt (prepStmt sp (Γ.cur.prepBand sp))),
          ⟨{ Γ.cur with logical := .add Γ.cur.logical (.lit (arity sp)) }, Γ.blk⟩)
      else none
  | Γ, .leaf (.rotate ng ops exp magic al ah cl ch) =>
      some (.stmt (.ppmRot (Γ.cur.rotSpec π ng (toTarget (interpOf asums base t) ops) exp magic al ah cl ch)),
        ⟨{ Γ.cur with phys := .add Γ.cur.phys ah, records := .add Γ.cur.records ch }, Γ.blk⟩)
  | Γ, .guard r b =>
      match alloc base t Γ b with
      | none => none
      | some (q, Γ₁) => some (.guard [toSel (interpOf asums base t) r] q, Γ₁)
  | Γ, .ite g gv ev live a b =>
      if !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains gv then
        match alloc base t Γ a with
        | none => none
        | some (qa, Γ₁) =>
            if !(Γ₁.cur.freeVars ++ liveFV (interpOf asums base t) live).contains ev &&
                !Γ₁.cur.freeVars.contains gv then
              match alloc base t Γ₁ b with
              | none => none
              | some (qb, Γ₂) =>
                  if !Γ₂.cur.freeVars.contains ev then
                    some (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb), Γ₂)
                  else none
            else none
      else none
  | Γ, .iteLit a => alloc base t Γ a
  | Γ, .forRange v lo hi ex live b =>
      if !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains v then
        match collect π nchecks asums (interpOf asums base t) Table.empty Γ b with
        | none => none
        | some (Γp, _) =>
            match boundCursors v lo hi (cCursors (Γp.cur.since Γ.cur)) with
            | none => none
            | some W =>
                if !W.freeVars.contains v then
                  match alloc base t ⟨Γ.cur.shift (.sub (.var v) lo) W, Γ.blk⟩ b with
                  | none => none
                  | some (qb, Γb) =>
                      if ex.all (exportBandOK (interpOf asums base t) v) &&
                          pitchOK (Γ.cur.shift (.sub (.var v) lo) W) Γb.cur
                            (cCursors (Γp.cur.since Γ.cur)) then
                        some (.forRange v lo hi qb, ⟨Γ.cur.shift (.sub hi lo) W, Γb.blk⟩)
                      else none
                else none
      else none
  | Γ, .forDown v kv hi live b =>
      if !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains v &&
          !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains kv then
        match collect π nchecks asums (interpOf asums base t) Table.empty Γ b with
        | none => none
        | some (Γp, _) =>
            match boundCursors v (.lit 0) hi (cCursors (Γp.cur.since Γ.cur)) with
            | none => none
            | some W =>
                if !W.freeVars.contains v && !W.freeVars.contains kv then
                  match alloc base t ⟨Γ.cur.shift (.var kv) W, Γ.blk⟩ b with
                  | none => none
                  | some (qb, Γb) =>
                      if pitchOK (Γ.cur.shift (.var kv) W) Γb.cur (cCursors (Γp.cur.since Γ.cur)) then
                        some (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
                            (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb),
                          ⟨Γ.cur.shift hi W, Γb.blk⟩)
                      else none
                else none
      else none
  | Γ, .call g args δ k self =>
      match asums g with
      | none => none
      | some sg =>
          if self then
            match sg.recur with
            | some ri =>
                some (.call g (callActuals fam args δ Γ.cur),
                  ⟨Γ.cur.plus (ri.reservation (callSubst sg.params args δ)), Γ.blk⟩)
            | none => none
          else
            if t.call.lookup k = some (Γ.cur.records, Γ.cur.logical, g) &&
                sg.famBinders.all (fun x ↦ !(Γ.cur.records.freeVars []).contains x) then
              some (.call g (callActuals fam args δ Γ.cur),
                ⟨Γ.cur.plus (sg.finish.inst (callSubst sg.params args δ)), Γ.blk⟩)
            else none

/-- **`alloc` is sound**: every result is an `Allocates` derivation, against the interpretation it
checked. -/
theorem alloc_sound (base : Interp) (t : Table) : ∀ (r : RProg) (Γ : AState) (q : Prog)
    (Γ' : AState), alloc fam π nchecks asums base t Γ r = some (q, Γ') →
      Allocates fam π nchecks asums (interpOf asums base t) Γ r q Γ'
  | .skip, Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .skip
  | .seq a b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i qa Γ₁ h₁
        split at h
        · cases h
        · rename_i qb Γ₂ h₂
          cases h
          exact .seq (alloc_sound base t a _ _ _ h₁) (alloc_sound base t b _ _ _ h₂)
  | .leaf (.measure ops dst l store), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hl
        cases h
        exact .measure _ _ (widthE_eval π nchecks _) (widthE_le_reserveE π nchecks _) hl
      · cases h
  | .leaf (.readout p kind dst l store), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i w hw
        split at h
        · rename_i hc
          cases h
          exact .readout hw hc.1 hc.2
        · cases h
  | .leaf (.fused g c fs), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hw0
        cases h
        exact .fused _ _ _ _ (widthE_eval π nchecks _) (widthE_eval π nchecks _)
          (widthE_le_reserveE π nchecks _) (widthE_le_reserveE π nchecks _) hw hw0
  | .leaf (.ccz a b c), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i wx hwx
        split at h
        · cases h
        · rename_i wz hwz
          split_ifs at h with hw0
          cases h
          exact .ccz _ (fun t ↦ widthE_eval π nchecks t) (fun t ↦ widthE_le_reserveE π nchecks t)
            hwx hwz hw0.1 hw0.2
  | .leaf (.had q), Γ, q', Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hw0
        cases h
        exact .had _ _ _ _ _ _ (widthE_eval π nchecks _) (widthE_eval π nchecks _)
          (widthE_eval π nchecks _) (widthE_le_reserveE π nchecks _)
          (widthE_le_reserveE π nchecks _) (widthE_le_reserveE π nchecks _) hw hw0
  | .leaf (.frame ops), Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .frame
  | .leaf (.condFrame r ops), Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .condFrame
  | .leaf (.prepare sp slot l), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hp
        cases h
        exact .prepare hp
      · cases h
  | .leaf (.rotate ng ops exp magic al ah cl ch), Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .rotate
  | .guard r b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i q₁ Γ₁ h₁
        cases h
        exact .guard (alloc_sound base t b _ _ _ h₁)
  | .ite g gv ev live a b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hgv
        split at h
        · cases h
        · rename_i qa Γ₁ h₁
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            split at h
            · cases h
            · rename_i qb Γ₂ h₂
              split at h
              · rename_i hev
                cases h
                exact .ite (not_mem_of_contains hgv) (not_mem_of_contains hc.1)
                  (alloc_sound base t a _ _ _ h₁) (alloc_sound base t b _ _ _ h₂)
                  (not_mem_of_contains hc.2) (not_mem_of_contains hev)
              · cases h
          · cases h
      · cases h
  | .iteLit a, Γ, q, Γ', h => by
      simp only [alloc] at h
      exact .iteLit (alloc_sound base t a _ _ _ h)
  | .forRange v lo hi ex live b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hv
        split at h
        · cases h
        · rename_i Γp _ _
          split at h
          · cases h
          · rename_i W hW
            split at h
            · rename_i hvW
              split at h
              · cases h
              · rename_i qb Γb hb
                split at h
                · rename_i hc
                  simp only [Bool.and_eq_true, List.all_eq_true] at hc
                  cases h
                  exact .forRange W (not_mem_of_contains hv) (not_mem_of_contains hvW)
                    (alloc_sound base t b _ _ _ hb) hc.1
                    (fun env h1 h2 ↦ within_of_bound hc.2 hW h1 h2)
                · cases h
            · cases h
      · cases h
  | .forDown v kv hi live b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hvk
        simp only [Bool.and_eq_true] at hvk
        split at h
        · cases h
        · rename_i Γp _ _
          split at h
          · cases h
          · rename_i W hW
            split at h
            · rename_i hWk
              simp only [Bool.and_eq_true] at hWk
              split at h
              · cases h
              · rename_i qb Γb hb
                split at h
                · rename_i hp
                  cases h
                  exact .forDown W (not_mem_of_contains hvk.1) (not_mem_of_contains hvk.2)
                    (not_mem_of_contains hWk.1) (not_mem_of_contains hWk.2)
                    (alloc_sound base t b _ _ _ hb)
                    (fun env h1 h2 ↦ within_of_bound hp hW (Nat.zero_le _) (by omega))
                · cases h
            · cases h
      · cases h
  | .call g args δ k self, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i sg hsg
        split at h
        · rename_i hself
          subst hself
          split at h
          · rename_i ri hri
            cases h
            exact .selfCall hsg hri
          · cases h
        · rename_i hself
          simp only [Bool.not_eq_true] at hself
          subst hself
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
            cases h
            have hsite : (interpOf asums base t).call k =
                ⟨Γ.cur.records, Γ.cur.logical, bandOf sg.interp, blockOf sg.interp⟩ := by
              simp only [interpOf, hc.1, hsg]
            exact .call hsg hsite (fun x hx ↦ not_mem_of_contains (hc.2 x hx))
          · cases h

end alloc

end FormalRV.Compile.Passes.Split
