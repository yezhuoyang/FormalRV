import FormalRV.Compile.Passes.Layout.LayoutRules
import FormalRV.Compile.Passes.FamilyTable

/-!
# L5 over a family table: the rules

The multi-family form of the rules of `FormalRV/Compile/Passes/Layout/LayoutRules.lean`.

`LayoutM.Lays fams π ck` is `Layout.Lays fam π nchecks` with three changes:

* a data operand may be in any family of `fams` (`portTargetM`), and a call passes every family
  (`callActualsM`);
* a surgery's syndrome width is its rounds times the checks of its parent blocks, each block
  counted by its own family (`cksum ck`);
* a surgery's rounds are the largest among its target's families (`ProtocolM.at`), as
  `Local_plan.measurement_protocol_for_families` computes them.

The fused templates run several surgeries, so each takes one protocol per surgery
(`fusedBlockM`, `hadBlockM`, `cczPlanM`); with one protocol they are the old templates, by `rfl`.
-/

set_option autoImplicit false

/-! ## §0. The fused templates, one protocol per surgery -/

namespace FormalRV.Compile.Passes.Layout

open FormalRV.QParamPPM (CSite CReg)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.QecSemantics (surgeryBlock parentBlocks Env extractionSite)

/-- The cursors after a fused block's second surgery, and after its readout. -/
def Cursors.fused₃M (c : Cursors) (π₁ π₂ : Protocol) (reserve₁ reserve₂ : IdxExpr) : Cursors :=
  (c.fused₂ π₁ reserve₁).advance π₂ reserve₂
def Cursors.fused₄M (c : Cursors) (π₁ π₂ : Protocol) (reserve₁ reserve₂ : IdxExpr) (w : Nat) :
    Cursors :=
  { c.fused₃M π₁ π₂ reserve₁ reserve₂ with
    records := .add (c.fused₃M π₁ π₂ reserve₁ reserve₂).records (.lit w) }

/-- `fusedBlock` with the protocol `π₁` for the surgery of `Z_c Z_x` and `π₂` for the surgery of
`X_x` and the targets. -/
def fusedBlockM (π₁ π₂ : Protocol) (c : LFactor) (ts : LTarget) (cur : Cursors) (blk : Nat)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) : Prog :=
  let x : Band := ⟨cur.logical, .add cur.logical (.lit 1)⟩
  let c₁ := cur.fused₁
  let c₂ := cur.fused₂ π₁ reserve₁
  let c₃ := cur.fused₃M π₁ π₂ reserve₁ reserve₂
  let t₁ : LTarget := [c, ancillaFactor cur.logical .z]
  let t₂ : LTarget := ancillaFactor cur.logical .x :: ts
  .seq (.seq (.seq (.seq (.stmt (.alloc .logical x)) (.stmt (.prepState .plus x)))
    (.seq (surgeryBlock t₁ (c₁.merged π₁ t₁ blk) (.lit π₁.rounds) (c₁.syndrome width₁)
        (c₁.parent π₁ width₁))
      (surgeryBlock t₂ (c₂.merged π₂ t₂ (blk + 1)) (.lit π₂.rounds) (c₂.syndrome width₂)
        (c₂.parent π₂ width₂))))
    (readoutBlock (ancillaFactor cur.logical .z) (c₃.readoutBand w)))
    (.seq (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π₂) 0] [c]))
      (.stmt (.condFrame [.bits .cRec (c₁.selector π₁) 0] ts)))
      (.stmt (.condFrame [.bits .cRec (c₃.readoutBand w) 0] ts)))

def LState.afterFusedM (Γ : LState) (π₁ π₂ : Protocol) (reserve₁ reserve₂ : IdxExpr) (w : Nat)
    (ports : List IdxExpr) (records : List CSite) : LState :=
  { cur := Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w
    recs := records.map .barrier ++ Γ.recs
    ports := ports.map .mask ++ Γ.ports
    blk := Γ.blk + 2
    mirror := Γ.mirror }

/-- The printed fan surgery. -/
def fanSurgery (fixed : LTarget) (m : MergedBlock) (rounds : IdxExpr) (syndrome parent : Band) :
    Prog :=
  let inner : Prog :=
    .seq (.seq (.seq (.seq (.stmt (.mergeOp fixed (some m)))
      (.stmt (.extract rounds (some { extractionSite fixed m.mname syndrome parent with
        efan := m.fan }))))
      (.stmt (.decode rounds (some (.cSyn, syndrome)))))
      (.stmt (.decode rounds (some (.cRec, m.mout)))))
      (.stmt (.split (some { sblk := m.mname, yields := fixed })))
  .seq (.seq (.seq (.stmt (.alloc .phys m.manc)) (.stmt (.prepPlus m.manc)))
    (.stmt (.alloc .phys m.mcheckAnc))) inner

/-- **The printed fan block** (`Lower_alloc.fan_block`): `|+⟩` on `x`, the surgery of `Z_c Z_x`,
the printed fan surgery on `[X_x]` (its merge carrying `fan`, its extraction the range), the readout
of `Z_x`, the frame `Z_c` on the second surgery's outcome, and for every member of the range where
the mask is set (the guard loop `gname`) the frames `X_t(v)` on the first surgery's outcome and on
the readout. -/
def fanBlockM (π₁ π₂ : Protocol) (c : LFactor) (fan : Fan) (gname : String) (cur : Cursors)
    (blk : Nat) (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) : Prog :=
  let x : Band := ⟨cur.logical, .add cur.logical (.lit 1)⟩
  let c₁ := cur.fused₁
  let c₂ := cur.fused₂ π₁ reserve₁
  let c₃ := cur.fused₃M π₁ π₂ reserve₁ reserve₂
  let t₁ : LTarget := [c, ancillaFactor cur.logical .z]
  let fixed : LTarget := [ancillaFactor cur.logical .x]
  .seq (.seq (.seq (.seq (.stmt (.alloc .logical x)) (.stmt (.prepState .plus x)))
    (.seq (surgeryBlock t₁ (c₁.merged π₁ t₁ blk) (.lit π₁.rounds) (c₁.syndrome width₁)
        (c₁.parent π₁ width₁))
      (fanSurgery fixed { c₂.merged π₂ fixed (blk + 1) with fan := some fan } (.lit π₂.rounds)
        (c₂.syndrome width₂) (c₂.parent π₂ width₂))))
    (readoutBlock (ancillaFactor cur.logical .z) (c₃.readoutBand w)))
    (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π₂) 0] [c]))
      (.forRange fan.binder fan.lo fan.hi (.forRange gname (.lit 0) fan.mask
        (.seq (.stmt (.condFrame [.bits .cRec (c₁.selector π₁) 0] [fan.factor]))
          (.stmt (.condFrame [.bits .cRec (c₃.readoutBand w) 0] [fan.factor]))))))

/-- The state after a printed fan block: the fused gate's cursors, and barriers over the loop's
records and ports (they name the loop's binder, so they hide every slot of their registers). -/
def LState.afterFanM (Γ : LState) (π₁ π₂ : Protocol) (reserve₁ reserve₂ : IdxExpr) (w : Nat)
    (ports : List IdxExpr) (records : List CSite) : LState :=
  { cur := Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w
    recs := records.map .barrier ++ Γ.recs
    ports := ports.map .barrier ++ Γ.ports
    blk := Γ.blk + 2
    mirror := Γ.mirror }

theorem fusedBlockM_diag (π : Protocol) (c : LFactor) (ts : LTarget) (cur : Cursors) (blk : Nat)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) :
    fusedBlockM π π c ts cur blk width₁ reserve₁ width₂ reserve₂ w =
      fusedBlock π c ts cur blk width₁ reserve₁ width₂ reserve₂ w := rfl

theorem afterFusedM_diag (Γ : LState) (π : Protocol) (reserve₁ reserve₂ : IdxExpr) (w : Nat)
    (ports : List IdxExpr) (records : List CSite) :
    Γ.afterFusedM π π reserve₁ reserve₂ w ports records =
      Γ.afterFused π reserve₁ reserve₂ w ports records := rfl

/-- The cursors inside the `H` gadget, one protocol per surgery. -/
def Cursors.had₃M (c : Cursors) (π₁ π₂ : Protocol) (reserve₁ reserve₂ : IdxExpr) : Cursors :=
  (c.had₂ π₁ reserve₁).advance π₂ reserve₂
def Cursors.had₄M (c : Cursors) (π₁ π₂ π₃ : Protocol) (reserve₁ reserve₂ reserve₃ : IdxExpr) :
    Cursors :=
  (c.had₃M π₁ π₂ reserve₁ reserve₂).advance π₃ reserve₃
def Cursors.had₅M (c : Cursors) (π₁ π₂ π₃ : Protocol) (reserve₁ reserve₂ reserve₃ : IdxExpr)
    (w : Nat) : Cursors :=
  { c.had₄M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ with
    records := .add (c.had₄M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃).records (.lit w) }

/-- `hadBlock` with the protocols `π₁`, `π₂`, `π₃` of its three surgeries. -/
def hadBlockM (π₁ π₂ π₃ : Protocol) (q : LFactor) (cur : Cursors) (blk : Nat)
    (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr) (w : Nat) : Prog :=
  let x : Band := ⟨cur.logical, .add cur.logical (.lit 1)⟩
  let c₁ := cur.fused₁
  let c₂ := cur.had₂ π₁ reserve₁
  let c₃ := cur.had₃M π₁ π₂ reserve₁ reserve₂
  let c₄ := cur.had₄M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃
  let t₁ : LTarget := [q.asX, ancillaFactor cur.logical .z]
  let t₂ : LTarget := [q]
  let t₃ : LTarget := [ancillaFactor cur.logical .x, q.asX]
  .seq (.seq (.seq (.seq (.stmt (.alloc .logical x)) (.stmt (.prepState .plus x)))
    (.seq (surgeryBlock t₁ (c₁.merged π₁ t₁ blk) (.lit π₁.rounds) (c₁.syndrome width₁)
        (c₁.parent π₁ width₁))
      (.seq (surgeryBlock t₂ (c₂.merged π₂ t₂ (blk + 1)) (.lit π₂.rounds) (c₂.syndrome width₂)
          (c₂.parent π₂ width₂))
        (.stmt (.condFrame [.bits .cRec (c₂.selector π₂) 0] [q.asX])))))
    (.seq (surgeryBlock t₃ (c₃.merged π₃ t₃ (blk + 2)) (.lit π₃.rounds) (c₃.syndrome width₃)
        (c₃.parent π₃ width₃))
      (readoutBlock (ancillaFactor cur.logical .z) (c₄.readoutBand w))))
    (.seq (.seq (.stmt (.condFrame [.bits .cRec (c₁.selector π₁) 0] [q.asX]))
        (.stmt (.condFrame [.bits .cRec (c₄.readoutBand w) 0] [q.asX])))
      (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π₂) 0] [q]))
        (.stmt (.condFrame [.bits .cRec (c₃.selector π₃) 0] [q]))))

def LState.afterHadM (Γ : LState) (π₁ π₂ π₃ : Protocol) (reserve₁ reserve₂ reserve₃ : IdxExpr)
    (w : Nat) (ports : List IdxExpr) (records : List CSite) : LState :=
  { cur := Γ.cur.had₅M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ w
    recs := records.map .barrier ++ Γ.recs
    ports := ports.map .mask ++ Γ.ports
    blk := Γ.blk + 3
    mirror := Γ.mirror }

theorem hadBlockM_diag (π : Protocol) (q : LFactor) (cur : Cursors) (blk : Nat)
    (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr) (w : Nat) :
    hadBlockM π π π q cur blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w =
      hadBlock π q cur blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w := rfl

theorem afterHadM_diag (Γ : LState) (π : Protocol) (reserve₁ reserve₂ reserve₃ : IdxExpr)
    (w : Nat) (ports : List IdxExpr) (records : List CSite) :
    Γ.afterHadM π π π reserve₁ reserve₂ reserve₃ w ports records =
      Γ.afterHad π reserve₁ reserve₂ reserve₃ w ports records := rfl

/-- `cczPlan` with the protocol of each surgery given by its target (`πof`). -/
def cczPlanM (πof : LTarget → Protocol) (wd : LTarget → IdxExpr × IdxExpr) (a b c : LFactor)
    (cur : Cursors) (blk wx wz : Nat) : Prog × Cursors :=
  let band : Band := ⟨cur.logical, .add cur.logical (.lit 3)⟩
  let anc := fun (j : Nat) (kind : FormalRV.PPM.Prog.PKind) ↦
    ancillaFactor (.add cur.logical (.lit j)) kind
  let ta : LTarget := [a, anc 0 .z]
  let tb : LTarget := [b, anc 1 .z]
  let tc : LTarget := [c, anc 2 .z]
  let c₁ : Cursors := { cur with logical := .add cur.logical (.lit 3) }
  let c₂ := c₁.advance (πof ta) (wd ta).2
  let c₃ := c₂.advance (πof tb) (wd tb).2
  let c₄ := c₃.advance (πof tc) (wd tc).2
  let c₅ : Cursors := { c₄ with records := .add c₄.records (.lit wx) }
  let c₆ : Cursors := { c₅ with records := .add c₅.records (.lit wx) }
  let c₇ : Cursors := { c₆ with records := .add c₆.records (.lit wx) }
  let f₁ := fun (cc : Cursors) (p : LFactor) ↦ ([p, ancillaFactor cc.logical .z] : LTarget)
  let f₂ := fun (cc : Cursors) (q : LFactor) ↦ ([ancillaFactor cc.logical .x, q] : LTarget)
  let fb := fun (cc : Cursors) (bk : Nat) (p q : LFactor) ↦
    fusedBlockM (πof (f₁ cc p)) (πof (f₂ cc q)) p [q] cc bk (wd (f₁ cc p)).1 (wd (f₁ cc p)).2
      (wd (f₂ cc q)).1 (wd (f₂ cc q)).2 wz
  let fe := fun (cc : Cursors) (p q : LFactor) ↦
    cc.fused₄M (πof (f₁ cc p)) (πof (f₂ cc q)) (wd (f₁ cc p)).2 (wd (f₂ cc q)).2 wz
  let c₈ := fe c₇ a b
  let c₉ := fe c₈ a c
  let sel := fun (bd : Band) ↦ CSel.bits .cRec bd 0
  (seqList [.stmt (.alloc .logical band), .stmt (.magic .cczState (.lit 1) (some band)),
    surgeryBlock ta (c₁.merged (πof ta) ta blk) (.lit (πof ta).rounds) (c₁.syndrome (wd ta).1)
      (c₁.parent (πof ta) (wd ta).1),
    surgeryBlock tb (c₂.merged (πof tb) tb (blk + 1)) (.lit (πof tb).rounds)
      (c₂.syndrome (wd tb).1) (c₂.parent (πof tb) (wd tb).1),
    surgeryBlock tc (c₃.merged (πof tc) tc (blk + 2)) (.lit (πof tc).rounds)
      (c₃.syndrome (wd tc).1) (c₃.parent (πof tc) (wd tc).1),
    readoutBlock (anc 0 .x) (c₄.readoutBand wx), readoutBlock (anc 1 .x) (c₅.readoutBand wx),
    readoutBlock (anc 2 .x) (c₆.readoutBand wx),
    .stmt (.condFrame [sel (c₄.readoutBand wx)] [a]),
    .stmt (.condFrame [sel (c₅.readoutBand wx)] [b]),
    .stmt (.condFrame [sel (c₆.readoutBand wx)] [c]),
    .guard [sel (c₁.selector (πof ta))] (fb c₉ (blk + 7) b c),
    .guard [sel (c₂.selector (πof tb))] (fb c₈ (blk + 5) a c),
    .guard [sel (c₃.selector (πof tc))] (fb c₇ (blk + 3) a b),
    .guard [sel (c₁.selector (πof ta))] (.stmt (.condFrame [sel (c₂.selector (πof tb))] [c])),
    .guard [sel (c₁.selector (πof ta))] (.stmt (.condFrame [sel (c₃.selector (πof tc))] [b])),
    .guard [sel (c₂.selector (πof tb))] (.stmt (.condFrame [sel (c₃.selector (πof tc))] [a]))],
   fe c₉ b c)

def LState.afterCczM (Γ : LState) (πof : LTarget → Protocol) (wd : LTarget → IdxExpr × IdxExpr)
    (a b c : LFactor) (wx wz : Nat) (ports : List IdxExpr) (records : List CSite) : LState :=
  { cur := (cczPlanM πof wd a b c Γ.cur Γ.blk wx wz).2
    recs := records.map .barrier ++ Γ.recs
    ports := ports.map .mask ++ Γ.ports
    blk := Γ.blk + 9
    mirror := Γ.mirror }

theorem cczPlanM_diag (π : Protocol) (wd : LTarget → IdxExpr × IdxExpr) (a b c : LFactor)
    (cur : Cursors) (blk wx wz : Nat) :
    cczPlanM (fun _ ↦ π) wd a b c cur blk wx wz = cczPlan π wd a b c cur blk wx wz := rfl

theorem afterCczM_diag (Γ : LState) (π : Protocol) (wd : LTarget → IdxExpr × IdxExpr)
    (a b c : LFactor) (wx wz : Nat) (ports : List IdxExpr) (records : List CSite) :
    Γ.afterCczM (fun _ ↦ π) wd a b c wx wz ports records =
      Γ.afterCcz π wd a b c wx wz ports records := rfl

end FormalRV.Compile.Passes.Layout

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamPPM (CSite CReg)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase FusedGate FuseKind Trio
  VContext
  toffPorts toffRecords toffV)
open FormalRV.Compile.Passes.QecSemantics (surgeryBlock parentBlocks Env)
open FormalRV.Compile.PreparationExecution (arity)
open FormalRV.Compile.Passes.Layout

/-! ## §1. Rounds per target -/

/-- The protocol parameters of a multi-code layout.  `base` carries everything that does not
depend on the target; its `rounds` are the rotation statement's.  `rounds F` are the surgery
rounds of family `F`'s code, and `floor` is where the maximum over a target starts. -/
structure ProtocolM where
  base : Protocol
  rounds : String → Nat
  floor : Nat

/-- The rounds of a surgery on `t`: the largest among its factors' families
(`Qec_families.rounds`). -/
def ProtocolM.roundsOf (π : ProtocolM) (t : LTarget) : Nat :=
  t.foldl (fun n f ↦ max n (π.rounds f.lfam)) π.floor

/-- The protocol of one surgery on `t`. -/
def ProtocolM.at (π : ProtocolM) (t : LTarget) : Protocol := { π.base with rounds := π.roundsOf t }

theorem ProtocolM.floor_le_roundsOf (π : ProtocolM) (t : LTarget) : π.floor ≤ π.roundsOf t := by
  unfold ProtocolM.roundsOf
  generalize π.floor = n
  induction t generalizing n with
  | nil => exact le_refl n
  | cons f t ih => exact le_trans (le_max_left n _) (ih (max n (π.rounds f.lfam)))

/-- Every surgery runs at least `floor` rounds. -/
theorem ProtocolM.at_rounds_pos (π : ProtocolM) (h : 0 < π.floor) (t : LTarget) :
    0 < (π.at t).rounds :=
  Nat.lt_of_lt_of_le h (π.floor_le_roundsOf t)

/-- One protocol for every target. -/
def ProtocolM.single (p : Protocol) : ProtocolM := ⟨p, fun _ ↦ p.rounds, p.rounds⟩

theorem foldl_max_const (r : Nat) :
    ∀ t : LTarget, t.foldl (fun n (_ : LFactor) ↦ max n r) r = r
  | [] => rfl
  | _ :: t => by
      rw [List.foldl_cons, Nat.max_self]
      exact foldl_max_const r t

theorem ProtocolM.single_roundsOf (p : Protocol) (t : LTarget) :
    (ProtocolM.single p).roundsOf t = p.rounds :=
  foldl_max_const p.rounds t

/-- **The single protocol is itself at every target.** -/
theorem ProtocolM.single_at (p : Protocol) (t : LTarget) : (ProtocolM.single p).at t = p := by
  unfold ProtocolM.at
  rw [ProtocolM.single_roundsOf]
  rfl

theorem ProtocolM.single_at_fun (p : Protocol) : (ProtocolM.single p).at = fun _ ↦ p :=
  funext (ProtocolM.single_at p)

/-! ## §2. Operands and calls over several families -/

/-- The operands of a request as a target: a data operand must be in one of the families
`fams`; a port operand resolves to the logical-ancilla block its slot's latest preparation
took. -/
def portTargetM (fams : List String) (ports : List PEntry) : List Operand → Option LTarget
  | [] => some []
  | .data f :: ops => if f.lfam ∈ fams then (portTargetM fams ports ops).map (f :: ·) else none
  | .port e kind :: ops =>
      match plookup e ports with
      | some patch =>
          (portTargetM fams ports ops).map (⟨"LogicalAncilla", patch, .lit 0, kind, 0⟩ :: ·)
      | none => none

theorem portTargetM_single (fam : String) (ports : List PEntry) :
    ∀ ops : List Operand, portTargetM [fam] ports ops = portTarget fam ports ops
  | [] => rfl
  | .data f :: ops => by
      simp only [portTargetM, portTarget, List.mem_singleton, portTargetM_single fam ports ops]
  | .port e kind :: ops => by
      simp only [portTargetM, portTarget, portTargetM_single fam ports ops]
      cases plookup e ports <;> rfl

/-- A call's actual arguments: the source arguments, the data base, the four resource cursors,
the first data family, the logical-ancilla family, then the other data families, as
`Lower_passes.assemble` prints them under a layout. -/
def callActualsM (fams : List String) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors) :
    List IdxExpr :=
  args ++ ([δ, c.phys, c.logical, c.syn, c.records, .var (fams.headD ""), .var "LogicalAncilla"]
    ++ fams.tail.map fun F ↦ (.var F : IdxExpr))

theorem callActualsM_single (fam : String) (args : List IdxExpr) (δ : IdxExpr) (c : Cursors) :
    callActualsM [fam] args δ c = callActuals fam args δ c := rfl

/-- The loop `fuse-fanout` fuses: `for v in [lo, hi): if g: <ppmc's CX(c, t)>`, the pattern on the
ports `a₀ a₁ a₂` and the records `r₀ … r₅`; the target, the ports and the records may mention
`v`. -/
def fanV (v : String) (lo hi : IdxExpr) (g : GPred) (c t : LFactor) (a₀ a₁ a₂ : IdxExpr)
    (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) : VProg :=
  .forRange v lo hi (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip)

/-- The context of trip `i`. -/
def tripCtx (vctx : VContext) (v : String) (lo : IdxExpr) (i : Nat) : VContext :=
  { vctx with env := (v, vctx.eval lo + i) :: vctx.env }

/-- The trips the mask selects, ascending. -/
def fanTrips (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) : List Nat :=
  (List.range (vctx.eval hi - vctx.eval lo)).filter fun i ↦
    g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv

/-! ## §3. The rules -/

/-- **The rules of L5.**  `fams` are the data families, `ck` the number of stabilizers per block of
each family's code, and `π` gives each surgery its rounds from its target's families
(`ProtocolM.at`). `C` is the rank ceiling of the body being laid out: every call's rank lies below
it.  The index `F` lists the facts that hold wherever the judged program runs: the ranges of the
enclosing loop trips and the brackets of the enclosing branch arms. -/
inductive Lays (fams : List String) (π : ProtocolM) (ck : String → Nat)
    (sums : String → Option GSum)
    (C : IdxExpr) : List Fact → LState → VProg → Prog → LState → Prop where
  | skip {F : List Fact} {Γ : LState} : Lays fams π ck sums C F Γ .skip .skip Γ
  | seq {F : List Fact} {Γ Γ₁ Γ₂ : LState} {a b : VProg} {qa qb : Prog} :
      Lays fams π ck sums C F Γ a qa Γ₁ → Lays fams π ck sums C F Γ₁ b qb Γ₂ →
      Lays fams π ck sums C F Γ (.seq a b) (.seq qa qb) Γ₂
  /-- A-Measure: the surgery template at the cursors; the source slot is bound to its final
  check pair. -/
  | measure {F : List Fact} {Γ : LState} {ops : List Operand} {dst : CSite} {target : LTarget}
      (width reserve : IdxExpr)
      (htarget : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hdst : srcFree dst.idx = true)
      (hwidth : ∀ env : Env, env.eval width =
        (π.at target).rounds *
        cksum ck (parentBlocks (env.target target)))
      (hreserve : ∀ env : Env, env.eval width ≤ env.eval reserve)
      (hmir : dst.reg ∉ Γ.mirror) :
      Lays fams π ck sums C F Γ (.leaf (.measure ops dst))
        (surgeryBlock target (Γ.cur.merged (π.at target) target Γ.blk) (.lit (π.at target).rounds)
          (Γ.cur.syndrome width) (Γ.cur.parent (π.at target) width))
        { cur := Γ.cur.advance (π.at target) reserve,
          recs := .bound dst (Γ.cur.selector (π.at target)) :: Γ.recs
          ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
  /-- A-MeasureStore: the surgery template, then the outcome stored into the slot's cell of the
  source record register, for a register the program keeps there. -/
  | measureStore {F : List Fact} {Γ : LState} {ops : List Operand} {dst : CSite}
      {target : LTarget} (width reserve : IdxExpr)
      (htarget : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hdst : srcFree dst.idx = true)
      (hwidth : ∀ env : Env, env.eval width =
        (π.at target).rounds *
        cksum ck (parentBlocks (env.target target)))
      (hreserve : ∀ env : Env, env.eval width ≤ env.eval reserve)
      (hmir : dst.reg ∈ Γ.mirror) :
      Lays fams π ck sums C F Γ (.leaf (.measure ops dst))
        (.seq (surgeryBlock target (Γ.cur.merged (π.at target) target Γ.blk)
        (.lit (π.at target).rounds) (Γ.cur.syndrome width) (Γ.cur.parent (π.at target) width))
          (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector (π.at target)) 0))))
        { cur := Γ.cur.advance (π.at target) reserve,
          recs := .bound dst (Γ.cur.selector (π.at target)) :: Γ.recs
          ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
  /-- A-Readout: the destructive readout of a port, for a register the program does not keep;
  the slot is bound to the whole band, and the port is hidden. -/
  | readout {F : List Fact} {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind}
      {dst : CSite} {f : LFactor} {w : Nat}
      (htarget : portTargetM fams Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
      (hdst : srcFree dst.idx = true) (hw : π.base.readout kind = some w) (hw0 : 0 < w)
      (hmir : dst.reg ∉ Γ.mirror) :
      Lays fams π ck sums C F Γ (.leaf (.readout e kind dst))
        (readoutBlock f (Γ.cur.readoutBand w)) (Γ.afterReadout dst e w)
  /-- A-ReadoutStore: the same, then the outcome stored into the slot's cell of the source
  record register, for a register the program keeps there. -/
  | readoutStore {F : List Fact} {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind}
      {dst : CSite} {f : LFactor} {w : Nat}
      (htarget : portTargetM fams Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
      (hdst : srcFree dst.idx = true) (hw : π.base.readout kind = some w) (hw0 : 0 < w)
      (hmir : dst.reg ∈ Γ.mirror) :
      Lays fams π ck sums C F Γ (.leaf (.readout e kind dst))
        (.seq (readoutBlock f (Γ.cur.readoutBand w))
          (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0))))
        (Γ.afterReadout dst e w)
  /-- A-Fused: the lattice-surgery gate for a fused pattern, for record registers the program
  does not keep; the pattern's records and ports are not produced (docs §8.11). -/
  | fused {F : List Fact} {Γ : LState} {g : FusedGate} {c t : LFactor}
      {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams)
      (hfree : opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] = true)
      (hrec : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) = true)
      (hports : (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) = true)
      (hkind : c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z))
      (hwidth₁ : ∀ env : Env, env.eval width₁ =
        (π.at ([c, ancillaFactor Γ.cur.logical .z])).rounds *
        cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
      (hwidth₂ : ∀ env : Env, env.eval width₂ =
        (π.at ([ancillaFactor Γ.cur.logical .x, t])).rounds *
        cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.base.readout .z = some w) (hw0 : 0 < w)
      (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fams π ck sums C F Γ (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
        (fusedBlockM (π.at [c, ancillaFactor Γ.cur.logical .z])
        (π.at [ancillaFactor Γ.cur.logical .x, t])
          c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)
        (Γ.afterFusedM (π.at [c, ancillaFactor Γ.cur.logical .z])
          (π.at [ancillaFactor Γ.cur.logical .x, t])
          reserve₁ reserve₂ w [a₀, a₁, a₂] [r₀, r₁, r₂, r₃, r₄, r₅])
  /-- A-FusedH: the lattice-surgery `CZ` on `c t` for `H_t CX(c, t) H_t` fused, for record
  registers the program does not keep; the pattern's eighteen records and nine ports are not
  produced (docs §8.11). -/
  | fusedH {F : List Fact} {Γ : LState} {c t : LFactor} {h₁ p h₂ : Trio} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams)
      (hfree : opsFree [.data c, .data t] = true)
      (hpfree : (h₁.ports ++ p.ports ++ h₂.ports).all srcFree = true)
      (hrec : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) = true)
      (hdist : [h₁, p, h₂].all (fun h ↦
        sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
      (hports : [h₁, p, h₂].all (fun h ↦
        pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
      (hkind : c.lkind = .z ∧ t.lkind = .z)
      (hwidth₁ : ∀ env : Env, env.eval width₁ =
        (π.at ([c, ancillaFactor Γ.cur.logical .z])).rounds *
        cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
      (hwidth₂ : ∀ env : Env, env.eval width₂ =
        (π.at ([ancillaFactor Γ.cur.logical .x, t])).rounds *
        cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.base.readout .z = some w) (hw0 : 0 < w)
      (hmir : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Γ.mirror.contains r.reg) =
        true) :
      Lays fams π ck sums C F Γ (.leaf (.fusedH c t h₁ p h₂))
        (fusedBlockM (π.at [c, ancillaFactor Γ.cur.logical .z])
        (π.at [ancillaFactor Γ.cur.logical .x, t])
          c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)
        (Γ.afterFusedM (π.at [c, ancillaFactor Γ.cur.logical .z])
          (π.at [ancillaFactor Γ.cur.logical .x, t])
          reserve₁ reserve₂ w (h₁.ports ++ p.ports ++ h₂.ports)
          (h₁.records ++ p.records ++ h₂.records))
  /-- A-FusedPair: the lattice-surgery CNOT from `c` onto `X_t X_u` for `CX(c,t) CX(c,u)` fused,
  for record registers the program does not keep; the four quarters' eight records and four
  ports are not produced (docs §8.11). -/
  | fusedPair {F : List Fact} {Γ : LState} {c t u : LFactor} {p : Trio} {a₃ : IdxExpr}
      {r₆ r₇ : CSite} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hu : u.lfam ∈ fams)
      (hfree : opsFree [.data c, .data t, .data u] = true)
      (hpfree : (p.ports ++ [a₃]).all srcFree = true)
      (hrec : (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
        sdistinct r₆ r₇) = true)
      (hkind : c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x)
      (hwidth₁ : ∀ env : Env, env.eval width₁ =
        (π.at ([c, ancillaFactor Γ.cur.logical .z])).rounds *
        cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
      (hwidth₂ : ∀ env : Env, env.eval width₂ =
        (π.at ([ancillaFactor Γ.cur.logical .x, t, u])).rounds *
        cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t, u])))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.base.readout .z = some w) (hw0 : 0 < w)
      (hmir : (p.records ++ [r₆, r₇]).all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fams π ck sums C F Γ (.leaf (.fusedPair c t u p a₃ r₆ r₇))
        (fusedBlockM (π.at [c, ancillaFactor Γ.cur.logical .z])
        (π.at [ancillaFactor Γ.cur.logical .x, t, u])
          c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)
        (Γ.afterFusedM (π.at [c, ancillaFactor Γ.cur.logical .z])
          (π.at [ancillaFactor Γ.cur.logical .x, t, u])
          reserve₁ reserve₂ w (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]))
  /-- A-Had: the `H` gadget for ppmc's `H` fused, for record registers the program does not
  keep; the quarters' six records and three ports are not produced (docs §8.11). -/
  | hadamard {F : List Fact} {Γ : LState} {q : LFactor} {xFirst : Bool} {h : Trio} {w : Nat}
      (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
      (hq : q.lfam ∈ fams) (hfree : opsFree [.data q] = true)
      (hpfree : h.ports.all srcFree = true)
      (hrec : h.records.all (fun r ↦ srcFree r.idx) = true)
      (hdist : (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
      (hports : (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
      (hkind : q.lkind = .z)
      (hwidth₁ : ∀ env : Env, env.eval width₁ =
        (π.at ([q.asX, ancillaFactor Γ.cur.logical .z])).rounds *
        cksum ck (parentBlocks (env.target [q.asX, ancillaFactor Γ.cur.logical .z])))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = (π.at ([q])).rounds *
        cksum ck (parentBlocks (env.target [q])))
      (hwidth₃ : ∀ env : Env, env.eval width₃ =
        (π.at ([ancillaFactor Γ.cur.logical .x, q.asX])).rounds *
        cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, q.asX])))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hreserve₃ : ∀ env : Env, env.eval width₃ ≤ env.eval reserve₃)
      (hw : π.base.readout .z = some w) (hw0 : 0 < w)
      (hmir : h.records.all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fams π ck sums C F Γ (.leaf (.hadamard q xFirst h))
        (hadBlockM (π.at [q.asX, ancillaFactor Γ.cur.logical .z]) (π.at [q])
        (π.at [ancillaFactor Γ.cur.logical .x, q.asX])
          q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)
        (Γ.afterHadM (π.at [q.asX, ancillaFactor Γ.cur.logical .z]) (π.at [q])
          (π.at [ancillaFactor Γ.cur.logical .x, q.asX])
          reserve₁ reserve₂ reserve₃ w h.ports h.records)
  | frame {F : List Fact} {Γ : LState} {ops : List Operand} {target : LTarget}
      (htarget : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true) :
      Lays fams π ck sums C F Γ (.leaf (.frame ops)) (.stmt (.frame target)) Γ
  /-- A-CondFrame: the frame reads the band of the slot's reaching definition. -/
  | condFrame {F : List Fact} {Γ : LState} {s : CSite} {ops : List Operand} {target : LTarget}
      {band : Band}
      (htarget : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hs : srcFree s.idx = true) (hread : lookup F s Γ.recs = some band) :
      Lays fams π ck sums C F Γ (.leaf (.condFrame s ops))
        (.stmt (.condFrame [.bits .cRec band 0] target)) Γ
  /-- A-CondFrameSrc: the frame reads the slot's cell of the source record register. -/
  | condFrameSrc {F : List Fact} {Γ : LState} {s : CSite} {ops : List Operand}
      {target : LTarget}
      (htarget : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hs : srcFree s.idx = true) (hmir : s.reg ∈ Γ.mirror) :
      Lays fams π ck sums C F Γ (.leaf (.condFrame s ops))
        (.stmt (.condFrame [.src s.reg s.idx] target)) Γ
  /-- A-Guard: the body is laid out once; afterwards its writes are barriers. -/
  | guard {F : List Fact} {Γ Γ₁ : LState} {s : CSite} {b : VProg} {q : Prog} {band : Band}
      (hs : srcFree s.idx = true) (hread : lookup F s Γ.recs = some band)
      (hbody : Lays fams π ck sums C F Γ b q Γ₁) :
      Lays fams π ck sums C F Γ (.guard s b) (.guard [.bits .cRec band 0] q)
        { Γ₁ with recs := (written sums b).map .barrier ++ Γ.recs
                  ports := pmasks sums b ++ Γ.ports }
  /-- A-GuardSrc: the guard reads the slot's cell of the source record register. -/
  | guardSrc {F : List Fact} {Γ Γ₁ : LState} {s : CSite} {b : VProg} {q : Prog}
      (hs : srcFree s.idx = true) (hmir : s.reg ∈ Γ.mirror)
      (hbody : Lays fams π ck sums C F Γ b q Γ₁) :
      Lays fams π ck sums C F Γ (.guard s b) (.guard [.src s.reg s.idx] q)
        { Γ₁ with recs := (written sums b).map .barrier ++ Γ.recs
                  ports := pmasks sums b ++ Γ.ports }
  /-- A-If: the arms are laid out one after the other, each inside a loop of `[p]` or
  `1 - [p]` trips over a reserved binder; afterwards the writes of both arms are barriers.
  `g` is any expression denoting the bracket `[p]`.  Each arm runs only where its bracket is
  nonzero, which is a fact inside it. -/
  | ite {F : List Fact} {Γ Γ₁ Γ₂ : LState} {p : GPred} {a b : VProg} {qa qb : Prog}
      (g : IdxExpr) (gv ev : String)
      (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
      (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
      (hgvΓ : gv ∉ Γ.freeVars)
        (hevΓ : ev ∉ (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars)
      (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
      (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
      (ha : Lays fams π ck sums C (.nz g :: F) Γ a qa Γ₁)
      (hb : Lays fams π ck sums C (.nz (.sub (.lit 1) g) :: F)
        ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ b qb Γ₂)
      (hgv₁ : gv ∉ Γ₁.cur.freeVars) (hev₂ : ev ∉ Γ₂.cur.freeVars) :
      Lays fams π ck sums C F Γ (.ite p a b)
        (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb))
        { Γ₂ with recs := (written sums a ++ written sums b).map .barrier ++ Γ.recs
                  ports := (pmasks sums a ++ pmasks sums b) ++ Γ.ports }
  /-- A-If with a constant condition: only the live arm is laid out, and its bindings stay. -/
  | iteTrue {F : List Fact} {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qa : Prog}
      (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = true)
      (ha : Lays fams π ck sums C F Γ a qa Γ₁) :
      Lays fams π ck sums C F Γ (.ite p a b) qa Γ₁
  | iteFalse {F : List Fact} {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qb : Prog}
      (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = false)
      (hb : Lays fams π ck sums C F Γ b qb Γ₁) :
      Lays fams π ck sums C F Γ (.ite p a b) qb Γ₁
  /-- A-For: the body is laid out once, `v - lo` pitches past the loop's cursors; inside it,
  `lo ≤ v < hi`.  Afterwards the families of every trip and, when the loop runs at least once
  and `last` asks for them, the last trip's bindings at `v = hi - 1`, above the barriers. -/
  | forRange {F : List Fact} {Γ Γb : LState} {v : String} {lo hi : IdxExpr} {b : VProg}
      {qb : Prog}
      (W : Cursors) (ex : List Export) (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true)
      (hhi : srcFree hi = true)
      (hvΓ : v ∉ Γ.freeVars) (hvlo : v ∉ lo.freeVars []) (hvhi : v ∉ hi.freeVars [])
      (hvW : v ∉ W.freeVars) (hvF : v ∉ factsFV F) (hvC : v ∉ C.freeVars [])
      (hbody : Lays fams π ck sums C (.range v lo hi :: F)
        (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v)))) b qb Γb)
      (hex : ∀ e ∈ ex, exportOK sums b v
        (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v))))
        Γb e = true) (hexn : (ex.map (·.site.reg)).Nodup)
      (hpitch : ∀ env : Env, env.eval lo ≤ env.eval (.var v) → env.eval (.var v) < env.eval hi →
        Cursors.Within env (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
      (last : Bool) (hlast : last = true → ∀ env : Env, env.eval lo < env.eval hi) :
      Lays fams π ck sums C F Γ (.forRange v lo hi b) (.forRange v lo hi qb)
        (Γ.afterLoopX sums b (.sub hi lo) W Γb.blk (ex.map (·.entry lo hi) ++
          lastIf last v (.sub hi (.lit 1))
            (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v)))) Γb))
  /-- A-ForDown: a reserved counter `k` ascends over `[0, hi)`, and a one-trip loop binds
  `v = hi - 1 - k`; the body is laid out once, `k` pitches past the loop's cursors; inside it,
  both lie in `[0, hi)`.  Afterwards, when the loop runs at least once and `last` asks for them,
  the last trip's bindings at `v = 0`, `k = hi - 1`, above the barriers. -/
  | forDown {F : List Fact} {Γ Γb : LState} {v kv : String} {hi : IdxExpr} {b : VProg}
      {qb : Prog}
      (W : Cursors) (hvd : v ≠ rvDatabase) (hk : reserved kv = true)
      (hhi : srcFree hi = true) (hkhi : kv ∉ hi.freeVars []) (hvhi : v ∉ hi.freeVars [])
      (hvk : v ≠ kv) (hvΓ : v ∉ Γ.freeVars) (hkΓ : kv ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
      (hkW : kv ∉ W.freeVars) (hvF : v ∉ factsFV F) (hkF : kv ∉ factsFV F)
      (hvC : v ∉ C.freeVars []) (hkC : kv ∉ C.freeVars [])
      (hbody : Lays fams π ck sums C (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
        (Γ.trip sums b (.var kv) W) b qb Γb)
      (hpitch : ∀ env : Env, env.eval (.var kv) < env.eval hi →
        env.eval (.var v) + env.eval (.var kv) + 1 = env.eval hi →
        Cursors.Within env (Γ.trip sums b (.var kv) W).cur Γb.cur W)
      (last : Bool) (hlast : last = true → ∀ env : Env, 0 < env.eval hi) :
      Lays fams π ck sums C F Γ (.forDown v hi b)
        (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
          (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb))
        (Γ.afterLoopX sums b hi W Γb.blk
          ((lastIf last v (.lit 0) (Γ.trip sums b (.var kv) W) Γb).map
            (Entry.last kv (.sub hi (.lit 1)))))
  /-- A-Rotate: one rotation statement at the cursors. -/
  | rotate {F : List Fact} {Γ : LState} {ng : Bool} {ops : List Operand}
      {exp magic al ah cl ch : IdxExpr} {target : LTarget}
      (htarget : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
      (hexp : srcFree exp = true) :
      Lays fams π ck sums C F Γ (.leaf (.rotate ng ops exp magic al ah cl ch))
        (.stmt (.ppmRot (Γ.cur.rotSpec π.base ng target exp magic al ah cl ch))) (Γ.afterRot ah ch)
  /-- A-Prepare: fresh logical-ancilla blocks at the cursor, the delivery, and the port's
  slots bound to the blocks (`Local_plan.preparation`). -/
  | prepare {F : List Fact} {Γ : LState} {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr}
      (hslot : srcFree slot = true) :
      Lays fams π ck sums C F Γ (.leaf (.prepare sp slot))
        (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
        (.stmt (prepStmt sp (Γ.cur.prepBand sp)))) (Γ.afterPrep sp slot)
  /-- A-Call: the callee's summary, instantiated at the actuals (`Call_summary.instantiate`);
  the call's rank lies below the ceiling wherever the call runs. -/
  | call {F : List Fact} {Γ : LState} {g : String} {args : List IdxExpr} {δ : IdxExpr}
      {sg : GSum}
      (hfind : sums g = some sg) (hlen : sg.params.length = args.length)
      (hargs : args.all srcFree = true) (hδ : srcFree δ = true)
      (hrank : ∀ env : Env, FactsHold env F → env.eval (sg.callRank args δ) < env.eval C)
      (hmir : sg.finish.mirror = Γ.mirror) :
      Lays fams π ck sums C F Γ (.call g args δ) (.call g (callActualsM fams args δ Γ.cur))
        (Γ.afterCall sg args δ)
  /-- A-SelfCall: a recursive gadget calling itself reserves its solved recurrence at the
  actuals, guarded by its rank; the call runs only at nonzero rank. -/
  | selfCall {F : List Fact} {Γ : LState} {g : String} {args : List IdxExpr} {δ : IdxExpr}
      {sg : GSum} {ri : RecInfo}
      (hfind : sums g = some sg) (hrec : sg.recur = some ri)
      (hlen : sg.params.length = args.length)
      (hargs : args.all srcFree = true) (hδ : srcFree δ = true)
      (hrank : ∀ env : Env, FactsHold env F → env.eval (sg.callRank args δ) < env.eval C)
      (hpos : ∀ env : Env, FactsHold env F → env.eval (.var ri.rank) ≠ 0)
      (hmir : sg.finish.mirror = Γ.mirror) :
      Lays fams π ck sums C F Γ (.call g args δ) (.call g (callActualsM fams args δ Γ.cur))
        (Γ.afterSelfCall sg ri args δ)
  /-- A-Ccz: the teleported `CCZ` for ppmc's `CCZ(a,b,c)` fused, for record registers the
  program does not keep; the pattern's records and ports are not produced (docs §8.12). -/
  | ccz {F : List Fact} {Γ : LState} {a b c : LFactor} {us : List TUnit} {ns : List Quart}
      {wx wz : Nat} (wd : LTarget → IdxExpr × IdxExpr)
      (ha : a.lfam ∈ fams) (hb : b.lfam ∈ fams) (hc : c.lfam ∈ fams)
      (hfree : opsFree [.data a, .data b, .data c] = true)
      (hpfree : (cczPorts us ns).all srcFree = true)
      (hrec : (cczRecords us ns).all (fun r ↦ srcFree r.idx) = true)
      (hdist : sdistinctAll (cczRecords us ns) = true)
      (hkind : a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x))
      (hlen : us.length = 7 ∧ ns.length = 3)
      (hwidth : ∀ (t : LTarget) (env : Env),
        env.eval (wd t).1 = (π.at t).rounds *
        cksum ck (parentBlocks (env.target t)))
      (hreserve : ∀ (t : LTarget) (env : Env), env.eval (wd t).1 ≤ env.eval (wd t).2)
      (hwx : π.base.readout .x = some wx) (hwz : π.base.readout .z = some wz) (hwx0 : 0 < wx)
      (hwz0 : 0 < wz)
      (hmir : (cczRecords us ns).all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fams π ck sums C F Γ (.leaf (.ccz a b c us ns))
        (cczPlanM π.at wd a b c Γ.cur Γ.blk wx wz).1
        (Γ.afterCczM π.at wd a b c wx wz (cczPorts us ns) (cczRecords us ns))
  /-- A-Toffoli: ppmc’s `CCX(a, b, t)` fused (`fuse-toffoli`, docs §8.12) is laid out as its
  program `toffV`: a negative quarter on `Z_t` for each absent bracket and the teleported `CCZ`
  with the factor `X_t`, the quarters' ports read out where `rd` reads their kind out
  (`Readout.toffVR`); afterwards the pattern’s records are barriers and its ports masks. -/
  | toffoli {F : List Fact} {Γ Γ₁ : LState} {a b t : LFactor} {pre : Option Quart}
      {x₁ : Quart} {us : List TUnit} {ns : List Quart} {x₂ : Quart} {post : Option Quart}
      {q : Prog} {rd : FormalRV.PPM.Prog.PKind → Bool}
      (ha : a.lfam ∈ fams) (hb : b.lfam ∈ fams) (ht : t.lfam ∈ fams)
      (hfree : opsFree [.data a, .data b, .data t] = true)
      (hpfree : (toffPorts pre x₁ us ns x₂ post).all srcFree = true)
      (hrec : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) = true)
      (hdist : sdistinctAll (toffRecords pre x₁ us ns x₂ post) = true)
      (hkind : a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z)
      (hlen : us.length = 7 ∧ ns.length = 3)
      (hmir : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Γ.mirror.contains r.reg) = true)
      (hbody : Lays fams π ck sums C F Γ (Readout.toffVR rd a b t pre x₁ us ns x₂ post) q Γ₁) :
      Lays fams π ck sums C F Γ (.leaf (.toffoli a b t pre x₁ us ns x₂ post)) q
        { Γ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs
                  ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Γ.ports }
  /-- A-Fan, the arm (`fuse-fanout`): where the guard `G` holds (`.nz G` is a fact here, and some
  trip is then selected, `hselG`), the loop `fanV` of ppmc's `CX(c, t(v))` is the printed fan
  block: one lattice-surgery CNOT from `c` onto the selected targets, the merge carrying the
  family (mask `mask`, the loop's bracket `g`), the extraction its whole range. Afterwards the
  loop's records and ports are barriers. -/
  | fanArm {F : List Fact} {Γ : LState} {v : String} {lo hi : IdxExpr} {g : GPred}
      {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
      (G mask : IdxExpr) (gname : String) (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
      (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c] = true)
      (hkind : c.lkind = .z ∧ t.lkind = .x) (hvd : v ≠ rvDatabase)
      (hsrc : [lo, hi, mask, G, t.patch, t.logical].all srcFree = true)
      (hG : Fact.nz G ∈ F)
      (hselG : ∀ vctx : VContext, vctx.eval G ≠ 0 → fanTrips vctx v lo hi g ≠ [])
      (hmask : ∀ (σ : VarEnv) (aenv : ArrEnv), mask.eval σ aenv = if g.eval σ aenv then 1 else 0)
      (hcv : ∀ (vctx : VContext) (i : Nat), (tripCtx vctx v lo i).eval c.patch = vctx.eval c.patch ∧
        (tripCtx vctx v lo i).eval c.logical = vctx.eval c.logical)
      (hdist : ∀ vctx : VContext, ∀ i ∈ fanTrips vctx v lo hi g,
        ¬ (r₁.reg = r₀.reg ∧
            (tripCtx vctx v lo i).eval r₁.idx = (tripCtx vctx v lo i).eval r₀.idx) ∧
        ¬ (r₃.reg = r₂.reg ∧
            (tripCtx vctx v lo i).eval r₃.idx = (tripCtx vctx v lo i).eval r₂.idx) ∧
        ¬ (r₅.reg = r₄.reg ∧
            (tripCtx vctx v lo i).eval r₅.idx = (tripCtx vctx v lo i).eval r₄.idx))
      (hgt : ∀ (e : Env) (y : Nat), (e.bind gname y).ground t = e.ground t)
      (hband : ∀ (e : Env) (x y : Nat) (b : Band),
        b = Γ.cur.fused₁.selector (π.at [c, ancillaFactor Γ.cur.logical .z]) ∨
          b = (Γ.cur.fused₃M (π.at [c, ancillaFactor Γ.cur.logical .z])
            (π.at [ancillaFactor Γ.cur.logical .x, t]) reserve₁ reserve₂).readoutBand w →
        ((e.bind v x).bind gname y).eval b.lo = e.eval b.lo ∧
          ((e.bind v x).bind gname y).eval b.hi = e.eval b.hi)
      (hwidth₁ : ∀ env : Env, env.eval width₁ = (π.at [c, ancillaFactor Γ.cur.logical .z]).rounds *
        cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
      (hwidth₂ : ∀ env : Env, env.eval width₂ = (π.at [ancillaFactor Γ.cur.logical .x, t]).rounds *
        cksum ck (parentBlocks (env.extractParents [ancillaFactor Γ.cur.logical .x]
          (some ⟨v, lo, hi, mask, t⟩))))
      (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
      (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
      (hw : π.base.readout .z = some w) (hw0 : 0 < w)
      (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
      Lays fams π ck sums C F Γ (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)
        (fanBlockM (π.at [c, ancillaFactor Γ.cur.logical .z])
          (π.at [ancillaFactor Γ.cur.logical .x, t]) c ⟨v, lo, hi, mask, t⟩ gname Γ.cur Γ.blk
          width₁ reserve₁ width₂ reserve₂ w)
        (Γ.afterFanM (π.at [c, ancillaFactor Γ.cur.logical .z])
          (π.at [ancillaFactor Γ.cur.logical .x, t]) reserve₁ reserve₂ w [a₀, a₁, a₂]
          [r₀, r₁, r₂, r₃, r₄, r₅])
  /-- A-Fan, the guard: the loop is the parameter branch on `p` with the arm above and an empty
  other arm (the compiler's `forRange g 0 G (block); forRange e 0 (1 - G) skip`), since where
  `p` fails no trip is selected and the loop is the identity. -/
  | fan {F : List Fact} {Γ Γ' : LState} {v : String} {lo hi : IdxExpr} {g : GPred}
      {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {q : Prog} (p : GPred)
      (hp : ∀ vctx : VContext, p.eval vctx.scope vctx.aenv = false → fanTrips vctx v lo hi g = [])
      (hite : Lays fams π ck sums C F Γ
        (.ite p (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) .skip)
        q Γ') :
      Lays fams π ck sums C F Γ (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) q Γ'
  /-- Cursors equal to the derived ones at every parameter point may replace them: `derive`
  keeps its cursors in canonical form (`cCursors`), so a long body's expressions stay small. -/
  | conv {F : List Fact} {Γ Γ₁ : LState} {v : VProg} {q : Prog} {c : Cursors}
      (h : Lays fams π ck sums C F Γ v q Γ₁) (hc : ∀ env : Env, Cursors.EvalEq env Γ₁.cur c) :
      Lays fams π ck sums C F Γ v q { Γ₁ with cur := c }

/-! ## §4. The single-family rules are an instance -/

section single

variable {fam : String} {p : Protocol} {n : Nat} {sums : String → Option GSum} {C : IdxExpr}

/-- The width premise of the old rules, in the new form. -/
theorem width_single {width : IdxExpr} {t : LTarget}
    (h : ∀ env : Env, env.eval width = p.rounds * ((parentBlocks (env.target t)).length * n)) :
    ∀ env : Env, env.eval width =
      ((ProtocolM.single p).at t).rounds * cksum (fun _ ↦ n) (parentBlocks (env.target t)) := by
  intro env
  rw [ProtocolM.single_at, cksum_const]
  exact h env

/-- **Every derivation of the single-family rules is one of the rules over the one family
`[fam]`, with one protocol and one check count.** -/
theorem lays_of_single {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Layout.Lays fam p n sums C F Γ v q Γ') :
    Lays [fam] (ProtocolM.single p) (fun _ ↦ n) sums C F Γ v q Γ' := by
  induction h with
  | skip => exact .skip
  | seq _ _ iha ihb => exact .seq iha ihb
  | @measure F _ _ _ _ width reserve ht hfree hdst hwidth hreserve hmir =>
      have h := Lays.measure (fams := [fam]) (π := ProtocolM.single p) (ck := fun _ ↦ n)
        (sums := sums) (C := C) (F := F) width reserve ((portTargetM_single fam _ _).trans ht)
        hfree hdst (width_single hwidth) hreserve hmir
      simp only [ProtocolM.single_at] at h
      exact h
  | @measureStore F _ _ _ _ width reserve ht hfree hdst hwidth hreserve hmir =>
      have h := Lays.measureStore (fams := [fam]) (π := ProtocolM.single p) (ck := fun _ ↦ n)
        (sums := sums) (C := C) (F := F) width reserve ((portTargetM_single fam _ _).trans ht)
        hfree hdst (width_single hwidth) hreserve hmir
      simp only [ProtocolM.single_at] at h
      exact h
  | readout ht hfree hdst hw hw0 hmir =>
      exact .readout ((portTargetM_single fam _ _).trans ht) hfree hdst hw hw0 hmir
  | readoutStore ht hfree hdst hw hw0 hmir =>
      exact .readoutStore ((portTargetM_single fam _ _).trans ht) hfree hdst hw hw0 hmir
  | @fused F _ _ _ _ _ _ _ _ _ _ _ _ _ _ w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂
    hres₁ hres₂ hw hw0 hmir =>
      have h := Lays.fused (fams := [fam]) (π := ProtocolM.single p) (ck := fun _ ↦ n)
        (sums := sums) (C := C) (F := F) w₁ r₁ w₂ r₂ (List.mem_singleton.mpr hc)
        (List.mem_singleton.mpr ht) hfree hrec hdist hports hkind (width_single hw₁)
        (width_single hw₂) hres₁ hres₂ hw hw0 hmir
      simp only [ProtocolM.single_at] at h
      exact h
  | @fusedH F _ _ _ _ _ _ _ w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ hres₁
    hres₂ hw hw0 hmir =>
      have h := Lays.fusedH (fams := [fam]) (π := ProtocolM.single p) (ck := fun _ ↦ n)
        (sums := sums) (C := C) (F := F) w₁ r₁ w₂ r₂ (List.mem_singleton.mpr hc)
        (List.mem_singleton.mpr ht) hfree hpfree hrec hdist hports hkind (width_single hw₁)
        (width_single hw₂) hres₁ hres₂ hw hw0 hmir
      simp only [ProtocolM.single_at] at h
      exact h
  | @fusedPair F _ _ _ _ _ _ _ _ _ w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂ hres₁
    hres₂ hw hw0 hmir =>
      have h := Lays.fusedPair (fams := [fam]) (π := ProtocolM.single p) (ck := fun _ ↦ n)
        (sums := sums) (C := C) (F := F) w₁ r₁ w₂ r₂ (List.mem_singleton.mpr hc)
        (List.mem_singleton.mpr ht) (List.mem_singleton.mpr hu) hfree hpfree hrec hdist hkind
        (width_single hw₁) (width_single hw₂) hres₁ hres₂ hw hw0 hmir
      simp only [ProtocolM.single_at] at h
      exact h
  | @hadamard F _ _ xF _ _ w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃
    hres₁ hres₂ hres₃ hw hw0 hmir =>
      have h := Lays.hadamard (fams := [fam]) (π := ProtocolM.single p) (ck := fun _ ↦ n)
        (sums := sums) (C := C) (F := F) (xFirst := xF) w₁ r₁ w₂ r₂ w₃ r₃
        (List.mem_singleton.mpr hq) hfree hpfree hrec
        hdist hports hkind (width_single hw₁) (width_single hw₂) (width_single hw₃) hres₁ hres₂
        hres₃ hw hw0 hmir
      simp only [ProtocolM.single_at] at h
      exact h
  | frame ht hfree => exact .frame ((portTargetM_single fam _ _).trans ht) hfree
  | condFrame ht hfree hs hread =>
      exact .condFrame ((portTargetM_single fam _ _).trans ht) hfree hs hread
  | condFrameSrc ht hfree hs hmir =>
      exact .condFrameSrc ((portTargetM_single fam _ _).trans ht) hfree hs hmir
  | guard hs hread _ ih => exact .guard hs hread ih
  | guardSrc hs hmir _ ih => exact .guardSrc hs hmir ih
  | ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC _ _ hgv₁ hev₂ iha ihb =>
      exact .ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC iha ihb hgv₁ hev₂
  | iteTrue hp _ ih => exact .iteTrue hp ih
  | iteFalse hp _ ih => exact .iteFalse hp ih
  | forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC _ hex hexn hpitch last hlast ih =>
      exact .forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC ih hex hexn hpitch last hlast
  | forDown W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC _ hpitch last hlast ih =>
      exact .forDown W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC ih hpitch last
        hlast
  | rotate ht hfree hexp => exact .rotate ((portTargetM_single fam _ _).trans ht) hfree hexp
  | prepare hslot => exact .prepare hslot
  | call hfind hlen hargs hδ hrank hmir => exact .call hfind hlen hargs hδ hrank hmir
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact .selfCall hfind hrec hlen hargs hδ hrank hpos hmir
  | @ccz F _ _ _ _ _ _ _ _ wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0
    hwz0 hmir =>
      have h := Lays.ccz (fams := [fam]) (π := ProtocolM.single p) (ck := fun _ ↦ n)
        (sums := sums) (C := C) (F := F) wd (List.mem_singleton.mpr ha) (List.mem_singleton.mpr hb)
        (List.mem_singleton.mpr hc) hfree hpfree hrec hdist hkind hlen
        (fun t ↦ width_single (hwd t)) hres hwx hwz hwx0 hwz0 hmir
      simp only [ProtocolM.single_at_fun] at h
      exact h
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir _ ih =>
      exact .toffoli (List.mem_singleton.mpr ha) (List.mem_singleton.mpr hb)
        (List.mem_singleton.mpr ht) hfree hpfree hrec hdist hkind hlen hmir ih
  | conv _ hc ih => exact .conv ih hc

end single

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.Layout in
#verify_clean fusedBlockM_diag
open FormalRV.Compile.Passes.Layout in
#verify_clean hadBlockM_diag
open FormalRV.Compile.Passes.Layout in
#verify_clean cczPlanM_diag
open FormalRV.Compile.Passes.LayoutM in
#verify_clean ProtocolM.single_at
open FormalRV.Compile.Passes.LayoutM in
#verify_clean portTargetM_single
open FormalRV.Compile.Passes.LayoutM in
#verify_clean callActualsM_single
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_of_single
