import FormalRV.Compile.Passes.Allocation.Allocated

/-!
# L5 = S6 ⨾ S7: resolution and allocation make a `Lays` derivation

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.4, route A.

`toLState I Γ Δ` merges an allocation state `Γ` (cursors, block counter) and a resolution state
`Δ` (bindings over definitions, kept registers) into `Lays`' state, interpreting every definition
by `I`.  `combine` builds `Lays`' gadget summary from resolution's and allocation's.  The main
theorem, `lays_of_resolves`, says that a resolution derivation and an allocation derivation of the
same VQECᴿ program, against one interpretation and agreeing summaries, are a `Lays` derivation.
Every existing result about `Lays` (`layout_sound`, `ledger_sound`, the end-to-end theorems) then
applies to the two stages.

The lemmas are the commuting squares the proof needs: the lookups commute with interpreting the
payloads (`lookup_map`, `plookup_map`, `portTarget_map`), since a lookup reads slots only; the
barrier and mask sets are the same under agreeing summaries; and each state operation commutes
with the merge.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Bridge

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.Resolve (Def PDef DEntry DPEntry RExport ROperand RRead RLeaf RProg
  Live RSum RRec RState dlookup dplookup rtarget rcallSlots rpcallSlots rpmasksBy)
open FormalRV.Compile.Passes.Allocate (Interp bandOf blockOf bandSubst toEntry toPEntry toFactor
  toTarget toSel liveFV ASum AState exportBandOK)

/-! ## §1. The merge -/

def toLState (I : Interp) (Γ : AState) (Δ : RState) : LState :=
  { cur := Γ.cur, recs := Δ.recs.map (toEntry I), ports := Δ.ports.map (toPEntry I), blk := Γ.blk
    mirror := Δ.mirror }

def toExport (I : Interp) (e : RExport) : Export := ⟨e.site, e.x, bandOf I e.d⟩

/-- `Lays`' summary of a gadget, from resolution's and allocation's. -/
def combine (rs : RSum) (as : ASum) : GSum :=
  { params := rs.params
    finish := ⟨as.finish, rs.recs.map (toEntry as.interp), rs.ports.map (toPEntry as.interp), as.blk,
      rs.mirror⟩
    rank := rs.rank
    depth := rs.depth
    recur := as.recur }

/-- Resolution's and allocation's summaries of one gadget agree: the same formals, every exported
family's binder listed for allocation's capture check, and the same recurrence. -/
structure SumAgree (rs : RSum) (as : ASum) : Prop where
  params : as.params = rs.params
  fams : ∀ e ∈ rs.recs, ∀ (s : CSite) (x : String) (lo hi : IdxExpr) (d : Def),
    e = .family s x lo hi d → x ∈ as.famBinders
  recur : rs.recur.map (fun rr ↦ (rr.rank, rr.children, rr.pbar)) =
    as.recur.map (fun ri ↦ (ri.rank, ri.children, ri.pbar))

/-- `Lays`' summaries are the combinations of agreeing summaries. -/
def SumsAgree (sums : String → Option GSum) (rsums : String → Option RSum)
    (asums : String → Option ASum) : Prop :=
  ∀ g, (sums g = none ∧ rsums g = none ∧ asums g = none) ∨
    ∃ rs as, rsums g = some rs ∧ asums g = some as ∧ SumAgree rs as ∧ sums g = some (combine rs as)

/-! ## §2. Lookups commute with interpretation -/

theorem lookup_map (I : Interp) (F : List Fact) (s : CSite) :
    ∀ (recs : List DEntry), lookup F s (recs.map (toEntry I)) = (dlookup F s recs).map (bandOf I)
  | [] => rfl
  | .bound s' d :: rest => by
      simp only [List.map_cons, toEntry, lookup, dlookup]
      by_cases h1 : siteEq s' s = true
      · simp [h1]
      · by_cases h2 : sdistinct s' s = true
        · simp [h1, h2, lookup_map I F s rest]
        · simp [h1, h2]
  | .barrier s' :: rest => by
      simp only [List.map_cons, toEntry, lookup, dlookup]
      by_cases h : distinct s' s = true
      · simp [h, lookup_map I F s rest]
      · simp [h]
  | .family s' x lo hi d :: rest => by
      simp only [List.map_cons, toEntry, lookup, dlookup]
      by_cases h : (s'.reg != s.reg) = true
      · simp [h, lookup_map I F s rest]
      · simp only [h, if_false, Bool.false_eq_true]
        cases (famCandidates x s'.idx s.idx).find? (fun e ↦
            decide (FormalRV.Symbolic.norm (s'.idx.subst [(x, e)]) = FormalRV.Symbolic.norm s.idx) &&
              inRange F e lo hi) with
        | some e => simp [bandOf, bandSubst]
        | none =>
            by_cases ha : famApart x s'.idx s.idx = true
            · simp [ha, lookup_map I F s rest]
            · simp [ha]

theorem plookup_map (I : Interp) (e : IdxExpr) :
    ∀ (ports : List DPEntry), plookup e (ports.map (toPEntry I)) = (dplookup e ports).map (blockOf I)
  | [] => rfl
  | .bound s p :: rest => by
      simp only [List.map_cons, toPEntry, plookup, dplookup]
      by_cases h1 : slotEq s e = true
      · simp [h1]
      · by_cases h2 : pdistinct s e = true
        · simp [h1, h2, plookup_map I e rest]
        · simp [h1, h2]
  | .barrier s :: rest => by
      simp only [List.map_cons, toPEntry, plookup, dplookup]
      by_cases h : litDistinct s e = true
      · simp [h, plookup_map I e rest]
      · simp [h]
  | .mask s :: rest => by
      simp only [List.map_cons, toPEntry, plookup, dplookup]
      by_cases h : pdistinct s e = true
      · simp [h, plookup_map I e rest]
      · simp [h]

theorem portTarget_map (I : Interp) (fam : String) (ports : List DPEntry) :
    ∀ (ops : List Operand),
      portTarget fam (ports.map (toPEntry I)) ops = (rtarget fam ports ops).map (toTarget I)
  | [] => rfl
  | .data f :: ops => by
      simp only [portTarget, rtarget]
      by_cases h : f.lfam = fam
      · simp only [h, if_true, portTarget_map I fam ports ops]
        cases rtarget fam ports ops <;> simp [toTarget, toFactor]
      · simp [h]
  | .port e kind :: ops => by
      simp only [portTarget, rtarget, plookup_map I e ports]
      cases dplookup e ports with
      | none => rfl
      | some p =>
          simp only [Option.map_some, portTarget_map I fam ports ops]
          cases rtarget fam ports ops <;> simp [toTarget, toFactor]

/-! ## §3. Barriers and masks under agreeing summaries -/

theorem coverSite_toEntry (I : Interp) (σ : List (String × IdxExpr)) (e : DEntry) :
    (toEntry I e).coverSite σ = e.coverSite σ := by
  cases e <;> rfl

theorem pcover_toPEntry (I : Interp) (σ : List (String × IdxExpr)) (e : DPEntry) :
    (toPEntry I e).pcover σ = e.pcover σ := by
  cases e <;> rfl

theorem slot_toPEntry (I : Interp) (e : DPEntry) : (toPEntry I e).slot = e.slot := by
  cases e <;> rfl

theorem coverSite_comp (I : Interp) (σ : List (String × IdxExpr)) :
    Entry.coverSite σ ∘ toEntry I = DEntry.coverSite σ := funext (coverSite_toEntry I σ)

theorem pcover_comp (I : Interp) (σ : List (String × IdxExpr)) :
    PEntry.pcover σ ∘ toPEntry I = DPEntry.pcover σ := funext (pcover_toPEntry I σ)

theorem pbarOK_map (I : Interp) (pbar : List IdxExpr) (ports : List DPEntry) :
    Layout.pbarOK pbar (ports.map (toPEntry I)) = Resolve.pbarOK pbar ports := by
  unfold Layout.pbarOK Resolve.pbarOK
  rw [List.all_map]
  congr 1
  funext e
  simp only [Function.comp, slot_toPEntry]
  generalize e.slot = t
  cases t <;> rfl

variable {sums : String → Option GSum} {rsums : String → Option RSum}
  {asums : String → Option ASum}

theorem callSlots_eq (h : SumsAgree sums rsums asums) (g : String) (args : List IdxExpr)
    (δ : IdxExpr) : callSlots sums g args δ = rcallSlots rsums g args δ := by
  rcases h g with ⟨hs, hr, _⟩ | ⟨rs, as, hr, _, hag, hs⟩
  · simp [callSlots, rcallSlots, hs, hr]
  · have hrec : as.recur.isSome = rs.recur.isSome := by
      have := hag.recur
      cases hrr : rs.recur <;> cases har : as.recur <;> simp_all
    simp [callSlots, rcallSlots, hs, hr, combine, hrec, coverSite_comp]

theorem written_eq (h : SumsAgree sums rsums asums) (b : VProg) :
    written sums b = Resolve.rwritten rsums b := by
  simp only [written, Resolve.rwritten]
  congr 1
  funext g args δ
  exact callSlots_eq h g args δ

theorem pcallSlots_eq (h : SumsAgree sums rsums asums) (g : String) (args : List IdxExpr)
    (δ : IdxExpr) : pcallSlots sums g args δ = rpcallSlots rsums g args δ := by
  rcases h g with ⟨hs, hr, _⟩ | ⟨rs, as, hr, _, hag, hs⟩
  · simp [pcallSlots, rpcallSlots, hs, hr]
  · have hrec := hag.recur
    simp only [pcallSlots, rpcallSlots, hs, hr, combine]
    cases hrr : rs.recur with
    | none =>
        cases har : as.recur with
        | none => simp [pcover_comp]
        | some ri => simp [hrr, har] at hrec
    | some rr =>
        cases har : as.recur with
        | none => simp [hrr, har] at hrec
        | some ri =>
            simp only [hrr, har, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
            obtain ⟨_, _, hp⟩ := hrec
            simp [hp, pbarOK_map]

theorem pwritten_eq (h : SumsAgree sums rsums asums) (b : VProg) :
    pwritten sums b = Resolve.rpwritten rsums b := by
  simp only [pwritten, Resolve.rpwritten]
  congr 1
  funext g args δ
  exact pcallSlots_eq h g args δ

theorem pmasksBy_map (I : Interp) (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ (b : VProg), pmasksBy pcs b = (rpmasksBy pcs b).map (toPEntry I)
  | .skip => rfl
  | .leaf (.measure _ _) | .leaf (.frame _) | .leaf (.condFrame _ _)
  | .leaf (.rotate _ _ _ _ _ _ _ _) => rfl
  | .leaf (.prepare sp slot) => by
      simp only [pmasksBy, rpmasksBy, List.map_map]
      congr 1; funext i; by_cases h : srcFree slot = true <;> simp [h, toPEntry]
  | .leaf (.readout slot _ _) => by
      by_cases h : srcFree slot = true <;> simp [pmasksBy, rpmasksBy, h, toPEntry]
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => by
      simp only [pmasksBy, rpmasksBy, List.map_cons, List.map_nil]
      by_cases h₀ : srcFree a₀ = true <;> by_cases h₁ : srcFree a₁ = true <;>
        by_cases h₂ : srcFree a₂ = true <;> simp [h₀, h₁, h₂, toPEntry]
  | .leaf (.fusedH _ _ h₁ p h₂) => by
      simp only [pmasksBy, rpmasksBy, List.map_map]
      congr 1; funext a; by_cases h : srcFree a = true <;> simp [h, toPEntry]
  | .leaf (.hadamard _ _ h') => by
      simp only [pmasksBy, rpmasksBy, List.map_map]
      congr 1; funext a; by_cases h : srcFree a = true <;> simp [h, toPEntry]
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => by
      simp only [pmasksBy, rpmasksBy, List.map_map]
      congr 1; funext a; by_cases h : srcFree a = true <;> simp [h, toPEntry]
  | .leaf (.ccz _ _ _ us ns) => by
      simp only [pmasksBy, rpmasksBy, List.map_map]
      congr 1; funext a; by_cases h : srcFree a = true <;> simp [h, toPEntry]
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => by
      simp only [pmasksBy, rpmasksBy, List.map_map]
      congr 1; funext a; by_cases h : srcFree a = true <;> simp [h, toPEntry]
  | .seq a b => by simp [pmasksBy, rpmasksBy, pmasksBy_map I pcs a, pmasksBy_map I pcs b]
  | .ite _ a b => by simp [pmasksBy, rpmasksBy, pmasksBy_map I pcs a, pmasksBy_map I pcs b]
  | .guard _ b => by simp [pmasksBy, rpmasksBy, pmasksBy_map I pcs b]
  | .forRange _ _ _ b => by simp [pmasksBy, rpmasksBy, toPEntry]
  | .forDown _ _ b => by simp [pmasksBy, rpmasksBy, toPEntry]
  | .call g args δ => by simp [pmasksBy, rpmasksBy, toPEntry]

theorem pmasks_eq (h : SumsAgree sums rsums asums) (I : Interp) (b : VProg) :
    pmasks sums b = (Resolve.rpmasks rsums b).map (toPEntry I) := by
  simp only [pmasks, Resolve.rpmasks]
  rw [pmasksBy_map I]
  congr 2
  funext g args δ
  exact pcallSlots_eq h g args δ

/-! ## §4. State operations commute with the merge -/

theorem barrier_comp (I : Interp) : toEntry I ∘ DEntry.barrier = Entry.barrier := rfl

theorem pbarrier_comp (I : Interp) : toPEntry I ∘ DPEntry.barrier = PEntry.barrier := rfl

theorem barriers_map (I : Interp) (W : List CSite) :
    (W.map DEntry.barrier).map (toEntry I) = W.map Entry.barrier := by
  simp [List.map_map, Function.comp_def, toEntry]

theorem pbarriers_map (I : Interp) (W : List IdxExpr) :
    (W.map DPEntry.barrier).map (toPEntry I) = W.map PEntry.barrier := by
  simp [List.map_map, Function.comp_def, toPEntry]

theorem freeVars_toLState (I : Interp) (Γ : AState) (Δ : RState) :
    (toLState I Γ Δ).freeVars = Γ.cur.freeVars ++ liveFV I (Δ.recs, Δ.ports) := by
  simp [LState.freeVars, toLState, liveFV]

theorem famTrip_map (I : Interp) (ex : List RExport) (lo : IdxExpr) (v : String) :
    famTrip (ex.map (toExport I)) lo v = (Resolve.rfamTrip ex lo v).map (toEntry I) := by
  simp [famTrip, Resolve.rfamTrip, List.map_map, Function.comp_def, Export.entry,
    RExport.entry, toExport, toEntry]

theorem entries_map (I : Interp) (ex : List RExport) (lo hi : IdxExpr) :
    (ex.map (toExport I)).map (·.entry lo hi) = (ex.map (·.entry lo hi)).map (toEntry I) := by
  simp [List.map_map, Function.comp_def, Export.entry, RExport.entry, toExport, toEntry]

theorem trip_eq (h : SumsAgree sums rsums asums) (I : Interp) (Γ : AState) (Δ : RState)
    (b : VProg) (off : IdxExpr) (W : Cursors) :
    (toLState I Γ Δ).trip sums b off W = toLState I ⟨Γ.cur.shift off W, Γ.blk⟩ (Δ.trip rsums b) := by
  simp [LState.trip, RState.trip, toLState, written_eq h, pwritten_eq h, toEntry, toPEntry]

theorem tripX_eq (h : SumsAgree sums rsums asums) (I : Interp) (Γ : AState) (Δ : RState)
    (b : VProg) (off : IdxExpr) (W : Cursors) (ex : List RExport) (lo : IdxExpr) (v : String) :
    (toLState I Γ Δ).tripX sums b off W (famTrip (ex.map (toExport I)) lo v) =
      toLState I ⟨Γ.cur.shift off W, Γ.blk⟩ (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) := by
  simp only [LState.tripX, RState.tripX, trip_eq h, famTrip_map]
  simp [toLState]

theorem afterLoop_eq (h : SumsAgree sums rsums asums) (I : Interp) (Γ : AState) (Δ : RState)
    (b : VProg) (n : IdxExpr) (W : Cursors) (blk next : Nat) :
    (toLState I Γ Δ).afterLoop sums b n W blk =
      toLState I ⟨Γ.cur.shift n W, blk⟩ (Δ.afterLoop rsums b next) := by
  simp [LState.afterLoop, RState.afterLoop, RState.trip, toLState, written_eq h, pwritten_eq h,
    toEntry, toPEntry]

theorem afterLoopX_eq (h : SumsAgree sums rsums asums) (I : Interp) (Γ : AState) (Δ : RState)
    (b : VProg) (n : IdxExpr) (W : Cursors) (blk next : Nat) (ex : List RExport) (lo hi : IdxExpr) :
    (toLState I Γ Δ).afterLoopX sums b n W blk ((ex.map (toExport I)).map (·.entry lo hi)) =
      toLState I ⟨Γ.cur.shift n W, blk⟩
        (Δ.afterLoopX rsums b next (ex.map (·.entry lo hi))) := by
  simp only [LState.afterLoopX, RState.afterLoopX, afterLoop_eq h I Γ Δ b n W blk next,
    entries_map]
  simp [toLState]

theorem afterLoopX_eqX (h : SumsAgree sums rsums asums) (I : Interp) (Γ : AState) (Δ : RState)
    (b : VProg) (n : IdxExpr) (W : Cursors) (blk next : Nat) (X : List DEntry) :
    (toLState I Γ Δ).afterLoopX sums b n W blk (X.map (toEntry I)) =
      toLState I ⟨Γ.cur.shift n W, blk⟩ (Δ.afterLoopX rsums b next X) := by
  simp only [LState.afterLoopX, RState.afterLoopX, afterLoop_eq h I Γ Δ b n W blk next]
  simp [toLState]

theorem toEntry_last (I : Interp) (x : String) (a : IdxExpr) (e : DEntry) :
    toEntry I (e.last x a) = (toEntry I e).last x a := by
  cases e with
  | bound s d => rfl
  | barrier s => rfl
  | family s y lo hi d =>
      cases hc : (y == x || (a.freeVars []).contains y) with
      | true => simp only [DEntry.last, Entry.last, hc, ↓reduceIte, toEntry]
      | false =>
          simp only [DEntry.last, Entry.last, hc, Bool.false_eq_true, ↓reduceIte, toEntry, bandOf,
            bandSubst]

theorem lastIf_map (I : Interp) (last : Bool) (x : String) (a : IdxExpr) (Γs Γt : AState)
    (Δs Δt : RState) :
    (Resolve.rlastIf last x a Δs Δt).map (toEntry I) =
      lastIf last x a (toLState I Γs Δs) (toLState I Γt Δt) := by
  cases last
  · rfl
  · show ((Resolve.rtripAdds Δs Δt).map (DEntry.last x a)).map (toEntry I) =
      (tripAdds (toLState I Γs Δs) (toLState I Γt Δt)).map (Entry.last x a)
    simp only [Resolve.rtripAdds, tripAdds, toLState, List.length_map, List.map_map]
    rw [← List.map_take, List.map_map]
    exact List.map_congr_left (fun e _ ↦ toEntry_last I x a e)

/-- A callee binding through a call site whose interpretation is the call's cursors and the
callee's own interpretation. -/
theorem inst_map (I J : Interp) (k : Nat) (σ : List (String × IdxExpr)) (cr lab : IdxExpr)
    (hsite : I.call k = ⟨cr, lab, bandOf J, blockOf J⟩) (e : DEntry)
    (hcap : ∀ (s : CSite) (x : String) (lo hi : IdxExpr) (d : Def),
      e = .family s x lo hi d → x ∉ cr.freeVars []) :
    toEntry I (e.inst k σ) = (toEntry J e).inst σ cr := by
  cases e with
  | bound s d => simp [DEntry.inst, Entry.inst, toEntry, bandOf, hsite]
  | barrier s => rfl
  | family s x lo hi d =>
      have hx : (cr.freeVars []).contains x = false := by
        simpa using hcap s x lo hi d rfl
      simp only [DEntry.inst, Entry.inst, toEntry]
      by_cases hσ : σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) = true
      · rw [if_pos hσ, if_pos (by rw [hσ]; rfl)]
      · have hσ' : σ.any (fun p ↦ p.1 == x || (p.2.freeVars []).contains x) = false := by
          simpa using hσ
        rw [if_neg hσ, if_neg (by rw [hσ', hx]; decide)]
        simp only [bandOf, hsite]

theorem pinst_map (I J : Interp) (k : Nat) (σ : List (String × IdxExpr)) (cr lab : IdxExpr)
    (hsite : I.call k = ⟨cr, lab, bandOf J, blockOf J⟩) (e : DPEntry) :
    toPEntry I (e.inst k σ) = (toPEntry J e).inst σ lab := by
  cases e with
  | bound s p => simp [DPEntry.inst, PEntry.inst, toPEntry, blockOf, hsite]
  | barrier s => rfl
  | mask s => rfl

theorem afterCall_eq (I : Interp) (Γ : AState) (Δ : RState) (rs : RSum) (as : ASum)
    (hag : SumAgree rs as) (args : List IdxExpr) (δ : IdxExpr)
    (hsite : I.call Δ.next = ⟨Γ.cur.records, Γ.cur.logical, bandOf as.interp, blockOf as.interp⟩)
    (hcap : ∀ x ∈ as.famBinders, x ∉ Γ.cur.records.freeVars []) :
    (toLState I Γ Δ).afterCall (combine rs as) args δ =
      toLState I ⟨Γ.cur.plus (as.finish.inst (callSubst as.params args δ)), Γ.blk⟩
        (Δ.afterCall rs args δ) := by
  have hrecs : ∀ e ∈ rs.recs, toEntry I (e.inst Δ.next (callSubst rs.params args δ)) =
      (toEntry as.interp e).inst (callSubst rs.params args δ) Γ.cur.records := fun e he ↦
    inst_map I as.interp Δ.next _ _ _ hsite e (fun s x lo hi d hd ↦
      hcap x (hag.fams e he s x lo hi d hd))
  have hports : ∀ e ∈ rs.ports, toPEntry I (e.inst Δ.next (callSubst rs.params args δ)) =
      (toPEntry as.interp e).inst (callSubst rs.params args δ) Γ.cur.logical := fun e _ ↦
    pinst_map I as.interp Δ.next _ _ _ hsite e
  simp only [LState.afterCall, RState.afterCall, toLState, combine, hag.params, List.map_append,
    List.map_map, Function.comp_def]
  congr 1
  · congr 1
    exact List.map_congr_left (fun e he ↦ (hrecs e he).symm)
  · congr 1
    exact List.map_congr_left (fun e he ↦ (hports e he).symm)

theorem afterSelfCall_eq (I : Interp) (Γ : AState) (Δ : RState) (rs : RSum) (as : ASum)
    (rr : RRec) (ri : RecInfo) (hpbar : rr.pbar = ri.pbar) (hparams : as.params = rs.params)
    (args : List IdxExpr) (δ : IdxExpr) :
    (toLState I Γ Δ).afterSelfCall (combine rs as) ri args δ =
      toLState I ⟨Γ.cur.plus (ri.reservation (callSubst as.params args δ)), Γ.blk⟩
        (Δ.afterSelfCall rr) := by
  simp [LState.afterSelfCall, RState.afterSelfCall, toLState, combine, hpbar, hparams,
    toEntry, toPEntry]

theorem afterPrep_eq (I : Interp) (Γ : AState) (Δ : RState) (sp : FormalRV.QParamPPM.MagicSpecies)
    (slot : IdxExpr) (hprep : I.prep Δ.next = Γ.cur.logical) :
    (toLState I Γ Δ).afterPrep sp slot =
      toLState I ⟨{ Γ.cur with logical := .add Γ.cur.logical (.lit (FormalRV.Compile.PreparationExecution.arity sp)) }, Γ.blk⟩
        (Δ.afterPrep sp slot) := by
  simp [LState.afterPrep, RState.afterPrep, toLState, List.map_map, Function.comp_def, toPEntry,
    blockOf, hprep]

/-! ## §5. Exports -/

/-- `exportOK`'s last-trip check reads a binding's kind and slot only. -/
theorem lastTrip_map (I : Interp) (e : RExport) (v : String) (en : DEntry) :
    ((toEntry I en).slot.reg != e.site.reg || match toEntry I en with
      | .bound s _ => decide (FormalRV.Symbolic.norm s.idx =
          FormalRV.Symbolic.norm (e.site.idx.subst [(e.x, .var v)]))
      | _ => false) =
    (en.slot.reg != e.site.reg || match en with
      | .bound s _ => decide (FormalRV.Symbolic.norm s.idx =
          FormalRV.Symbolic.norm (e.site.idx.subst [(e.x, .var v)]))
      | _ => false) := by
  cases en <;> rfl

theorem exportOK_of (h : SumsAgree sums rsums asums) (I : Interp) (b : VProg) (v : String)
    (Γs Γt : AState) (Δs Δt : RState) (e : RExport)
    (hR : Resolve.exportOK rsums b v Δs Δt e = true) (hA : exportBandOK I v e = true) :
    Layout.exportOK sums b v (toLState I Γs Δs) (toLState I Γt Δt) (toExport I e) = true := by
  simp only [Resolve.exportOK, Bool.and_eq_true] at hR
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hR
  cases hd : dlookup [] ⟨e.site.idx.subst [(e.x, .var v)], e.site.reg⟩ Δt.recs with
  | none => simp [hd] at h5
  | some d =>
    simp only [hd, decide_eq_true_eq] at h5
    have hA' := hA
    simp only [exportBandOK, h5, Bool.and_eq_true, decide_eq_true_eq] at hA'
    obtain ⟨⟨⟨⟨⟨_, _⟩, hlo⟩, hhi⟩, hnlo⟩, hnhi⟩ := hA'
    have hlook : lookup [] ⟨e.site.idx.subst [(e.x, .var v)], e.site.reg⟩ (Δt.recs.map (toEntry I)) =
        some (bandOf I d) := by
      rw [lookup_map, hd]; rfl
    have htake : ((Δt.recs.map (toEntry I)).take
        ((Δt.recs.map (toEntry I)).length - (Δs.recs.map (toEntry I)).length)).all (fun en ↦
          en.slot.reg != e.site.reg || match en with
            | .bound s _ => decide (FormalRV.Symbolic.norm s.idx =
                FormalRV.Symbolic.norm (e.site.idx.subst [(e.x, .var v)]))
            | _ => false) = true := by
      rw [List.length_map, List.length_map, ← List.map_take, List.all_map]
      rw [← h6]
      congr 1
      funext en
      exact lastTrip_map I e v en
    simp only [Layout.exportOK, toExport, toLState, Bool.and_eq_true, h5, hlook,
      written_eq h, h1, h2, h3, h4, hlo, hhi, hnlo, hnhi, decide_true, and_self, true_and]
    exact ⟨htake, h7⟩

/-! ## §6. The theorem -/

/-- **Resolution and allocation make a `Lays` derivation.**  For agreeing summaries and one
interpretation of the unit's labels, a resolution of `v` to `r` and an allocation of `r` to `q`
lay `v` out as `q`, from and to the merged states. -/
theorem lays_of_resolves {fam : String} {π : Protocol} {nchecks : Nat}
    (hS : SumsAgree sums rsums asums) (I : Interp) {C : IdxExpr} {F : List Fact}
    {Δ Δ' : RState} {v : VProg} {r : RProg}
    (hR : Resolve.Resolves fam rsums C F Δ v r Δ') :
    ∀ {Γ Γ' : AState} {q : Prog}, Allocate.Allocates fam π nchecks asums I Γ r q Γ' →
      Lays fam π nchecks sums C F (toLState I Γ Δ) v q (toLState I Γ' Δ') := by
  induction hR with
  | skip =>
      intro Γ Γ' q hA
      cases hA
      exact .skip
  | seq _ _ iha ihb =>
      intro Γ Γ' q hA
      cases hA with
      | seq ha hb => exact .seq (iha ha) (ihb hb)
  | @measure F Δ ops dst rops hops hfree hdst =>
      intro Γ Γ' q hA
      cases hA with
      | measure width reserve hwidth hreserve hleaf =>
        have htarget : portTarget fam (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        by_cases hm : dst.reg ∈ Δ.mirror
        · simp only [hm, decide_true, if_true]
          have h := Lays.measureStore (fam := fam) (nchecks := nchecks) (sums := sums) (C := C)
            (F := F) (Γ := toLState I Γ Δ) width reserve htarget hfree hdst hwidth hreserve hm
          convert h using 1
          simp [toLState, toEntry, bandOf, hleaf]
        · simp only [hm, decide_false, Bool.false_eq_true, if_false]
          have h := Lays.measure (fam := fam) (nchecks := nchecks) (sums := sums) (C := C)
            (F := F) (Γ := toLState I Γ Δ) width reserve htarget hfree hdst hwidth hreserve hm
          convert h using 1
          simp [toLState, toEntry, bandOf, hleaf]
  | @readout F Δ e kind dst p hops hfree hdst =>
      intro Γ Γ' q hA
      cases hA with
      | readout hw hw0 hleaf =>
        have htarget : portTarget fam (Δ.ports.map (toPEntry I)) [.port e kind] =
            some [toFactor I (.port p kind)] := by
          rw [portTarget_map, hops]; rfl
        by_cases hm : dst.reg ∈ Δ.mirror
        · simp only [hm, decide_true, if_true]
          have h := Lays.readoutStore (fam := fam) (π := π) (nchecks := nchecks) (sums := sums)
            (C := C) (F := F) (Γ := toLState I Γ Δ) htarget hfree hdst hw hw0 hm
          convert h using 1
          simp [toLState, toEntry, toPEntry, bandOf, hleaf, LState.afterReadout]
        · simp only [hm, decide_false, Bool.false_eq_true, if_false]
          have h := Lays.readout (fam := fam) (π := π) (nchecks := nchecks) (sums := sums)
            (C := C) (F := F) (Γ := toLState I Γ Δ) htarget hfree hdst hw hw0 hm
          convert h using 1
          simp [toLState, toEntry, toPEntry, bandOf, hleaf, LState.afterReadout]
  | @fused F Δ g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ hc ht hfree hrec hdist hports hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | fused width₁ reserve₁ width₂ reserve₂ hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 =>
        have h := Lays.fused (fam := fam) (π := π) (nchecks := nchecks) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) width₁ reserve₁ width₂ reserve₂ hc ht hfree hrec hdist
          hports hkind hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 hmir
        convert h using 1
  | @fusedH F Δ c t h₁ p h₂ hc ht hfree hpfree hrec hdist hports hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | fused width₁ reserve₁ width₂ reserve₂ hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 =>
        have h := Lays.fusedH (fam := fam) (π := π) (nchecks := nchecks) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) width₁ reserve₁ width₂ reserve₂ hc ht hfree hpfree hrec
          hdist hports hkind hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 hmir
        convert h using 1
  | @fusedPair F Δ c t u p a₃ r₆ r₇ hc ht hu hfree hpfree hrec hdist hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | fused width₁ reserve₁ width₂ reserve₂ hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 =>
        have h := Lays.fusedPair (fam := fam) (π := π) (nchecks := nchecks) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) width₁ reserve₁ width₂ reserve₂ hc ht hu hfree hpfree hrec
          hdist hkind hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 hmir
        convert h using 1
  | @hadamard F Δ qf xFirst h' hq hfree hpfree hrec hdist hports hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | had width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ hwidth₁ hwidth₂ hwidth₃ hreserve₁
          hreserve₂ hreserve₃ hw hw0 =>
        have h := Lays.hadamard (fam := fam) (π := π) (nchecks := nchecks) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) (xFirst := xFirst) width₁ reserve₁ width₂ reserve₂
          width₃ reserve₃ hq hfree hpfree hrec hdist hports hkind hwidth₁ hwidth₂ hwidth₃
          hreserve₁ hreserve₂ hreserve₃ hw hw0 hmir
        convert h using 1
  | @ccz F Δ a b c us ns ha hb hc hfree hpfree hrec hdist hkind hlen hmir =>
      intro Γ Γ' q hA
      cases hA with
      | ccz wd hwidth hreserve hwx hwz hwx0 hwz0 =>
        have h := Lays.ccz (fam := fam) (π := π) (nchecks := nchecks) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwidth
          hreserve hwx hwz hwx0 hwz0 hmir
        convert h using 1
        simp [toLState, LState.afterCcz, List.map_map, toEntry, toPEntry]
  | @frame F Δ ops rops hops hfree =>
      intro Γ Γ' q hA
      cases hA with
      | frame =>
        have htarget : portTarget fam (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        exact Lays.frame htarget hfree
  | @condFrame F Δ s ops rops d hops hfree hs hread =>
      intro Γ Γ' q hA
      cases hA with
      | condFrame =>
        have htarget : portTarget fam (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        have hlook : lookup F s (Δ.recs.map (toEntry I)) = some (bandOf I d) := by
          rw [lookup_map, hread]; rfl
        exact Lays.condFrame htarget hfree hs hlook
  | @condFrameSrc F Δ s ops rops hops hfree hs hmir =>
      intro Γ Γ' q hA
      cases hA with
      | condFrame =>
        have htarget : portTarget fam (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        exact Lays.condFrameSrc htarget hfree hs hmir
  | @toffoli F Δ Δ₁ a b t pre x₁ us ns x₂ post rv rd ha hb ht hfree hpfree hrec hdist hkind hlen
      hmir _ ih =>
      intro Γ Γ' q hA
      have h := Lays.toffoli (fam := fam) (π := π) (nchecks := nchecks) (sums := sums) (C := C)
        (F := F) (Γ := toLState I Γ Δ) ha hb ht hfree hpfree hrec hdist hkind hlen hmir (ih hA)
      convert h using 1
      simp [toLState, List.map_map, toEntry, toPEntry]
  | @guard F Δ Δ₁ s b rb d hs hread _ ih =>
      intro Γ Γ' q hA
      cases hA with
      | guard hbody =>
        have hlook : lookup F s (Δ.recs.map (toEntry I)) = some (bandOf I d) := by
          rw [lookup_map, hread]; rfl
        have h := Lays.guard (fam := fam) (π := π) (nchecks := nchecks) hs hlook (ih hbody)
        convert h using 1
        simp [toLState, written_eq hS, pmasks_eq hS I, barrier_comp]
  | @guardSrc F Δ Δ₁ s b rb hs hmir _ ih =>
      intro Γ Γ' q hA
      cases hA with
      | guard hbody =>
        have h := Lays.guardSrc (fam := fam) (π := π) (nchecks := nchecks) hs hmir (ih hbody)
        convert h using 1
        simp [toLState, written_eq hS, pmasks_eq hS I, barrier_comp]
  | @ite F Δ Δ₁ Δ₂ p a b ra rb g gv ev hg hgfree hgv hev hgvF hevF hgvC hevC _ _ iha ihb =>
      intro Γ Γ' q hA
      cases hA with
      | ite hgvΓ hevΓ ha hb hgv₁ hev₂ =>
        rename_i Γ₁ qa qb
        have hA' := iha ha
        have hB' := ihb hb
        have hmid : toLState I Γ₁ { Δ with next := Δ₁.next } =
            ⟨Γ₁.cur, (toLState I Γ Δ).recs, (toLState I Γ Δ).ports, Γ₁.blk, (toLState I Γ Δ).mirror⟩ := by
          simp [toLState]
        rw [hmid] at hB'
        have hgvΓ' : gv ∉ (toLState I Γ Δ).freeVars := by rw [freeVars_toLState]; exact hgvΓ
        have hevΓ' : ev ∉ (⟨Γ₁.cur, (toLState I Γ Δ).recs, (toLState I Γ Δ).ports, Γ₁.blk,
            (toLState I Γ Δ).mirror⟩ : LState).freeVars := by
          simpa [LState.freeVars, toLState, liveFV] using hevΓ
        have h := Lays.ite (fam := fam) (π := π) (nchecks := nchecks) g gv ev hg hgfree hgv hev
          hgvΓ' hevΓ' hgvF hevF hgvC hevC hA' hB' hgv₁ hev₂
        convert h using 1
        simp [toLState, written_eq hS, pmasks_eq hS I, barrier_comp]
  | @iteTrue F Δ Δ₁ p a b ra hp _ ih =>
      intro Γ Γ' q hA
      cases hA with
      | iteLit ha => exact Lays.iteTrue hp (ih ha)
  | @iteFalse F Δ Δ₁ p a b rb hp _ ih =>
      intro Γ Γ' q hA
      cases hA with
      | iteLit hb => exact Lays.iteFalse hp (ih hb)
  | @forRange F Δ Δb v lo hi b rb ex hvd hlo hhi hvlo hvhi hvF hvC _ hex hexn last hlast ih =>
      intro Γ Γ' q hA
      cases hA with
      | forRange W hvΓ hvW hbody hexb hpitch =>
        rename_i Γb qb
        have hB : Lays fam π nchecks sums C (.range v lo hi :: F)
            ((toLState I Γ Δ).tripX sums b (.sub (.var v) lo) W (famTrip (ex.map (toExport I)) lo v))
            b qb (toLState I Γb Δb) := by
          rw [tripX_eq hS]; exact ih hbody
        have hvΓ' : v ∉ (toLState I Γ Δ).freeVars := by rw [freeVars_toLState]; exact hvΓ
        have hex' : ∀ e ∈ ex.map (toExport I),
            exportOK sums b v ((toLState I Γ Δ).tripX sums b (.sub (.var v) lo) W
              (famTrip (ex.map (toExport I)) lo v)) (toLState I Γb Δb) e = true := by
          intro e he
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
          rw [tripX_eq hS]
          exact exportOK_of hS I b v ⟨Γ.cur.shift (.sub (.var v) lo) W, Γ.blk⟩ Γb
            (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) Δb e0 (hex e0 he0) (hexb e0 he0)
        have hexn' : ((ex.map (toExport I)).map (·.site.reg)).Nodup := by
          simpa [List.map_map, Function.comp_def, toExport] using hexn
        have h := Lays.forRange (fam := fam) (π := π) (nchecks := nchecks) W (ex.map (toExport I))
          hvd hlo hhi hvΓ' hvlo hvhi hvW hvF hvC hB hex' hexn' hpitch last hlast
        have hL : lastIf last v (.sub hi (.lit 1)) ((toLState I Γ Δ).tripX sums b (.sub (.var v) lo) W
            ((ex.map (toExport I)).map (·.entry lo (.var v)))) (toLState I Γb Δb) =
            (Resolve.rlastIf last v (.sub hi (.lit 1)) (Δ.tripX rsums b (Resolve.rfamTrip ex lo v))
              Δb).map (toEntry I) := by
          rw [show (toLState I Γ Δ).tripX sums b (.sub (.var v) lo) W
              ((ex.map (toExport I)).map (·.entry lo (.var v))) = _ from
            tripX_eq hS I Γ Δ b (.sub (.var v) lo) W ex lo v]
          exact (lastIf_map I last v _ _ Γb _ Δb).symm
        rw [hL, entries_map, ← List.map_append,
          afterLoopX_eqX hS I Γ Δ b (.sub hi lo) W (toLState I Γb Δb).blk Δb.next] at h
        exact h
  | @forDown F Δ Δb v kv hi b rb hvd hk hhi hkhi hvhi hvk hvF hkF hvC hkC _ last hlast ih =>
      intro Γ Γ' q hA
      cases hA with
      | forDown W hvΓ hkΓ hvW hkW hbody hpitch =>
        rename_i Γb qb
        have hB : Lays fam π nchecks sums C (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
            ((toLState I Γ Δ).trip sums b (.var kv) W) b qb (toLState I Γb Δb) := by
          rw [trip_eq hS]; exact ih hbody
        have hvΓ' : v ∉ (toLState I Γ Δ).freeVars := by rw [freeVars_toLState]; exact hvΓ
        have hkΓ' : kv ∉ (toLState I Γ Δ).freeVars := by rw [freeVars_toLState]; exact hkΓ
        have h := Lays.forDown (fam := fam) (π := π) (nchecks := nchecks) W hvd hk hhi hkhi hvhi
          hvk hvΓ' hkΓ' hvW hkW hvF hkF hvC hkC hB hpitch last hlast
        have hL : (lastIf last v (.lit 0) ((toLState I Γ Δ).trip sums b (.var kv) W)
            (toLState I Γb Δb)).map (Entry.last kv (.sub hi (.lit 1))) =
            ((Resolve.rlastIf last v (.lit 0) (Δ.trip rsums b) Δb).map
              (DEntry.last kv (.sub hi (.lit 1)))).map (toEntry I) := by
          rw [trip_eq hS, ← lastIf_map I last v (.lit 0) _ Γb _ Δb, List.map_map, List.map_map]
          exact List.map_congr_left (fun e _ ↦ (toEntry_last I kv _ e).symm)
        rw [hL, afterLoopX_eqX hS I Γ Δ b hi W (toLState I Γb Δb).blk Δb.next] at h
        exact h
  | @rotate F Δ ng ops exp magic al ah cl ch rops hops hfree hexp =>
      intro Γ Γ' q hA
      cases hA with
      | rotate =>
        have htarget : portTarget fam (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        exact Lays.rotate htarget hfree hexp
  | @prepare F Δ sp slot hslot =>
      intro Γ Γ' q hA
      cases hA with
      | prepare hprep =>
        have h := Lays.prepare (fam := fam) (π := π) (nchecks := nchecks) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) (sp := sp) hslot
        rw [afterPrep_eq I Γ Δ sp slot hprep] at h
        exact h
  | @call F Δ g args δ sg hfind hlen hargs hδ hrank hmir =>
      intro Γ Γ' q hA
      cases hA with
      | call hfindA hsite hcap =>
        rename_i as
        rcases hS g with ⟨_, hr, _⟩ | ⟨rs, as', hr, ha, hag, hs⟩
        · rw [hfind] at hr; exact absurd hr (by simp)
        · rw [hfind] at hr; cases hr
          rw [hfindA] at ha; cases ha
          have h := Lays.call (fam := fam) (π := π) (nchecks := nchecks) (C := C) (F := F)
            (Γ := toLState I Γ Δ) (args := args) (δ := δ) hs hlen hargs hδ hrank hmir
          rw [afterCall_eq I Γ Δ sg as hag args δ hsite hcap] at h
          exact h
  | @selfCall F Δ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos hmir =>
      intro Γ Γ' q hA
      cases hA with
      | selfCall hfindA hrecA =>
        rename_i as riA
        rcases hS g with ⟨_, hr, _⟩ | ⟨rs, as', hr, ha, hag, hs⟩
        · rw [hfind] at hr; exact absurd hr (by simp)
        · rw [hfind] at hr; cases hr
          rw [hfindA] at ha; cases ha
          have hagr := hag.recur
          rw [hrec, hrecA] at hagr
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hagr
          obtain ⟨hrank_eq, _, hpbar⟩ := hagr
          have hpos' : ∀ env : QecSemantics.Env, FactsHold env F → env.eval (.var riA.rank) ≠ 0 := by
            rw [← hrank_eq]; exact hpos
          have h := Lays.selfCall (fam := fam) (π := π) (nchecks := nchecks) (C := C) (F := F)
            (Γ := toLState I Γ Δ) (args := args) (δ := δ) (ri := riA) hs
            (by simp [combine, hrecA]) hlen hargs hδ hrank hpos' hmir
          rw [afterSelfCall_eq I Γ Δ sg as ri riA hpbar hag.params args δ] at h
          exact h

end FormalRV.Compile.Passes.Bridge
