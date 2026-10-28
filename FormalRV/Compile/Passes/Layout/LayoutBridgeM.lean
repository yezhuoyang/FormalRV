import FormalRV.Compile.Passes.Layout.LayoutBridge
import FormalRV.Compile.Passes.Allocation.AllocatedM

/-!
# L5 = S6 then S7 over a family table: resolution and allocation make a `Lays` derivation

The multi-family form of `FormalRV/Compile/Passes/Layout/LayoutBridge.lean`: the same lemmas over a family table.

`lays_of_resolves`: a resolution derivation (`Resolves fams`) and an allocation derivation
(`Allocates fams π ck`, one protocol per surgery) of the same program, against one interpretation and
agreeing summaries, are a `LayoutM.Lays fams π ck` derivation.  The merge, the summaries and the
commuting squares are those of the single-family `Bridge`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.Resolve (Def PDef DEntry DPEntry RExport ROperand RRead RLeaf RProg
  Live RSum RRec RState dlookup dplookup rcallSlots rpcallSlots rpmasksBy)
open FormalRV.Compile.Passes.Allocate (Interp bandOf blockOf bandSubst toEntry toPEntry toFactor
  toTarget toSel liveFV ASum AState exportBandOK)
open FormalRV.Compile.Passes.Bridge

/-! ## §2. Lookups commute with interpretation -/

theorem portTarget_map (I : Interp) (fams : List String) (ports : List DPEntry) :
    ∀ (ops : List Operand),
      portTargetM fams (ports.map (toPEntry I)) ops = (rtarget fams ports ops).map (toTarget I)
  | [] => rfl
  | .data f :: ops => by
      simp only [portTargetM, rtarget]
      by_cases h : f.lfam ∈ fams
      · simp only [h, if_true, portTarget_map I fams ports ops]
        cases rtarget fams ports ops <;> simp [toTarget, toFactor]
      · simp [h]
  | .port e kind :: ops => by
      simp only [portTargetM, rtarget, plookup_map I e ports]
      cases dplookup e ports with
      | none => rfl
      | some p =>
          simp only [Option.map_some, portTarget_map I fams ports ops]
          cases rtarget fams ports ops <;> simp [toTarget, toFactor]

/-! ## §3. Barriers and masks under agreeing summaries -/

variable {sums : String → Option GSum} {rsums : String → Option RSum}
  {asums : String → Option ASum}

/-! ## §6. The theorem -/

/-- **Resolution and allocation make a `Lays` derivation.**  For agreeing summaries and one
interpretation of the unit's labels, a resolution of `v` to `r` and an allocation of `r` to `q`
lay `v` out as `q`, from and to the merged states. -/
theorem lays_of_resolves {fams : List String} {ck : String → Nat} {πm : ProtocolM}
    (hS : SumsAgree sums rsums asums) (I : Interp) {C : IdxExpr} {F : List Fact}
    {Δ Δ' : RState} {v : VProg} {r : RProg}
    (hR : Resolves fams rsums C F Δ v r Δ') :
    ∀ {Γ Γ' : AState} {q : Prog}, Allocates fams πm ck asums I Γ r q Γ' →
      Lays fams πm ck sums C F (toLState I Γ Δ) v q (toLState I Γ' Δ') := by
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
        have htarget : portTargetM fams (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        by_cases hm : dst.reg ∈ Δ.mirror
        · simp only [hm, decide_true, if_true]
          have h := Lays.measureStore (fams := fams) (ck := ck) (sums := sums) (C := C)
            (F := F) (Γ := toLState I Γ Δ) width reserve htarget hfree hdst hwidth hreserve hm
          convert h using 1
          simp [toLState, toEntry, bandOf, hleaf]
        · simp only [hm, decide_false, Bool.false_eq_true, if_false]
          have h := Lays.measure (fams := fams) (ck := ck) (sums := sums) (C := C)
            (F := F) (Γ := toLState I Γ Δ) width reserve htarget hfree hdst hwidth hreserve hm
          convert h using 1
          simp [toLState, toEntry, bandOf, hleaf]
  | @readout F Δ e kind dst p hops hfree hdst =>
      intro Γ Γ' q hA
      cases hA with
      | readout hw hw0 hleaf =>
        have htarget : portTargetM fams (Δ.ports.map (toPEntry I)) [.port e kind] =
            some [toFactor I (.port p kind)] := by
          rw [portTarget_map, hops]; rfl
        by_cases hm : dst.reg ∈ Δ.mirror
        · simp only [hm, decide_true, if_true]
          have h := Lays.readoutStore (fams := fams) (π := πm) (ck := ck) (sums := sums)
            (C := C) (F := F) (Γ := toLState I Γ Δ) htarget hfree hdst hw hw0 hm
          convert h using 1
          simp [toLState, toEntry, toPEntry, bandOf, hleaf, LState.afterReadout]
        · simp only [hm, decide_false, Bool.false_eq_true, if_false]
          have h := Lays.readout (fams := fams) (π := πm) (ck := ck) (sums := sums)
            (C := C) (F := F) (Γ := toLState I Γ Δ) htarget hfree hdst hw hw0 hm
          convert h using 1
          simp [toLState, toEntry, toPEntry, bandOf, hleaf, LState.afterReadout]
  | @fused F Δ g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ hc ht hfree hrec hdist hports hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | fused width₁ reserve₁ width₂ reserve₂ hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 =>
        have h := Lays.fused (fams := fams) (π := πm) (ck := ck) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) width₁ reserve₁ width₂ reserve₂ hc ht hfree hrec hdist
          hports hkind hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 hmir
        convert h using 1
  | @fusedH F Δ c t h₁ p h₂ hc ht hfree hpfree hrec hdist hports hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | fused width₁ reserve₁ width₂ reserve₂ hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 =>
        have h := Lays.fusedH (fams := fams) (π := πm) (ck := ck) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) width₁ reserve₁ width₂ reserve₂ hc ht hfree hpfree hrec
          hdist hports hkind hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 hmir
        convert h using 1
  | @fusedPair F Δ c t u p a₃ r₆ r₇ hc ht hu hfree hpfree hrec hdist hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | fused width₁ reserve₁ width₂ reserve₂ hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 =>
        have h := Lays.fusedPair (fams := fams) (π := πm) (ck := ck) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) width₁ reserve₁ width₂ reserve₂ hc ht hu hfree hpfree hrec
          hdist hkind hwidth₁ hwidth₂ hreserve₁ hreserve₂ hw hw0 hmir
        convert h using 1
  | @hadamard F Δ qf xFirst h' hq hfree hpfree hrec hdist hports hkind hmir =>
      intro Γ Γ' q hA
      cases hA with
      | had width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ hwidth₁ hwidth₂ hwidth₃ hreserve₁
          hreserve₂ hreserve₃ hw hw0 =>
        have h := Lays.hadamard (fams := fams) (π := πm) (ck := ck) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) (xFirst := xFirst) width₁ reserve₁ width₂ reserve₂
          width₃ reserve₃ hq hfree hpfree hrec hdist hports hkind hwidth₁ hwidth₂ hwidth₃
          hreserve₁ hreserve₂ hreserve₃ hw hw0 hmir
        convert h using 1
  | @ccz F Δ a b c us ns ha hb hc hfree hpfree hrec hdist hkind hlen hmir =>
      intro Γ Γ' q hA
      cases hA with
      | ccz wd hwidth hreserve hwx hwz hwx0 hwz0 =>
        have h := Lays.ccz (fams := fams) (π := πm) (ck := ck) (sums := sums) (C := C)
          (F := F) (Γ := toLState I Γ Δ) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwidth
          hreserve hwx hwz hwx0 hwz0 hmir
        convert h using 1
        simp [toLState, LState.afterCczM, List.map_map, toEntry, toPEntry]
  | @frame F Δ ops rops hops hfree =>
      intro Γ Γ' q hA
      cases hA with
      | frame =>
        have htarget : portTargetM fams (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        exact Lays.frame htarget hfree
  | @condFrame F Δ s ops rops d hops hfree hs hread =>
      intro Γ Γ' q hA
      cases hA with
      | condFrame =>
        have htarget : portTargetM fams (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        have hlook : lookup F s (Δ.recs.map (toEntry I)) = some (bandOf I d) := by
          rw [lookup_map, hread]; rfl
        exact Lays.condFrame htarget hfree hs hlook
  | @condFrameSrc F Δ s ops rops hops hfree hs hmir =>
      intro Γ Γ' q hA
      cases hA with
      | condFrame =>
        have htarget : portTargetM fams (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        exact Lays.condFrameSrc htarget hfree hs hmir
  | @toffoli F Δ Δ₁ a b t pre x₁ us ns x₂ post rv rd ha hb ht hfree hpfree hrec hdist hkind hlen
      hmir _ ih =>
      intro Γ Γ' q hA
      have h := Lays.toffoli (fams := fams) (π := πm) (ck := ck) (sums := sums) (C := C)
        (F := F) (Γ := toLState I Γ Δ) ha hb ht hfree hpfree hrec hdist hkind hlen hmir (ih hA)
      convert h using 1
      simp [toLState, List.map_map, toEntry, toPEntry]
  | @guard F Δ Δ₁ s b rb d hs hread _ ih =>
      intro Γ Γ' q hA
      cases hA with
      | guard hbody =>
        have hlook : lookup F s (Δ.recs.map (toEntry I)) = some (bandOf I d) := by
          rw [lookup_map, hread]; rfl
        have h := Lays.guard (fams := fams) (π := πm) (ck := ck) hs hlook (ih hbody)
        convert h using 1
        simp [toLState, written_eq hS, pmasks_eq hS I, barrier_comp]
  | @guardSrc F Δ Δ₁ s b rb hs hmir _ ih =>
      intro Γ Γ' q hA
      cases hA with
      | guard hbody =>
        have h := Lays.guardSrc (fams := fams) (π := πm) (ck := ck) hs hmir (ih hbody)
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
        have h := Lays.ite (fams := fams) (π := πm) (ck := ck) g gv ev hg hgfree hgv hev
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
        have hB : Lays fams πm ck sums C (.range v lo hi :: F)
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
        have h := Lays.forRange (fams := fams) (π := πm) (ck := ck) W (ex.map (toExport I))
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
        have hB : Lays fams πm ck sums C (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
            ((toLState I Γ Δ).trip sums b (.var kv) W) b qb (toLState I Γb Δb) := by
          rw [trip_eq hS]; exact ih hbody
        have hvΓ' : v ∉ (toLState I Γ Δ).freeVars := by rw [freeVars_toLState]; exact hvΓ
        have hkΓ' : kv ∉ (toLState I Γ Δ).freeVars := by rw [freeVars_toLState]; exact hkΓ
        have h := Lays.forDown (fams := fams) (π := πm) (ck := ck) W hvd hk hhi hkhi hvhi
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
        have htarget : portTargetM fams (Δ.ports.map (toPEntry I)) ops = some (toTarget I rops) := by
          rw [portTarget_map, hops]; rfl
        exact Lays.rotate htarget hfree hexp
  | @prepare F Δ sp slot hslot =>
      intro Γ Γ' q hA
      cases hA with
      | prepare hprep =>
        have h := Lays.prepare (fams := fams) (π := πm) (ck := ck) (sums := sums) (C := C)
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
          have h := Lays.call (fams := fams) (π := πm) (ck := ck) (C := C) (F := F)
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
          have h := Lays.selfCall (fams := fams) (π := πm) (ck := ck) (C := C) (F := F)
            (Γ := toLState I Γ Δ) (args := args) (δ := δ) (ri := riA) hs
            (by simp [combine, hrecA]) hlen hargs hδ hrank hpos' hmir
          rw [afterSelfCall_eq I Γ Δ sg as ri riA hpbar hag.params args δ] at h
          exact h

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_of_resolves
