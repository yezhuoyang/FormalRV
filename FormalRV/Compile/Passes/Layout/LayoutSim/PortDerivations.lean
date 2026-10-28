import FormalRV.Compile.Passes.Layout.LayoutSim.Derivations

/-!
# L5 simulation: structural facts about derivations, port bindings

Frozen port bindings hold exactly when the bindings do (`pholds_freeze`); weakening for ports
(`lays_addPorts`); every slot a body's new port entries may hide is covered by its preparations
(`PCoveredBy`, `pmasks_pcovered`, `pbar_pcovers`) and masked by its `pmasks` at every parameter
point (`lays_pmasks`); no rule changes the registers kept in the source record register
(`lays_mirror`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords rvDatabase)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {fam : String}
variable {width : Nat}
variable {lw : Nat}
variable {π : Protocol} {nchecks : Nat} {sums : String → Option GSum} {C : IdxExpr} {F : List Fact}

/-! ### Appending inert port bindings -/

/-- A port binding frozen in the environment of its frame: a binding becomes its evaluated slot
and absolute block, a mask the literal barrier over its evaluated slot; a barrier names no
variable and is kept. -/
def PEntry.freeze (env : Env) : PEntry → PEntry
  | .bound s p => .frozen (env.eval s) (env.frame.logical + env.eval p)
  | .mask s => .barrier (.lit (env.eval s))
  | e => e

theorem pfreeze_freeVars (env : Env) :
    ∀ ports : List PEntry, (ports.map (PEntry.freeze env)).flatMap PEntry.freeVars = []
  | [] => rfl
  | .bound _ _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest
  | .barrier _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest
  | .frozen _ _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest
  | .mask _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest

/-- **Frozen port bindings hold exactly when the bindings do**, in any environment. -/
theorem pholds_freeze (env env₁ : Env) (dc k : Nat) (ω : Wiring lw lw) :
    ∀ (ports : List PEntry) (H : Nat → Prop),
      PHolds env₁ dc k ω H (ports.map (PEntry.freeze env)) ↔ PHolds env dc k ω H ports
  | [], _ => Iff.rfl
  | .bound _ _ :: rest, _ => and_congr Iff.rfl (pholds_freeze env env₁ dc k ω rest _)
  | .barrier _ :: rest, _ => and_congr Iff.rfl (pholds_freeze env env₁ dc k ω rest _)
  | .frozen _ _ :: rest, _ => and_congr Iff.rfl (pholds_freeze env env₁ dc k ω rest _)
  | .mask s :: rest, H => by
      constructor
      · rintro ⟨_, h2⟩
        refine ⟨trivial, (pholds_freeze env env₁ dc k ω rest _).mp
          (pholds_weaken env₁ dc k ω _ _ _ (fun i hi ↦ ?_) h2)⟩
        rcases hi with hH | hh
        · exact Or.inl hH
        · exact Or.inr (hh _ rfl)
      · rintro ⟨_, h2⟩
        refine ⟨trivial, pholds_weaken env₁ dc k ω _ _ _ (fun i hi ↦ ?_)
          ((pholds_freeze env env₁ dc k ω rest _).mpr h2)⟩
        rcases hi with hH | hh
        · exact Or.inl hH
        · exact Or.inr (fun n hn ↦ by cases hn; exact hh)

/-- The state with port entries `X` appended below every binding. -/
def LState.addPorts (X : List PEntry) (Γ : LState) : LState := { Γ with ports := Γ.ports ++ X }

theorem LState.freeVars_addPorts {X : List PEntry} (hX : X.flatMap PEntry.freeVars = [])
    (Γ : LState) : (Γ.addPorts X).freeVars = Γ.freeVars := by
  simp [LState.addPorts, LState.freeVars, List.flatMap_append, hX]

/-- A port `plookup` resolves is resolved alike below any appended entries. -/
theorem plookup_append (e : IdxExpr) (X : List PEntry) :
    ∀ (R : List PEntry) (p : IdxExpr), plookup e R = some p → plookup e (R ++ X) = some p
  | [], _, h => by cases h
  | .bound s q :: R, p, h => by
      simp only [plookup, List.cons_append] at h ⊢
      split at h
      · rename_i h1; rw [if_pos h1]; exact h
      · rename_i h1
        rw [if_neg h1]
        split at h
        · rename_i h2; rw [if_pos h2]; exact plookup_append e X R p h
        · cases h
  | .barrier s :: R, p, h => by
      simp only [plookup, List.cons_append] at h ⊢
      split at h
      · rename_i h1; rw [if_pos h1]; exact plookup_append e X R p h
      · cases h
  | .frozen _ _ :: R, p, h => by simp [plookup] at h
  | .mask s :: R, p, h => by
      simp only [plookup, List.cons_append] at h ⊢
      split at h
      · rename_i h1; rw [if_pos h1]; exact plookup_append e X R p h
      · cases h

theorem portTarget_append (fam : String) (X : List PEntry) (R : List PEntry) :
    ∀ (ops : List Operand) (t : LTarget), portTarget fam R ops = some t →
      portTarget fam (R ++ X) ops = some t
  | [], _, h => h
  | .data f :: ops, t, h => by
      simp only [portTarget] at h ⊢
      split at h
      · rename_i hf
        rw [if_pos hf]
        obtain ⟨t2, ht2, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [portTarget_append fam X R ops t2 ht2]
        rfl
      · cases h
  | .port e kind :: ops, t, h => by
      simp only [portTarget] at h ⊢
      split at h
      · rename_i patch hp
        obtain ⟨t2, ht2, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [plookup_append e X R patch hp]
        simp only [portTarget_append fam X R ops t2 ht2, Option.map_some]
      · cases h

theorem lastIf_addPorts (X : List PEntry) (last : Bool) (x : String) (a : IdxExpr)
    (start stop : LState) :
    lastIf last x a (start.addPorts X) (stop.addPorts X) = lastIf last x a start stop := rfl

theorem trip_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors) :
    (Γ.addPorts X).trip sums b off W = (Γ.trip sums b off W).addPorts X := by
  simp [LState.addPorts, LState.trip, List.append_assoc]

theorem tripX_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors)
    (Xf : List Entry) :
    (Γ.addPorts X).tripX sums b off W Xf = (Γ.tripX sums b off W Xf).addPorts X := by
  simp [LState.addPorts, LState.tripX, LState.trip, List.append_assoc]

theorem afterLoop_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (n : IdxExpr) (W : Cursors)
    (blk : Nat) :
    (Γ.addPorts X).afterLoop sums b n W blk = (Γ.afterLoop sums b n W blk).addPorts X := by
  simp [LState.addPorts, LState.afterLoop, List.append_assoc]

theorem afterLoopX_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (n : IdxExpr)
    (W : Cursors) (blk : Nat) (Xf : List Entry) :
    (Γ.addPorts X).afterLoopX sums b n W blk Xf = (Γ.afterLoopX sums b n W blk Xf).addPorts X := by
  simp [LState.addPorts, LState.afterLoopX, LState.afterLoop, List.append_assoc]

theorem afterCall_addPorts (X : List PEntry) (Γ : LState) (sg : GSum) (args : List IdxExpr)
    (δ : IdxExpr) : (Γ.addPorts X).afterCall sg args δ = (Γ.afterCall sg args δ).addPorts X := by
  simp [LState.addPorts, LState.afterCall, List.append_assoc]

theorem afterSelfCall_addPorts (X : List PEntry) (Γ : LState) (sg : GSum) (ri : RecInfo)
    (args : List IdxExpr) (δ : IdxExpr) :
    (Γ.addPorts X).afterSelfCall sg ri args δ = (Γ.afterSelfCall sg ri args δ).addPorts X := by
  simp [LState.addPorts, LState.afterSelfCall, List.append_assoc]

/-- **Weakening for ports**: port entries appended below every entry, naming nothing, change no
derivation: every rule prepends, and every port a derivation resolves is resolved above them. -/
theorem lays_addPorts {X : List PEntry} (hX : X.flatMap PEntry.freeVars = []) {F : List Fact}
    {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    Lays fam π nchecks sums C F (Γ.addPorts X) v q (Γ'.addPorts X) := by
  have hfv := LState.freeVars_addPorts hX
  induction h with
  | skip => exact .skip
  | seq _ _ iha ihb => exact .seq iha ihb
  | measure width reserve ht hfree hdst hwidth hreserve hmir =>
      exact (Lays.measure width reserve (portTarget_append _ X _ _ _ ht) hfree hdst hwidth
        hreserve (by exact hmir)).out_eq (by simp [LState.addPorts])
  | measureStore width reserve ht hfree hdst hwidth hreserve hmir =>
      exact (Lays.measureStore width reserve (portTarget_append _ X _ _ _ ht) hfree hdst hwidth
        hreserve (by exact hmir)).out_eq (by simp [LState.addPorts])
  | readout ht hfree hdst hw hw0 hmir =>
      exact (Lays.readout (portTarget_append _ X _ _ _ ht) hfree hdst hw hw0
        (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterReadout])
  | readoutStore ht hfree hdst hw hw0 hmir =>
      exact (Lays.readoutStore (portTarget_append _ X _ _ _ ht) hfree hdst hw hw0
        (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterReadout])
  | @fused F Γ g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind
      hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fused (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂
        hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterFused])
  | @fusedH F Γ c t h₁ p h₂ w w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ hr₁
      hr₂ hw hw0 hmir =>
      exact (Lays.fusedH (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterFused])
  | @hadamard F Γ q xFirst h w w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃
      hr₁ hr₂ hr₃ hw hw0 hmir =>
      exact (Lays.hadamard (Γ := Γ.addPorts X) (xFirst := xFirst) w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree
        hrec hdist hports hkind hw₁ hw₂ hw₃ hr₁ hr₂ hr₃ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addPorts, LState.afterHad])
  | @fusedPair F Γ c t u p a₃ r₆ r₇ w w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂
      hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fusedPair (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterFused])
  | @ccz F Γ a b c us ns wx wz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0
      hwz0 hmir =>
      exact (Lays.ccz (Γ := Γ.addPorts X) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres
        hwx hwz hwx0 hwz0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterCcz])
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir _ ih =>
      exact (Lays.toffoli ha hb ht hfree hpfree hrec hdist hkind hlen (by exact hmir) ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | frame ht hfree => exact .frame (portTarget_append _ X _ _ _ ht) hfree
  | condFrame ht hfree hs hread => exact .condFrame (portTarget_append _ X _ _ _ ht) hfree hs hread
  | condFrameSrc ht hfree hs hmir =>
      exact .condFrameSrc (portTarget_append _ X _ _ _ ht) hfree hs (by exact hmir)
  | @guard F Γ Γ₁ s b q band hs hread _ ih =>
      exact (Lays.guard (Γ := Γ.addPorts X) (Γ₁ := Γ₁.addPorts X) hs hread ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | @guardSrc F Γ Γ₁ s b q hs hmir _ ih =>
      exact (Lays.guardSrc (Γ := Γ.addPorts X) (Γ₁ := Γ₁.addPorts X) hs (by exact hmir) ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | @ite F Γ Γ₁ Γ₂ p a b qa qb g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC _ _ hgv₁
      hev₂ iha ihb =>
      have hev2 : ev ∉ (⟨(Γ₁.addPorts X).cur, (Γ.addPorts X).recs, (Γ.addPorts X).ports,
          (Γ₁.addPorts X).blk, (Γ.addPorts X).mirror⟩ : LState).freeVars := by
        have := hfv ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
        simp only [LState.addPorts] at this ⊢
        rw [this]; exact hevΓ
      exact (Lays.ite g gv ev hg hgfree hgv hev (by rw [hfv]; exact hgvΓ) hev2 hgvF hevF hgvC
        hevC iha ihb hgv₁ hev₂).out_eq (by simp [LState.addPorts, List.append_assoc])
  | iteTrue hp _ ih => exact .iteTrue hp ih
  | iteFalse hp _ ih => exact .iteFalse hp ih
  | @forRange F Γ Γb v lo hi b qb W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn
      hpitch last hlast ih =>
      rw [← tripX_addPorts] at ih
      refine (Lays.forRange W ex hvd hlo hhi (by rw [hfv]; exact hvΓ) hvlo hvhi hvW hvF hvC ih
        (fun e he ↦ ?_) hexn hpitch last hlast).out_eq
        (by rw [tripX_addPorts, lastIf_addPorts]; exact afterLoopX_addPorts X Γ b _ W _ _)
      rw [tripX_addPorts]
      exact hex e he
  | @forDown F Γ Γb v kv hi b qb W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC
      hbody hpitch last hlast ih =>
      rw [← trip_addPorts] at ih
      exact (Lays.forDown W hvd hk hhi hkhi hvhi hvk (by rw [hfv]; exact hvΓ)
        (by rw [hfv]; exact hkΓ) hvW hkW hvF hkF hvC hkC ih hpitch last hlast).out_eq
        (by rw [trip_addPorts, lastIf_addPorts]; exact afterLoopX_addPorts X Γ b _ W _ _)
  | rotate ht hfree hexp =>
      exact (Lays.rotate (portTarget_append _ X _ _ _ ht) hfree hexp).out_eq
        (by simp [LState.addPorts, LState.afterRot])
  | prepare hslot =>
      exact (Lays.prepare hslot).out_eq
        (by simp [LState.addPorts, LState.afterPrep, List.append_assoc])
  | call hfind hlen hargs hδ hrank hmir =>
      exact (Lays.call hfind hlen hargs hδ hrank (by exact hmir)).out_eq (afterCall_addPorts X _ _ _ _)
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact (Lays.selfCall hfind hrec hlen hargs hδ hrank hpos (by exact hmir)).out_eq
        (afterSelfCall_addPorts X _ _ _ _ _)
  | conv _ hc ih => exact Lays.out_eq (.conv ih hc) rfl

/-- Every slot the new port entries `pre` may hide is covered by the preparations `W`. -/
def PCoveredBy (pre : List PEntry) (W : List IdxExpr) : Prop :=
  ∀ e ∈ pre, ∀ i, pcovers e.slot i → PCovered W i

theorem pcoveredBy_barriers (W : List IdxExpr) : PCoveredBy (W.map PEntry.barrier) W := by
  intro e he i hc
  simp only [List.mem_map] at he
  obtain ⟨w, hw, rfl⟩ := he
  exact ⟨w, hw, hc⟩

theorem PCoveredBy.mono {pre : List PEntry} {W W' : List IdxExpr} (h : PCoveredBy pre W)
    (hW : ∀ w ∈ W, w ∈ W') : PCoveredBy pre W' := by
  intro e he i hc
  obtain ⟨w, hw, hcw⟩ := h e he i hc
  exact ⟨w, hW w hw, hcw⟩

theorem PCoveredBy.append {p₁ p₂ : List PEntry} {W : List IdxExpr} (h₁ : PCoveredBy p₁ W)
    (h₂ : PCoveredBy p₂ W) : PCoveredBy (p₁ ++ p₂) W := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem barriers_inert (W : List IdxExpr) : ∀ m ∈ W.map PEntry.barrier, m.Inert := by
  intro m hm
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
  trivial

theorem pmasks_inert (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ v : VProg, ∀ m ∈ pmasksBy pcs v, m.Inert
  | .skip => by simp [pmasksBy]
  | .leaf (.measure _ _) => by simp [pmasksBy]
  | .leaf (.rotate _ _ _ _ _ _ _ _) => by simp [pmasksBy]
  | .leaf (.frame _) => by simp [pmasksBy]
  | .leaf (.condFrame _ _) => by simp [pmasksBy]
  | .leaf (.prepare sp slot) => by
      intro m hm
      simp only [pmasksBy, List.mem_map, List.mem_range] at hm
      obtain ⟨j, _, rfl⟩ := hm
      split <;> trivial
  | .leaf (.readout slot _ _) => by
      intro m hm
      simp only [pmasksBy, List.mem_singleton] at hm
      subst hm
      split <;> trivial
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.fusedH _ _ h₁ p h₂) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.hadamard _ _ h) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.ccz _ _ _ us ns) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .seq a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert pcs a m)
      (pmasks_inert pcs b m)
  | .ite _ a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert pcs a m)
      (pmasks_inert pcs b m)
  | .guard _ b => pmasks_inert pcs b
  | .forRange _ _ _ b => barriers_inert _
  | .forDown _ _ b => barriers_inert _
  | .call _ _ _ => barriers_inert _

/-- What a guard or branch body may prepare is covered by the slots it may prepare. -/
theorem pmasks_pcovered (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ v : VProg, PCoveredBy (pmasksBy pcs v) (pwrittenBy pcs v)
  | .skip => by simp [PCoveredBy, pmasksBy]
  | .leaf (.measure _ _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.rotate _ _ _ _ _ _ _ _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.frame _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.condFrame _ _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.prepare sp slot) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      refine ⟨portSlot slot j, ?_, ?_⟩
      · simp only [pwrittenBy, List.mem_map, List.mem_range]
        exact ⟨j, hj, rfl⟩
      · split at hc <;> exact hc
  | .leaf (.readout slot _ _) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_singleton] at he
      subst he
      refine ⟨slot, by simp [pwrittenBy], ?_⟩
      split at hc <;> exact hc
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.fusedH _ _ h₁ p h₂) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.hadamard _ _ h) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.ccz _ _ _ us ns) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .seq a b => ((pmasks_pcovered pcs a).mono fun w hw ↦ List.mem_append_left _ hw).append
      ((pmasks_pcovered pcs b).mono fun w hw ↦ List.mem_append_right _ hw)
  | .ite _ a b => ((pmasks_pcovered pcs a).mono fun w hw ↦ List.mem_append_left _ hw).append
      ((pmasks_pcovered pcs b).mono fun w hw ↦ List.mem_append_right _ hw)
  | .guard _ b => pmasks_pcovered pcs b
  | .forRange _ _ _ b => pcoveredBy_barriers _
  | .forDown _ _ b => pcoveredBy_barriers _
  | .call _ _ _ => pcoveredBy_barriers _

theorem portSlot_freeVars {slot : IdxExpr} {j : Nat} {x : String}
    (h : x ∈ (portSlot slot j).freeVars []) : x ∈ slot.freeVars [] := by
  unfold portSlot at h
  split at h
  · simp [FormalRV.Symbolic.NExpr.freeVars] at h
  · split at h
    · exact h
    · simpa [FormalRV.Symbolic.NExpr.freeVars] using h

/-- The masks name only source names. -/
theorem pmasks_free (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ v : VProg, ∀ m ∈ pmasksBy pcs v, ∀ x ∈ m.freeVars, reserved x = false
  | .skip => by simp [pmasksBy]
  | .leaf (.measure _ _) => by simp [pmasksBy]
  | .leaf (.rotate _ _ _ _ _ _ _ _) => by simp [pmasksBy]
  | .leaf (.frame _) => by simp [pmasksBy]
  | .leaf (.condFrame _ _) => by simp [pmasksBy]
  | .leaf (.prepare sp slot) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map, List.mem_range] at hm
      obtain ⟨j, _, rfl⟩ := hm
      split at hx
      · rename_i hs
        have := List.all_eq_true.mp hs x (portSlot_freeVars hx)
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.readout slot _ _) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_singleton] at hm
      subst hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.fusedH _ _ h₁ p h₂) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.hadamard _ _ h) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.ccz _ _ _ us ns) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .seq a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_free pcs a m)
      (pmasks_free pcs b m)
  | .ite _ a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_free pcs a m)
      (pmasks_free pcs b m)
  | .guard _ b => pmasks_free pcs b
  | .forRange _ _ _ b => fun m hm x hx ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
      simp [PEntry.freeVars] at hx
  | .forDown _ _ b => fun m hm x hx ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
      simp [PEntry.freeVars] at hx
  | .call _ _ _ => fun m hm x hx ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
      simp [PEntry.freeVars] at hx

/-- Where the recurrence's port barriers pass `pbarOK`, they cover every slot an instantiated
finish entry may hide. -/
theorem pbar_pcovers {pbar : List IdxExpr} {ports : List PEntry} (h : pbarOK pbar ports = true)
    (σ : List (String × IdxExpr)) (lab : IdxExpr) :
    ∀ e ∈ ports, ∀ i, pcovers (e.inst σ lab).slot i → PCovered pbar i := by
  intro e he i hc
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.or_eq_true, List.any_eq_true] at h1
  rcases h1 with ⟨w, hw, hnl⟩ | h2
  · refine ⟨w, hw, fun n hn ↦ ?_⟩
    subst hn
    simp at hnl
  · split at h2
    · rename_i n hs
      refine ⟨.lit n, List.contains_iff_mem.mp h2, ?_⟩
      have hsl : (e.inst σ lab).slot = .lit n := by
        cases e with
        | bound s p => simp only [PEntry.slot] at hs; subst hs; rfl
        | barrier s => simp only [PEntry.slot] at hs; subst hs; rfl
        | frozen s b => simp only [PEntry.slot] at hs; exact hs
        | mask s => simp only [PEntry.slot] at hs; subst hs; rfl
      rw [hsl] at hc
      exact hc
    · cases h2

theorem lays_ports {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    ∃ pre, Γ'.ports = pre ++ Γ.ports ∧ PCoveredBy pre (pwritten sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], ?_⟩
      exact (s2.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])).append
        (s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw]))
  | measure | measureStore => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | readout | readoutStore =>
      refine ⟨[.mask _], rfl, fun m hm i hc ↦ ?_⟩
      simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨_, by simp [pwritten, pwrittenBy, PEntry.slot], hc⟩
  | fused =>
      refine ⟨_, rfl, fun m hm i hc ↦ ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        exact ⟨_, by simp [pwritten, pwrittenBy, PEntry.slot], hc⟩
  | fusedH | hadamard | fusedPair | ccz | toffoli =>
      refine ⟨_, rfl, fun m hm i hc ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact ⟨a, by simpa only [pwritten, pwrittenBy, PEntry.slot] using ha, hc⟩
  | frame => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | condFrame | condFrameSrc => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | @guard _ Γ Γ₁ s b q band _ _ _ _ => exact ⟨_, rfl, pmasks_pcovered _ b⟩
  | @guardSrc _ Γ Γ₁ s b q _ _ _ _ => exact ⟨_, rfl, pmasks_pcovered _ b⟩
  | @ite _ Γ Γ₁ Γ₂ p a b qa qb _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, ((pmasks_pcovered _ a).mono fun w hw ↦ List.mem_append_left _ hw).append
        ((pmasks_pcovered _ b).mono fun w hw ↦ List.mem_append_right _ hw)⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])⟩
  | @forRange _ Γ Γb v lo hi b qb W _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, pcoveredBy_barriers (pwritten sums b)⟩
  | @forDown _ Γ Γb v kv hi b qb W _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, pcoveredBy_barriers (pwritten sums b)⟩
  | @call _ Γ g args δ sg hfind _ _ _ _ =>
      refine ⟨sg.finish.ports.map (PEntry.inst (callSubst sg.params args δ) Γ.cur.logical), rfl, ?_⟩
      intro e he i hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      cases hr : sg.recur with
      | none =>
          refine ⟨x.pcover (callSubst sg.params args δ), ?_, ?_⟩
          · rw [show pwritten sums (.call g args δ) =
                sg.finish.ports.map (PEntry.pcover (callSubst sg.params args δ)) by
              simp [pwritten, pwrittenBy, pcallSlots, hfind, hr]]
            exact List.mem_map_of_mem hx
          · cases x <;> exact hc
      | some ri =>
          by_cases hok : pbarOK ri.pbar sg.finish.ports = true
          · rw [show pwritten sums (.call g args δ) = ri.pbar by
              simp [pwritten, pwrittenBy, pcallSlots, hfind, hr, hok]]
            exact pbar_pcovers hok _ _ x hx i hc
          · exact ⟨.var "*", by simp [pwritten, pwrittenBy, pcallSlots, hfind, hr, hok],
              fun n hn ↦ by cases hn⟩
  | @prepare _ Γ sp slot _ =>
      refine ⟨_, rfl, ?_⟩
      intro e he i hc
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact ⟨portSlot slot j, by simp [pwritten, pwrittenBy]; exact ⟨j, hj, rfl⟩, hc⟩
  | rotate => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | @selfCall _ Γ g args δ sg ri hfind hrec _ _ _ _ _ =>
      refine ⟨ri.pbar.map .barrier, rfl, ?_⟩
      intro e he i hc
      by_cases hok : pbarOK ri.pbar sg.finish.ports = true
      · rw [show pwritten sums (.call g args δ) = ri.pbar by
          simp [pwritten, pwrittenBy, pcallSlots, hfind, hrec, hok]]
        exact pcoveredBy_barriers ri.pbar e he i hc
      · exact ⟨.var "*", by simp [pwritten, pwrittenBy, pcallSlots, hfind, hrec, hok],
          fun n hn ↦ by cases hn⟩
  | conv _ _ ih => exact ih

/-- At a parameter point, every slot the entries `pre` hide, some entry of `M` hides. -/
def PMaskedBy (env : Env) (pre M : List PEntry) : Prop :=
  ∀ e ∈ pre, ∀ i, e.hides env i → ∃ m ∈ M, m.hides env i

theorem PMaskedBy.mono {env : Env} {pre M M' : List PEntry} (h : PMaskedBy env pre M)
    (hM : ∀ m ∈ M, m ∈ M') : PMaskedBy env pre M' := by
  intro e he i hh
  obtain ⟨m, hm, hmh⟩ := h e he i hh
  exact ⟨m, hM m hm, hmh⟩

theorem PMaskedBy.append {env : Env} {p₁ p₂ M : List PEntry} (h₁ : PMaskedBy env p₁ M)
    (h₂ : PMaskedBy env p₂ M) : PMaskedBy env (p₁ ++ p₂) M := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem pmaskedBy_self (env : Env) (M : List PEntry) : PMaskedBy env M M :=
  fun e he _ hh ↦ ⟨e, he, hh⟩

theorem pmaskedBy_barriers (env : Env) {pre : List PEntry} {W : List IdxExpr}
    (h : PCoveredBy pre W) : PMaskedBy env pre (W.map .barrier) := by
  intro e he i hh
  obtain ⟨w, hw, hc⟩ := h e he i (PEntry.hides_covers env hh)
  exact ⟨.barrier w, List.mem_map_of_mem hw, hc⟩

/-- **A body's new port entries are masked by its `pmasks`**, at every parameter point. -/
theorem lays_pmasks {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') :
    ∃ pre, Γ'.ports = pre ++ Γ.ports ∧ ∀ env, PMaskedBy env pre (pmasks sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], fun env ↦ ?_⟩
      exact ((s2 env).mono fun m hm ↦ List.mem_append_right _ hm).append
        ((s1 env).mono fun m hm ↦ List.mem_append_left _ hm)
  | measure | measureStore => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | readout _ hfree =>
      refine ⟨[.mask _], rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy, hfree, if_true]
      exact pmaskedBy_self env _
  | readoutStore _ hfree =>
      refine ⟨[.mask _], rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy, hfree, if_true]
      exact pmaskedBy_self env _
  | fused _ _ _ _ _ _ hfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [opsFree, Bool.and_eq_true] at hfree
      simp only [pmasks, pmasksBy, List.map_cons, List.map_nil, hfree, if_true]
      exact pmaskedBy_self env _
  | fusedH _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | hadamard _ _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | fusedPair _ _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | ccz _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | toffoli _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | frame => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | condFrame | condFrameSrc => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | guard | guardSrc => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | ite => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, fun env ↦ (s1 env).mono fun m hm ↦ List.mem_append_left _ hm⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, fun env ↦ (s1 env).mono fun m hm ↦ List.mem_append_right _ hm⟩
  | forRange => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | forDown => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | @call F Γ g args δ sg hfind hlen hargs hδ hrank hmir =>
      obtain ⟨pre, h1, s1⟩ := lays_ports (Lays.call (fam := fam) (π := π) (nchecks := nchecks)
        (C := C) (F := F) (Γ := Γ) hfind hlen hargs hδ hrank hmir)
      exact ⟨pre, h1, fun env ↦ pmaskedBy_barriers env s1⟩
  | @prepare F Γ sp slot hslot =>
      refine ⟨_, rfl, fun env e he i hh ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      refine ⟨.mask (portSlot slot j), ?_, hh⟩
      simp only [pmasks, pmasksBy, hslot, if_true, List.mem_map, List.mem_range]
      exact ⟨j, hj, rfl⟩
  | rotate => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | @selfCall F Γ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos hmir =>
      obtain ⟨pre, h1, s1⟩ := lays_ports (Lays.selfCall (fam := fam) (π := π)
        (nchecks := nchecks) (C := C) (F := F) (Γ := Γ) hfind hrec hlen hargs hδ hrank hpos hmir)
      exact ⟨pre, h1, fun env ↦ pmaskedBy_barriers env s1⟩
  | conv _ _ ih => exact ih

theorem shift_records (env : Env) (c W : Cursors) (n : IdxExpr) :
    env.eval (c.shift n W).records = env.eval c.records + env.eval n * env.eval W.records := rfl

theorem lays_cursor (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : env.eval Γ.cur.records ≤ env.eval Γ'.cur.records := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore =>
      simp only [Cursors.advance, Env.eval_add]
      exact Nat.le_add_right _ _
  | readout | readoutStore =>
      simp only [LState.afterReadout, Env.eval_add]
      exact Nat.le_add_right _ _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFused, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | ccz =>
      simp only [LState.afterCcz, cczPlan, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | hadamard =>
      simp only [LState.afterHad, Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih => exact ih
  | guardSrc _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_records]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_records]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare => exact le_refl _
  | rotate =>
      simp only [LState.afterRot, Env.eval_add]
      exact Nat.le_add_right _ _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.2.2

theorem shift_logical (env : Env) (c W : Cursors) (n : IdxExpr) :
    env.eval (c.shift n W).logical = env.eval c.logical + env.eval n * env.eval W.logical := rfl

theorem lays_logical (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : env.eval Γ.cur.logical ≤ env.eval Γ'.cur.logical := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore | readout | readoutStore => exact le_refl _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFused, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | ccz =>
      simp only [LState.afterCcz, cczPlan, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | hadamard =>
      simp only [LState.afterHad, Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih => exact ih
  | guardSrc _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_logical]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_logical]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare =>
      simp only [LState.afterPrep, Env.eval_add]
      exact Nat.le_add_right _ _
  | rotate => exact le_refl _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.2.1

/-- No rule changes the registers kept in the source record register. -/
theorem lays_mirror {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : Γ'.mirror = Γ.mirror := by
  induction h with
  | seq _ _ iha ihb => exact ihb.trans iha
  | guard _ _ _ ih | guardSrc _ _ _ ih => exact ih
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihb => exact ihb
  | iteTrue _ _ ih | iteFalse _ _ ih => exact ih
  | conv _ _ ih => exact ih
  | _ => rfl

theorem lays_recAt (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : env.recAt Γ.cur.records ≤ env.recAt Γ'.cur.records :=
  Nat.add_le_add_left (lays_cursor env h) _

end FormalRV.Compile.Passes.Layout
