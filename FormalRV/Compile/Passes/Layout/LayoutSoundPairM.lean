import FormalRV.Compile.Passes.Layout.LayoutSoundFusedM
import FormalRV.Compile.Passes.Select.SelectLayoutBridge
import FormalRV.Compile.Passes.Fuse.FusionL

/-!
# L5 over a family table: the fused gates

The multi-family form of the fused-gate section of `FormalRV/Compile/Passes/Layout/LayoutSound.lean`: the same lemmas over a family table.

The leaf lemmas (`simK_measure`, `simK_rotate`, …) keep a plain `Protocol` `π`: the main theorem
instantiates it with the surgery's own protocol `πm.at target`.  The control lemmas take the
body's derivation over `LayoutM.Lays fams πm ck`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL PLayout PFam FusedGate Trio phiF phiO phiL
  toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout} {dc lw k : Nat}
  {π π₁ π₂ π₃ : Protocol} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 4000000 in
/-- **A-FusedPair is sound**: the lattice-surgery CNOT from `c` onto `X_t X_u` simulates ppmc's
`CX(c,t) CX(c,u)` with its two `Z_c` quarters merged: its five steps run into `4⁴` branches
(`FuseSteps`), each `1/256 · G (view R) G†` with `G = Π₊(Z_c) + Π₋(Z_c) X_t X_u` (`pair_op`). -/
theorem simK_fusedPair (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState) {c t u : LFactor} {p : Trio} {a₃ : IdxExpr} {r₆ r₇ : CSite} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hu : u.lfam ∈ fams)
    (hfree : opsFree [.data c, .data t, .data u] = true)
    (hpfree : (p.ports ++ [a₃]).all srcFree = true)
    (hrec : (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
      sdistinct r₆ r₇) = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t, u])))
    (hw0 : 0 < w)
    (hmir : (p.records ++ [r₆, r₇]).all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.fusedPair c t u p a₃ r₆ r₇)))
    (hq : QOK M qcallOK env
      (fusedBlockM π₁ π₂ c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]))
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.fusedPair c t u p a₃ r₆ r₇)))
      (runBody M qcall env
        (fusedBlockM π₁ π₂ c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  obtain ⟨⟨wc, wt, wu, hwords, hct, hcu, htu⟩, hfit⟩ := hok
  obtain ⟨hvc, hvt, hvu⟩ := vWords_triple hwords
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
  obtain ⟨hwu, hul, hud⟩ := vWord_data hvu
  subst hwc hwt hwu
  obtain ⟨hkc, hkt, hku⟩ := hkind
  have hmir' : ∀ x ∈ p.records ++ [r₆, r₇], x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  set yc : Fin lw := ⟨dataWire N vctx c, hcl⟩ with hyc
  set yt : Fin lw := ⟨dataWire N vctx t, htl⟩ with hyt
  set yu : Fin lw := ⟨dataWire N vctx u, hul⟩ with hyu
  have hct' : yc ≠ yt := fun h ↦ hct (congrArg Fin.val h)
  have hcu' : yc ≠ yu := fun h ↦ hcu (congrArg Fin.val h)
  have htu' : yt ≠ yu := fun h ↦ htu (congrArg Fin.val h)
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  set Xt : Density lw := wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix with hXtdef
  set Xu : Density lw := wireOp lw yu (FormalRV.BQCode.Pauli.X).toMatrix with hXudef
  have hA_prod : product lw [(c.lkind, dataWire N vctx c)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hXt_prod : product lw [(t.lkind, dataWire N vctx t)] = Xt := by
    rw [hkt]; exact Fusion.product_port .x yt
  have hXu_prod : product lw [(u.lkind, dataWire N vctx u)] = Xu := by
    rw [hku]; exact Fusion.product_port .x yu
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hXtsq : Xt * Xt = 1 := Fusion.wireOp_pauliX_sq yt
  have hXusq : Xu * Xu = 1 := Fusion.wireOp_pauliX_sq yu
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hXth : Xtᴴ = Xt := Fusion.wireOp_pauliX_herm yt
  have hXuh : Xuᴴ = Xu := Fusion.wireOp_pauliX_herm yu
  have hAXt : Xt * A = A * Xt := WireView.wireOp_comm (Ne.symm hct') _ _
  have hAXu : Xu * A = A * Xu := WireView.wireOp_comm (Ne.symm hcu') _ _
  have hXtXu : Xu * Xt = Xt * Xu := WireView.wireOp_comm (Ne.symm htu') _ _
  have hinv : ∀ {P Q : Density lw}, P * P = 1 → Q * Q = 1 → Q * P = P * Q →
      P * Q * (P * Q) = 1 := fun {P Q} hP hQ hPQ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Q, hPQ, Matrix.mul_assoc, hQ, Matrix.mul_one,
      hP]
  have hherm : ∀ {P Q : Density lw}, Pᴴ = P → Qᴴ = Q → Q * P = P * Q → (P * Q)ᴴ = P * Q :=
    fun {P Q} hP hQ hPQ ↦ by rw [Matrix.conjTranspose_mul, hP, hQ, hPQ]
  set tws : List Word := [(t.lkind, dataWire N vctx t),
    (u.lkind, dataWire N vctx u)] with htwsdef
  have hB : product lw tws = Xt * Xu := by rw [htwsdef, Fusion.product_pair, hXt_prod, hXu_prod]
  have hts : ∀ f ∈ [t, u], f.lfam ∈ fams := fun f hf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ht
    · exact hu
  have htws : Fusion.DataWords dc lw tws := fun v hv ↦ by
    simp only [htwsdef, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨htd, htl⟩
    · exact ⟨hud, hul⟩
  have hyct' : ∀ v ∈ tws, v.2 ≠ yc.val := fun v hv ↦ by
    simp only [htwsdef, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact fun h ↦ hct h.symm
    · exact fun h ↦ hcu h.symm
  /- The source's five steps. -/
  have hpe : ∀ a ∈ p.ports ++ [a₃], env.eval a = vctx.eval a :=
    fun a ha ↦ hA.eval (List.all_eq_true.mp hpfree a ha)
  have hre : ∀ x ∈ p.records ++ [r₆, r₇], env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  simp only [Bool.and_eq_true] at hdist
  obtain ⟨⟨⟨hd01, hd23⟩, hd45⟩, hd67⟩ := hdist
  have hapart : ∀ (x y : CSite), x ∈ p.records ++ [r₆, r₇] → y ∈ p.records ++ [r₆, r₇] →
      sdistinct x y = true → ¬ (y.reg = x.reg ∧ vctx.eval y.idx = vctx.eval x.idx) :=
    fun x y hx hy hd ⟨h1, h2⟩ ↦ sdistinct_sound env hd (Prod.ext h1.symm (by
      rw [hre x hx, hre y hy]; exact h2.symm))
  have hmR : ∀ x, x = p.r₀ ∨ x = p.r₁ ∨ x = p.r₂ ∨ x = p.r₃ ∨ x = p.r₄ ∨ x = p.r₅ ∨ x = r₆ ∨
      x = r₇ → x ∈ p.records ++ [r₆, r₇] := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Trio.records]
  have hmP : ∀ a, a = p.a₀ ∨ a = p.a₁ ∨ a = p.a₂ ∨ a = a₃ → a ∈ p.ports ++ [a₃] := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [Trio.ports]
  have hsteps : ∀ st ∈ Fusion.pairSteps (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇, st.OK dc lw 1 vctx := by
    intro st hst
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, vWords_two_phi hvc hvt, fun v hv ↦ ?_, ?_, ?_, hfit _ (hmP _ (Or.inl rfl)),
        hapart _ _ (hmR _ (Or.inl rfl)) (hmR _ (Or.inr (Or.inl rfl))) hd01⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨htd, htl⟩
      · rw [Fusion.product_pair, hA_prod, hXt_prod]; exact hinv hAsq hXtsq hAXt
      · rw [Fusion.product_pair, hA_prod, hXt_prod]; exact hherm hAh hXth hAXt
    · refine ⟨_, vWords_one_phi hvc, fun v hv ↦ ?_⟩
      rw [List.mem_singleton.mp hv]; exact ⟨hcd, hcl⟩
    · refine ⟨_, vWords_one_phi hvt, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inl rfl))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inl rfl))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hd23⟩
      · rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
      · rw [hXt_prod]; exact hXtsq
      · rw [hXt_prod]; exact hXth
    · refine ⟨_, vWords_two_phi hvc hvu, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inr (Or.inl rfl)))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hd45⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨hud, hul⟩
      · rw [Fusion.product_pair, hA_prod, hXu_prod]; exact hinv hAsq hXusq hAXu
      · rw [Fusion.product_pair, hA_prod, hXu_prod]; exact hherm hAh hXuh hAXu
    · refine ⟨_, vWords_one_phi hvu, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inr (Or.inr rfl)))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) hd67⟩
      · rw [List.mem_singleton.mp hv]; exact ⟨hud, hul⟩
      · rw [hXu_prod]; exact hXusq
      · rw [hXu_prod]; exact hXuh
  have hop : Fusion.stepsOp dc lw 1 vctx (Fusion.pairSteps (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇) =
      Fusion.eigP A + Fusion.eigM A * product lw tws := by
    rw [hB, ← Fusion.pair_op hAsq hXtsq hXusq hAXt hAXu hXtXu]
    simp only [Fusion.stepsOp, Fusion.PStep.op, Fusion.pairSteps, vWords_two_phi hvc hvt,
      vWords_one_phi hvc, vWords_one_phi hvt, vWords_two_phi hvc hvu,
      vWords_one_phi hvu, Option.getD_some, Fusion.product_pair, hA_prod, hXt_prod, hXu_prod]
  /- The core, with `m = 32`: the gadget's eight branches against the source's `256`. -/
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR₁ hR₂ hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree (yc := yc) (tws := tws) hvc hcd (vWordsL_two hvt hvu) htws hyct'
    hkc (by rw [hB]; exact hinv hXtsq hXusq hXtXu) (by rw [hB]; exact hherm hXth hXuh hXtXu)
    hwidth₁ hwidth₂ hw0 (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]) hmir' 32 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hfix' := hfix.killSrcs
    (Fusion.stepsPorts_ge (dc := dc) (lw := lw) vctx (Fusion.pairSteps (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇))
  have hlA : (ω.killSrcs (Fusion.stepsPorts dc lw vctx (Fusion.pairSteps (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇))).Lifts
      A A := (ω.killSrcs _).lifts_wireOp (hfix' yc.val yc.isLt hcd) _
  have hG : (ω.killSrcs (Fusion.stepsPorts dc lw vctx (Fusion.pairSteps (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇))).Lifts
      (Fusion.eigP A + Fusion.eigM A * product lw tws)
      (Fusion.eigP A + Fusion.eigM A * product lw tws) :=
    (ω.killSrcs _).lifts_add (Fusion.lifts_eigP hlA)
      ((ω.killSrcs _).lifts_mul (Fusion.lifts_eigM hlA) (hfix'.lifts htws))
  refine ⟨Fusion.stepsPorts dc lw vctx (Fusion.pairSteps (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇),
    Fusion.stepsBranches dc lw 1 vctx (Fusion.pairSteps (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇) s, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨ops, a, ra, rb, u', hm, hya⟩ := Fusion.stepsPorts_mem vctx _ y hy
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hm
    have ha : a ∈ p.ports ++ [a₃] := by
      rcases hm with h | h | h | h | h <;>
        simp only [Fusion.PStep.inj.injEq, reduceCtorEq] at h
      · exact hmP _ (Or.inl h.2.1)
      · exact hmP _ (Or.inr (Or.inl h.2.1))
      · exact hmP _ (Or.inr (Or.inr (Or.inl h.2.1)))
      · exact hmP _ (Or.inr (Or.inr (Or.inr h.2.1)))
    exact ⟨a, ha, by rw [hya, hpe a ha]⟩
  · exact (leafL_run N dc lw vcall vctx _ s).trans (Fusion.steps_run vctx _ hsteps s)
  · rw [Fusion.stepsBranches_length vctx _ hsteps s]
    simp [Fusion.injCount, Fusion.pairSteps, Fusion.PStep.injs]
  · intro s' hs'
    rw [Fusion.stepsBranches_view vctx _ hsteps ω s Rx hfix hsq s' hs', hop, Wiring.view_smul,
      (ω.killSrcs _).lifts_conj hG ((ω.killSrcs _).lifts_conjTranspose hG)]
    congr 1
    simp only [Fusion.injCount, Fusion.pairSteps, Fusion.PStep.injs]
    norm_num
  · intro s' hs' reg i hi
    refine Fusion.stepsBranches_records vctx _ s reg i (fun st hst hc' ↦ ?_) s' hs'
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    have key : ∀ x ∈ p.records ++ [r₆, r₇], (i, reg) = (vctx.eval x.idx, x.reg) → False :=
      fun x hx h ↦ hi x hx ⟨(Prod.mk.inj h).2, by rw [hre x hx]; exact (Prod.mk.inj h).1⟩
    rcases hst with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fusion.PStep.cells, List.mem_cons, List.not_mem_nil, or_false] at hc'
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inl rfl)) h
      · exact key _ (hmR _ (Or.inr (Or.inl rfl))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inl rfl)))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) h

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fusedPair
