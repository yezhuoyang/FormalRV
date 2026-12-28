import FormalRV.Compile.Passes.Layout.LayoutSound
import FormalRV.Compile.Passes.Layout.LayoutConv
import FormalRV.Compile.Passes.Ccz.CczAlgebra
import FormalRV.Compile.Passes.Ccz.CczKind

/-!
# `fuse-ccz` on the target side (docs §8.12): kernels, branches and views

The teleported `CCZ` (`cczPlan`) runs as a chain of kernels: the delivery of `|CCZ⟩`, three
surgeries, three readouts and three frames, three guarded fused `CZ` blocks and three guarded
frames. Its branches are indexed by the outcomes of the surgeries, the readouts and the fired
fix-ups (`mix_bind_dep`, `nodup_dep`, `fb3`). This module holds the kernel facts
(`guard_implements`, `branch_apply`), the operator algebra of the chain (`act`, `act_chain`,
`cczWt`) and its views through a wiring (`view_act`, `view_dead3`, `view_tele`, `view_tele_kW`); the
simulation over a family table is `CczTargetM` and `CczChainM`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select (VContext vWord vWords)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

variable (E : Encoding M fam dc lw k) (qcall : CallAlgebra (Fin (2 ^ width)))
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §1. Chains of kernels, by the outcomes -/

/-- One more kernel, whose branches on the state of index `i` have the mixture of `ys i`. -/
theorem mix_bind_dep {K : Kernel (Fin (2 ^ width))} (hK : K.Additive) {L : List (TState width)}
    {ι β : Type} (xs : List ι) (f : ι → TState width) (h : mix L = mix (xs.map f))
    (ys : ι → List β) (g : ι → β → TState width)
    (hG : ∀ i ∈ xs, mix (K.apply (f i)) = mix ((ys i).map (g i))) :
    mix (L.flatMap K.apply) =
      mix ((xs.flatMap fun i ↦ (ys i).map (Prod.mk i)).map fun p ↦ g p.1 p.2) := by
  rw [mix_bind_idx hK xs f h _ hG, List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem flatMap_singleton_eq {α β : Type*} (l : List α) (g : α → List β) (h : α → β)
    (hg : ∀ x ∈ l, g x = [h x]) : l.flatMap g = l.map h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [List.flatMap_cons, hg x (List.mem_cons_self ..),
        ih (fun y hy ↦ hg y (List.mem_cons_of_mem _ hy))]
      rfl

/-- One more kernel with one branch per state. -/
theorem mix_map_step {K : Kernel (Fin (2 ^ width))} (hK : K.Additive) {L : List (TState width)}
    {ι : Type} (xs : List ι) (f : ι → TState width) (h : mix L = mix (xs.map f))
    (g : ι → TState width) (hG : ∀ i ∈ xs, K.apply (f i) = [g i]) :
    mix (L.flatMap K.apply) = mix (xs.map g) := by
  rw [mix_bind_idx hK xs f h (fun i ↦ [g i]) (fun i hi ↦ by rw [hG i hi]),
    flatMap_singleton_eq xs _ g (fun _ _ ↦ rfl)]

theorem nodup_dep {ι β : Type*} {xs : List ι} (hxs : xs.Nodup) {ys : ι → List β}
    (hys : ∀ i, (ys i).Nodup) : (xs.flatMap fun i ↦ (ys i).map (Prod.mk i)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (hys i).map (fun a b h ↦ (Prod.mk.inj h).2), hxs.imp fun {i j} hij ↦ ?_⟩
  intro p hp hq
  simp only [List.mem_map] at hp hq
  obtain ⟨a, -, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hq
  exact hij (Prod.mk.inj hb).1.symm

theorem relabel_apply (u : TState width) : (Kernel.relabel id).apply u = [u] := rfl

theorem branch_apply (env : Env) (band : Band) (K J : Kernel (Fin (2 ^ width))) (u : TState width) :
    (Kernel.branch env band K J).apply u =
      if parity u.records (env.recAt band.lo) (env.recAt band.hi) then K.apply u
      else J.apply u := by
  by_cases h : parity u.records (env.recAt band.lo) (env.recAt band.hi) = true
  · simp only [h, ite_true]; simp [Kernel.apply, Kernel.branch, State.config, h]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ite_false]
    simp [Kernel.apply, Kernel.branch, State.config, h]

variable (M) in
/-- A guard runs as the branch on its selector. -/
theorem guard_implements (env : Env) (band : Band) (q : Prog) {Kb : Kernel (Fin (2 ^ width))}
    (hib : ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env q) Kb) :
    ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env (.guard [.bits .cRec band 0] q))
      (Kernel.branch env band Kb (Kernel.relabel id)) := by
  intro t ht
  simp only [runBody, selectors_one]
  by_cases hbit : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
  · simp only [hbit]
    rw [hib t ht]
    simp only [Kernel.apply, Kernel.branch, State.config, hbit, ite_true]
  · simp only [Bool.not_eq_true] at hbit
    simp only [hbit]
    simp only [Kernel.apply, Kernel.branch, State.config, hbit, Kernel.relabel]; rfl

/-- A program's statements in sequence, split into two runs. -/
theorem seqList_append_sameOk (env : Env) :
    ∀ (L₁ L₂ : List Prog), L₁ ≠ [] → L₂ ≠ [] →
      Conv.SameOk (runBody M qcall env (seqList (L₁ ++ L₂)))
        (runBody M qcall env (.seq (seqList L₁) (seqList L₂)))
  | [], _, h, _ => absurd rfl h
  | [p], q :: L₂, _, _ => Conv.SameOk.refl _
  | [_], [], _, h => absurd rfl h
  | p :: p' :: L₁, L₂, _, h₂ => by
      have ih := seqList_append_sameOk env (p' :: L₁) L₂ (List.cons_ne_nil _ _) h₂
      have e : seqList (p :: p' :: L₁ ++ L₂) = .seq p (seqList (p' :: L₁ ++ L₂)) := by
        cases L₁ <;> cases L₂ <;> first | exact absurd rfl h₂ | rfl
      rw [e]
      refine (Conv.SameOk.follow (Conv.SameOk.refl (runBody M qcall env p)) ih).trans ?_
      exact (Conv.follow_assoc _ _ _).symm

theorem implementsOn_of_sameOk {f g : Step (Fin (2 ^ width))} {K : Kernel (Fin (2 ^ width))}
    {P : Config → Prop} (h : Conv.SameOk f g) (hg : ImplementsOn P g K) : ImplementsOn P f K :=
  fun s hs ↦ (h s _).mpr (hg s hs)

/-! ## §2. A fused block's branches -/

/-- A fused block's outcomes `a β e`, in the order its kernel lists them. -/
def fb3 : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a ↦ [false, true].flatMap fun β ↦ [false, true].map fun e ↦ (a, β, e)

theorem fb3_nodup : fb3.Nodup := by decide

theorem mem_dep {ι β : Type*} {xs : List ι} {ys : ι → List β} {p : ι × β}
    (h : p ∈ xs.flatMap fun i ↦ (ys i).map (Prod.mk i)) : p.1 ∈ xs ∧ p.2 ∈ ys p.1 := by
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, hi, b, hb, rfl⟩ := h
  exact ⟨hi, hb⟩

section views

variable {n : Nat}

/-- A weighted conjugation. -/
noncomputable def act (c : ℂ) (O X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := c • (O * X * Oᴴ)

theorem act_act (c c' : ℂ) (O O' X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    act c O (act c' O' X) = act (c * c') (O * O') X := by
  simp only [act, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem frameIf_act (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (β : Bool)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Fusion.frameIf P β X = act 1 (if β then P else 1) X := by
  rw [frameIf_eq, act, one_smul]

theorem act_sign (s : ℂ) (hs : s * star s = 1) (c : ℂ)
    (O X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : act c (s • O) X = act c O X := by
  simp only [act, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [mul_comm (star s) s, hs, mul_one]

/-- The weight of a teleported `CCZ`'s branch: `2⁻⁶`, and `1/8` per fired fix-up. -/
noncomputable def cczWt (ma mb mc : Bool) : ℂ :=
  1 / 64 * (if ma then 1 / 8 else 1) * (if mb then 1 / 8 else 1) * (if mc then 1 / 8 else 1)

/-- **The fix-ups undo the shift**, on weighted conjugations: the teleportation's
`1/64 · S X S†`, then the fired `CZ`s at `1/8` each and the guarded frames, is
`w · CCZ X CCZ†`. -/
theorem act_chain {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : Fusion.Tri A B C)
    (ma mb mc : Bool) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    act 1 (if mb && mc then A else 1) (act 1 (if ma && mc then B else 1)
      (act 1 (if ma && mb then C else 1)
        (act (if mc then (1 / 8 : ℂ) else 1) (if mc then Fusion.eigP A + Fusion.eigM A * B else 1)
          (act (if mb then (1 / 8 : ℂ) else 1)
            (if mb then Fusion.eigP A + Fusion.eigM A * C else 1)
            (act (if ma then (1 / 8 : ℂ) else 1)
              (if ma then Fusion.eigP B + Fusion.eigM B * C else 1)
              (act (1 / 64) (Fusion.diag3 A B C (fun p q r ↦
                FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc))) X)))))) =
      act (cczWt ma mb mc) (Fusion.ccz3 A B C) X := by
  simp only [act_act]
  rw [Fusion.fixups_shift h ma mb mc,
    act_sign _ (by cases ma <;> cases mb <;> cases mc <;> simp)]
  congr 1
  cases ma <;> cases mb <;> cases mc <;> simp [cczWt] <;> norm_num

end views

section views2

variable {lw : Nat}

theorem lifts_eproj {ω : Wiring lw lw} {P : Density lw} (h : ω.Lifts P P) (b : Bool) :
    ω.Lifts (Fusion.eproj P b) (Fusion.eproj P b) := by
  unfold Fusion.eproj
  split
  · exact Fusion.lifts_eigM h
  · exact Fusion.lifts_eigP h

theorem lifts_diag3 {ω : Wiring lw lw} {A B C : Density lw} (hA : ω.Lifts A A)
    (hB : ω.Lifts B B) (hC : ω.Lifts C C) (f : Bool → Bool → Bool → ℂ) :
    ω.Lifts (Fusion.diag3 A B C f) (Fusion.diag3 A B C f) := by
  unfold Fusion.diag3 Fusion.E3
  refine ω.lifts_sum _ fun p _ ↦ ω.lifts_sum _ fun q _ ↦ ω.lifts_sum _ fun r _ ↦ ?_
  exact ω.lifts_smul _ (ω.lifts_mul (ω.lifts_mul (lifts_eproj hA p) (lifts_eproj hB q))
    (lifts_eproj hC r))

theorem lifts_cz {ω : Wiring lw lw} {A B : Density lw} (hA : ω.Lifts A A) (hB : ω.Lifts B B) :
    ω.Lifts (Fusion.eigP A + Fusion.eigM A * B) (Fusion.eigP A + Fusion.eigM A * B) :=
  ω.lifts_add (Fusion.lifts_eigP hA) (ω.lifts_mul (Fusion.lifts_eigM hA) hB)

theorem lifts_ite {ω : Wiring lw lw} {O : Density lw} (hl : ω.Lifts O O) (β : Bool) :
    ω.Lifts (if β then O else 1) (if β then O else 1) := by
  cases β
  · exact ω.lifts_one
  · exact hl

theorem view_act {ω : Wiring lw lw} {O : Density lw} (hl : ω.Lifts O O) (c : ℂ) (X : Density lw) :
    ω.view (act c O X) = act c O (ω.view X) := by
  rw [act, Wiring.view_smul, ω.lifts_conj hl (ω.lifts_conjTranspose hl), act]

theorem view_frameIf {ω : Wiring lw lw} {P : Density lw} (hl : ω.Lifts P P) (β : Bool)
    (σ : Density lw) : ω.view (Fusion.frameIf P β σ) = act 1 (if β then P else 1) (ω.view σ) := by
  rw [frameIf_act, view_act (lifts_ite hl β)]

/-- A fired fix-up: its `CZ` at weight `1/8`, its ancilla traced out. -/
theorem view_fix {ω : Wiring lw lw} {G : Density lw} (hl : ω.Lifts G G) {x : Fin lw}
    (hx : ω.src x = none) (β e : Bool) (σ : Density lw) :
    ω.view (if β then (1 / 8 : ℂ) • (G * (wireOp lw x (Fusion.ecol e) * reset0 lw x σ *
        (wireOp lw x (Fusion.ecol e))ᴴ) * Gᴴ) else σ) =
      act (if β then (1 / 8 : ℂ) else 1) (if β then G else 1) (ω.view σ) := by
  cases β
  · simp [act]
  · simp only [ite_true, Wiring.view_smul, act]
    rw [ω.lifts_conj hl (ω.lifts_conjTranspose hl), Fusion.ecol, ω.view_dead_col hx]
    have hcoef : ((if e then (0 : ℂ) else 1) * star (if e then (0 : ℂ) else 1) +
        (if e then (1 : ℂ) else 0) * star (if e then (1 : ℂ) else 0)) = 1 := by
      cases e <;> simp
    rw [hcoef, one_smul]

/-- A read-out ancilla, traced out. -/
theorem view_xD {ω : Wiring lw lw} {x : Fin lw} (hx : ω.src x = none) (s : Bool)
    (Y : Density lw) : ω.view (Fusion.xD x s * reset0 lw x Y * (Fusion.xD x s)ᴴ) =
      (2 : ℂ) • ω.view Y := by
  rw [ω.view_dead_col hx]
  congr 1
  cases s <;> norm_num

/-- The three read-out ancillas of the `CCZ` state, traced out. -/
theorem view_dead3 {ω : Wiring lw lw} {x y z : Fin lw} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hdx : ω.src x = none) (hdy : ω.src y = none) (hdz : ω.src z = none)
    (sx sy sz : Bool) (R : Density lw) :
    ω.view ((Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz)) *
        reset0 lw x (reset0 lw y (reset0 lw z R)) *
        (Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz))ᴴ) = (8 : ℂ) • ω.view R := by
  have hyx : OffWire lw x (Fusion.xD y sy * Fusion.xD z sz) :=
    OffWire.mul (WireView.offWire_wireOp hxy.symm _) (WireView.offWire_wireOp hxz.symm _)
  have hzy : OffWire lw y (Fusion.xD z sz) := WireView.offWire_wireOp hyz.symm _
  have e1 : (Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz)) *
      reset0 lw x (reset0 lw y (reset0 lw z R)) *
      (Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz))ᴴ =
      Fusion.xD x sx * reset0 lw x ((Fusion.xD y sy * Fusion.xD z sz) *
        reset0 lw y (reset0 lw z R) * (Fusion.xD y sy * Fusion.xD z sz)ᴴ) * (Fusion.xD x sx)ᴴ := by
    rw [WireView.reset0_conj hyx hyx.conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e2 : (Fusion.xD y sy * Fusion.xD z sz) * reset0 lw y (reset0 lw z R) *
      (Fusion.xD y sy * Fusion.xD z sz)ᴴ =
      Fusion.xD y sy * reset0 lw y (Fusion.xD z sz * reset0 lw z R * (Fusion.xD z sz)ᴴ) *
        (Fusion.xD y sy)ᴴ := by
    rw [WireView.reset0_conj hzy hzy.conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, view_xD hdx, e2, view_xD hdy, view_xD hdz, smul_smul, smul_smul]
  norm_num

theorem zzR_herm {d w : Fin lw} (hdw : d ≠ w) (m : Bool) :
    (Fusion.zzR d w m)ᴴ = Fusion.zzR d w m :=
  Fusion.projHalf_conjTranspose (by
    rw [Matrix.conjTranspose_mul, Fusion.wireOp_pauliZ_herm, Fusion.wireOp_pauliZ_herm]
    exact WireView.wireOp_comm hdw.symm _ _) m

theorem xR_herm (x : Fin lw) (s : Bool) : (Fusion.xR x s)ᴴ = Fusion.xR x s :=
  Fusion.projHalf_conjTranspose (Fusion.wireOp_pauliX_herm x) s

theorem sqrt8_norm : ((Real.sqrt 8 : ℂ))⁻¹ * star ((Real.sqrt 8 : ℂ))⁻¹ = 1 / 8 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem kap_norm (s m : Bool) : Fusion.kap s m * star (Fusion.kap s m) = 1 / 4 := by
  cases s <;> cases m <;> simp [Fusion.kap] <;> norm_num

/-- **The teleportation's branches, viewed**: `1/64 · S (view R) S†`, `S` the `CCZ` shifted by the
surgeries' outcomes. -/
theorem view_tele {ω : Wiring lw lw} {ya yb yc xa xb xc : Fin lw}
    (hab : ya ≠ yb) (hac : ya ≠ yc) (hbc : yb ≠ yc)
    (hax : ya ≠ xa) (hay : ya ≠ xb) (haz : ya ≠ xc) (hbx : yb ≠ xa) (hby : yb ≠ xb)
    (hbz : yb ≠ xc) (hcx : yc ≠ xa) (hcy : yc ≠ xb) (hcz : yc ≠ xc) (hxy : xa ≠ xb)
    (hxz : xa ≠ xc) (hyz : xb ≠ xc) {W : Fin 3 → Fin lw} (hW : Function.Injective W)
    (hW0 : W 0 = xa) (hW1 : W 1 = xb) (hW2 : W 2 = xc)
    (hdx : ω.src xa = none) (hdy : ω.src xb = none) (hdz : ω.src xc = none)
    (hla : ω.Lifts (Fusion.zW ya) (Fusion.zW ya)) (hlb : ω.Lifts (Fusion.zW yb) (Fusion.zW yb))
    (hlc : ω.Lifts (Fusion.zW yc) (Fusion.zW yc)) (ma mb mc sx sy sz : Bool) (Rx : Density lw) :
    ω.view (Fusion.frameIf (Fusion.zW yc) sz (Fusion.frameIf (Fusion.zW yb) sy
      (Fusion.frameIf (Fusion.zW ya) sx
        (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc *
          (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma *
            prepW lw W (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p))
              Rx * Fusion.zzR ya xa ma) *
            Fusion.zzR yb xb mb) * Fusion.zzR yc xc mc) * Fusion.xR xa sx) * Fusion.xR xb sy) *
          Fusion.xR xc sz)))) =
      act (1 / 64) (Fusion.diag3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.zW yc)
        (fun p q r ↦ FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc)))
        (ω.view Rx) := by
  set Sh := Fusion.diag3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.zW yc)
    (fun p q r ↦ FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc))
    with hSh
  set I := WireView.insertOp lw W
    (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p)) with hI
  set σ := WireView.resets lw (List.ofFn W) Rx with hσ
  set X3 := Fusion.xD xa sx * (Fusion.xD xb sy * Fusion.xD xc sz) with hX3
  set κ : ℂ := ((Real.sqrt 8 : ℂ))⁻¹ *
    (Fusion.kap sx ma * Fusion.kap sy mb * Fusion.kap sz mc) with hκ
  have hT := Fusion.ccz_teleport ya yb yc xa xb xc hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz
    hxy hxz hyz hW hW0 hW1 hW2 ma mb mc sx sy sz
  have hinner : Fusion.frameIf (Fusion.zW yc) sz (Fusion.frameIf (Fusion.zW yb) sy
      (Fusion.frameIf (Fusion.zW ya) sx
        (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc *
          (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma *
            prepW lw W (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p))
              Rx * Fusion.zzR ya xa ma) *
            Fusion.zzR yb xb mb) * Fusion.zzR yc xc mc) * Fusion.xR xa sx) * Fusion.xR xb sy) *
          Fusion.xR xc sz))) =
      ((Fusion.zIf yc sz * (Fusion.zIf yb sy * Fusion.zIf ya sx)) * (Fusion.xR xc sz *
        (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc * (Fusion.zzR yb xb mb *
          (Fusion.zzR ya xa ma * I))))))) * σ *
      ((Fusion.zIf yc sz * (Fusion.zIf yb sy * Fusion.zIf ya sx)) * (Fusion.xR xc sz *
        (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc * (Fusion.zzR yb xb mb *
          (Fusion.zzR ya xa ma * I)))))))ᴴ := by
    rw [frameIf_eq, frameIf_eq, frameIf_eq, prepW]
    simp only [Matrix.conjTranspose_mul, zzR_herm hax, zzR_herm hby, zzR_herm hcz, xR_herm,
      Matrix.mul_assoc]
    rfl
  rw [hinner, hT]
  have hlS : ω.Lifts Sh Sh := lifts_diag3 hla hlb hlc _
  have hσ' : σ = reset0 lw xa (reset0 lw xb (reset0 lw xc Rx)) := by
    rw [hσ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [WireView.resets, List.foldr_cons, List.foldr_nil]
    rw [← hW0, ← hW1, ← hW2]
    rfl
  have hsplit : (κ • (Sh * X3)) * σ * (κ • (Sh * X3))ᴴ =
      (κ * star κ) • (Sh * (X3 * σ * X3ᴴ) * Shᴴ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [mul_comm (star κ) κ]
  rw [hsplit, Wiring.view_smul, ω.lifts_conj hlS (ω.lifts_conjTranspose hlS), hσ',
    view_dead3 hxy hxz hyz hdx hdy hdz, act]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  have hk : κ * star κ = 1 / 8 * (1 / 4 * (1 / 4 * (1 / 4))) := by
    rw [hκ, StarMul.star_mul, StarMul.star_mul, StarMul.star_mul]
    have h1 := sqrt8_norm
    have h2 := kap_norm sx ma
    have h3 := kap_norm sy mb
    have h4 := kap_norm sz mc
    calc _ = (((Real.sqrt 8 : ℂ))⁻¹ * star ((Real.sqrt 8 : ℂ))⁻¹) *
          ((Fusion.kap sx ma * star (Fusion.kap sx ma)) *
            ((Fusion.kap sy mb * star (Fusion.kap sy mb)) *
              (Fusion.kap sz mc * star (Fusion.kap sz mc)))) := by ring
      _ = _ := by rw [h1, h2, h3, h4]
  rw [hk]
  norm_num

theorem hc_act (w : Fin lw) (c : ℂ) (O X : Density lw) :
    Fusion.hc w (act c O X) = act c (Fusion.hc w O) (Fusion.hc w X) := by
  simp only [act, Fusion.hc_smul, Fusion.hc_mul, Fusion.hc_conjTranspose]

/-- **The teleportation's branches, viewed, for a third factor `Z` or `X`** (`fuse-toffoli`
couples the target through `X_t`): `1/64 · S (view R) S†`, `S` diagonal in `Z_a`, `Z_b` and the
third factor's word.  For `X` it is the `Z` case conjugated by `H` on the third data wire. -/
theorem view_tele_kW {κ : FormalRV.PPM.Prog.PKind} (hκ : κ = .z ∨ κ = .x) {ω : Wiring lw lw}
    {ya yb yc xa xb xc : Fin lw}
    (hab : ya ≠ yb) (hac : ya ≠ yc) (hbc : yb ≠ yc)
    (hax : ya ≠ xa) (hay : ya ≠ xb) (haz : ya ≠ xc) (hbx : yb ≠ xa) (hby : yb ≠ xb)
    (hbz : yb ≠ xc) (hcx : yc ≠ xa) (hcy : yc ≠ xb) (hcz : yc ≠ xc) (hxy : xa ≠ xb)
    (hxz : xa ≠ xc) (hyz : xb ≠ xc) {W : Fin 3 → Fin lw} (hW : Function.Injective W)
    (hW0 : W 0 = xa) (hW1 : W 1 = xb) (hW2 : W 2 = xc)
    (hdx : ω.src xa = none) (hdy : ω.src xb = none) (hdz : ω.src xc = none)
    (hsa : ω.src ya = some ya) (hsb : ω.src yb = some yb) (hsc : ω.src yc = some yc)
    (ma mb mc sx sy sz : Bool) (Rx : Density lw) :
    ω.view (Fusion.frameIf (Fusion.kW κ yc) sz (Fusion.frameIf (Fusion.zW yb) sy
      (Fusion.frameIf (Fusion.zW ya) sx
        (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx *
          (projHalf (Fusion.kW κ yc * Fusion.zW xc) mc *
          (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma *
            prepW lw W (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p))
              Rx * Fusion.zzR ya xa ma) *
            Fusion.zzR yb xb mb) * projHalf (Fusion.kW κ yc * Fusion.zW xc) mc) *
            Fusion.xR xa sx) * Fusion.xR xb sy) * Fusion.xR xc sz)))) =
      act (1 / 64) (Fusion.diag3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.kW κ yc)
        (fun p q r ↦ FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc)))
        (ω.view Rx) := by
  have hla : ω.Lifts (Fusion.zW ya) (Fusion.zW ya) := ω.lifts_wireOp hsa _
  have hlb : ω.Lifts (Fusion.zW yb) (Fusion.zW yb) := ω.lifts_wireOp hsb _
  have hlc : ω.Lifts (Fusion.zW yc) (Fusion.zW yc) := ω.lifts_wireOp hsc _
  have hZ := fun Y ↦ view_tele hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz hW
    hW0 hW1 hW2 hdx hdy hdz hla hlb hlc ma mb mc sx sy sz Y
  rcases hκ with rfl | rfl
  · rw [Fusion.kW_z]; exact hZ Rx
  · set ψ : WireView.Bits 3 → ℂ :=
      fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p) with hψ
    have hWc : ∀ t, W t ≠ yc := by
      intro t
      fin_cases t
      · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, hW0]; exact Ne.symm hcx
      · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, hW1]; exact Ne.symm hcy
      · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, hW2]; exact Ne.symm hcz
    have e1 : Fusion.hc yc (Fusion.zW yb) = Fusion.zW yb :=
      Fusion.hc_off yc (WireView.offWire_wireOp hbc _)
    have e2 : Fusion.hc yc (Fusion.zW ya) = Fusion.zW ya :=
      Fusion.hc_off yc (WireView.offWire_wireOp hac _)
    have e3 : ∀ s, Fusion.hc yc (Fusion.xR xa s) = Fusion.xR xa s :=
      fun s ↦ Fusion.hc_off yc (Fusion.offWire_xR (Ne.symm hcx) s)
    have e4 : ∀ s, Fusion.hc yc (Fusion.xR xb s) = Fusion.xR xb s :=
      fun s ↦ Fusion.hc_off yc (Fusion.offWire_xR (Ne.symm hcy) s)
    have e5 : ∀ s, Fusion.hc yc (Fusion.xR xc s) = Fusion.xR xc s :=
      fun s ↦ Fusion.hc_off yc (Fusion.offWire_xR (Ne.symm hcz) s)
    have e6 : ∀ m, Fusion.hc yc (Fusion.zzR ya xa m) = Fusion.zzR ya xa m :=
      fun m ↦ Fusion.hc_off yc (Fusion.offWire_zzR hac (Ne.symm hcx) m)
    have e7 : ∀ m, Fusion.hc yc (Fusion.zzR yb xb m) = Fusion.zzR yb xb m :=
      fun m ↦ Fusion.hc_off yc (Fusion.offWire_zzR hbc (Ne.symm hcy) m)
    have e8 : Fusion.hc yc (Fusion.zW xc) = Fusion.zW xc :=
      Fusion.hc_off yc (WireView.offWire_wireOp (Ne.symm hcz) _)
    have e9 : Fusion.hc yc (Fusion.zW yc) = Fusion.kW .x yc := by
      rw [Fusion.hc_zW, Fusion.kW_x]
    have e10 : ∀ Y, Fusion.hc yc (prepW lw W ψ Y) = prepW lw W ψ (Fusion.hc yc Y) :=
      fun Y ↦ Fusion.hc_prepW yc hWc ψ Y
    have e11 : ∀ m, Fusion.hc yc (Fusion.zzR yc xc m) =
      projHalf (Fusion.kW .x yc * Fusion.zW xc) m := by
      intro m
      show Fusion.hc yc (projHalf (Fusion.zW yc * Fusion.zW xc) m) = _
      rw [Fusion.hc_projHalf, Fusion.hc_mul, e9, e8]
    have key : Fusion.hc yc (Fusion.frameIf (Fusion.zW yc) sz (Fusion.frameIf (Fusion.zW yb) sy
        (Fusion.frameIf (Fusion.zW ya) sx
          (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc *
            (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma * prepW lw W ψ (Fusion.hc yc Rx) *
              Fusion.zzR ya xa ma) * Fusion.zzR yb xb mb) * Fusion.zzR yc xc mc) *
              Fusion.xR xa sx) * Fusion.xR xb sy) * Fusion.xR xc sz)))) =
        Fusion.frameIf (Fusion.kW .x yc) sz (Fusion.frameIf (Fusion.zW yb) sy
          (Fusion.frameIf (Fusion.zW ya) sx
            (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx *
              (projHalf (Fusion.kW .x yc * Fusion.zW xc) mc *
              (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma * prepW lw W ψ Rx * Fusion.zzR ya xa ma) *
                Fusion.zzR yb xb mb) * projHalf (Fusion.kW .x yc * Fusion.zW xc) mc) *
                Fusion.xR xa sx) * Fusion.xR xb sy) * Fusion.xR xc sz))) := by
      rw [Fusion.hc_frameIf, Fusion.hc_frameIf, Fusion.hc_frameIf, e9, e1, e2]
      simp only [Fusion.hc_mul, e3, e4, e5, e6, e7, e11, e10, Fusion.hc_hc]
    rw [← key, Fusion.view_hc yc hsc, hZ, Fusion.view_hc yc hsc, hc_act, Fusion.hc_hc,
      Fusion.hc_diag3, e1, e2, e9]

end views2

end FormalRV.Compile.Passes.Layout
