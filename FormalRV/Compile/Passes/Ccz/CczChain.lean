import FormalRV.Compile.Passes.Ccz.CczTarget

/-!
# The teleported `CCZ`, run (docs §8.12)

`cczPlan_sim`: the seventeen statements of `cczPlan` run as one kernel.  On an encoded branch its
branches are indexed by `cczJ`: the surgeries' outcomes `ma mb mc`, the readouts' `sx sy sz`,
and the outcomes of the fix-ups that fire (`ma`, `mb`, `mc`).  Each keeps the records below the
cursor and, viewed through a wiring that carries the data wires and none of the new ancillas, is
`w · CCZ (view R) CCZ†` with `w = 2⁻⁶ · 8⁻ᵏ`, `k` the fired fix-ups (`cczWt`).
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

/-! ## §1. The branch indices -/

/-- The teleportation's outcomes: `ma mb mc` of the surgeries, `sx sy sz` of the readouts. -/
abbrev I6 := ((((((Unit × Bool) × Bool) × Bool) × Bool) × Bool) × Bool)

/-- With the three fix-ups' outcomes. -/
abbrev I9 := ((I6 × (Bool × Bool × Bool)) × (Bool × Bool × Bool)) × (Bool × Bool × Bool)

def cma (m : I6) : Bool := m.1.1.1.1.1.2
def cmb (m : I6) : Bool := m.1.1.1.1.2
def cmc (m : I6) : Bool := m.1.1.1.2
def csx (m : I6) : Bool := m.1.1.2
def csy (m : I6) : Bool := m.1.2
def csz (m : I6) : Bool := m.2

/-- One more binary outcome. -/
def dep2 {ι : Type} (xs : List ι) : List (ι × Bool) :=
  xs.flatMap fun i ↦ [false, true].map (Prod.mk i)

/-- A fix-up's outcomes: all eight when it fires, else none. -/
def fxL (β : Bool) : List (Bool × Bool × Bool) := if β then fb3 else [(false, false, false)]

def cczJ6 : List I6 := dep2 (dep2 (dep2 (dep2 (dep2 (dep2 [()])))))

/-- **The teleported `CCZ`'s branches**, in the order its kernel lists them. -/
def cczJ : List I9 :=
  ((cczJ6.flatMap fun i ↦ (fxL (cma i)).map (Prod.mk i)).flatMap fun i ↦
    (fxL (cmb i.1)).map (Prod.mk i)).flatMap fun i ↦ (fxL (cmc i.1.1)).map (Prod.mk i)

theorem dep2_nodup {ι : Type} {xs : List ι} (h : xs.Nodup) : (dep2 xs).Nodup :=
  nodup_dep h (fun _ ↦ by decide)

theorem fxL_nodup (β : Bool) : (fxL β).Nodup := by
  cases β
  · simp [fxL]
  · exact fb3_nodup

theorem cczJ_nodup : cczJ.Nodup := by
  have h6 : cczJ6.Nodup := dep2_nodup (dep2_nodup (dep2_nodup (dep2_nodup (dep2_nodup
    (dep2_nodup (List.nodup_singleton ()))))))
  exact nodup_dep (nodup_dep (nodup_dep h6 (fun i ↦ fxL_nodup (cma i))) (fun i ↦ fxL_nodup _))
    (fun i ↦ fxL_nodup _)

theorem mem_fb3 (o : Bool × Bool × Bool) : o ∈ fb3 := by
  obtain ⟨a, β, e⟩ := o
  cases a <;> cases β <;> cases e <;> decide

theorem mem_cczJ6 (ma mb mc sx sy sz : Bool) :
    ((((((((), ma), mb), mc), sx), sy), sz) : I6) ∈ cczJ6 := by
  cases ma <;> cases mb <;> cases mc <;> cases sx <;> cases sy <;> cases sz <;> decide

/-- A branch index is one of `cczJ`'s when its fix-ups' outcomes vanish unless they fire. -/
theorem mem_cczJ (m : I6) (o₁ o₂ o₃ : Bool × Bool × Bool)
    (h₁ : cma m = false → o₁ = (false, false, false))
    (h₂ : cmb m = false → o₂ = (false, false, false))
    (h₃ : cmc m = false → o₃ = (false, false, false)) : (((m, o₁), o₂), o₃) ∈ cczJ := by
  obtain ⟨⟨⟨⟨⟨⟨u, ma⟩, mb⟩, mc⟩, sx⟩, sy⟩, sz⟩ := m
  have hm := mem_cczJ6 ma mb mc sx sy sz
  have hfx : ∀ (β : Bool) (o : Bool × Bool × Bool), (β = false → o = (false, false, false)) →
      o ∈ fxL β := by
    intro β o h
    cases β
    · simp [fxL, h rfl]
    · exact mem_fb3 o
  simp only [cczJ, List.mem_flatMap, List.mem_map]
  exact ⟨((((((((u, ma), mb), mc), sx), sy), sz), o₁), o₂), ⟨(((((((u, ma), mb), mc), sx), sy), sz),
    o₁), ⟨_, hm, o₁, hfx _ _ h₁, rfl⟩, o₂, hfx _ _ h₂, rfl⟩, o₃, hfx _ _ h₃, rfl⟩

theorem mem_cczJ_inv {j : I9} (hj : j ∈ cczJ) :
    (cma j.1.1.1 = false → j.1.1.2 = (false, false, false)) ∧
    (cmb j.1.1.1 = false → j.1.2 = (false, false, false)) ∧
    (cmc j.1.1.1 = false → j.2 = (false, false, false)) := by
  simp only [cczJ, List.mem_flatMap, List.mem_map] at hj
  obtain ⟨j₂, ⟨j₁, ⟨m, -, o₁, ho₁, rfl⟩, o₂, ho₂, rfl⟩, o₃, ho₃, rfl⟩ := hj
  have hfx : ∀ (β : Bool) (o : Bool × Bool × Bool), o ∈ fxL β → β = false →
      o = (false, false, false) := by
    intro β o ho hβ
    subst hβ
    simpa [fxL] using ho
  exact ⟨hfx _ _ ho₁, hfx _ _ ho₂, hfx _ _ ho₃⟩

/-! ## §2. The chain -/

section chain

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

variable (E : Encoding M fam dc lw k) (qcall : CallAlgebra (Fin (2 ^ width)))
  (qcallOK : Env → String → List IdxExpr → Prop)

variable (M) in
/-- The program runs as the kernel on idle branches, the kernel keeps them idle, and is
additive. -/
def KOK (env : Env) (q : Prog) (K : Kernel (Fin (2 ^ width))) : Prop :=
  ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env q) K ∧
    Carries K (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) ∧ K.Additive

theorem KOK.seq {env : Env} {a b : Prog} {Ka Kb : Kernel (Fin (2 ^ width))}
    (ha : KOK M qcall env a Ka) (hb : KOK M qcall env b Kb) :
    KOK M qcall env (.seq a b) (Ka.andThen Kb) :=
  ⟨implementsOn_seq M env qcall ha.1 hb.1 ha.2.1, carries_andThen ha.2.1 hb.2.1,
    Kernel.andThen_additive ha.2.2 hb.2.2⟩

theorem andThen_assoc' (K J L : Kernel (Fin (2 ^ width))) :
    (K.andThen J).andThen L = K.andThen (J.andThen L) := by
  funext c
  simp only [Kernel.andThen, List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]

theorem par_keep {r r' : Nat → Bool} {lo hi : Nat} (h : ∀ j, j < hi → r' j = r j) :
    parity r' lo hi = parity r lo hi :=
  parity_congr r r' lo hi (fun j _ hj ↦ h j hj)

set_option maxHeartbeats 16000000 in
/-- **The teleported `CCZ`, run**: its kernel, and on an encoded branch its branches, one per
index of `cczJ`, each keeping the records below the cursor and viewed as `w · CCZ (view R) CCZ†`,
`CCZ` diagonal in `Z_a`, `Z_b` and the third factor's word, `Z_c` or (`fuse-toffoli`) `X_c`. -/
theorem cczPlan_sim (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) (hk : 0 < k) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (cur : Cursors) (blk : Nat) (wd : LTarget → IdxExpr × IdxExpr) {a b c : LFactor}
    {wx wz : Nat} (ha : a.lfam = fam) (hb : b.lfam = fam) (hc : c.lfam = fam)
    (hfree : opsFree [.data a, .data b, .data c] = true) {ya yb yc : Fin lw}
    (hva : vWord dc lw k vctx (.data a) = some (a.lkind, ya.val))
    (hvb : vWord dc lw k vctx (.data b) = some (b.lkind, yb.val))
    (hvc : vWord dc lw k vctx (.data c) = some (c.lkind, yc.val))
    (had : ya.val < dc) (hbd : yb.val < dc) (hcd : yc.val < dc)
    (hab : ya ≠ yb) (hac : ya ≠ yc) (hbc : yb ≠ yc)
    (hkind : a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x))
    (hwidth : ∀ t : LTarget,
      env.eval (wd t).1 = π.rounds * ((parentBlocks (env.target t)).length * nchecks))
    (hwx0 : 0 < wx) (hwz0 : 0 < wz)
    (hq : QOK M qcallOK env (cczPlan π wd a b c cur blk wx wz).1) :
    ∃ K : Kernel (Fin (2 ^ width)), KOK M qcall env (cczPlan π wd a b c cur blk wx wz).1 K ∧
      ∀ (Rx : Density lw) (tr ty : Nat → Bool) (tsrc : FormalRV.QParamPPM.CReg → Nat → Bool),
        ∃ F : I9 → TState width,
          mix (K.apply ⟨encoded E Rx, tr, ty, .idle, tsrc⟩) = mix (cczJ.map F) ∧
          ∀ j ∈ cczJ, (F j).seam = .idle ∧ (F j).source = tsrc ∧
            (∀ i, i < env.recAt cur.records → (F j).records i = tr i) ∧
            ∃ Rf : Density lw, (F j).quantum = encoded E Rf ∧
              ∀ ω : Wiring lw lw, Fusion.DataFixed dc ω →
                (∀ w : Fin lw, ancWire dc k (env.frame.logical + env.eval cur.logical) 0 ≤ w.val →
                  ω.src w = none) →
                ω.view Rf = act (cczWt (cma j.1.1.1) (cmb j.1.1.1) (cmc j.1.1.1))
                  (Fusion.ccz3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.kW c.lkind yc))
                  (ω.view Rx) := by
  obtain ⟨hka, hkb, hkc⟩ := hkind
  obtain ⟨Cw, hCw⟩ : ∃ Cw : Density lw, Fusion.kW c.lkind yc = Cw := ⟨_, rfl⟩
  have hKw : product lw [(c.lkind, yc.val)] = Cw := hCw
  simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree
  obtain ⟨⟨hpa, hla⟩, ⟨hpb, hlb⟩, ⟨hpc, hlc⟩⟩ := hfree
  /- §1. The plan's statements. -/
  set b₀ := env.frame.logical + env.eval cur.logical with hb₀
  set band : Band := ⟨cur.logical, .add cur.logical (.lit 3)⟩ with hband
  set ta : LTarget := [a, ancillaFactor (.add cur.logical (.lit 0)) .z] with hta
  set tb : LTarget := [b, ancillaFactor (.add cur.logical (.lit 1)) .z] with htb
  set tc : LTarget := [c, ancillaFactor (.add cur.logical (.lit 2)) .z] with htc
  set c₁ : Cursors := { cur with logical := .add cur.logical (.lit 3) } with hc₁
  set c₂ := c₁.advance π (wd ta).2 with hc₂
  set c₃ := c₂.advance π (wd tb).2 with hc₃
  set c₄ := c₃.advance π (wd tc).2 with hc₄
  set c₅ : Cursors := { c₄ with records := .add c₄.records (.lit wx) } with hc₅
  set c₆ : Cursors := { c₅ with records := .add c₅.records (.lit wx) } with hc₆
  set c₇ : Cursors := { c₆ with records := .add c₆.records (.lit wx) } with hc₇
  set c₈ := c₇.fused₄ π (wd [a, ancillaFactor c₇.logical .z]).2
    (wd [ancillaFactor c₇.logical .x, b]).2 wz with hc₈
  set c₉ := c₈.fused₄ π (wd [a, ancillaFactor c₈.logical .z]).2
    (wd [ancillaFactor c₈.logical .x, c]).2 wz with hc₉
  set fbbc := fusedBlock π b [c] c₉ (blk + 7) (wd [b, ancillaFactor c₉.logical .z]).1
    (wd [b, ancillaFactor c₉.logical .z]).2 (wd [ancillaFactor c₉.logical .x, c]).1
    (wd [ancillaFactor c₉.logical .x, c]).2 wz with hfbbc
  set fbac := fusedBlock π a [c] c₈ (blk + 5) (wd [a, ancillaFactor c₈.logical .z]).1
    (wd [a, ancillaFactor c₈.logical .z]).2 (wd [ancillaFactor c₈.logical .x, c]).1
    (wd [ancillaFactor c₈.logical .x, c]).2 wz with hfbac
  set fbab := fusedBlock π a [b] c₇ (blk + 3) (wd [a, ancillaFactor c₇.logical .z]).1
    (wd [a, ancillaFactor c₇.logical .z]).2 (wd [ancillaFactor c₇.logical .x, b]).1
    (wd [ancillaFactor c₇.logical .x, b]).2 wz with hfbab
  have hplan : (cczPlan π wd a b c cur blk wx wz).1 = seqList [.stmt (.alloc .logical band),
      .stmt (.magic .cczState (.lit 1) (some band)),
      surgeryBlock ta (c₁.merged π ta blk) (.lit π.rounds) (c₁.syndrome (wd ta).1)
        (c₁.parent π (wd ta).1),
      surgeryBlock tb (c₂.merged π tb (blk + 1)) (.lit π.rounds) (c₂.syndrome (wd tb).1)
        (c₂.parent π (wd tb).1),
      surgeryBlock tc (c₃.merged π tc (blk + 2)) (.lit π.rounds) (c₃.syndrome (wd tc).1)
        (c₃.parent π (wd tc).1),
      readoutBlock (ancillaFactor (.add cur.logical (.lit 0)) .x) (c₄.readoutBand wx),
      readoutBlock (ancillaFactor (.add cur.logical (.lit 1)) .x) (c₅.readoutBand wx),
      readoutBlock (ancillaFactor (.add cur.logical (.lit 2)) .x) (c₆.readoutBand wx),
      .stmt (.condFrame [.bits .cRec (c₄.readoutBand wx) 0] [a]),
      .stmt (.condFrame [.bits .cRec (c₅.readoutBand wx) 0] [b]),
      .stmt (.condFrame [.bits .cRec (c₆.readoutBand wx) 0] [c]),
      .guard [.bits .cRec (c₁.selector π) 0] fbbc,
      .guard [.bits .cRec (c₂.selector π) 0] fbac,
      .guard [.bits .cRec (c₃.selector π) 0] fbab,
      .guard [.bits .cRec (c₁.selector π) 0]
        (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [c])),
      .guard [.bits .cRec (c₁.selector π) 0]
        (.stmt (.condFrame [.bits .cRec (c₃.selector π) 0] [b])),
      .guard [.bits .cRec (c₂.selector π) 0]
        (.stmt (.condFrame [.bits .cRec (c₃.selector π) 0] [a]))] := rfl
  rw [hplan] at hq ⊢
  simp only [seqList, QOK] at hq
  obtain ⟨-, hqM, hqSa, hqSb, hqSc, hqRx, hqRy, hqRz, hqFa, hqFb, hqFc, hqGbc, hqGac, hqGab,
    hqHc, hqHb, hqHa⟩ := hq
  /- §2. The ancillas. -/
  obtain ⟨ch, hch⟩ := hqM
  have hch' : M.deliver (deliveryOf .cczState) ("LogicalAncilla", b₀,
      b₀ + FormalRV.Compile.PreparationExecution.arity .cczState) = some ch := by
    have h := hch
    simp only [hband, Env.eval_add, Env.eval_lit, hA.lfam] at h
    rw [← Nat.add_assoc] at h
    exact h
  obtain ⟨hb3, hadd, hact⟩ := E.deliver .cczState b₀ ch hch'
  set W3 : Fin 3 → Fin lw := fun t ↦ ⟨ancWire dc k (b₀ + t) 0, hb3 t⟩ with hW3
  set xa : Fin lw := W3 0 with hxa
  set xb : Fin lw := W3 1 with hxb
  set xc : Fin lw := W3 2 with hxc
  have hxa' : xa.val = ancWire dc k (b₀ + 0) 0 := rfl
  have hxb' : xb.val = ancWire dc k (b₀ + 1) 0 := rfl
  have hxc' : xc.val = ancWire dc k (b₀ + 2) 0 := rfl
  have hW3inj : Function.Injective W3 := by
    intro s t hst
    have h := congrArg Fin.val hst
    simp only [hW3, ancWire] at h
    have h' : (b₀ + (s : Nat)) * k = (b₀ + (t : Nat)) * k := by omega
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hk h'; omega)
  have hanc : ∀ i : Nat, ancWire dc k (b₀ + i) 0 = dc + b₀ * k + i * k := by
    intro i; simp only [ancWire, Nat.add_mul]; omega
  have hxdc : dc ≤ xa.val ∧ dc ≤ xb.val ∧ dc ≤ xc.val := by
    rw [hxa', hxb', hxc', hanc, hanc, hanc]; omega
  have hxy : xa ≠ xb := fun h ↦ by
    have := congrArg Fin.val h; rw [hxa', hxb', hanc, hanc] at this; omega
  have hxz : xa ≠ xc := fun h ↦ by
    have := congrArg Fin.val h; rw [hxa', hxc', hanc, hanc] at this; omega
  have hyz : xb ≠ xc := fun h ↦ by
    have := congrArg Fin.val h; rw [hxb', hxc', hanc, hanc] at this; omega
  have hdx : ∀ {y x : Fin lw}, y.val < dc → dc ≤ x.val → y ≠ x := fun hy hx h ↦ by
    have := congrArg Fin.val h; omega
  have hax := hdx had hxdc.1
  have hay := hdx had hxdc.2.1
  have haz := hdx had hxdc.2.2
  have hbx := hdx hbd hxdc.1
  have hby := hdx hbd hxdc.2.1
  have hbz := hdx hbd hxdc.2.2
  have hcx := hdx hcd hxdc.1
  have hcy := hdx hcd hxdc.2.1
  have hcz := hdx hcd hxdc.2.2
  /- §3. The words and representatives. -/
  have hga := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA ha hpa hla hva
  have hgb := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA hb hpb hlb hvb
  have hgc := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA hc hpc hlc hvc
  have hganc : ∀ (i : Nat) (hi : i < 3) (kind : FormalRV.PPM.Prog.PKind),
      groundWord dc lw k (env.ground (ancillaFactor (.add cur.logical (.lit i)) kind)) =
        some (kind, ancWire dc k (b₀ + i) 0) := by
    intro i hi kind
    have hb' : ancWire dc k (env.frame.logical + env.eval (.add cur.logical (.lit i))) 0 < lw := by
      have := hb3 ⟨i, hi⟩
      simp only [Env.eval_add, Env.eval_lit]
      rw [← Nat.add_assoc]
      exact this
    rw [groundWord_anc hA.lfam _ kind hb']
    simp only [Env.eval_add, Env.eval_lit, Nat.add_assoc, hb₀]
  have hfam : ∀ (l : LTarget), (∀ f ∈ l, f.lfam = fam ∨ f.lfam = "LogicalAncilla") →
      ∀ f ∈ env.target l, f.1 = fam ∨ f.1 = "LogicalAncilla" := by
    intro l hl f hf
    simp only [Env.target, List.mem_map] at hf
    obtain ⟨f', hf', rfl⟩ := hf
    exact hl f' hf'
  have hZ : ∀ (y : Fin lw) (kd : FormalRV.PPM.Prog.PKind), kd = .z →
      product lw [(kd, y.val)] = Fusion.zW y := by
    intro y kd hkd; rw [hkd]; exact Fusion.product_port .z y
  have hX : ∀ y : Fin lw, product lw [(.x, y.val)] =
      wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix := fun y ↦ Fusion.product_port .x y
  -- the surgeries
  obtain ⟨Pa, hPa⟩ := qok_surgery hqSa
  obtain ⟨Pb, hPb⟩ := qok_surgery hqSb
  obtain ⟨Pc, hPc⟩ := qok_surgery hqSc
  obtain ⟨hPVa, hfixa⟩ := E.logical _ [(a.lkind, ya.val), (.z, xa.val)] Pa
    (hfam _ (by simp [hta, ancillaFactor, ha])) (by
      simp [groundWords, Env.target, hta, hga, hganc 0 (by norm_num), hxa']) hPa
  obtain ⟨hPVb, hfixb⟩ := E.logical _ [(b.lkind, yb.val), (.z, xb.val)] Pb
    (hfam _ (by simp [htb, ancillaFactor, hb])) (by
      simp [groundWords, Env.target, htb, hgb, hganc 1 (by norm_num), hxb']) hPb
  obtain ⟨hPVc, hfixc⟩ := E.logical _ [(c.lkind, yc.val), (.z, xc.val)] Pc
    (hfam _ (by simp [htc, ancillaFactor, hc])) (by
      simp [groundWords, Env.target, htc, hgc, hganc 2 (by norm_num), hxc']) hPc
  rw [Fusion.product_pair, hZ ya _ hka, hZ xa .z rfl] at hPVa
  rw [Fusion.product_pair, hZ yb _ hkb, hZ xb .z rfl] at hPVb
  rw [Fusion.product_pair, hKw, hZ xc .z rfl] at hPVc
  obtain ⟨hSa, hmixa⟩ := block_mix E qcall hM hchecks hR env ta c₁ blk (wd ta).1 (hwidth ta) hPa
    hPVa hfixa
  obtain ⟨hSb, hmixb⟩ := block_mix E qcall hM hchecks hR env tb c₂ (blk + 1) (wd tb).1 (hwidth tb)
    hPb hPVb hfixb
  obtain ⟨hSc, hmixc⟩ := block_mix E qcall hM hchecks hR env tc c₃ (blk + 2) (wd tc).1 (hwidth tc)
    hPc hPVc hfixc
  -- the readouts
  obtain ⟨Qa, hQa⟩ := qok_readout hqRx
  obtain ⟨Qb, hQb⟩ := qok_readout hqRy
  obtain ⟨Qc, hQc⟩ := qok_readout hqRz
  obtain ⟨hQVa, -⟩ := E.logical _ [(.x, xa.val)] Qa (hfam _ (by simp [ancillaFactor]))
    (by simp [groundWords, Env.target, hganc 0 (by norm_num), hxa']) hQa
  obtain ⟨hQVb, -⟩ := E.logical _ [(.x, xb.val)] Qb (hfam _ (by simp [ancillaFactor]))
    (by simp [groundWords, Env.target, hganc 1 (by norm_num), hxb']) hQb
  obtain ⟨hQVc, -⟩ := E.logical _ [(.x, xc.val)] Qc (hfam _ (by simp [ancillaFactor]))
    (by simp [groundWords, Env.target, hganc 2 (by norm_num), hxc']) hQc
  rw [hX] at hQVa hQVb hQVc
  have hwid : ∀ cc : Cursors, env.eval (cc.readoutBand wx).hi - env.eval (cc.readoutBand wx).lo = wx :=
    fun cc ↦ by simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  have hROa := readout_implements qcall env (ancillaFactor (.add cur.logical (.lit 0)) .x)
    (c₄.readoutBand wx) hQa (by rw [hwid]; exact hwx0)
  have hROb := readout_implements qcall env (ancillaFactor (.add cur.logical (.lit 1)) .x)
    (c₅.readoutBand wx) hQb (by rw [hwid]; exact hwx0)
  have hROc := readout_implements qcall env (ancillaFactor (.add cur.logical (.lit 2)) .x)
    (c₆.readoutBand wx) hQc (by rw [hwid]; exact hwx0)
  rw [hwid] at hROa hROb hROc
  have hROC : ∀ (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (lo : Nat),
      Carries (Kernel.readout P lo wx) (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro P lo cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  -- the frames
  obtain ⟨Fa, hFa⟩ := hqFa
  obtain ⟨Fb, hFb⟩ := hqFb
  obtain ⟨Fc, hFc⟩ := hqFc
  obtain ⟨hFVa, -⟩ := E.logical _ [(a.lkind, ya.val)] Fa (hfam _ (by simp [ha]))
    (by simp [groundWords, Env.target, hga]) hFa
  obtain ⟨hFVb, -⟩ := E.logical _ [(b.lkind, yb.val)] Fb (hfam _ (by simp [hb]))
    (by simp [groundWords, Env.target, hgb]) hFb
  obtain ⟨hFVc, -⟩ := E.logical _ [(c.lkind, yc.val)] Fc (hfam _ (by simp [hc]))
    (by simp [groundWords, Env.target, hgc]) hFc
  rw [hZ ya _ hka] at hFVa
  rw [hZ yb _ hkb] at hFVb
  rw [hKw] at hFVc
  -- the fix-ups
  have hdw : ∀ (y : Fin lw) (kd : FormalRV.PPM.Prog.PKind), y.val < dc →
      Fusion.DataWords dc lw [(kd, y.val)] := by
    intro y kd hy v hv
    simp only [List.mem_singleton] at hv
    rw [hv]
    exact ⟨hy, y.isLt⟩
  have hsq : ∀ y : Fin lw, Fusion.zW y * Fusion.zW y = 1 := fun y ↦ Fusion.wireOp_pauliZ_sq y
  have hhm : ∀ y : Fin lw, (Fusion.zW y)ᴴ = Fusion.zW y := fun y ↦ Fusion.wireOp_pauliZ_herm y
  have hfree2 : ∀ {p q : LFactor}, srcFree p.patch = true → srcFree p.logical = true →
      srcFree q.patch = true → srcFree q.logical = true →
      opsFree (.data p :: [q].map .data) = true := by
    intro p q h1 h2 h3 h4
    simp [opsFree, h1, h2, h3, h4]
  obtain ⟨Kbc, hxbc, hKbcA, hKbcI, hKbcC, hFBbc⟩ := fusedBlock_mix E qcall qcallOK hM hchecks hR hA
    c₉ (blk + 7) (c := b) (ts := [c]) _ _ _ _ hb (by simp [hc]) (hfree2 hpb hlb hpc hlc) hvb hbd
    (Fusion.vWords_one hvc) (hdw yc _ hcd) (by simp [Ne.symm hbc, Fin.val_ne_iff])
    hkb (by rw [hKw, ← hCw]; exact Fusion.kW_sq hkc yc)
    (by rw [hKw, ← hCw]; exact Fusion.kW_herm hkc yc)
    (hwidth _) (hwidth _) hwz0 hqGbc
  obtain ⟨Kac, hxac, hKacA, hKacI, hKacC, hFBac⟩ := fusedBlock_mix E qcall qcallOK hM hchecks hR hA
    c₈ (blk + 5) (c := a) (ts := [c]) _ _ _ _ ha (by simp [hc]) (hfree2 hpa hla hpc hlc) hva had
    (Fusion.vWords_one hvc) (hdw yc _ hcd) (by simp [Ne.symm hac, Fin.val_ne_iff])
    hka (by rw [hKw, ← hCw]; exact Fusion.kW_sq hkc yc)
    (by rw [hKw, ← hCw]; exact Fusion.kW_herm hkc yc)
    (hwidth _) (hwidth _) hwz0 hqGac
  obtain ⟨Kab, hxab, hKabA, hKabI, hKabC, hFBab⟩ := fusedBlock_mix E qcall qcallOK hM hchecks hR hA
    c₇ (blk + 3) (c := a) (ts := [b]) _ _ _ _ ha (by simp [hb]) (hfree2 hpa hla hpb hlb) hva had
    (Fusion.vWords_one hvb) (hdw yb _ hbd) (by simp [Ne.symm hab, Fin.val_ne_iff])
    hka (by rw [hZ yb _ hkb]; exact hsq yb) (by rw [hZ yb _ hkb]; exact hhm yb)
    (hwidth _) (hwidth _) hwz0 hqGab
  simp only [hKw] at hFBbc hFBac
  simp only [hZ yb _ hkb] at hFBab
  -- the guarded frames
  obtain ⟨Hc, hHc⟩ := hqHc
  obtain ⟨Hb, hHb⟩ := hqHb
  obtain ⟨Ha, hHa⟩ := hqHa
  obtain ⟨hHVc, -⟩ := E.logical _ [(c.lkind, yc.val)] Hc (hfam _ (by simp [hc]))
    (by simp [groundWords, Env.target, hgc]) hHc
  obtain ⟨hHVb, -⟩ := E.logical _ [(b.lkind, yb.val)] Hb (hfam _ (by simp [hb]))
    (by simp [groundWords, Env.target, hgb]) hHb
  obtain ⟨hHVa, -⟩ := E.logical _ [(a.lkind, ya.val)] Ha (hfam _ (by simp [ha]))
    (by simp [groundWords, Env.target, hga]) hHa
  rw [hKw] at hHVc
  rw [hZ yb _ hkb] at hHVb
  rw [hZ ya _ hka] at hHVa
  /- §4. The kernel. -/
  have k1 : KOK M qcall env (.stmt (.alloc .logical band)) (Kernel.relabel id) :=
    ⟨implementsOn_stmt_pure M env qcall _ (stmt_alloc M env _ _) _, carries_relabel_id _,
      Kernel.relabel_additive _⟩
  have k2 : KOK M qcall env (.stmt (.magic .cczState (.lit 1) (some band))) (Kernel.deliver ch) := by
    refine ⟨fun u hu ↦ ?_, fun cf hcf p hp ↦ ?_, Kernel.deliver_additive hadd⟩
    · rw [runBody_stmt, show Stmt.magic .cczState (.lit 1) (some band) = prepStmt .cczState band
        from rfl, stmt_prep env .cczState band hch u hu]
      rfl
    · simp only [Kernel.deliver, List.mem_singleton] at hp; subst hp; exact hcf
  have kS : ∀ {t : LTarget} {cc : Cursors} {bk : Nat} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
      {wdt : IdxExpr},
      (ImplementsOn (fun c ↦ c.seam = .idle)
        (runBody M qcall env (surgeryBlock t (cc.merged π t bk) (.lit π.rounds) (cc.syndrome wdt)
          (cc.parent π wdt)))
        (blockKernel M env t (cc.merged π t bk) P π.rounds (cc.syndrome wdt)) ∧
      Carries (blockKernel M env t (cc.merged π t bk) P π.rounds (cc.syndrome wdt))
        (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle)) →
      KOK M qcall env (surgeryBlock t (cc.merged π t bk) (.lit π.rounds) (cc.syndrome wdt)
          (cc.parent π wdt))
        (blockKernel M env t (cc.merged π t bk) P π.rounds (cc.syndrome wdt)) :=
    fun h ↦ ⟨h.1, h.2, blockKernel_additive M env _ _ _ _ _⟩
  have kF : ∀ (bd : Band) (t : LTarget) {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ},
      M.logical (env.target t) = some P →
      KOK M qcall env (.stmt (.condFrame [.bits .cRec bd 0] t))
        (Kernel.branch env bd (Kernel.conjBy P) (Kernel.relabel id)) := by
    intro bd t P hP
    exact ⟨condFrame_implements M qcall env bd t hP, branch_conj_carries env bd _,
      Kernel.branch_additive env bd (Kernel.conjBy_additive _) (Kernel.relabel_additive _)⟩
  have kG : ∀ (bd : Band) (q : Prog) {Kb : Kernel (Fin (2 ^ width))}, KOK M qcall env q Kb →
      KOK M qcall env (.guard [.bits .cRec bd 0] q) (Kernel.branch env bd Kb (Kernel.relabel id)) := by
    intro bd q Kb hK
    exact ⟨guard_implements M qcall env bd q hK.1,
      Kernel.branch_carries env bd hK.2.1 (carries_relabel_id _),
      Kernel.branch_additive env bd hK.2.2 (Kernel.relabel_additive _)⟩
  have kR : ∀ {q : Prog} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} {lo : Nat},
      ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env q) (Kernel.readout P lo wx) →
      KOK M qcall env q (Kernel.readout P lo wx) :=
    fun h ↦ ⟨h, hROC _ _, Kernel.readout_additive _ _ _⟩
  have hK := k1.seq qcall (k2.seq qcall ((kS hSa).seq qcall ((kS hSb).seq qcall ((kS hSc).seq qcall
    ((kR hROa).seq qcall ((kR hROb).seq qcall ((kR hROc).seq qcall
    ((kF (c₄.readoutBand wx) [a] hFa).seq qcall ((kF (c₅.readoutBand wx) [b] hFb).seq qcall
    ((kF (c₆.readoutBand wx) [c] hFc).seq qcall
    ((kG (c₁.selector π) fbbc ⟨hKbcI, hKbcC, hKbcA⟩).seq qcall
    ((kG (c₂.selector π) fbac ⟨hKacI, hKacC, hKacA⟩).seq qcall
    ((kG (c₃.selector π) fbab ⟨hKabI, hKabC, hKabA⟩).seq qcall
    ((kG (c₁.selector π) _ (kF (c₂.selector π) [c] hHc)).seq qcall
    ((kG (c₁.selector π) _ (kF (c₃.selector π) [b] hHb)).seq qcall
    (kG (c₂.selector π) _ (kF (c₃.selector π) [a] hHa)))))))))))))))))
  refine ⟨_, hK, fun Rx tr ty tsrc ↦ ?_⟩
  /- §5. The cursors' record positions. -/
  set R := π.rounds with hRdef
  set o₁ := env.recAt c₁.records with ho₁
  have ho₁' : o₁ = env.recAt cur.records := rfl
  have ho₂ : env.recAt c₂.records = o₁ + 2 * R := by
    simp only [hc₂, ho₁, Env.recAt, Cursors.advance, Env.eval_add, Env.eval_lit]; omega
  have ho₃ : env.recAt c₃.records = o₁ + 4 * R := by
    simp only [hc₃, hc₂, ho₁, Env.recAt, Cursors.advance, Env.eval_add, Env.eval_lit]; omega
  have ho₄ : env.recAt c₄.records = o₁ + 6 * R := by
    simp only [hc₄, hc₃, hc₂, ho₁, Env.recAt, Cursors.advance, Env.eval_add, Env.eval_lit]; omega
  have hlo₆ : env.recAt (c₄.readoutBand wx).lo = o₁ + 6 * R := by
    rw [← ho₄]; rfl
  have hhi₆ : env.recAt (c₄.readoutBand wx).hi = o₁ + 6 * R + wx := by
    rw [← ho₄]; simp only [Cursors.readoutBand, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have hlo₇ : env.recAt (c₅.readoutBand wx).lo = o₁ + 6 * R + wx := by
    rw [← ho₄]; simp only [hc₅, Cursors.readoutBand, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have hhi₇ : env.recAt (c₅.readoutBand wx).hi = o₁ + 6 * R + 2 * wx := by
    rw [← ho₄]; simp only [hc₅, Cursors.readoutBand, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have hlo₈ : env.recAt (c₆.readoutBand wx).lo = o₁ + 6 * R + 2 * wx := by
    rw [← ho₄]; simp only [hc₆, hc₅, Cursors.readoutBand, Env.recAt, Env.eval_add, Env.eval_lit]
    omega
  have hhi₈ : env.recAt (c₆.readoutBand wx).hi = o₁ + 6 * R + 3 * wx := by
    rw [← ho₄]; simp only [hc₆, hc₅, Cursors.readoutBand, Env.recAt, Env.eval_add, Env.eval_lit]
    omega
  have ho₇ : env.recAt c₇.records = o₁ + 6 * R + 3 * wx := by
    rw [← ho₄]; simp only [hc₇, hc₆, hc₅, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have hfused : ∀ (cc : Cursors) (r₁ r₂ : IdxExpr) (w : Nat),
      env.recAt cc.records ≤ env.recAt (cc.fused₄ π r₁ r₂ w).records := by
    intro cc r₁ r₂ w
    simp only [Env.recAt, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have ho₈ : o₁ + 6 * R + 3 * wx ≤ env.recAt c₈.records := ho₇ ▸ hfused _ _ _ _
  have ho₉ : o₁ + 6 * R + 3 * wx ≤ env.recAt c₉.records := le_trans ho₈ (hfused _ _ _ _)
  have hsel : ∀ cc : Cursors, env.recAt (cc.selector π).lo = env.recAt cc.records + 2 * R - 2 ∧
      env.recAt (cc.selector π).hi = env.recAt cc.records + 2 * R := by
    intro cc
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  /- §6. Records: what the stages keep, and the parities they read. -/
  set R5 : ((Unit × Bool) × Bool) × Bool → Nat → Bool := fun q ↦
    mergedRecords (mergedRecords (mergedRecords tr o₁ q.1.1.2 R) (env.recAt c₂.records) q.1.2 R)
      (env.recAt c₃.records) q.2 R with hR5
  have hite : ∀ (n : Nat) (β : Bool) (G X Y : Nat → Bool), (∀ j, j < n → G j = X j) →
      (∀ j, j < n → X j = Y j) → ∀ j, j < n → (if β then G else X) j = Y j := by
    intro n β G X Y h₁ h₂ j hj
    cases β
    · simpa using h₂ j hj
    · simp only [if_true]; rw [h₁ j hj, h₂ j hj]
  have hfb : ∀ (n : Nat) (cc : Cursors) (r₁ r₂ : IdxExpr) (X Y : Nat → Bool) (a' b' e' : Bool),
      n ≤ env.recAt cc.records → (∀ j, j < n → X j = Y j) →
      ∀ j, j < n → fbRecs env π cc r₁ r₂ wz X a' b' e' j = Y j := by
    intro n cc r₁ r₂ X Y a' b' e' hn h j hj
    rw [fbRecs_below env π cc r₁ r₂ wz X a' b' e' j (by omega), h j hj]
  have hro : ∀ (n lo : Nat) (X Y : Nat → Bool) (s : Bool), n ≤ lo →
      (∀ j, j < n → X j = Y j) → ∀ j, j < n → readoutRecords X lo wx s j = Y j := by
    intro n lo X Y s hn h j hj
    rw [readoutRecords_below X lo wx s j (by omega), h j hj]
  have hmr : ∀ (n o : Nat) (X Y : Nat → Bool) (m : Bool), n ≤ o →
      (∀ j, j < n → X j = Y j) → ∀ j, j < n → mergedRecords X o m R j = Y j := by
    intro n o X Y m hn h j hj
    rw [mergedRecords_below X o m R j (by omega), h j hj]
  have hR5sel : ∀ (q : ((Unit × Bool) × Bool) × Bool) (r' : Nat → Bool),
      (∀ j, j < o₁ + 6 * R → r' j = R5 q j) →
      parity r' (env.recAt (c₁.selector π).lo) (env.recAt (c₁.selector π).hi) = q.1.1.2 ∧
      parity r' (env.recAt (c₂.selector π).lo) (env.recAt (c₂.selector π).hi) = q.1.2 ∧
      parity r' (env.recAt (c₃.selector π).lo) (env.recAt (c₃.selector π).hi) = q.2 := by
    intro q r' h
    obtain ⟨hl₁, hh₁⟩ := hsel c₁
    obtain ⟨hl₂, hh₂⟩ := hsel c₂
    obtain ⟨hl₃, hh₃⟩ := hsel c₃
    rw [← ho₁] at hl₁ hh₁
    refine ⟨?_, ?_, ?_⟩
    · rw [hl₁, hh₁, par_keep (r := mergedRecords tr o₁ q.1.1.2 R) (fun j hj ↦ ?_)]
      · exact final_pair_parity tr o₁ q.1.1.2 R hR
      · rw [h j (by omega), hR5]
        exact hmr (o₁ + 2 * R) _ _ _ _ (by rw [ho₃]; omega)
          (hmr (o₁ + 2 * R) _ _ _ _ (by rw [ho₂]) (fun _ _ ↦ rfl)) j hj
    · rw [hl₂, hh₂, par_keep (r := mergedRecords (mergedRecords tr o₁ q.1.1.2 R)
        (env.recAt c₂.records) q.1.2 R) (fun j hj ↦ ?_)]
      · exact final_pair_parity _ _ q.1.2 R hR
      · rw [h j (by rw [ho₂] at hj; omega), hR5]
        exact hmr (env.recAt c₂.records + 2 * R) _ _ _ _ (by rw [ho₃, ho₂]; omega) (fun _ _ ↦ rfl) j hj
    · rw [hl₃, hh₃, par_keep (r := R5 q) (fun j hj ↦ h j (by rw [ho₃] at hj; omega))]
      exact final_pair_parity _ _ q.2 R hR
  have hro3 : ∀ (X : Nat → Bool) (s₁ s₂ s₃ : Bool),
      parity (readoutRecords (readoutRecords (readoutRecords X (env.recAt (c₄.readoutBand wx).lo)
          wx s₁) (env.recAt (c₅.readoutBand wx).lo) wx s₂) (env.recAt (c₆.readoutBand wx).lo) wx s₃)
          (env.recAt (c₄.readoutBand wx).lo) (env.recAt (c₄.readoutBand wx).hi) = s₁ ∧
      parity (readoutRecords (readoutRecords (readoutRecords X (env.recAt (c₄.readoutBand wx).lo)
          wx s₁) (env.recAt (c₅.readoutBand wx).lo) wx s₂) (env.recAt (c₆.readoutBand wx).lo) wx s₃)
          (env.recAt (c₅.readoutBand wx).lo) (env.recAt (c₅.readoutBand wx).hi) = s₂ ∧
      parity (readoutRecords (readoutRecords (readoutRecords X (env.recAt (c₄.readoutBand wx).lo)
          wx s₁) (env.recAt (c₅.readoutBand wx).lo) wx s₂) (env.recAt (c₆.readoutBand wx).lo) wx s₃)
          (env.recAt (c₆.readoutBand wx).lo) (env.recAt (c₆.readoutBand wx).hi) = s₃ := by
    intro X s₁ s₂ s₃
    refine ⟨?_, ?_, ?_⟩
    · rw [par_keep (r := readoutRecords X (env.recAt (c₄.readoutBand wx).lo) wx s₁)
        (hro _ _ _ _ _ (by rw [hhi₆, hlo₈]; omega) (hro _ _ _ _ _ (by rw [hhi₆, hlo₇])
          (fun _ _ ↦ rfl))), hhi₆, ← hlo₆]
      exact readoutRecords_parity _ _ wx s₁ hwx0
    · rw [par_keep (r := readoutRecords (readoutRecords X (env.recAt (c₄.readoutBand wx).lo) wx s₁)
        (env.recAt (c₅.readoutBand wx).lo) wx s₂)
        (hro _ _ _ _ _ (by rw [hhi₇, hlo₈]) (fun _ _ ↦ rfl)), hhi₇,
        show o₁ + 6 * R + 2 * wx = env.recAt (c₅.readoutBand wx).lo + wx by rw [hlo₇]; omega]
      exact readoutRecords_parity _ _ wx s₂ hwx0
    · rw [hhi₈, show o₁ + 6 * R + 3 * wx = env.recAt (c₆.readoutBand wx).lo + wx by
        rw [hlo₈]; omega]
      exact readoutRecords_parity _ _ wx s₃ hwx0
  have hro3k : ∀ (n : Nat) (X Y : Nat → Bool) (s₁ s₂ s₃ : Bool), n ≤ o₁ + 6 * R →
      (∀ j, j < n → X j = Y j) → ∀ j, j < n →
      readoutRecords (readoutRecords (readoutRecords X (env.recAt (c₄.readoutBand wx).lo)
          wx s₁) (env.recAt (c₅.readoutBand wx).lo) wx s₂) (env.recAt (c₆.readoutBand wx).lo) wx s₃ j =
        Y j := by
    intro n X Y s₁ s₂ s₃ hn h
    exact hro _ _ _ _ _ (by rw [hlo₈]; omega) (hro _ _ _ _ _ (by rw [hlo₇]; omega)
      (hro _ _ _ _ _ (by rw [hlo₆]; exact hn) h))
  /- §7. The stages. -/
  simp only [← andThen_assoc', Kernel.apply_andThen]
  set ρ₁ : Density lw := prepW lw W3
    (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p)) Rx with hρ₁
  have h₂ : mix (((Kernel.relabel id).apply (⟨encoded E Rx, tr, ty, .idle, tsrc⟩ : TState width)).flatMap
      (Kernel.deliver ch).apply) =
      mix ([()].map fun _ ↦ (⟨encodeDensity E.V ρ₁ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ :
        TState width)) := by
    rw [relabel_apply, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil, encoded,
      discardAncilla_tensor, zeroState_trace, one_smul, hact]
    rfl
  obtain ⟨f₃, h₃, e₃⟩ := stage_block E (blockKernel_additive M env _ _ _ _ _)
    (Fusion.zW ya * Fusion.zW xa) (env.recAt c₁.records) π.rounds hmixa [()] _ h₂ (fun _ ↦ ρ₁)
    (fun _ ↦ tr) tsrc (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨f₄, h₄, e₄⟩ := stage_block E (blockKernel_additive M env _ _ _ _ _)
    (Fusion.zW yb * Fusion.zW xb) (env.recAt c₂.records) π.rounds hmixb _ _ h₃ _ _ tsrc e₃
  obtain ⟨f₅, h₅, e₅⟩ := stage_block E (blockKernel_additive M env _ _ _ _ _)
    (Cw * Fusion.zW xc) (env.recAt c₃.records) π.rounds hmixc _ _ h₄ _ _ tsrc e₄
  obtain ⟨f₆, h₆, e₆⟩ := stage_readout E Qa (wireOp lw xa (FormalRV.BQCode.Pauli.X).toMatrix)
    (hM.logical_hermitian _ Qa hQa) hQVa (env.recAt (c₄.readoutBand wx).lo) wx _ _ h₅ _ _ tsrc e₅
  obtain ⟨f₇, h₇, e₇⟩ := stage_readout E Qb (wireOp lw xb (FormalRV.BQCode.Pauli.X).toMatrix)
    (hM.logical_hermitian _ Qb hQb) hQVb (env.recAt (c₅.readoutBand wx).lo) wx _ _ h₆ _ _ tsrc e₆
  obtain ⟨f₈, h₈, e₈⟩ := stage_readout E Qc (wireOp lw xc (FormalRV.BQCode.Pauli.X).toMatrix)
    (hM.logical_hermitian _ Qc hQc) hQVc (env.recAt (c₆.readoutBand wx).lo) wx _ _ h₇ _ _ tsrc e₇
  obtain ⟨f₉, h₉, e₉⟩ := stage_frame E env (c₄.readoutBand wx) Fa (Fusion.zW ya) hFVa _ _ h₈ _ _
    tsrc e₈ csx (fun i _ ↦ (hro3 _ _ _ _).1)
  obtain ⟨f₁₀, h₁₀, e₁₀⟩ := stage_frame E env (c₅.readoutBand wx) Fb (Fusion.zW yb) hFVb _ _ h₉ _ _
    tsrc e₉ csy (fun i _ ↦ (hro3 _ _ _ _).2.1)
  obtain ⟨f₁₁, h₁₁, e₁₁⟩ := stage_frame E env (c₆.readoutBand wx) Fc Cw hFVc _ _
    h₁₀ _ _
    tsrc e₁₀ csz (fun i _ ↦ (hro3 _ _ _ _).2.2)
  obtain ⟨f₁₂, h₁₂, e₁₂⟩ := stage_guard E hKbcA env (c₁.selector π) _ _ hFBbc _ _ h₁₁ _ _ tsrc e₁₁ cma
    (fun i _ ↦ (hR5sel i.1.1.1 _ (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl))).1)
  /- The records the guards read lie below every fused block's cursor. -/
  have h6₇ : o₁ + 6 * R ≤ env.recAt c₇.records := by rw [ho₇]; omega
  have h6₈ : o₁ + 6 * R ≤ env.recAt c₈.records := by omega
  have h6₉ : o₁ + 6 * R ≤ env.recAt c₉.records := by omega
  obtain ⟨f₁₃, h₁₃, e₁₃⟩ := stage_guard E hKacA env (c₂.selector π) _ _ hFBac _ _ h₁₂ _ _ tsrc e₁₂
    (fun i ↦ cmb i.1)
    (fun i _ ↦ (hR5sel i.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
      (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl)))).2.1)
  obtain ⟨f₁₄, h₁₄, e₁₄⟩ := stage_guard E hKabA env (c₃.selector π) _ _ hFBab _ _ h₁₃ _ _ tsrc e₁₃
    (fun i ↦ cmc i.1.1)
    (fun i _ ↦ (hR5sel i.1.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ h6₈ (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
        (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl))))).2.2)
  obtain ⟨f₁₅, h₁₅, e₁₅⟩ := stage_gframe E env (c₁.selector π) (c₂.selector π) Hc Cw
    hHVc _ _ h₁₄ _ _ tsrc e₁₄ (fun i ↦ cma i.1.1.1) (fun i ↦ cmb i.1.1.1)
    (fun i _ ↦ (hR5sel i.1.1.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₇ _ _ _ _ _ _ _ h6₇ (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ h6₈ (fun _ _ ↦ rfl))
        (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
          (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl)))))).1) (fun i _ ↦ (hR5sel i.1.1.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₇ _ _ _ _ _ _ _ h6₇ (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ h6₈ (fun _ _ ↦ rfl))
        (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
          (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl)))))).2.1)
  obtain ⟨f₁₆, h₁₆, e₁₆⟩ := stage_gframe E env (c₁.selector π) (c₃.selector π) Hb (Fusion.zW yb)
    hHVb _ _ h₁₅ _ _ tsrc e₁₅ (fun i ↦ cma i.1.1.1) (fun i ↦ cmc i.1.1.1)
    (fun i _ ↦ (hR5sel i.1.1.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₇ _ _ _ _ _ _ _ h6₇ (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ h6₈ (fun _ _ ↦ rfl))
        (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
          (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl)))))).1) (fun i _ ↦ (hR5sel i.1.1.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₇ _ _ _ _ _ _ _ h6₇ (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ h6₈ (fun _ _ ↦ rfl))
        (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
          (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl)))))).2.2)
  obtain ⟨f₁₇, h₁₇, e₁₇⟩ := stage_gframe E env (c₂.selector π) (c₃.selector π) Ha (Fusion.zW ya)
    hHVa _ _ h₁₆ _ _ tsrc e₁₆ (fun i ↦ cmb i.1.1.1) (fun i ↦ cmc i.1.1.1)
    (fun i _ ↦ (hR5sel i.1.1.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₇ _ _ _ _ _ _ _ h6₇ (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ h6₈ (fun _ _ ↦ rfl))
        (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
          (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl)))))).2.1) (fun i _ ↦ (hR5sel i.1.1.1.1.1.1 _ (hite _ _ _ _ _ (hfb _ c₇ _ _ _ _ _ _ _ h6₇ (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ h6₈ (fun _ _ ↦ rfl))
        (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ h6₉ (fun _ _ ↦ rfl))
          (hro3k _ _ _ _ _ _ le_rfl (fun _ _ ↦ rfl)))))).2.2)
  refine ⟨f₁₇, h₁₇, fun j hj ↦ ?_⟩
  obtain ⟨hq₁₇, hr₁₇, hs₁₇, hz₁₇⟩ := e₁₇ j hj
  refine ⟨hs₁₇, hz₁₇, fun i hi ↦ ?_, _, hq₁₇, fun ω hfix hdead ↦ ?_⟩
  · rw [hr₁₇]
    have hbase : ∀ q : ((Unit × Bool) × Bool) × Bool, ∀ i', i' < o₁ → R5 q i' = tr i' := by
      intro q i' hi'
      rw [hR5]
      exact hmr _ _ _ _ _ (by rw [ho₃]; omega) (hmr _ _ _ _ _ (by rw [ho₂]; omega)
        (hmr _ _ _ _ _ le_rfl (fun _ _ ↦ rfl))) i' hi'
    exact hite _ _ _ _ _ (hfb _ c₇ _ _ _ _ _ _ _ (by rw [ho₇]; omega) (fun _ _ ↦ rfl))
      (hite _ _ _ _ _ (hfb _ c₈ _ _ _ _ _ _ _ (by omega) (fun _ _ ↦ rfl))
        (hite _ _ _ _ _ (hfb _ c₉ _ _ _ _ _ _ _ (by omega) (fun _ _ ↦ rfl))
          (hro3k _ _ _ _ _ _ (by omega) (hbase _)))) i hi
  · subst hCw
    have hla : ω.Lifts (Fusion.zW ya) (Fusion.zW ya) := ω.lifts_wireOp (hfix ya.val ya.isLt had) _
    have hlb : ω.Lifts (Fusion.zW yb) (Fusion.zW yb) := ω.lifts_wireOp (hfix yb.val yb.isLt hbd) _
    have hlc : ω.Lifts (Fusion.kW c.lkind yc) (Fusion.kW c.lkind yc) :=
      Fusion.lifts_kW c.lkind (hfix yc.val yc.isLt hcd)
    have hge : ∀ i : Nat, ancWire dc k b₀ 0 ≤ ancWire dc k (b₀ + i) 0 := by
      intro i; rw [hanc]; simp only [ancWire]; omega
    have hdxa : ω.src xa = none := hdead xa (by rw [hxa']; exact hge 0)
    have hdxb : ω.src xb = none := hdead xb (by rw [hxb']; exact hge 1)
    have hdxc : ω.src xc = none := hdead xc (by rw [hxc']; exact hge 2)
    have hlog : ∀ (cc : Cursors) (r₁ r₂ : IdxExpr) (w : Nat),
        env.eval (cc.fused₄ π r₁ r₂ w).logical = env.eval cc.logical + 1 := by
      intro cc r₁ r₂ w
      simp only [Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
        Env.eval_add, Env.eval_lit]
    have hl7 : env.frame.logical + env.eval c₇.logical = b₀ + 3 := by
      simp only [hc₇, hc₆, hc₅, hc₄, hc₃, hc₂, hc₁, Cursors.advance, Env.eval_add, Env.eval_lit, hb₀]
      omega
    have hl8 : env.frame.logical + env.eval c₈.logical = b₀ + 4 := by
      rw [hc₈, hlog]; omega
    have hl9 : env.frame.logical + env.eval c₉.logical = b₀ + 5 := by
      rw [hc₉, hlog, ← Nat.add_assoc, hl8]
    have hdab : ω.src ⟨ancWire dc k (env.frame.logical + env.eval c₇.logical) 0, hxab⟩ = none :=
      hdead _ (by show ancWire dc k b₀ 0 ≤ ancWire dc k (env.frame.logical + env.eval c₇.logical) 0
                  rw [hl7]; exact hge 3)
    have hdac : ω.src ⟨ancWire dc k (env.frame.logical + env.eval c₈.logical) 0, hxac⟩ = none :=
      hdead _ (by show ancWire dc k b₀ 0 ≤ ancWire dc k (env.frame.logical + env.eval c₈.logical) 0
                  rw [hl8]; exact hge 4)
    have hdbc : ω.src ⟨ancWire dc k (env.frame.logical + env.eval c₉.logical) 0, hxbc⟩ = none :=
      hdead _ (by show ancWire dc k b₀ 0 ≤ ancWire dc k (env.frame.logical + env.eval c₉.logical) 0
                  rw [hl9]; exact hge 5)
    beta_reduce
    simp only [csx, csy, csz, cma, cmb, cmc]
    rw [view_frameIf hla, view_frameIf hlb, view_frameIf hlc,
      view_fix (lifts_cz hla hlb) hdab, view_fix (lifts_cz hla hlc) hdac,
      view_fix (lifts_cz hlb hlc) hdbc, hρ₁,
      view_tele_kW hkc hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz hW3inj rfl rfl
        rfl hdxa hdxb hdxc (hfix ya.val ya.isLt had) (hfix yb.val yb.isLt hbd)
        (hfix yc.val yc.isLt hcd)]
    exact act_chain (Fusion.tri_kW hkc hab hac hbc) _ _ _ _

end chain

end FormalRV.Compile.Passes.Layout
