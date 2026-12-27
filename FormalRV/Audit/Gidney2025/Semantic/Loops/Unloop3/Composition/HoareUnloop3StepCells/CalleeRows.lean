import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells.Geometry

/-!
# `gUnloop3Step`: the callee rows as cells triples

The callee rows read as cells triples: the cascade row of copies and uncopies (`copy_cells`), the
lookup row (`lookup_mem`), the add-back block of copy, conditional add and release
(`addback_cells`), the four flag statements on basis states (`flag_dance`), the comparator row at
its placement (`cmp_cells`) and the readout row. The parsed subtraction and readout assertions are
consumed on the mixed subtraction output, and the actual calls composed through them
(`mx_readout_after_lookup`, `mx_readout_after_copies`).
-/

open FormalRV.Audit.Gidney2025.HoareLoop3CopyContract (copyC)

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets gU3SReq)
open HoareUnloop3StepLowering
open HoareTailRow (triple_lists satCells_append_iff triple_of_blockAt)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder BigOperators

/-! ## §3 The callee rows, as cells triples -/

/-! ### the cascade row (copies and uncopies) -/

theorem cascade_geometry (v : String → Nat) (h : Layout v) (high : Bool) :
    HoareCascadeContract.Geometry (HoareLoop3CopyContract.values v high) := by
  have := h.dlog_res; have := h.res_help; have := h.help_addr; have := h.addr_pp
  have := h.pp_dim
  have hg := geo v h
  have h1 : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have h2 : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  cases high <;>
    refine ⟨by change 0 < 3; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  all_goals simp [HoareLoop3CopyContract.values]
  all_goals intros; omega

theorem cellsD_eq (v : String → Nat) (x y : Nat) :
    HoareCascadeCells.cells (HoareLoop3CopyContract.values v true) x y = winD v x ++ addrHi v y :=
  rfl
theorem cellsR_eq (v : String → Nat) (x y : Nat) :
    HoareCascadeCells.cells (HoareLoop3CopyContract.values v false) x y =
      winR v x ++ addrLo v y := rfl

/-- the copy ROW (`cxCascade`'s parsed block, `HoareCascadeContract.block`) read at a Dirac
amplitude: the target half of the address is XORed with the window -/
theorem copy_cells (v : String → Nat) (h : Layout v) (c : Ctx) (high : Bool) (x y : Nat)
    (hx : x < 2 ^ v "w3") (hy : y < 2 ^ v "w3") :
    Triple (satCells (v "dim") (HoareCascadeCells.cells (HoareLoop3CopyContract.values v high) x y))
      (copyC v high)
      (satCells (v "dim") (HoareCascadeCells.cells (HoareLoop3CopyContract.values v high) x
        (xorNN (v "w3") y x))) := by
  have hb := HoareCascadeContract.block 0 c (HoareLoop3CopyContract.values v high)
  unfold Block at hb
  rw [SemanticProof.cc_binders] at hb
  exact HoareCascadeCells.source_cells 0 c (HoareLoop3CopyContract.values v high)
    (cascade_geometry v h high) x y hx hy _
    (fun α ↦ hb α ((HoareCascadeContract.geometry_iff _
        { c with amps := ("α", α) :: c.amps }
        (HoareLoop3CopyContract.values v high)).mpr (cascade_geometry v h high)))

/-- the linear forms of the window separations -/
theorem windows (v : String → Nat) (h : Layout v) :
    v "dlogBase" + 3 * (v "j" * v "w3") + 3 * v "w3" ≤ v "resBase" ∧
    v "resBase" + 3 * (v "k" * v "w3") + 3 * v "w3" ≤ v "helpBase" ∧
    (0 : ℤ) ≤ (v "j" : ℤ) * (v "w3" : ℤ) ∧ (0 : ℤ) ≤ (v "k" : ℤ) * (v "w3" : ℤ) := by
  have h1 := h.dlog_res; have h2 := h.res_help
  have e1 : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have e2 : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [e1] at h1; rw [e2] at h2
  exact ⟨by omega, by omega, mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩


/-! ### the lookup row -/

theorem lkv_a (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "a" = 2 * v "w3" := rfl
theorem lkv_W (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "W" = v "ell" + 1 := rfl
theorem lkv_posBase (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "posBase" = v "helpBase" := rfl
theorem lkv_posStride (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "posStride" = 3 := rfl
theorem lkv_addrBase (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "addrBase" = v "addrBase" := rfl
theorem lkv_ppBase (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "ppBase" = v "ppBase" := rfl
theorem lkv_cb (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "cb" = cb' := rfl
theorem lkv_dim (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "dim" = v "dim" := rfl

theorem lookup_layout (v : String → Nat) (h : Layout v) (t cb' : Nat)
    (hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb') (hfit : cb' + lkRecords v ≤ v "dim") :
    HoareLookupWriters.Layout (lookupValues v t cb') := by
  have := h.help_addr
  refine ⟨by change 0 < 2 * v "w3"; have := h.w_pos; omega, by change 0 < v "ell" + 1; omega,
    by change 0 < 3; decide, ?_, ?_, ?_, ?_⟩
  · change v "helpBase" + 3 * (v "ell" + 1) ≤ v "addrBase"; omega
  · exact h.addr_pp
  · exact hcb
  · exact hfit

theorem lookup_ctx_arrays (c : Ctx) (v : String → Nat) (t cb' : Nat) (aenv : ArrEnv)
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    ∀ k, (HoareLookupWriters.argumentCtx c (lookupValues v t cb')).lookupArr "Tanf" k =
      (arrAt aenv "Tanf" k : ℂ) := ht


/-- the lookup's cell list, as the row pieces -/
theorem lookup_mem (v : String → Nat) (h : Layout v) (t cb' : Nat)
    (hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb') (hfit : cb' + lkRecords v ≤ v "dim")
    (fresh : Bool) (addr y : Nat) (p : Nat × Bool) :
    p ∈ HoareLookupCells.cells (lookupValues v t cb') fresh addr y ↔
      p ∈ addrC v addr ∨ p ∈ rail0 v y ∨ p ∈ ppZ v ∨
        (fresh = true ∧ p ∈ zeroBandCells cb' (lkRecords v)) := by
  have hl := lookup_layout v h t cb' hcb hfit
  have := h.help_addr; have := h.addr_pp
  have hA (i : Nat) (hi : i < 2 * v "w3") :
      HoareLookupWriters.state (lookupValues v t cb') addr y (v "addrBase" + i) =
        addr.testBit i := by
    simpa only [lkv_addrBase] using! HoareLookupWriters.state_address _ hl addr y i hi
  have hP (i : Nat) (hi : i < v "ell" + 1) :
      HoareLookupWriters.state (lookupValues v t cb') addr y (v "helpBase" + 3 * i) =
        y.testBit i := by
    simpa only [lkv_posBase, lkv_posStride] using!
      HoareLookupWriters.state_position _ hl addr y i hi
  have hZ (q : Nat) (hq : v "ppBase" ≤ q) :
      HoareLookupWriters.state (lookupValues v t cb') addr y q = false :=
    HoareLookupWriters.state_above _ hl addr y q (by simpa only [lkv_ppBase] using! hq)
  cases fresh
  · simp only [HoareLookupCells.cells, List.mem_map, HoareLookupContract.owned,
      Bool.false_eq_true, ite_false, List.append_nil, List.mem_append, strideWires,
      List.mem_range, addrC, rail0, ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, lkv_a, lkv_W,
      lkv_posBase, lkv_posStride, lkv_addrBase, lkv_ppBase, Nat.one_mul, false_and, or_false]
    constructor
    · rintro ⟨q, ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, hi, by rw [hA i hi]⟩
      · exact Or.inr (Or.inl ⟨i, hi, by rw [hP i hi]⟩)
      · exact Or.inr (Or.inr ⟨i, hi, by rw [hZ _ (by omega)]⟩)
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), by rw [hA i hi]⟩
      · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by rw [hP i hi]⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [hZ _ (by omega)]⟩
  · simp only [HoareLookupCells.cells, List.mem_map, HoareLookupContract.owned, ite_true,
      List.mem_append, strideWires, List.mem_range, addrC, rail0, ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      mem_zeroBandCells, lkv_a, lkv_W, lkv_posBase, lkv_posStride, lkv_addrBase, lkv_ppBase,
      lkv_cb, HoareLookupWriters.records, lkRecords, Nat.one_mul, true_and]
    constructor
    · rintro ⟨q, (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, hi, by rw [hA i hi]⟩
      · exact Or.inr (Or.inl ⟨i, hi, by rw [hP i hi]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by rw [hZ _ (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, by rw [hZ _ (by omega)]⟩))
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩)), by rw [hA i hi]⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)), by rw [hP i hi]⟩
      · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by rw [hZ _ (by omega)]⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [hZ _ (by omega)]⟩

/-! ### the subtract / readout pair -/

def subCtx (c : Ctx) (v : String → Nat) (a b : Nat) : Ctx :=
  { c with vars := [("bits", (v "ell" : ℂ)), ("cb", (release v : ℂ)), ("dim", (v "dim" : ℂ)),
    ("a", (a : ℂ)), ("b", (b : ℂ))] ++ c.vars }


/-! ### the add-back block: copy, conditional add, release -/

theorem addback_eq (v : String → Nat) :
    (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
      (fix1Cmd v)))) : BaseCom (v "dim")) =
      HoareModAddBackPlacement.command (v "dim") (v "helpBase") (v "ell") (v "modulus")
        (release v + 2 * v "ell" + 1) (v "ell") := by
  simp only [cxCmd, condAddCmd, hCmd, meas1Cmd, fix1Cmd, flag, fixup,
    HoareModAddBackPlacement.command, ModAddBackRow.releaseCell, ModAddBackRow.flagW,
    Nat.add_assoc]

theorem addback_layout (v : String → Nat) (h : Layout v) :
    HoareModAddBackPlacement.Layout (v "dim") (v "helpBase") (v "ell")
      (release v + 2 * v "ell" + 1) (v "ell") := by
  have hg := geo v h
  have := h.help_addr; have := h.addr_pp; have := h.ell2
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hfit := band_fit v h (fixup v, false)
    ((band_split v h _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [recFix])))))))
  dsimp only at hfit
  unfold fixup at hfit
  exact ⟨by omega, by omega, le_rfl, by omega⟩

/-- the add-back block row (`HoareModAddBackPlacement.sequence`: the copy, the conditional
adder's placed row and the flag release) -/
theorem addback_cells (v : String → Nat) (h : Layout v) (c : Ctx) (b : Nat)
    (hb : b < 2 ^ (v "ell" + 1)) :
    Triple (satCells (v "dim") (flagC v ++ helper v 0 b ++ recAB v ++ recFix v))
      (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (satCells (v "dim") (flagC v ++ helper v 0 (HoareModAddBackChain.result (v "ell")
        (v "modulus") b))) := by
  rw [addback_eq]
  have hs := HoareModAddBackPlacement.sequence (v "dim") (v "helpBase") (v "ell") (v "modulus")
    (release v + 2 * v "ell" + 1) (v "ell") b c (addback_layout v h) hb
  have hL := HoareModAddBackPlacement.input_fit _ _ _ _ _ b (addback_layout v h)
  refine Triple.conseq ?_ ?_ hs
  · intro ρ hρ
    refine satCells_of_sub _ _ _ (fit_app (fit_app (fit_app (flagC_fit v h) (helper_fit v h 0 b))
      (recAB_fit v h)) (recFix_fit v h)) ?_ ρ hρ
    intro p hp
    simp only [HoareModAddBackPlacement.input, HoareModAddBackPlacement.data,
      HoareModAddBackChain.records, flagC, helper, recAB, recFix, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, ModAddBackRow.flagW, flag, fixup] at hp ⊢
    rcases hp with rfl | hp
    · left; simp only [Prod.mk.injEq, and_true]; omega
    · tauto
  · intro ρ hρ
    refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · have := hL (v "helpBase" + ModAddBackRow.flagW (v "ell"), false) List.mem_cons_self
        exact this
      · exact HoareModAddBackPlacement.data_fit _ _ _ _ _ _ (addback_layout v h) p hp
    · intro p hp
      simp only [HoareModAddBackPlacement.output, HoareModAddBackPlacement.data, flagC, helper,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, ModAddBackRow.flagW,
        flag] at hp ⊢
      rcases hp with rfl | hp
      · left; simp only [Prod.mk.injEq, and_true]; omega
      · exact Or.inr hp

/-! ### the four flag statements, on basis states -/

theorem x_pure (dim q : Nat) (hq : q < dim) (f : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.X q) : BaseCom dim) (pureOf dim f) =
      pureOf dim (update f q (!f q)) := by
  show c_eval _ (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [c_eval_x_basis dim q hq f]
  rfl

theorem cif_x_pure (dim r q : Nat) (hr : r < dim) (hq : q < dim) (f : Nat → Bool) :
    c_eval (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip : BaseCom dim) (pureOf dim f) =
      pureOf dim (if f r then update f q (!f q) else f) := by
  rw [FormalRV.QParamSpec.BasisMeasBasis.c_eval_meas_pure dim r hr _ _ f]
  split_ifs
  · exact x_pure dim q hq f
  · exact c_eval_cskip_pure f

/-- `when c[fixup]: X flag ; when c[cb+rOff]: X flag ; measure flag → c[fixup+1] ;
when c[fixup+1]: X flag` resets the flag whatever the two records hold -/
theorem flag_dance (v : String → Nat) (h : Layout v) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < v "dim") (hfl : ∀ p ∈ L, p.1 ≠ flag v)
    (hf2 : ∀ p ∈ L, p.1 ≠ fixup v + 1) :
    Triple (satCells (v "dim") ((flag v, false) :: (fixup v + 1, false) :: L))
      (Com.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (satCells (v "dim") ((flag v, false) :: L)) := by
  have hg := geo v h
  have := h.help_addr; have := h.addr_pp; have := h.ell2; have := h.slot_above
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hfix2 := band_fit v h (fixup v + 1, false)
    ((band_split v h _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        simp [recFix2]))))))))
  have hfix := band_fit v h (fixup v, false)
    ((band_split v h _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [recFix])))))))
  dsimp only at hfix2 hfix
  have hflagd : flag v < v "dim" := by unfold flag; omega
  have hslot : v "cb" + v "rOff" < v "dim" := hg.2.2.2.2.1
  have hne1 : flag v ≠ fixup v := by unfold flag fixup; omega
  have hne2 : flag v ≠ fixup v + 1 := by unfold flag fixup; omega
  have hne3 : flag v ≠ v "cb" + v "rOff" := by unfold flag; omega
  have hne4 : fixup v + 1 ≠ v "cb" + v "rOff" := by
    unfold fixup release bandWidth at *; omega
  have hne5 : fixup v + 1 ≠ fixup v := by omega
  apply triple_of_basis_support
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hflagd
    · exact hfix2
    · exact hL p hp
  intro f hf
  change satCells (v "dim") _ (c_eval _ (pureOf (v "dim") f))
  have hflag0 : f (flag v) = false := hf _ List.mem_cons_self
  have hslot0 : f (fixup v + 1) = false := hf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [c_eval_useq]
  rw [fix1Cmd, cif_x_pure _ _ _ hfix hflagd, fixPCmd, cif_x_pure _ _ _ hslot hflagd, meas2Cmd,
    cif_x_pure _ _ _ hflagd hfix2, fix2Cmd, cif_x_pure _ _ _ hfix2 hflagd]
  apply satCells_outerOf _ (fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hflagd
    · exact hL p hp)
  all_goals
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only
      split_ifs <;> simp_all [update_apply]
    · have h1 := hfl p hp
      have h2 := hf2 p hp
      have h0 := hf p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      split_ifs <;> simp [update_apply, h1, h2, h0]


/-! ### the comparator row at its placement, read at one basis label (its `ensures` carries a
`±1` sign the projector does not see; the row is `HoareCompareCoherent.placed` at
`base := helpBase`) -/

/-- `cellStep_of_coherent_blockAt` with a unit-modulus scalar on the ensures vector: the
projector `ψ ψᴴ` does not see it -/
theorem cellStep_of_coherent_blockAt_phase {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {pre post : Assertion}
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (f g : Nat → Bool) (s : ℂ) (hs : s * star s = 1)
    (hpre : Ket.toVec de fuel c dim pre.ket = f_to_vec dim f)
    (hpost : Ket.toVec de fuel c dim post.ket = s • f_to_vec dim g)
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hcover : ∀ q, q < dim → q ∈ Ket.wires de fuel c pre.ket → (q, f q) ∈ L)
    (hkeep : ∀ p ∈ M, p.1 ∈ Ket.wires de fuel c post.ket)
    (houtput : ∀ p ∈ M, g p.1 = p.2)
    (hrow : BlockAt b de fuel c dim C) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support C L M hL
  intro a ha
  have hin := satisfiesKetStab_basis_of_agrees de fuel dim c pre.ket a f hpre
    (fun q hq hw ↦ ha (q, f q) (hcover q hq hw))
  have hout := hrow (outerOf dim a a) (by
    simpa only [AssertionHolds, postHolds, hA, hpk] using! hin)
  have hout' : satisfiesKetStab de fuel c dim post.ket (c_eval C (outerOf dim a a)) := by
    simpa only [AssertionHolds, postHolds, hE, hqk] using! hout
  unfold satisfiesKetStab at hout'
  rw [hpost] at hout'
  have hsm : (s • f_to_vec dim g) * (s • f_to_vec dim g)ᴴ =
      f_to_vec dim g * (f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul]
  rw [hsm] at hout'
  have hdis : ∀ p ∈ M, ∀ q ∈ restWires dim (Ket.wires de fuel c post.ket), p.1 ≠ q := by
    intro p hp q hq he
    exact (mem_restWires _ _ _ hq).2 (he ▸ hkeep p hp)
  apply satCells_of_forgetRest M _ hM (restWires_lt _ _) hdis _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C _
      (Matrix.posSemidef_self_mul_conjTranspose _))
  change satCells dim M (forgetRest dim (restWires dim (Ket.wires de fuel c post.ket))
    (c_eval C (outerOf dim a a)))
  rw [hout']
  exact satCells_forgetRest M _ hdis _ (satCells_outerOf M hM g g houtput houtput)

/-- the comparator's context: its three scalars and the placement `base` at the helper -/
def cmpCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { vars := [("n", ((v "ell" + 1 : Nat) : ℂ)), ("cb", ((records v + 3 * v "ell" + 3 : Nat) : ℂ)),
      ("dim", (v "dim" : ℂ)), ("base", (v "helpBase" : ℂ))] ++ c.vars,
    arrs := c.arrs, amps := c.amps, regs := c.regs, rbase := c.rbase }

theorem cmp_values (c : Ctx) (v : String → Nat) :
    HoareCompareCoherent.Values (cmpCtx c v) (v "dim") (v "helpBase") (v "ell" + 1)
      (records v + 3 * v "ell" + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cmpCtx, Ctx.lookupVar]

theorem helper_split (v : String → Nat) (r0 r1 : Nat) (p : Nat × Bool) :
    p ∈ helper v r0 r1 ↔ p ∈ rail0 v r0 ∨ p ∈ rail1 v r1 ∨ p ∈ carryZ v := by
  simp only [helper, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells, HoareAddNoCarry.rail,
    rail0, rail1, carryZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, List.mem_map, List.mem_append, List.mem_range,
    Nat.zero_testBit]
  constructor
  · rintro ⟨q, ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, hi, by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact Or.inr (Or.inl ⟨i, hi, by simp only [Prod.mk.injEq, and_true]; omega⟩)
    · exact Or.inr (Or.inr ⟨i, hi, by
        simp only [Prod.mk.injEq, eq_self_iff_true, and_true] <;> omega⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by
        simp only [Prod.mk.injEq, eq_self_iff_true, and_true] <;> omega⟩

/-- the comparator ROW (`gidneyCompare`'s parsed block at its placement,
`HoareCompareCoherent.placed` at the helper offset) read at one basis label: the two operand
rails, the carry rail and the flag are kept, its record band is consumed -/
theorem cmp_cells (v : String → Nat) (h : Layout v) (c : Ctx) (a b : Nat)
    (ha : a < 2 ^ (v "ell" + 1)) (hb : b < 2 ^ (v "ell" + 1)) :
    Triple (satCells (v "dim") (rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v ++ recCmp v))
      (cmpCmd v)
      (satCells (v "dim") (rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v)) := by
  have hg := geo v h
  have := h.help_addr; have := h.addr_pp; have := h.ell2
  have hn : 2 ≤ v "ell" + 1 := by omega
  have hcb : v "helpBase" + (3 * (v "ell" + 1) + 3) ≤ records v + 3 * v "ell" + 3 := by
    unfold records; omega
  have hd : records v + 3 * v "ell" + 3 + (v "ell" + 1) ≤ v "dim" := by
    have := recCmp_fit v h (records v + 3 * v "ell" + 3 + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    dsimp only at this; omega
  have hL : HoareCompareCoherent.LayoutAt (v "dim") (v "helpBase") (v "ell" + 1)
      (records v + 3 * v "ell" + 3) := ⟨hn, hcb, hd⟩
  have hflag : flag v = v "helpBase" + (3 * (v "ell" + 1) + 2) := by unfold flag; omega
  refine HoareCompareCoherent.cells_of_placed 0 (cmpCtx c v) (v "dim") (v "helpBase")
    (v "ell" + 1) (records v + 3 * v "ell" + 3) (cmp_values c v) hL a b ha hb _ _
    (fit_app (fit_app (fit_app (fit_app (rail0_fit v h a) (rail1_fit v h b)) (carryZ_fit v h))
      (flagC_fit v h)) (recCmp_fit v h)) ?_
    (fit_app (fit_app (fit_app (rail0_fit v h a) (rail1_fit v h b)) (carryZ_fit v h))
      (flagC_fit v h)) ?_ ?_ _
    (HoareCompareCoherent.placed 0 (cmpCtx c v) (v "dim") (v "helpBase") (v "ell" + 1)
      (records v + 3 * v "ell" + 3) (cmp_values c v))
  · intro f hf
    have hm : ∀ p ∈ rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v, f p.1 = p.2 :=
      fun p hp ↦ hf p (List.mem_append_left _ hp)
    apply HoareCompareCoherent.lab_of_facts _ _ _ _ a b ha f
    · intro i hi
      exact hm (v "helpBase" + 3 * i, a.testBit i) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩))))
    · intro i hi
      have := hm (v "helpBase" + 1 + 3 * i, b.testBit i) (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩))))
      simpa only [show v "helpBase" + 1 + 3 * i = v "helpBase" + (3 * i + 1) by omega] using! this
    · intro i hi
      have := hm (v "helpBase" + 2 + 3 * i, (0 : Nat).testBit i) (List.mem_append_left _
        (List.mem_append_right _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩)))
      simpa only [show v "helpBase" + 2 + 3 * i = v "helpBase" + (3 * i + 2) by omega,
        Nat.zero_testBit] using! this
    · have := hm (flag v, false) (List.mem_append_right _ List.mem_cons_self)
      simpa only [hflag] using! this
    · intro k hk
      exact hf (records v + 3 * v "ell" + 3 + k, false) (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  · intro p hp
    simp only [rail0, rail1, carryZ, flagC, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      List.mem_singleton] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl <;> dsimp only <;> omega
  · intro z _ p hp
    simp only [rail0, rail1, carryZ, flagC, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      List.mem_singleton] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl
    · exact HoareCompareCoherent.lab_rail0 _ _ _ z a b ha i hi
    · dsimp only
      rw [show v "helpBase" + 1 + 3 * i = v "helpBase" + (3 * i + 1) by omega]
      exact HoareCompareCoherent.lab_rail1 _ _ _ z a b ha i hi
    · dsimp only
      rw [show v "helpBase" + 2 + 3 * i = v "helpBase" + (3 * i + 2) by omega,
        HoareCompareCoherent.lab_carry _ _ _ z _ i hi]
      exact (Nat.zero_testBit i).symm
    · dsimp only
      rw [hflag]
      exact HoareCompareCoherent.lab_flag _ _ _ z _


/-! ### the readout row -/

def mxVal (v : String → Nat) (cb' : Nat) : String → Nat
  | "W" => v "ell" + 1
  | "base" => v "helpBase"
  | "stride" => 3
  | "cb" => cb'
  | s => v s

def mxCtx (c : Ctx) (v : String → Nat) (cb' : Nat) : Ctx :=
  { vars := HoareReadoutContracts.names.map (fun s ↦ (s, (mxVal v cb' s : ℂ))) ++ c.vars,
    arrs := c.arrs, amps := c.amps, regs := c.regs, rbase := 0 }

theorem mx_rowctx (c : Ctx) (v : String → Nat) (cb' : Nat) :
    HoareReadoutContracts.RowCtx (mxVal v cb') (mxCtx c v cb') := by
  refine ⟨?_, rfl⟩
  intro name hn
  simp only [HoareReadoutContracts.names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [mxCtx, Ctx.lookupVar, HoareReadoutContracts.names]

theorem mx_geometry (v : String → Nat) (h : Layout v) (cb' : Nat)
    (hcb : v "addrBase" ≤ cb') (hfit : cb' + (v "ell" + 1) ≤ v "dim") :
    HoareReadoutContracts.Geometry (mxVal v cb') := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  refine ⟨show 0 < 3 by decide, ?_, hfit, ?_⟩
  · intro k hk
    show v "helpBase" + 3 * k < v "dim"
    change k < v "ell" + 1 at hk
    omega
  · intro i j hi hj
    show v "helpBase" + 3 * i ≠ cb' + j
    change i < v "ell" + 1 at hi
    omega

/-- the readout ROW (`mxDescending`, `HoareReadoutContracts.mx_support`) at the helper's
rail 0: fresh records clear the rail -/
theorem mx_cells (v : String → Nat) (h : Layout v) (c : Ctx) (cb' : Nat)
    (hcb : v "addrBase" ≤ cb') (hfit : cb' + (v "ell" + 1) ≤ v "dim") :
    Triple (satCells (v "dim") (zeroBandCells cb' (v "ell" + 1)))
      (HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 cb' (v "ell" + 1))
      (satCells (v "dim") (rail0 v 0)) :=
  HoareReadoutContracts.mx_support 0 (mxVal v cb') (mxCtx c v cb') (mx_rowctx c v cb')
    (mx_geometry v h cb' hcb hfit)


/-- The retained physical address determines the table word measured by either readout. -/
noncomputable def mxAddress (v : String → Nat) (z : Nat) : Nat :=
  bitWord (fun k ↦ z.testBit (v "addrBase" + k)) (2 * v "w3")

theorem mx_retained_address (v : String → Nat) (h : Layout v) (rec : Nat)
    (hr : v "cb" ≤ rec) (f : Nat → Bool) :
    mxAddress v (ReadoutGraphCaller.canonical
      (ReadoutGraphSemantic.absoluteValues (mxVal v rec)) f) =
      bitWord (fun k ↦ f (v "addrBase" + k)) (2 * v "w3") := by
  apply (bitWord_eq_iff _ _ _ (bitWord_lt _ _)).mpr
  intro k hk
  have ha := h.addr_pp
  have hh := h.help_addr
  have hp := h.pp_top
  have ht := h.top_cb
  have hd := h.rec_dim
  have hf := h.band_top
  have hpb : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans (hp.trans ht)
  have hpd : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.pp_dim
  rw [testBit_bitWord _ _ _ hk]
  change (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 rec (v "ell" + 1)
    0 f) (v "dim")).testBit (v "addrBase" + k) = _
  rw [testBit_bitWord _ _ _ (by omega)]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (fun j hj ↦ by omega) (fun j hj ↦ by omega)

/-- Consume the parsed conditional readout assertions on an address-dependent table family. -/
theorem mx_table_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (rec : Nat) (hr : v "cb" ≤ rec) (hfit : rec + (v "ell" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hf : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3"))).testBit k) :
    c_eval (HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 rec (v "ell" + 1))
      (superOf (v "dim") S α lab) = ∑ m : Fin (2 ^ (v "ell" + 1)),
        (1 / 2 : ℂ) ^ (v "ell" + 1) •
          HoareXReadoutBranches.familyState (v "dim") (v "helpBase") 3 rec
            (v "ell" + 1) S α lab m := by
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v rec)
  let rc := ReadoutGraphSemantic.absoluteContext c (mxVal v rec)
  have hc := ReadoutGraphSemantic.absolute_values c (mxVal v rec)
  have hcb : v "addrBase" ≤ rec := (Nat.le_add_right _ _).trans (h.addr_pp.trans
    ((Nat.le_add_right _ _).trans (h.pp_top.trans (h.top_cb.trans hr))))
  have hg := mx_geometry v h rec hcb hfit
  apply ReadoutGraphCaller.row_on_graph F rc rv hc rfl
    (ReadoutGraphCells.absolute_geometry _ hg) (Nat.zero_le rec) _
    (ReadoutGraphSemantic.state_rows F rc rv hc rfl)
    S α lab (fun z ↦ table (mxAddress v z)) hf
  intro x hx k hk
  rw [mx_retained_address v h rec hr]
  exact hw x hx k hk

open HoareAddNoCarryLabels (addAct final_read final_rest)

open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphChannel (graphKet signedKet)

/-- The existing subtraction-label facts supply the readout input bits. -/
theorem mx_subtracted_inputs (v : String → Nat) (h : Layout v) (rec : Nat)
    (hr : v "cb" ≤ rec) {ι : Type} (S : Finset ι) (lab : ι → Nat → Bool)
    (table : Nat → Nat)
    (hc : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + (3 * k + 2)) = false)
    (hf : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3"))).testBit k) :
    (∀ x ∈ S, ∀ k < v "ell" + 1,
      addAct (v "helpBase") (v "ell" - 1) (lab x) (rec + k) = false) ∧
    (∀ x ∈ S, ∀ k < v "ell" + 1,
      addAct (v "helpBase") (v "ell" - 1) (lab x) (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ addAct (v "helpBase") (v "ell" - 1) (lab x)
        (v "addrBase" + t)) (2 * v "w3"))).testBit k) := by
  have he := h.ell2
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hrec : v "helpBase" + 3 * (v "ell" + 2) ≤ rec :=
    h.help_addr.trans (((Nat.le_add_right _ _).trans h.addr_pp).trans
      ((Nat.le_add_right _ _).trans (h.pp_top.trans (h.top_cb.trans hr))))
  have clean (x : ι) (hx : x ∈ S) (k : Nat) (hk : k ≤ (v "ell" - 1) + 1) :
      lab x (v "helpBase" + 3 * k + 2) = false := by
    simpa only [Nat.add_assoc] using! hc x hx k (by omega)
  constructor
  · intro x hx k hk
    rw [final_rest _ _ _ (clean x hx) (rec + k) (fun j hj ↦ by omega)]
    exact hf x hx k hk
  · intro x hx k hk
    rw [final_read _ _ _ (clean x hx) k (by omega), hw x hx k hk]
    have had : bitWord (fun t ↦ addAct (v "helpBase") (v "ell" - 1)
        (lab x) (v "addrBase" + t)) (2 * v "w3") =
        bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3") := by
      congr 1
      funext t
      exact final_rest _ _ _ (clean x hx) _ (fun j hj ↦ by omega)
    rw [had]

/-- The subtraction postcondition's data labels meet the readout's graph input.
The mixed-state handoff below also admits the actual output using only the
subtraction's parsed postcondition, without specifying its discarded records. -/
theorem mx_subtracted_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (rec : Nat) (hr : v "cb" ≤ rec) (hfit : rec + (v "ell" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hc : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + (3 * k + 2)) = false)
    (hf : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3"))).testBit k) :
    c_eval (HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 rec (v "ell" + 1))
      (superOf (v "dim") S α (fun x ↦ addAct (v "helpBase") (v "ell" - 1) (lab x))) =
        ∑ m : Fin (2 ^ (v "ell" + 1)), (1 / 2 : ℂ) ^ (v "ell" + 1) •
          HoareXReadoutBranches.familyState (v "dim") (v "helpBase") 3 rec
            (v "ell" + 1) S α (fun x ↦ addAct (v "helpBase") (v "ell" - 1) (lab x)) m := by
  have hin := mx_subtracted_inputs v h rec hr S lab table hc hf hw
  exact mx_table_family F c v h rec hr hfit S α
    (fun x ↦ addAct (v "helpBase") (v "ell" - 1) (lab x)) table hin.1 hin.2


/-- Input support required by the parsed subtraction and readout assertions. -/
def mxSubInput (v : String → Nat) (table : Nat → Nat) (lab : Nat → Bool) : Prop :=
  (∀ k < v "ell" + 1, lab (v "helpBase" + (3 * k + 2)) = false) ∧
  (∀ k < v "ell", lab (release v + k) = false) ∧
  (∀ k < v "ell" + 1, lab (release v + v "ell" + k) = false) ∧
  (∀ k < v "ell" + 1, lab (v "helpBase" + 3 * k) =
    (table (bitWord (fun t ↦ lab (v "addrBase" + t)) (2 * v "w3"))).testBit k)

/-- The lookup's retained postcondition admits its actual mixed output to subtraction. -/
theorem mx_input_of_marginal (v : String → Nat) (h : Layout v) (table : Nat → Nat)
    (rs : List Nat) (hrs : ∀ q ∈ rs, v "cb" ≤ q ∧ q < release v)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest (v "dim") rs rho = forgetRest (v "dim") rs (superOf (v "dim") S a lab))
    (hl : ∀ x ∈ S, mxSubInput v table (lab x))
    (i j : Fin (2 ^ v "dim")) (hij : rho i j ≠ 0) :
    mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j) := by
  let L (m : Fin (2 ^ (2 * v "w3"))) :=
    ((rail0 v (table m.val) ++ carryZ v) ++ recSub v) ++ recMx1 v
  have hL (m) : ∀ p ∈ L m, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (rail0_fit v h _) (carryZ_fit v h))
      (recSub_fit v h)) (recMx1_fit v h)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hdim := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.ell2; omega, by simp⟩)
    omega
  have hcorr := ReadoutGraphSupport.correlation_of_marginal (v "dim") (v "addrBase")
    (2 * v "w3") (by omega) rs (fun q hq ↦ (hrs q hq).2.trans_le hrel)
    (by
      intro q hq w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hk
      have := hrs q hq
      omega) rho (superOf (v "dim") S a lab) hpos he L hL
    (by
      intro m p hp' q hq
      have hq' := hrs q hq
      simp only [L, List.mem_append, rail0, carryZ, recSub, recMx1,
        FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;>
        dsimp only <;> omega)
    (by
      intro m
      apply ReadoutGraphSupport.branch_family_cells _ _ _ (by omega) S a lab m _ (hL m)
      intro x hx hxword p hp'
      have hx' := hl x hx
      simp only [L, List.mem_append, rail0, carryZ, recSub, recMx1,
        FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
      · have hw := hx'.2.2.2 k hk
        change _ = (table (ewWord (v "addrBase") (2 * v "w3") (lab x))).testBit k at hw
        rw [hxword] at hw
        exact hw
      · simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          using! hx'.1 k hk
      · exact hx'.2.1 k hk
      · exact hx'.2.2.1 k hk) i j hij
  have conv (z : Fin (2 ^ v "dim"))
      (hz : ∀ p ∈ L ⟨ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") z),
        bitWord_lt _ _⟩, labelOf (v "dim") z p.1 = p.2) :
      mxSubInput v table (labelOf (v "dim") z) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      have hf := hz _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! hf
    · intro k hk
      exact hz _ (List.mem_append_left _ (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
    · intro k hk
      exact hz _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
    · intro k hk
      exact hz _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
  exact ⟨conv i hcorr.1, conv j hcorr.2⟩

#verify_clean mx_input_of_marginal

/-- Read the next input facts from the lookup's output labels, using only its assertion. -/
theorem mx_lookup_post_input (v : String → Nat) (h : Layout v) (tanf table : Nat → Nat)
    (lab : Nat → Bool)
    (hpp : ∀ k < 2 ^ (2 * v "w3"), lab (v "ppBase" + k) = false)
    (hrec : ∀ k < lkRecords v, lab (v "cb" + k) = false)
    (hin : mxSubInput v table lab) :
    mxSubInput v (fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (v "tOff") addr
        (2 ^ (2 * v "w3"))))
      (HoareLookupConsume.familyLabel false (lookupValues v (v "tOff") (v "cb")) tanf
        (HoareLookupConsume.canonical (lookupValues v (v "tOff") (v "cb")) lab)) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let p := HoareLookupConsume.canonical lv lab
  let out := HoareLookupConsume.familyLabel false lv tanf p
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hp.trans ht
  have hend : v "cb" + lkRecords v = release v := by unfold lkRecords release; omega
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.ell2; omega, by simp⟩)
    omega
  have hl := lookup_layout v h (v "tOff") (v "cb") hcb hfit
  have hoff (q : Nat) (hq : q < v "dim")
      (hqp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
      (hpos : ∀ j < v "ell" + 1, q ≠ v "helpBase" + 3 * j) : out q = lab q := by
    exact HoareLookupConsume.canonical_output_off lv hl tanf lab hpp hrec
      q hq hqp hpos
  have haddr : bitWord (fun k ↦ out (v "addrBase" + k)) (2 * v "w3") = p.2.1 := by
    apply bitWord_congr
    intro k hk
    exact hoff _ (by omega) (Or.inl (by omega)) (by intro j hj; omega)
  have hword : ∀ k < v "ell" + 1, p.2.2.testBit k = (table p.2.1).testBit k := by
    intro k hk
    exact (testBit_bitWord _ _ _ hk).trans (hin.2.2.2 k hk)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact (hoff _ (by omega) (Or.inl (by omega)) (by intro j hj; omega)).trans (hin.1 k hk)
  · intro k hk
    have hf := recSub_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    exact (hoff _ hf (Or.inr (by omega)) (by intro j hj; omega)).trans (hin.2.1 k hk)
  · intro k hk
    have hf := recMx1_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    exact (hoff _ hf (Or.inr (by omega)) (by intro j hj; omega)).trans (hin.2.2.1 k hk)
  · intro k hk
    change out (v "helpBase" + 3 * k) = _
    rw [haddr]
    change HoareLookupWriters.label lv p.1 p.2.1
      (xorNN (lv "W") p.2.2 (AnfFold.anfFoldN tanf (lv "a") (lv "W")
        (lv "tOff") p.2.1 (2 ^ lv "a"))) (lv "posBase" + lv "posStride" * k) = _
    rw [HoareLookupWriters.label_position lv hl _ _ _ k hk]
    change (xorNN (v "ell" + 1) p.2.2 _).testBit k =
      (xorNN (v "ell" + 1) (table p.2.1) _).testBit k
    rw [testBit_xorNN p.2.2 _ _ k hk, testBit_xorNN (table p.2.1) _ _ k hk, hword k hk]
    rfl

#verify_clean mx_lookup_post_input


theorem mx_input_of_lookup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hpost : ∀ x ∈ S, mxSubInput v table
      (HoareLookupConsume.familyLabel false (lookupValues v (v "tOff") (v "cb"))
        (arrAt aenv "Tanf")
        (HoareLookupConsume.canonical (lookupValues v (v "tOff") (v "cb")) (lab x))))
    (row : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb"))) :
    ∀ i j : Fin (2 ^ v "dim"),
      c_eval (lookupCmd v aenv (v "tOff") (v "cb")) (superOf (v "dim") S a lab) i j ≠ 0 →
        mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let rs := HoareAddNoCarryCoherent.recs (v "cb") (lkRecords v)
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hend : v "cb" + lkRecords v = release v := by unfold lkRecords release; omega
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.ell2; omega, by simp⟩)
    omega
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := h.pp_top.trans h.top_cb
  have he := HoareLookupConsume.row_on_superposition F (HoareLookupWriters.argumentCtx c lv)
    lv (HoareLookupWriters.argumentCtx_values c lv) (lookup_layout v h _ _ hcb hfit)
    (arrAt aenv "Tanf") ht S a lab hpp hrec rs
    (by
      intro q hlo hhi
      change v "cb" ≤ q at hlo
      change q < v "cb" + lkRecords v at hhi
      exact (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - v "cb", by omega, by omega⟩)
    (lookupCmd v aenv (v "tOff") (v "cb")) row
  exact mx_input_of_marginal v h table rs (by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega) _ (c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)) S a _ he hpost

#verify_clean mx_input_of_lookup

/-- Lift the source postcondition to support of the actual subtraction output. -/
theorem mx_subtraction_graph_entries (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (input : DensityMat (v "dim")) (hpos : input.PosSemidef) (table : Nat → Nat)
    (hin : ∀ i j : Fin (2 ^ v "dim"), input i j ≠ 0 →
      mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j))
    (C : BaseCom (v "dim"))
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") C)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let rho := c_eval C input
    ∀ i j : Fin (2 ^ v "dim"), rho i j ≠ 0 →
      (∀ k < v "ell" + 1, labelOf (v "dim") i (release v + v "ell" + k) = false) ∧
      (∀ k < v "ell" + 1, labelOf (v "dim") i (v "helpBase" + 3 * k) =
        (table (mxAddress v (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)))).testBit k) ∧
      (∀ k < v "ell" + 1, labelOf (v "dim") j (release v + v "ell" + k) = false) ∧
      (∀ k < v "ell" + 1, labelOf (v "dim") j (v "helpBase" + 3 * k) =
        (table (mxAddress v (ReadoutGraphCaller.canonical rv (labelOf (v "dim") j)))).testBit k) :=
    by
  dsimp only
  let readBase := release v + v "ell"
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v readBase)
  let rs := HoareAddNoCarryCoherent.recs (release v) (v "ell")
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hr : v "cb" ≤ readBase := by dsimp [readBase]; omega
  have he := h.ell2
  have hh := h.help_addr
  have ha := h.addr_pp
  have hpt := h.pp_top
  have ht := h.top_cb
  have hrfit : readBase + (v "ell" + 1) ≤ v "dim" := by
    have hf' := recMx1_fit v h (readBase + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    omega
  have hg := mx_geometry v h readBase (by omega) hrfit
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "helpBase")
      (v "ell") (release v) := ⟨by omega, by omega, by dsimp [readBase] at hrfit; omega⟩
  have hm := HoareModAddSubActionConsume.row_on_supported F c _ _ _ _ hv hs input
    (fun i j hij ↦ ⟨⟨(hin i j hij).1.1, (hin i j hij).1.2.1⟩,
      ⟨(hin i j hij).2.1, (hin i j hij).2.2.1⟩⟩) rs
    (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q - release v, by omega, by omega⟩) C row
  have bounds (q : Nat) (hq : q ∈ rs) : release v ≤ q ∧ q < readBase := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    dsimp [readBase]
    omega
  have hins (z : Fin (2 ^ v "dim")) (hz : mxSubInput v table (labelOf (v "dim") z)) :=
    mx_subtracted_inputs v h readBase hr ({z} : Finset (Fin (2 ^ v "dim")))
      (labelOf (v "dim")) table
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using! hz.1)
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using! hz.2.2.1)
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using! hz.2.2.2)
  intro i j hij
  apply ReadoutGraphSupport.graph_entries_of_reference rv
    (ReadoutGraphCells.absolute_geometry _ hg) (v "addrBase") (2 * v "w3") (by
      change v "addrBase" + 2 * v "w3" ≤ v "dim"
      have := h.pp_dim
      omega) rs
    (fun q hq ↦ by have := bounds q hq; change q < v "dim"; omega) ?_ ?_ ?_
    _ (c_eval_psd_preserving C input hpos) _ hm table
    (fun z ↦ table (mxAddress v z)) ?_ ?_ i j hij
  · intro q hq w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hk
    have := bounds q hq
    omega
  · intro q hq k hk
    have := bounds q hq
    change k < v "ell" + 1 at hk
    change v "helpBase" + 3 * k ≠ q
    omega
  · intro q hq k hk
    have := bounds q hq
    change readBase + k ≠ q
    omega
  · intro f
    exact congrArg table (mx_retained_address v h readBase hr f)
  · intro m
    let L := HoareReadoutContracts.dataCells rv (table m.val) ++
      zeroBandCells readBase (v "ell" + 1)
    have hL : ∀ p ∈ L, p.1 < v "dim" := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ReadoutGraphSupport.data_fit rv
          (ReadoutGraphCells.absolute_geometry _ hg) _ p hp
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        omega
    have hlabel (z : Fin (2 ^ v "dim")) (hz : mxSubInput v table (labelOf (v "dim") z))
        (hw : ewWord (v "addrBase") (2 * v "w3")
          (addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") z)) = m.val) :
        ∀ p ∈ L, addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") z) p.1 = p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have he := (hins z hz).2 z (Finset.mem_singleton_self z) k (List.mem_range.mp hk)
        change _ = (table (ewWord (v "addrBase") (2 * v "w3") _)).testBit k at he
        rw [hw] at he
        exact he
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        exact (hins z hz).1 z (Finset.mem_singleton_self z) k hk
    change satCells (v "dim") L (RecordPartition.branch (v "dim") (v "addrBase")
      (2 * v "w3") m (∑ x : Fin (2 ^ v "dim"), ∑ y : Fin (2 ^ v "dim"), input x y •
        outerOf (v "dim") (addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") x))
          (addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") y))))
    simp only [RecordPartition.branch, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    apply satCells_sum
    intro x _
    apply satCells_sum
    intro y _
    by_cases hxy : input x y = 0
    · simp only [hxy, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]
    · apply satCells_smul
      exact ReadoutGraphSupport.branch_pair_cells _ (v "addrBase") (2 * v "w3")
        (by have := h.pp_dim; omega) _ _ m L hL
        (hlabel x (hin x y hxy).1) (hlabel y (hin x y hxy).2)

theorem mx_readout_after_subtraction (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (input : DensityMat (v "dim")) (hpos : input.PosSemidef) (table : Nat → Nat)
    (hin : ∀ i j : Fin (2 ^ v "dim"), input i j ≠ 0 →
      mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j))
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let rho := c_eval (subCmd v) input
    let beta : Nat → ℂ := fun z ↦ (table (mxAddress v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    ∀ m : Fin (2 ^ (v "ell" + 1)),
      RecordPartition.ClassicalOn (v "dim") (release v + v "ell") (v "ell" + 1)
          (c_eval (.useq (subCmd v) (mx1Cmd v)) input) ∧
        RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) m
          (c_eval (.useq (subCmd v) (mx1Cmd v)) input) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "ell" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  dsimp only
  let readBase := release v + v "ell"
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v readBase)
  let rc := ReadoutGraphSemantic.absoluteContext c (mxVal v readBase)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hpt := h.pp_top
  have ht := h.top_cb
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hrfit : readBase + (v "ell" + 1) ≤ v "dim" := by
    have hf' := recMx1_fit v h (readBase + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    omega
  have hg := ReadoutGraphCells.absolute_geometry (mxVal v readBase)
    (mx_geometry v h readBase (by dsimp [readBase]; omega) hrfit)
  have hs := mx_subtraction_graph_entries F c v h hv input hpos table hin (subCmd v) row
  let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
    Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) 1
  have hexp : c_eval (subCmd v) input =
      ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
        c_eval (subCmd v) input ij.1 ij.2 •
          (graphKet rv (fun z ↦ (table (mxAddress v z) : ℂ)) (amp ij.1) *
            (graphKet rv (fun z ↦ (table (mxAddress v z) : ℂ)) (amp ij.2))ᴴ) :=
    ReadoutGraphCaller.graph_pair_expansion rv hg (fun z ↦ table (mxAddress v z))
      (c_eval (subCmd v) input) hs
  intro m
  have hrow := ReadoutGraphSemantic.state_rows F rc rv
    (ReadoutGraphSemantic.absolute_values c (mxVal v readBase)) rfl
  have hm := ReadoutGraphChannel.mixed_graph F rc rv
    (ReadoutGraphSemantic.absolute_values c (mxVal v readBase)) rfl hg (Nat.zero_le _)
    _ hrow (Finset.univ : Finset (Fin (2 ^ v "dim") × Fin (2 ^ v "dim")))
    (fun ij ↦ c_eval (subCmd v) input ij.1 ij.2)
    (fun ij ↦ amp ij.1) (fun ij ↦ amp ij.2)
    (fun z ↦ (table (mxAddress v z) : ℂ)) m
  rw [← hexp] at hm
  exact hm

/-- Compose the three actual calls using their parsed assertions and retained postconditions. -/
theorem mx_readout_after_lookup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
      (superOf (v "dim") S a lab)
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    let command : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (subCmd v) (mx1Cmd v))
    ∀ m : Fin (2 ^ (v "ell" + 1)),
      RecordPartition.ClassicalOn (v "dim") (release v + v "ell") (v "ell" + 1)
          (c_eval command (superOf (v "dim") S a lab)) ∧
        RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) m
          (c_eval command (superOf (v "dim") S a lab)) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "ell" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
  have hpost := fun x hx ↦ mx_lookup_post_input v h (arrAt aenv "Tanf") table
    (lab x) (hpp x hx) (hrec x hx) (hin x hx)
  have hsupport := mx_input_of_lookup F c v h aenv ht S a lab outputTable
    hpp hrec hpost lookupRow
  exact mx_readout_after_subtraction F c v h hv _ (c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)) outputTable hsupport subRow

/-- The actual first five calls, admitted by clean work bits and parsed callee rows. -/
theorem mx_readout_after_copies (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v (fun _ ↦ 0) (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) 0
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let initialCalls : BaseCom (v "dim") := .useq (copyC v true) (.useq (copyC v false)
      (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v)))
    let rho := c_eval initialCalls (superOf (v "dim") S a lab)
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    ∀ m : Fin (2 ^ (v "ell" + 1)),
      RecordPartition.ClassicalOn (v "dim") (release v + v "ell") (v "ell" + 1)
          (c_eval (.useq initialCalls (mx1Cmd v)) (superOf (v "dim") S a lab)) ∧
        RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) m
          (c_eval (.useq initialCalls (mx1Cmd v)) (superOf (v "dim") S a lab)) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "ell" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  let copied := fun x ↦ HoareLoop3CoherentCopies.copied v (lab x)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht' := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have off (x : ι) (q : Nat)
      (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
      copied x q = lab x q := HoareLoop3CoherentCopies.copied_off v (lab x) q hq
  have hpp' : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), copied x (v "ppBase" + k) = false := by
    intro x hx k hk
    rw [off x _ (Or.inr (by omega))]
    exact hpp x hx k hk
  have hrec' : ∀ x ∈ S, ∀ k < lkRecords v, copied x (v "cb" + k) = false := by
    intro x hx k hk
    rw [off x _ (Or.inr (by omega))]
    exact hrec x hx k hk
  have hin' : ∀ x ∈ S, mxSubInput v (fun _ ↦ 0) (copied x) := by
    intro x hx
    obtain ⟨hc, hs, hm, hz⟩ := hin x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [off x _ (Or.inl (by omega))]
      exact hc k hk
    · intro k hk
      rw [off x _ (Or.inr (by omega))]
      exact hs k hk
    · intro k hk
      rw [off x _ (Or.inr (by omega))]
      exact hm k hk
    · intro k hk
      rw [off x _ (Or.inl (by omega))]
      exact hz k hk
  have hc := HoareLoop3CoherentCopies.copies F c v (cascade_geometry v h) S a lab
    (fun high ↦ HoareCascadeContract.block F c (HoareLoop3CopyContract.values v high))
  change c_eval (.useq (copyC v true) (copyC v false))
    (superOf (v "dim") S a lab) = superOf (v "dim") S a copied at hc
  rw [c_eval_useq] at hc
  have hr := mx_readout_after_lookup F c v h hv aenv ht S a copied (fun _ ↦ 0)
    hpp' hrec' hin' lookupRow subRow
  simpa only [c_eval_useq, hc] using! hr

#verify_clean mx_readout_after_copies

#verify_clean mx_subtracted_inputs
#verify_clean mx_subtraction_graph_entries
#verify_clean mx_readout_after_subtraction
#verify_clean mx_readout_after_lookup
#verify_clean mx_subtracted_family

#verify_clean mx_retained_address
#verify_clean mx_table_family


/-! ### the power products, the phase flips, the releases -/


theorem relH_eq (v : String → Nat) (h : Layout v) :
    relHCmd v = PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3")
      (v "ppBase" + 2 ^ v "w3") (records v + 5 * v "ell" + 5 + relW v) PPRelease.lamCZ := by
  have hg := geo v h
  have hcb : records v + 5 * v "ell" + 5 + 2 ^ v "w3" - v "w3" - 1 =
      records v + 5 * v "ell" + 5 + relW v := by unfold relW; omega
  unfold relHCmd
  rw [hcb]


theorem xorNN_cancel (n a b : Nat) (ha : a < 2 ^ n) : xorNN n (xorNN n a b) b = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [testBit_xorNN _ _ _ _ hk, testBit_xorNN _ _ _ _ hk]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  · have hp : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((xorNN_lt _ _ _).trans_le hp),
      Nat.testBit_eq_false_of_lt (ha.trans_le hp)]

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
