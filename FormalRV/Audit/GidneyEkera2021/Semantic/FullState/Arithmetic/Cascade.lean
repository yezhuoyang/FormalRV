import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulAcc

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `cxCascade` (leaf) and `accYSwapG` (from three `cxCascade` rows)

The cascade xors a strided control register into a strided target register; the swap is three
cascades. Both rows are stated with the shared strided words `getRegS`/`xorRegS`, at every stride
the `requires` admits. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.BQAlgo
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open GEWordContract

qparmspec_def newCC from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "cxCascade"

qparmspec_def newSW from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "accYSwapG"

theorem new_getRegS_lookup : newDefs.find? (fun p => p.1 == "getRegS") =
    some ("getRegS", { params := ["z", "base", "stride", "n"], body := getRegSBody }) := rfl

theorem new_xorRegS_lookup : newDefs.find? (fun p => p.1 == "xorRegS") =
    some ("xorRegS", { params := ["z", "base", "stride", "n", "v"], body := xorRegSBody }) := rfl

/-! ### The two strided `requires`, one shape -/

/-- `0 < cS ∧ 0 < tS ∧ (∀ i < n . c_i < dim ∧ t_i < dim) ∧ (∀ i < n . ∀ j < n . c_i ≠ t_j)` -/
def stridedReq (nN cSN cBN tSN tBN : String) : SProp' :=
  .and (.cmp .lt (.lit 0) (.var cSN))
    (.and (.cmp .lt (.lit 0) (.var tSN))
      (.and (.allLt "i" (.var nN)
          (.and (.cmp .lt ((SExpr.var cBN).add ((SExpr.var cSN).mul (.var "i"))) (.var "dim"))
            (.cmp .lt ((SExpr.var tBN).add ((SExpr.var tSN).mul (.var "i"))) (.var "dim"))))
        (.allLt "i" (.var nN) (.allLt "j" (.var nN)
          (.cmp .ne ((SExpr.var cBN).add ((SExpr.var cSN).mul (.var "i")))
            ((SExpr.var tBN).add ((SExpr.var tSN).mul (.var "j"))))))))

structure StridedGeom (dim n cB cS tB tS : Nat) : Prop where
  cS_pos : 0 < cS
  tS_pos : 0 < tS
  fit : ∀ i, i < n → cB + cS * i < dim ∧ tB + tS * i < dim
  sep : ∀ i j, i < n → j < n → cB + cS * i ≠ tB + tS * j

abbrev stridedBinds (nN cSN cBN tSN tBN : String) (dim n cS cB tS tB : Nat) :
    List (String × Nat) :=
  [("dim", dim), (nN, n), (cSN, cS), (cBN, cB), (tSN, tS), (tBN, tB)]

theorem strided_geom (F : Nat) (c : Ctx) {nN cSN cBN tSN tBN : String}
    {dim n cS cB tS tB : Nat} (hc : Binds c (stridedBinds nN cSN cBN tSN tBN dim n cS cB tS tB))
    (hi : ∀ p ∈ stridedBinds nN cSN cBN tSN tBN dim n cS cB tS tB, p.1 ≠ "i")
    (hj : ∀ p ∈ stridedBinds nN cSN cBN tSN tBN dim n cS cB tS tB, p.1 ≠ "j")
    (hr : SProp'.holds newDefs F c (stridedReq nN cSN cBN tSN tBN)) :
    StridedGeom dim n cB cS tB tS := by
  obtain ⟨h1, h2, hfit, hsep⟩ := hr
  have vn := valN_var newDefs F c _ _ (hc.get nN n)
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get cSN cS)) h1,
    lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get tSN tS)) h2,
    fun i hin ↦ ?_, fun i j hin hjn ↦ ?_⟩
  · obtain ⟨e1, e2⟩ := hfit i (by rw [valN_toN vn]; exact hin)
    have hci := hc.bind "i" hi (i : ℂ)
    exact ⟨lt_of_holds _ _ _ _ _ _ _
        (aff_value _ _ _ _ _ _ _ _ _ (hci.get cBN cB) (hci.get cSN cS) (lk_top _ _ _))
        (valN_var _ _ _ _ _ (hci.get "dim" dim)) e1,
      lt_of_holds _ _ _ _ _ _ _
        (aff_value _ _ _ _ _ _ _ _ _ (hci.get tBN tB) (hci.get tSN tS) (lk_top _ _ _))
        (valN_var _ _ _ _ _ (hci.get "dim" dim)) e2⟩
  · have hci := hc.bind "i" hi (i : ℂ)
    have e := hsep i (by rw [valN_toN vn]; exact hin) j
      (by rw [valN_toN (valN_var _ _ _ _ _ (hci.get nN n))]; exact hjn)
    have hcj := hci.bind "j" hj (j : ℂ)
    exact ne_of_holds _ _ _ _ _ _ _
      (aff_value _ _ _ _ _ _ _ _ _ (hcj.get cBN cB) (hcj.get cSN cS)
        (lk_ne _ (by decide) (lk_top _ _ _)))
      (aff_value _ _ _ _ _ _ _ _ _ (hcj.get tBN tB) (hcj.get tSN tS) (lk_top _ _ _)) e

theorem strided_req (F : Nat) (c : Ctx) {nN cSN cBN tSN tBN : String}
    {dim n cS cB tS tB : Nat} (hc : Binds c (stridedBinds nN cSN cBN tSN tBN dim n cS cB tS tB))
    (hi : ∀ p ∈ stridedBinds nN cSN cBN tSN tBN dim n cS cB tS tB, p.1 ≠ "i")
    (hj : ∀ p ∈ stridedBinds nN cSN cBN tSN tBN dim n cS cB tS tB, p.1 ≠ "j")
    (G : StridedGeom dim n cB cS tB tS) :
    SProp'.holds newDefs F c (stridedReq nN cSN cBN tSN tBN) := by
  have vn := valN_var newDefs F c _ _ (hc.get nN n)
  refine ⟨holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get cSN cS)) G.cS_pos,
    holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get tSN tS)) G.tS_pos,
    fun i hin ↦ ?_, fun i hin j hjn ↦ ?_⟩
  · rw [valN_toN vn] at hin
    have hci := hc.bind "i" hi (i : ℂ)
    exact ⟨holds_lt _ _ _ _ _ _ _
        (aff_value _ _ _ _ _ _ _ _ _ (hci.get cBN cB) (hci.get cSN cS) (lk_top _ _ _))
        (valN_var _ _ _ _ _ (hci.get "dim" dim)) (G.fit i hin).1,
      holds_lt _ _ _ _ _ _ _
        (aff_value _ _ _ _ _ _ _ _ _ (hci.get tBN tB) (hci.get tSN tS) (lk_top _ _ _))
        (valN_var _ _ _ _ _ (hci.get "dim" dim)) (G.fit i hin).2⟩
  · rw [valN_toN vn] at hin
    have hci := hc.bind "i" hi (i : ℂ)
    rw [valN_toN (valN_var _ _ _ _ _ (hci.get nN n))] at hjn
    have hcj := hci.bind "j" hj (j : ℂ)
    exact holds_ne _ _ _ _ _ _ _
      (aff_value _ _ _ _ _ _ _ _ _ (hcj.get cBN cB) (hcj.get cSN cS)
        (lk_ne _ (by decide) (lk_top _ _ _)))
      (aff_value _ _ _ _ _ _ _ _ _ (hcj.get tBN tB) (hcj.get tSN tS) (lk_top _ _ _))
      (G.sep i j hin hjn)

/-! ### The cascade's word arithmetic -/

theorem cx_gate_bits (c t w q : Nat) :
    Gate.applyNat (Gate.CX c t) (Nat.testBit w) q =
      (if w.testBit c then w ^^^ 2 ^ t else w).testBit q := by
  show update (Nat.testBit w) t (xor (Nat.testBit w t) (Nat.testBit w c)) q = _
  by_cases hq : q = t
  · subst hq
    rw [FormalRV.Framework.update_eq]
    cases hc : w.testBit c <;> simp [xor_pow_bit]
  · rw [FormalRV.Framework.update_neq _ _ _ _ hq]
    cases hc : w.testBit c <;> simp [xor_pow_bit, Ne.symm hq]

/-- trip `k` of the cascade, as a word map -/
def ccStep (cB cS tB tS k w : Nat) : Nat :=
  if w.testBit (cB + cS * k) then w ^^^ 2 ^ (tB + tS * k) else w

theorem ccStep_eq (cB cS tB tS k w : Nat) :
    ccStep cB cS tB tS k w = if w.testBit (cB + cS * k) then w ^^^ 2 ^ (tB + tS * k) else w :=
  rfl

/-- the flips of the first `m` trips that land on wire `q` -/
def ccHit (cB cS tB tS z q m : Nat) : Bool :=
  (List.range m).foldl (fun b i ↦ xor b (decide (q = tB + tS * i) && z.testBit (cB + cS * i)))
    false

theorem ccHit_succ (cB cS tB tS z q m : Nat) :
    ccHit cB cS tB tS z q (m + 1) =
      xor (ccHit cB cS tB tS z q m) (decide (q = tB + tS * m) && z.testBit (cB + cS * m)) := by
  simp only [ccHit, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ccHit_off {cB cS tB tS z q : Nat} : ∀ m, (∀ i, i < m → q ≠ tB + tS * i) →
    ccHit cB cS tB tS z q m = false := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    rw [ccHit_succ, ih (fun i hi ↦ h i (by omega)), decide_eq_false (h m (by omega)),
      Bool.false_and, Bool.xor_false]

theorem ccHit_iff {cB cS tB tS : Nat} (hts : 0 < tS) (z q : Nat) : ∀ m,
    ccHit cB cS tB tS z q m = true ↔
      ∃ i, i < m ∧ q = tB + tS * i ∧ z.testBit (cB + cS * i) = true := by
  intro m
  induction m with
  | zero => simp [ccHit]
  | succ m ih =>
    rw [ccHit_succ]
    by_cases hq : q = tB + tS * m
    · have hnone : ccHit cB cS tB tS z q m = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨i, hi, he, _⟩ := ih.mp h
        have := Nat.eq_of_mul_eq_mul_left hts (show tS * m = tS * i by omega)
        omega
      rw [hnone, decide_eq_true hq, Bool.true_and, Bool.false_xor]
      constructor
      · intro h; exact ⟨m, by omega, hq, h⟩
      · rintro ⟨i, hi, he, hb⟩
        have := Nat.eq_of_mul_eq_mul_left hts (show tS * m = tS * i by omega)
        subst this
        exact hb
    · rw [decide_eq_false hq, Bool.false_and, Bool.xor_false, ih]
      constructor
      · rintro ⟨i, hi, he, hb⟩; exact ⟨i, by omega, he, hb⟩
      · rintro ⟨i, hi, he, hb⟩
        refine ⟨i, ?_, he, hb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h
        · subst h; exact absurd he hq

theorem cc_fold_hit {n cB cS tB tS : Nat}
    (hsep : ∀ i j, i < n → j < n → cB + cS * i ≠ tB + tS * j) (z : Nat) :
    ∀ m, m ≤ n → ∀ q, (foldWord (ccStep cB cS tB tS) m z).testBit q =
      xor (z.testBit q) (ccHit cB cS tB tS z q m) := by
  intro m
  induction m with
  | zero =>
    intro _ q
    show z.testBit q = xor (z.testBit q) false
    rw [Bool.xor_false]
  | succ m ih =>
    intro hm q
    have hc : (foldWord (ccStep cB cS tB tS) m z).testBit (cB + cS * m) =
        z.testBit (cB + cS * m) := by
      rw [ih (by omega), ccHit_off m (fun i hi he ↦ hsep m i (by omega) (by omega) he),
        Bool.xor_false]
    rw [foldWord_succ, ccHit_succ, ccStep_eq, hc]
    cases hz : z.testBit (cB + cS * m)
    · rw [if_neg Bool.false_ne_true, Bool.and_false, Bool.xor_false]
      exact ih (by omega) q
    · rw [if_pos rfl, xor_pow_bit, ih (by omega) q, Bool.and_true,
        show decide (tB + tS * m = q) = decide (q = tB + tS * m) from decide_eq_decide.mpr eq_comm,
        Bool.xor_assoc]

theorem xorRegSN_getRegSN_bit {n cB cS tB tS : Nat} (hts : 0 < tS) (z q : Nat) :
    (xorRegSN z tB tS n (getRegSN z cB cS n)).testBit q =
      xor (z.testBit q) (ccHit cB cS tB tS z q n) := by
  unfold xorRegSN
  rw [testBit_natXor]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [testBit_maskN n tB tS _ hts (fun k ↦ bitN_lt_two _ k), ccHit_iff hts]
  constructor
  · rintro ⟨k, hk, he, hb⟩
    refine ⟨k, hk, he, ?_⟩
    have := bitN_eq_one (getRegSN z cB cS n) k
    rw [hb, testBit_getRegSN, decide_eq_true hk, Bool.true_and] at this
    simpa using this.symm
  · rintro ⟨k, hk, he, hb⟩
    refine ⟨k, hk, he, ?_⟩
    have := bitN_eq_one (getRegSN z cB cS n) k
    rw [testBit_getRegSN, decide_eq_true hk, Bool.true_and, hb] at this
    simpa using this

theorem cc_fold_eq {n cB cS tB tS : Nat} (hts : 0 < tS)
    (hsep : ∀ i j, i < n → j < n → cB + cS * i ≠ tB + tS * j) (z : Nat) :
    foldWord (ccStep cB cS tB tS) n z = xorRegSN z tB tS n (getRegSN z cB cS n) :=
  Nat.eq_of_testBit_eq fun q ↦ by rw [cc_fold_hit hsep z n le_rfl q, xorRegSN_getRegSN_bit hts]

/-! ### The `cxCascade` leaf -/

noncomputable def ccCom (dim n cB cS tB tS : Nat) : BaseCom dim :=
  (List.range n).foldl
    (fun acc k ↦ Com.useq acc (gateCom dim (Gate.CX (cB + cS * k) (tB + tS * k)))) Com.cskip

/-- the parsed `cxCascade` call at any strides -/
theorem cc_lower (dim n cS cB tS tB G : Nat) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (G + 3) env
      (Circ.call "cxCascade" [GExpr.lit n, GExpr.lit cS, GExpr.lit cB, GExpr.lit tS,
        GExpr.lit tB] MapExpr.idM)).toBaseCom aenv dim venv 0 = some (ccCom dim n cB cS tB tS) := by
  have h : elabAt geGadgets aenv (G + 3) env
      (Circ.call "cxCascade" [GExpr.lit n, GExpr.lit cS, GExpr.lit cB, GExpr.lit tS,
        GExpr.lit tB] MapExpr.idM) =
      unrollAsc (fun i ↦ elabAt geGadgets aenv (G + 1) (("i", 0 + i) :: env)
        (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit cS) (GExpr.var "i")))
          (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit tS) (GExpr.var "i"))))) (n - 0) := rfl
  rw [h, Nat.sub_zero]
  apply toBaseCom_unrollAsc aenv dim venv 0 _
    (fun k ↦ gateCom dim (Gate.CX (cB + cS * k) (tB + tS * k)))
  intro k
  show some (Com.embedU (BaseUCom.CNOT (0 + (cB + cS * (0 + k))) (0 + (tB + tS * (0 + k))))) = _
  simp only [Nat.zero_add]
  rfl

theorem cc_pairAction {dim n cB cS tB tS : Nat} (G : StridedGeom dim n cB cS tB tS) :
    PairAction (ccCom dim n cB cS tB tS) id
      (fun z ↦ word dim (xorRegSN z tB tS n (getRegSN z cB cS n))) := by
  have hloop := PairAction.range (fun k ↦ gateCom dim (Gate.CX (cB + cS * k) (tB + tS * k)))
    (ccStep cB cS tB tS) n
    (fun k hk ↦ gate_pairAction dim (Gate.CX (cB + cS * k) (tB + tS * k))
      ⟨(G.fit k hk).1, (G.fit k hk).2, G.sep k k hk hk⟩ _ (fun z q _ ↦ cx_gate_bits _ _ z q))
    (fun k z hk hz ↦ by
      unfold ccStep
      split
      · exact xor_pow_lt hz (G.fit k hk).2
      · exact hz)
  exact hloop.congr (fun z _ ↦ by rw [cc_fold_eq G.tS_pos G.sep])

def ccE : SExpr :=
  .app "xorRegS" [.var "z", .var "tBase", .var "tStride", .var "n",
    .app "getRegS" [.var "z", .var "cBase", .var "cStride", .var "n"]]

theorem cc_binders : newCC.binders = [("α", none)] := rfl
theorem cc_assumes : newCC.assumes = some { ket := fullKet (.var "z") } := rfl
theorem cc_ensures : newCC.ensures = some { ket := fullKet ccE } := rfl
theorem cc_requires : newCC.requires =
    stridedReq "n" "cStride" "cBase" "tStride" "tBase" := rfl

abbrev ccBinds (dim n cS cB tS tB : Nat) : List (String × Nat) :=
  stridedBinds "n" "cStride" "cBase" "tStride" "tBase" dim n cS cB tS tB

theorem cc_Q (F : Nat) (c : Ctx) {dim n cS cB tS tB : Nat}
    (hc : Binds c (ccBinds dim n cS cB tS tB)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) ccE =
      (xorRegSN z tB tS n (getRegSN z cB cS n) : ℂ) := by
  have h := hc.word (by simp) g z
  have vz := fun fu ↦ valN_var newDefs fu _ _ _ (wordVar c g z)
  exact xorRegS_value newDefs new_bit_lookup new_xorRegS_lookup (F + 1) _ _ _ _ _ _
    z tB tS n _ (vz _) (valN_var _ _ _ _ _ (h.get "tBase" tB))
    (valN_var _ _ _ _ _ (h.get "tStride" tS)) (valN_var _ _ _ _ _ (h.get "n" n))
    (getRegS_value newDefs new_bit_lookup new_getRegS_lookup F _ _ _ _ _ z cB cS n (vz _)
      (valN_var _ _ _ _ _ (h.get "cBase" cB)) (valN_var _ _ _ _ _ (h.get "cStride" cS))
      (valN_var _ _ _ _ _ (h.get "n" n)))

/-- ★ The new full-state `cxCascade` row, from the leaf's own gates, at every stride. -/
theorem cc_block (F dim n cS cB tS tB : Nat) (c : Ctx) (hc : Binds c (ccBinds dim n cS cB tS tB)) :
    Block newCC newDefs (F + 3) c dim (ccCom dim n cB cS tB tS) := by
  apply block_of_pairAction newCC newDefs (F + 3) dim c _ (.var "z") ccE id
    (fun z ↦ xorRegSN z tB tS n (getRegSN z cB cS n)) cc_binders cc_assumes cc_ensures
    (hc.get "dim" dim) (cpc_P _ c) (cc_Q F c hc)
  intro g hreq
  rw [cc_requires] at hreq
  exact cc_pairAction (strided_geom _ _ (hc.amp g) (by simp) (by simp) hreq)

/-- ★ The parsed `cxCascade` call meets its full-state row. -/
theorem cc_parsedCall (F G dim n cS cB tS tB : Nat) (c : Ctx)
    (hc : Binds c (ccBinds dim n cS cB tS tB)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 3) env
        (Circ.call "cxCascade" [GExpr.lit n, GExpr.lit cS, GExpr.lit cB, GExpr.lit tS,
          GExpr.lit tB] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newCC newDefs (F + 3) c dim C :=
  ⟨_, cc_lower dim n cS cB tS tB G aenv env venv, cc_block F dim n cS cB tS tB c hc⟩

/-- the `cxCascade` row's action, read from the row alone -/
theorem cc_rowAction (F dim n cS cB tS tB : Nat) (c : Ctx)
    (hc : Binds c (ccBinds dim n cS cB tS tB)) (G : StridedGeom dim n cB cS tB tS)
    (C : BaseCom dim) (hrow : Block newCC newDefs (F + 3) c dim C) :
    PairAction C id (fun z ↦ word dim (xorRegSN z tB tS n (getRegSN z cB cS n))) :=
  pairAction_of_block newCC newDefs (F + 3) dim c C (.var "z") ccE id _ cc_binders cc_assumes
    cc_ensures (hc.get "dim" dim) (cpc_P _ c) (cc_Q F c hc)
    (fun g ↦ by rw [cc_requires]; exact strided_req _ _ (hc.amp g) (by simp) (by simp) G) hrow

/-! ### `accYSwapG` from three cascade rows -/

def swapBody : SExpr :=
  .app "xorRegS"
    [.app "xorRegS" [.var "z", .var "aBase", .var "aStride", .var "n",
        SExpr.xor (.app "getRegS" [.var "z", .var "aBase", .var "aStride", .var "n"])
          (.app "getRegS" [.var "z", .var "yBase", .var "yStride", .var "n"])],
      .var "yBase", .var "yStride", .var "n",
      SExpr.xor (.app "getRegS" [.var "z", .var "aBase", .var "aStride", .var "n"])
        (.app "getRegS" [.var "z", .var "yBase", .var "yStride", .var "n"])]

def swapParams : List String := ["z", "aBase", "aStride", "yBase", "yStride", "n"]

theorem new_swap_lookup : newDefs.find? (fun p => p.1 == "swapRegS") =
    some ("swapRegS", { params := swapParams, body := swapBody }) := rfl

/-- the swap word: both registers xor their difference -/
def swapRegSN (z aB aS yB yS n : Nat) : Nat :=
  xorRegSN (xorRegSN z aB aS n (Nat.xor (getRegSN z aB aS n) (getRegSN z yB yS n))) yB yS n
    (Nat.xor (getRegSN z aB aS n) (getRegSN z yB yS n))

theorem swapBody_value (F : Nat) (c' : Ctx) {z aB aS yB yS n : Nat}
    (hz : c'.lookupVar "z" = (z : ℂ)) (haB : c'.lookupVar "aBase" = (aB : ℂ))
    (haS : c'.lookupVar "aStride" = (aS : ℂ)) (hyB : c'.lookupVar "yBase" = (yB : ℂ))
    (hyS : c'.lookupVar "yStride" = (yS : ℂ)) (hn : c'.lookupVar "n" = (n : ℂ)) :
    SExpr.evalF newDefs (F + 4) c' swapBody = (swapRegSN z aB aS yB yS n : ℂ) := by
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x h
  have gA := fun fu ↦ getRegS_value newDefs new_bit_lookup new_getRegS_lookup fu c' _ _ _ _
    z aB aS n (v _ _ hz _) (v _ _ haB _) (v _ _ haS _) (v _ _ hn _)
  have gY := fun fu ↦ getRegS_value newDefs new_bit_lookup new_getRegS_lookup fu c' _ _ _ _
    z yB yS n (v _ _ hz _) (v _ _ hyB _) (v _ _ hyS _) (v _ _ hn _)
  have inner := xorRegS_value newDefs new_bit_lookup new_xorRegS_lookup (F + 1) c' _ _ _ _ _
    z aB aS n _ (v _ _ hz _) (v _ _ haB _) (v _ _ haS _) (v _ _ hn _)
    (valN_xor _ _ _ _ _ _ _ (gA F) (gY F))
  exact xorRegS_value newDefs new_bit_lookup new_xorRegS_lookup (F + 2) c' _ _ _ _ _
    _ yB yS n _ inner (v _ _ hyB _) (v _ _ hyS _) (v _ _ hn _)
    (valN_xor _ _ _ _ _ _ _ (gA (F + 1)) (gY (F + 1)))

/-- ★ three cascades are the swap, as strided register arithmetic -/
theorem swap_word {n aB aS yB yS : Nat} (haS : 0 < aS) (hyS : 0 < yS)
    (hsep : ∀ i j, i < n → j < n → aB + aS * i ≠ yB + yS * j) (z : Nat) :
    xorRegSN
        (xorRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) aB aS n
          (getRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) yB yS n))
        yB yS n
        (getRegSN (xorRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) aB aS n
          (getRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) yB yS n)) aB aS n) =
      swapRegSN z aB aS yB yS n := by
  have ya : ∀ j, j < n → ∀ i, i < n → yB + yS * j ≠ aB + aS * i :=
    fun j hj i hi h ↦ hsep i j hi hj h.symm
  apply Nat.eq_of_testBit_eq
  intro q
  unfold swapRegSN
  by_cases hA : ∃ i, i < n ∧ q = aB + aS * i
  · obtain ⟨i, hi, rfl⟩ := hA
    have hoffY : ∀ j, j < n → aB + aS * i ≠ yB + yS * j := fun j hj ↦ hsep i j hi hj
    simp only [xorRegSN_off hyS hoffY, xorRegSN_at haS hi, xorRegSN_at hyS hi,
      testBit_getRegSN, testBit_natXor, decide_eq_true hi, Bool.true_and]
    cases z.testBit (aB + aS * i) <;> cases z.testBit (yB + yS * i) <;> rfl
  by_cases hY : ∃ j, j < n ∧ q = yB + yS * j
  · obtain ⟨j, hj, rfl⟩ := hY
    have hoffA : ∀ i, i < n → yB + yS * j ≠ aB + aS * i := ya j hj
    simp only [xorRegSN_at hyS hj, xorRegSN_at haS hj, xorRegSN_off haS hoffA,
      xorRegSN_off hyS (fun j' hj' ↦ hsep j j' hj hj'), testBit_getRegSN, testBit_natXor,
      decide_eq_true hj, Bool.true_and]
    cases z.testBit (aB + aS * j) <;> cases z.testBit (yB + yS * j) <;> rfl
  · push_neg at hA hY
    simp only [xorRegSN_off hyS hY, xorRegSN_off haS hA]

/-- ★★ **`accYSwapG` FROM THREE `cxCascade` ROWS.** -/
theorem sw_parsedCall (F dim bits aB aS yB yS : Nat) (c : Ctx)
    (hc : Binds c (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim bits aS aB yS yB))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 6) env
        (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit aB, GExpr.lit aS, GExpr.lit yB,
          GExpr.lit yS] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newSW newDefs (F + 5) c dim C := by
  have h1 : Binds (bindCtx c (ccBinds dim bits aS aB yS yB)) (ccBinds dim bits aS aB yS yB) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (ccBinds dim bits yS yB aS aB)) (ccBinds dim bits yS yB aS aB) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := cc_parsedCall F (F + 1) dim bits aS aB yS yB _ h1 aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := cc_parsedCall F F dim bits yS yB aS aB _ h2 aenv env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := cc_parsedCall F F dim bits aS aB yS yB _ h1 aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 6) env
        (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit aB, GExpr.lit aS, GExpr.lit yB,
          GExpr.lit yS] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 4) env
            (Circ.call "cxCascade" [GExpr.lit bits, GExpr.lit aS, GExpr.lit aB, GExpr.lit yS,
              GExpr.lit yB] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 3) env
              (Circ.call "cxCascade" [GExpr.lit bits, GExpr.lit yS, GExpr.lit yB, GExpr.lit aS,
                GExpr.lit aB] MapExpr.idM))
            (elabAt geGadgets aenv (F + 3) env
              (Circ.call "cxCascade" [GExpr.lit bits, GExpr.lit aS, GExpr.lit aB, GExpr.lit yS,
                GExpr.lit yB] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairAction newSW newDefs (F + 5) dim c _ (.var "z")
      (.app "swapRegS" [.var "z", .var "aBase", .var "aStride", .var "yBase", .var "yStride",
        .var "bits"]) id (fun z ↦ swapRegSN z aB aS yB yS bits) rfl rfl rfl (hc.get "dim" dim)
      (cpc_P _ c)
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        rw [evalF_app_any newDefs (F + 4) _ "swapRegS" "swapRegS" _ _ new_swap_lookup]
        apply swapBody_value <;>
          simp [Ctx.lookupVar, swapParams, valN_var _ _ _ _ _ (wordVar c g z),
            valN_var _ _ _ _ _ (h.get "aBase" aB), valN_var _ _ _ _ _ (h.get "aStride" aS),
            valN_var _ _ _ _ _ (h.get "yBase" yB), valN_var _ _ _ _ _ (h.get "yStride" yS),
            valN_var _ _ _ _ _ (h.get "bits" bits)])
    intro g hreq
    have G : StridedGeom dim bits aB aS yB yS :=
      strided_geom _ _ (hc.amp g) (by simp) (by simp) hreq
    have Gr : StridedGeom dim bits yB yS aB aS :=
      ⟨G.tS_pos, G.cS_pos, fun i hi ↦ ⟨(G.fit i hi).2, (G.fit i hi).1⟩,
        fun i j hi hj h ↦ G.sep j i hj hi h.symm⟩
    have p1 := cc_rowAction F dim bits aS aB yS yB _ h1 G C₁ hr₁
    have p2 := cc_rowAction F dim bits yS yB aS aB _ h2 Gr C₂ hr₂
    have p3 := cc_rowAction F dim bits aS aB yS yB _ h1 G C₃ hr₃
    have hb : ∀ w, w < 2 ^ dim → ∀ v, xorRegSN w yB yS bits v < 2 ^ dim ∧
        xorRegSN w aB aS bits v < 2 ^ dim := fun w hw v ↦
      ⟨xorRegSN_lt G.tS_pos hw (fun i hi ↦ (G.fit i hi).2),
        xorRegSN_lt G.cS_pos hw (fun i hi ↦ (G.fit i hi).1)⟩
    have h23 := PairAction.seq (inp₂ := id)
      (fun z ↦ xorRegSN z aB aS bits (getRegSN z yB yS bits)) p2 p3 (fun z hz ↦ (hb z hz _).2)
    have h := PairAction.seq (inp₂ := id)
      (fun z ↦ xorRegSN z yB yS bits (getRegSN z aB aS bits)) p1 h23 (fun z hz ↦ (hb z hz _).1)
    exact h.congr (fun z _ ↦ by
      beta_reduce
      rw [swap_word G.cS_pos G.tS_pos G.sep])

/-- the `accYSwapG` row's action, read from the row alone -/
theorem sw_rowAction (F dim bits aB aS yB yS : Nat) (c : Ctx)
    (hc : Binds c (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim bits aS aB yS yB))
    (G : StridedGeom dim bits aB aS yB yS) (C : BaseCom dim)
    (hrow : Block newSW newDefs (F + 5) c dim C) :
    PairAction C id (fun z ↦ word dim (swapRegSN z aB aS yB yS bits)) :=
  pairAction_of_block newSW newDefs (F + 5) dim c C (.var "z")
    (.app "swapRegS" [.var "z", .var "aBase", .var "aStride", .var "yBase", .var "yStride",
      .var "bits"]) id _ rfl rfl rfl (hc.get "dim" dim) (cpc_P _ c)
    (fun g z ↦ by
      have h := hc.word (by simp) g z
      rw [evalF_app_any newDefs (F + 4) _ "swapRegS" "swapRegS" _ _ new_swap_lookup]
      apply swapBody_value <;>
        simp [Ctx.lookupVar, swapParams, valN_var _ _ _ _ _ (wordVar c g z),
          valN_var _ _ _ _ _ (h.get "aBase" aB), valN_var _ _ _ _ _ (h.get "aStride" aS),
          valN_var _ _ _ _ _ (h.get "yBase" yB), valN_var _ _ _ _ _ (h.get "yStride" yS),
          valN_var _ _ _ _ _ (h.get "bits" bits)])
    (fun g ↦ strided_req _ _ (hc.amp g) (by simp) (by simp) G) hrow

#verify_clean cc_parsedCall
#verify_clean cc_rowAction
#verify_clean sw_parsedCall
#verify_clean sw_rowAction

end GEFullStatePilot
