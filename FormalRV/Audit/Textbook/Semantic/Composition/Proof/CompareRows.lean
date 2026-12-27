import FormalRV.Audit.Textbook.Semantic.Composition.Proof.PrepAndCondAdd

/-!
# `condSub`, `compareConst` and `ctrlCompare`

`condSub_correct`, a parameterisation of `condAdd`; `compareConst_correct`, whose mathematics is
`CuccaroCompare` (the three bridges, the `cmpGE` value chain, the `CX` statement and the lowering);
and `ctrlCompare_correct`, `compareConst` with a controlled prepare whose effective constant turns
the comparison on or off.
-/

open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §N.14 `condSub` — a row with no proof, only a parameterisation

```
gadget condSub[q: base + 2*bits + 1](bits, base, N, flag):
  condAdd(bits, base, 2^(bits)-N, flag) @ id()
```

`condSub`'s parsed `assumes` is byte-identical to `condAdd`'s, and its `ensures` differs in exactly
one sub-expression: `2^bits - N` where `condAdd` has `cst`.  So the whole row is
`condAdd_shape_correct` at `Ce := 2^bits - N`, plus `condAdd_lower_G` at `C := 2^bits - N` — the
lowering is defeq because `elabAt` literalises the arguments, so the caller's `2^(bits)-N`
expression and the literal `2^bits - N` reduce to the same term in one step.

**This is the general move for a gadget that is another gadget at a different argument**, and the
only reason it works is that the shape lemma was stated over the `cst` slot rather than over
`.var "cst"`.  `0 < N` and `N ≤ 2^bits` (both from `requires`) are what make `2^bits - N < 2^bits`
and what `valN_sub` needs — the truncated subtraction agrees with the ℂ-valued one only there. -/

abbrev csCst : SExpr := SExpr.sub (SExpr.pow (.lit 2) (.var "bits")) (.var "N")

theorem condSub_binders : shCondSubReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

theorem condSub_assumes : shCondSubReq.assumes = some { ket := Ket.w caAssumesW } := rfl

theorem condSub_ensures : shCondSubReq.ensures = some { ket := Ket.w (caEnsuresWG csCst) } := rfl

theorem condSub_lower_G (dim bits B N FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+12) env
        (Circ.call "condSub"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (caPM dim B (2^bits - N) FL bits)
          (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
            (caPM dim B (2^bits - N) FL bits))) :=
  condAdd_lower_G dim bits B (2^bits - N) FL F env venv

theorem condSub_correct (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCondSubReq shDefs F c dim
      (Com.useq (caPM dim B (2^bits - N) FL bits)
        (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
          (caPM dim B (2^bits - N) FL bits))) :=
  condAdd_shape_correct shCondSubReq csCst F c dim bits B (2^bits - N) FL
    condSub_binders condSub_assumes condSub_ensures hnc hbc
    (fun _ _ => valN_sub _ _ _ _ _ (2^bits) N
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)))
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hNc)) hNb)
    hfc (by have := Nat.two_pow_pos bits; omega) hFLout hdim hfd

theorem condSub_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+12) env
            (Circ.call "condSub"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCondSubReq shDefs F c dim Cm := by
  rw [condSub_lower_G] at hC2
  cases hC2
  exact condSub_correct F c dim bits B N FL hnc hbc hNc hfc hN0 hNb hFLout hdim hfd

theorem condSub_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCondSubReq shDefs F c 6
      (Com.useq (caPM 6 0 (2^2 - 3) 5 2)
        (Com.useq (gateCom 6 (cuccaro_n_bit_adder_full 2 0)) (caPM 6 0 (2^2 - 3) 5 2))) :=
  condSub_meets_its_spec F c 6 2 0 3 5 hnc hbc hNc hfc (by omega) (by norm_num)
    (Or.inr (by omega)) (by omega) (by omega) 0 [] [] _ (condSub_lower_G 6 2 0 3 5 0 [] [])

/-! ## §N.15 `compareConst` — the mathematics is in `CuccaroCompare`

```
gadget compareConst[q: base + 2*bits + 1](bits, base, N, flag):
  prepConst(bits, base, 2^(bits)-N) @ id()
  majChain(bits, base) @ id()
  CX(base+2*bits, flag)
  majChainInv(bits, base) @ id()
  prepConst(bits, base, 2^(bits)-N) @ id()
```

`FormalRV/Arithmetic/Cuccaro/CuccaroCompare.lean` defines

    cuccaro_compareConstForwardGate bits q N
      = seq (cuccaro_prepareConstRead bits q (2^bits - N)) (cuccaro_maj_chain bits q)

which is this gadget's first two statements, and proves `cuccaro_compareConstForward_top_carry`:
the wire at `q + 2*bits` holds `decide (N ≤ x)`.  So the row needs no new mathematics — neither the
two's-complement trick nor the carry-out identity.  Three bridges make the fit exact:

* `pcFold_eq_gateCom` — the corpus's `pcCell` fold is `gateCom dim (cuccaro_prepareConstRead …)`.
  `cond` is a `match`, not an `if`: `rw [hb]` on the scrutinee; `ite_eq_left` does not fire.
* `prepareConstRead_involutive` — it is a wall of `X`s, so statement 5 undoes statement 1.
* `prepareConstRead_within` — `gWithin`, so §12d applies to the whole forward gate.

The state chain is four rewrites, and §12d is used twice: the mid-body `CX` writes only `flag`,
which `requires` puts off the block, so it rides through the forward gate and through the
uncompute untouched.  `cuccaro_maj_chain_inv_after_chain_eq_id` then collapses statements 2 and 4,
and involutivity collapses 1 and 5, leaving `update (input) flag (f ⊕ decide (N ≤ u))`.

The obligation's flag value is `f ⊕ cmpGE(u, N)`, and `Nat.testBit (cmpGEN u N) 0` is
`decide (N ≤ u)`: the `define` and the existing theorem meet at the bit, not at the number. -/

/-! ## the three bridges to `CuccaroCompare` -/

theorem prepareConstRead_involutive (bits B C : Nat) (f : BasisFn) :
    Gate.applyNat (cuccaro_prepareConstRead bits B C)
      (Gate.applyNat (cuccaro_prepareConstRead bits B C) f) = f := by
  funext q
  by_cases hq : ∃ j, j < bits ∧ q = B + 2*j + 2
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [cuccaro_prepareConstRead_at_read bits B C j hj,
        cuccaro_prepareConstRead_at_read bits B C j hj]
    cases f (B + 2*j + 2) <;> cases Nat.testBit C j <;> simp
  · push_neg at hq
    rw [cuccaro_prepareConstRead_at_other bits B C q hq,
        cuccaro_prepareConstRead_at_other bits B C q hq]

theorem prepareConstRead_within (lo hi B C : Nat) : ∀ bits : Nat,
    lo ≤ B → B + 2*bits + 1 ≤ hi → gWithin lo hi (cuccaro_prepareConstRead bits B C) := by
  intro bits
  induction bits with
  | zero => intro _ _; trivial
  | succ m ih =>
      intro h1 h2
      refine ⟨ih h1 (by omega), ?_⟩
      unfold cond
      by_cases hb : Nat.testBit C m
      · rw [hb]; exact ⟨by omega, by omega⟩
      · simp only [Bool.not_eq_true] at hb
        rw [hb]; trivial

/-! ## the `cmpGE` value chain -/

def cmpGEN (x y : Nat) : Nat := if y ≤ x then 1 else 0

theorem sh_cmpGE_lookup : shDefs.find? (fun p => p.1 == "cmpGE")
    = some ("cmpGE", { params := ["x","y"],
                       body := SExpr.iteCmp CmpOp.le (.var "y") (.var "x") (.lit 1) (.lit 0) }) :=
  rfl

theorem sh_cmpGE_unfold (F : Nat) (c : Ctx) (X Y : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "cmpGE" [X, Y])
      = SExpr.evalF shDefs F
          { c with vars := [("x", SExpr.evalF shDefs F c X),
                            ("y", SExpr.evalF shDefs F c Y)] ++ c.vars }
          (SExpr.iteCmp CmpOp.le (.var "y") (.var "x") (.lit 1) (.lit 0)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_cmpGE_lookup]
  rfl

theorem sh_cmpGE_value (F : Nat) (c : Ctx) (X Y : SExpr) (x y : Nat)
    (hx : SExpr.evalF shDefs F c X = (x : ℂ))
    (hy : SExpr.evalF shDefs F c Y = (y : ℂ)) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "cmpGE" [X, Y]) = ((cmpGEN x y : Nat) : ℂ) := by
  rw [sh_cmpGE_unfold, hx, hy]
  set c' : Ctx := { c with vars := [("x", (x:ℂ)), ("y", (y:ℂ))] ++ c.vars } with hc'
  refine valN_iteCmp_le shDefs F c' _ _ _ _ y x (cmpGEN x y)
    (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
  · intro h; rw [show cmpGEN x y = 1 by unfold cmpGEN; rw [ite_eq_left h]]; exact evalF_lit_any _ _ _ _
  · intro h; rw [show cmpGEN x y = 0 by unfold cmpGEN; rw [ite_eq_right h]]; exact evalF_lit_any _ _ _ _

theorem testBit_cmpGEN (x y : Nat) : Nat.testBit (cmpGEN x y) 0 = decide (y ≤ x) := by
  unfold cmpGEN
  by_cases h : y ≤ x <;> simp [h]

/-! ## the CX statement -/

def ccAct (B bits FL : Nat) (f : BasisFn) : BasisFn :=
  update f FL (xor (f FL) (f (B + 2*bits)))

theorem ccCX_basis (dim B bits FL : Nat) (hc : B + 2*bits < dim) (ht : FL < dim)
    (hne : B + 2*bits ≠ FL) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL)) (pureOf dim f)
      = pureOf dim (ccAct B bits FL f) :=
  c_eval_cx_basis dim (B + 2*bits) FL hc ht hne f

/-- a bare `CX` at two literal wires — `ccCX_lower` was this at one fixed control. -/
theorem cxLit_lower_G (dim A T F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+1) env
        (Circ.CX (GExpr.lit A) (GExpr.lit T))).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.CNOT A T)) := by
  show some (Com.embedU (BaseUCom.CNOT (0+A) (0+T))) = _
  simp only [Nat.zero_add]

theorem ccCX_lower (dim B bits FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+1) env
        (Circ.CX (GExpr.lit (B + 2*bits)) (GExpr.lit FL))).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL)) :=
  cxLit_lower_G dim (B + 2*bits) FL F env venv

/-! ## The lowering -/

abbrev ccPrep (bits B N : Nat) : Gate := cuccaro_prepareConstRead bits B (2^bits - N)

theorem compareConst_lower_G (dim bits B N FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env
        (Circ.call "compareConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (gateCom dim (ccPrep bits B N))
          (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
            (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
              (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
                (gateCom dim (ccPrep bits B N)))))) := by
  have hpc : ∀ G : Nat,
      (FormalRV.QParam.elabAt shGadgets [] (G+8) env
        (Circ.call "prepConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - N)] MapExpr.idM)).toBaseCom
            [] dim venv 0 = some (gateCom dim (ccPrep bits B N)) := by
    intro G
    rw [prepConst_lower_G dim bits B (2^bits - N) G env venv, pcFold_eq_gateCom]
  show (Circ.seq
          (FormalRV.QParam.elabAt shGadgets [] (F+11) env
            (Circ.call "prepConst"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - N)] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+10) env
              (Circ.call "majChain" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt shGadgets [] (F+9) env
                (Circ.CX (GExpr.lit (B + 2*bits)) (GExpr.lit FL)))
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "majChainInv" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "prepConst"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - N)]
                    MapExpr.idM)))))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _ (hpc (F+3))
    (toBaseCom_seq [] venv 0 _ _ _ _ (majChain_lower_G dim bits B (F+2) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _ (ccCX_lower dim B bits FL (F+8) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _ (majChainInv_lower_G dim bits B F env venv)
          (hpc F))))

/-! ## the pins -/

theorem compareConst_binders : shCompareConstReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

theorem compareConst_assumes : shCompareConstReq.assumes
    = some { ket := Ket.w caAssumesW } := rfl

abbrev ccEnsuresW : Writer :=
  (((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE (.var "u") caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE (SExpr.xor (.var "f") (SExpr.app "cmpGE" [.var "u", .var "N"]))
      (Band.one Space.q (.var "flag")))

theorem compareConst_ensures : shCompareConstReq.ensures
    = some { ket := Ket.w ccEnsuresW } := rfl

/-! ## The row -/

set_option maxHeartbeats 4000000 in
theorem compareConst_correct (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCompareConstReq shDefs (F+1) c dim
      (Com.useq (gateCom dim (ccPrep bits B N))
        (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
          (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
            (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
              (gateCom dim (ccPrep bits B N)))))) := by
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B N) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - N) bits (le_refl B) (by omega)
  have hMw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMIw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hPwt : Gate.WellTyped dim (ccPrep bits B N) :=
    cuccaro_prepareConstRead_wellTyped bits B (2^bits - N) dim (by omega)
  have hMwt : Gate.WellTyped dim (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_wellTyped bits B dim (by omega)
  have hMIwt : Gate.WellTyped dim (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_wellTyped bits B dim (by omega)
  refine specTriple_of_basis_relabel shCompareConstReq shDefs (F+1) c dim _ _ _
    (fun c' => Gate.applyNat (ccPrep bits B N)
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B N)
                (basisOf shDefs (F+1) c' caAssumesW (fun _ => false)))))))
    compareConst_assumes compareConst_ensures rfl rfl ?_
  rw [compareConst_binders]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hb : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "base") = (B : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hbc)
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
  have hNe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "N") = (N : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hNc)
  have hFLe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "flag") = (FL : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hfc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hfv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs (F+1) c _ _ 2 bits (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hs0 := condAdd_basisOf (F+1) cc B bits FL ju jf (hb _) (hn _) (hu _) (hfv _) (hFLe _) hjuN
  -- the four steps
  have hcx : ccAct B bits FL
      (update (Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
        (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0))
      = update (Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (N ≤ ju))) := by
    unfold ccAct
    rw [update_eq, update_neq _ _ _ _ (show B + 2*bits ≠ FL by omega),
        cuccaro_compareConstForward_top_carry bits B N ju hN0 hNb hjuN, update_update]
  have hchain : Gate.applyNat (ccPrep bits B N)
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B N)
                (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0))))))
      = update (cuccaro_input_F B false 0 ju) FL
          (xor (Nat.testBit jf 0) (decide (N ≤ ju))) := by
    rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout,
        applyNat_update_out B (B + 2*bits + 1) _ hMw _ FL _ hFLout]
    rw [show Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B N) (cuccaro_input_F B false 0 ju))
            = Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
                (cuccaro_input_F B false 0 ju) from rfl]
    rw [hcx, applyNat_update_out B (B + 2*bits + 1) _ hMIw _ FL _ hFLout]
    rw [show Gate.applyNat (cuccaro_maj_chain_inv bits B)
              (Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
                (cuccaro_input_F B false 0 ju))
            = Gate.applyNat (ccPrep bits B N) (cuccaro_input_F B false 0 ju) from
          cuccaro_maj_chain_inv_after_chain_eq_id bits B _]
    rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout,
        prepareConstRead_involutive]
  have hV : toN (SExpr.evalF shDefs (F+1) cc
      (SExpr.xor (.var "f") (SExpr.app "cmpGE" [.var "u", .var "N"])))
      = Nat.xor jf (cmpGEN ju N) :=
    valN_toN (valN_xor _ _ _ _ _ jf (cmpGEN ju N) (hfv _)
      (sh_cmpGE_value F cc _ _ ju N (hu _) (hNe _)))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F+1) cc B (hb _),
               wires_one_q shDefs (F+1) cc _ FL (hFLe _),
               wires_ca_odd shDefs (F+1) cc B bits (hb _) (hn _),
               wires_pc shDefs (F+1) cc B bits (hb _) (hn _),
               hV, valN_toN (hu _), List.mem_append] at hp
    simp only [hs0, hchain]
    rcases hp with ((hp | hp) | hp) | hp
    · -- the carry wire
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [update_neq _ _ _ _ (show B ≠ FL by omega)]
        exact cuccaro_input_F_at_c_in B false 0 ju⟩
    · -- the input band, untouched
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ FL by omega)]
      exact cuccaro_input_F_at_b B q.2 false 0 ju
    · -- the workspace band, restored to zero
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ FL by omega),
          cuccaro_input_F_at_a B q.2 false 0 ju]
      simp
    · -- the flag — the whole point of the gadget
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      rw [update_eq]
      show (Nat.testBit jf 0 ^^ decide (N ≤ ju)) = Nat.testBit (jf ^^^ cmpGEN ju N) 0
      rw [Nat.testBit_xor, testBit_cmpGEN]
  · -- the channel: §13, four times
    simp only [hs0]
    exact c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hPwt)
      (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
        (fun h => c_eval_useq_basis _ _ _ _
          (fun k => ccCX_basis dim B bits FL (by omega) hfd (by omega) k)
          (fun k => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt)
            (c_eval_gateCom _ hPwt) k) h) g) _

theorem compareConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+13) env
            (Circ.call "compareConst"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCompareConstReq shDefs (F+1) c dim Cm := by
  rw [compareConst_lower_G] at hC2
  cases hC2
  exact compareConst_correct F c dim bits B N FL hnc hbc hNc hfc hN0 hNb hFLout hdim hfd

theorem compareConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCompareConstReq shDefs (F+1) c 6
      (Com.useq (gateCom 6 (ccPrep 2 0 3))
        (Com.useq (gateCom 6 (cuccaro_maj_chain 2 0))
          (Com.useq (Com.embedU (BaseUCom.CNOT (0 + 2*2) 5))
            (Com.useq (gateCom 6 (cuccaro_maj_chain_inv 2 0))
              (gateCom 6 (ccPrep 2 0 3)))))) :=
  compareConst_meets_its_spec F c 6 2 0 3 5 hnc hbc hNc hfc (by omega) (by norm_num)
    (Or.inr (by omega)) (by omega) (by omega) 0 [] [] _ (compareConst_lower_G 6 2 0 3 5 0 [] [])

/-! ## §N.16 `ctrlCompare` — `compareConst` with the prepare controlled

```
gadget ctrlCompare[q: base + 2*bits + 1](bits, base, cst, ctrl, flag):
  prepMasked(bits, base, 2^(bits)-cst, ctrl) @ id()
  majChain(bits, base) @ id()
  CX(base+2*bits, flag)
  majChainInv(bits, base) @ id()
  prepMasked(bits, base, 2^(bits)-cst, ctrl) @ id()
```

The row needs no case split on the control.  The naive reading is "if `d = 1` compare against
`cst`, else do nothing", i.e. two different circuits and two proofs.  Instead, `pmF_eq_prep` says
the controlled prepare is the uncontrolled `cuccaro_prepareConstRead` at a control-dependent
constant:

    pmF B C ctrl bits g = Gate.applyNat (cuccaro_prepareConstRead bits B (if g ctrl then C else 0)) g

and `(if d then 2^bits - cst else 0) = 2^bits - tcNeff`, where `tcNeff = if d then cst else 2^bits`.
So the same theorem (`cuccaro_compareConstForward_top_carry`) applies to both branches, and the
`d = 0` case comes out as "compare against `2^bits`", which every `u < 2^bits` fails — the intended
no-op.  The only case split left is the two-line `tcNeff_bit`.

`cuccaro_prepareConstRead bits B 0` is a wall of `cond false`, i.e. the identity, so the `d = 0`
instance is the same gate, not a degenerate use of the lemma.

Two off-block wires ride through the block (`ctrl` and `flag`), so §12d's `applyNat_update_out` is
applied eight times, twice per within-block gate.  `update_comm` lets the two updates be reordered
so `update_update` can collapse the flag write. -/

/-! ## `prepMasked`'s fold is `prepareConstRead` at a control-dependent constant -/

theorem pmF_eq_prep (B C CT bits : Nat) (g : BasisFn)
    (hCT : ∀ i, i < bits → CT ≠ B + 2*i + 2) :
    pmF B C CT bits g
      = Gate.applyNat (cuccaro_prepareConstRead bits B (if g CT then C else 0)) g := by
  funext q
  by_cases hq : ∃ j, j < bits ∧ q = B + 2*j + 2
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [pmF_at B C CT bits g j hj hCT,
        cuccaro_prepareConstRead_at_read bits B _ j hj]
    by_cases hg : g CT
    · rw [ite_eq_left hg, hg]; simp
    · simp only [Bool.not_eq_true] at hg
      rw [hg, ite_eq_right (by simp)]
      simp
  · push_neg at hq
    rw [pmF_off B C CT bits g q (fun i hi => hq i hi),
        cuccaro_prepareConstRead_at_other bits B _ q (fun i hi => (hq i hi).symm ∘ Eq.symm)]

/-! ## the effective comparison constant — the control turns the comparison on or off -/

/-- `d = 1` compares against `cst`; `d = 0` compares against `2^bits`, which every `u` in
    range fails.  One expression covers both, so the row needs no case split until the very end. -/
abbrev tcNeff (C bits jd : Nat) : Nat := if Nat.testBit jd 0 then C else 2^bits

theorem tcNeff_pos (C bits jd : Nat) (hC0 : 0 < C) : 0 < tcNeff C bits jd := by
  unfold tcNeff
  by_cases h : Nat.testBit jd 0
  · rw [ite_eq_left h]; exact hC0
  · rw [ite_eq_right h]; exact Nat.two_pow_pos bits

theorem tcNeff_le (C bits jd : Nat) (hCb : C ≤ 2^bits) : tcNeff C bits jd ≤ 2^bits := by
  unfold tcNeff
  by_cases h : Nat.testBit jd 0
  · rw [ite_eq_left h]; exact hCb
  · rw [ite_eq_right h]

theorem tcNeff_sel (C bits jd : Nat) :
    (if Nat.testBit jd 0 then 2^bits - C else 0) = 2^bits - tcNeff C bits jd := by
  unfold tcNeff
  by_cases h : Nat.testBit jd 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; omega

theorem tcNeff_bit (C bits jd ju : Nat) (hjd : jd < 2) (hju : ju < 2^bits) :
    Nat.testBit (jd * cmpGEN ju C) 0 = decide (tcNeff C bits jd ≤ ju) := by
  unfold tcNeff
  interval_cases jd
  · rw [show Nat.testBit 0 0 = false from rfl, ite_eq_right (by simp)]
    simp only [Nat.zero_mul]
    rw [show Nat.testBit 0 0 = false from rfl, eq_comm, decide_eq_false_iff_not]
    omega
  · rw [show Nat.testBit 1 0 = true from rfl, ite_eq_left (by simp), Nat.one_mul, testBit_cmpGEN]

/-! ## the pins -/

abbrev tcCtrl : Writer := Writer.ketE (.var "d") (Band.one Space.q (.var "ctrl"))

abbrev tcAssumesW : Writer := caAssumesW.tensor tcCtrl

abbrev tcEnsuresW : Writer :=
  ((((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE (.var "u") caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE
      (SExpr.xor (.var "f") (SExpr.mul (.var "d") (SExpr.app "cmpGE" [.var "u", .var "cst"])))
      (Band.one Space.q (.var "flag")))).tensor tcCtrl

theorem ctrlCompare_binders : shCtrlCompareReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2)),
       ("d", some (SExpr.lit 2))] := rfl

theorem ctrlCompare_assumes : shCtrlCompareReq.assumes
    = some { ket := Ket.w tcAssumesW } := rfl

theorem ctrlCompare_ensures : shCtrlCompareReq.ensures
    = some { ket := Ket.w tcEnsuresW } := rfl

/-! ## The lowering -/

theorem ctrlCompare_lower_G (dim bits B C CT FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env
        (Circ.call "ctrlCompare"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (caPM dim B (2^bits - C) CT bits)
          (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
            (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
              (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
                (caPM dim B (2^bits - C) CT bits))))) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt shGadgets [] (F+11) env
            (Circ.call "prepMasked"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - C), GExpr.lit CT] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+10) env
              (Circ.call "majChain" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt shGadgets [] (F+9) env
                (Circ.CX (GExpr.lit (B + 2*bits)) (GExpr.lit FL)))
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "majChainInv" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "prepMasked"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - C), GExpr.lit CT]
                    MapExpr.idM)))))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (prepMasked_lower_G dim bits B (2^bits - C) CT (F+3) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _ (majChain_lower_G dim bits B (F+2) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _ (ccCX_lower dim B bits FL (F+8) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _ (majChainInv_lower_G dim bits B F env venv)
          (prepMasked_lower_G dim bits B (2^bits - C) CT F env venv))))

/-! ## The row -/

set_option maxHeartbeats 4000000 in
theorem ctrlCompare_correct (F : Nat) (c : Ctx) (dim bits B C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hCc : c.lookupVar "cst" = (C : ℂ)) (hctc : c.lookupVar "ctrl" = (CT : ℂ))
    (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hC0 : 0 < C) (hCb : C ≤ 2^bits)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim) :
    specTriple shCtrlCompareReq shDefs (F+1) c dim
      (Com.useq (caPM dim B (2^bits - C) CT bits)
        (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
          (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
            (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
              (caPM dim B (2^bits - C) CT bits))))) := by
  have hCTb : ∀ i, i < bits → CT ≠ B + 2*i + 2 := fun i hi => by omega
  have hMw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMIw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMwt : Gate.WellTyped dim (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_wellTyped bits B dim (by omega)
  have hMIwt : Gate.WellTyped dim (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_wellTyped bits B dim (by omega)
  have hpm : ∀ f, c_eval (caPM dim B (2^bits - C) CT bits) (pureOf dim f)
      = pureOf dim (pmF B (2^bits - C) CT bits f) := fun f =>
    c_eval_loop_basis (dim := dim) (pmCell dim 0 B (2^bits - C) CT) (pmAct B (2^bits - C) CT)
      (List.range bits)
      (fun k hk g => pmCell_basis dim B (2^bits - C) CT k
        (by have := List.mem_range.mp hk; omega) hctd
        (by have := hCTb k (List.mem_range.mp hk); omega) g) f
  refine specTriple_of_basis_relabel shCtrlCompareReq shDefs (F+1) c dim _ _ _
    (fun c' => pmF B (2^bits - C) CT bits
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (pmF B (2^bits - C) CT bits
                (basisOf shDefs (F+1) c' tcAssumesW (fun _ => false)))))))
    ctrlCompare_assumes ctrlCompare_ensures rfl rfl ?_
  rw [ctrlCompare_binders]
  intro ju hju jf hjf jd hjd
  set cc := ((c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ)).withVar "d"
    ((jd : Nat) : ℂ) with hccx
  have hb : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "base") = (B : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hbc)
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
  have hCe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "cst") = (C : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hCc)
  have hCTe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "ctrl") = (CT : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hctc)
  have hFLe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "flag") = (FL : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hfc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hfv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hdv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "d") = ((jd : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs (F+1) c _ _ 2 bits (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hjd2 : jd < 2 := by
    simpa [valN_toN (evalF_lit_any shDefs (F+1)
      ((c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ)) 2)] using! hjd
  -- the assumes state: `condAdd`'s, with the control written on top
  have hs0 : basisOf shDefs (F+1) cc tcAssumesW (fun _ => false)
      = update (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0)) CT
          (Nat.testBit jd 0) := by
    show writeBits (Band.wires shDefs (F+1) cc (Band.one Space.q (.var "ctrl")))
          (toN (SExpr.evalF shDefs (F+1) cc (SExpr.var "d")))
          (basisOf shDefs (F+1) cc caAssumesW (fun _ => false)) = _
    rw [wires_one_q shDefs (F+1) cc _ CT (hCTe _), valN_toN (hdv _), writeBits_one,
        condAdd_basisOf (F+1) cc B bits FL ju jf (hb _) (hn _) (hu _) (hfv _) (hFLe _) hjuN]
  have hNeff0 : 0 < tcNeff C bits jd := tcNeff_pos C bits jd hC0
  have hNeffb : tcNeff C bits jd ≤ 2^bits := tcNeff_le C bits jd hCb
  have hPw : gWithin B (B + 2*bits + 1)
      (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd)) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - tcNeff C bits jd) bits
      (le_refl B) (by omega)
  -- Step 1 — the controlled prepare is `prepareConstRead` at the effective constant
  have h1 : pmF B (2^bits - C) CT bits
        (update (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0)) CT
          (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0) := by
    rw [pmF_eq_prep B (2^bits - C) CT bits _ hCTb, update_eq, tcNeff_sel,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout]
  -- Step 2 — the MAJ chain completes the prior design's forward comparator
  have h2 : Gate.applyNat (cuccaro_maj_chain bits B)
        (update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0) := by
    rw [applyNat_update_out B (B + 2*bits + 1) _ hMw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hMw _ FL _ hFLout]
    rfl
  -- Step 3 — the CX reads the top carry onto the flag
  have h3 : ccAct B bits FL
        (update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    unfold ccAct
    rw [update_neq _ _ _ _ hne.symm, update_eq,
        update_neq _ _ _ _ (show B + 2*bits ≠ CT by omega),
        update_neq _ _ _ _ (show B + 2*bits ≠ FL by omega),
        cuccaro_compareConstForward_top_carry bits B (tcNeff C bits jd) ju hNeff0 hNeffb hjuN,
        FormalRV.Framework.update_comm _ CT FL _ _ hne, update_update]
  -- Step 4 — the inverse MAJ chain undoes step 2, through the flag write
  have h4 : Gate.applyNat (cuccaro_maj_chain_inv bits B)
        (update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    rw [show Gate.applyNat (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
              (cuccaro_input_F B false 0 ju)
            = Gate.applyNat (cuccaro_maj_chain bits B)
                (Gate.applyNat (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
                  (cuccaro_input_F B false 0 ju)) from rfl,
        applyNat_update_out B (B + 2*bits + 1) _ hMIw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hMIw _ FL _ hFLout,
        cuccaro_maj_chain_inv_after_chain_eq_id bits B _]
  -- Step 5 — the second controlled prepare undoes step 1
  have h5 : pmF B (2^bits - C) CT bits
        (update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0))
      = update (update (cuccaro_input_F B false 0 ju) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    rw [pmF_eq_prep B (2^bits - C) CT bits _ hCTb, update_eq, tcNeff_sel,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout,
        prepareConstRead_involutive]
  have hchain : pmF B (2^bits - C) CT bits
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (pmF B (2^bits - C) CT bits
                (update (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0)) CT
                  (Nat.testBit jd 0))))))
      = update (update (cuccaro_input_F B false 0 ju) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    rw [h1, h2, h3, h4, h5]
  have hVbit : Nat.testBit (jd * cmpGEN ju C) 0 = decide (tcNeff C bits jd ≤ ju) :=
    tcNeff_bit C bits jd ju hjd2 hjuN
  have hV : toN (SExpr.evalF shDefs (F+1) cc
      (SExpr.xor (.var "f") (SExpr.mul (.var "d") (SExpr.app "cmpGE" [.var "u", .var "cst"]))))
      = Nat.xor jf (jd * cmpGEN ju C) :=
    valN_toN (valN_xor _ _ _ _ _ jf (jd * cmpGEN ju C) (hfv _)
      (evalF_mul_nat _ _ _ _ _ jd (cmpGEN ju C) (hdv _)
        (sh_cmpGE_value F cc _ _ ju C (hu _) (hCe _))))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F+1) cc B (hb _),
               wires_one_q shDefs (F+1) cc _ FL (hFLe _),
               wires_one_q shDefs (F+1) cc _ CT (hCTe _),
               wires_ca_odd shDefs (F+1) cc B bits (hb _) (hn _),
               wires_pc shDefs (F+1) cc B bits (hb _) (hn _),
               hV, valN_toN (hu _), valN_toN (hdv _), List.mem_append] at hp
    simp only [hs0, hchain]
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [update_neq _ _ _ _ (show B ≠ CT by omega),
            update_neq _ _ _ _ (show B ≠ FL by omega)]
        exact cuccaro_input_F_at_c_in B false 0 ju⟩
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ FL by omega)]
      exact cuccaro_input_F_at_b B q.2 false 0 ju
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ FL by omega),
          cuccaro_input_F_at_a B q.2 false 0 ju]
      simp
    · -- the flag
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      rw [update_neq _ _ _ _ hne.symm, update_eq]
      show (Nat.testBit jf 0 ^^ decide (tcNeff C bits jd ≤ ju))
        = Nat.testBit (jf ^^^ (jd * cmpGEN ju C)) 0
      rw [Nat.testBit_xor, hVbit]
    · -- the control, untouched
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hctd, by rw [update_eq]⟩
  · simp only [hs0]
    exact c_eval_useq_basis _ _ _ _ hpm
      (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
        (fun h => c_eval_useq_basis _ _ _ _
          (fun k => ccCX_basis dim B bits FL (by omega) hfd (by omega) k)
          (fun k => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt) hpm k) h) g) _

theorem ctrlCompare_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hCc : c.lookupVar "cst" = (C : ℂ)) (hctc : c.lookupVar "ctrl" = (CT : ℂ))
    (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hC0 : 0 < C) (hCb : C ≤ 2^bits)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+13) env
            (Circ.call "ctrlCompare"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCtrlCompareReq shDefs (F+1) c dim Cm := by
  rw [ctrlCompare_lower_G] at hC2
  cases hC2
  exact ctrlCompare_correct F c dim bits B C CT FL hnc hbc hCc hctc hfc hC0 hCb
    hCTout hFLout hne hdim hctd hfd

theorem ctrlCompare_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hCc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) (hctc : c.lookupVar "ctrl" = ((6 : Nat) : ℂ))
    (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCtrlCompareReq shDefs (F+1) c 7
      (Com.useq (caPM 7 0 (2^2 - 3) 6 2)
        (Com.useq (gateCom 7 (cuccaro_maj_chain 2 0))
          (Com.useq (Com.embedU (BaseUCom.CNOT (0 + 2*2) 5))
            (Com.useq (gateCom 7 (cuccaro_maj_chain_inv 2 0))
              (caPM 7 0 (2^2 - 3) 6 2))))) :=
  ctrlCompare_meets_its_spec F c 7 2 0 3 6 5 hnc hbc hCc hctc hfc (by omega) (by norm_num)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    0 [] [] _ (ctrlCompare_lower_G 7 2 0 3 6 5 0 [] [])

end FormalRV.QParamSpec.CorpusShor
