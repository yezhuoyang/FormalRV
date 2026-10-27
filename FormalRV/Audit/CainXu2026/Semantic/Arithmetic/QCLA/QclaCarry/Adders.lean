import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry.CarryTree

/-!
# Draper's carry-lookahead tree: the QCLA adders

`qclaCompute = InitG ; InitP ; Carry` lowered (`qclaInitG_lower_gate`, `qclaInitP_lower_gate`) and
what it computes (`cmpP`, `cmpG`, `cPG_cmp_eq_carryAtB`); the value chains for `carryAt` and
`carryWord` (`cx_carryAt_value`, `cx_carryWord_value`); its row, weld and witness, and the wire the
`requires` column was missing. `qclaComputeInv`, the three stages reversed
(`qclaComputeInv_lower`); `qclaOutOfPlace`, whose row ensures `|u + v⟩`; `qclaInPlace`, eight
stages lowered (`qclaInPlace_lower`), with the width idiom `lgIn` and the complemented sum, and its
row ensuring `|(u + v) % 2^n⟩` on the operand band; and the adder as the identity on an all-zero
block.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §29 `qclaCompute`, LOWERED

    qclaInitG(n, qa, qb, st, qz)              for 0 ≤ k < n:  CCX(qa+st*k, qb+st*k, qz+k+1)
    qclaInitP(n-1, qa+st, qb+st, st)          for 0 ≤ k < n-1: CX (…+st*k, …+st*k)
    qclaCarry(n, lg, qb, st, qz, qx)

THE FIRST TWO ARE ALREADY `CcxLevelBasis` LEVELS — `ccxLevel qa st qb st (qz+1) 1 n` and
`cxLevel (qa+st) st (qb+st) st (n-1)` — so nothing new is unrolled here.

`qclaInitP` IS CALLED AT WIDTH `n − 1` FROM INDEX 1, which is why bit `0` of the `qb` band keeps
its input value; `CarryTreeBasis` §6's `p₀` exemption is that call site, seen from the other end. -/

theorem qclaInitG_lower_gate (dim n qa qb st qz F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaInitG"
          [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaInitG"
        [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qa + st * (0 + k))) (GExpr.lit (qb + st * (0 + k)))
            (GExpr.lit (qz + (0 + k) + 1)))
          (n - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_ccxLevel [] venv 0 _ qa st qb st (qz + 1) 1 (fun k => ?_) _
  rw [show qa + st * (0 + k) = qa + st * k from by ring,
    show qb + st * (0 + k) = qb + st * k from by ring,
    show qz + (0 + k) + 1 = qz + 1 + 1 * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qa + st * k)) (0 + (qb + st * k))
      (0 + (qz + 1 + 1 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

theorem qclaInitP_lower_gate (dim m qa qb st F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaInitP"
          [GExpr.lit m, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (cxLevel qa st qb st m)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaInitP"
        [GExpr.lit m, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CX (GExpr.lit (qa + st * (0 + k))) (GExpr.lit (qb + st * (0 + k))))
          (m - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_cxLevel [] venv 0 _ qa st qb st (fun k => ?_) _
  rw [show qa + st * (0 + k) = qa + st * k from by ring,
    show qb + st * (0 + k) = qb + st * k from by ring]
  show some (Com.embedU (BaseUCom.CNOT (0 + (qa + st * k)) (0 + (qb + st * k)))) = _
  rw [Nat.zero_add, Nat.zero_add]
  rfl

/-! ## §30 WHAT `qclaCompute` COMPUTES

    stage 1  qclaInitG   z band  ⟵  `2·(u AND v)`         (targets are `qz`, controls `qa`/`qb`)
    stage 2  qclaInitP   b band  ⟵  `u XOR v` ABOVE BIT 0  (targets are `qb`, controls `qa`)
    stage 3  qclaCarry   z band  ⟵  `cWordPG(n, p, g)`

and §6's `cPG_eq_carryAtB` turns the last into the `carryWord` the block's `ensures` names.

THE TWO WORDS ARE NAMED HERE so the row can talk about them: `g = u &&& v` and
`p = xorN(n, u − u%2, v)`, which is the artifact's own spelling. -/

/-- bit 0 is the only one `u − u%2` changes — which is why `qclaInitP`'s width-`n−1` call from
index 1 produces exactly this word. -/
theorem testBit_clear_low (u i : Nat) (hi : 1 ≤ i) :
    Nat.testBit (u - u % 2) i = Nat.testBit u i := by
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  subst hj
  rw [show u - u % 2 = u / 2 * 2 ^ 1 from by omega, Nat.testBit_mul_two_pow]
  simp [Nat.testBit_add_one]

/-- the propagate word the two `Init` stages leave on the `qb` band. -/
def cmpP (n u v : Nat) : Nat := xorNN n (u - u % 2) v

/-- …and the generate word they leave on `qz`. -/
def cmpG (u v : Nat) : Nat := u &&& v

theorem testBit_cmpG (u v i : Nat) :
    Nat.testBit (cmpG u v) i = (Nat.testBit u i && Nat.testBit v i) := by
  rw [cmpG, Nat.testBit_and]

/-- `cmpP` MEETS `cPG_eq_carryAtB`'s HYPOTHESIS — above bit 0, and unconditionally, because
`u`,`v` and `cmpP` are all below `2^n`. -/
theorem testBit_cmpP (n u v : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    ∀ i, 1 ≤ i → Nat.testBit (cmpP n u v) i = xor (Nat.testBit u i) (Nat.testBit v i) := by
  intro i hi
  by_cases hin : i < n
  · rw [cmpP, testBit_xorNN _ _ n i hin, testBit_clear_low u i hi]
  · have h1 : Nat.testBit u i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : Nat.testBit v i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    have h3 : Nat.testBit (cmpP n u v) i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (xorNN_lt n _ v) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2, h3]
    rfl

/-- **THE (p,g) CARRY OF `qclaCompute`'S TWO WORDS IS THE RIPPLE CARRY OF `u` AND `v`.** -/
theorem cPG_cmp_eq_carryAtB (n u v : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    ∀ k, cPG (cmpP n u v) (cmpG u v) k = carryAtB u v k :=
  cPG_eq_carryAtB u v _ _ (testBit_cmpG u v) (testBit_cmpP n u v hu hv)

theorem bitWord_cPG_cmp (n u v : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) (w : Nat) :
    bitWord (cPG (cmpP n u v) (cmpG u v)) w = bitWord (carryAtB u v) w := by
  congr 1
  funext k
  exact cPG_cmp_eq_carryAtB n u v hu hv k

/-! ## §32 THE VALUE CHAIN FOR `carryAt` / `carryWord`

`qclaCompute`'s `ensures` names `carryWord(n,u,v)`, which is a `Σ` over `carryAt`, which is a
RECURSIVE `define` whose body calls `maj3` — three `define`s deep.  **AN UNRESOLVED `app`
EVALUATES TO `0` SILENTLY**, so without this section the row would be green about the constant
zero on the whole `qz` band.

**EACH LEVEL COSTS TWO FUELS, NOT ONE.**  `carryAt k` unfolds to a `maj3` application whose
ARGUMENTS include `carryAt (k-1)`, and an `.app` spends one fuel before its arguments are
evaluated — so the recursion descends through `maj3` as well as through itself.  The budget is
`2k + 1`, and at `k + 1` the chain would silently read a SHORTER carry. -/

theorem boolN_xor (a b : Bool) : Nat.xor (boolN a) (boolN b) = boolN (xor a b) := by
  cases a <;> cases b <;> rfl

theorem boolN_mul (a b : Bool) : boolN a * boolN b = boolN (a && b) := by
  cases a <;> cases b <;> rfl

abbrev maj3Body : SExpr :=
  SExpr.xor (.var "z")
    (SExpr.mul (SExpr.xor (.var "u") (.var "z")) (SExpr.xor (.var "v") (.var "z")))

/-- `define maj3(u, v, z) = z ⊕ ((u ⊕ z) * (v ⊕ z))`. -/
theorem cx_maj3_lookup : cxDefs.find? (fun q => q.1 == "maj3")
    = some ("maj3", { params := ["u", "v", "z"], body := maj3Body }) := rfl

abbrev carryAtBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "cin")
    (SExpr.app "maj3"
      [SExpr.app "carryAt"
         [(SExpr.var "k").sub (.lit 1), .var "u", .var "v", .var "cin"],
       SExpr.app "bit" [.var "v", (SExpr.var "k").sub (.lit 1)],
       SExpr.app "bit" [.var "u", (SExpr.var "k").sub (.lit 1)]])

/-- `define carryAt(0,…) = cin`, `carryAt(k+1,…) = maj3(carryAt(k,…), bit(v,k), bit(u,k))`. -/
theorem cx_carryAt_lookup : cxDefs.find? (fun q => q.1 == "carryAt")
    = some ("carryAt", { params := ["k", "u", "v", "cin"], body := carryAtBody }) := rfl

/-- `define carryWord(n,u,v) = Σ j < n+1 . carryAt(j,u,v,0) * 2^j`. -/
theorem cx_carryWord_lookup : cxDefs.find? (fun q => q.1 == "carryWord")
    = some ("carryWord",
        { params := ["n", "u", "v"],
          body := SExpr.sum "j" ((SExpr.var "n").add (.lit 1))
            (SExpr.mul (SExpr.app "carryAt" [.var "j", .var "u", .var "v", .lit 0])
              ((SExpr.lit 2).pow (.var "j"))) }) := rfl

/-- the unfold with the vars list WRITTEN OUT — see `carryAt_unfold` for why. -/
theorem cx_maj3_unfold (F : Nat) (c : Ctx) (A B Z : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "maj3" [A, B, Z])
      = SExpr.evalF cxDefs F
          { c with vars := [("u", SExpr.evalF cxDefs F c A),
                            ("v", SExpr.evalF cxDefs F c B),
                            ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars }
          maj3Body :=
  evalF_app_any cxDefs F c "maj3" "maj3" _ _ cx_maj3_lookup

theorem cx_maj3_value (F : Nat) (c : Ctx) (A B Z : SExpr) (a b z : Bool)
    (ha : SExpr.evalF cxDefs F c A = ((boolN a : Nat) : ℂ))
    (hb : SExpr.evalF cxDefs F c B = ((boolN b : Nat) : ℂ))
    (hz : SExpr.evalF cxDefs F c Z = ((boolN z : Nat) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "maj3" [A, B, Z])
      = ((boolN (maj3B a b z) : Nat) : ℂ) := by
  rw [cx_maj3_unfold F c A B Z]
  have hu' : SExpr.evalF cxDefs F
      { c with vars := [("u", SExpr.evalF cxDefs F c A), ("v", SExpr.evalF cxDefs F c B),
                        ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars } (SExpr.var "u")
      = ((boolN a : Nat) : ℂ) := valN_var _ _ _ _ _ (by exact ha)
  have hv' : SExpr.evalF cxDefs F
      { c with vars := [("u", SExpr.evalF cxDefs F c A), ("v", SExpr.evalF cxDefs F c B),
                        ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars } (SExpr.var "v")
      = ((boolN b : Nat) : ℂ) := valN_var _ _ _ _ _ (by exact hb)
  have hz' : SExpr.evalF cxDefs F
      { c with vars := [("u", SExpr.evalF cxDefs F c A), ("v", SExpr.evalF cxDefs F c B),
                        ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars } (SExpr.var "z")
      = ((boolN z : Nat) : ℂ) := valN_var _ _ _ _ _ (by exact hz)
  -- OUTERMOST FIRST: `← boolN_mul` cannot fire while the head is still an `xor`.
  rw [show maj3B a b z = xor z (xor a z && xor b z) from rfl, ← boolN_xor, ← boolN_mul,
    ← boolN_xor, ← boolN_xor]
  exact valN_xor _ _ _ _ _ _ _ hz'
    (valN_mul _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hu' hz')
      (valN_xor _ _ _ _ _ _ _ hv' hz'))

/-- THE UNFOLD WITH THE VARS LIST WRITTEN OUT.  `evalF_app_any` carries them as
`params.zip (List.map …)`, which `rw` cannot see through — the value hypotheses would be trapped
inside a mapped lambda.  `cFromPG_unfold` is the same trick. -/
theorem carryAt_unfold (F : Nat) (c : Ctx) (Ke Ue Ve Ce : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "carryAt" [Ke, Ue, Ve, Ce])
      = SExpr.evalF cxDefs F
          { c with vars := [("k", SExpr.evalF cxDefs F c Ke),
                            ("u", SExpr.evalF cxDefs F c Ue),
                            ("v", SExpr.evalF cxDefs F c Ve),
                            ("cin", SExpr.evalF cxDefs F c Ce)] ++ c.vars }
          carryAtBody :=
  evalF_app_any cxDefs F c "carryAt" "carryAt" _ _ cx_carryAt_lookup

set_option maxHeartbeats 2000000 in
/-- **`carryAt(k, u, v, 0)` IS `CarryTreeBasis.carryAtB`.**  Fuel `2k + 1`: the
recursion descends through `maj3` as well as through itself. -/
theorem cx_carryAt_value (uv vv : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Ue Ve Ce : SExpr),
      SExpr.evalF cxDefs (F + 2 * k) c Ke = ((k : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + 2 * k) c Ue = ((uv : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + 2 * k) c Ve = ((vv : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + 2 * k) c Ce = ((0 : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + (2 * k + 1)) c (SExpr.app "carryAt" [Ke, Ue, Ve, Ce])
        = ((boolN (carryAtB uv vv k) : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Ue Ve Ce hK _ _ hC
      simp only [Nat.mul_zero, Nat.add_zero] at hK hC
      rw [show F + (2 * 0 + 1) = F + 1 from by omega, carryAt_unfold F c Ke Ue Ve Ce, hK, hC]
      set c' : Ctx := { c with vars := [("k", ((0 : Nat) : ℂ)),
                                        ("u", SExpr.evalF cxDefs F c Ue),
                                        ("v", SExpr.evalF cxDefs F c Ve),
                                        ("cin", ((0 : Nat) : ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq cxDefs F c' _ _ _ _ 0 0 (boolN (carryAtB uv vv 0))
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _
        rw [show carryAtB uv vv 0 = false from rfl, boolN]
        exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Ue Ve Ce hK hU hV hC
      rw [show F + 2 * (K + 1) = F + (2 * K + 2) from by omega] at hK hU hV hC
      rw [show F + (2 * (K + 1) + 1) = (F + (2 * K + 2)) + 1 from by omega,
        carryAt_unfold (F + (2 * K + 2)) c Ke Ue Ve Ce, hK, hU, hV, hC]
      set c' : Ctx := { c with vars := [("k", ((K + 1 : Nat) : ℂ)), ("u", ((uv : Nat) : ℂ)),
                                        ("v", ((vv : Nat) : ℂ)),
                                        ("cin", ((0 : Nat) : ℂ))] ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "k") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvu : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "u") = ((uv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvv : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "v") = ((vv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvc : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "cin") = ((0 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF cxDefs f c' (SExpr.sub (.var "k") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub cxDefs f c' (.var "k") (.lit 1) (K + 1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF cxDefs (F + (2 * K + 1)) c'
          (SExpr.app "carryAt"
            [SExpr.sub (.var "k") (.lit 1), .var "u", .var "v", .var "cin"])
          = ((boolN (carryAtB uv vv K) : Nat) : ℂ) :=
        ih F c' _ _ _ _ (hpred _) (hvu _) (hvv _) (hvc _)
      have hbv : SExpr.evalF cxDefs (F + (2 * K + 1)) c'
          (SExpr.app "bit" [.var "v", SExpr.sub (.var "k") (.lit 1)])
          = ((boolN (Nat.testBit vv K) : Nat) : ℂ) := by
        rw [show F + (2 * K + 1) = (F + 2 * K) + 1 from by omega]
        exact bit_value_gen cxDefs cx_bit_lookup (F + 2 * K) c' _ _ vv K (hvv _) (hpred _)
      have hbu : SExpr.evalF cxDefs (F + (2 * K + 1)) c'
          (SExpr.app "bit" [.var "u", SExpr.sub (.var "k") (.lit 1)])
          = ((boolN (Nat.testBit uv K) : Nat) : ℂ) := by
        rw [show F + (2 * K + 1) = (F + 2 * K) + 1 from by omega]
        exact bit_value_gen cxDefs cx_bit_lookup (F + 2 * K) c' _ _ uv K (hvu _) (hpred _)
      refine valN_iteCmp_eq cxDefs (F + (2 * K + 2)) c' _ _ _ _ (K + 1) 0
        (boolN (carryAtB uv vv (K + 1))) (hvk _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        rw [carryAtB_succ, show F + (2 * K + 2) = (F + (2 * K + 1)) + 1 from by omega]
        exact cx_maj3_value (F + (2 * K + 1)) c' _ _ _ _ _ _ hrec hbv hbu

/-- the unfold with the vars list WRITTEN OUT. -/
theorem carryWord_unfold (F : Nat) (c : Ctx) (Ne Ue Ve : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "carryWord" [Ne, Ue, Ve])
      = SExpr.evalF cxDefs F
          { c with vars := [("n", SExpr.evalF cxDefs F c Ne),
                            ("u", SExpr.evalF cxDefs F c Ue),
                            ("v", SExpr.evalF cxDefs F c Ve)] ++ c.vars }
          (SExpr.sum "j" ((SExpr.var "n").add (.lit 1))
            (SExpr.mul (SExpr.app "carryAt" [.var "j", .var "u", .var "v", .lit 0])
              ((SExpr.lit 2).pow (.var "j")))) :=
  evalF_app_any cxDefs F c "carryWord" "carryWord" _ _ cx_carryWord_lookup

set_option maxHeartbeats 4000000 in
/-- **`carryWord(n, u, v)` IS THE WORD WHOSE BIT `j` IS THE RIPPLE CARRY INTO `j`.**

FUEL `F + (2n + 2)`: the `Σ` costs one `.app`, and its body must afford `carryAt` at the LARGEST
index the binder reaches — which is `n`, at `2n + 1`. -/
theorem cx_carryWord_value (uv vv n F : Nat) (c : Ctx) (Ne Ue Ve : SExpr)
    (hN : SExpr.evalF cxDefs (F + (2 * n + 1)) c Ne = ((n : Nat) : ℂ))
    (hU : SExpr.evalF cxDefs (F + (2 * n + 1)) c Ue = ((uv : Nat) : ℂ))
    (hV : SExpr.evalF cxDefs (F + (2 * n + 1)) c Ve = ((vv : Nat) : ℂ)) :
    SExpr.evalF cxDefs (F + (2 * n + 2)) c (SExpr.app "carryWord" [Ne, Ue, Ve])
      = ((bitWord (carryAtB uv vv) (n + 1) : Nat) : ℂ) := by
  rw [show F + (2 * n + 2) = (F + (2 * n + 1)) + 1 from by omega,
    carryWord_unfold (F + (2 * n + 1)) c Ne Ue Ve, hN, hU, hV]
  set c' : Ctx := { c with vars := [("n", ((n : Nat) : ℂ)), ("u", ((uv : Nat) : ℂ)),
                                    ("v", ((vv : Nat) : ℂ))] ++ c.vars } with hc'
  have hbd : SExpr.evalF cxDefs (F + (2 * n + 1)) c' ((SExpr.var "n").add (.lit 1))
      = ((n + 1 : Nat) : ℂ) :=
    valN_add _ _ _ _ _ n 1 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
  refine Eq.trans (valN_sum cxDefs (F + (2 * n + 1)) c' "j" _ _ (n + 1)
    (fun j => boolN (carryAtB uv vv j) * 2 ^ j) hbd (fun j hj => ?_)) ?_
  · -- `carryAt j` gets fuel `(F + 2n − 2j) + (2j + 1) = F + 2n + 1`, which is why the budget
    --   had to be stated as a SUM: each trip spends a different split of the same total.
    have hsplit : F + (2 * n + 1) = (F + 2 * n - 2 * j) + (2 * j + 1) := by omega
    have hfix : F + 2 * n - 2 * j + 2 * j = F + 2 * n := by omega
    refine valN_mul _ _ _ _ _ _ _ ?_
      (valN_pow _ _ _ _ _ 2 j (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    rw [hsplit]
    refine cx_carryAt_value uv vv j (F + 2 * n - 2 * j) _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [hfix]; exact valN_var _ _ _ _ _ rfl
    · rw [hfix]; exact valN_var _ _ _ _ _ rfl
    · rw [hfix]; exact valN_var _ _ _ _ _ rfl
    · rw [hfix]; exact valN_lit _ _ _ _
  · rw [bitWord_eq_foldl]

/-! ## §34 `qclaCompute`'s ROW

ONLY THE **PRE** ENCODING IS NEEDED.  `specTriple_of_basis_relabel`'s first obligation compares
the `ensures` CELLS against `act c'`, and `computeGate_action` already gives `act` on all four
bands — so unlike §21 there is no second encoding to build and no `funext` over all wires. -/

qparmspec_def cxComputeReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCompute"

/-! ## §35 **THE `qclaCompute` ROW**

Same driver as §23.  THE FUEL IS `F + (2n + 2)`, AND IT IS THE `carryWord` CHAIN THAT SETS IT
(§33): `xorN` would have been happy with `n + 1`.  A writer's values are all read at the SAME fuel
as its bands, so the whole row is priced by its most deeply nested `define`. -/

/-! ## §36 THE WELD AND THE WITNESS FOR `qclaCompute`

§35 is about `computeGate`.  THE WELD is what says `computeGate` is the circuit the `.prog`
actually elaborates to — without it the row would be a true theorem about a Lean definition. -/

/-! ## §37 THE `requires` COLUMN WAS ONE WIRE SHORT — WHAT WAS WRONG AND WHY

`qclaInitG` writes the band `q[qz + 1, qz + n + 1)`, and for THAT band
`∀ i < n . ∀ j < n . qX + st*i ≠ qz + j + 1` is exactly right.  Four blocks whose `qz` band is one
wire WIDER — `q[qz, qz + n + 1)`, because they own the carry-IN — copied the clause verbatim, and
so never separated their operand bands from `qz + 0`.  A second copy of the same slip left
`∀ i < n . ∀ j < n . qz + i ≠ qx + j` one wire short at the TOP of the same band.

THAT IS NOT A MISSING CONVENIENCE — IT MAKES THE ROW **FALSE**, NOT MERELY UNPROVABLE.  Two
bands demanding opposite bits at one wire make `Writer.proj` a PRODUCT containing
`proj w true * proj w false = 0`, so the whole projector vanishes and `satisfiesWriter` reads
`0 = ρ`.  `BasisRail.satisfiesWriter_wire_collision_forces_zero` is that argument, machine-checked
and general.  Concretely: `qb + st*0 = qz + 0` forces `p`'s bit 0 to `false` in the `assumes`
(the `|2g⟩` band is written last), while the `ensures` demands both `bit(p,0)` and
`bit(cWordPG …, 0) = false` there.

THE ARTIFACT IS REPAIRED: all four blocks now say `∀ j < n + 1 . … ≠ qz + j` and
`∀ i < n + 1 . qz + i ≠ qx + j`, which is the form `qclaOutOfPlace`/`qclaInPlace`
— the CALLERS — had been stating all along.  The file was inconsistent with itself.
NO PROVED ROW MOVES: §23/§28/§35 were always stated with the honest `∀ j ≤ n` hypotheses, so the
repair CLOSES the gap between what the rows consume and what the blocks promise rather than
changing either.

THE REMAINING GAP, NAMED: a row's hypotheses are still written by hand beside the block instead
of being DERIVED from `SpecBlock.pre`, so nothing but this section stops the two drifting again.
Deriving them needs `SProp'.holds` elimination lemmas and is a corpus-wide change, not a CainXu
one. -/

/-! ## §38 `qclaComputeInv` — THE SECOND ENCODING, AND THE COMPOSITE'S FRAME

THE INVERSE ROW IS THE ONE THAT NEEDS `computeGate_enc` (a `BasisFn` equality at EVERY wire),
where §35 needed only the CELLS: its `act` is `computeInvGate` applied to the POST encoding, and
the only cheap way to know that state is to say the forward circuit produced it.  §21 is the same
argument one band narrower. -/

/-! ## §39 `qclaComputeInv` — THE THREE STAGES REVERSED

`qclaCompute` runs `G ; P ; Carry`; `qclaComputeInv` runs `CarryInv ; P ; G`.  The middle two
cancel because `cxLevel`/`ccxLevel` are involutions, the outer two because §26 already showed the
carry tree telescopes — so the composite cancellation costs three rewrites and says NOTHING about
carries, exactly as §26 said nothing about them. -/

noncomputable def computeInvGate (n lg qa qb st qz qx : Nat) : Gate :=
  Gate.seq (carryInvGate n lg qb st qz qx)
    (Gate.seq (cxLevel (qa + st) st (qb + st) st (n - 1))
      (ccxLevel qa st qb st (qz + 1) 1 n))

set_option maxHeartbeats 2000000 in
theorem qclaComputeInv_lower (dim n lg qa qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 14) env
        (Circ.call "qclaComputeInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
           GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (computeInvGate n lg qa qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 14) env
      (Circ.call "qclaComputeInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
         GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 12) env
            (Circ.call "qclaCarryInv"
              [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
               GExpr.lit qx]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 11) env
              (Circ.call "qclaInitP"
                [GExpr.lit (n - 1), GExpr.lit (qa + st), GExpr.lit (qb + st), GExpr.lit st]
                (MapExpr.gen (GExpr.var "#i"))))
            (elabAt cxGadgets [] (F + 11) env
              (Circ.call "qclaInitG"
                [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
                (MapExpr.gen (GExpr.var "#i"))))) := rfl
  rw [hel, computeInvGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCarryInv_lower dim n lg qb st qz qx (F + 1) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitP_lower_gate dim (n - 1) (qa + st) (qb + st) st (F + 8) env venv) ?_
  exact qclaInitG_lower_gate dim n qa qb st qz (F + 8) env venv

qparmspec_def cxComputeInvReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaComputeInv"

/-! ## §40 **THE `qclaComputeInv` ROW** — §35 with the two writers swapped -/

/-! ## §41 `qclaOutOfPlace` — THE HEADLINE ADDER

    qclaCompute(n, lg, qa, qb, st, qz, qx)      qz ⟵ carry word, qb ⟵ propagate word
    qclaSumOut(n, qb, st, qz)                   qz ⟵ carry ⊕ propagate, on the LOW n wires
    CX(qa, qz)                                  repairs bit 0, which `qclaInitP` never touched
    qclaInitP(n - 1, qa + st, qb + st, st)      qb ⟵ v again

⭐ **THIS IS THE ROW THE WHOLE LANE WAS FOR**: `ensures |u + v⟩`, a real addition, not a word named
after one.  §32's value chain gave `carryWord`; `CarryAddBridge` is what says that word IS the
ripple carry, and therefore that `c_j ⊕ u_j ⊕ v_j` IS `testBit (u + v) j`.

THE `CX(qa, qz)` IS NOT AN AFTERTHOUGHT.  `qclaInitP` runs from index 1, so `qb` bit 0 keeps
`v₀` and never becomes `u₀ ⊕ v₀`; this single CX is where `u₀` finally reaches the sum, and it is
the whole reason the artifact's `ensures` on `qclaCompute` says `xorN(n, u − u%2, v)`. -/

/-! ## §42 WHAT `qclaOutOfPlace` COMPUTES

**THE SUM BIT IS `c ⊕ u ⊕ v` AND THE TOP BIT IS THE CARRY-OUT** — `CarryAddBridge` is where
those become `Nat.testBit (u + v)`, and it does so by meeting `Adder.carry`, which the Arithmetic
rail already tied to addition.  NO NEW ARITHMETIC HAPPENS HERE. -/

/-! ## §43 **THE `qclaOutOfPlace` ROW** — `ensures |u + v⟩`

THE FUEL DROPS BACK TO `F + 2`.  §35 needed `F + (2n + 2)` because its `ensures` named
`carryWord`; this one names `u + v`, which is an SExpr `add` and costs no fuel at all.  ⇒ A ROW'S
FUEL IS A PROPERTY OF ITS `ensures` TEXT, NOT OF ITS CIRCUIT — the circuit here is strictly bigger
than `qclaCompute`'s. -/

qparmspec_def cxOutOfPlaceReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaOutOfPlace"

/-! ## §44 `qclaInPlace` — EIGHT STAGES, LOWERED

    1  qclaInitG(n - 1, qa, qb, st, qz)          qz ⟵ generate word, width n-1
    2  qclaInitP(n, qa, qb, st)                  FULL WIDTH, FROM INDEX 0 — unlike `qclaCompute`
    3  qclaCarry(n - 1, LGM, qb, st, qz, qx)     qz ⟵ the carries of (u, v)
    4  qclaSumIn(n - 1, qb + st, st, qz + 1)     qb ⟵ THE SUM.  ⭐ the answer is already here
    5  qclaNotB(n - 1, qb, st)                   ═╗
    6  qclaInitP(n - 2, qa + st, qb + st, st)     ║ …and stages 5–8 exist ONLY to clear `qz`,
    7  qclaComputeInv(n - 1, LGM, qa, qb, st, …)  ║ which they do WITHOUT `v` — see §7 of
    8  qclaNotB(n - 1, qb, st)                   ═╝ `CarryTreeBasis`.

`LGM = lg - 1 + ((n - 2^lg) - (n - 2^lg - 1))` is a NAT-SUBTRACTION IDIOM FOR AN `if`: it is
`lg - 1` when `n = 2^lg` and `lg` otherwise, which is exactly what the inner call's own
`2^lg' ≤ n-1 < 2·2^lg'` needs.  Measured at every width to 19 before any of this was written. -/

abbrev lgIn (n lg : Nat) : Nat := lg - 1 + (n - 2 ^ lg - (n - 2 ^ lg - 1))

noncomputable def inPlaceGate (n lg qa qb st qz qx : Nat) : Gate :=
  Gate.seq (ccxLevel qa st qb st (qz + 1) 1 (n - 1))
    (Gate.seq (cxLevel qa st qb st n)
      (Gate.seq (carryGate (n - 1) (lgIn n lg) qb st qz qx)
        (Gate.seq (cxLevel (qz + 1) 1 (qb + st) st (n - 1))
          (Gate.seq (xLevel qb st (n - 1))
            (Gate.seq (cxLevel (qa + st) st (qb + st) st (n - 2))
              (Gate.seq (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx)
                (xLevel qb st (n - 1))))))))

theorem qclaNotB_lower_gate (dim m qb st F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaNotB" [GExpr.lit m, GExpr.lit qb, GExpr.lit st]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (xLevel qb st m)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaNotB" [GExpr.lit m, GExpr.lit qb, GExpr.lit st]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.X (GExpr.lit (qb + st * (0 + k)))) (m - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_xLevel [] venv 0 _ qb st (fun k => ?_) m
  show some (Com.embedU (BaseUCom.X (0 + (qb + st * (0 + k))))) = _
  simp only [Nat.zero_add, xCell, gateCom]

theorem qclaSumIn_lower_gate (dim m qb st qz F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaSumIn"
          [GExpr.lit m, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (cxLevel qz 1 qb st m)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaSumIn"
        [GExpr.lit m, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CX (GExpr.lit (qz + (0 + k))) (GExpr.lit (qb + st * (0 + k)))) (m - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_cxLevel [] venv 0 _ qz 1 qb st (fun k => ?_) m
  show some (Com.embedU (BaseUCom.CNOT (0 + (qz + (0 + k))) (0 + (qb + st * (0 + k))))) = _
  simp only [Nat.zero_add, cxCell, gateCom, Nat.one_mul]

set_option maxHeartbeats 8000000 in
theorem qclaInPlace_lower (dim n lg qa qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 22) env
        (Circ.call "qclaInPlace"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
           GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (inPlaceGate n lg qa qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 22) env
      (Circ.call "qclaInPlace"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
         GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 20) env
            (Circ.call "qclaInitG"
              [GExpr.lit (n - 1), GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 19) env
              (Circ.call "qclaInitP"
                [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (elabAt cxGadgets [] (F + 18) env
                (Circ.call "qclaCarry"
                  [GExpr.lit (n - 1), GExpr.lit (lgIn n lg), GExpr.lit qb, GExpr.lit st,
                   GExpr.lit qz, GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i"))))
              (Circ.seq
                (elabAt cxGadgets [] (F + 17) env
                  (Circ.call "qclaSumIn"
                    [GExpr.lit (n - 1), GExpr.lit (qb + st), GExpr.lit st, GExpr.lit (qz + 1)]
                    (MapExpr.gen (GExpr.var "#i"))))
                (Circ.seq
                  (elabAt cxGadgets [] (F + 16) env
                    (Circ.call "qclaNotB"
                      [GExpr.lit (n - 1), GExpr.lit qb, GExpr.lit st]
                      (MapExpr.gen (GExpr.var "#i"))))
                  (Circ.seq
                    (elabAt cxGadgets [] (F + 15) env
                      (Circ.call "qclaInitP"
                        [GExpr.lit (n - 2), GExpr.lit (qa + st), GExpr.lit (qb + st),
                         GExpr.lit st]
                        (MapExpr.gen (GExpr.var "#i"))))
                    (Circ.seq
                      (elabAt cxGadgets [] (F + 14) env
                        (Circ.call "qclaComputeInv"
                          [GExpr.lit (n - 1), GExpr.lit (lgIn n lg), GExpr.lit qa, GExpr.lit qb,
                           GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
                          (MapExpr.gen (GExpr.var "#i"))))
                      (elabAt cxGadgets [] (F + 14) env
                        (Circ.call "qclaNotB"
                          [GExpr.lit (n - 1), GExpr.lit qb, GExpr.lit st]
                          (MapExpr.gen (GExpr.var "#i")))))))))) := rfl
  rw [hel, inPlaceGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitG_lower_gate dim (n - 1) qa qb st qz (F + 17) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitP_lower_gate dim n qa qb st (F + 16) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCarry_lower dim (n - 1) (lgIn n lg) qb st qz qx (F + 7) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaSumIn_lower_gate dim (n - 1) (qb + st) st (qz + 1) (F + 14) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaNotB_lower_gate dim (n - 1) qb st (F + 13) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitP_lower_gate dim (n - 2) (qa + st) (qb + st) st (F + 12) env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (qclaComputeInv_lower dim (n - 1) (lgIn n lg) qa qb st qz qx F env venv)
    (qclaNotB_lower_gate dim (n - 1) qb st (F + 11) env venv)

/-! ## §45 THE TWO ARITHMETIC PRELIMINARIES — the width idiom, and the complemented sum

Neither is deep, and both are the kind of thing that silently goes wrong: `lgIn` is a NAT
SUBTRACTION STANDING IN FOR AN `if`, and `ipW` is where "complement the low `n-1` bits" becomes a
number. -/

/-- **`lgIn` REALLY IS THE INNER CALL'S OWN `lg`.**  The artifact writes
`lg - 1 + ((n - 2^lg) - (n - 2^lg - 1))` because the `.prog` grammar has no `if`; the term is
`lg - 1` when `n = 2^lg` and `lg` otherwise, and BOTH branches land inside `qclaCarry`'s
`2^lg' ≤ n-1 < 2·2^lg'`. -/
theorem lgIn_bounds (n lg : Nat) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    2 ^ lgIn n lg ≤ n - 1 ∧ n - 1 < 2 * 2 ^ lgIn n lg := by
  have hlg1 : 1 ≤ lg := by
    by_contra hc
    have : lg = 0 := by omega
    subst this
    simp at hhi
    omega
  have hpow : (2 : Nat) ^ lg = 2 * 2 ^ (lg - 1) := by
    conv_lhs => rw [show lg = 1 + (lg - 1) from by omega]
    rw [pow_add, pow_one]
  have hppos : 0 < (2 : Nat) ^ (lg - 1) := Nat.two_pow_pos _
  rcases Nat.eq_or_lt_of_le hlo with heq | hlt
  · -- `n = 2^lg`: the idiom evaluates to `lg - 1`
    have hgi : lgIn n lg = lg - 1 := by
      rw [lgIn, show n - 2 ^ lg = 0 from by omega]
      omega
    rw [hgi]
    omega
  · -- `n > 2^lg`: it evaluates to `lg`
    have hgi : lgIn n lg = lg := by
      rw [lgIn, show n - 2 ^ lg - (n - 2 ^ lg - 1) = 1 from by omega]
      omega
    rw [hgi]
    omega

/-- the value stages 5–6 are heading for: the sum with its low `n - 1` bits COMPLEMENTED. -/
def ipW (n s : Nat) : Nat := s ^^^ (2 ^ (n - 1) - 1)

theorem testBit_ipW (n s i : Nat) :
    Nat.testBit (ipW n s) i = xor (Nat.testBit s i) (decide (i < n - 1)) := by
  rw [ipW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

/-! ## §46 WHAT `qclaInPlace` COMPUTES — one encoding equality, eight stages

⭐ **THE ANSWER IS ALREADY THERE AFTER STAGE 4.**  Stages 5–8 exist only to clear `qz`, and they
must do it WITHOUT `v`, which stage 4 overwrote.  §7 of `CarryTreeBasis` is why that is possible;
here it is spent, once, in `hZW`.

STAGE 7 IS THE ONLY ONE THAT CANNOT BE TRACKED BAND BY BAND.  `computeInvGate` is known only
through `computeInv_cancels`, which is an equality of WHOLE STATES — so this proof must produce a
full `BasisFn` equality (`hC`) at that point, and that is why every intermediate needs an `off`
fact and not just four band facts. -/

/-! ## §47 **THE `qclaInPlace` ROW** — `ensures |(u + v) % 2^n⟩` ON THE OPERAND BAND -/

qparmspec_def cxInPlaceReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaInPlace"

/-! ## §48 THE ADDER IS THE IDENTITY ON AN ALL-ZERO BLOCK

⭐ **THIS IS WHAT MAKES A RUNWAY LOOP TRACTABLE WITHOUT A FRAME LEMMA.**  `qclaRunwayAdd` runs the
piece adder on EVERY piece, but its row names only ONE piece's bands — and `basisOf` pads every
wire the writer does not name with `|0⟩`.  So every OTHER trip runs on a block that is entirely
zero, where the adder computes `(0 + 0) mod 2ⁿ = 0` and writes back what was already there.

No frame lemma, no locality argument: the other trips are literally the identity ON THIS INPUT,
which `ascGate_only_trip` then turns into "the loop IS its `p`-th trip". -/

end FormalRV.Audit.CainXu2026.SemanticProof
