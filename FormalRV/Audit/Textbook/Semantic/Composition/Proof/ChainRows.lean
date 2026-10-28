import FormalRV.Audit.Textbook.Semantic.Composition.Proof.AdderRow

/-!
# The `define` chains and the chain rows

The `define`s `bit`, `xorN`, `maj3`, `carryAt` and `majWord` read as values over `shDefs`
(`sh_bit_value`, `sh_xorN_value`, `sh_maj3_value`, `sh_carryAt_value`), the carry bridge
`carryAtN_eq_cuccaro_carry` to Cuccaro's `cuccaro_carry`, and the three chain rows `majChain_correct`,
`umaChainRev_correct` and `majChainInv_correct`, whose channel is the identity.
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

/-! ## §N.4 The `define` chains — `bit` and `xorN`

`xorN` is `Shor.prog`'s most-reused `define`: `prepConst`, `prepMasked`, `majChain` and
`umaChainRev` all state an `ensures` in terms of it.  It is read through `BasisRail` §8 as
`MeasAdder`'s `vCas`/`vFwd` are (`recursive-defines-are-fuel-bounded`).

The fuel is `F + (k+1)`, not `2*k+…`.  `vCas` costs two per level because its body nests a
`cxV` call inside the recursive call; `xorN`'s recursive call sits at the same depth as its two
`bit` calls, so the bound grows by one.

A row consumes `testBit_xorNN` (`BasisRail` §8a′): the corpus's `ensures` cells are bitwise, so a
value theorem alone is not enough.  `bitN_xor_eq` is factored out there because a
`cases Nat.testBit x k` does not substitute into a hypothesis that mentions the same term. -/

/-! ## `bit`, for `Shor.prog` -/

theorem sh_bit_lookup : shDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem sh_bit_unfold (F : Nat) (c : Ctx) (A K : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "bit" [A, K])
      = SExpr.evalF shDefs F
          { c with vars := [("e", SExpr.evalF shDefs F c A),
                            ("k", SExpr.evalF shDefs F c K)] ++ c.vars }
          (SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_bit_lookup]
  rfl

-- `bitN` and `bit_value_gen` are in `BasisRail` §8a and resolve through this file's
-- `open FormalRV.QParamSpec.BasisRail`.  They are generic over the `DefEnv`, and
-- `primer`/`Grover`/`MeasAdder`/`Shor` all declare the same `define bit(e, k) = (e >> k) % 2`,
-- so the shared rail is their home.

/-- `shDefs`'s `bit`, as the general lemma at this file's `DefEnv`. -/
theorem sh_bit_value (F : Nat) (c : Ctx) (A K : SExpr) (a k : Nat)
    (ha : SExpr.evalF shDefs F c A = (a : ℂ))
    (hk : SExpr.evalF shDefs F c K = (k : ℂ)) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "bit" [A, K]) = ((bitN a k : Nat) : ℂ) :=
  bit_value_gen shDefs sh_bit_lookup F c A K a k ha hk

/-! ## `xorN` — the corpus's low-`k` bitwise XOR -/

theorem xorN_lookup : shDefs.find? (fun p => p.1 == "xorN")
    = some ("xorN", { params := ["k","x","y"], body := xorNBody }) := rfl

theorem sh_xorN_unfold (F : Nat) (c : Ctx) (K X Y : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "xorN" [K, X, Y])
      = SExpr.evalF shDefs F
          { c with vars := [("k", SExpr.evalF shDefs F c K),
                            ("x", SExpr.evalF shDefs F c X),
                            ("y", SExpr.evalF shDefs F c Y)] ++ c.vars }
          xorNBody :=
  xorN_unfold_gen shDefs xorN_lookup F c K X Y

/-- `shDefs`'s `xorN`, as the general lemma at this file's `DefEnv`. -/
theorem sh_xorN_value (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Xe = (x : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ye = (y : ℂ)) →
      SExpr.evalF shDefs (F + (k+1)) c (SExpr.app "xorN" [Ke, Xe, Ye])
        = ((xorNN k x y : Nat) : ℂ) :=
  xorN_value_gen shDefs xorN_lookup sh_bit_lookup x y

theorem sh_xorN_value_is_satisfiable (c : Ctx) :
    SExpr.evalF shDefs 3 c (SExpr.app "xorN" [SExpr.lit 2, SExpr.lit 1, SExpr.lit 3])
      = ((2 : Nat) : ℂ) := by
  have h := sh_xorN_value 1 3 2 0 c (SExpr.lit 2) (SExpr.lit 1) (SExpr.lit 3)
    (fun _ => evalF_lit_any _ _ _ _) (fun _ => evalF_lit_any _ _ _ _) (fun _ => evalF_lit_any _ _ _ _)
  have e : xorNN 2 1 3 = 2 := by decide
  rw [e] at h
  exact h

/-! ## §N.5 `maj3`, `carryAt`, and the carry bridge

The fuel recurrences differ per define, and each is read off its own body:
`bit` → `F+1`; `maj3` → `F+1`; `xorN` → `F + (k+1)` (recursion at the same depth as its `bit`s);
`carryAt` → `F + (2*k+1)` (recursion inside a `maj3` call, so two per level, like `vCas`).
A bound that is too low makes the claim false past the fuel.

The carry bridge.  `carryAtN_eq_cuccaro_carry` makes `majChain`'s `ensures` reachable from existing
work: the corpus's arithmetic `carryAt` is `FormalRV/Arithmetic/`'s `cuccaro_carry` on
`cuccaro_input_F`.  `maj3(u,v,w) = w ⊕ ((u⊕w)*(v⊕w))` is `Boolean.majority` on bits
(`maj3N_eq_majority`, eight cases), and the register read-backs are `cuccaro_input_F_at_c_in` /
`_at_b` / `_at_a`.

The base case is not `rfl`: `cuccaro_input_F` opens with `if q < q_start`, and `B < B` does not
reduce at a symbolic `B`; `cuccaro_input_F_at_c_in` closes it. -/

/-! ## `maj3` -/

theorem maj3_lookup : shDefs.find? (fun p => p.1 == "maj3")
    = some ("maj3", { params := ["u","v","w"],
                      body := SExpr.xor (.var "w")
                                (SExpr.mul (SExpr.xor (.var "u") (.var "w"))
                                           (SExpr.xor (.var "v") (.var "w"))) }) := rfl

theorem sh_maj3_unfold (F : Nat) (c : Ctx) (U V W : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "maj3" [U, V, W])
      = SExpr.evalF shDefs F
          { c with vars := [("u", SExpr.evalF shDefs F c U),
                            ("v", SExpr.evalF shDefs F c V),
                            ("w", SExpr.evalF shDefs F c W)] ++ c.vars }
          (SExpr.xor (.var "w")
            (SExpr.mul (SExpr.xor (.var "u") (.var "w")) (SExpr.xor (.var "v") (.var "w")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [maj3_lookup]
  rfl

theorem sh_maj3_value (F : Nat) (c : Ctx) (U V W : SExpr) (u v w : Nat)
    (hu : SExpr.evalF shDefs F c U = (u : ℂ))
    (hv : SExpr.evalF shDefs F c V = (v : ℂ))
    (hw : SExpr.evalF shDefs F c W = (w : ℂ)) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "maj3" [U, V, W]) = ((maj3N u v w : Nat) : ℂ) := by
  rw [sh_maj3_unfold, hu, hv, hw]
  set c' : Ctx := { c with vars := [("u", (u:ℂ)), ("v", (v:ℂ)), ("w", (w:ℂ))] ++ c.vars } with hc'
  have hvu : SExpr.evalF shDefs F c' (SExpr.var "u") = (u : ℂ) := valN_var _ _ _ _ _ rfl
  have hvv : SExpr.evalF shDefs F c' (SExpr.var "v") = (v : ℂ) := valN_var _ _ _ _ _ rfl
  have hvw : SExpr.evalF shDefs F c' (SExpr.var "w") = (w : ℂ) := valN_var _ _ _ _ _ rfl
  exact valN_xor _ _ _ _ _ _ _ hvw
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hvu hvw) (valN_xor _ _ _ _ _ _ _ hvv hvw))

/-! ## `carryAt` -/

abbrev carryAtBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "cin")
    (SExpr.app "maj3"
      [SExpr.app "carryAt" [SExpr.sub (.var "k") (.lit 1), .var "u", .var "v", .var "cin"],
       SExpr.app "bit" [.var "v", SExpr.sub (.var "k") (.lit 1)],
       SExpr.app "bit" [.var "u", SExpr.sub (.var "k") (.lit 1)]])

theorem carryAt_lookup : shDefs.find? (fun p => p.1 == "carryAt")
    = some ("carryAt", { params := ["k","u","v","cin"], body := carryAtBody }) := rfl

theorem sh_carryAt_unfold (F : Nat) (c : Ctx) (K U V C : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "carryAt" [K, U, V, C])
      = SExpr.evalF shDefs F
          { c with vars := [("k", SExpr.evalF shDefs F c K),
                            ("u", SExpr.evalF shDefs F c U),
                            ("v", SExpr.evalF shDefs F c V),
                            ("cin", SExpr.evalF shDefs F c C)] ++ c.vars }
          carryAtBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [carryAt_lookup]
  rfl

/-- `carryAt` AS A VALUE.  Fuel `F + (2*k+1)`: the recursive call sits INSIDE a `maj3`
    call, so each level costs TWO (unlike `xorN`, whose recursion is at the same depth as its
    `bit`s). -/
theorem sh_carryAt_value (u v cin : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Ue Ve Ce : SExpr),
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ue = (u : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ve = (v : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ce = (cin : ℂ)) →
      SExpr.evalF shDefs (F + (2*k+1)) c (SExpr.app "carryAt" [Ke, Ue, Ve, Ce])
        = ((carryAtN k u v cin : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Ue Ve Ce hK _ _ hC
      have hf : F + (2*0+1) = F + 1 := by omega
      rw [hf, sh_carryAt_unfold F c Ke Ue Ve Ce, hK F, hC F]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)),
                                        ("u", SExpr.evalF shDefs F c Ue),
                                        ("v", SExpr.evalF shDefs F c Ve),
                                        ("cin", (cin:ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq shDefs F c' _ _ _ _ 0 0 (carryAtN 0 u v cin)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Ue Ve Ce hK hU hV hC
      have hf : F + (2*(K+1)+1) = (F + (2*K+2)) + 1 := by omega
      rw [hf, sh_carryAt_unfold (F + (2*K+2)) c Ke Ue Ve Ce,
          hK (F+(2*K+2)), hU (F+(2*K+2)), hV (F+(2*K+2)), hC (F+(2*K+2))]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("u", (u:ℂ)), ("v", (v:ℂ)),
                                        ("cin", (cin:ℂ))] ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvu : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "u") = ((u:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvv : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "v") = ((v:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvc : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "cin") = ((cin:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub shDefs f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF shDefs (F + (2*K+1)) c'
          (SExpr.app "carryAt" [SExpr.sub (.var "k") (.lit 1), .var "u", .var "v", .var "cin"])
          = ((carryAtN K u v cin : Nat) : ℂ) := ih F c' _ _ _ _ hpred hvu hvv hvc
      have hbv : SExpr.evalF shDefs (F + (2*K+1)) c'
          (SExpr.app "bit" [.var "v", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN v K : Nat) : ℂ) := by
        have e : F + (2*K+1) = (F+2*K) + 1 := by omega
        rw [e]; exact sh_bit_value (F+2*K) c' _ _ v K (hvv _) (hpred _)
      have hbu : SExpr.evalF shDefs (F + (2*K+1)) c'
          (SExpr.app "bit" [.var "u", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN u K : Nat) : ℂ) := by
        have e : F + (2*K+1) = (F+2*K) + 1 := by omega
        rw [e]; exact sh_bit_value (F+2*K) c' _ _ u K (hvu _) (hpred _)
      refine valN_iteCmp_eq shDefs (F + (2*K+2)) c' _ _ _ _ (K+1) 0 (carryAtN (K+1) u v cin)
        (hvk _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        have e : F + (2*K+2) = (F + (2*K+1)) + 1 := by omega
        rw [e]
        exact sh_maj3_value (F + (2*K+1)) c' _ _ _ _ _ _ hrec hbv hbu

/-! ## THE CARRY BRIDGE — the corpus's `carryAt` IS Cuccaro's `cuccaro_carry` -/

theorem carryAtN_eq_cuccaro_carry (B u v : Nat) :
    ∀ k, carryAtN k u v 0
      = if cuccaro_carry (cuccaro_input_F B false u v) B k then 1 else 0 := by
  intro k
  induction k with
  | zero =>
      show (0:Nat) = if cuccaro_carry (cuccaro_input_F B false u v) B 0 then 1 else 0
      have h0 : cuccaro_carry (cuccaro_input_F B false u v) B 0 = false := by
        show cuccaro_input_F B false u v B = false
        exact cuccaro_input_F_at_c_in B false u v
      rw [h0]
      rfl
  | succ m ih =>
      show maj3N (carryAtN m u v 0) (bitN v m) (bitN u m) = _
      rw [ih]
      have hb : bitN v m = if cuccaro_input_F B false u v (B + 2*m + 1) then 1 else 0 := by
        rw [cuccaro_input_F_at_b]; rfl
      have ha : bitN u m = if cuccaro_input_F B false u v (B + 2*m + 2) then 1 else 0 := by
        rw [cuccaro_input_F_at_a]; rfl
      rw [hb, ha, maj3N_eq_majority]
      rfl

/-! ## §N.6 `majWord` — the Σ-define `majChain` reads

`testBit_majWordN` says bit `j` of `majWord n u v 0` is `c_j ⊕ a_j`, which is what
`cuccaro_maj_chain_at_carry_a` says the even wires hold after the chain.  With
`carryAtN_eq_cuccaro_carry` (§N.5) and `testBit_xorNN` (§N.4), all three of `majChain`'s `ensures`
cell families have both sides in the same form. -/

/-! ## `majWord` -/

def majWordN : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, _   => 0
  | n + 1, u, v, cin => majWordN n u v cin + (Nat.xor (carryAtN n u v cin) (bitN u n)) * 2^n

theorem majWordN_foldl (u v cin : Nat) :
    ∀ n, (List.range n).foldl
            (fun acc i => acc + (Nat.xor (carryAtN i u v cin) (bitN u i)) * 2^i) 0
          = majWordN n u v cin := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, ih]; rfl

abbrev majWordBody : SExpr :=
  SExpr.sum "i" (.var "n")
    (SExpr.mul
      (SExpr.xor (SExpr.app "carryAt" [.var "i", .var "u", .var "v", .var "cin"])
                 (SExpr.app "bit" [.var "u", .var "i"]))
      (SExpr.pow (.lit 2) (.var "i")))

theorem majWord_lookup : shDefs.find? (fun p => p.1 == "majWord")
    = some ("majWord", { params := ["n","u","v","cin"], body := majWordBody }) := rfl

theorem sh_majWord_unfold (F : Nat) (c : Ctx) (Ne Ue Ve Ce : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "majWord" [Ne, Ue, Ve, Ce])
      = SExpr.evalF shDefs F
          { c with vars := [("n", SExpr.evalF shDefs F c Ne),
                            ("u", SExpr.evalF shDefs F c Ue),
                            ("v", SExpr.evalF shDefs F c Ve),
                            ("cin", SExpr.evalF shDefs F c Ce)] ++ c.vars }
          majWordBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [majWord_lookup]
  rfl

/-- `majWord` AS A VALUE.  Fuel `F + (2*n+1)`: the Σ body calls `carryAt i` for `i < n`, and
    the WORST of those needs `2*(n-1)+1 = 2*n-1`, so the body's `F + 2*n` covers every trip.
    This is exactly why §8b's `hbo` had to be BOUNDED — at `k ≥ n` the fuel does not suffice and
    the equation is false. -/
theorem sh_majWord_value (u v cin : Nat) (n F : Nat) (c : Ctx) (Ne Ue Ve Ce : SExpr)
    (hN : ∀ f, SExpr.evalF shDefs f c Ne = (n : ℂ))
    (hU : ∀ f, SExpr.evalF shDefs f c Ue = (u : ℂ))
    (hV : ∀ f, SExpr.evalF shDefs f c Ve = (v : ℂ))
    (hC : ∀ f, SExpr.evalF shDefs f c Ce = (cin : ℂ)) :
    SExpr.evalF shDefs (F + (2*n+1)) c (SExpr.app "majWord" [Ne, Ue, Ve, Ce])
      = ((majWordN n u v cin : Nat) : ℂ) := by
  have hf : F + (2*n+1) = (F + 2*n) + 1 := by omega
  rw [hf, sh_majWord_unfold (F + 2*n) c Ne Ue Ve Ce,
      hN (F+2*n), hU (F+2*n), hV (F+2*n), hC (F+2*n)]
  set c' : Ctx := { c with vars := [("n", (n:ℂ)), ("u", (u:ℂ)), ("v", (v:ℂ)),
                                    ("cin", (cin:ℂ))] ++ c.vars } with hc'
  have hvn : SExpr.evalF shDefs (F+2*n) c' (SExpr.var "n") = (n : ℂ) := valN_var _ _ _ _ _ rfl
  rw [valN_sum shDefs (F+2*n) c' "i" _ _ n
        (fun i => (Nat.xor (carryAtN i u v cin) (bitN u i)) * 2^i) hvn ?_,
      majWordN_foldl u v cin n]
  intro k hk
  set d : Ctx := c'.withVar "i" ((k:Nat):ℂ) with hd
  have hvi : ∀ f, SExpr.evalF shDefs f d (SExpr.var "i") = ((k:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; rfl)
  have hvu : ∀ f, SExpr.evalF shDefs f d (SExpr.var "u") = ((u:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; simp [Ctx.withVar, Ctx.lookupVar, hc'])
  have hvv : ∀ f, SExpr.evalF shDefs f d (SExpr.var "v") = ((v:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; simp [Ctx.withVar, Ctx.lookupVar, hc'])
  have hvc : ∀ f, SExpr.evalF shDefs f d (SExpr.var "cin") = ((cin:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; simp [Ctx.withVar, Ctx.lookupVar, hc'])
  have hca : SExpr.evalF shDefs (F+2*n) d
      (SExpr.app "carryAt" [.var "i", .var "u", .var "v", .var "cin"])
      = ((carryAtN k u v cin : Nat) : ℂ) := by
    have e : F + 2*n = (F + (2*n - 2*k - 1)) + (2*k+1) := by omega
    rw [e]
    exact sh_carryAt_value u v cin k (F + (2*n - 2*k - 1)) d _ _ _ _ hvi hvu hvv hvc
  have hbu : SExpr.evalF shDefs (F+2*n) d (SExpr.app "bit" [.var "u", .var "i"])
      = ((bitN u k : Nat) : ℂ) := by
    have e : F + 2*n = (F + 2*n - 1) + 1 := by omega
    rw [e]
    exact sh_bit_value (F + 2*n - 1) d _ _ u k (hvu _) (hvi _)
  exact evalF_mul_nat _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hca hbu)
    (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) (hvi _))

/-! ## the BIT form -/

/-- one cell of `majWord`, as a 0/1 literal of a Bool. -/
theorem majWord_cell_eq (B u v m : Nat) :
    Nat.xor (carryAtN m u v 0) (bitN u m)
      = if (cuccaro_carry (cuccaro_input_F B false u v) B m ^^ Nat.testBit u m) then 1 else 0 := by
  rw [carryAtN_eq_cuccaro_carry B u v m]
  unfold bitN
  cases cuccaro_carry (cuccaro_input_F B false u v) B m <;> cases Nat.testBit u m <;> rfl

theorem majWordN_lt (n u v : Nat) : majWordN n u v 0 < 2^n := by
  induction n with
  | zero => simp [majWordN]
  | succ m ih =>
      have hb : Nat.xor (carryAtN m u v 0) (bitN u m) ≤ 1 := by
        rw [majWord_cell_eq 0 u v m]
        cases (cuccaro_carry (cuccaro_input_F 0 false u v) 0 m ^^ Nat.testBit u m) <;> simp
      have hp : (2:Nat)^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
      show majWordN m u v 0 + (Nat.xor (carryAtN m u v 0) (bitN u m)) * 2^m < 2^(m+1)
      have := Nat.mul_le_mul_right (2^m) hb
      omega

/-- **`majWord n u v 0` IS THE CARRY-XOR-`a` WORD** — bit `j` is
    `c_j ⊕ a_j`, which is exactly what `cuccaro_maj_chain_at_carry_a` says the even wires hold. -/
theorem testBit_majWordN (B u v : Nat) :
    ∀ (n j : Nat), j < n →
      Nat.testBit (majWordN n u v 0) j
        = (cuccaro_carry (cuccaro_input_F B false u v) B j ^^ Nat.testBit u j) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : majWordN m u v 0 < 2^m := majWordN_lt m u v
      show Nat.testBit (majWordN m u v 0 + (Nat.xor (carryAtN m u v 0) (bitN u m)) * 2^m) j = _
      rw [majWord_cell_eq B u v m]
      by_cases hb : (cuccaro_carry (cuccaro_input_F B false u v) B m ^^ Nat.testBit u m) = true
      · rw [if_pos hb, Nat.one_mul, Nat.add_comm]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]
          rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega : j < m), ih j (by omega)]
      · rw [Bool.not_eq_true] at hb
        rw [if_neg (by simp [hb]), Nat.zero_mul, Nat.add_zero]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_lt_two_pow hlt, hb]
        · exact ih j (by omega)

/-! ## §N.7 **THE `majChain` ROW** — every part off the shelf

    ✅ CIRCUIT    majChain_lower                       the parse IS `cuccaro_maj_chain`
    ✅ SEMANTICS  c_eval_gateCom (§12)
    ✅ ASSUMES    adder_basisOf                        its writer IS `adder`'s, VERBATIM
    ✅ EVEN band  testBit_majWordN  ↔ cuccaro_maj_chain_at_carry_a
    ✅ ODD  band  testBit_xorNN     ↔ cuccaro_maj_chain_at_b_xor
    ✅ TOP  wire  carryAtN_eq_cuccaro_carry ↔ cuccaro_maj_chain_at_top_carry

`majChain_assumes : shMajChainReq.assumes = shAdderReq.assumes := rfl` — the two blocks share a
writer, so the `adder` row's hardest lemma is reused with no restatement.

The `b`-band matches only up to `Bool.xor_comm`: the corpus writes `xorN(n, u, v)` (so
`u_j ⊕ v_j`) and `cuccaro_maj_chain_at_b_xor` gives `b_j ⊕ a_j` = `v_j ⊕ u_j`.  Same value, opposite
argument order — worth checking rather than assuming, since a genuine swap would be a real defect.

Do NOT `set` the post-state: folding `Gate.applyNat (cuccaro_maj_chain N B) f0` into a local
blocks the `cuccaro_maj_chain_at_*` rewrites, which are stated on the unfolded application. -/

/-- the even band `q[base, base+2n : 2)` — the CARRY wires. -/
theorem wires_carryband (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.var "base")
          (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n"))) (SExpr.lit 2))
      = strideWires B 2 N := by
  rw [wires_strided_q de F c _ _ _ B (B+2*N) 2 hb
        (evalF_add_nat _ _ _ _ _ B (2*N) hb (evalF_mul_nat _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hn))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_top (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.one Space.q (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n"))))
      = [B + 2*N] := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires,
    valN_toN (evalF_add_nat _ _ _ _ _ B (2*N) hb (evalF_mul_nat _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hn)),
    hsp, Bool.false_eq_true, if_false]
  simp

theorem testBit_zero_of_bool (b : Bool) : Nat.testBit (if b then 1 else 0) 0 = b := by
  cases b <;> rfl

/-! ## the pins -/

theorem majChain_binders : shMajChainReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "n"))), ("v", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem majChain_assumes : shMajChainReq.assumes = shAdderReq.assumes := rfl

theorem majChain_ensures : shMajChainReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.tensor
          (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
            (Band.strided Space.q (.var "base")
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
          (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
          (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n")))))) } := rfl

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem majChain_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shMajChainReq shDefs (F + (2*N+1)) c dim
      (gateCom dim (cuccaro_maj_chain N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_maj_chain N B) :=
    Gate.WellTyped.mono
      ((cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N) (Nat.two_pow_pos N)).1).1 (by omega)
  refine specTriple_of_basis_relabel shMajChainReq shDefs (F + (2*N+1)) c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_maj_chain N B)
        (basisOf shDefs (F + (2*N+1)) c'
          (Writer.tensor
            (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
              (Writer.ketE (.var "v")
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (.var "u")
              (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
                (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
                (.lit 2)))) (fun _ => false)))
    majChain_assumes majChain_ensures rfl rfl ?_
  rw [majChain_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hbA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "base") = (B : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hnA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.pow (.lit 2) (.var "n"))) = 2^N :=
    fun d hd => valN_toN (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hd)
  have hjuN : ju < 2^N := by
    rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  have hin := adder_basisOf shDefs (F + (2*N+1)) cc B N ju jv hb hn (hu _) (hv _) hjuN hjvN
  set f0 := cuccaro_input_F B false ju jv with hf0
  -- the three ensures VALUES
  have hMW : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0 :=
    valN_toN (sh_majWord_value ju jv 0 N F cc _ _ _ _ hnA (hu) (hv) (fun f => evalF_lit_any _ _ _ _))
  have hXN : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv := by
    refine valN_toN ?_
    have e : F + (2*N+1) = (F + N) + (N+1) := by omega
    rw [e]
    exact sh_xorN_value ju jv N (F+N) cc _ _ _ hnA (hu) (hv)
  have hCA : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0 :=
    valN_toN (sh_carryAt_value ju jv 0 N F cc _ _ _ _ hnA (hu) (hv) (fun f => evalF_lit_any _ _ _ _))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carryband shDefs (F + (2*N+1)) cc B N hb hn,
               wires_odd shDefs (F + (2*N+1)) cc B N hb hn,
               wires_top shDefs (F + (2*N+1)) cc B N hb hn,
               hMW, hXN, hCA, List.mem_append] at hp
    simp only [hin]
    rcases hp with (hp | hp) | hp
    · -- the CARRY band (even wires) — `majWord`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem B 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf0]
      rw [testBit_majWordN B ju jv N q.2 hlt,
          cuccaro_maj_chain_at_carry_a N B f0 q.2 hlt, hf0, cuccaro_input_F_at_a]
    · -- the `b` band (odd wires) — `xorN`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf0]
      rw [testBit_xorNN ju jv N q.2 hlt,
          show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega,
          cuccaro_maj_chain_at_b_xor N B f0 q.2 hlt, hf0,
          cuccaro_input_F_at_a, cuccaro_input_F_at_b]
      exact Bool.xor_comm _ _
    · -- the TOP wire — `carryAt`
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨by omega, ?_⟩
      simp only [← hf0]
      rw [carryAtN_eq_cuccaro_carry B ju jv N, testBit_zero_of_bool,
          cuccaro_maj_chain_at_top_carry N B f0]
  · exact c_eval_gateCom _ hwt _

/-- **THE TWO HALVES MEET** for `majChain`. -/
theorem majChain_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "majChain" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shMajChainReq shDefs (F + (2*N+1)) c dim C := by
  rw [majChain_lower] at hC
  cases hC
  exact majChain_correct F c dim N B hnc hbc hdim

/-- ANTI-VACUITY: `B + 2*N + 1 ≤ dim` and `hC` discharged together at the smallest legal
    setting (`n = 1`, `base = 0`, `dim = 3`), `hC` from the corpus's own lowering. -/
theorem majChain_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shMajChainReq shDefs (F + (2*1+1)) c 3 (gateCom 3 (cuccaro_maj_chain 1 0)) :=
  majChain_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (majChain_lower 3 1 0)

/-! ## §N.8 **THE `umaChainRev` ROW** — three `rfl` pins do most of the work

THE CORPUS LINES ITS OWN BLOCKS UP, and three `rfl`s say so:
    `shUmaChainRevReq.assumes = shMajChainReq.ensures`   — the unzip starts where the zip ended
    `shUmaChainRevReq.ensures = shAdderReq.ensures`      — and finishes where the adder does
    `shUmaChainRevReq.binders = shAdderReq.binders`
So the `ensures` half is `adder_correct`'s cell argument REUSED VERBATIM, and the only new work is
the `assumes`: `majChain_post_basisOf`.

AND THE COMPOSITE IS DEFINITIONAL: `cuccaro_n_bit_adder_full = seq maj uma` and
`Gate.applyNat (seq a b) f = applyNat b (applyNat a f)`, so
`applyNat uma (applyNat maj f0) = applyNat adder f0` by `rfl` — which is what lets
`cuccaro_adder_correct_full` discharge this row's `ensures` even though the row is only the SECOND
half of the adder.

`majChain_post_basisOf` needs the FRAME lemmas (`cuccaro_maj_chain_frame_below` / `_above`),
because the two sides must agree OFF the band too: below `base` and above `base + 2n` the corpus
writes `false` while the Cuccaro side is `f0` untouched — and `f0` is only `false` there because
`u, v < 2^n`.  The binder bounds are load-bearing again.

The three bands EXACTLY tile `[base, base+2n]`: even offsets `0..2n-2`, odd `1..2n-1`, and the
top wire `2n`.  If they did not, the `funext` would have an uncovered case and the lemma would be
false, not merely hard. -/

/-! THE TWO PINS THAT MAKE THIS CHEAP -/

theorem umaChainRev_assumes : shUmaChainRevReq.assumes = shMajChainReq.ensures := rfl
theorem umaChainRev_ensures : shUmaChainRevReq.ensures = shAdderReq.ensures := rfl
theorem umaChainRev_binders : shUmaChainRevReq.binders = shAdderReq.binders := rfl

/-! the MID state: `majChain`'s `ensures` assignment IS `applyNat cuccaro_maj_chain` -/

theorem majChain_post_basisOf (F : Nat) (cc : Ctx) (B N ju jv : Nat)
    (hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F cc (SExpr.var "n") = (N : ℂ))
    (hMW : toN (SExpr.evalF shDefs F cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0)
    (hXN : toN (SExpr.evalF shDefs F cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv)
    (hCA : toN (SExpr.evalF shDefs F cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0)
    (hul : ju < 2^N) (hvl : jv < 2^N) :
    basisOf shDefs F cc
        (Writer.tensor
          (Writer.tensor
            (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
              (Band.strided Space.q (.var "base")
                (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
            (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
              (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
          (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
            (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))))))
        (fun _ => false)
      = Gate.applyNat (cuccaro_maj_chain N B) (cuccaro_input_F B false ju jv) := by
  funext w
  set f0 := cuccaro_input_F B false ju jv with hf0
  show writeBits (Band.wires shDefs F cc _) (toN (SExpr.evalF shDefs F cc _))
        (writeBits (Band.wires shDefs F cc _) (toN (SExpr.evalF shDefs F cc _))
          (writeBits (Band.wires shDefs F cc _) (toN (SExpr.evalF shDefs F cc _))
            (fun _ => false))) w = _
  rw [wires_carryband shDefs F cc B N hb hn, wires_odd shDefs F cc B N hb hn,
      wires_top shDefs F cc B N hb hn, hMW, hXN, hCA]
  show setAt (writeBits (strideWires (B+1) 2 N) (xorNN N ju jv)
              (writeBits (strideWires B 2 N) (majWordN N ju jv 0) (fun _ => false)))
        (B + 2*N) (Nat.testBit (carryAtN N ju jv 0) 0) w = _
  by_cases htop : w = B + 2*N
  · subst htop
    simp only [setAt, beq_self_eq_true, if_true]
    rw [carryAtN_eq_cuccaro_carry B ju jv N, testBit_zero_of_bool,
        cuccaro_maj_chain_at_top_carry N B f0]
  · have hb1 : ((w == (B + 2*N)) = false) := by simp [htop]
    simp only [setAt, hb1, Bool.false_eq_true, if_false]
    by_cases hlo : w < B
    · rw [writeBits_stride_off (B+1) 2 _ N _ w (fun i _ => by omega),
          writeBits_stride_off B 2 _ N _ w (fun i _ => by omega),
          cuccaro_maj_chain_frame_below N B f0 w hlo, hf0]
      unfold cuccaro_input_F
      rw [if_pos hlo]
    · by_cases hhi : B + 2*N + 1 ≤ w
      · rw [writeBits_stride_off (B+1) 2 _ N _ w (fun i _ => by omega),
            writeBits_stride_off B 2 _ N _ w (fun i _ => by omega),
            cuccaro_maj_chain_frame_above N B f0 w hhi, hf0]
        unfold cuccaro_input_F
        rw [if_neg hlo]
        simp only []
        by_cases hi0 : w - B = 0
        · omega
        · rw [if_neg hi0]
          by_cases hpar : (w - B) % 2 = 1
          · rw [if_pos hpar,
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hvl
                  (Nat.pow_le_pow_right (by omega) (by omega)))]
          · rw [if_neg hpar,
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hul
                  (Nat.pow_le_pow_right (by omega) (by omega)))]
      · -- inside the band, and not the top wire
        by_cases hpar : (w - B) % 2 = 1
        · -- the ODD band
          have hj : (w - B - 1)/2 < N := by omega
          have hw : w = (B+1) + 2 * ((w - B - 1)/2) := by omega
          rw [hw, writeBits_stride_at (B+1) 2 _ (by omega) N _ ((w - B - 1)/2) hj,
              testBit_xorNN ju jv N ((w - B - 1)/2) hj,
              show B + 1 + 2 * ((w-B-1)/2) = B + 2 * ((w-B-1)/2) + 1 by omega,
              cuccaro_maj_chain_at_b_xor N B f0 ((w - B - 1)/2) hj, hf0,
              cuccaro_input_F_at_a, cuccaro_input_F_at_b]
          exact Bool.xor_comm _ _
        · -- the EVEN band
          have hj : (w - B)/2 < N := by omega
          have hw : w = B + 2 * ((w - B)/2) := by omega
          rw [hw, writeBits_stride_off (B+1) 2 _ N _ (B + 2*((w-B)/2)) (fun i _ => by omega),
              writeBits_stride_at B 2 _ (by omega) N _ ((w - B)/2) hj,
              testBit_majWordN B ju jv N ((w - B)/2) hj,
              cuccaro_maj_chain_at_carry_a N B f0 ((w - B)/2) hj, hf0, cuccaro_input_F_at_a]

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem umaChainRev_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shUmaChainRevReq shDefs (F + (2*N+1)) c dim
      (gateCom dim (cuccaro_uma_chain_reverse N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_uma_chain_reverse N B) :=
    Gate.WellTyped.mono
      ((cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N) (Nat.two_pow_pos N)).1).2 (by omega)
  refine specTriple_of_basis_relabel shUmaChainRevReq shDefs (F + (2*N+1)) c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_uma_chain_reverse N B)
        (basisOf shDefs (F + (2*N+1)) c'
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
                (Band.strided Space.q (.var "base")
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
              (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
              (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))))))
          (fun _ => false)))
    umaChainRev_assumes umaChainRev_ensures rfl rfl ?_
  rw [umaChainRev_binders, adder_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hnA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.var "n") = (N : ℂ) ->
      toN (SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.pow (.lit 2) (.var "n"))) = 2^N :=
    fun d hd => valN_toN (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hd)
  have hjuN : ju < 2^N := by rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  have hMW : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0 :=
    valN_toN (sh_majWord_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => evalF_lit_any _ _ _ _))
  have hXN : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv := by
    refine valN_toN ?_
    have e : F + (2*N+1) = (F + N) + (N+1) := by omega
    rw [e]
    exact sh_xorN_value ju jv N (F+N) cc _ _ _ hnA hu hv
  have hCA : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0 :=
    valN_toN (sh_carryAt_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => evalF_lit_any _ _ _ _))
  have hmid := majChain_post_basisOf (F + (2*N+1)) cc B N ju jv hb (hnA _) hMW hXN hCA hjuN hjvN
  have hfull := cuccaro_adder_correct_full N B ju jv hjuN hjvN
  set f0 := cuccaro_input_F B false ju jv with hf0
  -- the composite IS the full adder, definitionally
  have hcomp : Gate.applyNat (cuccaro_uma_chain_reverse N B)
      (Gate.applyNat (cuccaro_maj_chain N B) f0)
      = Gate.applyNat (cuccaro_n_bit_adder_full N B) f0 := rfl
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F + (2*N+1)) cc B hb,
               wires_odd shDefs (F + (2*N+1)) cc B N hb (hnA _),
               wires_even shDefs (F + (2*N+1)) cc B N hb (hnA _), List.mem_append] at hp
    have hV : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
        (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n"))))
        = (ju + jv) % 2^N :=
      valN_toN (valN_mod _ _ _ _ _ (ju+jv) (2^N)
        (evalF_add_nat _ _ _ _ _ ju jv (hu _) (hv _))
        (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) (hnA _)) (Nat.two_pow_pos N))
    simp only [hmid, hcomp]
    rcases hp with (hp | hp) | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, hfull.2.2.2⟩
    · simp only [hV, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe]
      have hh := cuccaro_target_val_testBit N B
        (Gate.applyNat (cuccaro_n_bit_adder_full N B) f0) q.2 hlt
      rw [hfull.2.1] at hh
      rw [show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega, ← hh]
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, valN_toN (hu _)]
      have hh := cuccaro_read_val_testBit N B
        (Gate.applyNat (cuccaro_n_bit_adder_full N B) f0) q.2 hlt
      rw [hfull.2.2.1] at hh
      rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega, ← hh]
  · exact c_eval_gateCom _ hwt _

theorem umaChainRev_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "umaChainRev" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shUmaChainRevReq shDefs (F + (2*N+1)) c dim C := by
  rw [umaChainRev_lower] at hC
  cases hC
  exact umaChainRev_correct F c dim N B hnc hbc hdim

/-- ANTI-VACUITY at the smallest legal setting, `hC` from the corpus's own lowering. -/
theorem umaChainRev_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shUmaChainRevReq shDefs (F + (2*1+1)) c 3
      (gateCom 3 (cuccaro_uma_chain_reverse 1 0)) :=
  umaChainRev_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (umaChainRev_lower 3 1 0)

/-! ## §N.9 **THE `majChainInv` ROW** — the channel is the IDENTITY, and that is a theorem

Three more `rfl` pins:
    `shMajChainInvReq.assumes = shMajChainReq.ensures`   — it starts where `majChain` ended
    `shMajChainInvReq.ensures = shAdderReq.assumes`      — and lands back on the INPUT encoding
    `shMajChainInvReq.binders = shAdderReq.binders`
So this block says "the inverse chain undoes the chain", and
`cuccaro_maj_chain_inv_after_chain_eq_id` says exactly that, already proved.  The `ensures` cells
are then just `cuccaro_input_F_at_c_in` / `_at_b` / `_at_a` — the register read-backs.

THE SHAPE IS `umaChainRev`'s, REUSED: `cuccaro_maj_chain_inv (n+1) q = seq (inv n (q+2)) (MAJ_inv q …)`
peels the same end as `cuccaro_uma_chain_reverse`, so §12b's `downGate` / `toBaseCom_downFrom_gate`
/ `downGate_succ_outer` apply unchanged.  `MAJinv`'s `.prog` body is `cuccaro_MAJ_inv` verbatim.

`cuccaro_maj_chain_inv` lives in `CuccaroSQIRStyle.lean`, NOT `CuccaroFull.lean` — the forward
chain and its inverse are in different files, which is why the first search for it came up empty. -/

/-! THE PINS — the corpus lines these up too -/

theorem majChainInv_assumes : shMajChainInvReq.assumes = shMajChainReq.ensures := rfl
theorem majChainInv_ensures : shMajChainInvReq.ensures = shAdderReq.assumes := rfl
theorem majChainInv_binders : shMajChainInvReq.binders = shAdderReq.binders := rfl

/-! the SHAPE — `unrollDown` again, and `cuccaro_maj_chain_inv` peels the same way -/

theorem cuccaro_maj_chain_inv_eq_downGate :
    ∀ (n q : Nat),
      cuccaro_maj_chain_inv n q
        = downGate (fun k => cuccaro_MAJ_inv (q + 2*k) (q + 2*k + 1) (q + 2*k + 2)) Gate.I n := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ m ih =>
      intro q
      have hfun : (fun k => cuccaro_MAJ_inv (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2))
                = (fun k => cuccaro_MAJ_inv ((q+2) + 2*k) ((q+2) + 2*k + 1) ((q+2) + 2*k + 2)) := by
        funext k
        have e : q + 2*(k+1) = (q+2) + 2*k := by omega
        rw [e]
      rw [downGate_succ_outer, hfun, ← ih (q+2)]
      show Gate.seq (cuccaro_maj_chain_inv m (q+2)) (cuccaro_MAJ_inv q (q+1) (q+2))
          = Gate.seq (cuccaro_maj_chain_inv m (q+2))
              (cuccaro_MAJ_inv (q + 2*0) (q + 2*0 + 1) (q + 2*0 + 2))
      norm_num

theorem majinvCell_lower_G (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env
        (Circ.call "MAJinv" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_MAJ_inv a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt shGadgets [] (F+4) env
      (Circ.call "MAJinv" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+(a+1)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

theorem majChainInv_unroll_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "MAJinv" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_downFrom_gate [] venv 0 _
        (fun k => cuccaro_MAJ_inv (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => majinvCell_lower_G dim (B + 2*k) F _ venv) N Circ.skip Gate.I rfl,
      cuccaro_maj_chain_inv_eq_downGate N B]

theorem majChainInv_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "majChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) :=
  majChainInv_unroll_lower_G dim N B (F+2) env venv

theorem majinvCell_lower (dim N B k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
        (Circ.call "MAJinv" cellArgs MapExpr.idM)).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_MAJ_inv (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))) :=
  majinvCell_lower_G dim (B + 2*k) F _ _

theorem majChainInv_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "majChainInv" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) :=
  majChainInv_lower_G dim N B F _ _

theorem majChainInv_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "majChainInv" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) := majChainInv_lower_F dim N B 0

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem majChainInv_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shMajChainInvReq shDefs (F + (2*N+1)) c dim
      (gateCom dim (cuccaro_maj_chain_inv N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_maj_chain_inv N B) :=
    cuccaro_maj_chain_inv_wellTyped N B dim (by omega)
  refine specTriple_of_basis_relabel shMajChainInvReq shDefs (F + (2*N+1)) c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_maj_chain_inv N B)
        (basisOf shDefs (F + (2*N+1)) c'
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
                (Band.strided Space.q (.var "base")
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
              (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
              (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))))))
          (fun _ => false)))
    majChainInv_assumes majChainInv_ensures rfl rfl ?_
  rw [majChainInv_binders, adder_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hnA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.pow (.lit 2) (.var "n"))) = 2^N :=
    fun d hd => valN_toN (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hd)
  have hjuN : ju < 2^N := by rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  have hMW : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0 :=
    valN_toN (sh_majWord_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => evalF_lit_any _ _ _ _))
  have hXN : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv := by
    refine valN_toN ?_
    have e : F + (2*N+1) = (F + N) + (N+1) := by omega
    rw [e]
    exact sh_xorN_value ju jv N (F+N) cc _ _ _ hnA hu hv
  have hCA : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0 :=
    valN_toN (sh_carryAt_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => evalF_lit_any _ _ _ _))
  have hmid := majChain_post_basisOf (F + (2*N+1)) cc B N ju jv hb (hnA _) hMW hXN hCA hjuN hjvN
  -- the inverse UNDOES the chain: the whole channel is the IDENTITY on the input encoding
  have hid : Gate.applyNat (cuccaro_maj_chain_inv N B)
      (Gate.applyNat (cuccaro_maj_chain N B) (cuccaro_input_F B false ju jv))
      = cuccaro_input_F B false ju jv :=
    cuccaro_maj_chain_inv_after_chain_eq_id N B _
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F + (2*N+1)) cc B hb,
               wires_odd shDefs (F + (2*N+1)) cc B N hb (hnA _),
               wires_even shDefs (F + (2*N+1)) cc B N hb (hnA _),
               valN_toN (hu _), valN_toN (hv _), List.mem_append] at hp
    simp only [hmid, hid]
    rcases hp with (hp | hp) | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, cuccaro_input_F_at_c_in B false ju jv⟩
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      exact cuccaro_input_F_at_b B q.2 false ju jv
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      exact cuccaro_input_F_at_a B q.2 false ju jv
  · exact c_eval_gateCom _ hwt _

theorem majChainInv_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "majChainInv" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shMajChainInvReq shDefs (F + (2*N+1)) c dim C := by
  rw [majChainInv_lower] at hC
  cases hC
  exact majChainInv_correct F c dim N B hnc hbc hdim

/-- ANTI-VACUITY at the smallest legal setting, `hC` from the corpus's own lowering. -/
theorem majChainInv_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shMajChainInvReq shDefs (F + (2*1+1)) c 3
      (gateCom 3 (cuccaro_maj_chain_inv 1 0)) :=
  majChainInv_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (majChainInv_lower 3 1 0)

end FormalRV.QParamSpec.CorpusShor
