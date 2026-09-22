/-
  FormalRV.Audit.GidneyEkera2021.Semantic.PowerProduct — `powerProduct`'s row.

  Built in the `copyWindowTo` order: the `Nat`/`Bool` MODEL first (§6), the value chain that ties
  it to the artifact's own `define` (§6b), the circuit's classical ACT and its 2-D tree induction
  (§6c–§6e), and the LOWERING (§6f).
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom

qparmspec_def gePPReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "powerProduct"

/-! ## §6 THE `ppSpec` MODEL — `Nat` and `Bool`, and NO PARSE IN IT

★ Built first and on its own, exactly as `copyWindowTo`'s model was: a fuel error downstream cannot
change what these say, and each line can be read against `60_GE2021.prog:49` by eye —

    define ppSpec(k, a, S) = Π j < k . (1 - bit(S, j) + bit(S, j)*bit(a, j))

⚠ `ppSpec` is declared IDENTICALLY in `70_Gidney2025.prog`, so when that lane needs it this section
MOVES to a shared home rather than being copied. -/

/-- one factor, transcribed operator-for-operator.  ⚠ NOT simplified to an `if`: the model must be
about what the artifact SAYS.  That it IS an `if` is `ppFactor_eq`, a theorem. -/
def ppFactor (a S j : Nat) : Nat := 1 - bitN S j + bitN S j * bitN a j

/-- the product, folded exactly as `valN_prod` folds a `Π`. -/
def ppProd (a S : Nat) : Nat → Nat
  | 0     => 1
  | m + 1 => ppProd a S m * ppFactor a S m

/-- ★ the same predicate as a `Bool`: **every index `S` SELECTS must be SET in `a`.**  This is what
a wire of the product tree holds, and it is the invariant the circuit maintains. -/
def ppUpto (a S : Nat) : Nat → Bool
  | 0     => true
  | m + 1 => ppUpto a S m && (!Nat.testBit S m || Nat.testBit a m)

theorem ppFactor_eq (a S j : Nat) :
    ppFactor a S j = if (!Nat.testBit S j || Nat.testBit a j) then 1 else 0 := by
  unfold ppFactor bitN
  cases Nat.testBit S j <;> cases Nat.testBit a j <;> decide

theorem ppProd_eq (a S : Nat) : ∀ m : Nat, ppProd a S m = if ppUpto a S m then 1 else 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih =>
      show ppProd a S n * ppFactor a S n = _
      rw [ih, ppFactor_eq]
      show _ = if (ppUpto a S n && (!Nat.testBit S n || Nat.testBit a n)) then 1 else 0
      cases ppUpto a S n <;> cases (!Nat.testBit S n || Nat.testBit a n) <;> simp

/-- ★★ …and a WIRE reads bit `0` of it. -/
theorem testBit_ppProd (a S m : Nat) : Nat.testBit (ppProd a S m) 0 = ppUpto a S m := by
  rw [ppProd_eq]
  cases ppUpto a S m <;> decide

/-- ★★★ the fold `valN_prod` produces IS `ppProd` — the bridge from the `Π` arm to the model. -/
theorem foldl_ppFactor (a S : Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc j => acc * ppFactor a S j) 1 = ppProd a S m := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-! ### §6a THE TWO TREE STEPS, ARITHMETICALLY

★★★★★★ These are the whole mathematical content of `powerProduct`, and they are about `Nat` alone.
Trip `i` of the circuit writes wire `ppBase + S + 2^i` from wire `ppBase + S` and address bit `i`;
these say that is exactly right, for every `S < 2^i`. -/

/-- a selector below `2^m` does not select index `m`, so extending the range changes nothing. -/
theorem ppUpto_lt (a S m : Nat) (hS : S < 2 ^ m) : ppUpto a S (m + 1) = ppUpto a S m := by
  -- ⚠ THE PARENS ARE LOAD-BEARING.  `show A && B = C` parses as `(A && (B = C)) = true` under
  --   Bool coercion, which is not the goal.
  show (ppUpto a S m && (!Nat.testBit S m || Nat.testBit a m)) = ppUpto a S m
  rw [Nat.testBit_lt_two_pow hS]
  simp

/-- ★★★★★★ **THE STEP.**  Setting index `m` on a selector below `2^m` conjoins address bit `m`.
⚠ `Nat.testBit (S + 2^m) j` for `j < m` is `Nat.testBit S j` and at `j = m` is `true` — that is the
disjoint-bit-ranges fact, and it is why `hS : S < 2^m` cannot be dropped. -/
theorem ppUpto_add_two_pow (a S m : Nat) (hS : S < 2 ^ m) :
    ppUpto a (S + 2 ^ m) (m + 1) = (ppUpto a S m && Nat.testBit a m) := by
  have hlow : ∀ j : Nat, j < m → Nat.testBit (S + 2 ^ m) j = Nat.testBit S j := by
    intro j hj
    rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj]
  have htop : Nat.testBit (S + 2 ^ m) m = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hS]
    simp
  have hpre : ∀ n : Nat, n ≤ m → ppUpto a (S + 2 ^ m) n = ppUpto a S n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        show (ppUpto a (S + 2 ^ m) i
              && (!Nat.testBit (S + 2 ^ m) i || Nat.testBit a i))
            = (ppUpto a S i && (!Nat.testBit S i || Nat.testBit a i))
        rw [ih (by omega), hlow i (by omega)]
  show (ppUpto a (S + 2 ^ m) m && (!Nat.testBit (S + 2 ^ m) m || Nat.testBit a m))
      = (ppUpto a S m && Nat.testBit a m)
  rw [hpre m (le_refl m), htop]
  simp

/-! ### §6b THE VALUE CHAIN — `ppSpec` EVALUATES TO `ppProd`

★ This is what makes §6 a statement about `60_GE2021.prog` rather than free-floating arithmetic:
the `rfl` pin below is the artifact's own `define`, and the theorem after it says the parser's
`Π` arm computes the model.

⚠ FUEL `F + 2`: the `Π` body contains `bit(…)` applications, and `.app` is the one fuel-consuming
arm.  `valN_prod` reads the body at the SAME fuel it is handed, so the `bit`s must still have one
level left — `bit_value_gen` concludes at `F+1` from arguments at `F`. -/

/-- the parsed body of `ppSpec`, named so the structure instance fits on one line. -/
def ppSpecBody : SExpr :=
  SExpr.prod "j" (.var "k")
    (((SExpr.lit 1).sub (SExpr.app "bit" [.var "S", .var "j"])).add
      ((SExpr.app "bit" [.var "S", .var "j"]).mul (SExpr.app "bit" [.var "a", .var "j"])))

/-- ⚠ THE PIN.  If `60_GE2021.prog` re-spells `ppSpec`, this breaks before any row does. -/
theorem ge_ppSpec_lookup : geDefs.find? (fun p => p.1 == "ppSpec")
    = some ("ppSpec", { params := ["k", "a", "S"], body := ppSpecBody }) := rfl

/-- ★★★★★ one factor of the `Π`, evaluated. -/
theorem ge_ppFactor_value (F : Nat) (c : Ctx) (a S j : Nat)
    (ha : SExpr.evalF geDefs F c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs F c (SExpr.var "S") = (S : ℂ))
    (hj : SExpr.evalF geDefs F c (SExpr.var "j") = (j : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (((SExpr.lit 1).sub (SExpr.app "bit" [.var "S", .var "j"])).add
          ((SExpr.app "bit" [.var "S", .var "j"]).mul (SExpr.app "bit" [.var "a", .var "j"])))
      = ((ppFactor a S j : Nat) : ℂ) := by
  have hbS : SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [.var "S", .var "j"])
      = ((bitN S j : Nat) : ℂ) := bit_value_gen geDefs ge_bit_lookup F c _ _ S j hS hj
  have hba : SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [.var "a", .var "j"])
      = ((bitN a j : Nat) : ℂ) := bit_value_gen geDefs ge_bit_lookup F c _ _ a j ha hj
  refine valN_add geDefs (F + 1) c _ _ (1 - bitN S j) (bitN S j * bitN a j) ?_ ?_
  · exact valN_sub geDefs (F + 1) c _ _ 1 (bitN S j) (valN_lit _ _ _ _) hbS
      (by have := bitN_lt_two S j; omega)
  · exact valN_mul geDefs (F + 1) c _ _ _ _ hbS hba

/-- ★★★★★★ **`ppSpec(k, a, S)` IS `ppProd a S k`** — the `Π` arm, `bit`, and the ℕ-subtraction
side condition, all discharged.  ⚠ `valN_sub`'s `hle` is where `bitN ≤ 1` is spent: ℂ subtraction
is honest and ℕ subtraction is MONUS, and they agree only because the factor is a bit. -/
theorem ge_ppSpec_value (F : Nat) (c : Ctx) (k a S : Nat)
    (hk : SExpr.evalF geDefs (F + 1) c (SExpr.var "k") = (k : ℂ))
    (ha : SExpr.evalF geDefs (F + 1) c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs (F + 1) c (SExpr.var "S") = (S : ℂ)) :
    SExpr.evalF geDefs (F + 2) c
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
      = ((ppProd a S k : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 2) c
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
      = SExpr.evalF geDefs (F + 1)
          { c with vars := [("k", SExpr.evalF geDefs (F + 1) c (SExpr.var "k")),
                            ("a", SExpr.evalF geDefs (F + 1) c (SExpr.var "a")),
                            ("S", SExpr.evalF geDefs (F + 1) c (SExpr.var "S"))] ++ c.vars }
          ppSpecBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [ge_ppSpec_lookup]
    rfl
  rw [hunf, hk, ha, hS]
  set c' : Ctx := { c with vars := [("k", ((k : Nat) : ℂ)), ("a", ((a : Nat) : ℂ)),
                                    ("S", ((S : Nat) : ℂ))] ++ c.vars } with hc'
  have hkc : SExpr.evalF geDefs (F + 1) c' (SExpr.var "k") = (k : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hc']; simp [Ctx.lookupVar])
  rw [ppSpecBody,
      valN_prod geDefs (F + 1) c' "j" (.var "k") _ k (fun j => ppFactor a S j) hkc ?_,
      foldl_ppFactor]
  intro j _hj
  refine ge_ppFactor_value F (c'.withVar "j" ((j : Nat) : ℂ)) a S j ?_ ?_ ?_
  · refine valN_var _ _ _ _ _ ?_; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  · refine valN_var _ _ _ _ _ ?_; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  · refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]

/-! ### §6c THE CIRCUIT'S CLASSICAL ACT, AND ITS FOLD — still no parse

★ The two loops of `powerProduct`, as `BasisFn` maps.  ⚠ Each mirrors its gate exactly:
`Gate.CX c t` is `update f t (xor (f t) (f c))` and `Gate.CCX a b c` is
`update f c (xor (f c) (f a && f b))`.

★★ THE ONE STRUCTURAL FACT THAT MAKES THIS TRACTABLE: within an outer trip `i`, every WRITE lands
in `[ppBase + 2^i, ppBase + 2^(i+1))` and every READ comes from `[ppBase, ppBase + 2^i)` or from
`addrBase + i`.  So the inner loop never reads what it has written, and each cell may be computed
from the state the trip STARTED in. -/

/-- inner trip `s` of outer trip `i` — the `CCX`.  ⚠ The loop is written `for 1 ≤ S < 2^i`, and
`elab_forRange` re-indexes it from `0`, so trip `s` is selector `S = 1 + s`. -/
noncomputable def ppInnerAct (addrBase ppBase i : Nat) (s : Nat) (g : BasisFn) : BasisFn :=
  update g (ppBase + (1 + s) + 2 ^ i)
    (xor (g (ppBase + (1 + s) + 2 ^ i)) (g (ppBase + (1 + s)) && g (addrBase + i)))

/-- the whole of outer trip `t` — the `CX` that seeds `S = 0`, then the inner loop.
⚠ `i = 1 + t` for the same re-indexing reason. -/
noncomputable def ppOuterAct (addrBase ppBase : Nat) (t : Nat) (g : BasisFn) : BasisFn :=
  (List.range (2 ^ (1 + t) - 1)).foldl (fun g s => ppInnerAct addrBase ppBase (1 + t) s g)
    (update g (ppBase + 2 ^ (1 + t))
      (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))

/-- ★★★★★ **THE INNER FOLD, BOTH HALVES AT ONCE.**  A wire the loop never names is untouched; a
wire it does name is computed from the state the loop STARTED in — which is sound precisely
because the reads and the writes are disjoint. -/
theorem ppInner_fold (addrBase ppBase i k : Nat) (hik : i < k) (hsep : addrBase + k ≤ ppBase)
    (g : BasisFn) :
    ∀ m : Nat, m < 2 ^ i →
      (∀ w : Nat, (∀ s : Nat, s < m → w ≠ ppBase + (1 + s) + 2 ^ i) →
          (List.range m).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g w = g w)
      ∧ (∀ s : Nat, s < m →
          (List.range m).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g (ppBase + (1 + s) + 2 ^ i)
            = xor (g (ppBase + (1 + s) + 2 ^ i))
                (g (ppBase + (1 + s)) && g (addrBase + i))) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun w _ => rfl, fun s hs => absurd hs (by omega)⟩
  | succ n ih =>
      intro hn
      obtain ⟨ihoff, ihat⟩ := ih (by omega)
      have hstep : (List.range (n + 1)).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g
          = ppInnerAct addrBase ppBase i n
              ((List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g) := by
        rw [List.range_succ, List.foldl_append]; rfl
      -- the three wires trip `n` reads, all untouched by trips `< n`
      have hT : (List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g
            (ppBase + (1 + n) + 2 ^ i) = g (ppBase + (1 + n) + 2 ^ i) :=
        ihoff _ (fun s hs => by omega)
      have hR : (List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g (ppBase + (1 + n))
            = g (ppBase + (1 + n)) :=
        ihoff _ (fun s hs => by have : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow; omega)
      have hA : (List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g (addrBase + i)
            = g (addrBase + i) :=
        ihoff _ (fun s hs => by omega)
      refine ⟨fun w hw => ?_, fun s hs => ?_⟩
      · rw [hstep]
        show update _ _ _ w = _
        rw [update, if_neg (hw n (by omega)), ihoff w (fun s hs => hw s (by omega))]
      · rw [hstep]
        by_cases hsn : s = n
        · subst hsn
          show update _ _ _ (ppBase + (1 + s) + 2 ^ i) = _
          rw [update, if_pos rfl, hT, hR, hA]
        · show update _ _ _ (ppBase + (1 + s) + 2 ^ i) = _
          rw [update, if_neg (by omega), ihat s (by omega)]

/-- a selector that selects NOTHING is satisfied by every address. -/
theorem ppUpto_zero (a : Nat) : ∀ m : Nat, ppUpto a 0 m = true := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih =>
      show (ppUpto a 0 n && (!Nat.testBit 0 n || Nat.testBit a n)) = true
      rw [ih]; simp

/-- ★★★★★★ **ONE OUTER TRIP EXTENDS THE TREE BY ONE LEVEL.**

Trip `t` (address index `i = 1 + t`) takes a state in which the wires below `2^i` already hold
`ppUpto a · i` and everything above is still clean, and leaves the wires below `2^(i+1)` holding
`ppUpto a · (i+1)`.  ⚠ The three conclusions must be proved TOGETHER: the next trip needs the
clean-above part and the address band as much as it needs the values. -/
theorem ppOuter_step (addrBase ppBase k a t : Nat) (hik : 1 + t < k)
    (hsep : addrBase + k ≤ ppBase) (g : BasisFn)
    (hlow : ∀ S : Nat, S < 2 ^ (1 + t) → g (ppBase + S) = ppUpto a S (1 + t))
    (hhigh : ∀ S : Nat, 2 ^ (1 + t) ≤ S → S < 2 ^ k → g (ppBase + S) = false)
    (haddr : ∀ j : Nat, j < k → g (addrBase + j) = Nat.testBit a j) :
    (∀ S : Nat, S < 2 ^ (1 + t + 1) →
        ppOuterAct addrBase ppBase t g (ppBase + S) = ppUpto a S (1 + t + 1))
    ∧ (∀ S : Nat, 2 ^ (1 + t + 1) ≤ S → S < 2 ^ k →
        ppOuterAct addrBase ppBase t g (ppBase + S) = false)
    ∧ (∀ j : Nat, j < k → ppOuterAct addrBase ppBase t g (addrBase + j) = Nat.testBit a j) := by
  set i : Nat := 1 + t with hi
  have hp : (2 : Nat) ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
  have hik' : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow
  -- ★ the `CX` that seeds selector `2^i`
  set g1 : BasisFn := update g (ppBase + 2 ^ i)
      (xor (g (ppBase + 2 ^ i)) (g (addrBase + i))) with hg1
  have hg1top : g1 (ppBase + 2 ^ i) = Nat.testBit a i := by
    rw [hg1, update, if_pos rfl, hhigh (2 ^ i) (le_refl _) (by omega),
        haddr i (by omega)]
    simp
  have hg1off : ∀ w : Nat, w ≠ ppBase + 2 ^ i → g1 w = g w := by
    intro w hw; rw [hg1, update, if_neg hw]
  obtain ⟨hoff, hat⟩ := ppInner_fold addrBase ppBase i k (by omega) hsep g1 (2 ^ i - 1) (by omega)
  show _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    by_cases hlt : S < 2 ^ i
    · -- BELOW the new level: untouched, and `ppUpto` does not change
      rw [show ppOuterAct addrBase ppBase t g (ppBase + S)
            = (List.range (2 ^ i - 1)).foldl
                (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + S) from rfl,
          hoff _ (fun s hs => by omega), hg1off _ (by omega), hlow S hlt,
          ppUpto_lt a S i hlt]
    · by_cases heq : S = 2 ^ i
      · -- the seeded selector
        subst heq
        rw [show ppOuterAct addrBase ppBase t g (ppBase + 2 ^ i)
              = (List.range (2 ^ i - 1)).foldl
                  (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + 2 ^ i) from rfl,
            hoff _ (fun s hs => by omega), hg1top]
        have := ppUpto_add_two_pow a 0 i (by omega)
        simp only [Nat.zero_add] at this
        rw [this, ppUpto_zero a i]
        simp
      · -- ABOVE it: written by inner trip `S - 2^i - 1`
        have hsm : S - 2 ^ i - 1 < 2 ^ i - 1 := by omega
        -- ⚠ THE WIRE INDEX AND THE VALUE MUST BE REWRITTEN SEPARATELY.  `ppInner_fold` names the
        --   wire `ppBase + (1+s) + 2^i` (left-nested); rewriting `S` everywhere produces
        --   `ppBase + (1+s+2^i)` and the `rw` then finds nothing.
        have hidx : ppBase + S = ppBase + (1 + (S - 2 ^ i - 1)) + 2 ^ i := by omega
        have hval : S = 1 + (S - 2 ^ i - 1) + 2 ^ i := by omega
        -- ⚠ EACH READ NAMED EXPLICITLY.  Three `rw [hg1off _ (by omega)]` in a chain let `rw`
        --   pick the FIRST match for `w` and then hand the wrong side goal to `omega`.
        have hA1 : ppBase + (1 + (S - 2 ^ i - 1)) + 2 ^ i
            = ppBase + (1 + (S - 2 ^ i - 1) + 2 ^ i) := by omega
        have e1 : g1 (ppBase + (1 + (S - 2 ^ i - 1)) + 2 ^ i) = false := by
          rw [hA1, hg1off _ (by omega)]
          exact hhigh _ (by omega) (by omega)
        have e2 : g1 (ppBase + (1 + (S - 2 ^ i - 1)))
            = ppUpto a (1 + (S - 2 ^ i - 1)) i := by
          rw [hg1off _ (by omega)]
          exact hlow _ (by omega)
        have e3 : g1 (addrBase + i) = Nat.testBit a i := by
          rw [hg1off _ (by omega)]
          exact haddr i (by omega)
        rw [show ppOuterAct addrBase ppBase t g (ppBase + S)
              = (List.range (2 ^ i - 1)).foldl
                  (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + S) from rfl,
            hidx, hat _ hsm, e1, e2, e3]
        conv_rhs => rw [hval]
        rw [ppUpto_add_two_pow a (1 + (S - 2 ^ i - 1)) i (by omega)]
        simp
  · intro S hS hSk
    rw [show ppOuterAct addrBase ppBase t g (ppBase + S)
          = (List.range (2 ^ i - 1)).foldl
              (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + S) from rfl,
        hoff _ (fun s hs => by omega), hg1off _ (by omega), hhigh S (by omega) hSk]
  · intro j hj
    rw [show ppOuterAct addrBase ppBase t g (addrBase + j)
          = (List.range (2 ^ i - 1)).foldl
              (fun h s => ppInnerAct addrBase ppBase i s h) g1 (addrBase + j) from rfl,
        hoff _ (fun s hs => by omega), hg1off _ (by omega), haddr j hj]

/-! ### §6d THE WHOLE ACT — the prefix, then the outer fold -/

noncomputable def ppFold (addrBase ppBase : Nat) (m : Nat) (g : BasisFn) : BasisFn :=
  (List.range m).foldl (fun h t => ppOuterAct addrBase ppBase t h) g

theorem ppFold_succ (addrBase ppBase m : Nat) (g : BasisFn) :
    ppFold addrBase ppBase (m + 1) g
      = ppOuterAct addrBase ppBase m (ppFold addrBase ppBase m g) := by
  unfold ppFold
  rw [List.range_succ, List.foldl_append]
  rfl

/-- ★★★★★★ **THE TREE, AFTER `m` OUTER TRIPS.**  `ppOuter_step`, iterated. -/
theorem ppFold_bands (addrBase ppBase k a : Nat) (hsep : addrBase + k ≤ ppBase) (g : BasisFn)
    (hlow : ∀ S : Nat, S < 2 ^ 1 → g (ppBase + S) = ppUpto a S 1)
    (hhigh : ∀ S : Nat, 2 ^ 1 ≤ S → S < 2 ^ k → g (ppBase + S) = false)
    (haddr : ∀ j : Nat, j < k → g (addrBase + j) = Nat.testBit a j) :
    ∀ m : Nat, m + 1 ≤ k →
      (∀ S : Nat, S < 2 ^ (m + 1) →
          ppFold addrBase ppBase m g (ppBase + S) = ppUpto a S (m + 1))
      ∧ (∀ S : Nat, 2 ^ (m + 1) ≤ S → S < 2 ^ k →
          ppFold addrBase ppBase m g (ppBase + S) = false)
      ∧ (∀ j : Nat, j < k →
          ppFold addrBase ppBase m g (addrBase + j) = Nat.testBit a j) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hlow, hhigh, haddr⟩
  | succ n ih =>
      intro hn
      obtain ⟨il, ih2, ia⟩ := ih (by omega)
      rw [ppFold_succ]
      -- ⚠ `ppOuter_step` indexes by `1 + t`; the fold's invariant is at `n + 1`.  They are the
      --   same number and NOT the same term.
      have hcomm : 1 + n = n + 1 := by omega
      have hstep := ppOuter_step addrBase ppBase k a n (by omega) hsep
        (ppFold addrBase ppBase n g)
        (by rw [hcomm]; exact il) (by rw [hcomm]; exact ih2) ia
      obtain ⟨sl, sh, sa⟩ := hstep
      refine ⟨fun S hS => ?_, fun S hS hSk => ?_, sa⟩
      · have := sl S (by rw [hcomm] at *; omega)
        rw [this, hcomm]
      · exact sh S (by rw [hcomm] at *; omega) hSk

/-! ### §6e THE PREFIX — `X(ppBase)` then `CX(addrBase, ppBase+1)`

★ Two gates, and they establish the fold's base case: selector `0` (the empty product) is `1`,
selector `1` is address bit `0`. -/

noncomputable def ppPrefixAct (addrBase ppBase : Nat) (g : BasisFn) : BasisFn :=
  update (update g ppBase (!g ppBase)) (ppBase + 1)
    (xor ((update g ppBase (!g ppBase)) (ppBase + 1))
      ((update g ppBase (!g ppBase)) addrBase))

theorem ppPrefix_bands (addrBase ppBase k a : Nat) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (g : BasisFn)
    (hz : ∀ S : Nat, S < 2 ^ k → g (ppBase + S) = false)
    (haddr : ∀ j : Nat, j < k → g (addrBase + j) = Nat.testBit a j) :
    (∀ S : Nat, S < 2 ^ 1 → ppPrefixAct addrBase ppBase g (ppBase + S) = ppUpto a S 1)
    ∧ (∀ S : Nat, 2 ^ 1 ≤ S → S < 2 ^ k →
        ppPrefixAct addrBase ppBase g (ppBase + S) = false)
    ∧ (∀ j : Nat, j < k → ppPrefixAct addrBase ppBase g (addrBase + j) = Nat.testBit a j) := by
  have h2k : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have haddr0 : g addrBase = Nat.testBit a 0 := by
    have := haddr 0 hk; simpa using this
  refine ⟨fun S hS => ?_, fun S hS hSk => ?_, fun j hj => ?_⟩
  · -- S = 0 or S = 1
    interval_cases S
    · -- ⚠ `hz 0` reads `g (ppBase + 0)`; the goal has already normalised it to `g ppBase`.
      have h0 : g ppBase = false := by have := hz 0 (by omega); simpa using this
      show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + 0) = _
      rw [update, if_neg (by omega), update, if_pos (by omega), h0]
      show (!false) = ppUpto a 0 1
      rw [ppUpto_zero]
      rfl
    · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + 1) = _
      rw [update, if_pos rfl, update, if_neg (by omega), update, if_neg (by omega),
          hz 1 (by omega), haddr0]
      show (false ^^ Nat.testBit a 0) = ppUpto a 1 1
      show _ = (ppUpto a 1 0 && (!Nat.testBit 1 0 || Nat.testBit a 0))
      simp [ppUpto]
  · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + S) = _
    rw [update, if_neg (by omega), update, if_neg (by omega)]
    exact hz S hSk
  · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (addrBase + j) = _
    rw [update, if_neg (by omega), update, if_neg (by omega)]
    exact haddr j hj

/-! ### §6f THE LOWERING — two nested `toBaseCom_unrollAsc`, and the re-indexing made explicit -/

noncomputable def ppInnerCom (dim addrBase ppBase i s : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.CCX (ppBase + (1 + s)) (addrBase + i) (ppBase + (1 + s) + 2 ^ i))

noncomputable def ppOuterCom (dim addrBase ppBase t : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (addrBase + (1 + t)) (ppBase + 2 ^ (1 + t))))
    ((List.range (2 ^ (1 + t) - 1)).foldl
      (fun acc s => Com.useq acc (ppInnerCom dim addrBase ppBase (1 + t) s)) Com.cskip)

/-- the parsed body, verbatim. -/
def ppLoop : Circ :=
  Circ.seq (Circ.X (.var "ppBase"))
    (Circ.seq (Circ.CX (.var "addrBase") ((GExpr.var "ppBase").add (.lit 1)))
      (Circ.forRange "i" (.lit 1) (.var "k")
        (Circ.seq
          (Circ.CX ((GExpr.var "addrBase").add (.var "i"))
            ((GExpr.var "ppBase").add ((GExpr.lit 2).pow (.var "i"))))
          (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
            (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
              ((GExpr.var "addrBase").add (.var "i"))
              (((GExpr.var "ppBase").add (.var "S")).add ((GExpr.lit 2).pow (.var "i"))))))))

theorem pp_is_the_parse :
    (GadgetEnv.find geGadgets "powerProduct").map (·.body) = some ppLoop := rfl

theorem pp_params :
    (GadgetEnv.find geGadgets "powerProduct").map (·.params)
      = some ["k", "addrBase", "ppBase"] := rfl

/-- ★★★★★ **THE INNER LOOP LOWERS.**

⚠⚠ TWO ENVIRONMENTS, AND THEY ARE NOT THE SAME ONE.  `elabAt` reads `eenv` (which `elab_forRange`
EXTENDS with the loop binder); `toBaseCom` reads `venv` and is never extended.  Writing one `env`
for both is right only at the top level and wrong one loop in — the shape this lemma is used at.

⚠ `elab_forRange` also re-indexes `for 1 ≤ S < 2^i` from ZERO: trip `s` carries binder value
`1 + s` and the trip COUNT is `2^i - 1`.  Both appear below. -/
theorem pp_inner_lower (dim addrBase ppBase i gf : Nat) (eenv venv : VarEnv)
    (hi0 : (GExpr.var "i").eval eenv [] = i)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("S", x) :: eenv) [] = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("S", x) :: eenv) [] = ppBase)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) [] = i) :
    (elabAt geGadgets [] (gf + 2) eenv
        (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
          (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
            ((GExpr.var "addrBase").add (.var "i"))
            (((GExpr.var "ppBase").add (.var "S")).add ((GExpr.lit 2).pow (.var "i")))))).toBaseCom
        [] dim venv 0
      = some ((List.range (2 ^ i - 1)).foldl
          (fun acc s => Com.useq acc (ppInnerCom dim addrBase ppBase i s)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : ((GExpr.lit 2).pow (GExpr.var "i")).eval eenv [] - (GExpr.lit 1).eval eenv []
      = 2 ^ i - 1 := by
    show 2 ^ ((GExpr.var "i").eval eenv []) - 1 = _
    rw [hi0]
  rw [hcnt]
  refine toBaseCom_unrollAsc [] dim venv 0 _
    (fun s => ppInnerCom dim addrBase ppBase i s) (fun s => ?_) (2 ^ i - 1)
  rw [FormalRV.QParam.elab_CCX]
  have h1 : (GExpr.lit 1).eval eenv [] = 1 := rfl
  have hS : ∀ x : Nat, (GExpr.var "S").eval (("S", x) :: eenv) [] = x := by
    intro x; simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [h1]
  show (some (Com.embedU (BaseUCom.CCX
      (0 + ((GExpr.var "ppBase").eval _ [] + (GExpr.var "S").eval _ []))
      (0 + ((GExpr.var "addrBase").eval _ [] + (GExpr.var "i").eval _ []))
      (0 + (((GExpr.var "ppBase").eval _ [] + (GExpr.var "S").eval _ [])
            + 2 ^ ((GExpr.var "i").eval _ []))))) : Option (BaseCom dim)) = _
  rw [hpb (1 + s), hab (1 + s), hi (1 + s), hS (1 + s)]
  simp only [Nat.zero_add]
  rfl

/-- ★★★★★ **THE OUTER LOOP LOWERS.**  Same re-indexing one level up, and the same two-environment
discipline: the cells elaborate at `("i", 1 + t) :: env` and lower at `env`. -/
theorem pp_outer_lower (dim addrBase ppBase k gf : Nat) (env : VarEnv)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) [] = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) [] = ppBase)
    (hk : (GExpr.var "k").eval env [] = k) :
    (elabAt geGadgets [] (gf + 4) env
        (Circ.forRange "i" (.lit 1) (.var "k")
          (Circ.seq
            (Circ.CX ((GExpr.var "addrBase").add (.var "i"))
              ((GExpr.var "ppBase").add ((GExpr.lit 2).pow (.var "i"))))
            (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
              (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
                ((GExpr.var "addrBase").add (.var "i"))
                (((GExpr.var "ppBase").add (.var "S")).add
                  ((GExpr.lit 2).pow (.var "i")))))))).toBaseCom [] dim env 0
      = some ((List.range (k - 1)).foldl
          (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : (GExpr.var "k").eval env [] - (GExpr.lit 1).eval env [] = k - 1 := by rw [hk]; rfl
  rw [hcnt]
  refine toBaseCom_unrollAsc [] dim env 0 _
    (fun t => ppOuterCom dim addrBase ppBase t) (fun t => ?_) (k - 1)
  have h1 : (GExpr.lit 1).eval env [] = 1 := rfl
  have hiv : (GExpr.var "i").eval (("i", 1 + t) :: env) [] = 1 + t := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [h1, FormalRV.QParam.elab_seq]
  -- ⚠ `ppOuterCom` is a `def` and does not unfold for UNIFICATION; `refine` cannot see the
  --   `Com.useq` it must match until it does.
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq (dim := dim) [] env 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_CX]
    show (some (Com.embedU (BaseUCom.CNOT
        (0 + ((GExpr.var "addrBase").eval _ [] + (GExpr.var "i").eval _ []))
        (0 + ((GExpr.var "ppBase").eval _ [] + 2 ^ ((GExpr.var "i").eval _ [])))))
        : Option (BaseCom dim)) = _
    rw [hab (1 + t), hpb (1 + t), hiv]
    simp only [Nat.zero_add]
  · exact pp_inner_lower dim addrBase ppBase (1 + t) gf (("i", 1 + t) :: env) env hiv
      (fun x => by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hab (1 + t))
      (fun x => by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hpb (1 + t))
      (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])

/-- ★★★★★★ **THE WHOLE BODY LOWERS** — prefix, then the outer fold.
⚠ THE BODY IS RIGHT-NESTED: `seq X (seq CX loop)`, so the lowering is `useq X (useq CX fold)` and
NOT `useq (useq X CX) fold`. -/
theorem pp_lower (dim addrBase ppBase k gf : Nat) (env : VarEnv)
    (hab0 : (GExpr.var "addrBase").eval env [] = addrBase)
    (hpb0 : (GExpr.var "ppBase").eval env [] = ppBase)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) [] = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) [] = ppBase)
    (hk : (GExpr.var "k").eval env [] = k) :
    (elabAt geGadgets [] (gf + 6) env ppLoop).toBaseCom [] dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.X ppBase))
          (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
            ((List.range (k - 1)).foldl
              (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip))) := by
  rw [ppLoop, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq (dim := dim) [] env 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_X]
    show (some (Com.embedU (BaseUCom.X (0 + (GExpr.var "ppBase").eval env [])))
        : Option (BaseCom dim)) = _
    rw [hpb0]; simp only [Nat.zero_add]
  · rw [FormalRV.QParam.elab_seq]
    refine toBaseCom_seq (dim := dim) [] env 0 _ _ _ _ ?_ ?_
    · rw [FormalRV.QParam.elab_CX]
      have h1 : (GExpr.lit 1).eval env [] = 1 := rfl
      show (some (Com.embedU (BaseUCom.CNOT
          (0 + (GExpr.var "addrBase").eval env [])
          (0 + ((GExpr.var "ppBase").eval env [] + (GExpr.lit 1).eval env []))))
          : Option (BaseCom dim)) = _
      rw [hab0, hpb0, h1]; simp only [Nat.zero_add]
    · exact pp_outer_lower dim addrBase ppBase k gf env hab hpb hk


/-! ### §6g THE ACT MEETS THE CIRCUIT — `BasisRail` §5, at each of the two levels

★ Nothing new here: `c_eval_loop_basis` is the corpus's ordinary basis loop rule and it is used
twice, once per level.  The only work is the well-typedness side conditions, and every one of them
comes from the block's own `requires` (`addrBase + k ≤ ppBase`, `ppBase + 2^k ≤ dim`). -/

theorem ppInnerCom_basis (dim addrBase ppBase i k s : Nat) (hik : i < k)
    (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) (hs : 1 + s < 2 ^ i)
    (f : BasisFn) :
    c_eval (ppInnerCom dim addrBase ppBase i s) (pureOf dim f)
      = pureOf dim (ppInnerAct addrBase ppBase i s f) := by
  have hii : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : (2 : Nat) ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
  exact c_eval_ccx_pure dim _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) f

/-- the inner loop, as a basis map. -/
theorem ppInnerLoop_basis (dim addrBase ppBase i k : Nat) (hik : i < k)
    (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) (f : BasisFn) :
    c_eval ((List.range (2 ^ i - 1)).foldl
        (fun acc s => Com.useq acc (ppInnerCom dim addrBase ppBase i s)) Com.cskip)
        (pureOf dim f)
      = pureOf dim ((List.range (2 ^ i - 1)).foldl
          (fun g s => ppInnerAct addrBase ppBase i s g) f) :=
  c_eval_loop_basis (fun s => ppInnerCom dim addrBase ppBase i s)
    (fun s g => ppInnerAct addrBase ppBase i s g) (List.range (2 ^ i - 1))
    (fun s hs g => ppInnerCom_basis dim addrBase ppBase i k s hik hsep hdim
      (by have := List.mem_range.mp hs; omega) g) f

set_option maxHeartbeats 1000000 in
/-- one whole outer trip, as a basis map — the seeding `CX` then the inner loop. -/
theorem ppOuterCom_basis (dim addrBase ppBase k t : Nat) (hik : 1 + t < k)
    (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) (f : BasisFn) :
    c_eval (ppOuterCom dim addrBase ppBase t) (pureOf dim f)
      = pureOf dim (ppOuterAct addrBase ppBase t f) := by
  have hii : (2 : Nat) ^ (1 + t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : (2 : Nat) ^ (1 + t) + 2 ^ (1 + t) = 2 ^ (1 + t + 1) := by rw [pow_succ]; omega
  have h1 : (1 : Nat) ≤ 2 ^ (1 + t) := Nat.one_le_two_pow
  -- ⚠ THE TWO ACTS EXPLICITLY.  `c_eval_useq_basis`'s conclusion is `pureOf (a2 (a1 f))`; left
  --   as metavariables it must guess them from `ppOuterAct`, and the whnf budget goes.
  refine c_eval_useq_basis _ _
    (fun g => update g (ppBase + 2 ^ (1 + t))
      (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))
    (fun g => (List.range (2 ^ (1 + t) - 1)).foldl
      (fun h s => ppInnerAct addrBase ppBase (1 + t) s h) g) ?_ ?_ f
  · intro g
    exact c_eval_cx_pure dim _ _ (by omega) (by omega) (by omega) g
  · intro g
    exact ppInnerLoop_basis dim addrBase ppBase (1 + t) k hik hsep hdim g

/-- the outer loop, as a basis map. -/
theorem ppOuterLoop_basis (dim addrBase ppBase k : Nat) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) (f : BasisFn) :
    c_eval ((List.range (k - 1)).foldl
        (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip)
        (pureOf dim f)
      = pureOf dim (ppFold addrBase ppBase (k - 1) f) :=
  c_eval_loop_basis (fun t => ppOuterCom dim addrBase ppBase t)
    (fun t g => ppOuterAct addrBase ppBase t g) (List.range (k - 1))
    (fun t ht g => ppOuterCom_basis dim addrBase ppBase k t
      (by have := List.mem_range.mp ht; omega) hsep hdim g) f

/-- the prefix, as a basis map. -/
theorem ppPrefixCom_basis (dim addrBase ppBase k : Nat) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) (f : BasisFn) :
    c_eval (Com.useq (Com.embedU (BaseUCom.X ppBase))
        (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))) (pureOf dim f)
      = pureOf dim (ppPrefixAct addrBase ppBase f) := by
  have h1 : (1 : Nat) < 2 ^ k := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine c_eval_useq_basis _ _
    (fun g => update g ppBase (!g ppBase))
    (fun g => update g (ppBase + 1) (xor (g (ppBase + 1)) (g addrBase))) ?_ ?_ f
  · intro g; exact c_eval_x_pure dim ppBase (by omega) g
  · intro g; exact c_eval_cx_pure dim addrBase (ppBase + 1) (by omega) (by omega) (by omega) g

/-- ★★★★★★ **THE WHOLE CIRCUIT IS ONE BASIS MAP** — prefix then fold, and this is the last thing
the row needs before §4's driver. -/
theorem ppWhole_basis (dim addrBase ppBase k : Nat) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) (f : BasisFn) :
    c_eval (Com.useq (Com.embedU (BaseUCom.X ppBase))
        (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
          ((List.range (k - 1)).foldl
            (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip)))
        (pureOf dim f)
      = pureOf dim (ppFold addrBase ppBase (k - 1) (ppPrefixAct addrBase ppBase f)) := by
  have h1 : (1 : Nat) < 2 ^ k := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  show c_eval (Com.useq _ (Com.useq _ _)) (pureOf dim f) = _
  rw [show c_eval (Com.useq (Com.embedU (BaseUCom.X ppBase))
        (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
          ((List.range (k - 1)).foldl
            (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip)))
        (pureOf dim f)
      = c_eval ((List.range (k - 1)).foldl
            (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip)
          (c_eval (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
            (c_eval (Com.embedU (BaseUCom.X ppBase)) (pureOf dim f))) from rfl,
      c_eval_x_pure dim ppBase (by omega) f,
      c_eval_cx_pure dim addrBase (ppBase + 1) (by omega) (by omega) (by omega) _,
      ppOuterLoop_basis dim addrBase ppBase k hk hsep hdim _]
  rfl

/-! ### §6h THE ROW — `BasisRail` §4's driver, and it proves no arithmetic

★ Everything is quoted: the cells from `ppFold_bands`, the channel from `ppWhole_basis` and
`pp_lower`, and the `ensures` value from `ge_ppSpec_value`. -/

def ppAddrBand : Band := .range .q (.var "addrBase") ((SExpr.var "addrBase").add (.var "k"))
def ppPpBand : Band :=
  .range .q (.var "ppBase") ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (.var "k")))

theorem pp_binders : gePPReq.binders
    = [("a", some ((SExpr.lit 2).pow (SExpr.var "k"))),
       ("S", some ((SExpr.lit 2).pow (SExpr.var "k")))] := rfl

theorem pp_assumes : gePPReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)) } := rfl

theorem pp_ensures : gePPReq.ensures
    = some { ket := .w (.ketE (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
        (.one .q ((SExpr.var "ppBase").add (.var "S")))) } := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`60_GE2021`'s `powerProduct` MEETS ITS SPEC** — wire `ppBase + S` ends holding the
product `ppSpec(k, a, S)`, at every address `a` and every selector `S` the `assumes` can carry.

⚠ FUEL `F + 2` ON THE SPEC SIDE: the `ensures` value is `ppSpec(…)`, whose `Π` body contains `bit`
applications, and `.app` is the one fuel-consuming arm.  The CIRCUIT fuel (`gf + 6`) is
INDEPENDENT — the two loops are lowered whole and never unroll. -/
theorem powerProduct_correct (F : Nat) (c : Ctx)
    (dim addrBase ppBase k gf : Nat) (env : VarEnv)
    -- the spec-side pins, under BOTH binders
    (hAB : ∀ y z : ℂ, SExpr.evalF geDefs (F + 2) ((c.withVar "a" y).withVar "S" z)
            (SExpr.var "addrBase") = (addrBase : ℂ))
    (hABH : ∀ y z : ℂ, SExpr.evalF geDefs (F + 2) ((c.withVar "a" y).withVar "S" z)
            ((SExpr.var "addrBase").add (.var "k")) = ((addrBase + k : Nat) : ℂ))
    (hPB : ∀ y z : ℂ, SExpr.evalF geDefs (F + 2) ((c.withVar "a" y).withVar "S" z)
            (SExpr.var "ppBase") = (ppBase : ℂ))
    (hPBH : ∀ y z : ℂ, SExpr.evalF geDefs (F + 2) ((c.withVar "a" y).withVar "S" z)
            ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (.var "k")))
              = ((ppBase + 2 ^ k : Nat) : ℂ))
    (hKv : ∀ y z : ℂ, SExpr.evalF geDefs (F + 1) ((c.withVar "a" y).withVar "S" z)
            (SExpr.var "k") = (k : ℂ))
    (hAv : ∀ i j : Nat, SExpr.evalF geDefs (F + 1)
            ((c.withVar "a" ((i : Nat) : ℂ)).withVar "S" ((j : Nat) : ℂ))
            (SExpr.var "a") = ((i : Nat) : ℂ))
    (hSv : ∀ i j : Nat, SExpr.evalF geDefs (F + 1)
            ((c.withVar "a" ((i : Nat) : ℂ)).withVar "S" ((j : Nat) : ℂ))
            (SExpr.var "S") = ((j : Nat) : ℂ))
    (hSn : ∀ i j : Nat, toN (SExpr.evalF geDefs (F + 2)
            ((c.withVar "a" ((i : Nat) : ℂ)).withVar "S" ((j : Nat) : ℂ))
            (SExpr.var "S")) = j)
    (hAn : ∀ i j : Nat, toN (SExpr.evalF geDefs (F + 2)
            ((c.withVar "a" ((i : Nat) : ℂ)).withVar "S" ((j : Nat) : ℂ))
            (SExpr.var "a")) = i)
    (hbnd : ∀ y : ℂ, toN (SExpr.evalF geDefs (F + 2) (c.withVar "a" y)
            ((SExpr.lit 2).pow (SExpr.var "k"))) = 2 ^ k)
    (hbnd0 : toN (SExpr.evalF geDefs (F + 2) c ((SExpr.lit 2).pow (SExpr.var "k"))) = 2 ^ k)
    -- the circuit-side pins
    (hab0 : (GExpr.var "addrBase").eval env [] = addrBase)
    (hpb0 : (GExpr.var "ppBase").eval env [] = ppBase)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) [] = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) [] = ppBase)
    (hkg : (GExpr.var "k").eval env [] = k)
    -- the `requires`, VERBATIM
    (hk : 0 < k) (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim)
    (C : BaseCom dim)
    (hC : (elabAt geGadgets [] (gf + 6) env ppLoop).toBaseCom [] dim env 0 = some C) :
    specTriple gePPReq geDefs (F + 2) c dim C := by
  have hCeq : C = Com.useq (Com.embedU (BaseUCom.X ppBase))
      (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
        ((List.range (k - 1)).foldl
          (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip)) :=
    Option.some.inj (hC.symm.trans (pp_lower dim addrBase ppBase k gf env hab0 hpb0 hab hpb hkg))
  refine specTriple_of_basis_relabel gePPReq geDefs (F + 2) c dim C _ _
    (fun c' => ppFold addrBase ppBase (k - 1) (ppPrefixAct addrBase ppBase
      (basisOf geDefs (F + 2) c'
        (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)) (fun _ => false))))
    pp_assumes pp_ensures rfl rfl ?_
  rw [pp_binders]
  intro i _hi j hj
  -- ⚠ THE SECOND BINDER'S BOUND IS EVALUATED IN THE EXTENDED CONTEXT, not in `c`.
  rw [hbnd ((i : Nat) : ℂ)] at hj
  set cx : Ctx := (c.withVar "a" ((i : Nat) : ℂ)).withVar "S" ((j : Nat) : ℂ) with hcx
  have hAwires : Band.wires geDefs (F + 2) cx ppAddrBand = strideWires addrBase 1 k := by
    rw [ppAddrBand,
      wires_range_q geDefs (F + 2) cx _ _ addrBase (addrBase + k) (hAB _ _) (hABH _ _)]
    congr 1; omega
  have hPwires : Band.wires geDefs (F + 2) cx ppPpBand = strideWires ppBase 1 (2 ^ k) := by
    rw [ppPpBand,
      wires_range_q geDefs (F + 2) cx _ _ ppBase (ppBase + 2 ^ k) (hPB _ _) (hPBH _ _)]
    congr 1; omega
  have hAnc : toN (SExpr.evalF geDefs (F + 2) cx (SExpr.var "a")) = i := by rw [hcx]; exact hAn i j
  have henc : basisOf geDefs (F + 2) cx
        (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)) (fun _ => false)
      = (strideWires ppBase 1 (2 ^ k)).foldl (fun g w => setAt g w false)
          (writeBits (strideWires addrBase 1 k) i (fun _ => false)) := by
    simp only [basisOf, hAwires, hPwires, hAnc]
  set enc : BasisFn := (strideWires ppBase 1 (2 ^ k)).foldl (fun g w => setAt g w false)
      (writeBits (strideWires addrBase 1 k) i (fun _ => false)) with hencdef
  have hmemP : ∀ S : Nat, S < 2 ^ k → ppBase + S ∈ strideWires ppBase 1 (2 ^ k) := by
    intro S hS
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨S, hS, by omega⟩
  have hencP : ∀ S : Nat, S < 2 ^ k → enc (ppBase + S) = false := fun S hS =>
    foldl_setAtBit_mem false _ _ _ (hmemP S hS)
  have hencA : ∀ w : Nat, w < k → enc (addrBase + w) = Nat.testBit i w := by
    intro w hw
    rw [hencdef, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨S, hS, he⟩ := hmem
      omega),
      show addrBase + w = addrBase + 1 * w from by omega,
      writeBits_stride_at addrBase 1 i (by omega) k _ w hw]
  obtain ⟨pl, ph, pa⟩ := ppPrefix_bands addrBase ppBase k i hk hsep enc hencP hencA
  have hband := ppFold_bands addrBase ppBase k i hsep _ pl ph pa (k - 1) (by omega)
  have hkm : k - 1 + 1 = k := by omega
  dsimp only
  -- the `ensures` names ONE wire; compute its band separately rather than inline, or the
  -- side goals of `wires_one_q` are left open and the `simp` below never fires.
  have honeW : Band.wires geDefs (F + 2) cx (.one .q ((SExpr.var "ppBase").add (.var "S")))
      = [ppBase + j] := by
    refine wires_one_q geDefs (F + 2) cx _ (ppBase + j) ?_
    refine valN_add _ _ _ _ _ ppBase j (hPB _ _) ?_
    rw [hcx]
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, honeW, List.zipIdx, List.map, List.mem_cons,
               List.not_mem_nil, or_false] at hq
    subst hq
    -- ⚠ `subst` leaves the CELL as a pair projection; `dsimp only` reduces `(w, b).1`.
    dsimp only
    refine ⟨by omega, ?_⟩
    -- ⚠ `valN_toN` APPLIED TO THE VALUE LEMMA, not `rw`-ed inside `toN`: rewriting under `toN`
    --   leaves `toN ((m : ℕ) : ℂ)`, which is not an `evalF` and `valN_toN` cannot close.
    have hval : toN (SExpr.evalF geDefs (F + 2) cx
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])) = ppProd i j k :=
      valN_toN (by rw [hcx]; exact ge_ppSpec_value F _ k i j (hKv _ _) (hAv i j) (hSv i j))
    rw [henc, hval, testBit_ppProd, hband.1 j (by rw [hkm]; exact hj), hkm]
  · rw [henc, hCeq]
    rw [ppWhole_basis dim addrBase ppBase k hk hsep hdim enc]


/-- the witness context: `k = 2, addrBase = 0, ppBase = 2, dim = 6`. -/
noncomputable def ppCtx : Ctx :=
  { vars := [("k", ((2 : Nat) : ℂ)), ("addrBase", ((0 : Nat) : ℂ)),
             ("ppBase", ((2 : Nat) : ℂ)), ("dim", ((6 : Nat) : ℂ))] }

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  ★ `k = 2`, NOT `1`: at `k = 1` the outer loop has `k - 1 = 0`
trips and the whole 2-D induction is skipped, so a `k = 1` witness would exercise only the prefix.
At `k = 2` there is one outer trip with one inner trip, and `ppUpto` is reached at both levels.
`addrBase + k = 2 = ppBase` and `ppBase + 2^k = 6 = dim` make BOTH `requires` bounds TIGHT. -/
theorem powerProduct_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 6,
      (elabAt geGadgets [] (0 + 6) [("k",2),("addrBase",0),("ppBase",2)] ppLoop).toBaseCom
          [] 6 [("k",2),("addrBase",0),("ppBase",2)] 0 = some C
      ∧ specTriple gePPReq geDefs (F + 2) ppCtx 6 C := by
  obtain ⟨C, hC⟩ : ∃ C : BaseCom 6,
      (elabAt geGadgets [] (0 + 6) [("k",2),("addrBase",0),("ppBase",2)] ppLoop).toBaseCom
          [] 6 [("k",2),("addrBase",0),("ppBase",2)] 0 = some C := ⟨_, rfl⟩
  refine ⟨C, hC, powerProduct_correct F ppCtx 6 0 2 2 0 _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl (fun _ => rfl) (fun _ => rfl) rfl
    (by omega) (by omega) (by omega) C hC⟩ <;>
  intros <;>
  simp [ppCtx, Ctx.withVar, Ctx.lookupVar, SExpr.evalF, toN, toI] <;>
  norm_num <;>
  rfl

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
