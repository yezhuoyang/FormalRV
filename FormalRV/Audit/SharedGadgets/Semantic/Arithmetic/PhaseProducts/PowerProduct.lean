import FormalRV.QParamSpec.Basis.Rail

/-!
# The `powerProduct` gadget: model, classical act and commands

This module gives the semantics of `powerProduct`, the gadget of `GE2021.shared.prog` that writes into its
power-product band the bits `ppSpec(k, a, S)` of the address `a`, without reading any program: the
`Nat`/`Bool` model (`ppFactor`, `ppProd`, `ppUpto`, `ppProd_eq`), the body as written (`ppSpecBody`, `ppLoop`),
the circuit's classical act and its two-level tree induction (`ppInnerAct`, `ppOuterAct`, `ppFold_bands`,
`ppPrefix_bands`), the commands (`ppInnerCom`, `ppOuterCom`) and their action on basis states
(`ppWhole_basis`). GidneyEkera2021's `Arithmetic/PhaseProducts/PowerProduct` binds them to the parsed
`ppSpec` define and lowers the parsed body; Gidney2025's lookup rows use the commands.
-/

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
-- `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom

/-! ## §6 The `ppSpec` model — `Nat` and `Bool`, and no parse in it

Built on its own, as `copyWindowTo`'s model is: a fuel error downstream cannot change what these say,
and each line can be read against the define of `GE2021.shared.prog` by eye —

    define ppSpec(k, a, S) = Π j < k . (1 - bit(S, j) + bit(S, j)*bit(a, j))

`Gidney2025.prog` declares `ppSpec` identically. -/

/-- one factor, transcribed operator-for-operator.  Not simplified to an `if`: the model must be
about what the artifact says.  That it is an `if` is `ppFactor_eq`, a theorem. -/
def ppFactor (a S j : Nat) : Nat := 1 - bitN S j + bitN S j * bitN a j

/-- the product, folded exactly as `valN_prod` folds a `Π`. -/
def ppProd (a S : Nat) : Nat → Nat
  | 0     => 1
  | m + 1 => ppProd a S m * ppFactor a S m

/-- the same predicate as a `Bool`: **every index `S` selects must be set in `a`.**  This is what
a wire of the product tree holds, and it is the invariant the circuit maintains. -/
def ppUpto (a S : Nat) : Nat → Bool
  | 0     => true
  | m + 1 => ppUpto a S m && (!Nat.testBit S m || Nat.testBit a m)

/-- A submask test reads only the address bits below its width. -/
theorem ppUpto_congr (a a' S : Nat) : ∀ m, (∀ k < m, a.testBit k = a'.testBit k) →
    ppUpto a S m = ppUpto a' S m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ n ih =>
    intro hk
    simp only [ppUpto, ih (fun k hk' ↦ hk k (by omega)), hk n (by omega)]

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

/-- the fold `valN_prod` produces is `ppProd` — the bridge from the `Π` arm to the model. -/
theorem foldl_ppFactor (a S : Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc j => acc * ppFactor a S j) 1 = ppProd a S m := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-! ### §6a The two tree steps, arithmetically

These are the whole mathematical content of `powerProduct`, and they are about `Nat` alone.
Trip `i` of the circuit writes wire `ppBase + S + 2^i` from wire `ppBase + S` and address bit `i`;
these say that is exactly right, for every `S < 2^i`. -/

/-- a selector below `2^m` does not select index `m`, so extending the range changes nothing. -/
theorem ppUpto_lt (a S m : Nat) (hS : S < 2 ^ m) : ppUpto a S (m + 1) = ppUpto a S m := by
  -- The parens are load-bearing.  `show A && B = C` parses as `(A && (B = C)) = true` under
  --   Bool coercion, which is not the goal.
  show (ppUpto a S m && (!Nat.testBit S m || Nat.testBit a m)) = ppUpto a S m
  rw [Nat.testBit_lt_two_pow hS]
  simp

/-- **The step.**  Setting index `m` on a selector below `2^m` conjoins address bit `m`.
`Nat.testBit (S + 2^m) j` for `j < m` is `Nat.testBit S j` and at `j = m` is `true` — that is the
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

/-! ### §6b The value chain — `ppSpec` evaluates to `ppProd`

This is what makes §6 a statement about `GE2021.prog` rather than free-floating arithmetic:
the `rfl` pin below is the artifact's own `define`, and the theorem after it says the parser's
`Π` arm computes the model.

Fuel `F + 2`: the `Π` body contains `bit(…)` applications, and `.app` is the one fuel-consuming
arm.  `valN_prod` reads the body at the same fuel it is handed, so the `bit`s must still have one
level left — `bit_value_gen` concludes at `F+1` from arguments at `F`. -/

/-- the parsed body of `ppSpec`, named so the structure instance fits on one line. -/
def ppSpecBody : SExpr :=
  SExpr.prod "j" (.var "k")
    (((SExpr.lit 1).sub (SExpr.app "bit" [.var "S", .var "j"])).add
      ((SExpr.app "bit" [.var "S", .var "j"]).mul (SExpr.app "bit" [.var "a", .var "j"])))

/-! ### §6c The circuit's classical act, and its fold — still no parse

The two loops of `powerProduct`, as `BasisFn` maps.  Each mirrors its gate exactly:
`Gate.CX c t` is `update f t (xor (f t) (f c))` and `Gate.CCX a b c` is
`update f c (xor (f c) (f a && f b))`.

The one structural fact that makes this tractable: within an outer trip `i`, every write lands
in `[ppBase + 2^i, ppBase + 2^(i+1))` and every read comes from `[ppBase, ppBase + 2^i)` or from
`addrBase + i`.  So the inner loop never reads what it has written, and each cell may be computed
from the state the trip started in. -/

/-- inner trip `s` of outer trip `i` — the `CCX`.  The loop is written `for 1 ≤ S < 2^i`, and
`elab_forRange` re-indexes it from `0`, so trip `s` is selector `S = 1 + s`. -/
noncomputable def ppInnerAct (addrBase ppBase i : Nat) (s : Nat) (g : BasisFn) : BasisFn :=
  update g (ppBase + (1 + s) + 2 ^ i)
    (xor (g (ppBase + (1 + s) + 2 ^ i)) (g (ppBase + (1 + s)) && g (addrBase + i)))

/-- the whole of outer trip `t` — the `CX` that seeds `S = 0`, then the inner loop.
`i = 1 + t` for the same re-indexing reason. -/
noncomputable def ppOuterAct (addrBase ppBase : Nat) (t : Nat) (g : BasisFn) : BasisFn :=
  (List.range (2 ^ (1 + t) - 1)).foldl (fun g s => ppInnerAct addrBase ppBase (1 + t) s g)
    (update g (ppBase + 2 ^ (1 + t))
      (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))

/-- **The inner fold, both halves at once.**  A wire the loop never names is untouched; a
wire it does name is computed from the state the loop started in — which is sound precisely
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
        rw [update, ite_eq_right (hw n (by omega)), ihoff w (fun s hs => hw s (by omega))]
      · rw [hstep]
        by_cases hsn : s = n
        · subst hsn
          show update _ _ _ (ppBase + (1 + s) + 2 ^ i) = _
          rw [update, ite_eq_left rfl, hT, hR, hA]
        · show update _ _ _ (ppBase + (1 + s) + 2 ^ i) = _
          rw [update, ite_eq_right (by omega), ihat s (by omega)]

/-- a selector that selects nothing is satisfied by every address. -/
theorem ppUpto_zero (a : Nat) : ∀ m : Nat, ppUpto a 0 m = true := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih =>
      show (ppUpto a 0 n && (!Nat.testBit 0 n || Nat.testBit a n)) = true
      rw [ih]; simp

/-- **One outer trip extends the tree by one level.**

Trip `t` (address index `i = 1 + t`) takes a state in which the wires below `2^i` already hold
`ppUpto a · i` and everything above is still clean, and leaves the wires below `2^(i+1)` holding
`ppUpto a · (i+1)`.  The three conclusions must be proved together: the next trip needs the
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
  -- the `CX` that seeds selector `2^i`
  set g1 : BasisFn := update g (ppBase + 2 ^ i)
      (xor (g (ppBase + 2 ^ i)) (g (addrBase + i))) with hg1
  have hg1top : g1 (ppBase + 2 ^ i) = Nat.testBit a i := by
    rw [hg1, update, ite_eq_left rfl, hhigh (2 ^ i) (le_refl _) (by omega),
        haddr i (by omega)]
    simp
  have hg1off : ∀ w : Nat, w ≠ ppBase + 2 ^ i → g1 w = g w := by
    intro w hw; rw [hg1, update, ite_eq_right hw]
  obtain ⟨hoff, hat⟩ := ppInner_fold addrBase ppBase i k (by omega) hsep g1 (2 ^ i - 1) (by omega)
  show _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    by_cases hlt : S < 2 ^ i
    · -- Below the new level: untouched, and `ppUpto` does not change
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
      · -- Above it: written by inner trip `S - 2^i - 1`
        have hsm : S - 2 ^ i - 1 < 2 ^ i - 1 := by omega
        -- The wire index and the value must be rewritten separately.  `ppInner_fold` names the
        --   wire `ppBase + (1+s) + 2^i` (left-nested); rewriting `S` everywhere produces
        --   `ppBase + (1+s+2^i)` and the `rw` then finds nothing.
        have hidx : ppBase + S = ppBase + (1 + (S - 2 ^ i - 1)) + 2 ^ i := by omega
        have hval : S = 1 + (S - 2 ^ i - 1) + 2 ^ i := by omega
        -- Each read named explicitly.  Three `rw [hg1off _ (by omega)]` in a chain let `rw`
        --   pick the first match for `w` and then hand the wrong side goal to `omega`.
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

/-! ### §6d The whole act — the prefix, then the outer fold -/

noncomputable def ppFold (addrBase ppBase : Nat) (m : Nat) (g : BasisFn) : BasisFn :=
  (List.range m).foldl (fun h t => ppOuterAct addrBase ppBase t h) g

theorem ppFold_succ (addrBase ppBase m : Nat) (g : BasisFn) :
    ppFold addrBase ppBase (m + 1) g
      = ppOuterAct addrBase ppBase m (ppFold addrBase ppBase m g) := by
  unfold ppFold
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **The tree, after `m` outer trips.**  `ppOuter_step`, iterated. -/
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
      -- `ppOuter_step` indexes by `1 + t`; the fold's invariant is at `n + 1`.  They are the
      --   same number and not the same term.
      have hcomm : 1 + n = n + 1 := by omega
      have hstep := ppOuter_step addrBase ppBase k a n (by omega) hsep
        (ppFold addrBase ppBase n g)
        (by rw [hcomm]; exact il) (by rw [hcomm]; exact ih2) ia
      obtain ⟨sl, sh, sa⟩ := hstep
      refine ⟨fun S hS => ?_, fun S hS hSk => ?_, sa⟩
      · have := sl S (by rw [hcomm] at *; omega)
        rw [this, hcomm]
      · exact sh S (by rw [hcomm] at *; omega) hSk

/-! ### §6e The prefix — `X(ppBase)` then `CX(addrBase, ppBase+1)`

Two gates, and they establish the fold's base case: selector `0` (the empty product) is `1`,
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
    have := haddr 0 hk; simpa using! this
  refine ⟨fun S hS => ?_, fun S hS hSk => ?_, fun j hj => ?_⟩
  · -- S = 0 or S = 1
    interval_cases S
    · -- `hz 0` reads `g (ppBase + 0)`; the goal has already normalised it to `g ppBase`.
      have h0 : g ppBase = false := by have := hz 0 (by omega); simpa using! this
      show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + 0) = _
      rw [update, ite_eq_right (by omega), update, ite_eq_left (by omega), h0]
      show (!false) = ppUpto a 0 1
      rw [ppUpto_zero]
      rfl
    · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + 1) = _
      rw [update, ite_eq_left rfl, update, ite_eq_right (by omega), update, ite_eq_right (by omega),
          hz 1 (by omega), haddr0]
      show (false ^^ Nat.testBit a 0) = ppUpto a 1 1
      show _ = (ppUpto a 1 0 && (!Nat.testBit 1 0 || Nat.testBit a 0))
      simp [ppUpto]
  · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + S) = _
    rw [update, ite_eq_right (by omega), update, ite_eq_right (by omega)]
    exact hz S hSk
  · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (addrBase + j) = _
    rw [update, ite_eq_right (by omega), update, ite_eq_right (by omega)]
    exact haddr j hj

/-! ### §6f The lowering — two nested `toBaseCom_unrollAsc`, and the re-indexing made explicit -/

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

/-! ### §6g The act meets the circuit — `BasisRail` §5, at each of the two levels

Nothing new here: `c_eval_loop_basis` is the corpus's ordinary basis loop rule and it is used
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
  -- The two acts explicitly.  `c_eval_useq_basis`'s conclusion is `pureOf (a2 (a1 f))`; left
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

/-- **The whole circuit is one basis map** — prefix then fold, and this is the last thing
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

end FormalRV.Audit.GidneyEkera2021.SemanticProof

namespace FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh

open FormalRV.Audit.GidneyEkera2021.SemanticProof

private theorem ppUpto_stable (av S n k : Nat) (hS : S < 2 ^ n) (hn : n ≤ k) :
    ppUpto av S k = ppUpto av S n := by
  induction k, hn using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
      rw [ppUpto_lt av S k (hS.trans_le (Nat.pow_le_pow_right (by omega) hnk)), ih]

/-- The parsed power-product value supplies every AND relation used by release,
including products with additional high address bits outside the selected mask. -/
theorem ppUpto_release_bit (av S i k : Nat) (hS : S < 2 ^ i) (hik : i < k) :
    ppUpto av (S + 2 ^ i) k = (ppUpto av S k && av.testBit i) := by
  have hsum : S + 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  rw [ppUpto_stable av (S + 2 ^ i) (i + 1) k hsum (by omega),
    ppUpto_add_two_pow av S i hS, ppUpto_stable av S i k hS (by omega)]

#verify_clean ppUpto_release_bit

end FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh
