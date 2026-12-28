import FormalRV.QParamSpec.Basis.CostAlgebra

/-!
# Cost of a gadget that calls itself twice

Gadgets such as `phPhaseWalkSkeleton` and `bqTree` call themselves twice at `d - 1`, so no loop rule
applies to them. With node cost `p` and leaf cost `l` their cost satisfies `T 0 = l` and
`T (d+1) = p + (T d + T d)`, so it is `(2^d - 1)·p + 2^d·l`. `cost_selfrec_binary` is the rule. It
has variants with an empty leaf, with the fuel as an index (`cost_selfrec_binary_fueled`), and with
a leaf that depends on the site (`cost_selfrec_binary_leafsum_fueled`).

The rules are stated for an abstract family `C`, indexed by the depth and a site `σ`, the arguments
that change in the recursion but not in the cost. The caller supplies `h0`, the cost of a leaf at
every site, and `hs`, one unfolding of a node.

A self-recursion of depth `d` does not elaborate at constant fuel, and the two children of a node
need not have the same fuel. In `phPhaseWalkSkeleton`, whose node is
`X ⨾ (CCX ⨾ (X ⨾ (REC₁ ⨾ (CX ⨾ (REC₂ ⨾ CCX)))))`, the recursive calls sit at `f − 6` and `f − 8`.
This is why §2b makes the fuel an index. `groundAfter`, which `CostCallLoop` uses, returns `false`
on a self-recursive gadget at every fuel.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CostSelfRec

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (cost_add_eq cost_seq)
open Cost (scale)

/-! ## §1 Scaling a `Cost`

`scale` is `Cost.scale` (`CostSym`), `n • c` componentwise with the five keys written out. -/

attribute [simp] cost_scale_zero

@[simp] theorem scale_one (c : Cost) : scale 1 c = c := by
  cases c; simp [scale]

/- `Cost` has no `OfNat 0`; its unit is the anonymous-constructor `{}` (`cost_zero_add`). -/
attribute [simp] cost_zero_add

/-- The arithmetic step of the recurrence: doubling the subtree and paying one more node is the next
power of two. `2^d - 1` is truncated subtraction, so the identity needs `1 ≤ 2^d`. -/
theorem scale_step (d : Nat) (p l : Cost) :
    p + (scale (2^d - 1) p + scale (2^d) l + (scale (2^d - 1) p + scale (2^d) l))
      = scale (2^(d+1) - 1) p + scale (2^(d+1)) l := by
  have h : 1 ≤ 2^d := Nat.one_le_two_pow
  have h2 : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
  rw [h2]
  -- `omega` cannot close this, because `scale n c` is `n * c.t`, a product of two variables.
  -- Writing `2^d = M + 1` removes the subtraction and leaves a `ring` identity.
  generalize 2^d = N at h ⊢
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have e1 : M + 1 - 1 = M := by omega
  have e2 : M + 1 + (M + 1) - 1 = 2 * M + 1 := by omega
  rw [e1, e2]
  cases p; cases l
  simp only [cost_add_eq, scale, Cost.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-! ## §2 The rule -/

/-- The cost of a binary self-recursion is `(2^d − 1)·p + 2^d·l`.

`C d x` is the elaborated call at depth `d` and site `x`, and `kidL` and `kidR` are the sites of the
two children. `hs` is an implication from the costs of the children, because they sit at different
sites and each cost is proved separately. -/
theorem cost_selfrec_binary {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → σ → Circ) (p l : Cost) (kidL kidR : Nat → σ → σ)
    (h0 : ∀ x, (C 0 x).costN? 0 env aenv = some l)
    (hs : ∀ d x (a b : Cost),
      (C d (kidL d x)).costN? 0 env aenv = some a →
      (C d (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) x).costN? 0 env aenv = some (p + (a + b))) :
    ∀ d x, (C d x).costN? 0 env aenv = some (scale (2^d - 1) p + scale (2^d) l) := by
  intro d
  induction d with
  | zero => intro x; simpa using h0 x
  | succ t ih =>
      intro x
      rw [hs t x _ _ (ih (kidL t x)) (ih (kidR t x))]
      rw [scale_step t p l]

/-- The case of an empty leaf, the shape of every `Phaseup` row, whose `else` branch is absent
    so the recursion bottoms out at `Circ.skip`. -/
theorem cost_selfrec_binary_skip {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → σ → Circ) (p : Cost) (kidL kidR : Nat → σ → σ)
    (h0 : ∀ x, (C 0 x).costN? 0 env aenv = some ({} : Cost))
    (hs : ∀ d x (a b : Cost),
      (C d (kidL d x)).costN? 0 env aenv = some a →
      (C d (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) x).costN? 0 env aenv = some (p + (a + b))) :
    ∀ d x, (C d x).costN? 0 env aenv = some (scale (2^d - 1) p) := by
  intro d x
  have := cost_selfrec_binary C p ({} : Cost) kidL kidR h0 hs d x
  simpa [scale] using! this

/-! ## §2b The rule with the fuel as an index

`cost_selfrec_binary` asks for both children at one index, while a right-nested node gives them
different fuels. Here the family is `C d f x`, with depth, fuel and site. `dropL` and `dropR` are
the amounts of fuel that the children lose, `thr d` is a fuel that suffices at depth `d`, and `hthr`
says that this bound survives both drops. -/

/-- The cost of a binary self-recursion is `(2^d − 1)·p + 2^d·l` at every adequate fuel. The two
children may have different fuels (`f − dropL`, `f − dropR`) and different sites. -/
theorem cost_selfrec_binary_fueled {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → Nat → σ → Circ) (p l : Cost) (kidL kidR : Nat → σ → σ)
    (dropL dropR : Nat) (thr : Nat → Nat)
    (h0 : ∀ f x, thr 0 ≤ f → (C 0 f x).costN? 0 env aenv = some l)
    (hs : ∀ d f x (a b : Cost), thr (d+1) ≤ f →
      (C d (f - dropL) (kidL d x)).costN? 0 env aenv = some a →
      (C d (f - dropR) (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) f x).costN? 0 env aenv = some (p + (a + b)))
    (hthr : ∀ d f, thr (d+1) ≤ f → thr d ≤ f - dropL ∧ thr d ≤ f - dropR) :
    ∀ d f x, thr d ≤ f →
      (C d f x).costN? 0 env aenv = some (scale (2^d - 1) p + scale (2^d) l) := by
  intro d
  induction d with
  | zero => intro f x hf; simpa using h0 f x hf
  | succ t ih =>
      intro f x hf
      obtain ⟨hL, hR⟩ := hthr t f hf
      rw [hs t f x _ _ hf (ih (f - dropL) (kidL t x) hL) (ih (f - dropR) (kidR t x) hR),
        scale_step t p l]

/-- The case of an empty leaf with the fuel as an index, the shape of every `Phaseup` row, whose
    `else` branch is absent so the recursion bottoms out at `Circ.skip`. -/
theorem cost_selfrec_binary_skip_fueled {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → Nat → σ → Circ) (p : Cost) (kidL kidR : Nat → σ → σ)
    (dropL dropR : Nat) (thr : Nat → Nat)
    (h0 : ∀ f x, thr 0 ≤ f → (C 0 f x).costN? 0 env aenv = some ({} : Cost))
    (hs : ∀ d f x (a b : Cost), thr (d+1) ≤ f →
      (C d (f - dropL) (kidL d x)).costN? 0 env aenv = some a →
      (C d (f - dropR) (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) f x).costN? 0 env aenv = some (p + (a + b)))
    (hthr : ∀ d f, thr (d+1) ≤ f → thr d ≤ f - dropL ∧ thr d ≤ f - dropR) :
    ∀ d f x, thr d ≤ f → (C d f x).costN? 0 env aenv = some (scale (2^d - 1) p) := by
  intro d f x hf
  have := cost_selfrec_binary_fueled C p ({} : Cost) kidL kidR dropL dropR thr h0 hs hthr d f x hf
  simpa [scale] using! this

/-- Why the rule has the bound `thr`. When the fuel runs out, `elabAt` leaves a `Circ.call`, and a
call has no cost. The witness is a family that consists of one unresolved call. -/
theorem selfrec_needs_the_adequacy_bound :
    ∃ (C : Nat → Nat → Unit → Circ) (f : Nat),
      (C 1 f ()).costN? 0 [] [] = none := by
  refine ⟨fun _ _ _ => Circ.call "nope" [] MapExpr.idM, 0, ?_⟩
  decide

/-! ## §2c Leaves that depend on the site

The recursion of `phPhaseWalkSkeleton` ends in `skip`. Others end in a table read: the leaf of
`ulGrayWalk` is `popc(W, T[tOff + vPrefix])` and that of `bqTree` is `popc(nWord, T[tOff + v])`, so
its cost depends on the site.

The rule takes the total of the leaves as a function `S : Nat → σ → Cost` with the law
`S (d+1) x = S d (kidL d x) + S d (kidR d x)`: the total splits over the two children. The caller
identifies `S d x` with its own `Σ`. -/

/-- the `p`-part of the recurrence, with an arbitrary pair of subtree totals riding along.
    `omega` cannot close this — `scale n c` is `n * c.t`, a product of two variables — so the
    monus is peeled first and what is left is a `ring` identity, exactly as in `scale_step`. -/
theorem scale_step_leaf (d : Nat) (p : Cost) (A B : Cost) :
    p + ((scale (2^d - 1) p + A) + (scale (2^d - 1) p + B))
      = scale (2^(d+1) - 1) p + (A + B) := by
  have h : 1 ≤ 2^d := Nat.one_le_two_pow
  have h2 : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
  rw [h2]
  generalize 2^d = N at h ⊢
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have e1 : M + 1 - 1 = M := by omega
  have e2 : M + 1 + (M + 1) - 1 = 2 * M + 1 := by omega
  rw [e1, e2]
  cases p; cases A; cases B
  simp only [cost_add_eq, scale, Cost.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- The cost of a binary self-recursion whose leaf depends on the site. `S d x` is the total of the
`2^d` leaves under `x`, and `hS` says that it splits over the two children. -/
theorem cost_selfrec_binary_leafsum_fueled {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → Nat → σ → Circ) (p : Cost) (S : Nat → σ → Cost)
    (kidL kidR : Nat → σ → σ) (dropL dropR : Nat) (thr : Nat → Nat)
    (h0 : ∀ f x, thr 0 ≤ f → (C 0 f x).costN? 0 env aenv = some (S 0 x))
    (hS : ∀ d x, S (d+1) x = S d (kidL d x) + S d (kidR d x))
    (hs : ∀ d f x (a b : Cost), thr (d+1) ≤ f →
      (C d (f - dropL) (kidL d x)).costN? 0 env aenv = some a →
      (C d (f - dropR) (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) f x).costN? 0 env aenv = some (p + (a + b)))
    (hthr : ∀ d f, thr (d+1) ≤ f → thr d ≤ f - dropL ∧ thr d ≤ f - dropR) :
    ∀ d f x, thr d ≤ f →
      (C d f x).costN? 0 env aenv = some (scale (2^d - 1) p + S d x) := by
  intro d
  induction d with
  | zero => intro f x hf; simpa using h0 f x hf
  | succ t ih =>
      intro f x hf
      obtain ⟨hL, hR⟩ := hthr t f hf
      rw [hs t f x _ _ hf (ih (f - dropL) (kidL t x) hL) (ih (f - dropR) (kidR t x) hR),
        scale_step_leaf t p (S t (kidL t x)) (S t (kidR t x)), ← hS t x]

/-! ### §2c′ The index split for `hS`

The `2^(d+1)` leaves of a Gray walk are the `2^d` leaves of each child, split by the low bit: leaf
`k = 2m` lies under `kidL` and leaf `k = 2m+1` under `kidR`. The self-recursive rows write their
leaf sum as `Σ k < 2^d . f(base + k·2^i)`, and this identity splits it. -/

theorem sum_range_two_mul_split (n : Nat) (f : Nat → Nat) :
    ∑ k ∈ Finset.range (2*n), f k
      = (∑ m ∈ Finset.range n, f (2*m)) + (∑ m ∈ Finset.range n, f (2*m+1)) := by
  induction n with
  | zero => simp
  | succ t ih =>
      have e : 2*(t+1) = (2*t + 1) + 1 := by omega
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      omega

/-- Check of the split for `f = id` over `range 4`: the even indices give `0 + 2 = 2` and the odd
ones `1 + 3 = 4`. -/
theorem the_split_separates :
    (∑ m ∈ Finset.range 2, (2*m)) = 2 ∧ (∑ m ∈ Finset.range 2, (2*m+1)) = 4
      ∧ (∑ k ∈ Finset.range 4, k) = 6 := by decide

/-! ## §3 Checks

`hs` constrains `C` at `d+1` in terms of `C` at `d`. The first theorem shows that the hypotheses can
be met. -/

/-- **The hypotheses are satisfiable**, on the smallest circuit family with the right shape: a node
    is one `CX` (`p = {cliff := 1}`), the leaf is `skip`.  The cost is `2^d − 1` Cliffords. -/
theorem selfrec_is_satisfiable (env : VarEnv) (aenv : ArrEnv) :
    ∃ C : Nat → Unit → Circ,
      (∀ d x, (C d x).costN? 0 env aenv = some (scale (2^d - 1) ({ cliff := 1 } : Cost))) := by
  refine ⟨fun d _ => Nat.rec Circ.skip
      (fun _ prev => Circ.seq (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) (Circ.seq prev prev)) d, ?_⟩
  refine cost_selfrec_binary _ ({ cliff := 1 } : Cost) ({} : Cost) (fun _ x => x) (fun _ x => x)
    (fun _ => rfl) ?_
  intro d x a b ha hb
  -- one node is `CX ⨾ (child ⨾ child)`; `cost_seq` twice, and the CX prices by `rfl`.
  exact cost_seq (rfl : (Circ.CX (GExpr.lit 0) (GExpr.lit 1)).costN? 0 env aenv
      = some ({ cliff := 1 } : Cost)) (cost_seq ha hb)

/-- At `d = 3` a node that costs one Clifford gives `7`, which is neither the depth `3` nor the
number of leaves `8`. -/
theorem selfrec_closed_form_is_not_the_depth :
    (scale (2^3 - 1) ({ cliff := 1 } : Cost)).cliff = 7
  ∧ (scale (2^3 - 1) ({ cliff := 1 } : Cost)).cliff ≠ 3
  ∧ (scale (2^3 - 1) ({ cliff := 1 } : Cost)).cliff ≠ 2^3 := by
  refine ⟨by decide, by decide, by decide⟩

/-- The closed form agrees with the declared block of `phPhaseWalkSkeleton` at every depth.  One
    node of that gadget is `2 CCX + 2 X + 1 CX`, so `p = {toff 2, t 14, cliff 3}`; the block
    declares `toffoli: 2·(2^d − 1)`, `t: 14·(2^d − 1)`, `clifford: 3·(2^d − 1)`.  This is an
    equality of the two formulas only. The row itself also needs `hs` from the elaborator. -/
theorem selfrec_matches_the_phaseup_block (d : Nat) :
    scale (2^d - 1) ({ t := 14, toff := 2, cliff := 3 } : Cost)
      = { t := 14 * (2^d - 1), toff := 2 * (2^d - 1), cliff := 3 * (2^d - 1),
          rot := 0, meas := 0 } := by
  simp [scale, Nat.mul_comm]

/-! ## §4 The Σ-leaf case

`bqTree`'s `clifford` and `ulGrayWalk`'s are not of the constant-leaf form above: their leaf is
a different table row per leaf, so the block reads
`(2·(2^d − 1)) + (Σ k < 2^d . popc(nWord, T[tOff + v + k]))`.  §2c's
`cost_selfrec_binary_leafsum_fueled` is that rule, with the index split `sum_range_two_mul_split`
(§2c′); `CorpusArithResourceBabbushQROM.bqTree_cost` and
`CorpusArithResourceGrayWalk.ulGrayWalk_cost` instantiate it. -/

end FormalRV.QParamSpec.CostSelfRec
