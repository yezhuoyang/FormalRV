import FormalRV.QParamSpec.Basis.Rail.BasisRule

/-!
# The natural-number value calculus

The values of spec expressions that mean a natural number (`valN_sub`, `valN_pow`, `valN_mod`,
`valN_shr`, `valN_xor`), the `requires` column in both directions (`holds_le`, `le_of_holds`, ...),
and the corpus's bit-level `define`s as values over any `DefEnv`: `bit` (`bitN`), `xorN`
(`xorN_value_gen`, `testBit_xorNN`), words from a bit family (`bitWord`) and `andN`
(`andN_value_gen`, `testBit_andNN`).
-/

namespace FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §8 The nat-value calculus — an `SExpr` that *means* a natural number

**`toN` is lossy, so a `toN`-only lemma cannot compose.**  Every corpus `define` computes on ℕ,
but `SExpr.evalF` computes in ℂ and `toN = ⌊·.re⌋.toNat` collapses everything negative to `0`.  A
`define` whose argument is another `define` — `cxV(u,w,x) = xorInto(x, w, bit(x,u))` is the corpus's
own shape — needs the argument's ℂ value, not its `toN`.  So the composable statement is the
ℂ-level one, `evalF … = (n : ℂ)`, and `toN` is read off at the very end (`valN_toN`).

The payoff: every arithmetic arm of `SExpr` gets one lemma here, and every `define` in every
corpus file is then a chain of them.  `MeasAdder`'s six `define`s cost six applications; nothing
about ℂ, `Int.fdiv` or `⌊·⌋` reaches a lane again.

`.sub` is the one arm with a side condition: ℂ subtraction is honest and ℕ subtraction is monus,
so they agree only under `y ≤ x`.  That is where `2^k ≤ x` enters the `flip` chain, discharged from
`Nat.testBit x k = true` by `two_pow_le_of_testBit` above. -/

/-- read a natural value back out as a `toN` — the last step of every `define` chain. -/
theorem valN_toN {de : DefEnv} {fuel : Nat} {c : Ctx} {e : SExpr} {n : Nat}
    (h : SExpr.evalF de fuel c e = (n : ℂ)) : toN (SExpr.evalF de fuel c e) = n := by
  rw [h]; exact toN_natCast n

theorem valN_var (de : DefEnv) (fuel : Nat) (c : Ctx) (s : String) (n : Nat)
    (h : c.lookupVar s = (n : ℂ)) : SExpr.evalF de fuel c (SExpr.var s) = (n : ℂ) := by
  simp only [SExpr.evalF]; exact h

/-- The one arm with a side condition — ℂ subtraction is honest, ℕ subtraction is monus. -/
theorem valN_sub (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hle : y ≤ x) :
    SExpr.evalF de fuel c (SExpr.sub a b) = ((x - y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]
  rw [Nat.cast_sub hle]

theorem valN_pow (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x k : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (k : ℂ)) :
    SExpr.evalF de fuel c (SExpr.pow a b) = ((x ^ k : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb, toI_natCast]
  rw [zpow_natCast]
  push_cast
  ring

theorem valN_mod (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hy : 0 < y) :
    SExpr.evalF de fuel c (SExpr.mod a b) = ((x % y : Nat) : ℂ) := by
  have hyz : ((y : ℤ)) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [SExpr.evalF, ha, hb, toI_natCast]
  rw [ite_eq_right hyz]
  norm_cast

/-- `>>` lowers to `Int.fdiv`, and `simp` will rewrite that to `Int./` before any bridge lemma
    fires — so the bridge goes into the `simp only` set, not after it. -/
theorem valN_shr (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x k : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (k : ℂ)) :
    SExpr.evalF de fuel c (SExpr.shr a b) = ((x / 2 ^ k : Nat) : ℂ) := by
  have key : Int.fdiv (x : ℤ) ((2 : ℤ) ^ k) = ((x / 2 ^ k : Nat) : ℤ) := by
    rw [show ((2 : ℤ) ^ k) = ((2 ^ k : Nat) : ℤ) by push_cast; ring, ← Int.ofNat_fdiv]
  simp only [SExpr.evalF, ha, hb, toI_natCast, toN_natCast, key]
  norm_cast

theorem valN_xor (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (SExpr.xor a b) = ((Nat.xor x y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb, toN_natCast]

/-! ## §6d The `requires` column, in both directions — the one canonical copy

**These four constructors were proved in four files, ten copies, byte for byte**
(`Audit/Vanilla/ProgramRow.lean`, `Corpus/Grover/Proof.lean`, `Corpus/Lookup/Proof.lean`, and —
under the primed names `holds_eq'`/`holds_ne'` a name-keyed duplicate scan cannot see —
`Corpus/Lookup/SegCohFreeOffsets.lean`).  That last file's own docstring named the cause:
*"`=` and `≠` are only in `Audit/Vanilla/ProgramRow.lean`, so they are re-stated here rather than
importing the Shor lane into the Lookup one."*  The lanes were right to refuse the cross-import;
what was missing is a shared home, and this is it — beside the `valN_*` family they are stated over.

And the eliminators are new.  The tree could only ever satisfy a `requires` (the anti-vacuity
witnesses); reading one back out — which is what a row must do to use its own precondition instead
of restating it in ℕ — had no lemma at all.  See `Audit/Vanilla/RequiresDecode.lean`.

`SProp'.holds` compares at **ℤ** (`CmpOp.rel` over `toI`), which is precisely why a ℕ
restatement of a conjunct is a different proposition that happens to read the same. -/

theorem holds_le (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a ≤ b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.le l r) := by
  simp only [SProp'.holds, hl, hr, toI_natCast]
  show ((a : Nat) : ℤ) ≤ ((b : Nat) : ℤ)
  exact_mod_cast hab

theorem holds_lt (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a < b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.lt l r) := by
  simp only [SProp'.holds, hl, hr, toI_natCast]
  show ((a : Nat) : ℤ) < ((b : Nat) : ℤ)
  exact_mod_cast hab

theorem holds_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a = b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.eq l r) := by
  simp only [SProp'.holds, hl, hr, toI_natCast]
  show ((a : Nat) : ℤ) = ((b : Nat) : ℤ)
  exact_mod_cast hab

theorem holds_ne (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a ≠ b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.ne l r) := by
  simp only [SProp'.holds, hl, hr, toI_natCast]
  show ((a : Nat) : ℤ) ≠ ((b : Nat) : ℤ)
  exact_mod_cast hab

/-- **Reading a `≤` conjunct back out.**  `CmpOp.rel` does not unfold under
    `exact_mod_cast`; the ℤ ascription is what forces it. -/
theorem le_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.le l r)) : a ≤ b := by
  simp only [SProp'.holds, hl, hr, toI_natCast] at h
  have h' : ((a : Nat) : ℤ) ≤ ((b : Nat) : ℤ) := h
  exact_mod_cast h'

theorem lt_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.lt l r)) : a < b := by
  simp only [SProp'.holds, hl, hr, toI_natCast] at h
  have h' : ((a : Nat) : ℤ) < ((b : Nat) : ℤ) := h
  exact_mod_cast h'

theorem eq_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.eq l r)) : a = b := by
  simp only [SProp'.holds, hl, hr, toI_natCast] at h
  have h' : ((a : Nat) : ℤ) = ((b : Nat) : ℤ) := h
  exact_mod_cast h'

theorem ne_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.ne l r)) : a ≠ b := by
  simp only [SProp'.holds, hl, hr, toI_natCast] at h
  have h' : ((a : Nat) : ℤ) ≠ ((b : Nat) : ℤ) := h
  exact_mod_cast h'

/-- the `=`-tested conditional.  `cmpHolds .eq` compares in ℂ, and `Nat.cast_inj` is what makes
    that the same test as the ℕ one — which is the whole reason a lane may reason on ℕ. -/
theorem valN_iteCmp_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (hthen : x = y → SExpr.evalF de fuel c a = (n : ℂ))
    (helse : ¬ x = y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.eq l r a b) = (n : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.eq l r a b)
      = if cmpHolds CmpOp.eq (SExpr.evalF de fuel c l) (SExpr.evalF de fuel c r)
        then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
    conv_lhs => rw [SExpr.evalF]
  have hc : cmpHolds CmpOp.eq ((x : Nat) : ℂ) ((y : Nat) : ℂ) = decide (x = y) := by
    simp [cmpHolds]
  rw [hstep, hl, hr, hc]
  by_cases h : x = y
  · rw [ite_eq_left (by simp [h])]; exact hthen h
  · rw [ite_eq_right (by simp [h])]; exact helse h

/-- `//` as a value — floor division.

Had no consumer until now.  `Shor.prog`'s `cfDen` is the first `define` in the corpus to use
`//` (`cfDen(k+1,o,d,qp,qc) = … cfDen(k, d, o % d, qc, ((o // d) * qc) + qp)`), so the `.fdiv` arm
of `SExpr.evalF` had no `valN_` eliminator.  Same shape as `valN_mod`: the arm guards on `y = 0`,
so `0 < y` is required, and the `Int.fdiv` bridge goes into the rewrite the way `valN_shr` does. -/
theorem valN_fdiv (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hy : 0 < y) :
    SExpr.evalF de fuel c (SExpr.fdiv a b) = ((x / y : Nat) : ℂ) := by
  have hyz : ((y : ℤ)) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [SExpr.evalF, ha, hb, toI_natCast]
  rw [ite_eq_right hyz, ← Int.ofNat_fdiv]
  norm_cast

/-- The `≠`-tested conditional as a value.

Also had no consumer: `.iteCmp CmpOp.ne` appears in no Lean file today.  `Shor.prog`'s
`ofIter` is its first — it tests `ofIter(k,…) ≠ 0` where SQIR's `OF_post'` tests `= 0` with the
branches swapped, so this eliminator is what lets the two be reconciled without restating either. -/
theorem valN_iteCmp_ne (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (hthen : ¬ x = y → SExpr.evalF de fuel c a = (n : ℂ))
    (helse : x = y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.ne l r a b) = (n : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.ne l r a b)
      = if cmpHolds CmpOp.ne (SExpr.evalF de fuel c l) (SExpr.evalF de fuel c r)
        then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
    conv_lhs => rw [SExpr.evalF]
  have hc : cmpHolds CmpOp.ne ((x : Nat) : ℂ) ((y : Nat) : ℂ) = decide (¬ x = y) := by
    simp [cmpHolds]
  rw [hstep, hl, hr, hc]
  by_cases h : x = y
  · rw [ite_eq_right (by simp [h])]; exact helse h
  · rw [ite_eq_left (by simp [h])]; exact hthen h

/-! ### §8a `bit` — the corpus's one bit-extraction `define`, as a value

Stated over any `DefEnv` that declares it, using only §7's `div_mod_two_eq_bit` and §8's
`valN_*`.  `primer`, `Grover`, `MeasAdder` and `Shor` all declare the same
`define bit(e, k) = (e >> k) % 2`, so Rail is its home: `Primer` imports Rail and not Shor. -/

def bitN (e k : Nat) : Nat := if Nat.testBit e k then 1 else 0

/-- `bit` is 0 or 1.  Lives here, with the `bitN` it is about, not in whichever lane needed
it first: `GE2021.prog`'s `xorBitAt` chain and its `ppSpec` product both spend it, and a
ℕ-subtraction side condition somewhere else will want it next. -/
theorem bitN_lt_two (x k : Nat) : bitN x k < 2 := by
  unfold bitN; cases Nat.testBit x k <;> decide

/-- The low bit of a product of two `bit`s is their conjunction. -/
theorem testBit_bitN_mul (x a b : Nat) :
    (bitN x a * bitN x b).testBit 0 = (x.testBit a && x.testBit b) := by
  unfold bitN
  cases x.testBit a <;> cases x.testBit b <;> rfl

/-- `bit` as a value, over any `DefEnv` that declares it. -/
theorem bit_value_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (A K : SExpr) (a k : Nat)
    (ha : SExpr.evalF de F c A = (a : ℂ))
    (hk : SExpr.evalF de F c K = (k : ℂ)) :
    SExpr.evalF de (F+1) c (SExpr.app "bit" [A, K]) = ((bitN a k : Nat) : ℂ) := by
  have hunf : SExpr.evalF de (F+1) c (SExpr.app "bit" [A, K])
      = SExpr.evalF de F
          { c with vars := [("e", SExpr.evalF de F c A),
                            ("k", SExpr.evalF de F c K)] ++ c.vars }
          (SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hlk]
    rfl
  rw [hunf, ha, hk]
  set c' : Ctx := { c with vars := [("e", (a:ℂ)), ("k", (k:ℂ))] ++ c.vars } with hc'
  rw [valN_mod de F c' _ _ (a / 2 ^ k) 2
        (valN_shr de F c' _ _ a k (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
        (evalF_lit_any _ _ _ _) (by norm_num)]
  rw [div_mod_two_eq_bit]
  rfl

/-! ### §8a′ `xorN` — the corpus's low-`k` bitwise XOR, over any `DefEnv`

It lives on the shared rail for the reason §8a gives for `bit_value_gen`: a `DefEnv`-general value
chain kept in one corpus's proof file is unreachable from the others.  `primer` / `Grover` /
`MeasAdder` / `Shor` and `FormalRV/Arithmetic/Adder/{cuccaro,gidney}.prog` all declare the same
`define xorN(k+1,x,y) = xorN(k,x,y) + ((bit(x,k) ⊕ bit(y,k)) * 2^k)`.

The `shDefs` instances (`xorN_lookup`, `sh_xorN_unfold`, `sh_xorN_value`,
`sh_xorN_value_is_satisfiable`) name the Shor file's own `DefEnv` and live with it, as
`sh_bit_value` does. -/

def xorNN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | k + 1, x, y => xorNN k x y + (Nat.xor (bitN x k) (bitN y k)) * 2^k

abbrev xorNBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.add (SExpr.app "xorN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
      (SExpr.mul
        (SExpr.xor (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                   (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)]))
        (SExpr.pow (.lit 2) (SExpr.sub (.var "k") (.lit 1)))))

/-! ### The value chain, over any `DefEnv` that declares these two `define`s

**This was `shDefs`-specific, and that blocked the `FormalRV/Arithmetic/` port.**  Every `.prog`
declaring the same `define bit` / `define xorN` — `Shor.prog`, `Grover.prog`, and now
`FormalRV/Arithmetic/Adder/cuccaro.prog` — needs this chain, and a per-file copy would be a second
rail for one lemma.  Generalising costs two hypotheses and no proof change; the `shDefs` versions
below are instances, exactly as `sh_bit_value` is of `bit_value_gen`.

`xorNN`, `xorNN_lt`, `bitN_xor_eq` and `testBit_xorNN` were already `DefEnv`-free — they are
statements about `Nat`, not about a parse — so only these two needed the treatment. -/

theorem xorN_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "xorN")
      = some ("xorN", { params := ["k","x","y"], body := xorNBody }))
    (F : Nat) (c : Ctx) (K X Y : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "xorN" [K, X, Y])
      = SExpr.evalF de F
          { c with vars := [("k", SExpr.evalF de F c K),
                            ("x", SExpr.evalF de F c X),
                            ("y", SExpr.evalF de F c Y)] ++ c.vars }
          xorNBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]
  rfl

/-! ### `_at` vs `_gen` — why the weaker hypothesis exists

A `∀ f` argument hypothesis cannot be met by a nested `define`.  `xorN_value_gen` demands
`∀ f, SExpr.evalF de f c Ye = y` — true of a variable (a lookup ignores fuel) and of a literal,
and false of `andN(n, u, v)`, which evaluates to `0` at small fuel because `.app` is the one
fuel-consuming arm (§3).  So a block whose `ensures` is `xorN(n, t, andN(n, a, b))` — Cain–Xu's
`qclaInitG` and `qclaMask`, i.e. every CCX row — cannot use the `_gen` form.

The proof consumes each argument at exactly one fuel, `F + k`, and the recursive call re-supplies
its own hypotheses as variable lookups (which are `∀ f`).  So the `_at` form below states that
hypothesis, and `_gen` is a one-line corollary that instantiates it.

When an `ensures` nests one `define` inside another, use `_at` and count the fuel: the outer call
needs its argument at `F + k`, and the inner chain delivers at `F' + (k+1)`, so the outer fuel is
one higher than it looks.
-/
/-- `xorN` as a value.  Fuel `F + (k+1)`: entering costs 1 and the recursive call sits at
    the same depth as the two `bit` calls, so the bound grows by one per level (unlike `vCas`, whose
    nested `cxV` cost 2). -/

theorem xorN_value_at (de : DefEnv)
    (hlkX : de.find? (fun p => p.1 == "xorN")
      = some ("xorN", { params := ["k","x","y"], body := xorNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      SExpr.evalF de (F + k) c Ke = (k : ℂ) →
      SExpr.evalF de (F + k) c Xe = (x : ℂ) →
      SExpr.evalF de (F + k) c Ye = (y : ℂ) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "xorN" [Ke, Xe, Ye])
        = ((xorNN k x y : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Xe Ye hK _ _
      simp only [Nat.add_zero] at hK
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, xorN_unfold_gen de hlkX F c Ke Xe Ye, hK]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)),
                                        ("x", SExpr.evalF de F c Xe),
                                        ("y", SExpr.evalF de F c Ye)] ++ c.vars } with hc'
      refine valN_iteCmp_eq de F c' _ _ _ _ 0 0 (xorNN 0 x y)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Xe Ye hK hX hY
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, xorN_unfold_gen de hlkX (F + (K+1)) c Ke Xe Ye, hK, hX, hY]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))]
                              ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF de f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF de f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvy : ∀ f, SExpr.evalF de f c' (SExpr.var "y") = ((y:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub de f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "xorN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
          = ((xorNN K x y : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvx _) (hvy _)
      have hbx : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN x K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ x K (hvx _) (hpred _)
      have hby : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN y K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ y K (hvy _) (hpred _)
      refine valN_iteCmp_eq de (F + (K+1)) c' _ _ _ _ (K+1) 0 (xorNN (K+1) x y)
        (hvk _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        exact evalF_add_nat _ _ _ _ _ (xorNN K x y) ((Nat.xor (bitN x K) (bitN y K)) * 2^K) hrec
          (evalF_mul_nat _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hbx hby)
            (valN_pow _ _ _ _ _ 2 K (evalF_lit_any _ _ _ _) (hpred _)))


/-- the `∀ f` form, kept so every existing caller (`CorpusShor`, `CorpusArithCuccaro`,
`CorpusArithGidney`, …) is unchanged.  It is `xorN_value_at` with each hypothesis instantiated at
the one fuel the proof uses. -/
theorem xorN_value_gen (de : DefEnv)
    (hlkX : de.find? (fun p => p.1 == "xorN")
      = some ("xorN", { params := ["k","x","y"], body := xorNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      (∀ f, SExpr.evalF de f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF de f c Xe = (x : ℂ)) →
      (∀ f, SExpr.evalF de f c Ye = (y : ℂ)) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "xorN" [Ke, Xe, Ye])
        = ((xorNN k x y : Nat) : ℂ) :=
  fun k F c Ke Xe Ye hK hX hY =>
    xorN_value_at de hlkX hlkB x y k F c Ke Xe Ye (hK _) (hX _) (hY _)

/-! ## the bit characterisation — what a row actually reads -/

theorem xorNN_lt (k x y : Nat) : xorNN k x y < 2^k := by
  induction k with
  | zero => simp [xorNN]
  | succ m ih =>
      have hb : Nat.xor (bitN x m) (bitN y m) ≤ 1 := by
        unfold bitN
        cases Nat.testBit x m <;> cases Nat.testBit y m <;> decide
      have : (2:Nat)^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
      show xorNN m x y + (Nat.xor (bitN x m) (bitN y m)) * 2^m < 2^(m+1)
      have := Nat.mul_le_mul_right (2^m) hb
      omega

/-- the `Nat`-valued xor of two bits is the `Bool` xor, as a 0/1 literal. -/
theorem bitN_xor_eq (x y k : Nat) :
    Nat.xor (bitN x k) (bitN y k)
      = if (Nat.testBit x k ^^ Nat.testBit y k) then 1 else 0 := by
  unfold bitN
  cases Nat.testBit x k <;> cases Nat.testBit y k <;> rfl

/-- **`xorN k x y` is the low-`k` bitwise XOR.**  Bit `j < k` is `x_j ⊕ y_j`.  This is the
    form the corpus's `ensures` cells are written in. -/
theorem testBit_xorNN (x y : Nat) :
    ∀ (k j : Nat), j < k → Nat.testBit (xorNN k x y) j = (Nat.testBit x j ^^ Nat.testBit y j) := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : xorNN m x y < 2^m := xorNN_lt m x y
      show Nat.testBit (xorNN m x y + (Nat.xor (bitN x m) (bitN y m)) * 2^m) j = _
      rw [bitN_xor_eq]
      by_cases hb : (Nat.testBit x m ^^ Nat.testBit y m) = true
      · rw [ite_eq_left hb, Nat.one_mul, Nat.add_comm]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]
          rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega : j < m), ih j (by omega)]
      · rw [Bool.not_eq_true] at hb
        rw [ite_eq_right (by simp [hb]), Nat.zero_mul, Nat.add_zero]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_lt_two_pow hlt, hb]
        · exact ih j (by omega)

/-! ### §8a‴ A word built from an arbitrary bit family

**`xorNN` above is this, at one family.**  So is `andNN` below, and so is `CainXu2026.prog`'s
`cWordPG(n, p, g) = Σ j < n+1 . cFromPG(j, p, g) * 2^j`.  Each was about to grow its own
`_lt` / `testBit_` pair by copy — three copies of one induction.  The general one is here; when
`xorNN` or `andNN` is next touched, derive it from `bitWord` rather than editing its copy.

The two facts a row actually spends are `testBit_bitWord` (bit `j < w` is `b j`) and
`testBit_bitWord_high` (everything at or above `w` is clear) — a band's `ensures` needs both,
because `writeBits` fixes the band and the `assumes` fixes the rest. -/

/-- bit `j` of `bitWord b w` is `b j` for `j < w`, and `false` above. -/
def bitWord (b : Nat → Bool) : Nat → Nat
  | 0     => 0
  | w + 1 => bitWord b w + (if b w then 2 ^ w else 0)

@[simp] theorem bitWord_zero (b : Nat → Bool) : bitWord b 0 = 0 := rfl

theorem bitWord_succ (b : Nat → Bool) (w : Nat) :
    bitWord b (w + 1) = bitWord b w + (if b w then 2 ^ w else 0) := rfl

theorem bitWord_lt (b : Nat → Bool) : ∀ w, bitWord b w < 2 ^ w := by
  intro w
  induction w with
  | zero => simp
  | succ m ih =>
      rw [bitWord_succ, pow_succ]
      cases b m <;> simp <;> omega

theorem testBit_bitWord (b : Nat → Bool) :
    ∀ w j, j < w → Nat.testBit (bitWord b w) j = b j := by
  intro w
  induction w with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : bitWord b m < 2 ^ m := bitWord_lt b m
      rw [bitWord_succ]
      cases hb : b m
      · rw [ite_eq_right (by simp), Nat.add_zero]
        by_cases hjm : j = m
        · subst hjm; rw [Nat.testBit_lt_two_pow hlt, hb]
        · exact ih j (by omega)
      · rw [ite_eq_left (by simp), Nat.add_comm]
        by_cases hjm : j = m
        · subst hjm; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]; rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega : j < m)]; exact ih j (by omega)

theorem testBit_bitWord_high (b : Nat → Bool) (w j : Nat) (hj : w ≤ j) :
    Nat.testBit (bitWord b w) j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitWord_lt b w) (Nat.pow_le_pow_right (by omega) hj))

/-- \u26a0\u26a0 anti-vacuity, and at a family that is not constant: `bitWord` of "bit 1 only" over
    three positions is `2`, not `0` and not `7`. -/
theorem bitWord_is_satisfiable :
    bitWord (fun j => decide (j = 1)) 3 = 2
      ∧ Nat.testBit (bitWord (fun j => decide (j = 1)) 3) 1 = true
      ∧ Nat.testBit (bitWord (fun j => decide (j = 1)) 3) 5 = false := by
  refine ⟨by decide, by decide, testBit_bitWord_high _ 3 5 (by omega)⟩

/-! ### §8a″ `andN` — the corpus's low-`k` bitwise and, over any `DefEnv`

It lives here for the reason §8a′ gives for `xorN`: more than one `.prog` declares `andN` (the
Gidney ripple-carry adder and `CainXu2026.prog`).  Their bodies are the same term: one writes
`bit(x,k) * bit(y,k) * 2^k` and the other `(bit(x,k) * bit(y,k)) * 2^k`, and `*` is
left-associative, so both parse to `mul (mul bit bit) (pow 2 k)`.

The consumers are the CCX rows.  A `for … CCX(a, b, t)` writes `t ⊕= a·b`, so its `ensures` is
`xorN(n, t, andN(n, a, b))` — Cain–Xu's `qclaInitG` and `qclaMask` are both that shape.  An
unresolved `define` evaluates to `0` silently (§3), so these rows need this section to evaluate
their `ensures`.

`andNN`, `andNN_lt` and `testBit_andNN` are `DefEnv`-free — they are statements about `Nat` — so
only the unfold and the value chain carry a `DefEnv`, exactly as in §8a′. -/

def andNN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | k + 1, x, y => andNN k x y + (bitN x k * bitN y k) * 2^k

abbrev andNBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.add (SExpr.app "andN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
      (SExpr.mul
        (SExpr.mul (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                   (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)]))
        (SExpr.pow (.lit 2) (SExpr.sub (.var "k") (.lit 1)))))

theorem andN_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "andN")
      = some ("andN", { params := ["k","x","y"], body := andNBody }))
    (F : Nat) (c : Ctx) (K X Y : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "andN" [K, X, Y])
      = SExpr.evalF de F
          { c with vars := [("k", SExpr.evalF de F c K),
                            ("x", SExpr.evalF de F c X),
                            ("y", SExpr.evalF de F c Y)] ++ c.vars }
          andNBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]
  rfl

/-- `andN` as a value.  Fuel `F + (k+1)` — the same accounting §8a′ pays: entering costs
    one and the recursive call sits at the same depth as the two `bit` calls, so the bound grows by
    one per level. -/
theorem andN_value_at (de : DefEnv)
    (hlkA : de.find? (fun p => p.1 == "andN")
      = some ("andN", { params := ["k","x","y"], body := andNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      SExpr.evalF de (F + k) c Ke = (k : ℂ) →
      SExpr.evalF de (F + k) c Xe = (x : ℂ) →
      SExpr.evalF de (F + k) c Ye = (y : ℂ) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "andN" [Ke, Xe, Ye])
        = ((andNN k x y : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Xe Ye hK _ _
      simp only [Nat.add_zero] at hK
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, andN_unfold_gen de hlkA F c Ke Xe Ye, hK]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)),
                                        ("x", SExpr.evalF de F c Xe),
                                        ("y", SExpr.evalF de F c Ye)] ++ c.vars } with hc'
      refine valN_iteCmp_eq de F c' _ _ _ _ 0 0 (andNN 0 x y)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Xe Ye hK hX hY
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, andN_unfold_gen de hlkA (F + (K+1)) c Ke Xe Ye, hK, hX, hY]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))]
                              ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF de f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF de f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvy : ∀ f, SExpr.evalF de f c' (SExpr.var "y") = ((y:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub de f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "andN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
          = ((andNN K x y : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvx _) (hvy _)
      have hbx : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN x K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ x K (hvx _) (hpred _)
      have hby : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN y K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ y K (hvy _) (hpred _)
      refine valN_iteCmp_eq de (F + (K+1)) c' _ _ _ _ (K+1) 0 (andNN (K+1) x y)
        (hvk _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        exact evalF_add_nat _ _ _ _ _ (andNN K x y) ((bitN x K * bitN y K) * 2^K) hrec
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hbx hby)
            (valN_pow _ _ _ _ _ 2 K (evalF_lit_any _ _ _ _) (hpred _)))


/-- the `∀ f` form of §8a″, for symmetry with `xorN_value_gen`. -/
theorem andN_value_gen (de : DefEnv)
    (hlkA : de.find? (fun p => p.1 == "andN")
      = some ("andN", { params := ["k","x","y"], body := andNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      (∀ f, SExpr.evalF de f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF de f c Xe = (x : ℂ)) →
      (∀ f, SExpr.evalF de f c Ye = (y : ℂ)) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "andN" [Ke, Xe, Ye])
        = ((andNN k x y : Nat) : ℂ) :=
  fun k F c Ke Xe Ye hK hX hY =>
    andN_value_at de hlkA hlkB x y k F c Ke Xe Ye (hK _) (hX _) (hY _)

theorem andNN_lt (k x y : Nat) : andNN k x y < 2^k := by
  induction k with
  | zero => simp [andNN]
  | succ m ih =>
      have hb : bitN x m * bitN y m ≤ 1 := by
        unfold bitN
        cases Nat.testBit x m <;> cases Nat.testBit y m <;> decide
      have : (2:Nat)^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
      show andNN m x y + (bitN x m * bitN y m) * 2^m < 2^(m+1)
      have := Nat.mul_le_mul_right (2^m) hb
      omega

/-- the `Nat`-valued product of two bits is the `Bool` and, as a 0/1 literal. -/
theorem bitN_and_eq (x y k : Nat) :
    bitN x k * bitN y k = if (Nat.testBit x k && Nat.testBit y k) then 1 else 0 := by
  unfold bitN
  cases Nat.testBit x k <;> cases Nat.testBit y k <;> rfl

/-- **`andN k x y` is the low-`k` bitwise AND.**  Bit `j < k` is `x_j ∧ y_j`.  The exact
    twin of `testBit_xorNN`, and the form a CCX row's `ensures` is written in. -/
theorem testBit_andNN (x y : Nat) :
    ∀ (k j : Nat), j < k → Nat.testBit (andNN k x y) j = (Nat.testBit x j && Nat.testBit y j) := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : andNN m x y < 2^m := andNN_lt m x y
      show Nat.testBit (andNN m x y + (bitN x m * bitN y m) * 2^m) j = _
      rw [bitN_and_eq]
      by_cases hb : (Nat.testBit x m && Nat.testBit y m) = true
      · rw [ite_eq_left hb, Nat.one_mul, Nat.add_comm]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]
          rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega : j < m), ih j (by omega)]
      · rw [Bool.not_eq_true] at hb
        rw [ite_eq_right (by simp [hb]), Nat.zero_mul, Nat.add_zero]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_lt_two_pow hlt, hb]
        · exact ih j (by omega)

/-- Anti-vacuity for §8a″: it computes, and it computes something a typo would get wrong.
    `andN 4 0b1100 0b1010 = 0b1000 = 8` — the two operands share exactly bit 3. -/
theorem andNN_is_satisfiable : andNN 4 12 10 = 8 := by decide

end FormalRV.QParamSpec.BasisRail
