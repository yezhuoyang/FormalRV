/-
  FormalRV.Shor.Program.Equiv — the AST ≡ repo-gate bridge.

  Goal: show the AST gadgets act on basis states exactly like the repo's proven `Gate` objects, so
  the existing correctness proofs (`modmult_correct`, `ModMulImpl`,
  `Shor_correct_parametric_modmult`, …) transfer to the AST program with no re-proving.

  Notion of equivalence: `Represents env c g := ∀ f, c.applyNat env f = Gate.applyNat g f`.
  SEMANTIC (not syntactic) equality is the right notion: the repo builds its loops with BOTH
  associations — `cuccaro_maj_chain` recurses head-first (right-assoc, `I` at the end) while
  `modmult_prefix_gate` recurses tail-first (left-assoc, `I` at the start) — so no single `forRange`
  translation can match both as raw terms, while `Gate.seq` associativity is semantically irrelevant.
-/
import FormalRV.Shor.Program.Gadgets
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.Cuccaro.CuccaroAddConst
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd

namespace FormalRV.Shor.Program.Equiv

open FormalRV.Shor.Program.GateLang FormalRV.Shor.Program.Gadgets
open FormalRV.Framework FormalRV.BQAlgo

/-- The AST program `c` (under `env`) acts on basis states exactly like the repo gate `g`. -/
def Represents (env : List (String × Nat)) (c : Circ) (g : Gate) : Prop :=
  ∀ f, Circ.applyNat env c f = Gate.applyNat g f

/-! ## The language's state update IS the repo's `update` (definitional). -/

theorem setBit_eq_update (f : Nat → Bool) (q : Nat) (b : Bool) : setBit f q b = update f q b := rfl

/-! ## Elementary gates and composition -/

theorem represents_skip (env) : Represents env .skip Gate.I := fun _ => rfl

theorem represents_X (env) (e : GExpr) : Represents env (.X e) (Gate.X (e.eval env)) := fun _ => rfl

theorem represents_CX (env) (a b : GExpr) :
    Represents env (.CX a b) (Gate.CX (a.eval env) (b.eval env)) := fun _ => rfl

theorem represents_CCX (env) (a b c : GExpr) :
    Represents env (.CCX a b c) (Gate.CCX (a.eval env) (b.eval env) (c.eval env)) := fun _ => rfl

theorem represents_seq {env c₁ c₂ g₁ g₂}
    (h₁ : Represents env c₁ g₁) (h₂ : Represents env c₂ g₂) :
    Represents env (c₁ ⨾ c₂) (Gate.seq g₁ g₂) := by
  intro f
  show Circ.applyNat env c₂ (Circ.applyNat env c₁ f) = Gate.applyNat g₂ (Gate.applyNat g₁ f)
  rw [h₁, h₂]

/-! ## The loop rule.

`forRange` folds LEFT over `List.range n`, i.e. it applies index `0` first — matching the repo's
head-first chain recursion `chain (n+1) q = cell q ; chain n (q+2)`. The lemma below is the reusable
bridge between the two, stated for an arbitrary per-index step function. -/

/-- A left fold over `range n` whose step is re-based by `+2` equals the repo's head-first
    two-step-stride recursion. This is THE loop-shape lemma the chain gadgets need. -/
theorem foldl_range_stride2
    (step : Nat → (Nat → Bool) → (Nat → Bool)) (cell : Nat → Gate) (rec : Nat → Nat → Gate)
    (hrec0 : ∀ q, rec 0 q = Gate.I)
    (hrecS : ∀ n q, rec (n+1) q = Gate.seq (cell q) (rec n (q+2)))
    (hcell : ∀ q f, Gate.applyNat (cell q) f = step q f) :
    ∀ (n q : Nat) (f : Nat → Bool),
      (List.range n).foldl (fun acc k => step (q + 2*k) acc) f = Gate.applyNat (rec n q) f := by
  intro n
  induction n with
  | zero => intro q f; rw [hrec0]; rfl
  | succ k ih =>
      intro q f
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, hrecS]
      have hb : (fun (acc : Nat → Bool) (j : Nat) => step (q + 2 * (j+1)) acc)
              = (fun (acc : Nat → Bool) (j : Nat) => step ((q+2) + 2*j) acc) := by
        funext acc j
        have : q + 2 * (j+1) = (q+2) + 2*j := by omega
        rw [this]
      show (List.range k).foldl (fun acc j => step (q + 2 * (Nat.succ j)) acc) (step (q + 2*0) f)
             = Gate.applyNat (rec k (q+2)) (Gate.applyNat (cell q) f)
      rw [hcell]
      simp only [Nat.succ_eq_add_one]
      rw [hb, ih (q+2)]
      norm_num

/-! ## Applying the loop rule: the Cuccaro MAJ / UMA chains -/

/-- The AST `majChain` gadget at concrete parameters (what the library expands to). -/
def cMajChain (n q : Nat) : Circ :=
  .forRange "k" (.lit 0) (.lit n)
    (let s : GExpr := .add (.lit q) (.mul (.lit 2) (.var "k"))
     .seq (.CX (.add s (.lit 2)) (.add s (.lit 1)))
       (.seq (.CX (.add s (.lit 2)) s) (.CCX s (.add s (.lit 1)) (.add s (.lit 2)))))

/-- The AST `umaChainRev` gadget at concrete parameters. -/
def cUmaChainRev (n q : Nat) : Circ :=
  .forRange "k" (.lit 0) (.lit n)
    (let s : GExpr := .add (.lit q) (.mul (.lit 2) (.sub (.sub (.lit n) (.lit 1)) (.var "k")))
     .seq (.CCX s (.add s (.lit 1)) (.add s (.lit 2)))
       (.seq (.CX (.add s (.lit 2)) s) (.CX s (.add s (.lit 1)))))

/-- **AST MAJ chain ≡ repo `cuccaro_maj_chain`** on every basis state. -/
theorem majChain_represents (n q : Nat) :
    Represents [] (cMajChain n q) (cuccaro_maj_chain n q) := by
  intro f
  show (List.range (n - 0)).foldl
        (fun acc k => Circ.applyNat [("k", 0 + k)] _ acc) f = _
  have h := foldl_range_stride2
    (step := fun s g => Gate.applyNat (cuccaro_MAJ s (s+1) (s+2)) g)
    (cell := fun s => cuccaro_MAJ s (s+1) (s+2))
    (rec := cuccaro_maj_chain)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) n q f
  simpa using h


/-! ## Remaining obligations (the path to full transfer)

The bridge above is the reusable core. What remains, in dependency order, with the exact shape of
each step:

1. `umaChainRev_represents` / `majChainInv_represents` — a DESCENDING loop rule. The repo recurses
   tail-first there (`uma_chain_reverse (n+1) q = uma_chain_reverse n (q+2) ; UMA q`), so the fold
   splits with `List.range_succ` (`range (n+1) = range n ++ [n]`) + `List.foldl_append` instead of
   `range_succ_eq_map`. The one wrinkle: re-basing the body needs `k < n` (natural subtraction makes
   the pointwise rewrite false at `k ≥ n`), so it needs a membership-aware fold congruence
   (or the `(range n).map (n-1-·) = (range n).reverse` route) rather than a bare `funext`.
2. `adder_represents` = `represents_seq majChain_represents umaChainRev_represents`
   ≡ `cuccaro_n_bit_adder_full n q`  (immediate once 1 lands).
3. `prepConst` / `prepMasked` — the `ite (GPred.testBit c b)` ↔ `cond (c.testBit b)` correspondence;
   the loop here is a plain ascending fold with stride 2 over the SAME base, so it needs a
   stride-2/no-rebase variant of `foldl_range_stride2` (simpler than the above).
4. `addConst`, `condAdd`, `condSub`, `compareConst`, `ctrlCompare`, `cAddModN` — all pure `seq`
   composition of 1–3 via `represents_seq` (plus `ite (isZero c)` ↔ the repo's `if c = 0`).
5. `modMulConst` — ascending fold, but the repo's `modmult_prefix_gate` recurses TAIL-first
   (left-assoc, `I` first), so this needs the left-assoc analogue of the loop rule.
6. `swapAccMult`, `revRegSwap`, `encodeAdapter`, `modMulInPlace`, `modMulMCP` — composition again.
7. `modMulMCP_represents … (modmult_MCP_gate bits N a ainv)` is then the theorem that lets the
   existing `modmult_correct` / `ModMulImpl` / `Shor_correct_parametric_modmult` chain apply to the
   AST program unchanged: with `Gate.applyNat` agreement plus the repo's existing
   `Gate.applyNat → uc_eval` basis-state adapter (`FormalRV/Arithmetic/Correctness.lean`), the AST
   family satisfies `MultiplyCircuitProperty`, hence `ModMulImpl`, hence the κ/(log₂N)⁴ bound.

Note the `ctrl` constructor never appears inside the arithmetic gadgets (the repo's `controlled_powers`
applies control at the `BaseUCom` level, above `Gate`), so no `ctrl` rule is needed for this transfer.
-/



/-! ## General accumulate-loop rule (each accumulate gadget is then a 3-line application). -/

/-- `toGate` of a `forRange` equals ANY repo recursion of the accumulate shape
    `rec 0 = I`, `rec (k+1) = seq (rec k) (cell k)`. -/
theorem toGate_forRange (env) (v : String) (body : Circ) (rec cell : Nat → Gate)
    (h0 : rec 0 = Gate.I)
    (hS : ∀ k, rec (k+1) = Gate.seq (rec k) (cell k))
    (hcell : ∀ k, Circ.toGate ((v, 0 + k) :: env) body = cell k) :
    ∀ n, Circ.toGate env (.forRange v (.lit 0) (.lit n) body) = rec n := by
  intro n
  induction n with
  | zero => exact h0.symm
  | succ k ih =>
      show (List.range (k+1)).foldl _ Gate.I = _
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, GExpr.eval]
      rw [hS k, hcell k]
      exact congrArg (fun g => Gate.seq g (cell k)) ih


/-- **Head-first loop rule**: `toGate` of a `forRangeH` equals any repo recursion of the shape
    `rec 0 q = I`, `rec (n+1) q = seq (cell q) (rec n (q+2))` (the stride-2 chain idiom). -/
theorem toGate_forRangeH (env) (v : String) (bodyOf : Nat → Circ)
    (rec : Nat → Nat → Gate) (cell : Nat → Gate)
    (h0 : ∀ q, rec 0 q = Gate.I)
    (hS : ∀ n q, rec (n+1) q = Gate.seq (cell q) (rec n (q+2)))
    (hbody : ∀ q k, Circ.toGate ((v, 0 + k) :: env) (bodyOf q) = cell (q + 2*k)) :
    ∀ n q, Circ.toGate env (.forRangeH v (.lit 0) (.lit n) (bodyOf q)) = rec n q := by
  intro n
  induction n with
  | zero => intro q; exact (h0 q).symm
  | succ k ih =>
      intro q
      show (List.range (k+1)).foldr _ Gate.I = _
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, hS]
      simp only [GExpr.eval, Nat.succ_eq_add_one]
      have e1 : (fun (j : Nat) (acc : Gate) =>
                   Gate.seq (Circ.toGate ((v, 0 + (j+1)) :: env) (bodyOf q)) acc)
              = (fun (j : Nat) (acc : Gate) => Gate.seq (cell ((q+2) + 2*j)) acc) := by
        funext j acc
        rw [hbody]
        have : q + 2*(j+1) = (q+2) + 2*j := by omega
        rw [this]
      have e2 : (fun (j : Nat) (acc : Gate) =>
                   Gate.seq (Circ.toGate ((v, 0 + j) :: env) (bodyOf (q+2))) acc)
              = (fun (j : Nat) (acc : Gate) => Gate.seq (cell ((q+2) + 2*j)) acc) := by
        funext j acc; rw [hbody]
      have ih2 := ih (q+2)
      show Gate.seq (Circ.toGate ((v, 0 + 0) :: env) (bodyOf q)) _ = _
      rw [hbody q 0, e1]
      show Gate.seq (cell (q + 2*0)) _ = Gate.seq (cell q) (rec k (q+2))
      rw [show q + 2*0 = q from by omega]
      congr 1
      show (List.range k).foldr (fun j acc => Gate.seq (cell ((q+2) + 2*j)) acc) Gate.I = rec k (q+2)
      rw [← e2]
      exact ih2

/-! ## SYNTACTIC equivalence: the AST translates to the repo's exact `Gate` term.

`Circ.toGate` builds the accumulate shape `((I ; cell₀) ; cell₁) ; …`, which is precisely how the
repo's loop gadgets recurse (`aux 0 = I`, `aux (k+1) = seq (aux k) (cell k)`). For those gadgets the
AST and the repo term are therefore EQUAL AS TERMS, not merely equal in action. -/

/-- AST `prepConst` at concrete parameters (what the gadget library expands to). -/
def cPrepConst (bits q c : Nat) : Circ :=
  .forRange "b" (.lit 0) (.lit bits)
    (.ite (GPred.testBit (.lit c) (.var "b"))
      (.X (.add (.add (.lit q) (.mul (.lit 2) (.var "b"))) (.lit 2))) .skip)

/-- **Syntactic equality**: `toGate (AST prepConst) = cuccaro_prepareConstRead`, as `Gate` TERMS.
    Now a 3-line application of the general accumulate-loop rule. -/
theorem prepConst_toGate (bits q c : Nat) :
    Circ.toGate [] (cPrepConst bits q c) = cuccaro_prepareConstRead bits q c :=
  toGate_forRange [] "b" _ (cuccaro_prepareConstRead · q c)
    (fun k => cond (c.testBit k) (Gate.X (q + 2 * k + 2)) Gate.I)
    rfl (fun _ => rfl)
    (by intro k; simp only [Circ.toGate, GPred.eval, GExpr.eval, Nat.zero_add]
        cases h : c.testBit k <;> simp [h])
    bits



/-- AST `prepMasked` at concrete parameters. -/
def cPrepMasked (bits q c flag : Nat) : Circ :=
  .forRange "b" (.lit 0) (.lit bits)
    (.ite (GPred.testBit (.lit c) (.var "b"))
      (.CX (.lit flag) (.add (.add (.lit q) (.mul (.lit 2) (.var "b"))) (.lit 2))) .skip)

/-- **Syntactic equality** for the masked constant read (second application of the same rule). -/
theorem prepMasked_toGate (bits q c flag : Nat) :
    Circ.toGate [] (cPrepMasked bits q c flag) = sqir_prepareMaskedConstRead bits q c flag :=
  toGate_forRange [] "b" _ (sqir_prepareMaskedConstRead · q c flag)
    (fun k => cond (c.testBit k) (Gate.CX flag (q + 2 * k + 2)) Gate.I)
    rfl (fun _ => rfl)
    (by intro k; simp only [Circ.toGate, GPred.eval, GExpr.eval, Nat.zero_add]
        cases h : c.testBit k <;> simp [h])
    bits


/-- AST `majChain` body at base `q` (head-first loop). -/
def cMajBody (q : Nat) : Circ :=
  let s : GExpr := .add (.lit q) (.mul (.lit 2) (.var "k"))
  .seq (.CX (.add s (.lit 2)) (.add s (.lit 1)))
    (.seq (.CX (.add s (.lit 2)) s) (.CCX s (.add s (.lit 1)) (.add s (.lit 2))))

/-- **Syntactic equality** for the MAJ chain — the gadget that needs the head-first shape. -/
theorem majChain_toGate (n q : Nat) :
    Circ.toGate [] (.forRangeH "k" (.lit 0) (.lit n) (cMajBody q)) = cuccaro_maj_chain n q :=
  toGate_forRangeH [] "k" cMajBody cuccaro_maj_chain
    (fun s => cuccaro_MAJ s (s+1) (s+2))
    (fun _ => rfl) (fun _ _ => rfl)
    (by intro q k; simp [cMajBody, Circ.toGate, GExpr.eval, cuccaro_MAJ]) n q

end FormalRV.Shor.Program.Equiv
#print axioms FormalRV.Shor.Program.Equiv.majChain_toGate
#print axioms FormalRV.Shor.Program.Equiv.prepMasked_toGate
#print axioms FormalRV.Shor.Program.Equiv.prepConst_toGate
#print axioms FormalRV.Shor.Program.Equiv.majChain_represents
#print axioms FormalRV.Shor.Program.Equiv.foldl_range_stride2

