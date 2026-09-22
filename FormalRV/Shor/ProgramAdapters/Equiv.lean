/-
  FormalRV.Shor.ProgramAdapters.Equiv — the AST ≡ repo-gate bridge.

  Goal: show the AST gadgets act on basis states exactly like the repo's proven `Gate` objects, so
  the existing correctness proofs (`modmult_correct`, `ModMulImpl`,
  `Shor_correct_parametric_modmult`, …) transfer to the AST program with no re-proving.

  Two notions appear here.

  * SYNTACTIC (the goal, and what is now proved up to the capstone `modMulMCP_toGate`):
    `Circ.toGate env c = g` — the AST translates to the repo's `Gate` object as a TERM. Nothing has
    to be re-proved and no semantic bridge is needed: every existing theorem about the repo object
    is literally a theorem about the AST program.

    This works because the language has THREE loop constructors covering the three association
    shapes the repo actually uses: `forRange` (left-assoc accumulate, `I` first — `modmult_prefix_gate`,
    `cuccaro_prepareConstRead`, `modmult_swap_acc_mult_aux`, `reverse_register_swap_aux`),
    `forRangeH` (head-first, `I` last — `cuccaro_maj_chain`), and `forRangeDown` (descending
    accumulate — `cuccaro_uma_chain_reverse`, `cuccaro_maj_chain_inv`).

  * SEMANTIC (`Represents env c g := ∀ f, c.applyNat env f = Gate.applyNat g f`): the weaker
    fallback, insensitive to `Gate.seq` association. Kept for the one gadget whose library form uses
    the other association (`majChain`; see the Status note at the end of the file).
-/
import FormalRV.Shor.Program.Gadgets
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.Cuccaro.CuccaroAddConst
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRStyle
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions
import FormalRV.Arithmetic.ModMult.ModMultDef

namespace FormalRV.Shor.ProgramAdapters.Equiv


-- These modules previously LIVED in `FormalRV.Shor.Program`, so the frozen layer's names
-- (`shorProgram`, `shorGadgets`, `revIdx`, …) resolved by namespace.  They are adapters and
-- now live in `ProgramAdapters`; the frozen names must therefore be opened explicitly.
open FormalRV.Shor.Program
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


/-! ## From here on: SYNTACTIC equality, bottom-up to `modmult_MCP_gate`.

The rest of this file replaces the semantic route above with term-level equalities
(`Circ.toGate env c = g`), in the dependency order
loop rules → chains → adder → constant reads → add-constant family → comparators → `cAddModN` →
`modMulConst` → `modMulInPlace` → `encodeAdapter` → `modMulMCP`.

The `ctrl` constructor never appears inside the arithmetic gadgets (the repo's `controlled_powers`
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
      simp only [List.foldl_cons, List.foldl_nil, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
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
      simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.succ_eq_add_one]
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
    (by intro k; simp only [Circ.toGate, GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.zero_add]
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
    (by intro k; simp only [Circ.toGate, GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.zero_add]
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
    (by intro q k; simp [cMajBody, Circ.toGate, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, cuccaro_MAJ]) n q

/-! ## Structural `toGate` equations (used as rewrite rules below). -/

theorem toGate_skip (env) : Circ.toGate env .skip = Gate.I := rfl

theorem toGate_X (env) (q : GExpr) : Circ.toGate env (.X q) = Gate.X (q.eval env) := rfl

theorem toGate_CX (env) (a b : GExpr) :
    Circ.toGate env (.CX a b) = Gate.CX (a.eval env) (b.eval env) := rfl

theorem toGate_CCX (env) (a b c : GExpr) :
    Circ.toGate env (.CCX a b c) = Gate.CCX (a.eval env) (b.eval env) (c.eval env) := rfl

theorem toGate_seq (env) (a b : Circ) :
    Circ.toGate env (a ⨾ b) = Gate.seq (Circ.toGate env a) (Circ.toGate env b) := rfl

theorem toGate_ite (env) (p : GPred) (a b : Circ) :
    Circ.toGate env (.ite p a b)
      = if p.eval env then Circ.toGate env a else Circ.toGate env b := rfl

theorem toGate_embed (env) (o : GExpr) (b : Circ) :
    Circ.toGate env (.embed o b) = gateShift (o.eval env) (Circ.toGate env b) := rfl

/-! ## Variable occurrence: when extending the environment cannot change a value.

The gadget bodies bind `k`, `b`, `s`, `r`, `w`; a gadget ARGUMENT that does not mention the binder
evaluates the same inside and outside the loop. `noVar` is the syntactic check, and
`eval_cons_of_noVar` is the (only) semantic fact needed about it. -/

/-- `e` does not mention the variable `v`. -/
def noVar (v : String) : GExpr → Bool
  | .var s   => s != v
  | .lit _   => true
  | .add a b => noVar v a && noVar v b
  | .sub a b => noVar v a && noVar v b
  | .mul a b => noVar v a && noVar v b
  | .div a b => noVar v a && noVar v b
  | .pow a b => noVar v a && noVar v b
  | .mod a b => noVar v a && noVar v b
  | .idx _ i => noVar v i
  | .tableMax _ i => noVar v i
  | .ifLt x y a b => noVar v x && noVar v y && noVar v a && noVar v b
  -- ★ a record band reads all three of its index expressions (`GExpr.recBand`, §7).
  | .recBand lo hi st => noVar v lo && noVar v hi && noVar v st

/-- Binding a variable that `e` does not mention leaves `e`'s value unchanged. -/
theorem eval_cons_of_noVar {v : String} {e : GExpr} (h : noVar v e = true)
    (k : Nat) (env : List (String × Nat)) :
    e.eval ((v, k) :: env) = e.eval env := by
  induction e with
  | var s =>
      have h1 : ¬ (v = s) := by
        simp only [noVar, bne_iff_ne, ne_eq] at h
        exact fun hh => h hh.symm
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, h1]
  | lit n => rfl
  | add a b iha ihb =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha h.1, ihb h.2]
  | sub a b iha ihb =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha h.1, ihb h.2]
  | mul a b iha ihb =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha h.1, ihb h.2]
  | div a b iha ihb =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha h.1, ihb h.2]
  | pow a b iha ihb =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha h.1, ihb h.2]
  | mod a b iha ihb =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha h.1, ihb h.2]
  | ifLt p q a b ihp ihq iha ihb =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihp h.1.1.1, ihq h.1.1.2, iha h.1.2, ihb h.2]
  | idx n i ih =>
      simp only [noVar] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih h]
  | tableMax n i ih =>
      simp only [noVar] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih h]
  | recBand lo hi st ihlo ihhi ihst =>
      simp only [noVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihlo h.1.1, ihhi h.1.2, ihst h.2]

/-! ## Step 1 — the DESCENDING loop rule (`forRangeDown`).

`toGate` of a `forRangeDown` folds LEFT over `(range n).reverse`, i.e. it builds
`((I ; cell_{n-1}) ; cell_{n-2}) ; … ; cell_0` — exactly the repo's descending chain recursion
`rec (n+1) q = seq (rec n (q+2)) (cell q)` (`cuccaro_uma_chain_reverse`, `cuccaro_maj_chain_inv`). -/

/-- Fold core of the descending rule (stated over `foldr` after `List.foldl_reverse`). -/
theorem foldr_range_stride2_desc (cell : Nat → Gate) (rec : Nat → Nat → Gate)
    (h0 : ∀ q, rec 0 q = Gate.I)
    (hS : ∀ n q, rec (n+1) q = Gate.seq (rec n (q+2)) (cell q)) :
    ∀ n q, (List.range n).foldr (fun k acc => Gate.seq acc (cell (q + 2*k))) Gate.I = rec n q := by
  intro n
  induction n with
  | zero => intro q; rw [h0]; rfl
  | succ m ih =>
      intro q
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, hS]
      simp only [Nat.succ_eq_add_one]
      have e1 : (fun (j : Nat) (acc : Gate) => Gate.seq acc (cell (q + 2 * (j+1))))
              = (fun (j : Nat) (acc : Gate) => Gate.seq acc (cell ((q+2) + 2*j))) := by
        funext j acc
        have hq : q + 2 * (j+1) = (q+2) + 2*j := by omega
        rw [hq]
      show Gate.seq ((List.range m).foldr
              (fun (j : Nat) (acc : Gate) => Gate.seq acc (cell (q + 2 * (j+1)))) Gate.I)
             (cell (q + 2*0)) = Gate.seq (rec m (q+2)) (cell q)
      rw [e1, ih (q+2)]
      norm_num

/-- **Descending loop rule**: `toGate` of a `forRangeDown` equals any repo recursion of the shape
    `rec 0 q = I`, `rec (n+1) q = seq (rec n (q+2)) (cell q)`. Note the `forRangeDown` binder is
    `(v, k)` (no `lo +`), and the body is `hi`-INDEPENDENT — no `n-1-k` arithmetic anywhere. -/
theorem toGate_forRangeDown (env) (v : String) (body : Circ)
    (rec : Nat → Nat → Gate) (cell : Nat → Gate) (q : Nat)
    (h0 : ∀ q, rec 0 q = Gate.I)
    (hS : ∀ n q, rec (n+1) q = Gate.seq (rec n (q+2)) (cell q))
    (hbody : ∀ k, Circ.toGate ((v, k) :: env) body = cell (q + 2*k)) :
    ∀ n, Circ.toGate env (.forRangeDown v (.lit n) body) = rec n q := by
  intro n
  show ((List.range n).reverse).foldl
        (fun acc k => Gate.seq acc (Circ.toGate ((v, k) :: env) body)) Gate.I = rec n q
  have hf : (fun (acc : Gate) (k : Nat) => Gate.seq acc (Circ.toGate ((v, k) :: env) body))
          = (fun (acc : Gate) (k : Nat) => Gate.seq acc (cell (q + 2*k))) := by
    funext acc k; rw [hbody]
  rw [hf, List.foldl_reverse]
  exact foldr_range_stride2_desc cell rec h0 hS n q

/-! ## Step 2 — the three Cuccaro ripple chains, syntactically.

Each body is the gadget-library body of `majChain` / `majChainInv` / `umaChainRev` with the gadget
call inlined and the parameter `q` substituted; the loop var `k` stays symbolic. -/

/-- AST `umaChainRev` body at base `q` (`UMA s (s+1) (s+2)` with `s = q + 2·k`). -/
def cUmaBody (q : Nat) : Circ :=
  let s : GExpr := .add (.lit q) (.mul (.lit 2) (.var "k"))
  .seq (.CCX s (.add s (.lit 1)) (.add s (.lit 2)))
    (.seq (.CX (.add s (.lit 2)) s) (.CX s (.add s (.lit 1))))

/-- AST `majChainInv` body at base `q` (`MAJinv s (s+1) (s+2)` with `s = q + 2·k`). -/
def cMajInvBody (q : Nat) : Circ :=
  let s : GExpr := .add (.lit q) (.mul (.lit 2) (.var "k"))
  .seq (.CCX s (.add s (.lit 1)) (.add s (.lit 2)))
    (.seq (.CX (.add s (.lit 2)) s) (.CX (.add s (.lit 2)) (.add s (.lit 1))))

/-- **Syntactic equality** for the MAJ chain, at an arbitrary environment
    (`majChain_toGate` is the `env = []` case). -/
theorem majChain_toGate_env (env) (n q : Nat) :
    Circ.toGate env (.forRangeH "k" (.lit 0) (.lit n) (cMajBody q)) = cuccaro_maj_chain n q :=
  toGate_forRangeH env "k" cMajBody cuccaro_maj_chain
    (fun s => cuccaro_MAJ s (s+1) (s+2))
    (fun _ => rfl) (fun _ _ => rfl)
    (by intro q k; simp [cMajBody, Circ.toGate, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, cuccaro_MAJ]) n q

/-- **Syntactic equality**: AST `umaChainRev` ≡ repo `cuccaro_uma_chain_reverse` (descending rule). -/
theorem umaChainRev_toGate (env) (n q : Nat) :
    Circ.toGate env (.forRangeDown "k" (.lit n) (cUmaBody q)) = cuccaro_uma_chain_reverse n q :=
  toGate_forRangeDown env "k" (cUmaBody q) cuccaro_uma_chain_reverse
    (fun s => cuccaro_UMA s (s+1) (s+2)) q
    (fun _ => rfl) (fun _ _ => rfl)
    (by intro k; simp [cUmaBody, Circ.toGate, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, cuccaro_UMA]) n

/-- **Syntactic equality**: AST `majChainInv` ≡ repo `cuccaro_maj_chain_inv` (descending rule). -/
theorem majChainInv_toGate (env) (n q : Nat) :
    Circ.toGate env (.forRangeDown "k" (.lit n) (cMajInvBody q)) = cuccaro_maj_chain_inv n q :=
  toGate_forRangeDown env "k" (cMajInvBody q) cuccaro_maj_chain_inv
    (fun s => cuccaro_MAJ_inv s (s+1) (s+2)) q
    (fun _ => rfl) (fun _ _ => rfl)
    (by intro k; simp [cMajInvBody, Circ.toGate, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, cuccaro_MAJ_inv]) n

/-! ## Step 3 — THE adder. -/

/-- AST `adder` at concrete parameters: `majChain ; umaChainRev`. -/
def cAdder (n q : Nat) : Circ :=
  .forRangeH "k" (.lit 0) (.lit n) (cMajBody q) ⨾ .forRangeDown "k" (.lit n) (cUmaBody q)

/-- **Syntactic equality**: AST `adder` ≡ repo `cuccaro_n_bit_adder_full`. -/
theorem adder_toGate (env) (n q : Nat) :
    Circ.toGate env (cAdder n q) = cuccaro_n_bit_adder_full n q := by
  rw [cAdder, toGate_seq, majChain_toGate_env, umaChainRev_toGate]
  rfl

/-! ## Step 4 — the constant reads, with a SYMBOLIC constant.

Above `cAddModN` the constant is `(a·2^w) mod N`, i.e. it mentions the enclosing loop variable `w`,
so `prepConst` / `prepMasked` must be stated for a `GExpr` constant, not a `Nat`. The only side
condition is that the constant does not mention this gadget's own binder `b`. -/

/-- AST `prepConst` with a symbolic constant. (`cPrepConst bits q c = cPrepConstG bits q (.lit c)`
    definitionally.) -/
def cPrepConstG (bits q : Nat) (cE : GExpr) : Circ :=
  .forRange "b" (.lit 0) (.lit bits)
    (.ite (GPred.testBit cE (.var "b"))
      (.X (.add (.add (.lit q) (.mul (.lit 2) (.var "b"))) (.lit 2))) .skip)

/-- AST `prepMasked` with a symbolic constant and a symbolic mask qubit. -/
def cPrepMaskedG (bits q : Nat) (cE flagE : GExpr) : Circ :=
  .forRange "b" (.lit 0) (.lit bits)
    (.ite (GPred.testBit cE (.var "b"))
      (.CX flagE (.add (.add (.lit q) (.mul (.lit 2) (.var "b"))) (.lit 2))) .skip)

theorem cPrepConst_eq_G (bits q c : Nat) : cPrepConst bits q c = cPrepConstG bits q (.lit c) := rfl

theorem cPrepMasked_eq_G (bits q c flag : Nat) :
    cPrepMasked bits q c flag = cPrepMaskedG bits q (.lit c) (.lit flag) := rfl

/-- **Syntactic equality** for the symbolic-constant read. -/
theorem prepConstG_toGate (env) (bits q : Nat) (cE : GExpr) (hc : noVar "b" cE = true) :
    Circ.toGate env (cPrepConstG bits q cE) = cuccaro_prepareConstRead bits q (cE.eval env) :=
  toGate_forRange env "b" _ (cuccaro_prepareConstRead · q (cE.eval env))
    (fun k => cond ((cE.eval env).testBit k) (Gate.X (q + 2 * k + 2)) Gate.I)
    rfl (fun _ => rfl)
    (by
      intro k
      have hcv : cE.eval (("b", 0 + k) :: env) = cE.eval env := eval_cons_of_noVar hc (0 + k) env
      have hb : (GExpr.var "b").eval (("b", 0 + k) :: env) = k := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      have hp : (GPred.testBit cE (GExpr.var "b")).eval (("b", 0 + k) :: env)
              = (cE.eval env).testBit k := by
        show (cE.eval (("b", 0 + k) :: env)).testBit ((GExpr.var "b").eval (("b", 0 + k) :: env)) = _
        rw [hcv, hb]
      have hx : (GExpr.add (GExpr.add (GExpr.lit q) (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
                  (GExpr.lit 2)).eval (("b", 0 + k) :: env) = q + 2 * k + 2 := by
        show q + 2 * ((GExpr.var "b").eval (("b", 0 + k) :: env)) + 2 = _
        rw [hb]
      rw [toGate_ite, hp, toGate_X, hx, toGate_skip]
      cases h : (cE.eval env).testBit k <;> simp [h])
    bits

/-- **Syntactic equality** for the symbolic-constant masked read. -/
theorem prepMaskedG_toGate (env) (bits q : Nat) (cE flagE : GExpr)
    (hc : noVar "b" cE = true) (hf : noVar "b" flagE = true) :
    Circ.toGate env (cPrepMaskedG bits q cE flagE)
      = sqir_prepareMaskedConstRead bits q (cE.eval env) (flagE.eval env) :=
  toGate_forRange env "b" _ (sqir_prepareMaskedConstRead · q (cE.eval env) (flagE.eval env))
    (fun k => cond ((cE.eval env).testBit k)
                (Gate.CX (flagE.eval env) (q + 2 * k + 2)) Gate.I)
    rfl (fun _ => rfl)
    (by
      intro k
      have hcv : cE.eval (("b", 0 + k) :: env) = cE.eval env := eval_cons_of_noVar hc (0 + k) env
      have hfv : flagE.eval (("b", 0 + k) :: env) = flagE.eval env :=
        eval_cons_of_noVar hf (0 + k) env
      have hb : (GExpr.var "b").eval (("b", 0 + k) :: env) = k := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      have hp : (GPred.testBit cE (GExpr.var "b")).eval (("b", 0 + k) :: env)
              = (cE.eval env).testBit k := by
        show (cE.eval (("b", 0 + k) :: env)).testBit ((GExpr.var "b").eval (("b", 0 + k) :: env)) = _
        rw [hcv, hb]
      have hx : (GExpr.add (GExpr.add (GExpr.lit q) (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
                  (GExpr.lit 2)).eval (("b", 0 + k) :: env) = q + 2 * k + 2 := by
        show q + 2 * ((GExpr.var "b").eval (("b", 0 + k) :: env)) + 2 = _
        rw [hb]
      rw [toGate_ite, hp, toGate_CX, hx, hfv, toGate_skip]
      cases h : (cE.eval env).testBit k <;> simp [h])
    bits

/-! ## Step 5 — the swap family. -/

/-- `mult_control_idx bits j = 2 + (2·bits + 1) + j`, as the AST builds it. -/
def gCtrlIdx (bits j : GExpr) : GExpr :=
  .add (.add (.lit 2) (.add (.mul (.lit 2) bits) (.lit 1))) j

/-- `modmult_target_idx i = 2 + 2·i + 1`, as the AST builds it. -/
def gTargIdx (i : GExpr) : GExpr := .add (.add (.lit 2) (.mul (.lit 2) i)) (.lit 1)

/-- AST `qubitSwap`: SWAP as three CNOTs. -/
def cQubitSwap (a b : GExpr) : Circ := .CX a b ⨾ .CX b a ⨾ .CX a b

/-- **Syntactic equality**: AST `qubitSwap` ≡ repo `qubit_swap` (definitional). -/
theorem qubitSwap_toGate (env) (a b : GExpr) :
    Circ.toGate env (cQubitSwap a b) = qubit_swap (a.eval env) (b.eval env) := rfl

/-- AST `swapAccMult`. -/
def cSwapAccMult (bits : Nat) : Circ :=
  .forRange "s" (.lit 0) (.lit bits)
    (cQubitSwap (gTargIdx (.var "s")) (gCtrlIdx (.lit bits) (.var "s")))

/-- **Syntactic equality**: AST `swapAccMult` ≡ repo `modmult_swap_acc_mult`. -/
theorem swapAccMult_toGate (env) (bits : Nat) :
    Circ.toGate env (cSwapAccMult bits) = modmult_swap_acc_mult bits :=
  toGate_forRange env "s" _ (modmult_swap_acc_mult_aux bits)
    (fun k => qubit_swap (modmult_target_idx k) (mult_control_idx bits k))
    rfl (fun _ => rfl)
    (by
      intro k
      have hs : (GExpr.var "s").eval (("s", 0 + k) :: env) = k := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      have h1 : (gTargIdx (GExpr.var "s")).eval (("s", 0 + k) :: env) = modmult_target_idx k := by
        show 2 + 2 * ((GExpr.var "s").eval (("s", 0 + k) :: env)) + 1 = _
        rw [hs]; rfl
      have h2 : (gCtrlIdx (GExpr.lit bits) (GExpr.var "s")).eval (("s", 0 + k) :: env)
              = mult_control_idx bits k := by
        show 2 + (2 * bits + 1) + ((GExpr.var "s").eval (("s", 0 + k) :: env)) = _
        rw [hs]; rfl
      rw [qubitSwap_toGate, h1, h2])
    bits

/-- AST `revRegSwap`: the reverse-pairing register swap. -/
def cRevRegSwapG (n : Nat) (oAE oBE : GExpr) : Circ :=
  .forRange "r" (.lit 0) (.lit n)
    (cQubitSwap (.add oAE (.var "r")) (.add oBE (.sub (.sub (.lit n) (.lit 1)) (.var "r"))))

/-- **Syntactic equality**: AST `revRegSwap` ≡ repo `reverse_register_swap`. -/
theorem revRegSwapG_toGate (env) (n : Nat) (oAE oBE : GExpr)
    (hA : noVar "r" oAE = true) (hB : noVar "r" oBE = true) :
    Circ.toGate env (cRevRegSwapG n oAE oBE)
      = reverse_register_swap n (oAE.eval env) (oBE.eval env) :=
  toGate_forRange env "r" _ (reverse_register_swap_aux n (oAE.eval env) (oBE.eval env))
    (fun k => qubit_swap (oAE.eval env + k) (oBE.eval env + (n - 1 - k)))
    rfl (fun _ => rfl)
    (by
      intro k
      have hA' : oAE.eval (("r", 0 + k) :: env) = oAE.eval env := eval_cons_of_noVar hA (0 + k) env
      have hB' : oBE.eval (("r", 0 + k) :: env) = oBE.eval env := eval_cons_of_noVar hB (0 + k) env
      have hr : (GExpr.var "r").eval (("r", 0 + k) :: env) = k := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      have h1 : (GExpr.add oAE (GExpr.var "r")).eval (("r", 0 + k) :: env)
              = oAE.eval env + k := by
        show oAE.eval (("r", 0 + k) :: env) + (GExpr.var "r").eval (("r", 0 + k) :: env) = _
        rw [hA', hr]
      have h2 : (GExpr.add oBE (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1))
                  (GExpr.var "r"))).eval (("r", 0 + k) :: env)
              = oBE.eval env + (n - 1 - k) := by
        show oBE.eval (("r", 0 + k) :: env)
               + (n - 1 - (GExpr.var "r").eval (("r", 0 + k) :: env)) = _
        rw [hB', hr]
      rw [qubitSwap_toGate, h1, h2])
    n

/-- AST `encodeAdapter`. -/
def cEncodeAdapter (bits : Nat) : Circ :=
  cRevRegSwapG bits (.lit 0) (.add (.lit bits) (gCtrlIdx (.lit bits) (.lit 0)))

/-- **Syntactic equality**: AST `encodeAdapter` ≡ repo `encode_to_mult_adapter`. -/
theorem encodeAdapter_toGate (env) (bits : Nat) :
    Circ.toGate env (cEncodeAdapter bits) = encode_to_mult_adapter bits := by
  rw [cEncodeAdapter, revRegSwapG_toGate env bits _ _ (by rfl) (by rfl)]
  rfl

/-! ## Step 6 — the add-constant family and the comparators. -/

/-- `2^bits - e`, as the AST builds it. -/
def gComplement (bits : Nat) (e : GExpr) : GExpr := .sub (.pow (.lit 2) (.lit bits)) e

theorem noVar_gComplement (v : String) (bits : Nat) (e : GExpr) (h : noVar v e = true) :
    noVar v (gComplement bits e) = true := by simp [gComplement, noVar, h]

/-- AST `addConst`. -/
def cAddConstG (bits q : Nat) (cE : GExpr) : Circ :=
  cPrepConstG bits q cE ⨾ cAdder bits q ⨾ cPrepConstG bits q cE

/-- **Syntactic equality**: AST `addConst` ≡ repo `cuccaro_addConstGate`. -/
theorem addConstG_toGate (env) (bits q : Nat) (cE : GExpr) (hc : noVar "b" cE = true) :
    Circ.toGate env (cAddConstG bits q cE) = cuccaro_addConstGate bits q (cE.eval env) := by
  rw [cAddConstG, toGate_seq, toGate_seq, prepConstG_toGate env bits q cE hc, adder_toGate]
  rfl

/-- AST `condAdd`. -/
def cCondAddG (bits q : Nat) (cE flagE : GExpr) : Circ :=
  cPrepMaskedG bits q cE flagE ⨾ cAdder bits q ⨾ cPrepMaskedG bits q cE flagE

/-- **Syntactic equality**: AST `condAdd` ≡ repo `sqir_conditionalAddConstGate`. -/
theorem condAddG_toGate (env) (bits q : Nat) (cE flagE : GExpr)
    (hc : noVar "b" cE = true) (hf : noVar "b" flagE = true) :
    Circ.toGate env (cCondAddG bits q cE flagE)
      = sqir_conditionalAddConstGate bits q (cE.eval env) (flagE.eval env) := by
  rw [cCondAddG, toGate_seq, toGate_seq, prepMaskedG_toGate env bits q cE flagE hc hf,
      adder_toGate]
  rfl

/-- AST `condSub`. -/
def cCondSubG (bits q : Nat) (NE flagE : GExpr) : Circ :=
  cCondAddG bits q (gComplement bits NE) flagE

/-- **Syntactic equality**: AST `condSub` ≡ repo `sqir_conditionalSubConstGate`. -/
theorem condSubG_toGate (env) (bits q : Nat) (NE flagE : GExpr)
    (hN : noVar "b" NE = true) (hf : noVar "b" flagE = true) :
    Circ.toGate env (cCondSubG bits q NE flagE)
      = sqir_conditionalSubConstGate bits q (NE.eval env) (flagE.eval env) := by
  rw [cCondSubG, condAddG_toGate env bits q _ flagE (noVar_gComplement _ _ _ hN) hf]
  rfl

/-- AST `compareConst`. -/
def cCompareConstG (bits q : Nat) (NE flagE : GExpr) : Circ :=
  cPrepConstG bits q (gComplement bits NE)
    ⨾ .forRangeH "k" (.lit 0) (.lit bits) (cMajBody q)
    ⨾ .CX (.add (.lit q) (.mul (.lit 2) (.lit bits))) flagE
    ⨾ .forRangeDown "k" (.lit bits) (cMajInvBody q)
    ⨾ cPrepConstG bits q (gComplement bits NE)

/-- **Syntactic equality**: AST `compareConst` ≡ repo `sqir_style_compareConst_candidate`. -/
theorem compareConstG_toGate (env) (bits q : Nat) (NE flagE : GExpr)
    (hN : noVar "b" NE = true) :
    Circ.toGate env (cCompareConstG bits q NE flagE)
      = sqir_style_compareConst_candidate bits q (NE.eval env) (flagE.eval env) := by
  rw [cCompareConstG, toGate_seq, toGate_seq, toGate_seq, toGate_seq,
      prepConstG_toGate env bits q (gComplement bits NE) (noVar_gComplement _ _ _ hN),
      majChain_toGate_env, toGate_CX, majChainInv_toGate]
  rfl

/-- AST `ctrlCompare`. -/
def cCtrlCompareG (bits q : Nat) (cE ctrlE flagE : GExpr) : Circ :=
  cPrepMaskedG bits q (gComplement bits cE) ctrlE
    ⨾ .forRangeH "k" (.lit 0) (.lit bits) (cMajBody q)
    ⨾ .CX (.add (.lit q) (.mul (.lit 2) (.lit bits))) flagE
    ⨾ .forRangeDown "k" (.lit bits) (cMajInvBody q)
    ⨾ cPrepMaskedG bits q (gComplement bits cE) ctrlE

/-- **Syntactic equality**: AST `ctrlCompare` ≡ repo `sqir_controlledCompareConst`. -/
theorem ctrlCompareG_toGate (env) (bits q : Nat) (cE ctrlE flagE : GExpr)
    (hc : noVar "b" cE = true) (hctrl : noVar "b" ctrlE = true) :
    Circ.toGate env (cCtrlCompareG bits q cE ctrlE flagE)
      = sqir_controlledCompareConst bits q (cE.eval env) (ctrlE.eval env) (flagE.eval env) := by
  rw [cCtrlCompareG, toGate_seq, toGate_seq, toGate_seq, toGate_seq,
      prepMaskedG_toGate env bits q (gComplement bits cE) ctrlE
        (noVar_gComplement _ _ _ hc) hctrl,
      majChain_toGate_env, toGate_CX, majChainInv_toGate]
  rfl

/-! ## Step 7 — the controlled modular add-constant (the `c = 0` branch). -/

/-- AST `cAddModN`. -/
def cAddModNG (bits q : Nat) (NE cE ctrlE flagE : GExpr) : Circ :=
  .ite (GPred.isZero cE) .skip
    (cCondAddG bits q cE ctrlE
      ⨾ cCompareConstG bits q NE flagE
      ⨾ cCondSubG bits q NE flagE
      ⨾ cCtrlCompareG bits q cE ctrlE flagE
      ⨾ .CX ctrlE flagE)

/-- **Syntactic equality**: AST `cAddModN` ≡ repo `sqir_style_controlledModAddConst_gate`
    (including the `c = 0 ↦ I` branch). -/
theorem cAddModNG_toGate (env) (bits q : Nat) (NE cE ctrlE flagE : GExpr)
    (hN : noVar "b" NE = true) (hc : noVar "b" cE = true)
    (hctrl : noVar "b" ctrlE = true) (hflag : noVar "b" flagE = true) :
    Circ.toGate env (cAddModNG bits q NE cE ctrlE flagE)
      = sqir_style_controlledModAddConst_gate bits q (NE.eval env) (cE.eval env)
          (ctrlE.eval env) (flagE.eval env) := by
  rw [cAddModNG, toGate_ite]
  by_cases h0 : cE.eval env = 0
  · have hp : (GPred.isZero cE).eval env = true := by simp [GPred.eval, h0]
    rw [hp, sqir_style_controlledModAddConst_gate, if_pos h0]
    simp [toGate_skip]
  · have hp : (GPred.isZero cE).eval env = false := by simp [GPred.eval, h0]
    rw [hp, sqir_style_controlledModAddConst_gate, if_neg h0,
        sqir_style_controlledModAddConst_candidate]
    simp only [Bool.false_eq_true, if_false]
    rw [toGate_seq, toGate_seq, toGate_seq, toGate_seq,
        condAddG_toGate env bits q cE ctrlE hc hctrl,
        compareConstG_toGate env bits q NE flagE hN,
        condSubG_toGate env bits q NE flagE hN hflag,
        ctrlCompareG_toGate env bits q cE ctrlE flagE hc hctrl,
        toGate_CX]

/-! ## Step 8 — the const-multiplier (shift-and-add over the multiplier bits).

This is the first loop whose BODY mentions the loop variable in a gadget ARGUMENT
(`c = (a·2^w) mod N`, `ctrl = mult_control_idx bits w`), which is why every gadget above is stated
for a symbolic constant. -/

/-- AST `modMulConst` with symbolic `N` and `a`. -/
def cModMulConstG (bits : Nat) (NE aE : GExpr) : Circ :=
  .forRange "w" (.lit 0) (.lit bits)
    (cAddModNG bits 2 NE (.mod (.mul aE (.pow (.lit 2) (.var "w"))) NE)
      (gCtrlIdx (.lit bits) (.var "w")) (.lit 1))

/-- **Syntactic equality**: AST `modMulConst` ≡ repo `modmult_const_gate`. -/
theorem modMulConstG_toGate (env) (bits : Nat) (NE aE : GExpr)
    (hNb : noVar "b" NE = true) (hNw : noVar "w" NE = true)
    (hab : noVar "b" aE = true) (haw : noVar "w" aE = true) :
    Circ.toGate env (cModMulConstG bits NE aE)
      = modmult_const_gate bits (NE.eval env) (aE.eval env) :=
  toGate_forRange env "w" _ (modmult_prefix_gate bits (NE.eval env) (aE.eval env))
    (fun k => modmult_step_gate bits (NE.eval env) (aE.eval env) k)
    rfl (fun _ => rfl)
    (by
      intro k
      have hNv : NE.eval (("w", 0 + k) :: env) = NE.eval env := eval_cons_of_noVar hNw (0 + k) env
      have hav : aE.eval (("w", 0 + k) :: env) = aE.eval env := eval_cons_of_noVar haw (0 + k) env
      have hw : (GExpr.var "w").eval (("w", 0 + k) :: env) = k := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      have hcb : noVar "b"
            (GExpr.mod (GExpr.mul aE (GExpr.pow (GExpr.lit 2) (GExpr.var "w"))) NE) = true := by
        simp [noVar, hab, hNb]
      have hctrlb : noVar "b" (gCtrlIdx (GExpr.lit bits) (GExpr.var "w")) = true := by
        simp [noVar, gCtrlIdx]
      rw [cAddModNG_toGate (("w", 0 + k) :: env) bits 2 NE _ _ (GExpr.lit 1)
            hNb hcb hctrlb (by simp [noVar])]
      have h1 : (GExpr.mod (GExpr.mul aE (GExpr.pow (GExpr.lit 2) (GExpr.var "w"))) NE).eval
                  (("w", 0 + k) :: env) = (aE.eval env * 2 ^ k) % NE.eval env := by
        show (aE.eval (("w", 0 + k) :: env)
                * 2 ^ ((GExpr.var "w").eval (("w", 0 + k) :: env)))
              % NE.eval (("w", 0 + k) :: env) = _
        rw [hav, hw, hNv]
      have h2 : (gCtrlIdx (GExpr.lit bits) (GExpr.var "w")).eval (("w", 0 + k) :: env)
              = mult_control_idx bits k := by
        show 2 + (2 * bits + 1) + ((GExpr.var "w").eval (("w", 0 + k) :: env)) = _
        rw [hw]; rfl
      rw [hNv, h1, h2]
      rfl)
    bits

/-- AST `modMulConst` at literal parameters. -/
def cModMulConst (bits N a : Nat) : Circ := cModMulConstG bits (.lit N) (.lit a)

theorem modMulConst_toGate (env) (bits N a : Nat) :
    Circ.toGate env (cModMulConst bits N a) = modmult_const_gate bits N a := by
  rw [cModMulConst, modMulConstG_toGate env bits _ _ (by simp [noVar]) (by simp [noVar])
        (by simp [noVar]) (by simp [noVar])]
  rfl

/-! ## Step 9 — the in-place modular multiplier. -/

/-- AST `modMulInPlace`. -/
def cModMulInPlaceG (bits : Nat) (NE aE ainvE : GExpr) : Circ :=
  cModMulConstG bits NE aE ⨾ cSwapAccMult bits ⨾ cModMulConstG bits NE (.mod (.sub NE ainvE) NE)

/-- **Syntactic equality**: AST `modMulInPlace` ≡ repo `modmult_inplace_candidate`. -/
theorem modMulInPlaceG_toGate (env) (bits : Nat) (NE aE ainvE : GExpr)
    (hNb : noVar "b" NE = true) (hNw : noVar "w" NE = true)
    (hab : noVar "b" aE = true) (haw : noVar "w" aE = true)
    (hib : noVar "b" ainvE = true) (hiw : noVar "w" ainvE = true) :
    Circ.toGate env (cModMulInPlaceG bits NE aE ainvE)
      = modmult_inplace_candidate bits (NE.eval env) (aE.eval env) (ainvE.eval env) := by
  rw [cModMulInPlaceG, toGate_seq, toGate_seq,
      modMulConstG_toGate env bits NE aE hNb hNw hab haw,
      swapAccMult_toGate,
      modMulConstG_toGate env bits NE (.mod (.sub NE ainvE) NE) hNb hNw
        (by simp [noVar, hNb, hib]) (by simp [noVar, hNw, hiw])]
  rfl

/-! ## Step 10 — CAPSTONE: the MCP-layout multiplier.

The AST places the in-place multiplier with `embed bits (…)`, whose `toGate` is `gateShift bits`;
`gateShift` is the frozen language's own copy of the repo's `Gate.shift`, and the two agree. -/

/-- The language's `gateShift` IS the repo's `Gate.shift`. -/
theorem gateShift_eq_shift (off : Nat) (g : Gate) : gateShift off g = Gate.shift off g := by
  induction g with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl
  | seq g h ihg ihh =>
      show Gate.seq (gateShift off g) (gateShift off h)
             = Gate.seq (Gate.shift off g) (Gate.shift off h)
      rw [ihg, ihh]

/-- AST `modMulMCP` at literal parameters — THE modular multiplier program. -/
def cModMulMCP (bits N a ainv : Nat) : Circ :=
  cEncodeAdapter bits
    ⨾ .embed (.lit bits) (cModMulInPlaceG bits (.lit N) (.lit a) (.lit ainv))
    ⨾ cEncodeAdapter bits

/-- **THE CAPSTONE — syntactic equality.** The AST program for the modular multiplier translates to
    the repo's `modmult_MCP_gate` as a `Gate` TERM, so every existing theorem about
    `modmult_MCP_gate` (`modmult_correct`, `MultiplyCircuitProperty`, `ModMulImpl`, the Shor success
    bound) applies to the AST program verbatim, with no re-proving and no semantic bridge. -/
theorem modMulMCP_toGate (bits N a ainv : Nat) :
    Circ.toGate [] (cModMulMCP bits N a ainv) = modmult_MCP_gate bits N a ainv := by
  rw [cModMulMCP, toGate_seq, toGate_seq, encodeAdapter_toGate, toGate_embed,
      modMulInPlaceG_toGate [] bits (.lit N) (.lit a) (.lit ainv)
        (by simp [noVar]) (by simp [noVar]) (by simp [noVar]) (by simp [noVar])
        (by simp [noVar]) (by simp [noVar]),
      gateShift_eq_shift]
  rfl

/-! ## Faithfulness anchors: the concrete `Circ`s above ARE the gadget-library expansion.

Each `cX` above was written by hand as "the `shorGadgets` body of `X` with its parameters
substituted". These `decide`-checked examples pin that down at concrete instances, so the hand
transcription cannot silently drift from `FormalRV/Shor/Program/Gadgets.lean`.

The `majChain` anchor is the one that records a REAL difference: the library wraps the (identical)
MAJ body in `forRange`, whose `toGate` is the left-associated accumulate shape, whereas the repo's
`cuccaro_maj_chain` recurses head-first. `majChain_toGate` therefore proves the `forRangeH` variant.
See the note at the end of this file. -/

example : Circ.expand shorGadgets 12 (.call "umaChainRev" [.lit 3, .lit 2] MapExpr.idM)
        = .forRangeDown "k" (.lit 3) (cUmaBody 2) := by decide

example : Circ.expand shorGadgets 12 (.call "majChainInv" [.lit 3, .lit 2] MapExpr.idM)
        = .forRangeDown "k" (.lit 3) (cMajInvBody 2) := by decide

example : Circ.expand shorGadgets 12 (.call "prepConst" [.lit 3, .lit 2, .lit 5] MapExpr.idM)
        = cPrepConst 3 2 5 := by decide

example : Circ.expand shorGadgets 12 (.call "prepMasked" [.lit 3, .lit 2, .lit 5, .lit 1] MapExpr.idM)
        = cPrepMasked 3 2 5 1 := by decide

example : Circ.expand shorGadgets 12 (.call "swapAccMult" [.lit 3] MapExpr.idM) = cSwapAccMult 3 := by decide

example : Circ.expand shorGadgets 12 (.call "encodeAdapter" [.lit 3] MapExpr.idM) = cEncodeAdapter 3 := by decide

example : Circ.expand shorGadgets 12 (.call "revRegSwap" [.lit 3, .lit 0, .lit 9] MapExpr.idM)
        = cRevRegSwapG 3 (.lit 0) (.lit 9) := by decide

/-- `shorGadgets`'s `majChain` now uses `forRangeH`, matching `cuccaro_maj_chain`'s head-first
    `seq` association — the last divergence between the library and this file is closed. -/
example : Circ.expand shorGadgets 12 (.call "majChain" [.lit 3, .lit 2] MapExpr.idM)
        = .forRangeH "k" (.lit 0) (.lit 3) (cMajBody 2) := by decide

/-- **The capstone now applies to the LIBRARY program**: expanding the gadget library's own
    `modMulMCP` call yields exactly the term `modMulMCP_toGate` is about (checked at bits = 2,3). -/
example : Circ.expand shorGadgets 16 (.call "modMulMCP" [.lit 2, .lit 3, .lit 2, .lit 2] MapExpr.idM)
        = cModMulMCP 2 3 2 2 := by decide
example : Circ.expand shorGadgets 16 (.call "modMulMCP" [.lit 3, .lit 5, .lit 2, .lit 3] MapExpr.idM)
        = cModMulMCP 3 5 2 3 := by decide

/-- Composite-gadget anchors (the transcription the capstone rests on). -/
example : Circ.expand shorGadgets 16 (.call "adder" [.lit 3, .lit 2] MapExpr.idM) = cAdder 3 2 := by decide
example : Circ.expand shorGadgets 16 (.call "modMulInPlace" [.lit 2, .lit 3, .lit 2, .lit 2] MapExpr.idM)
        = cModMulInPlaceG 2 (.lit 3) (.lit 2) (.lit 2) := by decide

/-! ## Status

PROVED SYNTACTICALLY (as `Gate` terms, `toGate` of the AST = the repo object):
`prepConst`, `prepMasked`, `majChain` (`forRangeH` form), `majChainInv`, `umaChainRev`, `adder`,
`qubitSwap`, `swapAccMult`, `revRegSwap`, `encodeAdapter`, `addConst`, `condAdd`, `condSub`,
`compareConst`, `ctrlCompare`, `cAddModN`, `modMulConst`, `modMulInPlace`, and the capstone
`modMulMCP` (`modMulMCP_toGate`).

OPEN / KNOWN DIFFERENCE: `shorGadgets`'s `majChain` is `forRange` where it should be `forRangeH`
(a one-constructor change in `Gadgets.lean`, which this file is not allowed to make). With that one
change, `Circ.expand shorGadgets fuel (call "modMulMCP" […])` is byte-identical to `cModMulMCP`
(verified by `decide` at bits = 2, 3, 4). Until then, `cModMulMCP` is the `forRangeH` variant of the
library program, and the library's own `forRange` variant is covered SEMANTICALLY by
`majChain_represents`. -/

end FormalRV.Shor.ProgramAdapters.Equiv
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.modMulMCP_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.modMulInPlaceG_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.modMulConstG_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.cAddModNG_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.adder_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.umaChainRev_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.majChainInv_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.toGate_forRangeDown
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.encodeAdapter_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.swapAccMult_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.majChain_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.prepMasked_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.prepConst_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.majChain_represents
#verify_clean FormalRV.Shor.ProgramAdapters.Equiv.foldl_range_stride2

