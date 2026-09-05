/-
  FormalRV.QParam.ExA_Reversible — **EXERCISE A: `skip`, `seq`, `X`, `CX`, `CCX`.**

  The contract is `FormalRV/QParam/SPECS.md` §A1 (`skip`), §A2 (`seq`), §A3 (`X`/`CX`/`CCX`).
  Everything below is stated on the canonical path and nowhere else:

      Circ --[elabAt = Circ.instantiate]--> Circ --[Circ.toBaseCom]--> BaseCom --[c_eval]--> state

  and the resource path (`Circ.cost?` / `Circ.costSymN` / `Layering.opSupports`) is entered from
  `elab` and never from the correctness path. No legacy rail is used: `Circ.denote`,
  `Circ.applyNat`, `dSem`, `Circ.runAt`, `toEGate`, `Circ.toGate`, `toGate?`, `toBaseCom!`,
  `nd_eval`, `flatC`, `denoteU` appear in this file only inside prose (grep-checked). The one-call
  entry points of `FormalRV/QParam/Unitary.lean` (`circUnitary?`, `circCostSym?`) are REUSED, not
  re-derived.

  ⚠ One name deserves care, because it is one letter from a forbidden rail: `Gate.applyNat`
  (`FormalRV.BQAlgo.Gate.applyNat`) IS used, and it is NOT `Circ.applyNat`. It is the TARGET's own
  reversible-classical semantics — a function `Gate → (Nat → Bool) → (Nat → Bool)`, defined in
  `Arithmetic/Correctness.lean`, with no `Circ` anywhere in its type. It is the Layer-2 vocabulary
  `Ex2_AdderCorrect.lean` already composes through. The forbidden `Circ.applyNat` is the rival
  ON-SYNTAX bit-value interpretation of the LANGUAGE; nothing in this file mentions it.

  ---------------------------------------------------------------------------------------------
  ## ⚠ THREE DEFECTS IN THE SPEC AS WRITTEN — each one a theorem below, not an opinion

  **D-A3-W. `A3`'s `W` line is INCOMPLETE.** It lists only distinctness (`CX a b` needs `a ≠ b`;
  `CCX` pairwise distinct) and says nothing about the index BOUND. But the `S` line is a claim
  about a `dim`-qubit state, and it is false without `wire < dim`: `Gate.WellTyped dim` — the
  hypothesis of every basis-action lemma in the repo — is `q < dim` for `X`, and
  `a < dim ∧ b < dim ∧ a ≠ b` for `CX`. `B2`'s `W` line does say "target wire `< dim`", so the
  omission in `A3` is an inconsistency inside the spec file, not a convention. Carried below as an
  explicit hypothesis (`hq`, `ha`, `hb`, `hc`), exactly as `B1`'s band condition is.

  **D-A3-N. `A3`'s claim that `CX q q` "falsifies `Circ.reverseOk`" is FALSE.**
  `Circ.reverseOk` (`GateLang.lean:592`) is a purely CONSTRUCTOR-LEVEL predicate: its arms name
  `.measure`, `.Rz`, `.call`, `.prim` and fall through with `| _ => true`. It never evaluates an
  index, so it cannot see that a `CX`'s two wires coincide — `reverseOk_CX_self` below proves
  `Circ.reverseOk (Circ.CX q q) = true` at ∀ `q`. The *semantic* half of the spec's claim is
  correct and is proved here (`CX_self_not_involutive`): `CX q q` resets its wire and is not
  self-inverse. So the repo's own reversibility checker ACCEPTS a term that is not reversible —
  the spec named the right defect and the wrong detector.

  **D-A2-R. `A2`'s depth clause "equality iff supports meet" is FALSE** (the ⇐ direction).
  `depth_meet_but_strictly_less` exhibits, at ∀ pair of distinct wires `u ≠ v`,

      a := X u ⨾ X v ⨾ X u   (depth 2)      b := X v   (depth 1)
      supports MEET (both touch `v`)  and yet  depth (a ⨾ b) = 2 < 3 = depth a + depth b.

  The `≤` half is a theorem here (`circDepth?_seq_le`, ∀ abstract `a`, `b`). "Equality iff supports
  meet" is not repairable by strengthening the proof: it is arithmetically wrong, because a shared
  wire can be free at the join. The corrected clause is: `≤` always, with equality when the two
  ends *serialise on a common wire*, and strict `<` available whenever the join is disjoint
  (`circDepth?_seq_lt_of_disjoint`, `circDepth?_seq_eq_of_meet`).

  ## ⚠ ONE CORRECTION OF RECORD ABOUT THIS LANE'S OWN INFRASTRUCTURE

  `FormalRV/QParam/Unitary.lean` §7 records "there is no `Circ → layers` function in the tree at
  all". That is FALSE: `FormalRV/Shor/Program/Layering.lean` has been shipping `opSupports`,
  `stepSched`, `layerWidths` and `toffoliDepth` — a full ASAP scheduler on `Circ` — since before
  this suite existed. What is true is narrower and is why §4 below exists: `toffoliDepth` counts
  **Toffoli layers only** (`stepSched`'s Clifford branch propagates ready-times but occupies no
  layer, by design — the paper prices Toffolis), so it reports `0` for `X`, for `CX`, and for every
  Clifford circuit. It therefore cannot state `A3`'s "depth: 1 each". §4 REUSES the shipped
  support extractor `Layering.opSupports` — the part that is about wires — and adds only the
  all-gates ASAP fold on top of it.

  Kernel-clean: no `sorry`, no `admit`, no `decide` / `native_decide`, no new axiom;
  `#verify_clean` on every deliverable.
-/
import FormalRV.QParam.Unitary
import FormalRV.Arithmetic.Correctness
import FormalRV.Shor.Program.Layering
import FormalRV.Shor.Program.WiresFootprint
import FormalRV.Verifier.ProofGate

-- An auto-bound implicit in a THEOREM STATEMENT is a vacuity hazard (a mistyped identifier
-- silently becomes a fresh universal variable). Off, exactly as in `Lang/Elab.lean`.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExA

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

/-! ############################################################################################
    ## §1. LAYER 1 — PURE STRUCTURE.  `Circ = Circ`.

    No matrix, no state, no ket, no `dim` appears in this section. Every statement here is an
    equation or a disequation between `Circ`s.

    The five elaboration rules this exercise needs are ALREADY PROVED in `FormalRV/QParam/Elab.lean`
    (`elab_skip`, `elab_X`, `elab_CX`, `elab_CCX`, `elab_seq`) and are used, not restated — §1 adds
    only what those rules do not say.
    ############################################################################################ -/

/-! ### §1.1 `A2.S`, first half: the unit laws are **syntactically FALSE**

`Circ` has no smart constructor, so `skip ⨾ a` and `a` are different terms. The spec says so; this
is the proof, at an ABSTRACT `a`, and it is what makes `A1` non-vacuous: `skip`'s entire content is
that it is the unit of `seq` SEMANTICALLY while not being one syntactically. -/

/-- **THE LEFT UNIT LAW IS SYNTACTICALLY FALSE**, at every `a`. Proved by `Lang.depth`, which is
    strictly increased by a `seq` node — so this is a statement about all of `Circ`, not a
    `noConfusion` fact about one head symbol. -/
theorem seq_skip_left_ne (a : Circ) : (Circ.skip ⨾ a) ≠ a := by
  intro h
  have hd := congrArg depth h
  have h1 : depth a ≤ max (depth Circ.skip) (depth a) := Nat.le_max_right _ _
  simp only [depth] at hd
  omega

/-- **THE RIGHT UNIT LAW IS SYNTACTICALLY FALSE**, at every `a`. -/
theorem seq_skip_right_ne (a : Circ) : (a ⨾ Circ.skip) ≠ a := by
  intro h
  have hd := congrArg depth h
  have h1 : depth a ≤ max (depth a) (depth Circ.skip) := Nat.le_max_left _ _
  simp only [depth] at hd
  omega

/-- `skip` is already ground, so it elaborates to itself at EVERY fuel — including `0`, where
    `elabAt` is the identity. (`Elab.elab_skip` is stated at `f+1` only.) -/
theorem elab_skip_any (genv : GadgetEnv) (aenv : ArrEnv) (n : Nat) (env : VarEnv) :
    elabAt genv aenv n env Circ.skip = Circ.skip := by
  cases n with
  | zero => rfl
  | succ f => rfl

/-- **AND ELABORATION DOES NOT REPAIR IT.** The `skip` survives to the ground circuit: Layer 1 is
    a structure-preserving semantics, so a unit law can only ever hold at Layer 2. ∀ fuel, ∀ `a`. -/
theorem elab_seq_skip_left (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) (a : Circ) :
    elabAt genv aenv (f + 1) env (Circ.skip ⨾ a)
      = (Circ.skip ⨾ elabAt genv aenv f env a) := by
  rw [elab_seq, elab_skip_any]

/-- …and the elaborate is still not the elaborated body. The unit law is false at Layer 1 AFTER
    elaboration as well as before it. -/
theorem elab_seq_skip_left_ne (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (a : Circ) :
    elabAt genv aenv (f + 1) env (Circ.skip ⨾ a) ≠ elabAt genv aenv f env a := by
  rw [elab_seq_skip_left]
  exact seq_skip_left_ne _

/-! ### §1.2 `A3.W` is a property of the ELABORATE, and elaboration makes it checkable

The side conditions of `A3` are about the wires a leaf *acts on*, i.e. about the VALUES of its
index expressions. `Circ` cannot state them (`GExpr` is symbolic), which is precisely why they are
carried as hypotheses. What Layer 1 does contribute is that after elaboration the indices are
LITERALS, so the condition is a decidable fact about the ground term rather than about an
environment. -/

/-- **`W` IS PRESERVED AND MADE LITERAL.** At ∀ index expressions and ∀ environment: the elaborated
    `CX` is a `CX` of two literals, and the distinctness hypothesis transfers to them verbatim. -/
theorem elab_CX_lit_distinct (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (a b : GExpr) (hab : a.eval env aenv ≠ b.eval env aenv) :
    elabAt genv aenv (f + 1) env (Circ.CX a b)
        = Circ.CX (.lit (a.eval env aenv)) (.lit (b.eval env aenv))
      ∧ (GExpr.lit (a.eval env aenv)).eval env aenv
          ≠ (GExpr.lit (b.eval env aenv)).eval env aenv :=
  ⟨elab_CX genv aenv f env a b, hab⟩

/-- The same for `CCX`'s three-way distinctness. -/
theorem elab_CCX_lit_distinct (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (a b c : GExpr) (hab : a.eval env aenv ≠ b.eval env aenv)
    (hac : a.eval env aenv ≠ c.eval env aenv) (hbc : b.eval env aenv ≠ c.eval env aenv) :
    elabAt genv aenv (f + 1) env (Circ.CCX a b c)
        = Circ.CCX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) (.lit (c.eval env aenv))
      ∧ a.eval env aenv ≠ b.eval env aenv
      ∧ a.eval env aenv ≠ c.eval env aenv
      ∧ b.eval env aenv ≠ c.eval env aenv :=
  ⟨elab_CCX genv aenv f env a b c, hab, hac, hbc⟩

/-- ⚠ **D-A3-N, THE LAYER-1 HALF — `Circ.reverseOk` CANNOT SEE THE DEFECT.** The spec says
    `CX q q` "falsifies `Circ.reverseOk`". It does not: `reverseOk` is a constructor-level walk
    (`GateLang.lean:592-597`) whose `CX` case is the catch-all `| _ => true`, so it ACCEPTS
    `CX q q` at ∀ `q` — including `q` an arbitrary symbolic expression it could not evaluate
    anyway. The semantic refutation is `CX_self_not_involutive` (§2.4); the point here is that
    nothing in the language layer detects it. -/
theorem reverseOk_CX_self (q : GExpr) : Circ.reverseOk (Circ.CX q q) = true := rfl

/-- …and the same blindness for `CCX` with all three wires equal. -/
theorem reverseOk_CCX_self (q : GExpr) : Circ.reverseOk (Circ.CCX q q q) = true := rfl

/-! ############################################################################################
    ## §2. LAYER 2 — PURE TARGET.

    **`Circ` does not appear anywhere in §2.** Every statement is about `BaseCom` / `BaseUCom` /
    `Gate` and their own semantics; the section would still typecheck if the language did not
    exist. That separation is the design under test.
    ############################################################################################ -/

/-! ### §2.1 The one leaf rule, at an abstract reversible gate -/

/-- **THE LEAF RULE.** A single well-typed reversible gate, embedded in `BaseCom`, acts on a basis
    density state by relabelling it with the gate's Boolean action — at ∀ `dim`, ∀ gate, ∀ input.

    REUSE, no new induction: `Lang.Unitary.c_eval_pureOf_label` (the density⇄unitary adequacy) is
    composed with `BQAlgo.uc_eval_toUCom_acts_on_basis` (the repo's `Gate`→basis bridge). -/
theorem c_eval_embedU_toUCom_pureOf {dim : Nat} (hd : 0 < dim) (g : Gate)
    (hg : Gate.WellTyped dim g) (f : Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim g) : BaseCom dim) (pureOf dim f)
      = pureOf dim (Gate.applyNat g f) :=
  c_eval_pureOf_label hd _ _ (comUnitary_embedU _) f (Gate.applyNat g f)
    (uc_eval_toUCom_acts_on_basis dim g hg f)

/-! ### §2.2 The three reversible leaves — `A3.S`, on the target -/

/-- `X w : |x⟩ ↦ |x ⊕ e_w⟩`. -/
theorem X_target {dim : Nat} (hd : 0 < dim) (w : Nat) (hw : w < dim) (f : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.X w) : BaseCom dim) (pureOf dim f)
      = pureOf dim (update f w (!f w)) :=
  c_eval_embedU_toUCom_pureOf hd (Gate.X w) hw f

/-- `CX a b : |x⟩ ↦ |x ⊕ x_a · e_b⟩`. ⚠ `hab : a ≠ b` is load-bearing — see §2.4. -/
theorem CX_target {dim : Nat} (hd : 0 < dim) (a b : Nat) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (f : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.CNOT a b) : BaseCom dim) (pureOf dim f)
      = pureOf dim (update f b (xor (f b) (f a))) :=
  c_eval_embedU_toUCom_pureOf hd (Gate.CX a b) ⟨ha, hb, hab⟩ f

/-- `CCX a b c : |x⟩ ↦ |x ⊕ (x_a ∧ x_b) · e_c⟩`. ⚠ all three pairwise-distinctness hypotheses are
    load-bearing. -/
theorem CCX_target {dim : Nat} (hd : 0 < dim) (a b c : Nat) (ha : a < dim) (hb : b < dim)
    (hc : c < dim) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.CCX a b c) : BaseCom dim) (pureOf dim f)
      = pureOf dim (update f c (xor (f c) (f a && f b))) :=
  c_eval_embedU_toUCom_pureOf hd (Gate.CCX a b c) ⟨ha, hb, hc, hab, hac, hbc⟩ f

/-! ### §2.3 `A1.S` and `A2.S` on the target — identity and composition -/

/-- **`A1.S` ON THE TARGET.** `cskip` is the identity channel on EVERY density operator, at every
    `dim` — not merely on basis states. -/
theorem cskip_target {dim : Nat} (ρ : DensityMat dim) :
    c_eval (Com.cskip : BaseCom dim) ρ = ρ := rfl

/-- **`A2.S` ON THE TARGET.** `U(a ⨾ b) = U(b) ∘ U(a)` — the composite of a `useq` is the reversed
    matrix product, which is the target's own definition of `UCom.seq`. -/
theorem uc_eval_seq_target {dim : Nat} (u v : BaseUCom dim) :
    uc_eval (UCom.seq u v) = uc_eval v * uc_eval u := rfl

/-- …and the channel form: `useq` runs `a` first. -/
theorem c_eval_useq_target {dim : Nat} (A B : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq A B) ρ = c_eval B (c_eval A ρ) := rfl

/-- **THE UNIT LAWS, ON THE TARGET.** `SKIP` is a two-sided unit for `uc_eval` — this is the
    semantic content §1.1 refutes syntactically. `0 < dim` is required and is not decoration:
    `SKIP = ID 0` acts on wire `0`, which must exist. -/
theorem uc_eval_SKIP_left {dim : Nat} (hd : 0 < dim) (u : BaseUCom dim) :
    uc_eval (UCom.seq BaseUCom.SKIP u) = uc_eval u := by
  rw [uc_eval_seq_target, uc_eval_SKIP_eq_one hd, Matrix.mul_one]

theorem uc_eval_SKIP_right {dim : Nat} (hd : 0 < dim) (u : BaseUCom dim) :
    uc_eval (UCom.seq u BaseUCom.SKIP) = uc_eval u := by
  rw [uc_eval_seq_target, uc_eval_SKIP_eq_one hd, Matrix.one_mul]

/-! ### §2.4 ⚠ `A3.N` — the FALSE-AT configuration, on the target

The spec's `false at:` for `A3` is `a = b` in `CX`, "where the claimed permutation is not the
realised one". These four theorems are that refutation, in Boolean-function form (`Gate.applyNat`
is the target's own reversible-classical semantics) so that nothing about them is hypothetical. -/

/-- **`CX a b` IS SELF-INVERSE — but only when `a ≠ b`.** -/
theorem CX_involutive (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) :
    Gate.applyNat (Gate.CX a b) (Gate.applyNat (Gate.CX a b) f) = f := by
  funext i
  simp only [Gate.applyNat_CX, update]
  by_cases hi : i = b
  · subst hi
    simp only [if_neg hab]
    cases f i <;> cases f a <;> rfl
  · simp only [if_neg hi]

/-- ⚠ **AT `a = b` THE GATE IS NOT THE CNOT: IT RESETS THE WIRE.** `|x⟩ ↦ |x ⊕ x_q · e_q⟩` would be
    the identity on the target wire; the realised permutation writes `false`. ∀ `q`, ∀ input. -/
theorem CX_self_resets (q : Nat) (f : Nat → Bool) :
    Gate.applyNat (Gate.CX q q) f = update f q false := by
  funext i
  simp only [Gate.applyNat_CX, update]
  by_cases hi : i = q
  · subst hi; cases f i <;> rfl
  · simp only [if_neg hi]

/-- ⚠ **…AND IT IS THEREFORE NOT SELF-INVERSE.** The witness is any state with the wire set, and it
    is exhibited at ∀ `q`: applying `CX q q` twice does not return the input. This is the semantic
    content the spec attributes (wrongly, see `reverseOk_CX_self`) to `Circ.reverseOk`. -/
theorem CX_self_not_involutive (q : Nat) (f : Nat → Bool) (hf : f q = true) :
    Gate.applyNat (Gate.CX q q) (Gate.applyNat (Gate.CX q q) f) ≠ f := by
  intro h
  have h' := congrFun h q
  rw [CX_self_resets, CX_self_resets] at h'
  simp only [update] at h'
  rw [hf] at h'
  exact Bool.noConfusion h'

/-- ⚠ **THE SAME DEFECT IN `CCX`**, at a coincident control and target: the gate becomes an
    `AND`-controlled reset rather than a Toffoli. -/
theorem CCX_control_eq_target_resets (a q : Nat) (f : Nat → Bool) (hfa : f a = true)
    (hfq : f q = true) :
    Gate.applyNat (Gate.CCX a q q) f q = false := by
  simp only [Gate.applyNat_CCX, update, hfa, hfq]
  rfl

/-! ### §2.5 `A3.N` — the state a leaf MOVES, on the target

`f_to_vec`/`pureOf` are injective enough to see a single flipped bit; without that, "the gadget
moves a state" is not sayable and every `S` above could hold of the identity. -/

/-- A basis vector is determined by its label, on the bits the dimension can see. -/
theorem f_to_vec_ne_of_flip {dim w : Nat} (hw : w < dim) (f : Nat → Bool) :
    f_to_vec dim (update f w (!f w)) ≠ f_to_vec dim f := by
  intro h
  have hidx : funbool_to_nat dim (update f w (!f w)) = funbool_to_nat dim f := by
    by_contra hne
    have h1 : f_to_vec dim (update f w (!f w))
        ⟨funbool_to_nat dim (update f w (!f w)),
          funbool_to_nat_lt dim (update f w (!f w))⟩ 0 = 1 := by
      rw [f_to_vec_apply]; simp
    rw [h, f_to_vec_apply, if_neg hne] at h1
    exact zero_ne_one h1
  have hb := funbool_to_nat_agree dim _ _ hidx w hw
  simp only [update] at hb
  cases hfw : f w <;> rw [hfw] at hb <;> exact Bool.noConfusion hb

/-- The diagonal entry of `|f⟩⟨f|` at its own label is `1`. -/
private theorem pureOf_diag_self (dim : Nat) (g : Nat → Bool) :
    pureOf dim g ⟨funbool_to_nat dim g, funbool_to_nat_lt dim g⟩
              ⟨funbool_to_nat dim g, funbool_to_nat_lt dim g⟩ = 1 := by
  simp [pureOf, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply]

/-- …and `0` anywhere else on the diagonal. -/
private theorem pureOf_diag_ne (dim : Nat) (g : Nat → Bool) (i : Fin (2 ^ dim))
    (hi : i.val ≠ funbool_to_nat dim g) : pureOf dim g i i = 0 := by
  simp [pureOf, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply, hi]

/-- **★ THE STATE REALLY MOVES.** Flipping one in-range bit changes the density operator — so an
    `S` theorem whose right-hand side is `pureOf dim (update f w (!f w))` is not a theorem about
    the identity channel. ∀ `dim`, ∀ wire in range, ∀ input. -/
theorem pureOf_ne_of_flip {dim w : Nat} (hw : w < dim) (f : Nat → Bool) :
    pureOf dim (update f w (!f w)) ≠ pureOf dim f := by
  intro h
  have hidx : funbool_to_nat dim (update f w (!f w)) ≠ funbool_to_nat dim f := by
    intro hEq
    have hb := funbool_to_nat_agree dim _ _ hEq w hw
    simp only [update] at hb
    cases hfw : f w <;> rw [hfw] at hb <;> exact Bool.noConfusion hb
  have h1 := pureOf_diag_self dim (update f w (!f w))
  rw [h, pureOf_diag_ne dim f _ hidx] at h1
  exact zero_ne_one h1

/-! ############################################################################################
    ## §3. COMPOSITION — **THE C-SPEC.**

    One theorem per constructor, joining §1 and §2 through the shipped one-call entry point
    `Lang.circUnitary?` (`elab → lower → extract`). Every statement is ∀ `dim`, ∀ index
    EXPRESSION, ∀ environment, ∀ offset, ∀ gadget library, ∀ fuel above the floor.
    ############################################################################################ -/

/-! ### §3.1 The extraction values — what each constructor lowers to -/

/-- `skip` extracts to `SKIP`, at ANY fuel including `0` (it is already ground). -/
theorem circUnitary?_skip {dim : Nat} (env : VarEnv) (off : Nat) (genv : GadgetEnv)
    (aenv : ArrEnv) (fuel : Nat) :
    circUnitary? dim Circ.skip env off genv aenv fuel = some BaseUCom.SKIP := by
  cases fuel with
  | zero => rfl
  | succ f => rw [circUnitary?_eq, elab_skip]; rfl

theorem circUnitary?_X {dim : Nat} (q : GExpr) (env : VarEnv) (off : Nat) (genv : GadgetEnv)
    (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.X q) env off genv aenv (f + 1)
      = some (BaseUCom.X (off + q.eval env aenv)) := by
  rw [circUnitary?_eq, elab_X]; rfl

theorem circUnitary?_CX {dim : Nat} (a b : GExpr) (env : VarEnv) (off : Nat) (genv : GadgetEnv)
    (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.CX a b) env off genv aenv (f + 1)
      = some (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)) := by
  rw [circUnitary?_eq, elab_CX]; rfl

theorem circUnitary?_CCX {dim : Nat} (a b c : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.CCX a b c) env off genv aenv (f + 1)
      = some (BaseUCom.CCX (off + a.eval env aenv) (off + b.eval env aenv)
                (off + c.eval env aenv)) := by
  rw [circUnitary?_eq, elab_CCX]; rfl

/-- **THE COMPOSITION RULE.** Both operands extract ⇒ the sequence extracts to their composite,
    with the fuel dropping by exactly one level — the discipline `Lang/Elab.lean` records. Stated
    at ABSTRACT `a`, `b`: this is the `A2.W` obligation ("both operands lower") discharged as a
    hypothesis rather than assumed. -/
theorem circUnitary?_seq {dim : Nat} (a b : Circ) (env : VarEnv) (off : Nat) (genv : GadgetEnv)
    (aenv : ArrEnv) (f : Nat) (ua ub : BaseUCom dim)
    (ha : circUnitary? dim a env off genv aenv f = some ua)
    (hb : circUnitary? dim b env off genv aenv f = some ub) :
    circUnitary? dim (a ⨾ b) env off genv aenv (f + 1) = some (UCom.seq ua ub) := by
  rw [circUnitary?_eq] at ha hb ⊢
  rw [elab_seq]
  cases hA : (elabAt genv aenv f env a).toBaseCom aenv dim env off with
  | none => rw [hA] at ha; exact absurd ha (by simp)
  | some A =>
    cases hB : (elabAt genv aenv f env b).toBaseCom aenv dim env off with
    | none => rw [hB] at hb; exact absurd hb (by simp)
    | some B =>
      rw [hA, Option.bind_some] at ha
      rw [hB, Option.bind_some] at hb
      have hsplit :
          (Circ.seq (elabAt genv aenv f env a) (elabAt genv aenv f env b)).toBaseCom
              aenv dim env off = some (Com.useq A B) := by
        show (match (elabAt genv aenv f env a).toBaseCom aenv dim env off,
                    (elabAt genv aenv f env b).toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y)
              | _, _ => none) = _
        rw [hA, hB]
      rw [hsplit, Option.bind_some]
      exact comUnitary_useq ha hb

/-! ### §3.2 ★ THE C-SPEC

Each theorem names the LOWERED COMMAND, not only the unitary: a conclusion mentioning only `u`
would carry the `Circ` decoratively. -/

/-- **★ `A1.S` — `skip` IS THE IDENTITY, at every `dim`, on EVERY density operator.**
    Not just on basis states: `skip`'s content is that its channel is `id`. -/
theorem skip_S {dim : Nat} (hd : 0 < dim) (env : VarEnv) (off : Nat) (genv : GadgetEnv)
    (aenv : ArrEnv) (fuel : Nat) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv fuel env Circ.skip).toBaseCom aenv dim env off = some C
        ∧ ∀ ρ : DensityMat dim, c_eval C ρ = ρ := by
  obtain ⟨C, hC, hρ, _⟩ :=
    circUnitary?_sound hd Circ.skip env off genv aenv fuel BaseUCom.SKIP
      (circUnitary?_skip env off genv aenv fuel)
  refine ⟨C, hC, fun ρ => ?_⟩
  rw [hρ ρ, uc_eval_SKIP_eq_one hd, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- **★ `A3.S` for `X`** — `|x⟩ ↦ |x ⊕ e_q⟩`, at ∀ index EXPRESSION and ∀ offset.
    `W`: the acted wire `off + q` is in range (see D-A3-W). -/
theorem X_S {dim : Nat} (hd : 0 < dim) (q : GExpr) (env : VarEnv) (off : Nat) (genv : GadgetEnv)
    (aenv : ArrEnv) (f : Nat) (hq : off + q.eval env aenv < dim) (bits : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 1) env (Circ.X q)).toBaseCom aenv dim env off = some C
        ∧ c_eval C (pureOf dim bits)
            = pureOf dim (update bits (off + q.eval env aenv)
                            (!bits (off + q.eval env aenv))) :=
  circUnitary?_pureOf hd (Circ.X q) env off genv aenv (f + 1) _
    (circUnitary?_X q env off genv aenv f) bits _
    (uc_eval_toUCom_acts_on_basis dim (Gate.X (off + q.eval env aenv)) hq bits)

/-- **★ `A3.S` for `CX`** — `|x⟩ ↦ |x ⊕ x_a · e_b⟩`.
    ⚠ `hab` is LOAD-BEARING: at `a = b` the realised permutation is a reset (§2.4), so this
    statement is about a different operator there. -/
theorem CX_S {dim : Nat} (hd : 0 < dim) (a b : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv) (bits : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 1) env (Circ.CX a b)).toBaseCom aenv dim env off = some C
        ∧ c_eval C (pureOf dim bits)
            = pureOf dim (update bits (off + b.eval env aenv)
                            (xor (bits (off + b.eval env aenv))
                                 (bits (off + a.eval env aenv)))) :=
  circUnitary?_pureOf hd (Circ.CX a b) env off genv aenv (f + 1) _
    (circUnitary?_CX a b env off genv aenv f) bits _
    (uc_eval_toUCom_acts_on_basis dim
      (Gate.CX (off + a.eval env aenv) (off + b.eval env aenv))
      ⟨ha, hb, by omega⟩ bits)

/-- **★ `A3.S` for `CCX`** — `|x⟩ ↦ |x ⊕ (x_a ∧ x_b) · e_c⟩`. All three distinctness hypotheses are
    load-bearing (`Gate.WellTyped` demands them and §2.4 shows why). -/
theorem CCX_S {dim : Nat} (hd : 0 < dim) (a b c : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hc : off + c.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv) (hac : a.eval env aenv ≠ c.eval env aenv)
    (hbc : b.eval env aenv ≠ c.eval env aenv) (bits : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 1) env (Circ.CCX a b c)).toBaseCom aenv dim env off = some C
        ∧ c_eval C (pureOf dim bits)
            = pureOf dim (update bits (off + c.eval env aenv)
                            (xor (bits (off + c.eval env aenv))
                                 (bits (off + a.eval env aenv)
                                   && bits (off + b.eval env aenv)))) :=
  circUnitary?_pureOf hd (Circ.CCX a b c) env off genv aenv (f + 1) _
    (circUnitary?_CCX a b c env off genv aenv f) bits _
    (uc_eval_toUCom_acts_on_basis dim
      (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv))
      ⟨ha, hb, hc, by omega, by omega, by omega⟩ bits)

/-- **★ `A2.S` — `U(a ⨾ b) = U(b) ∘ U(a)`**, at ABSTRACT `a` and `b`. The conclusion is the
    conjugation channel of the composite, written so that `a` is applied first. -/
theorem seq_S {dim : Nat} (hd : 0 < dim) (a b : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (ua ub : BaseUCom dim)
    (ha : circUnitary? dim a env off genv aenv f = some ua)
    (hb : circUnitary? dim b env off genv aenv f = some ub) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 1) env (a ⨾ b)).toBaseCom aenv dim env off = some C
        ∧ ∀ ρ : DensityMat dim,
            c_eval C ρ = uc_eval ub * (uc_eval ua * ρ * (uc_eval ua)ᴴ) * (uc_eval ub)ᴴ := by
  obtain ⟨C, hC, hρ, _⟩ :=
    circUnitary?_sound hd (a ⨾ b) env off genv aenv (f + 1) (UCom.seq ua ub)
      (circUnitary?_seq a b env off genv aenv f ua ub ha hb)
  refine ⟨C, hC, fun ρ => ?_⟩
  rw [hρ ρ, uc_eval_seq_target, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **★ `A2.S`, THE UNIT LAWS — SEMANTICALLY TRUE.** `skip ⨾ a` and `a` lower to commands with the
    SAME channel, at ∀ density operator — while §1.1 proves the two `Circ`s are different terms.
    This pairing is `A1`'s entire content. -/
theorem seq_skip_left_S {dim : Nat} (hd : 0 < dim) (a : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (ua : BaseUCom dim)
    (ha : circUnitary? dim a env off genv aenv f = some ua) :
    ∃ C C' : BaseCom dim,
      (elabAt genv aenv (f + 1) env (Circ.skip ⨾ a)).toBaseCom aenv dim env off = some C
        ∧ (elabAt genv aenv f env a).toBaseCom aenv dim env off = some C'
        ∧ ∀ ρ : DensityMat dim, c_eval C ρ = c_eval C' ρ := by
  obtain ⟨C, hC, hρ, _⟩ :=
    circUnitary?_sound hd (Circ.skip ⨾ a) env off genv aenv (f + 1) (UCom.seq BaseUCom.SKIP ua)
      (circUnitary?_seq Circ.skip a env off genv aenv f BaseUCom.SKIP ua
        (circUnitary?_skip env off genv aenv f) ha)
  obtain ⟨C', hC', hρ', _⟩ := circUnitary?_sound hd a env off genv aenv f ua ha
  exact ⟨C, C', hC, hC', fun ρ => by rw [hρ ρ, hρ' ρ, uc_eval_SKIP_left hd]⟩

/-- …and on the right. -/
theorem seq_skip_right_S {dim : Nat} (hd : 0 < dim) (a : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (ua : BaseUCom dim)
    (ha : circUnitary? dim a env off genv aenv f = some ua) :
    ∃ C C' : BaseCom dim,
      (elabAt genv aenv (f + 1) env (a ⨾ Circ.skip)).toBaseCom aenv dim env off = some C
        ∧ (elabAt genv aenv f env a).toBaseCom aenv dim env off = some C'
        ∧ ∀ ρ : DensityMat dim, c_eval C ρ = c_eval C' ρ := by
  obtain ⟨C, hC, hρ, _⟩ :=
    circUnitary?_sound hd (a ⨾ Circ.skip) env off genv aenv (f + 1) (UCom.seq ua BaseUCom.SKIP)
      (circUnitary?_seq a Circ.skip env off genv aenv f ua BaseUCom.SKIP ha
        (circUnitary?_skip env off genv aenv f))
  obtain ⟨C', hC', hρ', _⟩ := circUnitary?_sound hd a env off genv aenv f ua ha
  exact ⟨C, C', hC, hC', fun ρ => by rw [hρ ρ, hρ' ρ, uc_eval_SKIP_right hd]⟩

/-- **★ `A2.N` — COMPOSITION HAS CONTENT.** `X q ⨾ X q` is the IDENTITY channel on basis states
    while `X q` is not (`X_moves`, §5) — so `seq` is not a bookkeeping wrapper. ∀ index
    expression, ∀ offset, ∀ input. -/
theorem seq_X_X_identity {dim : Nat} (hd : 0 < dim) (q : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (hq : off + q.eval env aenv < dim)
    (bits : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 2) env (Circ.X q ⨾ Circ.X q)).toBaseCom aenv dim env off = some C
        ∧ c_eval C (pureOf dim bits) = pureOf dim bits := by
  refine circUnitary?_pureOf hd (Circ.X q ⨾ Circ.X q) env off genv aenv (f + 2) _
    (circUnitary?_seq (Circ.X q) (Circ.X q) env off genv aenv (f + 1) _ _
      (circUnitary?_X q env off genv aenv f) (circUnitary?_X q env off genv aenv f))
    bits bits ?_
  have h1 : uc_eval (BaseUCom.X (off + q.eval env aenv)) * f_to_vec dim bits
      = f_to_vec dim (Gate.applyNat (Gate.X (off + q.eval env aenv)) bits) :=
    uc_eval_toUCom_acts_on_basis dim (Gate.X (off + q.eval env aenv)) hq bits
  have h2 : uc_eval (BaseUCom.X (off + q.eval env aenv))
        * f_to_vec dim (Gate.applyNat (Gate.X (off + q.eval env aenv)) bits)
      = f_to_vec dim (Gate.applyNat (Gate.X (off + q.eval env aenv))
          (Gate.applyNat (Gate.X (off + q.eval env aenv)) bits)) :=
    uc_eval_toUCom_acts_on_basis dim (Gate.X (off + q.eval env aenv)) hq _
  have hinv : Gate.applyNat (Gate.X (off + q.eval env aenv))
      (Gate.applyNat (Gate.X (off + q.eval env aenv)) bits) = bits := by
    funext i
    simp only [Gate.applyNat_X, update]
    by_cases hi : i = off + q.eval env aenv
    · subst hi; simp
    · simp only [if_neg hi]
  rw [uc_eval_seq_target, Matrix.mul_assoc, h1, h2, hinv]

/-! ############################################################################################
    ## §4. RESOURCE — **THE R-SPEC.**

    Independent of §1-§3: nothing below mentions a state, a matrix or a `BaseCom`. Three
    quantities, exactly as `SPEC_NORM.md` §4 requires: **count**, **depth**, **space**.
    ############################################################################################ -/

/-! ### §4.1 COUNT — through the shipped walks

`Circ.cost?` is the concrete tally and `Lang.circCostSym?` the parametric one; `circCostSym?_sound`
(reused, not re-proved) says they agree at EVERY environment, which is what makes a count stated
here ∀-parametric rather than true at one size. -/

/-- **`A1.R` count: ZERO of every type.** -/
theorem skip_R_count (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv Circ.skip = some { } := rfl

/-- **`A3.R` count for `X`: one Clifford, nothing else.** ∀ index expression, ∀ environment. -/
theorem X_R_count (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.X q) = some { cliff := 1 } := rfl

/-- **`A3.R` count for `CX`: one Clifford.** -/
theorem CX_R_count (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.CX a b) = some { cliff := 1 } := rfl

/-- **`A3.R` count for `CCX`: one TOFFOLI** (and the repo's seven `T` for it — `Cost.toff` exists
    precisely so that `t` is not read as a Toffoli count). -/
theorem CCX_R_count (a b c : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.CCX a b c) = some { t := 7, toff := 1 } := rfl

/-- **`A2.R` count: `cost a + cost b`**, at ABSTRACT `a`, `b`. -/
theorem seq_R_count (a b : Circ) (env : VarEnv) (aenv : ArrEnv) (x y : Cost)
    (ha : Circ.cost? env aenv a = some x) (hb : Circ.cost? env aenv b = some y) :
    Circ.cost? env aenv (a ⨾ b) = some (x + y) := by
  show (match Circ.costN? 0 env aenv a, Circ.costN? 0 env aenv b with
        | some u, some v => some (u + v)
        | _, _ => none) = _
  rw [show Circ.costN? 0 env aenv a = some x from ha,
    show Circ.costN? 0 env aenv b = some y from hb]

/-- The same four counts through the PARAMETRIC entry point, where the result is an EXPRESSION —
    the form an ∀-width R-spec is stated in. -/
theorem R_count_symbolic (q a b c : GExpr) (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) :
    circCostSym? Circ.skip env genv aenv 0 = some (CostExpr.lit { })
      ∧ circCostSym? (Circ.X q) env genv aenv 0 = some (CostExpr.lit { cliff := 1 })
      ∧ circCostSym? (Circ.CX a b) env genv aenv 0 = some (CostExpr.lit { cliff := 1 })
      ∧ circCostSym? (Circ.CCX a b c) env genv aenv 0
          = some (CostExpr.lit { t := 7, toff := 1 }) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### §4.2 DEPTH — the parallelism obligation

⚠ **DEPTH IS NOT A COUNT.** `Cost` is a five-field tally with no layering, so no wrapper over
`cost?` can state it. `Layering.opSupports` (SHIPPED) already extracts, in program order, the wire
support of every operation — including accumulated `ctrl` and `cif` dependencies. What the shipped
module then builds on it (`stepSched`) charges a LAYER only to Toffolis, so `toffoliDepth` is `0`
for `X` and for `CX` and cannot state `A3`'s "depth 1 each".

§4.2 therefore reuses the extractor and adds the all-gates ASAP fold: an operation runs one tick
after the latest wire it touches.

⚠ **What is and is not claimed for these numbers.** Every theorem below is an exact statement about
`asapDepth` — `= 0`, `= 1`, `= 2` are equalities, not bounds, and `circDepth?_seq_le` is the `≤`.
That `asapDepth` coincides with the MINIMUM number of wire-disjoint layers at a fixed gate order is
a standard fact about greedy list scheduling and is **not proved here**; §6 records it. So a depth
`d` below should be read as "the ASAP schedule of this circuit as written has `d` layers", which is
what the R-spec prices, and the `= 1` results are additionally exact because a one-gate list cannot
be scheduled in zero layers by any schedule at all. -/

/-- The tick at which an operation with support `s` may run, given per-wire ready times `st`. -/
def tick (st : Nat → Nat) (s : List Nat) : Nat := 1 + s.foldl (fun m w => max m (st w)) 0

/-- Ready times after running one operation with support `s`. -/
def sstep (st : Nat → Nat) (s : List Nat) : Nat → Nat :=
  fun w => if w ∈ s then tick st s else st w

/-- Ready times after running a whole operation list. -/
def srun (st : Nat → Nat) (l : List (List Nat)) : Nat → Nat := l.foldl sstep st

/-- The ASAP depth of an operation list, from given ready times: the largest tick used. -/
def dep : (Nat → Nat) → List (List Nat) → Nat
  | _,  []      => 0
  | st, s :: r  => max (tick st s) (dep (sstep st s) r)

/-- **THE ASAP DEPTH** of an operation list, from an idle machine. -/
def asapDepth (l : List (List Nat)) : Nat := dep (fun _ => 0) l

/-- **THE DEPTH OF A `Circ`** — `none` exactly where `Layering.opSupports` refuses (an un-inlined
    `call`, an unresolved `inv`, a `prim`, or a control pattern `Gate` cannot express). There is no
    `getD 0`: a refused program must never report depth `0`. -/
def circDepth? (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Nat :=
  (FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] c).map
    (fun sups => asapDepth (sups.map Prod.snd))

/-! #### The ASAP algebra -/

private theorem foldl_max_const_zero :
    ∀ (s : List Nat) (m : Nat), s.foldl (fun m w => max m ((fun _ => 0 : Nat → Nat) w)) m = m := by
  intro s
  induction s with
  | nil => intro m; rfl
  | cons w r ih => intro m; simp only [List.foldl_cons]; rw [ih]; exact Nat.max_zero m

/-- ⚠ RENAMED FROM `foldl_max_le`.  It shares nothing with `FormalRV.Core.foldl_max_le`
(`Core/FoldMax.lean`) but the old name: that one bounds ONE fold by a constant, this one
compares TWO folds with an offset.  Six other files proved the bound lemma under the shared
name; a seventh proving a different proposition under it is the reason a name collision is a
hazard and not a tidiness question. -/
private theorem foldl_max_mono_offset (st₁ st₂ : Nat → Nat) (c : Nat) (h : ∀ w, st₁ w ≤ st₂ w + c) :
    ∀ (s : List Nat) (m₁ m₂ : Nat), m₁ ≤ m₂ + c →
      s.foldl (fun m w => max m (st₁ w)) m₁ ≤ s.foldl (fun m w => max m (st₂ w)) m₂ + c := by
  intro s
  induction s with
  | nil => intro m₁ m₂ hm; exact hm
  | cons w r ih =>
      intro m₁ m₂ hm
      simp only [List.foldl_cons]
      refine ih (max m₁ (st₁ w)) (max m₂ (st₂ w)) ?_
      refine Nat.max_le.mpr ⟨?_, ?_⟩
      · exact Nat.le_trans hm (Nat.add_le_add_right (Nat.le_max_left _ _) c)
      · exact Nat.le_trans (h w) (Nat.add_le_add_right (Nat.le_max_right _ _) c)

private theorem tick_le (st₁ st₂ : Nat → Nat) (c : Nat) (h : ∀ w, st₁ w ≤ st₂ w + c)
    (s : List Nat) : tick st₁ s ≤ tick st₂ s + c := by
  have := foldl_max_mono_offset st₁ st₂ c h s 0 0 (by omega)
  simp only [tick]
  omega

private theorem sstep_le (st₁ st₂ : Nat → Nat) (c : Nat) (h : ∀ w, st₁ w ≤ st₂ w + c)
    (s : List Nat) : ∀ w, sstep st₁ s w ≤ sstep st₂ s w + c := by
  intro w
  simp only [sstep]
  by_cases hw : w ∈ s
  · simp only [if_pos hw]; exact tick_le st₁ st₂ c h s
  · simp only [if_neg hw]; exact h w

/-- **MONOTONICITY WITH AN OFFSET.** Starting a schedule from ready times that are at most `c`
    later gives a depth at most `c` later. -/
private theorem dep_le (c : Nat) :
    ∀ (l : List (List Nat)) (st₁ st₂ : Nat → Nat), (∀ w, st₁ w ≤ st₂ w + c) →
      dep st₁ l ≤ dep st₂ l + c := by
  intro l
  induction l with
  | nil => intro st₁ st₂ _; simp only [dep]; exact Nat.zero_le _
  | cons s r ih =>
      intro st₁ st₂ h
      have h1 := tick_le st₁ st₂ c h s
      have h2 := ih (sstep st₁ s) (sstep st₂ s) (sstep_le st₁ st₂ c h s)
      simp only [dep]
      refine Nat.max_le.mpr ⟨?_, ?_⟩
      · exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_max_left _ _) c)
      · exact Nat.le_trans h2 (Nat.add_le_add_right (Nat.le_max_right _ _) c)

/-- Every ready time after a run is bounded by the run's own depth (or by where it started). -/
private theorem srun_le_max :
    ∀ (l : List (List Nat)) (st : Nat → Nat) (w : Nat),
      srun st l w ≤ max (st w) (dep st l) := by
  intro l
  induction l with
  | nil => intro st w; simp only [srun, List.foldl_nil, dep]; exact Nat.le_max_left _ _
  | cons s r ih =>
      intro st w
      have h1 := ih (sstep st s) w
      have h2 : sstep st s w ≤ max (st w) (tick st s) := by
        simp only [sstep]
        by_cases hw : w ∈ s
        · simp only [if_pos hw]; exact Nat.le_max_right _ _
        · simp only [if_neg hw]; exact Nat.le_max_left _ _
      simp only [srun, List.foldl_cons, dep]
      refine Nat.le_trans h1 (Nat.max_le.mpr ⟨?_, ?_⟩)
      · refine Nat.le_trans h2 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, ?_⟩)
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- **THE CONCATENATION LAW** — a schedule of `l₁ ++ l₂` is the schedule of `l₁` followed by the
    schedule of `l₂` from wherever `l₁` left the machine. -/
private theorem dep_append :
    ∀ (l₁ : List (List Nat)) (st : Nat → Nat) (l₂ : List (List Nat)),
      dep st (l₁ ++ l₂) = max (dep st l₁) (dep (srun st l₁) l₂) := by
  intro l₁
  induction l₁ with
  | nil =>
      intro st l₂
      simp only [List.nil_append, dep, srun, List.foldl_nil]
      exact (Nat.zero_max _).symm
  | cons s r ih =>
      intro st l₂
      simp only [List.cons_append, dep, srun, List.foldl_cons, ih (sstep st s) l₂]
      exact (Nat.max_assoc _ _ _).symm

/-- **★ `A2.R` DEPTH: `depth (a ⨾ b) ≤ depth a + depth b`,** at the level of operation lists. -/
theorem asapDepth_append_le (l₁ l₂ : List (List Nat)) :
    asapDepth (l₁ ++ l₂) ≤ asapDepth l₁ + asapDepth l₂ := by
  simp only [asapDepth, dep_append l₁ (fun _ => 0) l₂]
  have hb : ∀ w, srun (fun _ => 0) l₁ w ≤ (fun _ : Nat => 0) w + dep (fun _ => 0) l₁ := by
    intro w
    have h := srun_le_max l₁ (fun _ => 0) w
    simpa using h
  have hkey := dep_le (dep (fun _ => 0) l₁) l₂ (srun (fun _ => 0) l₁) (fun _ => 0) hb
  refine Nat.max_le.mpr ⟨Nat.le_add_right _ _, ?_⟩
  omega

/-! #### The depth of each constructor -/

private theorem tick_single (st : Nat → Nat) (w : Nat) : tick st [w] = 1 + st w := by
  simp only [tick, List.foldl_cons, List.foldl_nil, Nat.zero_max]

private theorem sstep_single (st : Nat → Nat) (w x : Nat) :
    sstep st [w] x = if x = w then 1 + st w else st x := by
  simp only [sstep, List.mem_singleton, tick_single]

/-- Any single operation occupies exactly one layer. -/
private theorem asapDepth_singleton (s : List Nat) : asapDepth [s] = 1 := by
  simp only [asapDepth, dep, tick, foldl_max_const_zero s 0]
  simp

/-- The one-call depth, unfolded at each leaf. Every one of these is `rfl`: `opSupports` emits
    exactly one operation per reversible leaf, whose support is its declared wires. -/
private theorem circDepth?_X_eq (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.X q) = some (asapDepth [[0 + q.eval env aenv]]) := rfl

private theorem circDepth?_CX_eq (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.CX a b)
      = some (asapDepth [[0 + a.eval env aenv, 0 + b.eval env aenv]]) := rfl

private theorem circDepth?_CCX_eq (a b c : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.CCX a b c)
      = some (asapDepth [[0 + a.eval env aenv, 0 + b.eval env aenv,
                          0 + c.eval env aenv]]) := rfl

/-- **`A1.R` depth: 0.** `skip` emits no operation. -/
theorem skip_R_depth (env : VarEnv) (aenv : ArrEnv) : circDepth? env aenv Circ.skip = some 0 := rfl

/-- **`A3.R` depth: 1 for `X`.** ∀ index expression, ∀ environment. -/
theorem X_R_depth (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.X q) = some 1 := by
  rw [circDepth?_X_eq, asapDepth_singleton]

/-- **`A3.R` depth: 1 for `CX`.** -/
theorem CX_R_depth (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.CX a b) = some 1 := by
  rw [circDepth?_CX_eq, asapDepth_singleton]

/-- **`A3.R` depth: 1 for `CCX`.** -/
theorem CCX_R_depth (a b c : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.CCX a b c) = some 1 := by
  rw [circDepth?_CCX_eq, asapDepth_singleton]

/-- ⚠★★★ **THE CORRECTION OF RECORD, AS A THEOREM — not as a remark.** The shipped
    `Layering.toffoliDepth` cannot state `A3.R`: it returns `0` for `X` and `0` for `CX`, at ∀
    wires, because `stepSched`'s Clifford branch propagates ready-times without occupying a layer.
    `A3.R` demands "depth: 1 each", so the shipped number would REFUTE the spec rather than prove
    it; on a `CCX` the two agree (`1`). Both readings are correct for their own question — Toffoli
    layers, which is what the papers price, versus circuit layers, which is what `A3` asks for —
    and this theorem is the attributable reason a second fold had to exist rather than a rival
    being introduced for taste. -/
theorem toffoliDepth_blind_to_cliffords (a b c : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    FormalRV.Shor.Program.Layering.toffoliDepth env aenv (Circ.X a) = 0
      ∧ FormalRV.Shor.Program.Layering.toffoliDepth env aenv (Circ.CX a b) = 0
      ∧ FormalRV.Shor.Program.Layering.toffoliDepth env aenv (Circ.CCX a b c) = 1
      ∧ circDepth? env aenv (Circ.X a) = some 1
      ∧ circDepth? env aenv (Circ.CCX a b c) = some 1 :=
  ⟨rfl, rfl, rfl, X_R_depth a env aenv, CCX_R_depth a b c env aenv⟩

/-- **★ `A2.R` DEPTH, ON THE LANGUAGE: `≤ depth a + depth b`,** at ABSTRACT `a`, `b`, whenever both
    have a depth at all. -/
theorem circDepth?_seq_le (a b : Circ) (env : VarEnv) (aenv : ArrEnv) (da db : Nat)
    (ha : circDepth? env aenv a = some da) (hb : circDepth? env aenv b = some db) :
    ∃ d, circDepth? env aenv (a ⨾ b) = some d ∧ d ≤ da + db := by
  simp only [circDepth?, Option.map_eq_some_iff] at ha hb ⊢
  obtain ⟨sa, hsa, rfl⟩ := ha
  obtain ⟨sb, hsb, rfl⟩ := hb
  refine ⟨asapDepth ((sa ++ sb).map Prod.snd), ⟨sa ++ sb, ?_, rfl⟩, ?_⟩
  · show (match FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] a,
                FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] b with
          | some x, some y => some (x ++ y)
          | _, _ => none) = _
    rw [hsa, hsb]
  · rw [List.map_append]
    exact asapDepth_append_le _ _

/-! #### ★ THE PARALLELISM OBLIGATION — and the refutation of `A2`'s depth clause

`A2.R` says: "`depth ≤ depth a + depth b`, equality iff supports meet". The `≤` is proved above.
The "iff" is FALSE, and the three theorems below separate the two directions and exhibit the
counterexample. All three are ∀-parametric in the wires. -/

/-- Two single-wire operations in a row: they serialise iff they share the wire. -/
private theorem asapDepth_two_same (w : Nat) : asapDepth [[w], [w]] = 2 := by
  simp only [asapDepth, dep, tick_single, sstep_single]
  simp

private theorem asapDepth_two_diff (w₁ w₂ : Nat) (h : w₂ ≠ w₁) : asapDepth [[w₁], [w₂]] = 1 := by
  simp only [asapDepth, dep, tick_single, sstep_single, if_neg h]
  simp

private theorem circDepth?_seq_X_X_eq (q r : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.X q ⨾ Circ.X r)
      = some (asapDepth [[0 + q.eval env aenv], [0 + r.eval env aenv]]) := rfl

/-- Two `X`s on the SAME wire serialise: depth `2 = 1 + 1`. The supports meet, and equality holds
    — the `⇒` direction of the spec's clause, at this witness. -/
theorem circDepth?_seq_eq_of_meet (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    circDepth? env aenv (Circ.X q ⨾ Circ.X q) = some 2 := by
  rw [circDepth?_seq_X_X_eq, asapDepth_two_same]

/-- **★ THE DISJOINTNESS OBLIGATION.** Two `X`s on DISTINCT wires share a layer: depth `1 < 2`.
    The wire-disjointness is the whole content — this is `B1`'s "parallel H" phenomenon in its
    smallest form, and it is proved at ∀ pair of index expressions with distinct values, not at a
    numeral. -/
theorem circDepth?_seq_lt_of_disjoint (q r : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hqr : q.eval env aenv ≠ r.eval env aenv) :
    circDepth? env aenv (Circ.X q ⨾ Circ.X r) = some 1 := by
  rw [circDepth?_seq_X_X_eq,
    asapDepth_two_diff _ _ (fun h : 0 + r.eval env aenv = 0 + q.eval env aenv => hqr (by omega))]

/-- ⚠★★★ **D-A2-R — "EQUALITY IFF SUPPORTS MEET" IS FALSE.** At ∀ two distinct wires:

      a := X u ⨾ X v ⨾ X u   has depth 2        b := X v   has depth 1
      the supports MEET (`v` is touched by both)   yet   depth (a ⨾ b) = 2 < 3.

    The reason is arithmetic, not a missing lemma: a shared wire is only a serialisation constraint
    if it is BUSY at the join, and here `v` is free in layer 2. So the `⇐` direction of the spec's
    clause is unprovable, and the clause must be weakened to the `≤` proved above. -/
theorem depth_meet_but_strictly_less (u v : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (huv : u.eval env aenv ≠ v.eval env aenv) :
    circDepth? env aenv (Circ.X u ⨾ Circ.X v ⨾ Circ.X u) = some 2
      ∧ circDepth? env aenv (Circ.X v) = some 1
      ∧ circDepth? env aenv ((Circ.X u ⨾ Circ.X v ⨾ Circ.X u) ⨾ Circ.X v) = some 2
      ∧ v.eval env aenv ∈ Circ.wires env aenv (Circ.X u ⨾ Circ.X v ⨾ Circ.X u)
      ∧ v.eval env aenv ∈ Circ.wires env aenv (Circ.X v)
      ∧ (2 : Nat) < 2 + 1 := by
  have hvu : ¬ (0 + v.eval env aenv = 0 + u.eval env aenv) := fun h => huv (by omega)
  have huv' : ¬ (0 + u.eval env aenv = 0 + v.eval env aenv) := fun h => huv (by omega)
  have h3 : circDepth? env aenv (Circ.X u ⨾ Circ.X v ⨾ Circ.X u)
      = some (asapDepth [[0 + u.eval env aenv], [0 + v.eval env aenv],
                         [0 + u.eval env aenv]]) := rfl
  have h4 : circDepth? env aenv ((Circ.X u ⨾ Circ.X v ⨾ Circ.X u) ⨾ Circ.X v)
      = some (asapDepth [[0 + u.eval env aenv], [0 + v.eval env aenv],
                         [0 + u.eval env aenv], [0 + v.eval env aenv]]) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [h3]
    simp only [asapDepth, dep, tick_single, sstep_single, if_neg hvu, if_neg huv']
    simp
  · rw [circDepth?_X_eq, asapDepth_singleton]
  · rw [h4]
    simp only [asapDepth, dep, tick_single, sstep_single, if_neg hvu, if_neg huv']
    simp
  · simp [Circ.wires]
  · simp [Circ.wires]

/-! ### §4.3 SPACE — the wires, and the distinctness that makes the count right

⚠ `space` is a count of DISTINCT wires, so it is exactly where `A3`'s `W` earns its keep: `CX q q`
touches ONE wire, not two. `Nodup` + `length` is that statement without a `eraseDups` detour. -/

theorem skip_R_space (env : VarEnv) (aenv : ArrEnv) : Circ.wires env aenv Circ.skip = [] := rfl

theorem X_R_space (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    Circ.wires env aenv (Circ.X q) = [q.eval env aenv]
      ∧ (Circ.wires env aenv (Circ.X q)).Nodup
      ∧ (Circ.wires env aenv (Circ.X q)).length = 1 :=
  ⟨rfl, by simp [Circ.wires], rfl⟩

/-- `CX` occupies TWO wires — **given `a ≠ b`.** -/
theorem CX_R_space (a b : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hab : a.eval env aenv ≠ b.eval env aenv) :
    Circ.wires env aenv (Circ.CX a b) = [a.eval env aenv, b.eval env aenv]
      ∧ (Circ.wires env aenv (Circ.CX a b)).Nodup
      ∧ (Circ.wires env aenv (Circ.CX a b)).length = 2 :=
  ⟨rfl, by simp [Circ.wires, hab], rfl⟩

/-- `CCX` occupies THREE wires — **given pairwise distinctness.** -/
theorem CCX_R_space (a b c : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hab : a.eval env aenv ≠ b.eval env aenv) (hac : a.eval env aenv ≠ c.eval env aenv)
    (hbc : b.eval env aenv ≠ c.eval env aenv) :
    Circ.wires env aenv (Circ.CCX a b c)
        = [a.eval env aenv, b.eval env aenv, c.eval env aenv]
      ∧ (Circ.wires env aenv (Circ.CCX a b c)).Nodup
      ∧ (Circ.wires env aenv (Circ.CCX a b c)).length = 3 :=
  ⟨rfl, by simp [Circ.wires, hab, hac, hbc], rfl⟩

/-- ⚠ **THE SPACE CLAIM IS FALSE AT `a = b`** — the footprint is one wire, so a caller who budgeted
    two has budgeted for a circuit that is not this one. REUSE: `Circ.wires_seq` and friends are
    `WiresFootprint.lean`'s. -/
theorem CX_R_space_false_at_self (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    ¬ (Circ.wires env aenv (Circ.CX q q)).Nodup := by
  simp [Circ.wires]

/-- **`A2.R` space: the UNION.** REUSE: `Circ.wires_seq` (`WiresFootprint.lean`). -/
theorem seq_R_space (a b : Circ) (env : VarEnv) (aenv : ArrEnv) (w : Nat) :
    w ∈ Circ.wires env aenv (a ⨾ b)
      ↔ w ∈ Circ.wires env aenv a ∨ w ∈ Circ.wires env aenv b := by
  rw [Circ.wires_seq, List.mem_append]

/-! ############################################################################################
    ## §5. NON-VACUITY — a state each gadget MOVES, and a configuration where the spec is FALSE.
    ############################################################################################ -/

/-- **★ `A3.N` MOVES: `|0…0⟩ ↦ |0…1_q…0⟩`.** The `X` C-spec's output state is DIFFERENT from its
    input, at ∀ `dim`, ∀ in-range wire, ∀ input — so `X_S` is not a theorem about the identity
    channel. -/
theorem X_moves {dim : Nat} (hd : 0 < dim) (q : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (hq : off + q.eval env aenv < dim)
    (bits : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 1) env (Circ.X q)).toBaseCom aenv dim env off = some C
        ∧ c_eval C (pureOf dim bits) ≠ pureOf dim bits := by
  obtain ⟨C, hC, hact⟩ := X_S hd q env off genv aenv f hq bits
  exact ⟨C, hC, by rw [hact]; exact pureOf_ne_of_flip hq bits⟩

/-- **★ `A1.N` — `skip`'s content is the PAIR.** Its own action is vacuous by design; what makes
    the specification non-empty is that the unit law it satisfies is FALSE syntactically and TRUE
    semantically. Both halves, in one statement, at an ABSTRACT `a`. -/
theorem skip_N_pair {dim : Nat} (hd : 0 < dim) (a : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (ua : BaseUCom dim)
    (ha : circUnitary? dim a env off genv aenv f = some ua) :
    (Circ.skip ⨾ a) ≠ a
      ∧ ∃ C C' : BaseCom dim,
          (elabAt genv aenv (f + 1) env (Circ.skip ⨾ a)).toBaseCom aenv dim env off = some C
            ∧ (elabAt genv aenv f env a).toBaseCom aenv dim env off = some C'
            ∧ ∀ ρ : DensityMat dim, c_eval C ρ = c_eval C' ρ :=
  ⟨seq_skip_left_ne a, seq_skip_left_S hd a env off genv aenv f ua ha⟩

/-- ⚠★★★ **`A3.N` FALSE AT — `a = b` in `CX`, ATTRIBUTABLY.** On one and the same term, at ∀ wire:

  * the C-spec's hypothesis `hab` FAILS (`q ≠ q` is false), so `CX_S` does not apply;
  * the realised permutation is a RESET, not the claimed `|x⟩ ↦ |x ⊕ x_q · e_q⟩` (which would be
    the identity on the target wire);
  * the gate is consequently NOT self-inverse, while it is self-inverse whenever `a ≠ b`;
  * and the repo's own reversibility predicate ACCEPTS it anyway (D-A3-N).

  The rejection is attributable to the coincidence of the two wires and to nothing else: the same
  four clauses hold for `CX a b` with `a ≠ b`, with the third one reversed. -/
theorem CX_N_false_at_self (q : Nat) (f : Nat → Bool) (hf : f q = true) (qe : GExpr) :
    Gate.applyNat (Gate.CX q q) f = update f q false
      ∧ Gate.applyNat (Gate.CX q q) (Gate.applyNat (Gate.CX q q) f) ≠ f
      ∧ Circ.reverseOk (Circ.CX qe qe) = true
      ∧ ∀ a b : Nat, a ≠ b → Gate.applyNat (Gate.CX a b) (Gate.applyNat (Gate.CX a b) f) = f :=
  ⟨CX_self_resets q f, CX_self_not_involutive q f hf, reverseOk_CX_self qe,
    fun a b hab => CX_involutive a b hab f⟩

/-- ⚠★★ **THE ENTRY POINT IS NOT VACUOUSLY TOTAL.** `circUnitary?` refuses an un-inlined `call`,
    so none of §3's `∃ C` statements can be satisfied by a lowering that quietly emitted nothing.

    ★ Stated at FUEL `f + 2`, not at fuel `0`: at zero fuel elaboration is the identity and every
    program is un-elaborated, so a `none` there would prove nothing. Here the good operand really
    is elaborated and the composite is STILL `none` — the bad operand is not carried by the good
    one. The empty gadget library is what makes the call unresolvable (`Elab.elab_call_unknown`:
    an unknown name elaborates to itself, silently). -/
theorem seq_call_eq_none {dim : Nat} (q : GExpr) (n : String) (args : List GExpr) (env : VarEnv)
    (off : Nat) (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.X q ⨾ Circ.call n args MapExpr.idM) env off [] aenv (f + 2) = none := by
  rw [circUnitary?_eq, elab_seq, elab_X, elab_call_unknown [] aenv f env rfl]
  rfl

/-- ⚠★★ **AND THE COST WALK REFUSES IT TOO** — the resource path has the same non-vacuity, so a
    `seq` containing an un-costable operand can never report the cost of its good half. -/
theorem seq_call_cost_none (q : GExpr) (n : String) (args : List GExpr) (env : VarEnv)
    (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.X q ⨾ Circ.call n args MapExpr.idM) = none := rfl

/-! ############################################################################################
    ## §6. WHAT IS AND IS NOT CLOSED

    * **CLOSED — `A1`, `A2`, `A3`,** `W`/`S`/`A`/`R`/`N`, ∀-parametric, on the canonical path.
      `A` is `none borrowed` for all three constructors: no theorem above introduces a workspace
      wire, and `Circ.wires` of each leaf (§4.3) is exactly its declared operands, so there is no
      wire to return to `|0⟩`. That is `none` in the spec's sense, stated rather than omitted.

    * **CLOSED — the depth entry point for the reversible fragment.** `circDepth?` is the ASAP
      depth over `Layering.opSupports`, with the concatenation bound proved at abstract operation
      lists (`asapDepth_append_le`), so it applies to every gadget, not to these five constructors.

    * **NOT CLOSED — `asapDepth` is not proved MINIMAL.** Every depth theorem above is an exact
      statement about the ASAP number; that no wire-disjoint layering of the same gate list is
      shorter is a standard greedy-scheduling fact and is not proved here. It would need a
      `ValidLayering` predicate (a layer list whose concatenation is the gate list and whose layers
      are pairwise wire-disjoint) plus a lower-bound induction. Nothing above depends on it: the
      `≤` composition law, the `= 1` leaves and the D-A2-R refutation are all statements about the
      same defined quantity on both sides.

    * **NOT CLOSED — depth under REORDERING.** ASAP schedules a FIXED gate order. Two gates on
      disjoint wires commute, so a compiler that reorders can beat these numbers; `circDepth?` is
      the depth of the circuit AS WRITTEN, which is the object the R-spec prices. Proving the
      reordering bound needs a commutation theorem on `BaseCom`, which is a Layer-2 fact and does
      not exist in the tree.

    * **NOT CLOSED — `space` as a NUMBER for composites.** §4.3 gives the union law for `seq` and
      exact `Nodup`/`length` for the leaves. A cardinality for a composite needs
      `(wires a ++ wires b).eraseDups.length`, i.e. an inclusion-exclusion rule the repo does not
      have; `G1`'s ancilla-reuse claim is the same missing rule, and `SPECS.md` says so.

    * **PATH GAP (unchanged by this exercise) — `Circ.ctrl` over a `CCX`.** `Gate.ctrlBy` has no
      three-control gate, so `toBaseCom` refuses it. Nothing here needs it; recorded because a
      reader may expect `A3` to compose with `D1`.
    ############################################################################################ -/

end FormalRV.QParam.ExA

/-! ## §7. Verifier gate -/

#verify_clean FormalRV.QParam.ExA.seq_skip_left_ne
#verify_clean FormalRV.QParam.ExA.seq_skip_right_ne
#verify_clean FormalRV.QParam.ExA.elab_seq_skip_left
#verify_clean FormalRV.QParam.ExA.elab_seq_skip_left_ne
#verify_clean FormalRV.QParam.ExA.elab_CX_lit_distinct
#verify_clean FormalRV.QParam.ExA.elab_CCX_lit_distinct
#verify_clean FormalRV.QParam.ExA.reverseOk_CX_self
#verify_clean FormalRV.QParam.ExA.reverseOk_CCX_self
#verify_clean FormalRV.QParam.ExA.c_eval_embedU_toUCom_pureOf
#verify_clean FormalRV.QParam.ExA.X_target
#verify_clean FormalRV.QParam.ExA.CX_target
#verify_clean FormalRV.QParam.ExA.CCX_target
#verify_clean FormalRV.QParam.ExA.cskip_target
#verify_clean FormalRV.QParam.ExA.uc_eval_seq_target
#verify_clean FormalRV.QParam.ExA.c_eval_useq_target
#verify_clean FormalRV.QParam.ExA.uc_eval_SKIP_left
#verify_clean FormalRV.QParam.ExA.uc_eval_SKIP_right
#verify_clean FormalRV.QParam.ExA.CX_involutive
#verify_clean FormalRV.QParam.ExA.CX_self_resets
#verify_clean FormalRV.QParam.ExA.CX_self_not_involutive
#verify_clean FormalRV.QParam.ExA.CCX_control_eq_target_resets
#verify_clean FormalRV.QParam.ExA.f_to_vec_ne_of_flip
#verify_clean FormalRV.QParam.ExA.pureOf_ne_of_flip
#verify_clean FormalRV.QParam.ExA.circUnitary?_skip
#verify_clean FormalRV.QParam.ExA.circUnitary?_X
#verify_clean FormalRV.QParam.ExA.circUnitary?_CX
#verify_clean FormalRV.QParam.ExA.circUnitary?_CCX
#verify_clean FormalRV.QParam.ExA.circUnitary?_seq
#verify_clean FormalRV.QParam.ExA.skip_S
#verify_clean FormalRV.QParam.ExA.X_S
#verify_clean FormalRV.QParam.ExA.CX_S
#verify_clean FormalRV.QParam.ExA.CCX_S
#verify_clean FormalRV.QParam.ExA.seq_S
#verify_clean FormalRV.QParam.ExA.seq_skip_left_S
#verify_clean FormalRV.QParam.ExA.seq_skip_right_S
#verify_clean FormalRV.QParam.ExA.seq_X_X_identity
#verify_clean FormalRV.QParam.ExA.skip_R_count
#verify_clean FormalRV.QParam.ExA.X_R_count
#verify_clean FormalRV.QParam.ExA.CX_R_count
#verify_clean FormalRV.QParam.ExA.CCX_R_count
#verify_clean FormalRV.QParam.ExA.seq_R_count
#verify_clean FormalRV.QParam.ExA.R_count_symbolic
#verify_clean FormalRV.QParam.ExA.asapDepth_append_le
#verify_clean FormalRV.QParam.ExA.toffoliDepth_blind_to_cliffords
#verify_clean FormalRV.QParam.ExA.skip_R_depth
#verify_clean FormalRV.QParam.ExA.X_R_depth
#verify_clean FormalRV.QParam.ExA.CX_R_depth
#verify_clean FormalRV.QParam.ExA.CCX_R_depth
#verify_clean FormalRV.QParam.ExA.circDepth?_seq_le
#verify_clean FormalRV.QParam.ExA.circDepth?_seq_eq_of_meet
#verify_clean FormalRV.QParam.ExA.circDepth?_seq_lt_of_disjoint
#verify_clean FormalRV.QParam.ExA.depth_meet_but_strictly_less
#verify_clean FormalRV.QParam.ExA.skip_R_space
#verify_clean FormalRV.QParam.ExA.X_R_space
#verify_clean FormalRV.QParam.ExA.CX_R_space
#verify_clean FormalRV.QParam.ExA.CCX_R_space
#verify_clean FormalRV.QParam.ExA.CX_R_space_false_at_self
#verify_clean FormalRV.QParam.ExA.seq_R_space
#verify_clean FormalRV.QParam.ExA.X_moves
#verify_clean FormalRV.QParam.ExA.skip_N_pair
#verify_clean FormalRV.QParam.ExA.CX_N_false_at_self
#verify_clean FormalRV.QParam.ExA.seq_call_eq_none
#verify_clean FormalRV.QParam.ExA.seq_call_cost_none
