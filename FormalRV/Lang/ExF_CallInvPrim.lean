/-
  FormalRV.Lang.ExF_CallInvPrim — EXERCISE F of `FormalRV/Lang/SPECS.md`:
  **`call` (F1), `inv` (F2), `prim` (F3)** — the three constructors that are not gates.

  ════════════════════════════════════════════════════════════════════════════════════════════
  THE CONTRACT (`SPECS.md` §F1/§F2/§F3), AND WHAT THIS FILE PROVES OF IT
  ════════════════════════════════════════════════════════════════════════════════════════════

  **F1 `call`.**
  W  three conditions — capture-freedom, arity, call resolution.  All three are proved in
     `Ex5_CallCapture.lean` and are CITED, not restated (§A).  W(iii) is CONSUMED here: §A.2
     turns it into a new defect.
  S  `elab (call f args) = elab ((body f)[params ↦ args])` — `Elab.elab_call`, lifted to the
     canonical path by `circUnitary?_call` (§C.2): a call and its inlining have the SAME one-call
     extraction — as `Option (BaseUCom dim)`, so including "both `none`" — at every `dim`, offset
     and environment.
  A  "clean if the callee is" — `call_transports_every_property` (§C.2): elaboration IDENTIFIES
     the two circuits, so EVERY property of the elaborate transfers.  Stated at an abstract `P`.
  R  `cost?_elab_call` (§D.5), a corollary of the same transport.
  N  §A.2 (the residue is caught by `isGround`), §E.

  **F2 `inv`.**  ★ the load-bearing exercise.
  W  `Circ.reverseOk` is the language's guard and it is BOTH not consulted (§A.1) and too weak —
     it accepts `CX q q` (`reverseOk_accepts_CX_on_one_wire`).  `SelfInv` (§C) is what the C-spec
     needs; `revCostOk` (§D.3) is what the R-spec needs; §E.2 shows the three disagree.
  S  `inv_then_forward_is_identity` (§C): on the canonical path, `elab (inv g ⨾ g)` lowers to a
     command whose density channel is the IDENTITY on every density operator — ∀ g in the
     fragment, ∀ dim, ∀ offset, ∀ env, ∀ fuel ≥ depth g.  The fuel split of the two copies is
     `Ex4.elab_inv_seq_fuel_split`; saturation is what closes it.
  A  none borrowed — `Circ.reverse` allocates nothing, and the fragment `SelfInv` contains no
     measurement and no ancilla protocol.  Explicitly `none`, not omitted.
  R  ★★★ `costN?_reverse` (§D.4): **`cost (reverse c) = cost c`**, ∀-parametric, WITH LOOPS
     INTACT (not unrolled), under side conditions that §D.6 refutes the theorem without.  This is
     the theorem `SPECS.md` §F2 records as not existing, and `costN?_inv_arm` states the repair it
     licenses.  ★ **THAT REPAIR LANDED 2026-08-16**: `Circ.costN?`'s `.inv` arm is now
     `if b.revCostOk then b.costN? n env aenv else none` (`GateLang.lean` §9), with `Circ.costSymN`
     and `Layering.opSupports` moved in lockstep.  §D.6's refutation moved one level up
     (`costN?_reverse_fails_at_nested_inv`); `costN?_reverse_agrees_at_one_inv` is the new
     positive.  ⚠ It also falsified `costN?_substE_one` at `.inv` — see that theorem's docstring.
  N  §D.6 (two attributable refutations), §E.

  **F3 `prim`.**  ⚠ EXPECTED PATH GAP — confirmed, and localised to ONE arrow.
  W  the name resolves in a primitive dictionary.  ⚠ **THERE IS NO DICTIONARY**, so W is not
     merely unproved, it is unstatable.
  S  `circUnitary?_prim` (§C.3): the canonical path returns `none` at EVERY dim, fuel, offset and
     environment.  `Circ.toBaseCom` REFUSES `.prim` (`GateLangLower.lean:151`) — correctly, since
     emitting nothing would read as the identity.
  A  per primitive — unstatable for the same reason.
  R  `cost?_elab_prim` (§D.5): `none` at every fuel.  `Circ.costN?` refuses `.prim` by design.
  N  §A.3 is the sharp one: `inv (prim n args)` elaborates to `prim n args` — the FORWARD
     primitive — and unlike §A.2 the residue IS ground, so no groundness check sees it.

  ════════════════════════════════════════════════════════════════════════════════════════════
  THE PATH  (NORM.md §1; no legacy rail occurs in this file)
  ════════════════════════════════════════════════════════════════════════════════════════════

      Circ --[elab = Circ.instantiate, via Lang.elabAt]--> Circ --[lower = Circ.toBaseCom]-->
        BaseCom --[Lang.comUnitary]--> BaseUCom --[uc_eval / c_eval]--> matrix

  Correctness uses `Lang.circUnitary?` and `Lang.comUnitary` (`Lang/Unitary.lean`); resource uses
  `Circ.costN?` on the elaborate.  The two share only `elabAt`.  No `denote`, no `applyNat`, no
  `dSem`, no `runAt`, no `toGate`, no `toBaseCom!`, no `flatC`, no `nd_eval` — the only mentions of
  those names in this file are inside prose, naming what is NOT used.

  ════════════════════════════════════════════════════════════════════════════════════════════
  STRUCTURE (mandated): §A Layer 1 (`Circ = Circ`) · §B Layer 2 (target only, no `Circ`) ·
  §C composition (the C-spec) · §D resource (the R-spec, independent path) · §E non-vacuity.
  §A and §B share no vocabulary; that separation is the design under test.

  No `sorry`, no `admit`, no `decide`, no `native_decide`, no new axiom.  Concrete values appear
  only in §E.3, in a `#guard` column marked UNTRUSTED.
-/
import FormalRV.Lang.Unitary
import FormalRV.Lang.Ex5_CallCapture
import FormalRV.Verifier.ProofGate

namespace FormalRV.Lang.ExF

open FormalRV.Shor.Program.GateLang
open FormalRV.Lang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Contract.CircIR (eval_var_here eval_var_skip eval_subst eval_subst_pred)
open FormalRV.Lang.Ex5 (binders eval_cons_notFree)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! # §A. LAYER 1 — PURE STRUCTURE (`Circ = Circ`)

⚠ No matrix, no state, no ket, no `BaseCom` occurs in §A.  Everything here is an equation between
`Circ` terms, or a `Bool` read off one.

## What is CITED rather than restated (SPEC_NORM rule 4: one gadget, one spec, one place)

* **F1's S rule** — `elab (call f args) = elab ((body f)[params ↦ args])` is `Elab.elab_call`
  (`FormalRV/Lang/Elab.lean:200`), used verbatim in §C.
* **F1's W(i) capture-freedom, W(ii) arity, W(iii) call resolution** — all three are proved in
  `FormalRV/Lang/Ex5_CallCapture.lean`: the capture witness at §3 (`cap_diverges`), the general
  substitution theorem at §4c (`elab_substE_lit`), the arity truncation at §6
  (`arity_short_reads_caller`, `unbound_formal_reads_caller`, `arity_of_callsWellFormed`), and the
  unknown-name defect at §5 (`unknown_call_defeats_capture_freedom`).  This file does not restate
  them; it consumes W(iii) below and lifts the S rule to the canonical path in §C.
* **F2's S rule** — `elab (inv b) = reverse (elab b)` is `Elab.elab_inv`
  (`FormalRV/Lang/Elab.lean:189`); the FUEL SPLIT of `inv g ⨾ g` and its repair are
  `Ex4.elab_inv_seq_fuel_split` / `Ex4.elab_inv_seq_saturated`
  (`FormalRV/Lang/Ex4_CtrlInvEmbed.lean:480,487`), and `Ex4.reverse_involutive_on_ground`.
* **F3's S rule** — `elab (prim n args)` literalises the arguments and keeps the node,
  `Elab.elab_prim` (`FormalRV/Lang/Elab.lean:134`).

## What is NEW here

The three constructors of this exercise INTERACT, and the interaction is where the language is
silent.  `Circ.reverse` cannot descend into a `call` or a `prim` — it returns them UNCHANGED — so
an `inv` wrapped around either elaborates to the FORWARD object.  `Circ.reverseOk` is the guard
that knows this, and `Circ.instantiate` never consults it. -/

/-! ## §A.1 — `Circ.reverse` RETURNS FOUR CONSTRUCTORS UNCHANGED, AND `reverseOk` KNOWS IT -/

/-- **★ THE `W` GUARD OF F2 EXISTS, IS CORRECT, AND IS NEVER CONSULTED.**

`Circ.reverseOk` refuses exactly the four constructors whose structural reverse is not their
inverse — and for each of them `Circ.reverse` is the IDENTITY, so reversing returns the FORWARD
circuit.  `Circ.instantiate`'s `.inv` arm calls `Circ.reverse` unconditionally.

Read the four rows: a phase rotation whose inverse is the CONJUGATE phase (this is the one that
makes an `inv`-built inverse QFT wrong), an irreversible measurement, an opaque named primitive
whose inverse is a DIFFERENT name, and an un-inlined call.  ∀ abstract indices, ∀ name, ∀ args. -/
theorem reverseOk_refuses_what_reverse_returns_unchanged
    (q k c : GExpr) (n : String) (args : List GExpr) :
    (Circ.reverseOk (.Rz q k) = false ∧ Circ.reverse (.Rz q k) = .Rz q k)
      ∧ (Circ.reverseOk (.measure q c) = false ∧ Circ.reverse (.measure q c) = .measure q c)
      ∧ (Circ.reverseOk (.prim n args) = false ∧ Circ.reverse (.prim n args) = .prim n args)
      ∧ (Circ.reverseOk (.call n args MapExpr.idM) = false ∧ Circ.reverse (.call n args MapExpr.idM) = .call n args MapExpr.idM) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- ⚠ **AND THE GUARD IS TOO WEAK IN THE OTHER DIRECTION**: it ACCEPTS `CX q q`, which is not
self-inverse — it resets the target wire.  So `reverseOk` is neither necessary nor sufficient for
"`inv g ⨾ g` is the identity"; §C's `SelfInv` is what the C-spec actually needs, and §E.2 shows the
two disagree on exactly this circuit. -/
theorem reverseOk_accepts_CX_on_one_wire (q : GExpr) : Circ.reverseOk (.CX q q) = true := rfl

/-! ## §A.2 — F1 × F2: AN `inv` AROUND AN UNRESOLVED CALL IS THE FORWARD GADGET -/

/-- **★★ NEW DEFECT — AT EVERY FUEL.**  If the gadget name does not resolve, `elabAt` returns the
call ITSELF (`Elab.elab_call_unknown`, F1's W(iii)), and `Circ.reverse` cannot descend into a call,
so `inv (call f args)` elaborates to `call f args` — the FORWARD gadget — for EVERY fuel.

This is F1's third well-formedness condition turning into a WRONG-DIRECTION circuit rather than a
missing one, which no `hasCall` audit of the SOURCE can see: the source contains an `inv`. -/
theorem elab_inv_unknown_call_is_the_forward_call (genv : GadgetEnv) (aenv : ArrEnv)
    (env : VarEnv) {n : String} (h : genv.find n = none) (args : List GExpr) (f : Nat) :
    elabAt genv aenv (f + 2) env (.inv (.call n args MapExpr.idM)) = .call n args MapExpr.idM := by
  show Circ.reverse (elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)) = _
  rw [elab_call_unknown genv aenv f env h args]
  rfl

/-- **AND EVEN A RESOLVABLE CALL FAILS AT THE DEFAULT FUEL.**  `depth (.inv (.call n args)) = 2`,
so `circUnitary?`'s default `fuel := depth c` elaborates the callee body at fuel 0 — where
elaboration is the identity (`Elab.elab_fuel_zero`).  At fuel 1 the reverse therefore sees an
un-inlined call and returns it: the elaborated program is the FORWARD gadget again.  ∀ n, ∀ args,
∀ genv — resolvable or not. -/
theorem elab_inv_call_at_fuel_one (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (n : String)
    (args : List GExpr) :
    elabAt genv aenv 1 env (.inv (.call n args MapExpr.idM)) = .call n args MapExpr.idM := rfl

/-- …and this one IS detectable — by the check that already exists.  `Elab.ground_of_elab` says a
call-free program elaborated at enough fuel is `isGround`; the residue above is not.  So the repair
is not new machinery, it is CONSULTING `isGround` on the elaborate. -/
theorem elab_inv_call_residue_is_not_ground (n : String) (args : List GExpr) :
    isGround (Circ.call n args MapExpr.idM) = false ∧ (Circ.call n args MapExpr.idM).hasCall = true :=
  ⟨rfl, rfl⟩

/-! ## §A.3 — F3 × F2: AN `inv` AROUND A `prim` IS THE FORWARD PRIMITIVE -/

/-- **★★ NEW DEFECT.**  `Circ.reverse (.prim n args) = .prim n args`, so `inv (prim n args)` and
`prim n args` elaborate to the SAME ground circuit — at every fuel above 1.  The inverse of
`prim "QFTinv" [m]` is `prim "QFTinv" [m]`.

`Circ.reverseOk` refuses `prim` for exactly this reason (its docstring: *"the inverse of a named
unitary is a DIFFERENT named unitary, not the same one"*), and nothing on the path asks it.  Unlike
§A.2 this residue IS ground (`isGround (.prim _ args) = args.all isLitE`), so no groundness check
catches it either — it is caught only by `reverseOk`, the guard nobody calls. -/
theorem elab_inv_prim_is_the_forward_prim (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv)
    (n : String) (args : List GExpr) (f : Nat) :
    elabAt genv aenv (f + 2) env (.inv (.prim n args))
      = elabAt genv aenv (f + 1) env (.prim n args) := rfl

theorem elab_inv_prim_residue_is_ground (n : String) (args : List GExpr) (aenv : ArrEnv)
    (env : VarEnv) :
    isGround (elabAt [] aenv 1 env (.prim n args)) = true := by
  show (List.map (fun e => GExpr.lit (e.eval env aenv)) args).all isLitE = true
  induction args with
  | nil => rfl
  | cons a t ih => simpa only [List.map_cons, List.all_cons, isLitE_lit, Bool.true_and] using ih

/-! # §B. LAYER 2 — THE TARGET ONLY

⚠ `Circ` does not occur in §B.  Every statement here is about `BaseUCom` matrices; the section
would still typecheck if the language did not exist. -/

/-- **THE LAYER-2 OBLIGATION.** Running `ur` and then `uf` is the identity operator.

Order: `Com.useq a b` runs `a` first, and `uc_eval (UCom.seq a b) = uc_eval b * uc_eval a`
(`uc_eval_seq_mul`), so "first the inverse, then the forward pass" is `uc_eval uf * uc_eval ur`. -/
def Cancels {dim : Nat} (ur uf : BaseUCom dim) : Prop :=
  uc_eval uf * uc_eval ur = (1 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)

theorem cancels_SKIP {dim : Nat} (hd : 0 < dim) :
    Cancels (BaseUCom.SKIP : BaseUCom dim) BaseUCom.SKIP := by
  show uc_eval (BaseUCom.SKIP : BaseUCom dim) * uc_eval (BaseUCom.SKIP : BaseUCom dim) = 1
  rw [uc_eval_SKIP_eq_one hd, Matrix.one_mul]

theorem cancels_X {dim : Nat} (n : Nat) (h : n < dim) :
    Cancels (BaseUCom.X n : BaseUCom dim) (BaseUCom.X n) := X_X_eq_one dim n h

theorem cancels_H {dim : Nat} (n : Nat) (h : n < dim) :
    Cancels (BaseUCom.H n : BaseUCom dim) (BaseUCom.H n) := H_H_eq_one dim n h

/-- ⚠ The control/target disjointness is LOAD-BEARING, and it is a hypothesis of the target's own
lemma, not an invention of this file. -/
theorem cancels_CNOT {dim : Nat} (i j : Nat) (hi : i < dim) (hj : j < dim) (hij : i ≠ j) :
    Cancels (BaseUCom.CNOT i j : BaseUCom dim) (BaseUCom.CNOT i j) :=
  CNOT_CNOT_eq_one dim i j hi hj hij

theorem cancels_CCX {dim : Nat} (a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Cancels (BaseUCom.CCX a b c : BaseUCom dim) (BaseUCom.CCX a b c) :=
  CCX_CCX_eq_one dim a b c ha hb hc hab hac hbc

/-- **THE COMPOSITIONAL RULE — and note the ARGUMENT ORDER FLIPS.** This is the target-side image
of `Circ.reverse`'s `seq` arm (`reverse (a ⨾ b) = reverse b ⨾ reverse a`). -/
theorem cancels_seq {dim : Nat} {ar af br bf : BaseUCom dim}
    (ha : Cancels ar af) (hb : Cancels br bf) :
    Cancels (UCom.seq br ar) (UCom.seq af bf) := by
  show uc_eval bf * uc_eval af * (uc_eval ar * uc_eval br) = 1
  calc uc_eval bf * uc_eval af * (uc_eval ar * uc_eval br)
      = uc_eval bf * (uc_eval af * uc_eval ar) * uc_eval br := by
        simp only [Matrix.mul_assoc]
    _ = uc_eval bf * uc_eval br := by rw [ha, Matrix.mul_one]
    _ = 1 := hb

/-- A pair one of whose halves is the ZERO matrix can never cancel. -/
theorem not_cancels_of_zero {dim : Nat} {ur uf : BaseUCom dim}
    (h : uc_eval uf = 0) : ¬ Cancels ur uf := by
  intro hc
  have h0 : (0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) = 1 := by
    rw [← hc, h, Matrix.zero_mul]
  have hpos : 0 < 2 ^ dim := Nat.two_pow_pos dim
  have := congrFun (congrFun h0 ⟨0, hpos⟩) ⟨0, hpos⟩
  rw [Matrix.zero_apply, Matrix.one_apply_eq] at this
  exact zero_ne_one this

/-- **NEGATIVE CONTROL — the band condition `n < dim` is LOAD-BEARING.** Off the register, `pad_u`
returns the ZERO matrix, so an `X` on an out-of-range wire is not self-inverse; it is not even
invertible. This is why `cancels_X` carries `h : n < dim` and why the C-spec below has to thread a
wire bound through the whole induction. -/
theorem not_cancels_X_out_of_band {dim : Nat} (n : Nat) (h : dim ≤ n) :
    ¬ Cancels (BaseUCom.X n : BaseUCom dim) (BaseUCom.X n) :=
  not_cancels_of_zero (by
    show pad_u dim n (rotation Real.pi 0 Real.pi) = 0
    exact pad_u_ill_typed _ h)

/-! # §C. COMPOSITION — THE C-SPEC

§A is `Circ = Circ`; §B is matrices.  §C is the only place they meet, and they meet on the
canonical path: `elab` (`Circ.instantiate`) then `lower` (`Circ.toBaseCom`) then the extractor. -/

/-- **THE W CONDITION OF F2, MADE EXPLICIT.**  `Circ.reverseOk` is the language's own guard, and it
is NOT enough: it says nothing about wire distinctness or about the band.  `SelfInv` adds exactly
what §B's leaf rules require, with `off` threaded through `embed` the way `toBaseCom` threads it. -/
def SelfInv (dim : Nat) (env : VarEnv) (aenv : ArrEnv) : Circ → Nat → Prop
  | .skip, _ => True
  | .X q, off => off + q.eval env aenv < dim
  | .H q, off => off + q.eval env aenv < dim
  | .CX a b, off =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
        ∧ off + a.eval env aenv ≠ off + b.eval env aenv
  | .CCX a b c, off =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim ∧ off + c.eval env aenv < dim
        ∧ off + a.eval env aenv ≠ off + b.eval env aenv
        ∧ off + a.eval env aenv ≠ off + c.eval env aenv
        ∧ off + b.eval env aenv ≠ off + c.eval env aenv
  | .seq a b, off => SelfInv dim env aenv a off ∧ SelfInv dim env aenv b off
  | .embed o b, off => SelfInv dim env aenv b (off + o.eval env aenv)
  | _, _ => False

/-- **★★★ THE BRIDGE.**  On the `SelfInv` fragment the reversed circuit and the circuit BOTH lower,
BOTH extract, and their extracts CANCEL.  ∀ abstract circuit, ∀ abstract offset, ∀ environment. -/
theorem selfInv_cancels {dim : Nat} (hd : 0 < dim) (env : VarEnv) (aenv : ArrEnv) :
    ∀ (c : Circ) (off : Nat), SelfInv dim env aenv c off →
      ∃ (Cr Cf : BaseCom dim) (ur uf : BaseUCom dim),
          (Circ.reverse c).toBaseCom aenv dim env off = some Cr
        ∧ c.toBaseCom aenv dim env off = some Cf
        ∧ comUnitary Cr = some ur ∧ comUnitary Cf = some uf ∧ Cancels ur uf := by
  intro c
  induction c with
  | skip =>
      intro off _
      exact ⟨Com.cskip, Com.cskip, BaseUCom.SKIP, BaseUCom.SKIP, rfl, rfl, rfl, rfl, cancels_SKIP hd⟩
  | X q =>
      intro off h
      exact ⟨_, _, BaseUCom.X (off + q.eval env aenv), BaseUCom.X (off + q.eval env aenv),
        rfl, rfl, rfl, rfl, cancels_X _ h⟩
  | H q =>
      intro off h
      exact ⟨_, _, BaseUCom.H (off + q.eval env aenv), BaseUCom.H (off + q.eval env aenv),
        rfl, rfl, rfl, rfl, cancels_H _ h⟩
  | CX a b =>
      intro off h
      exact ⟨_, _, BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv),
        BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv), rfl, rfl, rfl, rfl,
        cancels_CNOT _ _ h.1 h.2.1 h.2.2⟩
  | CCX a b c =>
      intro off h
      exact ⟨_, _, BaseUCom.CCX (off + a.eval env aenv) (off + b.eval env aenv)
          (off + c.eval env aenv),
        BaseUCom.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv),
        rfl, rfl, rfl, rfl,
        cancels_CCX _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
  | seq a b iha ihb =>
      intro off h
      obtain ⟨Cra, Cfa, ura, ufa, hra, hfa, hura, hufa, hca⟩ := iha off h.1
      obtain ⟨Crb, Cfb, urb, ufb, hrb, hfb, hurb, hufb, hcb⟩ := ihb off h.2
      refine ⟨Com.useq Crb Cra, Com.useq Cfa Cfb, UCom.seq urb ura, UCom.seq ufa ufb, ?_, ?_,
        comUnitary_useq hurb hura, comUnitary_useq hufa hufb, cancels_seq hca hcb⟩
      · show (match (Circ.reverse b).toBaseCom aenv dim env off,
                    (Circ.reverse a).toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [hrb, hra]
      · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [hfa, hfb]
  | embed o b ih =>
      intro off h
      obtain ⟨Cr, Cf, ur, uf, hr, hf, hur, huf, hc⟩ := ih (off + o.eval env aenv) h
      exact ⟨Cr, Cf, ur, uf, hr, hf, hur, huf, hc⟩
  | Rz _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | measure _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | prim _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | call _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | inv _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | cif _ _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | ctrl _ _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | ite _ _ _ _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | forRange _ _ _ _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | forRangeH _ _ _ _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)
  | forRangeDown _ _ _ _ => intro off h; exact absurd h (by simp only [SelfInv]; exact not_false)

/-- **★★★★★ THE C-SPEC OF F2 — `inv g ⨾ g` IS THE IDENTITY, ON THE CANONICAL PATH.**

    elab (inv g ⨾ g)  →  lower  →  the identity CHANNEL, on every density operator.

∀ abstract `g` in the fragment, ∀ dim, ∀ offset, ∀ environment, ∀ fuel at or above `depth g`.

Note precisely what it consumes — that is the audit trail:
* `hg`/`hm` — the FUEL condition.  The two copies of `g` sit at fuel `m` and `m+1`
  (`Ex4.elab_inv_seq_fuel_split` records the split); saturation is what makes them one circuit.
* `hfrag` — the W condition of §C, which is where wire distinctness and the band enter.
* `hd` — `0 < dim`, without which the target's own padding sends every gate to `0`
  (`not_cancels_X_out_of_band`). -/
theorem inv_then_forward_is_identity {dim : Nat} (hd : 0 < dim) (genv : GadgetEnv) (aenv : ArrEnv)
    (env : VarEnv) (off : Nat) (g : Circ) (hg : g.hasCall = false) (m : Nat) (hm : depth g ≤ m)
    (hfrag : SelfInv dim env aenv (elabAt genv aenv m env g) off) :
    ∃ C : BaseCom dim,
        (elabAt genv aenv (m + 2) env (.seq (.inv g) g)).toBaseCom aenv dim env off = some C
      ∧ ∀ ρ : DensityMat dim, c_eval C ρ = ρ := by
  have helab : elabAt genv aenv (m + 2) env (.seq (.inv g) g)
      = (Circ.reverse (elabAt genv aenv m env g) ⨾ elabAt genv aenv m env g) := by
    show (Circ.reverse (elabAt genv aenv m env g) ⨾ elabAt genv aenv (m + 1) env g) = _
    rw [elab_saturates genv aenv g hg m (m + 1) hm (Nat.le_succ m) env]
  obtain ⟨Cr, Cf, ur, uf, hr, hf, hur, huf, hc⟩ :=
    selfInv_cancels hd env aenv (elabAt genv aenv m env g) off hfrag
  refine ⟨Com.useq Cr Cf, ?_, ?_⟩
  · rw [helab]
    show (match (Circ.reverse (elabAt genv aenv m env g)).toBaseCom aenv dim env off,
                (elabAt genv aenv m env g).toBaseCom aenv dim env off with
          | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hr, hf]
  · intro ρ
    have hone : uc_eval (UCom.seq ur uf) = (1 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) := hc
    rw [c_eval_of_comUnitary hd (Com.useq Cr Cf) (UCom.seq ur uf) (comUnitary_useq hur huf) ρ,
      hone, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-! ## §C.2 — F1: A CALL AND ITS INLINING ARE ONE CIRCUIT ON THE PATH -/

/-- **THE C-SPEC OF F1.**  A resolved call and its inlined, argument-substituted body have the SAME
unitary — at every `dim`, every offset, every environment.  ⚠ The fuel drops by one: a call costs
one level, which is why `circUnitary?`'s default `fuel := depth c` cannot be used on a program that
still contains one (`depth (.call _ _) = 1`). -/
theorem circUnitary?_call {dim : Nat} {genv : GadgetEnv} {aenv : ArrEnv} {env : VarEnv}
    {n : String} {d : GadgetDef} (h : genv.find n = some d) (args : List GExpr) (off : Nat)
    (fuel : Nat) :
    circUnitary? dim (.call n args MapExpr.idM) env off genv aenv (fuel + 1)
      = circUnitary? dim
          (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))))
          env off genv aenv fuel := by
  rw [circUnitary?_eq, circUnitary?_eq,
    elab_call_idM genv aenv fuel env h args (m := MapExpr.idM) rfl]

/-- **AND THE `A` OBLIGATION, DISCHARGED IN ONE LINE.**  "clean if the callee is" is not a separate
induction: elaboration IDENTIFIES the two circuits, so EVERY property of the elaborate — ancilla
cleanliness, footprint, groundness, cost — transfers.  Stated at an abstract `P` so that it cannot
be read as being about one property. -/
theorem call_transports_every_property {α : Type} (P : Circ → α) {genv : GadgetEnv} {aenv : ArrEnv}
    {env : VarEnv} {n : String} {d : GadgetDef} (h : genv.find n = some d) (args : List GExpr)
    (fuel : Nat) :
    P (elabAt genv aenv (fuel + 1) env (.call n args MapExpr.idM))
      = P (elabAt genv aenv fuel env
            (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))))) :=
  congrArg P (elab_call_idM genv aenv fuel env h args (m := MapExpr.idM) rfl)

/-! ## §C.3 — F3: `prim` IS A PATH GAP, AND HERE IS ITS EXACT SHAPE -/

/-- **THE GAP, ON THE CORRECTNESS PATH.**  A `prim` survives elaboration as a ground leaf
(`Elab.elab_prim`, `isGround (.prim _ args) = args.all isLitE`) and then `Circ.toBaseCom` REFUSES
it (`GateLangLower.lean:151`).  So the canonical path returns `none` at EVERY dim, EVERY fuel,
EVERY offset and EVERY environment: there is no state semantics for a named primitive at all.

⚠ This is a PATH GAP, not a defect: refusing is the honest behaviour (a silently-emitted nothing
would read as the identity).  The merge is a PRIMITIVE DICTIONARY on the canonical lowering —
`toBaseCom` taking a `String → List Nat → Option (BaseUCom dim)` alongside `aenv` — and NOT a
second rail. -/
theorem circUnitary?_prim {dim : Nat} (n : String) (args : List GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) :
    circUnitary? dim (.prim n args) env off genv aenv fuel = none := by
  cases fuel with
  | zero => rfl
  | succ f => rfl

/-! ## §D.0 — ENVIRONMENT EQUIVALENCE FOR THE COST WALK -/

/-- Two environments no index expression can tell apart.  (Same predicate as
`FormalRV.Descent.CallInv.EnvEq`; restated because `Lang/` does not import the Descent column —
the theorem proved about it below, `costN?_congr`, does not exist there.) -/
def EnvEq (e₁ e₂ : VarEnv) : Prop :=
  ∀ s : String, (GExpr.var s).eval e₁ [] = (GExpr.var s).eval e₂ []

theorem EnvEq.cons {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) (v : String) (k : Nat) :
    EnvEq ((v, k) :: e₁) ((v, k) :: e₂) := by
  intro s
  by_cases hv : (v == s) = true
  · have h1 : v = s := by simpa using hv
    subst h1; rw [eval_var_here, eval_var_here]
  · have hv' : (v == s) = false := by simpa using hv
    rw [eval_var_skip s v k e₁ [] hv', eval_var_skip s v k e₂ [] hv']; exact h s

theorem eval_congr {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) (aenv : ArrEnv) :
    ∀ e : GExpr, e.eval e₁ aenv = e.eval e₂ aenv := by
  intro e
  induction e with
  | var s => exact h s
  | lit n => rfl
  | add a b iha ihb => simp only [GExpr.eval, iha, ihb]
  | sub a b iha ihb => simp only [GExpr.eval, iha, ihb]
  | mul a b iha ihb => simp only [GExpr.eval, iha, ihb]
  | div a b iha ihb => simp only [GExpr.eval, iha, ihb]
  | pow a b iha ihb => simp only [GExpr.eval, iha, ihb]
  | mod a b iha ihb => simp only [GExpr.eval, iha, ihb]
  | idx n i ih => simp only [GExpr.eval, ih]

theorem evalPred_congr {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) (aenv : ArrEnv) :
    ∀ p : GPred, p.eval e₁ aenv = p.eval e₂ aenv := by
  intro p
  cases p with
  | testBit c n => simp only [GPred.eval, eval_congr h aenv c, eval_congr h aenv n]
  | isZero e => simp only [GPred.eval, eval_congr h aenv e]
  | nonzero e => simp only [GPred.eval, eval_congr h aenv e]

/-- SHADOWING: the outer binding of a repeated key is unreachable. -/
theorem envEq_shadow (v : String) (a b : Nat) (env : VarEnv) :
    EnvEq ((v, a) :: (v, b) :: env) ((v, a) :: env) := by
  intro s
  by_cases hv : (v == s) = true
  · have h1 : v = s := by simpa using hv
    subst h1; rw [eval_var_here, eval_var_here]
  · have hv' : (v == s) = false := by simpa using hv
    rw [eval_var_skip s v a _ [] hv', eval_var_skip s v b env [] hv',
      eval_var_skip s v a env [] hv']

/-- SWAP: two bindings with DISTINCT keys commute. -/
theorem envEq_swap {v w : String} (hvw : v ≠ w) (a b : Nat) (env : VarEnv) :
    EnvEq ((v, a) :: (w, b) :: env) ((w, b) :: (v, a) :: env) := by
  intro s
  by_cases hv : (v == s) = true
  · have hv1 : v = s := by simpa using hv
    have hw : (w == s) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hc; exact hvw (hv1.trans hc.symm)
    subst hv1
    rw [eval_var_here, eval_var_skip v w b _ [] hw, eval_var_here]
  · have hv' : (v == s) = false := by simpa using hv
    by_cases hw : (w == s) = true
    · have hw1 : w = s := by simpa using hw
      subst hw1
      rw [eval_var_skip w v a _ [] hv', eval_var_here, eval_var_here]
    · have hw' : (w == s) = false := by simpa using hw
      rw [eval_var_skip s v a _ [] hv', eval_var_skip s w b env [] hw',
        eval_var_skip s w b _ [] hw', eval_var_skip s v a env [] hv']

/-- **THE COST WALK ONLY READS THE ENVIRONMENT THROUGH `GExpr.eval`.** -/
theorem costN?_congr : ∀ (c : Circ) {e₁ e₂ : VarEnv}, EnvEq e₁ e₂ →
    ∀ (n : Nat) (aenv : ArrEnv), c.costN? n e₁ aenv = c.costN? n e₂ aenv := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | prim _ _ | call _ _ =>
      intro _ _ _ _ _; rfl
  -- ★ 2026-08-16 — `inv` left the `rfl` group when `Circ.costN?`'s `.inv` arm stopped being
  -- `none`.  `Circ.revCostOk` is a purely SYNTACTIC guard (it reads `GExpr.freeVars`, never
  -- `GExpr.eval`), so it is the same Boolean on both sides and the case is the IH.
  | inv b ih =>
      intro e₁ e₂ h n aenv
      show (if b.revCostOk = true then b.costN? n e₁ aenv else none) = _
      rw [ih h n aenv]
  | Rz q k =>
      intro e₁ e₂ h n aenv
      cases n with
      | zero => simp only [Circ.costN?, eval_congr h aenv k]
      | succ m =>
        cases m with
        | zero => simp only [Circ.costN?, eval_congr h aenv k]
        | succ p => rfl
  | cif c b ih =>
      intro e₁ e₂ h n aenv
      show (if n == 0 then b.costN? 0 e₁ aenv else none) = _
      rw [ih h 0 aenv]; rfl
  | ctrl q b ih => intro e₁ e₂ h n aenv; exact ih h (n + 1) aenv
  | embed o b ih => intro e₁ e₂ h n aenv; exact ih h n aenv
  | ite p a b iha ihb =>
      intro e₁ e₂ h n aenv
      show (if p.eval e₁ aenv then a.costN? n e₁ aenv else b.costN? n e₁ aenv) = _
      rw [evalPred_congr h aenv p, iha h n aenv, ihb h n aenv]; rfl
  | seq a b iha ihb =>
      intro e₁ e₂ h n aenv
      show (match a.costN? n e₁ aenv, b.costN? n e₁ aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [iha h n aenv, ihb h n aenv]; rfl
  | forRange v lo hi b ih =>
      intro e₁ e₂ h n aenv
      show (List.range (hi.eval e₁ aenv - lo.eval e₁ aenv)).foldl
          (fun acc k => match acc, b.costN? n ((v, lo.eval e₁ aenv + k) :: e₁) aenv with
                        | some x, some y => some (x + y) | _, _ => none) (some {}) = _
      rw [eval_congr h aenv hi, eval_congr h aenv lo]
      have hfun : (fun (acc : Option Cost) (k : Nat) =>
            match acc, b.costN? n ((v, lo.eval e₂ aenv + k) :: e₁) aenv with
            | some x, some y => some (x + y) | _, _ => none)
          = (fun (acc : Option Cost) (k : Nat) =>
            match acc, b.costN? n ((v, lo.eval e₂ aenv + k) :: e₂) aenv with
            | some x, some y => some (x + y) | _, _ => none) := by
        funext acc k
        rw [ih (EnvEq.cons h v (lo.eval e₂ aenv + k)) n aenv]
      rw [hfun]; rfl
  | forRangeH v lo hi b ih =>
      intro e₁ e₂ h n aenv
      show (List.range (hi.eval e₁ aenv - lo.eval e₁ aenv)).foldl
          (fun acc k => match acc, b.costN? n ((v, lo.eval e₁ aenv + k) :: e₁) aenv with
                        | some x, some y => some (x + y) | _, _ => none) (some {}) = _
      rw [eval_congr h aenv hi, eval_congr h aenv lo]
      have hfun : (fun (acc : Option Cost) (k : Nat) =>
            match acc, b.costN? n ((v, lo.eval e₂ aenv + k) :: e₁) aenv with
            | some x, some y => some (x + y) | _, _ => none)
          = (fun (acc : Option Cost) (k : Nat) =>
            match acc, b.costN? n ((v, lo.eval e₂ aenv + k) :: e₂) aenv with
            | some x, some y => some (x + y) | _, _ => none) := by
        funext acc k
        rw [ih (EnvEq.cons h v (lo.eval e₂ aenv + k)) n aenv]
      rw [hfun]; rfl
  | forRangeDown v hi b ih =>
      intro e₁ e₂ h n aenv
      show ((List.range (hi.eval e₁ aenv)).reverse).foldl
          (fun acc k => match acc, b.costN? n ((v, k) :: e₁) aenv with
                        | some x, some y => some (x + y) | _, _ => none) (some {}) = _
      rw [eval_congr h aenv hi]
      have hfun : (fun (acc : Option Cost) (k : Nat) =>
            match acc, b.costN? n ((v, k) :: e₁) aenv with
            | some x, some y => some (x + y) | _, _ => none)
          = (fun (acc : Option Cost) (k : Nat) =>
            match acc, b.costN? n ((v, k) :: e₂) aenv with
            | some x, some y => some (x + y) | _, _ => none) := by
        funext acc k
        rw [ih (EnvEq.cons h v k) n aenv]
      rw [hfun]; rfl

/-! ## §D.1 — SUBSTITUTING ONE VARIABLE IS BINDING IT -/

theorem subst_nil : ∀ e : GExpr, e.subst [] = e := by
  intro e
  induction e with
  | var s => rfl
  | lit n => rfl
  | add a b iha ihb => simp only [GExpr.subst, iha, ihb]
  | sub a b iha ihb => simp only [GExpr.subst, iha, ihb]
  | mul a b iha ihb => simp only [GExpr.subst, iha, ihb]
  | div a b iha ihb => simp only [GExpr.subst, iha, ihb]
  | pow a b iha ihb => simp only [GExpr.subst, iha, ihb]
  | mod a b iha ihb => simp only [GExpr.subst, iha, ihb]
  | idx n i ih => simp only [GExpr.subst, ih]

theorem substPred_nil : ∀ p : GPred, p.subst [] = p := by
  intro p
  cases p with
  | testBit c n => simp only [GPred.subst, subst_nil]
  | isZero e => simp only [GPred.subst, subst_nil]
  | nonzero e => simp only [GPred.subst, subst_nil]

theorem substE_nil : ∀ c : Circ, c.substE [] = c := by
  intro c
  induction c with
  | skip => rfl
  | X q => simp only [Circ.substE, subst_nil]
  | CX a b => simp only [Circ.substE, subst_nil]
  | CCX a b c => simp only [Circ.substE, subst_nil]
  | H q => simp only [Circ.substE, subst_nil]
  | Rz q k => simp only [Circ.substE, subst_nil]
  | measure q c => simp only [Circ.substE, subst_nil]
  | prim n args => simp only [Circ.substE, subst_nil, List.map_id_fun', id_eq]
  | call n args => simp only [Circ.substE, subst_nil, List.map_id_fun', id_eq]
  | cif c b ih => simp only [Circ.substE, subst_nil, ih]
  | ctrl q b ih => simp only [Circ.substE, subst_nil, ih]
  | embed o b ih => simp only [Circ.substE, subst_nil, ih]
  | inv b ih => simp only [Circ.substE, ih]
  | ite p a b iha ihb => simp only [Circ.substE, substPred_nil, iha, ihb]
  | seq a b iha ihb => simp only [Circ.substE, iha, ihb]
  | forRange v lo hi b ih => simp only [Circ.substE, subst_nil, List.filter_nil, ih]
  | forRangeH v lo hi b ih => simp only [Circ.substE, subst_nil, List.filter_nil, ih]
  | forRangeDown v hi b ih => simp only [Circ.substE, subst_nil, List.filter_nil, ih]

/-- Substitution never renames a loop binder. -/
theorem binders_substE : ∀ (c : Circ) (σ : List (String × GExpr)),
    binders (c.substE σ) = binders c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ =>
      intro _; rfl
  | cif _ b ih => intro σ; simp only [Circ.substE, binders, ih]
  | ctrl _ b ih => intro σ; simp only [Circ.substE, binders, ih]
  | embed _ b ih => intro σ; simp only [Circ.substE, binders, ih]
  | inv b ih => intro σ; simp only [Circ.substE, binders, ih]
  | ite _ a b iha ihb => intro σ; simp only [Circ.substE, binders, iha, ihb]
  | seq a b iha ihb => intro σ; simp only [Circ.substE, binders, iha, ihb]
  | forRange v lo hi b ih => intro σ; simp only [Circ.substE, binders, ih]
  | forRangeH v lo hi b ih => intro σ; simp only [Circ.substE, binders, ih]
  | forRangeDown v hi b ih => intro σ; simp only [Circ.substE, binders, ih]

/-- The evaluation half: substituting `e` for `v` and evaluating is evaluating in the environment
    that BINDS `v` to `e`'s value. -/
theorem eval_subst_one (v : String) (e : GExpr) (env : VarEnv) (aenv : ArrEnv) (x : GExpr) :
    (x.subst [(v, e)]).eval env aenv = x.eval ((v, e.eval env aenv) :: env) aenv := by
  rw [eval_subst [(v, e)] env aenv x]
  rfl

theorem evalPred_subst_one (v : String) (e : GExpr) (env : VarEnv) (aenv : ArrEnv) (p : GPred) :
    (p.subst [(v, e)]).eval env aenv = p.eval ((v, e.eval env aenv) :: env) aenv := by
  rw [eval_subst_pred [(v, e)] env aenv p]
  rfl

/-- **★ THE COST OF A SUBSTITUTED CIRCUIT IS THE COST IN THE EXTENDED ENVIRONMENT.**

    ∀ c, ∀ v, ∀ e:  cost (c[v ↦ e]) at env  =  cost c at (v ↦ e's value) :: env

Hypothesis: CAPTURE-FREEDOM — no variable of `e` is a loop binder of `c`.  Without it the
substituted expression is read inside a loop that rebinds one of its variables, and the two sides
genuinely differ (`substE_capture_changes_cost`).

⚠⚠⚠ **2026-08-16 — THIS THEOREM IS FALSE AT `.inv` AS STATED, AND THE `.inv` CASE BELOW IS THE
ONLY THING THAT IS WRONG WITH IT.  IT IS *NOT* REPAIRED HERE.**  Read this before using it.

`Circ.costN?`'s `.inv` arm is now `if b.revCostOk then b.costN? … else none`, and `Circ.revCostOk`
reads the loop bounds' FREE VARIABLES — which substitution changes.  Substitution can therefore
turn the guard from `false` to `true`, making the LEFT side `some` where the right side is `none`.
A COMPILED counterexample is `ExC.substE_can_unblock_the_inv_guard`
(`FormalRV/Lang/ExC_MeasCif.lean`, which unlike this file builds):

    b  :=  forRange "j" 0 (var "x") (forRange "x" 0 2 (X 0))        -- bound reads a body binder
    revCostOk b = false,  revCostOk (b[x ↦ 3]) = true
    costN? 0 [] [] ((inv b)[x ↦ 3])   = some { cliff := 6 }
    costN? 0 [("x",3)] [] (inv b)     = none

and the hypothesis above is VACUOUS there (`(GExpr.lit 3).freeVars [] = []`).

**The repair, not taken here:** add `v ∉ binders c` — the substituted NAME is not a loop binder of
`c`.  With it, substitution can neither add nor remove a member of `binders c` from a loop bound's
free variables, `Circ.loopBinders` is substitution-invariant, and each clause of `revCostOk` is
preserved in BOTH directions.  It is not taken because this file DOES NOT BUILD — its import
`Ex5_CallCapture.lean` carries three `sorry`s at HEAD — so no edit here can be compile-checked, and
an uncompiled proof would be worse than a flagged defect.  Whoever repairs `Ex5` should land the
extra hypothesis, `Circ.loopBinders_substE`, and the `.inv` case together.

⚠ Note the failure is one-sided: when BOTH sides are `some` they agree (the guard only ever becomes
more permissive under substitution).  So no cost NUMBER in this tree is wrong because of it. -/
theorem costN?_substE_one : ∀ (c : Circ) (v : String) (e : GExpr),
    (∀ s ∈ e.freeVars [], s ∉ binders c) →
    ∀ (n : Nat) (env : VarEnv) (aenv : ArrEnv),
      (c.substE [(v, e)]).costN? n env aenv = c.costN? n ((v, e.eval env aenv) :: env) aenv := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | prim _ _ | call _ _ | inv _ _ =>
      intro _ _ _ _ _ _; rfl
  | Rz q k =>
      intro v e _ n env aenv
      cases n with
      | zero => simp only [Circ.substE, Circ.costN?, eval_subst_one]
      | succ m =>
        cases m with
        | zero => simp only [Circ.substE, Circ.costN?, eval_subst_one]
        | succ p => rfl
  | cif c b ih =>
      intro v e he n env aenv
      show (if n == 0 then (b.substE [(v, e)]).costN? 0 env aenv else none) = _
      rw [ih v e he 0 env aenv]; rfl
  | ctrl q b ih => intro v e he n env aenv; exact ih v e he (n + 1) env aenv
  | embed o b ih => intro v e he n env aenv; exact ih v e he n env aenv
  | ite p a b iha ihb =>
      intro v e he n env aenv
      have ha : ∀ s ∈ e.freeVars [], s ∉ binders a :=
        fun s hs hmem => he s hs (by simp only [binders]; exact List.mem_append_left _ hmem)
      have hb : ∀ s ∈ e.freeVars [], s ∉ binders b :=
        fun s hs hmem => he s hs (by simp only [binders]; exact List.mem_append_right _ hmem)
      show (if (p.subst [(v, e)]).eval env aenv then (a.substE [(v, e)]).costN? n env aenv
            else (b.substE [(v, e)]).costN? n env aenv) = _
      rw [evalPred_subst_one, iha v e ha n env aenv, ihb v e hb n env aenv]; rfl
  | seq a b iha ihb =>
      intro v e he n env aenv
      have ha : ∀ s ∈ e.freeVars [], s ∉ binders a :=
        fun s hs hmem => he s hs (by simp only [binders]; exact List.mem_append_left _ hmem)
      have hb : ∀ s ∈ e.freeVars [], s ∉ binders b :=
        fun s hs hmem => he s hs (by simp only [binders]; exact List.mem_append_right _ hmem)
      show (match (a.substE [(v, e)]).costN? n env aenv, (b.substE [(v, e)]).costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [iha v e ha n env aenv, ihb v e hb n env aenv]; rfl
  | forRange w lo hi b ih =>
      intro v e he n env aenv
      have hb : ∀ s ∈ e.freeVars [], s ∉ binders b :=
        fun s hs hmem => he s hs (by simp only [binders]; exact List.mem_cons_of_mem w hmem)
      have hw : w ∉ e.freeVars [] :=
        fun hc => he w hc (by simp only [binders]; exact List.mem_cons_self ..)
      by_cases hvw : v = w
      · subst hvw
        have hfilt : List.filter (fun p : String × GExpr => p.1 != v) [(v, e)] = [] := by
          simp
        show (List.range ((hi.subst [(v, e)]).eval env aenv - (lo.subst [(v, e)]).eval env aenv)).foldl
            (fun acc k => match acc,
                (b.substE (List.filter (fun p : String × GExpr => p.1 != v) [(v, e)])).costN? n
                  ((v, (lo.subst [(v, e)]).eval env aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) (some {}) = _
        rw [hfilt, substE_nil, eval_subst_one, eval_subst_one]
        have hfun : (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n
                  ((v, lo.eval ((v, e.eval env aenv) :: env) aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none)
            = (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n
                  ((v, lo.eval ((v, e.eval env aenv) :: env) aenv + k)
                    :: (v, e.eval env aenv) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) := by
          funext acc k
          rw [costN?_congr b
            (envEq_shadow v (lo.eval ((v, e.eval env aenv) :: env) aenv + k) (e.eval env aenv) env)
            n aenv]
        rw [hfun]; rfl
      · have hfilt : List.filter (fun p : String × GExpr => p.1 != w) [(v, e)] = [(v, e)] := by
          simp only [List.filter_cons, List.filter_nil, bne_iff_ne, ne_eq, hvw, not_false_eq_true,
            ite_true]
        show (List.range ((hi.subst [(v, e)]).eval env aenv - (lo.subst [(v, e)]).eval env aenv)).foldl
            (fun acc k => match acc,
                (b.substE (List.filter (fun p : String × GExpr => p.1 != w) [(v, e)])).costN? n
                  ((w, (lo.subst [(v, e)]).eval env aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) (some {}) = _
        rw [hfilt, eval_subst_one, eval_subst_one]
        have hfun : (fun (acc : Option Cost) (k : Nat) =>
              match acc, (b.substE [(v, e)]).costN? n
                  ((w, lo.eval ((v, e.eval env aenv) :: env) aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none)
            = (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n
                  ((w, lo.eval ((v, e.eval env aenv) :: env) aenv + k)
                    :: (v, e.eval env aenv) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) := by
          funext acc k
          rw [ih v e hb n ((w, lo.eval ((v, e.eval env aenv) :: env) aenv + k) :: env) aenv,
            eval_cons_notFree aenv w (lo.eval ((v, e.eval env aenv) :: env) aenv + k) env e hw,
            costN?_congr b
              (envEq_swap hvw (e.eval env aenv)
                (lo.eval ((v, e.eval env aenv) :: env) aenv + k) env) n aenv]
        rw [hfun]; rfl
  | forRangeH w lo hi b ih =>
      intro v e he n env aenv
      have hb : ∀ s ∈ e.freeVars [], s ∉ binders b :=
        fun s hs hmem => he s hs (by simp only [binders]; exact List.mem_cons_of_mem w hmem)
      have hw : w ∉ e.freeVars [] :=
        fun hc => he w hc (by simp only [binders]; exact List.mem_cons_self ..)
      by_cases hvw : v = w
      · subst hvw
        have hfilt : List.filter (fun p : String × GExpr => p.1 != v) [(v, e)] = [] := by
          simp
        show (List.range ((hi.subst [(v, e)]).eval env aenv - (lo.subst [(v, e)]).eval env aenv)).foldl
            (fun acc k => match acc,
                (b.substE (List.filter (fun p : String × GExpr => p.1 != v) [(v, e)])).costN? n
                  ((v, (lo.subst [(v, e)]).eval env aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) (some {}) = _
        rw [hfilt, substE_nil, eval_subst_one, eval_subst_one]
        have hfun : (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n
                  ((v, lo.eval ((v, e.eval env aenv) :: env) aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none)
            = (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n
                  ((v, lo.eval ((v, e.eval env aenv) :: env) aenv + k)
                    :: (v, e.eval env aenv) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) := by
          funext acc k
          rw [costN?_congr b
            (envEq_shadow v (lo.eval ((v, e.eval env aenv) :: env) aenv + k) (e.eval env aenv) env)
            n aenv]
        rw [hfun]; rfl
      · have hfilt : List.filter (fun p : String × GExpr => p.1 != w) [(v, e)] = [(v, e)] := by
          simp only [List.filter_cons, List.filter_nil, bne_iff_ne, ne_eq, hvw, not_false_eq_true,
            ite_true]
        show (List.range ((hi.subst [(v, e)]).eval env aenv - (lo.subst [(v, e)]).eval env aenv)).foldl
            (fun acc k => match acc,
                (b.substE (List.filter (fun p : String × GExpr => p.1 != w) [(v, e)])).costN? n
                  ((w, (lo.subst [(v, e)]).eval env aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) (some {}) = _
        rw [hfilt, eval_subst_one, eval_subst_one]
        have hfun : (fun (acc : Option Cost) (k : Nat) =>
              match acc, (b.substE [(v, e)]).costN? n
                  ((w, lo.eval ((v, e.eval env aenv) :: env) aenv + k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none)
            = (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n
                  ((w, lo.eval ((v, e.eval env aenv) :: env) aenv + k)
                    :: (v, e.eval env aenv) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) := by
          funext acc k
          rw [ih v e hb n ((w, lo.eval ((v, e.eval env aenv) :: env) aenv + k) :: env) aenv,
            eval_cons_notFree aenv w (lo.eval ((v, e.eval env aenv) :: env) aenv + k) env e hw,
            costN?_congr b
              (envEq_swap hvw (e.eval env aenv)
                (lo.eval ((v, e.eval env aenv) :: env) aenv + k) env) n aenv]
        rw [hfun]; rfl
  | forRangeDown w hi b ih =>
      intro v e he n env aenv
      have hb : ∀ s ∈ e.freeVars [], s ∉ binders b :=
        fun s hs hmem => he s hs (by simp only [binders]; exact List.mem_cons_of_mem w hmem)
      have hw : w ∉ e.freeVars [] :=
        fun hc => he w hc (by simp only [binders]; exact List.mem_cons_self ..)
      by_cases hvw : v = w
      · subst hvw
        have hfilt : List.filter (fun p : String × GExpr => p.1 != v) [(v, e)] = [] := by
          simp
        show ((List.range ((hi.subst [(v, e)]).eval env aenv)).reverse).foldl
            (fun acc k => match acc,
                (b.substE (List.filter (fun p : String × GExpr => p.1 != v) [(v, e)])).costN? n
                  ((v, k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) (some {}) = _
        rw [hfilt, substE_nil, eval_subst_one]
        have hfun : (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n ((v, k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none)
            = (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n ((v, k) :: (v, e.eval env aenv) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) := by
          funext acc k
          rw [costN?_congr b (envEq_shadow v k (e.eval env aenv) env) n aenv]
        rw [hfun]; rfl
      · have hfilt : List.filter (fun p : String × GExpr => p.1 != w) [(v, e)] = [(v, e)] := by
          simp only [List.filter_cons, List.filter_nil, bne_iff_ne, ne_eq, hvw, not_false_eq_true,
            ite_true]
        show ((List.range ((hi.subst [(v, e)]).eval env aenv)).reverse).foldl
            (fun acc k => match acc,
                (b.substE (List.filter (fun p : String × GExpr => p.1 != w) [(v, e)])).costN? n
                  ((w, k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) (some {}) = _
        rw [hfilt, eval_subst_one]
        have hfun : (fun (acc : Option Cost) (k : Nat) =>
              match acc, (b.substE [(v, e)]).costN? n ((w, k) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none)
            = (fun (acc : Option Cost) (k : Nat) =>
              match acc, b.costN? n ((w, k) :: (v, e.eval env aenv) :: env) aenv with
              | some x, some y => some (x + y) | _, _ => none) := by
          funext acc k
          rw [ih v e hb n ((w, k) :: env) aenv,
            eval_cons_notFree aenv w k env e hw,
            costN?_congr b (envEq_swap hvw (e.eval env aenv) k env) n aenv]
        rw [hfun]; rfl

/-! ## §D.2 — THE COST MONOID, AND WHY ORDER DOES NOT MATTER -/

theorem cost_add_comm (a b : Cost) : a + b = b + a := by
  cases a; cases b
  simp only [HAdd.hAdd, Add.add, Cost.add, Cost.mk.injEq]
  exact ⟨Nat.add_comm _ _, Nat.add_comm _ _, Nat.add_comm _ _, Nat.add_comm _ _, Nat.add_comm _ _⟩

theorem cost_add_assoc (a b c : Cost) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c
  simp only [HAdd.hAdd, Add.add, Cost.add, Cost.mk.injEq]
  exact ⟨Nat.add_assoc _ _ _, Nat.add_assoc _ _ _, Nat.add_assoc _ _ _, Nat.add_assoc _ _ _,
    Nat.add_assoc _ _ _⟩

theorem cost_add_right_comm (x a b : Cost) : x + a + b = x + b + a := by
  rw [cost_add_assoc, cost_add_comm a b, ← cost_add_assoc]

/-- The accumulator step of every `costN?` fold, named. -/
def oadd (x y : Option Cost) : Option Cost :=
  match x, y with
  | some a, some b => some (a + b)
  | _, _ => none

/-- …and it IS the step, definitionally. -/
theorem foldCost_eq (l : List Nat) (f : Nat → Option Cost) (init : Option Cost) :
    l.foldl (fun acc k => match acc, f k with
                          | some x, some y => some (x + y) | _, _ => none) init
      = l.foldl (fun acc k => oadd acc (f k)) init := rfl

theorem foldCost_congr : ∀ (l : List Nat) (f g : Nat → Option Cost),
    (∀ k ∈ l, f k = g k) → ∀ init : Option Cost,
      l.foldl (fun acc k => oadd acc (f k)) init
        = l.foldl (fun acc k => oadd acc (g k)) init := by
  intro l
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons a t ih =>
      intro f g h init
      simp only [List.foldl_cons, h a (List.mem_cons_self ..)]
      exact ih f g (fun k hk => h k (List.mem_cons_of_mem a hk)) _

/-- **THE TALLY IS ORDER-BLIND.**  Costs are added, addition on `Cost` is commutative, so a fold
over a permuted index list gives the same `Option Cost` — including the `none` short-circuit. -/
theorem foldCost_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) (f : Nat → Option Cost)
    (init : Option Cost) :
    l₁.foldl (fun acc k => oadd acc (f k)) init
      = l₂.foldl (fun acc k => oadd acc (f k)) init :=
  List.Perm.foldl_eq (rcomm := ⟨fun x a b => by
      -- ⚠ the `<;>` chain is REQUIRED: `simp only [oadd]` already closes the three `none` cases,
      -- so sequencing with `;` leaves `exact` with no goals.
      cases x <;> cases hfa : f a <;> cases hfb : f b <;> simp only [oadd] <;>
        exact congrArg some (cost_add_right_comm _ _ _)⟩) h init

/-- Mirroring an index over `[0, N)` is exactly reversing the index list. -/
theorem map_mirror_range (N : Nat) :
    (List.range N).map (fun k => N - 1 - k) = (List.range N).reverse := by
  conv_rhs => rw [List.range_eq_range']
  rw [List.reverse_range']
  simp only [Nat.zero_add]

/-! ## §D.3 — THE SIDE CONDITIONS

`Circ.reverse` is NOT cost-faithful unconditionally.  Two constructors break it and both are
recorded here as Boolean clauses rather than as prose:

* `.inv b` — `Circ.reverse (.inv b) = b`, which PEELS the node.  `costN? (.inv b) = none` while
  `costN? b` need not be, so the two sides differ (`costN?_reverse_fails_at_nested_inv`, §D.6).
* an ASCENDING loop whose bounds READ ITS OWN BINDER, or whose bounds mention a name the body
  rebinds.  `Circ.reverse` mirrors the trip index with the substitution `v ↦ (lo + hi) - 1 - v`,
  and that expression is evaluated INSIDE the loop, where `v` is the trip index and an inner loop
  may have rebound one of `lo`/`hi`'s variables.  `forRangeDown` needs NEITHER condition — its
  reverse carries no substitution at all, which is the payoff of keeping the descending
  constructor.

⚠⚠ **2026-08-16 — THE CANONICAL COPY OF THIS GUARD NOW LIVES IN `GateLang.lean` §8b AS
`Circ.revCostOk`, BECAUSE `Circ.costN?` HAD TO BE ABLE TO SEE IT.**  The two are clause-for-clause
identical (`Ex5.binders` ↔ `Circ.loopBinders`, same three loop conditions, same `.inv` refusal).
✅ **RESOLVED 2026-08-17.**  `Circ.revCostOk` is now declared in `GateLang.lean` §8b (where
`Circ.costN?` can see it, which is the whole reason it had to move) and this file keeps only an
`abbrev` onto it.  ⚠ The deletion still cannot be COMPILE-CHECKED here: this file's import
`Ex5_CallCapture.lean` carries `sorry`s at HEAD, so the module is red for an unrelated reason. -/
-- ⚠⚠ DE-DUPLICATED 2026-08-17.  This file's own note asked for exactly this: "the canonical copy
-- now lives in `GateLang.lean` §8b as `Circ.revCostOk` … two definitions of one guard is exactly
-- the second rail this repo forbids; it is here under protest and with a date."  The canonical
-- copy had never actually been written, so `FormalRV/Lang/ExC_MeasCif.lean` consumed a
-- `Circ.revCostOk` that did not exist and was RED.  It exists now; this is an abbreviation onto it.
abbrev revCostOk : Circ → Bool := Circ.revCostOk

/-- Reversal introduces no new loop binder. -/
theorem binders_reverse_subset : ∀ (c : Circ) (s : String),
    s ∈ binders (Circ.reverse c) → s ∈ binders c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ =>
      intro s h; exact h
  | inv b _ => intro s h; exact h
  | cif _ b ih => intro s h; exact ih s h
  | ctrl _ b ih => intro s h; exact ih s h
  | embed _ b ih => intro s h; exact ih s h
  | ite _ a b iha ihb =>
      intro s h
      simp only [Circ.reverse, binders, List.mem_append] at h ⊢
      exact h.imp (iha s) (ihb s)
  | seq a b iha ihb =>
      intro s h
      simp only [Circ.reverse, binders, List.mem_append] at h ⊢
      exact h.symm.imp (iha s) (ihb s)
  | forRange v lo hi b ih =>
      intro s h
      simp only [Circ.reverse, binders, binders_substE, List.mem_cons] at h ⊢
      exact h.imp id (ih s)
  | forRangeH v lo hi b ih =>
      intro s h
      simp only [Circ.reverse, binders, binders_substE, List.mem_cons] at h ⊢
      exact h.imp id (ih s)
  | forRangeDown v hi b ih =>
      intro s h
      simp only [Circ.reverse, binders, List.mem_cons] at h ⊢
      exact h.imp id (ih s)

/-- The index expression `Circ.reverse` substitutes for an ascending loop's binder. -/
def mirrorE (lo hi : GExpr) (v : String) : GExpr :=
  .sub (.sub (.add lo hi) (.lit 1)) (.var v)

theorem mirrorE_freeVars (lo hi : GExpr) (v : String) :
    (mirrorE lo hi v).freeVars [] = ((lo.freeVars [] ++ hi.freeVars []) ++ []) ++ [v] := rfl

theorem mem_mirrorE_freeVars {s v : String} {lo hi : GExpr}
    (h : s ∈ (mirrorE lo hi v).freeVars []) :
    s ∈ lo.freeVars [] ++ hi.freeVars [] ∨ s = v := by
  rw [mirrorE_freeVars] at h
  simp only [List.append_nil, List.mem_append, List.mem_singleton] at h
  exact h.imp List.mem_append.mpr id

/-! ## §D.4 — ★★★ `cost (inv g) = cost g` -/

/-- The ascending-loop arm, isolated: both `forRange` and `forRangeH` reverse to a `forRange`, and
`Circ.costN?` gives the two ascending constructors ONE arm, so one lemma serves both. -/
theorem costN?_reverse_forRange (v : String) (lo hi : GExpr) (b : Circ)
    (ih : ∀ (n : Nat) (env : VarEnv) (aenv : ArrEnv),
            (Circ.reverse b).costN? n env aenv = b.costN? n env aenv)
    (hlo : v ∉ lo.freeVars []) (hhi : v ∉ hi.freeVars [])
    (hfv : ∀ s ∈ lo.freeVars [] ++ hi.freeVars [], s ∉ binders b)
    (hv : v ∉ binders b)
    (n : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.forRange v lo hi ((Circ.reverse b).substE [(v, mirrorE lo hi v)])).costN? n env aenv
      = (Circ.forRange v lo hi b).costN? n env aenv := by
  have hcap : ∀ s ∈ (mirrorE lo hi v).freeVars [], s ∉ binders (Circ.reverse b) := by
    intro s hs hmem
    have hb : s ∈ binders b := binders_reverse_subset b s hmem
    rcases mem_mirrorE_freeVars hs with h | h
    · exact hfv s h hb
    · exact hv (h ▸ hb)
  set L := lo.eval env aenv with hL
  set H := hi.eval env aenv with hH
  show (List.range (H - L)).foldl
      (fun acc k => match acc,
          ((Circ.reverse b).substE [(v, mirrorE lo hi v)]).costN? n ((v, L + k) :: env) aenv with
        | some x, some y => some (x + y) | _, _ => none) (some {})
    = (List.range (H - L)).foldl
      (fun acc k => match acc, b.costN? n ((v, L + k) :: env) aenv with
        | some x, some y => some (x + y) | _, _ => none) (some {})
  rw [foldCost_eq, foldCost_eq]
  -- STEP 1: the substituted cell is the body at the MIRRORED index
  have hcell : ∀ k : Nat,
      ((Circ.reverse b).substE [(v, mirrorE lo hi v)]).costN? n ((v, L + k) :: env) aenv
        = b.costN? n ((v, (L + H - 1) - (L + k)) :: env) aenv := by
    intro k
    rw [costN?_substE_one (Circ.reverse b) v (mirrorE lo hi v) hcap n ((v, L + k) :: env) aenv]
    have hm : (mirrorE lo hi v).eval ((v, L + k) :: env) aenv = (L + H - 1) - (L + k) := by
      show (lo.eval ((v, L + k) :: env) aenv + hi.eval ((v, L + k) :: env) aenv - 1)
            - (GExpr.var v).eval ((v, L + k) :: env) aenv = _
      rw [eval_cons_notFree aenv v (L + k) env lo hlo, eval_cons_notFree aenv v (L + k) env hi hhi,
        eval_var_here]
    rw [hm, costN?_congr (Circ.reverse b) (envEq_shadow v ((L + H - 1) - (L + k)) (L + k) env)
      n aenv, ih n ((v, (L + H - 1) - (L + k)) :: env) aenv]
  -- STEP 2: on the trip range, the mirror is `L + (N-1-k)`
  have hstep : ∀ k ∈ List.range (H - L),
      b.costN? n ((v, (L + H - 1) - (L + k)) :: env) aenv
        = b.costN? n ((v, L + ((H - L) - 1 - k)) :: env) aenv := by
    intro k hk
    have hk' : k < H - L := List.mem_range.mp hk
    have : (L + H - 1) - (L + k) = L + ((H - L) - 1 - k) := by omega
    rw [this]
  rw [foldCost_congr _ _ _ (fun k (_ : k ∈ List.range (H - L)) => hcell k),
    foldCost_congr _ _ _ hstep]
  -- STEP 3: mirroring the index list is reversing it, and the tally is order-blind
  refine Eq.trans ?_ (foldCost_perm (List.reverse_perm (List.range (H - L)))
    (fun j => b.costN? n ((v, L + j) :: env) aenv) (some {}))
  rw [← map_mirror_range]
  exact (List.foldl_map (f := fun k => (H - L) - 1 - k)
    (g := fun (acc : Option Cost) (j : Nat) => oadd acc (b.costN? n ((v, L + j) :: env) aenv))
    (l := List.range (H - L)) (init := (some {} : Option Cost))).symm

private theorem not_mem_of_contains_false {l : List String} {s : String}
    (h : l.contains s = false) : s ∉ l := by
  simpa using h

/-- **★★★ THE R-SPEC FOR `inv`: REVERSAL PRESERVES THE GATE TALLY.**

    ∀ c satisfying `revCostOk`, ∀ control depth `n`, ∀ env, ∀ aenv:
        costN? n env aenv (reverse c)  =  costN? n env aenv c

∀-parametric: abstract circuit, abstract bounds, abstract environment, loops NOT unrolled.  This is
`costN?_reverse`, which `FormalRV/Lang/SPECS.md` §F2 records as not existing — and its absence is
why a program containing `inv` has no parametric cost at all (`Circ.costN?`'s `.inv` arm is
`none`). -/
theorem costN?_reverse : ∀ (c : Circ), revCostOk c = true →
    ∀ (n : Nat) (env : VarEnv) (aenv : ArrEnv),
      (Circ.reverse c).costN? n env aenv = c.costN? n env aenv := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ =>
      intro _ _ _ _; rfl
  | inv b _ => intro h; exact absurd h (by simp only [revCostOk]; exact Bool.false_ne_true)
  | cif c b ih =>
      intro h n env aenv
      show (if n == 0 then (Circ.reverse b).costN? 0 env aenv else none) = _
      rw [ih h 0 env aenv]; rfl
  | ctrl q b ih => intro h n env aenv; exact ih h (n + 1) env aenv
  | embed o b ih => intro h n env aenv; exact ih h n env aenv
  | ite p a b iha ihb =>
      intro h n env aenv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h
      show (if p.eval env aenv then (Circ.reverse a).costN? n env aenv
            else (Circ.reverse b).costN? n env aenv) = _
      rw [iha ha n env aenv, ihb hb n env aenv]; rfl
  | seq a b iha ihb =>
      intro h n env aenv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h
      show (match (Circ.reverse b).costN? n env aenv, (Circ.reverse a).costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [iha ha n env aenv, ihb hb n env aenv]
      show (match b.costN? n env aenv, a.costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none)
        = (match a.costN? n env aenv, b.costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none)
      cases hA : a.costN? n env aenv with
      | none => cases hB : b.costN? n env aenv with
        | none => rfl
        | some y => rfl
      | some x => cases hB : b.costN? n env aenv with
        | none => rfl
        | some y => exact congrArg some (cost_add_comm y x)
  | forRange v lo hi b ih =>
      intro h n env aenv
      obtain ⟨hABC, hbody⟩ := Bool.and_eq_true .. |>.mp h
      obtain ⟨hAB, hC⟩ := Bool.and_eq_true .. |>.mp hABC
      obtain ⟨hA, hB⟩ := Bool.and_eq_true .. |>.mp hAB
      have hfv : ∀ s ∈ lo.freeVars [] ++ hi.freeVars [], s ∉ binders b := by
        intro s hs
        exact not_mem_of_contains_false
          (by simpa using (List.all_eq_true.mp hA) s hs)
      have hvfv : v ∉ lo.freeVars [] ++ hi.freeVars [] :=
        not_mem_of_contains_false (by simpa using hB)
      exact costN?_reverse_forRange v lo hi b (ih hbody)
        (fun hc => hvfv (List.mem_append_left _ hc))
        (fun hc => hvfv (List.mem_append_right _ hc))
        hfv (not_mem_of_contains_false (by simpa using hC)) n env aenv
  | forRangeH v lo hi b ih =>
      intro h n env aenv
      obtain ⟨hABC, hbody⟩ := Bool.and_eq_true .. |>.mp h
      obtain ⟨hAB, hC⟩ := Bool.and_eq_true .. |>.mp hABC
      obtain ⟨hA, hB⟩ := Bool.and_eq_true .. |>.mp hAB
      have hfv : ∀ s ∈ lo.freeVars [] ++ hi.freeVars [], s ∉ binders b := by
        intro s hs
        exact not_mem_of_contains_false
          (by simpa using (List.all_eq_true.mp hA) s hs)
      have hvfv : v ∉ lo.freeVars [] ++ hi.freeVars [] :=
        not_mem_of_contains_false (by simpa using hB)
      -- `Circ.costN?` gives `forRange` and `forRangeH` ONE arm, so the two costs are the same
      -- term; the reverse of a HEAD-FIRST loop is an ACCUMULATE loop and this is where that
      -- shows up.
      show (Circ.forRange v lo hi ((Circ.reverse b).substE [(v, mirrorE lo hi v)])).costN?
          n env aenv = (Circ.forRange v lo hi b).costN? n env aenv
      exact costN?_reverse_forRange v lo hi b (ih hbody)
        (fun hc => hvfv (List.mem_append_left _ hc))
        (fun hc => hvfv (List.mem_append_right _ hc))
        hfv (not_mem_of_contains_false (by simpa using hC)) n env aenv
  | forRangeDown v hi b ih =>
      intro h n env aenv
      show (List.range (hi.eval env aenv - (0 : Nat))).foldl
          (fun acc k => match acc, (Circ.reverse b).costN? n ((v, 0 + k) :: env) aenv with
            | some x, some y => some (x + y) | _, _ => none) (some {})
        = ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => match acc, b.costN? n ((v, k) :: env) aenv with
            | some x, some y => some (x + y) | _, _ => none) (some {})
      rw [Nat.sub_zero, foldCost_eq, foldCost_eq]
      rw [foldCost_congr _ _ (fun k => b.costN? n ((v, k) :: env) aenv)
        (fun k _ => by rw [ih h n ((v, 0 + k) :: env) aenv, Nat.zero_add])]
      exact foldCost_perm (List.reverse_perm _).symm _ _

/-! ## §D.5 — THE R-SPECS, ON THE CANONICAL RESOURCE PATH -/

/-- An elaborated program always satisfies the side conditions: `isGround` excludes `.inv` and all
three loops outright. -/
theorem revCostOk_of_isGround : ∀ c : Circ, isGround c = true → revCostOk c = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call _ _ => intro h; exact absurd h (by simp only [isGround]; exact Bool.false_ne_true)
  | inv _ _ => intro h; exact absurd h (by simp only [isGround]; exact Bool.false_ne_true)
  | ite _ _ _ _ _ => intro h; exact absurd h (by simp only [isGround]; exact Bool.false_ne_true)
  | forRange _ _ _ _ _ =>
      intro h; exact absurd h (by simp only [isGround]; exact Bool.false_ne_true)
  | forRangeH _ _ _ _ _ =>
      intro h; exact absurd h (by simp only [isGround]; exact Bool.false_ne_true)
  | forRangeDown _ _ _ _ =>
      intro h; exact absurd h (by simp only [isGround]; exact Bool.false_ne_true)
  | cif _ b ih =>
      intro h; exact ih ((Bool.and_eq_true .. |>.mp (by simpa only [isGround] using h)).2)
  | ctrl _ b ih =>
      intro h; exact ih ((Bool.and_eq_true .. |>.mp (by simpa only [isGround] using h)).2)
  | embed _ b ih =>
      intro h; exact ih ((Bool.and_eq_true .. |>.mp (by simpa only [isGround] using h)).2)
  | seq a b iha ihb =>
      intro h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp (by simpa only [isGround] using h)
      simp only [revCostOk, iha ha, ihb hb, Bool.and_self]

/-- **★★★ THE R-SPEC OF F2, ON THE CANONICAL PATH.**  `cost (inv g) = cost g`, ∀ `g` call-free,
∀ fuel at or above `depth g`, ∀ environment.  This is what `SPECS.md` §F2 asks for. -/
theorem cost?_elab_inv (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (g : Circ)
    (hg : g.hasCall = false) (m : Nat) (hm : depth g ≤ m) :
    Circ.cost? env aenv (elabAt genv aenv (m + 1) env (.inv g))
      = Circ.cost? env aenv (elabAt genv aenv m env g) := by
  show (Circ.reverse (elabAt genv aenv m env g)).costN? 0 env aenv = _
  exact costN?_reverse _
    (revCostOk_of_isGround _ (ground_of_elab genv aenv g hg m hm env)) 0 env aenv

/-- …at `circUnitary?`'s own default fuel, since `depth (.inv g) = depth g + 1`. -/
theorem cost?_elab_inv_default (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (g : Circ)
    (hg : g.hasCall = false) :
    Circ.cost? env aenv (elabAt genv aenv (depth (.inv g)) env (.inv g))
      = Circ.cost? env aenv (elabAt genv aenv (depth g) env g) :=
  cost?_elab_inv genv aenv env g hg (depth g) (le_refl _)

/-- **★ THE MISSING ARM, JUSTIFIED.**  Adding `| .inv b => b.costN? n env aenv` to `Circ.costN?`
would be SOUND: it returns exactly the tally of the circuit `.inv b` elaborates to — WITHOUT
unrolling a single loop.  That is the repair `SPECS.md` §F2 asks for, and the reason the shipped
G25 program has no parametric cost is that the arm is `none` instead. -/
theorem costN?_inv_arm (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (b : Circ) (n m : Nat)
    (hrev : revCostOk (elabAt genv aenv m env b) = true) :
    (elabAt genv aenv (m + 1) env (.inv b)).costN? n env aenv
      = (elabAt genv aenv m env b).costN? n env aenv :=
  costN?_reverse _ hrev n env aenv

/-- **THE R-SPEC OF F1.**  `cost (call f args) = cost ((body f)[args])` — a corollary of the
transport theorem, not a second induction. -/
theorem cost?_elab_call {genv : GadgetEnv} {aenv : ArrEnv} {env : VarEnv} {n : String}
    {d : GadgetDef} (h : genv.find n = some d) (args : List GExpr) (fuel : Nat) :
    Circ.cost? env aenv (elabAt genv aenv (fuel + 1) env (.call n args MapExpr.idM))
      = Circ.cost? env aenv (elabAt genv aenv fuel env
          (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))))) :=
  call_transports_every_property (Circ.cost? env aenv) h args fuel

/-- **THE R-SPEC OF F3 — `per primitive`, and the dictionary does not exist.**  A `prim` has NO
cost at any fuel: `costN?`'s `.prim` arm is `none` and elaboration only literalises its arguments.
Refusing is right (a named unitary must never read as a silent zero); the merge is the same
primitive dictionary the C-spec needs, carrying a `Cost` per name. -/
theorem cost?_elab_prim (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (n : String)
    (args : List GExpr) (fuel : Nat) :
    Circ.cost? env aenv (elabAt genv aenv fuel env (.prim n args)) = none := by
  cases fuel with
  | zero => rfl
  | succ f => rfl

/-! ## §D.6 — ATTRIBUTABLE NEGATIVE CONTROLS FOR THE R-SPEC

Each one names the clause of `revCostOk` it falsifies, so a failure is attributable to a condition
rather than to "the theorem".

⚠ These are the only kernel-checked claims in this file proved at a CLOSED term.  That is
deliberate and is the one place it is sound: a refutation is existential, so a single named
configuration settles it, whereas a confirmation at a closed term would be a unit test with a
kernel receipt (GATE 0).  The corresponding evaluations also appear in §E.3's UNTRUSTED `#guard`
column, so the two can be compared. -/

/-- **`.inv` — the clause is load-bearing.**  `Circ.reverse` PEELS an `.inv` node, so the reversed
circuit has a cost exactly where the original has none.  ∀ `q`, ∀ env, ∀ aenv.

⚠⚠ **RESTATED 2026-08-16 AT A *NESTED* `inv`, BECAUSE THE ONE-LEVEL VERSION IS NO LONGER TRUE.**
This theorem read `(Circ.inv (.X q)).costN? 0 env aenv = none` — correct while `Circ.costN?`'s
`.inv` arm was `none`.  That arm now charges the body's tally under `revCostOk` (`GateLang.lean`
§9), acting on the licence `costN?_inv_arm` below states, so a one-level `inv` HAS a cost and the
two sides AGREE (`costN?_reverse_agrees_at_one_inv`).  The peeling defect is still real one level
up: `revCostOk` refuses a nested `inv`, `Circ.reverse` peels the outer one, and the reversed
circuit has a cost exactly where the original has none. -/
theorem costN?_reverse_fails_at_nested_inv (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.reverse (.inv (.inv (.X q)))).costN? 0 env aenv = some { cliff := 1 }
      ∧ (Circ.inv (.inv (.X q))).costN? 0 env aenv = none :=
  ⟨rfl, rfl⟩

/-- ★ …and at ONE level the two now agree, which is what the widened arm buys. -/
theorem costN?_reverse_agrees_at_one_inv (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.reverse (.inv (.X q))).costN? 0 env aenv = (Circ.inv (.X q)).costN? 0 env aenv := rfl

theorem revCostOk_rejects_inv (q : GExpr) : revCostOk (.inv (.X q)) = false := rfl

/-- The witness for the ASCENDING-LOOP clause: a loop whose upper bound READS ITS OWN BINDER.  The
mirror substitution `v ↦ (lo+hi)-1-v` is evaluated inside the loop, where `v` is the trip index and
not the outer value — so the reversed loop charges three Cliffords where the forward loop charges
two Cliffords and a T. -/
def loopWit : Circ := .forRange "v" (.lit 0) (.var "v") (.Rz (.lit 0) (.var "v"))

theorem loopWit_revCostOk : revCostOk loopWit = false := rfl

/-- **THE REFUTATION.**  At `v ↦ 3` the two tallies differ, so the side condition is not
decoration. -/
theorem loopWit_costs_differ :
    loopWit.costN? 0 [("v", 3)] [] = some { t := 1, cliff := 2 }
      ∧ (Circ.reverse loopWit).costN? 0 [("v", 3)] [] = some { cliff := 3 } :=
  ⟨rfl, rfl⟩

theorem loopWit_refutes_unconditional_reverse :
    (Circ.reverse loopWit).costN? 0 [("v", 3)] [] ≠ loopWit.costN? 0 [("v", 3)] [] := by
  intro h
  have h3 : (3 : Nat) = 2 := congrArg (fun o => (o.getD ({} : Cost)).cliff) h
  omega

/-! # §E. NON-VACUITY

Every obligation above is guarded here by two things: a configuration where its hypotheses HOLD
(so it is not vacuously true), and a named configuration where its conclusion is FALSE (so it has
content).  §D.6 already did this for the R-spec; §E does it for the C-spec. -/

/-! ## §E.1 — THE HYPOTHESES ARE SATISFIABLE, AT AN ABSTRACT CONFIGURATION -/

/-- The C-spec's fragment is inhabited by something that is not a leaf: a flip followed by a CNOT,
at ANY register of two or more wires, ANY environment. -/
theorem selfInv_inhabited (dim : Nat) (h : 1 < dim) (env : VarEnv) (aenv : ArrEnv) :
    SelfInv dim env aenv (.seq (.X (.lit 0)) (.CX (.lit 0) (.lit 1))) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 + 0 < dim; omega
  · show 0 + 0 < dim; omega
  · show 0 + 1 < dim; omega
  · show ¬ (0 + 0 = 0 + 1); omega

/-- …and it survives an `embed`, which is where the offset threading is exercised. -/
theorem selfInv_inhabited_embedded (dim off : Nat) (h : off + 1 < dim) (env : VarEnv)
    (aenv : ArrEnv) :
    SelfInv dim env aenv (.embed (.lit off) (.CX (.lit 0) (.lit 1))) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 + off + 0 < dim; omega
  · show 0 + off + 1 < dim; omega
  · show ¬ (0 + off + 0 = 0 + off + 1); omega

/-! ### The C-spec FIRES on a PARAMETRIC gadget, not only on a leaf

⚠ The inhabitation above is of the fragment at a fixed term.  What the composition theorem needs is
the fragment at an ELABORATED term, and the elaborate of a loop is a fold — so this is an induction
on the trip count, at abstract `n`, abstract `dim` and abstract `env`.  Without it the C-spec would
be a theorem whose hypothesis nobody has met on anything loop-shaped. -/

/-- The X-layer of width `n`: `for v in 0..n do X v`. -/
def xLayer (n : Nat) : Circ := .forRange "v" (.lit 0) (.lit n) (.X (.var "v"))

/-- The unrolled cells are in the fragment whenever the band fits. -/
theorem selfInv_unrollAsc_X (dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ∀ n : Nat, n ≤ dim →
      SelfInv dim env aenv (unrollAsc (fun k => Circ.X (.lit (0 + k))) n) 0 := by
  intro n
  induction n with
  | zero => intro _; exact trivial
  | succ m ih =>
      intro h
      rw [unrollAsc_succ]
      refine ⟨ih (by omega), ?_⟩
      show 0 + (0 + m) < dim
      omega

/-- **★ THE COMPOSITION THEOREM FIRES AT EVERY WIDTH.**  `inv (xLayer n) ⨾ xLayer n`, elaborated
and lowered, is the identity channel — ∀ n, ∀ dim ≥ n, ∀ offset 0, ∀ environment.  The gadget is a
loop, so its elaborate is an `n`-fold `seq`, and every one of its cells had to be placed in the
fragment by the induction above. -/
theorem xLayer_inv_is_identity {dim : Nat} (hd : 0 < dim) (genv : GadgetEnv) (aenv : ArrEnv)
    (env : VarEnv) (n : Nat) (hn : n ≤ dim) :
    ∃ C : BaseCom dim,
        (elabAt genv aenv (depth (xLayer n) + 2) env (.seq (.inv (xLayer n)) (xLayer n))).toBaseCom
            aenv dim env 0 = some C
      ∧ ∀ ρ : DensityMat dim, c_eval C ρ = ρ := by
  refine inv_then_forward_is_identity hd genv aenv env 0 (xLayer n) rfl (depth (xLayer n))
    (le_refl _) ?_
  show SelfInv dim env aenv
      (elabAt genv aenv (1 + 1) env (.forRange "v" (.lit 0) (.lit n) (.X (.var "v")))) 0
  rw [elab_forRange genv aenv 1 env "v" (.lit 0) (.lit n) (.X (.var "v"))]
  simpa only [GExpr.eval, Nat.sub_zero] using selfInv_unrollAsc_X dim env aenv n hn

/-- The R-spec's side conditions hold for the same parametric gadget, at abstract `n`. -/
theorem xLayer_revCostOk (n : Nat) : revCostOk (xLayer n) = true := rfl

/-- **★★ THE R-SPEC FIRES ON THE LOOP ITSELF — WITH THE LOOP STILL A LOOP.**  `n` is abstract and
nothing is unrolled: this is the statement `circCostSym?` cannot make today, because
`Circ.costSymN` refuses `.inv` for want of exactly `costN?_reverse`. -/
theorem xLayer_cost_reverse (n k : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.reverse (xLayer n)).costN? k env aenv = (xLayer n).costN? k env aenv :=
  costN?_reverse (xLayer n) (xLayer_revCostOk n) k env aenv

/-- …and its canonical-path form: `cost (inv (xLayer n)) = cost (xLayer n)`, ∀ n. -/
theorem xLayer_cost_inv (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (n : Nat) :
    Circ.cost? env aenv (elabAt genv aenv (depth (xLayer n) + 1) env (.inv (xLayer n)))
      = Circ.cost? env aenv (elabAt genv aenv (depth (xLayer n)) env (xLayer n)) :=
  cost?_elab_inv genv aenv env (xLayer n) rfl (depth (xLayer n)) (le_refl _)

/-- A state the gadget MOVES: `X` on wire `n` flips bit `n` of the basis label.  The composition
result of §C then puts it back — so the C-spec is not a statement about a gadget that does
nothing. -/
theorem exF_moves_a_state (dim n : Nat) (h : n < dim) (f : Nat → Bool) :
    uc_eval (BaseUCom.X n : BaseUCom dim) * f_to_vec dim f
      = f_to_vec dim (update f n (!f n)) :=
  f_to_vec_X_uc_eval dim n h f

/-! ## §E.2 — WHERE THE C-SPEC IS FALSE

Three named configurations, one per hypothesis. -/

/-- **FALSE AT `CX q q`.**  The fragment REFUSES a CNOT on one wire — and `Circ.reverseOk`, the
language's own guard, ACCEPTS it (§A.1).  That disagreement is the W gap of F2: the guard on the
path is not the guard the semantics needs. -/
theorem selfInv_refutes_CX_on_one_wire (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (off : Nat) : ¬ SelfInv dim env aenv (.CX q q) off := by
  intro h
  exact h.2.2 rfl

/-- **FALSE OFF THE REGISTER.**  `not_cancels_X_out_of_band` (§B) is the Layer-2 half; this is the
Layer-1 half: the fragment refuses the same circuit, so the two agree on the boundary. -/
theorem selfInv_refutes_out_of_band (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (off : Nat) (h : dim ≤ off + q.eval env aenv) : ¬ SelfInv dim env aenv (.X q) off := by
  intro hs
  have hlt : off + q.eval env aenv < dim := hs
  omega

/-- **FALSE FOR `prim`, `call`, `Rz`, `measure`, `cif`, `ctrl` and every loop** — the fragment is
`False` there, and §C.3 shows why for the two that matter to this exercise: `toBaseCom` REFUSES a
`prim` and an un-inlined `call` outright, so no C-spec about them can be stated on the canonical
path at all until the primitive dictionary is merged in. -/
theorem selfInv_refutes_prim (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (n : String)
    (args : List GExpr) (off : Nat) : ¬ SelfInv dim env aenv (.prim n args) off := not_false

theorem selfInv_refutes_call (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (n : String)
    (args : List GExpr) (off : Nat) : ¬ SelfInv dim env aenv (.call n args MapExpr.idM) off := not_false

/-! ## §E.3 — THE UNTRUSTED COLUMN

`#guard` only.  Nothing below is a kernel-checked claim about the language; the numbers exist so a
reader can see the two tallies of §D.6's refutation without unfolding a fold by hand. -/

#guard (loopWit.costN? 0 [("v", 3)] []) == some { t := 1, cliff := 2 }
#guard ((Circ.reverse loopWit).costN? 0 [("v", 3)] []) == some { cliff := 3 }
-- ★ 2026-08-16 — was `== none`; the widened `.inv` arm charges the body, so the two AGREE here.
#guard ((Circ.inv (Circ.X (.lit 0))).costN? 0 [] []) == some { cliff := 1 }
#guard ((Circ.reverse (Circ.inv (Circ.X (.lit 0)))).costN? 0 [] []) == some { cliff := 1 }
-- …and the peel defect, moved one level up, where `revCostOk` still refuses.
#guard ((Circ.inv (Circ.inv (Circ.X (.lit 0)))).costN? 0 [] []) == none
#guard ((Circ.reverse (Circ.inv (Circ.inv (Circ.X (.lit 0))))).costN? 0 [] []) == some { cliff := 1 }
#guard revCostOk loopWit == false
#guard revCostOk (Circ.forRange "v" (.lit 0) (.var "n") (Circ.X (.var "v"))) == true


/-! ## VERIFIER GATE

`#verify_clean` prints the axiom set of a declaration and REJECTS any that depends on `sorryAx`
or on a custom axiom.  Every `theorem` of this file is listed — the count below equals the number
of `theorem` declarations above, so a new theorem that is not gated is visible as a mismatch. -/

#verify_clean FormalRV.Lang.ExF.reverseOk_refuses_what_reverse_returns_unchanged
#verify_clean FormalRV.Lang.ExF.reverseOk_accepts_CX_on_one_wire
#verify_clean FormalRV.Lang.ExF.elab_inv_unknown_call_is_the_forward_call
#verify_clean FormalRV.Lang.ExF.elab_inv_call_at_fuel_one
#verify_clean FormalRV.Lang.ExF.elab_inv_call_residue_is_not_ground
#verify_clean FormalRV.Lang.ExF.elab_inv_prim_is_the_forward_prim
#verify_clean FormalRV.Lang.ExF.elab_inv_prim_residue_is_ground
#verify_clean FormalRV.Lang.ExF.cancels_SKIP
#verify_clean FormalRV.Lang.ExF.cancels_X
#verify_clean FormalRV.Lang.ExF.cancels_H
#verify_clean FormalRV.Lang.ExF.cancels_CNOT
#verify_clean FormalRV.Lang.ExF.cancels_CCX
#verify_clean FormalRV.Lang.ExF.cancels_seq
#verify_clean FormalRV.Lang.ExF.not_cancels_of_zero
#verify_clean FormalRV.Lang.ExF.not_cancels_X_out_of_band
#verify_clean FormalRV.Lang.ExF.selfInv_cancels
#verify_clean FormalRV.Lang.ExF.inv_then_forward_is_identity
#verify_clean FormalRV.Lang.ExF.circUnitary?_call
#verify_clean FormalRV.Lang.ExF.call_transports_every_property
#verify_clean FormalRV.Lang.ExF.circUnitary?_prim
#verify_clean FormalRV.Lang.ExF.EnvEq.cons
#verify_clean FormalRV.Lang.ExF.eval_congr
#verify_clean FormalRV.Lang.ExF.evalPred_congr
#verify_clean FormalRV.Lang.ExF.envEq_shadow
#verify_clean FormalRV.Lang.ExF.envEq_swap
#verify_clean FormalRV.Lang.ExF.costN?_congr
#verify_clean FormalRV.Lang.ExF.subst_nil
#verify_clean FormalRV.Lang.ExF.substPred_nil
#verify_clean FormalRV.Lang.ExF.substE_nil
#verify_clean FormalRV.Lang.ExF.binders_substE
#verify_clean FormalRV.Lang.ExF.eval_subst_one
#verify_clean FormalRV.Lang.ExF.evalPred_subst_one
#verify_clean FormalRV.Lang.ExF.costN?_substE_one
#verify_clean FormalRV.Lang.ExF.cost_add_comm
#verify_clean FormalRV.Lang.ExF.cost_add_assoc
#verify_clean FormalRV.Lang.ExF.cost_add_right_comm
#verify_clean FormalRV.Lang.ExF.foldCost_eq
#verify_clean FormalRV.Lang.ExF.foldCost_congr
#verify_clean FormalRV.Lang.ExF.foldCost_perm
#verify_clean FormalRV.Lang.ExF.map_mirror_range
#verify_clean FormalRV.Lang.ExF.binders_reverse_subset
#verify_clean FormalRV.Lang.ExF.mirrorE_freeVars
#verify_clean FormalRV.Lang.ExF.mem_mirrorE_freeVars
#verify_clean FormalRV.Lang.ExF.costN?_reverse_forRange
#verify_clean FormalRV.Lang.ExF.costN?_reverse
#verify_clean FormalRV.Lang.ExF.revCostOk_of_isGround
#verify_clean FormalRV.Lang.ExF.cost?_elab_inv
#verify_clean FormalRV.Lang.ExF.cost?_elab_inv_default
#verify_clean FormalRV.Lang.ExF.costN?_inv_arm
#verify_clean FormalRV.Lang.ExF.cost?_elab_call
#verify_clean FormalRV.Lang.ExF.cost?_elab_prim
#verify_clean FormalRV.Lang.ExF.costN?_reverse_fails_at_nested_inv
#verify_clean FormalRV.Lang.ExF.costN?_reverse_agrees_at_one_inv
#verify_clean FormalRV.Lang.ExF.revCostOk_rejects_inv
#verify_clean FormalRV.Lang.ExF.loopWit_revCostOk
#verify_clean FormalRV.Lang.ExF.loopWit_costs_differ
#verify_clean FormalRV.Lang.ExF.loopWit_refutes_unconditional_reverse
#verify_clean FormalRV.Lang.ExF.selfInv_inhabited
#verify_clean FormalRV.Lang.ExF.selfInv_inhabited_embedded
#verify_clean FormalRV.Lang.ExF.selfInv_unrollAsc_X
#verify_clean FormalRV.Lang.ExF.xLayer_inv_is_identity
#verify_clean FormalRV.Lang.ExF.xLayer_revCostOk
#verify_clean FormalRV.Lang.ExF.xLayer_cost_reverse
#verify_clean FormalRV.Lang.ExF.xLayer_cost_inv
#verify_clean FormalRV.Lang.ExF.exF_moves_a_state
#verify_clean FormalRV.Lang.ExF.selfInv_refutes_CX_on_one_wire
#verify_clean FormalRV.Lang.ExF.selfInv_refutes_out_of_band
#verify_clean FormalRV.Lang.ExF.selfInv_refutes_prim
#verify_clean FormalRV.Lang.ExF.selfInv_refutes_call

end FormalRV.Lang.ExF

