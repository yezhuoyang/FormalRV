/-
  FormalRV.QParam.ExG_NestedShape — **EXERCISE G1: THE NESTED SHAPE.**

  The spec is `FormalRV/QParam/SPECS.md` §G1, and it is the compositionality test:

      outer `forRange` over `m`, inner `forRange` over `k`, body a `call` that BORROWS AND
      RETURNS an ancilla, all under an `embed`.

  Nothing here is a new semantics. The route is the canonical one and only that:

      Circ --[elabAt = Circ.instantiate]--> Circ --[Circ.toBaseCom]--> BaseCom
        --[comUnitary, Lang/Unitary.lean]--> BaseUCom --[uc_eval / c_eval]--> state

  and the resource route is the independent one:

      Circ --[elabAt]--> Circ --[Circ.cost? | Circ.footprint | Layering.layerWidths]--> Nat

  ## The five obligations, in `SPEC_NORM.md` order

  * `W`  `NestedWF` — pairwise wire distinctness across BOTH bands and the band-fits-`dim`
    conditions; `nested_W_binders` is the capture half, proved as ten equations rather than
    assumed. `nested_W_inhabited` exhibits a layout satisfying `W` at every `M`, `K`: a `W`
    nobody can satisfy makes everything below vacuous.
  * `S`  `nested_S` — the double composition, CONDITIONAL on the cell exactly as the spec asks.
    `Realises_unrollAsc` is the general rule ("every trip realises `F k` ⇒ the loop realises the
    fold"), used twice, once per loop. `nested_S_c_eval` is the same claim on the canonical
    density channel; `nested_S_confined` says only the accumulator moves.
  * `A`  `nested_A` — the ancilla is `|0⟩` after EVERY trip of EITHER loop (`partialAct`), by
    induction over both, hence at the end.
  * `R`  `nested_R_count` (an exact `Cost`, ∀ M ∀ K), `nested_R_depth` (★ every Toffoli touches
    the shared ancilla, so the ASAP schedule is fully serial: `2·M·K` layers of width 1 — E1's
    disjointness argument PROVABLY fails here, in contrast with B1), `nested_R_space` (★★ the
    ancilla is REUSED: `M + K + 2` wires while the gate count is `3·M·K`).
  * `N`  `nested_N_moves`, `nested_N_zero_trip`, `nested_N_binder_capture`, and
    `nested_N_false_at_alias` — a named configuration where the spec is FALSE, with `S` still
    true there, which is the whole point of the `A` category.

  ## ★★★ THE LEMMA THE SPEC SAID THE REPO DOES NOT HAVE

  `SPECS.md` §G1: *"space: the ancilla is REUSED across trips, so qubit count is NOT multiplied
  by the trip count. … it needs a cardinality/`Nodup` rule that the repo does not have."*

  It did not; it does now, as four general rules, none of them about this gadget:

      `nodup_eraseDups`         `∀ l, (List.eraseDups l).Nodup`   (core ships `mem_eraseDups`
                                                                   and no `Nodup` companion)
      `footprint_nodup`         the repo's own `Circ.footprint` is duplicate-free
      `footprint_length_le`     wires ⊆ L  ⇒  |footprint| ≤ |L|
      `wires_unrollAsc_subset`  every trip's wires ⊆ L  ⇒  the whole loop's wires ⊆ L

  Together: a loop over `n` trips that reuses one workspace has a footprint bounded by ONE
  trip's wire budget, not `n` times it. That is the GE2021 recycling claim in miniature, and it
  is the only reason `nested_R_space` is not `4·M·K`.

  ## ★★ AND THE DEPTH RULE, WHICH THE REPO ALSO DID NOT HAVE

  `Layering.lean` validates `toffoliDepth` by `#guard` only (its §4) and contains no theorem.
  `layerWidthsOf_serial` is the general statement of E1's second clause:

      every operation touches a common wire  ⇒  the ASAP schedule is FULLY SERIAL,
      i.e. `layerWidths = replicate (Toffoli count) 1`.

  It is the exact converse of B1's disjointness argument, and it is what makes "no parallelism"
  a theorem here rather than an observation.

  ## Provenance — what is REUSED and not re-derived

  * `FormalRV.QParam.Elab` — `elab_embed`, `elab_forRange`, `elab_call`, `unrollAsc`,
    `unrollAsc_succ`. Every Layer-1 rule comes from there.
  * `FormalRV.QParam.Unitary` — `comUnitary`, `comUnitary_useq`, `c_eval_pureOf_label`. The
    `BaseCom → BaseUCom` extractor is that module's; this file does not define a second.
  * `FormalRV.QParam.Ex1_ParallelH` — `eval_var_cons_ne` / `eval_var_cons_self` (binder
    discipline) and `funbool_to_nat_inj_lt` / `basis_vector_inj` (what upgrades §5's
    action-level counterexample into a refutation of the SPEC).
  * `FormalRV.Framework` — `f_to_vec_CCX`, `f_to_vec_CNOT_proved`, `update_*`.
  * `FormalRV.Shor.Program.{WiresFootprint, CostSym, Layering}` — the resource path.

  ## GATES

  No `sorry`, no `admit`, no `decide` / `native_decide`, no new `axiom`. No legacy rail:
  `Circ.denote`, `Circ.applyNat`, `dSem`, `Circ.runAt`, `toEGate`, `Circ.toGate`, `toGate!`,
  `Circ.toBaseCom!`, `denoteU`, `nd_eval`, `flatC` appear nowhere below except in this header.
-/
import FormalRV.QParam.Elab
import FormalRV.QParam.Unitary
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.Shor.Program.WiresFootprint
import FormalRV.Shor.Program.Layering
import FormalRV.Core.GateDecompositions
import FormalRV.Verifier.ProofGate

-- An auto-bound implicit in a THEOREM STATEMENT is a vacuity hazard (a mistyped identifier
-- silently becomes a fresh universal variable). Off, as in `Lang/Elab.lean`.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExG

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering
open FormalRV.QParam
open Matrix

/-! ## §1. LAYER 1 — PURE STRUCTURE

Every statement in this section is an equation between `Circ`s. `dim` does not appear and could
not: nothing here knows what a qubit is. -/

/-- **THE CELL** — the gadget the inner loop calls. It BORROWS the ancilla `a`, computes
    `x ∧ y` into it, spends it on `t`, and UNCOMPUTES it. Four formals, three gates.

    This is the smallest object with the property the exercise is about: the ancilla is written,
    read and restored *inside one trip*, so the next trip may use the same wire. -/
def andCell : GadgetDef where
  name   := "andCell"
  params := ["x", "y", "t", "a"]
  body   :=
    Circ.CCX (.var "x") (.var "y") (.var "a")
      ⨾ (Circ.CX (.var "a") (.var "t")
         ⨾ Circ.CCX (.var "x") (.var "y") (.var "a"))
  doc    := "borrow a, AND x y into it, XOR into t, uncompute"

/-- The gadget library the program is elaborated against. -/
def cellEnv : GadgetEnv := [andCell]

theorem cellEnv_find : cellEnv.find "andCell" = some andCell := rfl

/-- The GROUND cell — what one trip elaborates to. Still a `Circ`. -/
def cellCirc (x y t a : Nat) : Circ :=
  Circ.CCX (.lit x) (.lit y) (.lit a)
    ⨾ (Circ.CX (.lit a) (.lit t) ⨾ Circ.CCX (.lit x) (.lit y) (.lit a))

/-- **★ THE NESTED SHAPE.** Outer loop over `m`, inner loop over `k`, body a `call` that borrows
    and returns the ancilla, all under an `embed`. Every wire and every bound is a PARAMETER read
    from the ambient environment, so the object below is parametric in all seven. -/
def nested : Circ :=
  Circ.embed (.var "off")
    (Circ.forRange "m" (.lit 0) (.var "M")
      (Circ.forRange "k" (.lit 0) (.var "K")
        (Circ.call "andCell"
          [ .add (.var "xb") (.var "m")
          , .add (.var "yb") (.var "k")
          , .var "acc"
          , .var "anc" ] MapExpr.idM)))

/-! ### §1.1 The binder discipline — `W`, first half

E1's condition for a loop is that no name the body reads is the loop's own binder; F1's capture
condition is the same statement for a call's arguments, which `instantiate` evaluates in the
EXTENDED environment. Both are decided by these equations — and they are equations, not
assumptions. -/

/-- **`W` (binders).** Neither loop binder shadows any layout parameter the body reads. Ten
    equations, each a `rfl`, each load-bearing (`nested_N_binder_capture`). -/
theorem nested_W_binders :
    (("m" == "off") = false) ∧ (("m" == "K") = false) ∧ (("m" == "xb") = false)
    ∧ (("m" == "yb") = false) ∧ (("m" == "acc") = false) ∧ (("m" == "anc") = false)
    ∧ (("k" == "xb") = false) ∧ (("k" == "yb") = false) ∧ (("k" == "acc") = false)
    ∧ (("k" == "anc") = false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reading a layout parameter through BOTH loop binders. -/
theorem eval_thru_binders (w : String) (hm : ("m" == w) = false) (hk : ("k" == w) = false)
    (m k : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var w).eval (("k", k) :: ("m", m) :: env) aenv = (GExpr.var w).eval env aenv := by
  rw [Ex1.eval_var_cons_ne hk, Ex1.eval_var_cons_ne hm]

/-! ### §1.2 The call rule at the cell -/

/-- **ONE TRIP.** The call elaborates to the ground three-gate cell at the argument VALUES.
    Abstract fuel, abstract environment, abstract argument expressions. -/
theorem elab_cellCall (aenv : ArrEnv) (f : Nat) (env : VarEnv) (x y t a : GExpr) :
    elabAt cellEnv aenv (f + 4) env (Circ.call "andCell" [x, y, t, a] MapExpr.idM)
      = cellCirc (x.eval env aenv) (y.eval env aenv) (t.eval env aenv) (a.eval env aenv) :=
  (elab_call_idM cellEnv aenv (f + 3) env cellEnv_find [x, y, t, a]
    (m := MapExpr.idM) rfl).trans rfl

/-! ### §1.3 THE LAYER-1 THEOREM -/

/-- **★ THE NESTED ELABORATION IS THE DOUBLE COMPOSITION.** `∀ off, M, K, xb, yb, acc, anc`,
    `∀ fuel ≥ 7`, `∀ env`, `∀ aenv`. No loop is unrolled at a number and no gadget is evaluated:
    the two `unrollAsc`s are the abstract ACCUMULATE shapes of `Elab.lean`. -/
theorem elab_nested (aenv : ArrEnv) (f : Nat) (env : VarEnv) (off M K xb yb acc anc : Nat)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = M)
    (hK : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    elabAt cellEnv aenv (f + 7) env nested
      = Circ.embed (.lit off)
          (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M) := by
  rw [nested, elab_embed, hoff]
  congr 1
  rw [elab_forRange]
  show unrollAsc _ ((GExpr.var "M").eval env aenv - 0) = _
  rw [Nat.sub_zero, hM]
  congr 1
  funext m
  rw [elab_forRange]
  show unrollAsc _ ((GExpr.var "K").eval (("m", 0 + m) :: env) aenv - 0) = _
  rw [Nat.sub_zero, Ex1.eval_var_cons_ne (show ("m" == "K") = false from rfl), hK]
  congr 1
  funext k
  rw [elab_cellCall]
  have hx : (GExpr.add (.var "xb") (.var "m")).eval (("k", 0 + k) :: ("m", 0 + m) :: env) aenv
      = xb + m := by
    show (GExpr.var "xb").eval _ aenv + (GExpr.var "m").eval _ aenv = _
    rw [eval_thru_binders "xb" rfl rfl, hxb,
      Ex1.eval_var_cons_ne (show ("k" == "m") = false from rfl),
      Ex1.eval_var_cons_self, Nat.zero_add]
  have hy : (GExpr.add (.var "yb") (.var "k")).eval (("k", 0 + k) :: ("m", 0 + m) :: env) aenv
      = yb + k := by
    show (GExpr.var "yb").eval _ aenv + (GExpr.var "k").eval _ aenv = _
    rw [eval_thru_binders "yb" rfl rfl, hyb, Ex1.eval_var_cons_self, Nat.zero_add]
  show cellCirc ((GExpr.add (.var "xb") (.var "m")).eval (("k", 0 + k) :: ("m", 0 + m) :: env) aenv)
        ((GExpr.add (.var "yb") (.var "k")).eval (("k", 0 + k) :: ("m", 0 + m) :: env) aenv)
        ((GExpr.var "acc").eval (("k", 0 + k) :: ("m", 0 + m) :: env) aenv)
        ((GExpr.var "anc").eval (("k", 0 + k) :: ("m", 0 + m) :: env) aenv)
      = cellCirc (xb + m) (yb + k) acc anc
  rw [hx, hy, eval_thru_binders "acc" rfl rfl, eval_thru_binders "anc" rfl rfl, hacc, hanc]

/-! ## §2. LAYER 2 — THE TARGET

`Circ` does not appear in this section, and neither does `elabAt`, `GExpr` or an environment.
Delete §1 and §3-§5 and everything here still compiles. That separation IS the design under
test. -/

/-- **A `BaseCom` ACTS AS a bit-map.** The measurement-free command extracts to a unitary
    (`Lang.comUnitary`) and that unitary permutes computational basis states along `F`.

    A `Prop` about the TARGET: it takes no circuit and defines no semantics. -/
def ActsOnBasis {dim : Nat} (C : BaseCom dim) (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∃ u : BaseUCom dim, comUnitary C = some u ∧
    ∀ f : Nat → Bool, uc_eval u * f_to_vec dim f = f_to_vec dim (F f)

/-- The empty command acts as the identity. -/
theorem ActsOnBasis_cskip {dim : Nat} (hd : 0 < dim) :
    ActsOnBasis (Com.cskip : BaseCom dim) id := by
  refine ⟨BaseUCom.SKIP, rfl, fun f => ?_⟩
  rw [uc_eval_SKIP_eq_one hd, Matrix.one_mul]
  rfl

/-- **COMPOSITION.** `a` then `b` acts as `G ∘ F`. This is the only rule the loop folds use. -/
theorem ActsOnBasis_useq {dim : Nat} {a b : BaseCom dim}
    {F G : (Nat → Bool) → (Nat → Bool)}
    (ha : ActsOnBasis a F) (hb : ActsOnBasis b G) :
    ActsOnBasis (Com.useq a b) (fun f => G (F f)) := by
  obtain ⟨ua, hua, hfa⟩ := ha
  obtain ⟨ub, hub, hfb⟩ := hb
  refine ⟨UCom.seq ua ub, comUnitary_useq hua hub, fun f => ?_⟩
  rw [uc_eval_seq_mul, hfa, hfb]

/-- The Toffoli leaf, as `Circ.toBaseCom` emits it (`GateLangLower.lean:72`). -/
theorem ActsOnBasis_CCX {dim : Nat} (a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ActsOnBasis (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (Gate.CCX a b c)) : BaseCom dim)
      (fun f => update f c (xor (f c) (f a && f b))) := by
  refine ⟨FormalRV.BQAlgo.Gate.toUCom dim (Gate.CCX a b c), rfl, fun f => ?_⟩
  show uc_eval (BaseUCom.CCX a b c : BaseUCom dim) * f_to_vec dim f = _
  exact f_to_vec_CCX dim a b c f ha hb hc hab hac hbc

/-- The CNOT leaf, as `Circ.toBaseCom` emits it (`GateLangLower.lean:69`). -/
theorem ActsOnBasis_CX {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    ActsOnBasis (Com.embedU (BaseUCom.CNOT a b) : BaseCom dim)
      (fun f => update f b (xor (f b) (f a))) :=
  ⟨BaseUCom.CNOT a b, rfl, fun f => f_to_vec_CNOT_proved dim a b f ha hb hab⟩

/-! ### §2.1 The cell's action, and the ancilla invariant -/

/-- **THE CELL'S ACTION.** `t` receives `a ⊕ (x ∧ y)`; nothing else moves. Note what is NOT here:
    no update at `a`. The ancilla comes back unconditionally — which is exactly why one wire can
    serve every trip. -/
def cellAct (x y t a : Nat) (f : Nat → Bool) : Nat → Bool :=
  update f t (xor (f t) (xor (f a) (f x && f y)))

/-- **`A`, AT ONE TRIP.** The cell does not move the ancilla. Needs only `a ≠ t`. -/
theorem cellAct_ancilla (x y t a : Nat) (hat : a ≠ t) (f : Nat → Bool) :
    cellAct x y t a f a = f a :=
  update_neq f t a _ hat

/-- The cell moves NOTHING but its target — the confinement half. -/
theorem cellAct_off_target (x y t a w : Nat) (hwt : w ≠ t) (f : Nat → Bool) :
    cellAct x y t a f w = f w :=
  update_neq f t w _ hwt

/-- The `BaseCom` one trip lowers to. A `Nat`-indexed TARGET term; no `Circ`. -/
noncomputable def cellCom (dim x y t a : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (Gate.CCX x y a)))
    (Com.useq (Com.embedU (BaseUCom.CNOT a t))
      (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (Gate.CCX x y a))))

/-- **THE CELL IS `cellAct`.** Compute / spend / uncompute collapses to a single update at `t`.
    ∀ dim, ∀ four pairwise-distinct in-range wires. -/
theorem cellCom_acts {dim : Nat} (x y t a : Nat)
    (hx : x < dim) (hy : y < dim) (ht : t < dim) (ha : a < dim)
    (hxy : x ≠ y) (hxt : x ≠ t) (hxa : x ≠ a) (hyt : y ≠ t) (hya : y ≠ a) (hta : t ≠ a) :
    ActsOnBasis (cellCom dim x y t a) (cellAct x y t a) := by
  have h1 := ActsOnBasis_CCX (dim := dim) x y a hx hy ha hxy hxa hya
  have h2 := ActsOnBasis_CX (dim := dim) a t ha ht (Ne.symm hta)
  have hcomp := ActsOnBasis_useq h1 (ActsOnBasis_useq h2 h1)
  have hfun :
      (fun f : Nat → Bool =>
        (fun g : Nat → Bool => update g a (xor (g a) (g x && g y)))
          ((fun g : Nat → Bool => update g t (xor (g t) (g a)))
            ((fun g : Nat → Bool => update g a (xor (g a) (g x && g y))) f)))
        = cellAct x y t a := by
    funext f
    have hat : a ≠ t := Ne.symm hta
    simp only [update_eq, update_neq _ _ _ _ hta, update_neq _ _ _ _ hat,
      update_neq _ _ _ _ hxt, update_neq _ _ _ _ hxa,
      update_neq _ _ _ _ hyt, update_neq _ _ _ _ hya,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [update_comm _ t a _ _ hta, update_idem, update_self]
    rfl
  rw [← hfun]
  exact hcomp

/-! ### §2.2 The double fold — the target side of "the nested elaboration is the composition" -/

/-- The ACCUMULATE fold of a family of bit-maps, matching `Elab.unrollAsc`'s shape exactly:
    trip `n` runs LAST. -/
def foldAct (F : Nat → (Nat → Bool) → (Nat → Bool)) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0,     f => f
  | n + 1, f => F n (foldAct F n f)

theorem foldAct_zero (F : Nat → (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool) :
    foldAct F 0 f = f := rfl

theorem foldAct_succ (F : Nat → (Nat → Bool) → (Nat → Bool)) (n : Nat) (f : Nat → Bool) :
    foldAct F (n + 1) f = F n (foldAct F n f) := rfl

/-- **★ THE INVARIANT RULE.** A wire no cell moves is not moved by any number of trips. This is
    the induction the `A` obligation runs on, stated at an ABSTRACT family. -/
theorem foldAct_fixes (F : Nat → (Nat → Bool) → (Nat → Bool)) (w : Nat)
    (h : ∀ k (g : Nat → Bool), F k g w = g w) :
    ∀ (n : Nat) (f : Nat → Bool), foldAct F n f w = f w := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; rw [foldAct_succ, h, ih]

/-- One row of the nest: the inner loop at outer index `m`. -/
def rowAct (xb yb t a K m : Nat) : (Nat → Bool) → (Nat → Bool) :=
  foldAct (fun k => cellAct (xb + m) (yb + k) t a) K

/-- **THE WHOLE NEST'S ACTION** — the double composition. -/
def nestedAct (xb yb t a M K : Nat) : (Nat → Bool) → (Nat → Bool) :=
  foldAct (fun m => rowAct xb yb t a K m) M

/-- **THE STATE AFTER `m` COMPLETE OUTER TRIPS AND `j` INNER TRIPS OF ROW `m`** — the object the
    "clean after EVERY trip" obligation is about. -/
def partialAct (xb yb t a K m j : Nat) : (Nat → Bool) → (Nat → Bool) :=
  fun f => foldAct (fun k => cellAct (xb + m) (yb + k) t a) j
             (foldAct (fun m' => rowAct xb yb t a K m') m f)

theorem nestedAct_eq_partial (xb yb t a M K : Nat) :
    nestedAct xb yb t a M K = partialAct xb yb t a K M 0 := rfl

/-- **★ `A` ON THE TARGET: THE ANCILLA IS UNTOUCHED AFTER EVERY TRIP OF EITHER LOOP.**
    ∀ m, ∀ j — not merely at the end. Induction over both loops, via `foldAct_fixes` twice. -/
theorem partialAct_ancilla (xb yb t a K m j : Nat) (hat : a ≠ t) (f : Nat → Bool) :
    partialAct xb yb t a K m j f a = f a := by
  have hcell : ∀ (u k : Nat) (g : Nat → Bool), cellAct (xb + u) (yb + k) t a g a = g a :=
    fun u k g => cellAct_ancilla (xb + u) (yb + k) t a hat g
  have hrow : ∀ (m' : Nat) (g : Nat → Bool), rowAct xb yb t a K m' g a = g a :=
    fun m' g => foldAct_fixes _ a (fun k g' => hcell m' k g') K g
  show foldAct (fun k => cellAct (xb + m) (yb + k) t a) j
        (foldAct (fun m' => rowAct xb yb t a K m') m f) a = f a
  rw [foldAct_fixes _ a (fun k g => hcell m k g) j,
    foldAct_fixes _ a (fun m' g => hrow m' g) m]

/-- **CONFINEMENT.** The nest moves the accumulator and NOTHING else — not the data bands, not
    the ancilla, not any wire outside. -/
theorem nestedAct_confined (xb yb t a M K w : Nat) (hwt : w ≠ t) (f : Nat → Bool) :
    nestedAct xb yb t a M K f w = f w := by
  have hcell : ∀ (u k : Nat) (g : Nat → Bool), cellAct (xb + u) (yb + k) t a g w = g w :=
    fun u k g => cellAct_off_target (xb + u) (yb + k) t a w hwt g
  exact foldAct_fixes _ w
    (fun m g => foldAct_fixes _ w (fun k g' => hcell m k g') K g) M f

/-! ## §3. THE COMPOSITION — the `C`-spec

This is the only section where a `Circ` and a state appear in one statement. -/

/-- **THE PROGRAM REALISES A BIT-MAP.** One `Prop`, joining the shipped lowering to §2. -/
def Realises (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (c : Circ)
    (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C ∧ ActsOnBasis C F

theorem Realises_skip {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    Realises dim aenv env off Circ.skip id :=
  ⟨Com.cskip, rfl, ActsOnBasis_cskip hd⟩

theorem Realises_seq {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) {a b : Circ}
    {F G : (Nat → Bool) → (Nat → Bool)}
    (ha : Realises dim aenv env off a F) (hb : Realises dim aenv env off b G) :
    Realises dim aenv env off (a ⨾ b) (fun f => G (F f)) := by
  obtain ⟨Ca, hCa, hAa⟩ := ha
  obtain ⟨Cb, hCb, hAb⟩ := hb
  refine ⟨Com.useq Ca Cb, ?_, ActsOnBasis_useq hAa hAb⟩
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hCa, hCb]

/-- `embed` is a shift of the lowering's accumulator, nothing else. -/
theorem Realises_embed {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off o : Nat) {b : Circ}
    {F : (Nat → Bool) → (Nat → Bool)}
    (hb : Realises dim aenv env (off + o) b F) :
    Realises dim aenv env off (Circ.embed (.lit o) b) F := hb

/-- **★★ THE LOOP RULE FOR CORRECTNESS.** If every trip realises its own bit-map, the ascending
    loop realises the fold — ∀ trip count, at an ABSTRACT body family. This is the rule the
    exercise tests, and it is used TWICE below, once per loop. -/
theorem Realises_unrollAsc {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (F : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ n : Nat, (∀ k, k < n → Realises dim aenv env off (g k) (F k)) →
      Realises dim aenv env off (unrollAsc g n) (foldAct F n) := by
  intro n
  induction n with
  | zero => intro _; exact Realises_skip hd aenv env off
  | succ n ih =>
      intro h
      rw [unrollAsc_succ]
      show Realises dim aenv env off _ (fun f => F n (foldAct F n f))
      exact Realises_seq aenv env off (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

/-- The ground cell, lowered. `off` is accumulated by the LOWERING: elaboration does not push
    offsets into leaves (`Elab.elab_embed_is_not_flattened`). -/
theorem toBaseCom_cellCirc (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off x y t a : Nat) :
    (cellCirc x y t a).toBaseCom aenv dim env off
      = some (cellCom dim (off + x) (off + y) (off + t) (off + a)) := rfl

/-- One trip of the nest, on the canonical path. -/
theorem Realises_cellCirc {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off x y t a : Nat)
    (hx : off + x < dim) (hy : off + y < dim) (ht : off + t < dim) (ha : off + a < dim)
    (hxy : x ≠ y) (hxt : x ≠ t) (hxa : x ≠ a) (hyt : y ≠ t) (hya : y ≠ a) (hta : t ≠ a) :
    Realises dim aenv env off (cellCirc x y t a)
      (cellAct (off + x) (off + y) (off + t) (off + a)) :=
  ⟨cellCom dim (off + x) (off + y) (off + t) (off + a), rfl,
    cellCom_acts _ _ _ _ hx hy ht ha
      (fun h => hxy (Nat.add_left_cancel h)) (fun h => hxt (Nat.add_left_cancel h))
      (fun h => hxa (Nat.add_left_cancel h)) (fun h => hyt (Nat.add_left_cancel h))
      (fun h => hya (Nat.add_left_cancel h)) (fun h => hta (Nat.add_left_cancel h))⟩

/-! ### §3.1 `W` — the well-formedness bundle -/

/-- **`W`.** Every side condition without which the gadget is not the gadget it claims to be:
    the two bands are disjoint from each other and from both singleton wires, and everything the
    program touches fits inside `dim` once shifted by `off`.

    The binder half of `W` is `nested_W_binders`; it is discharged there and appears as a
    hypothesis nowhere, which is the honest place for a condition that is decidable. -/
structure NestedWF (dim off xb yb acc anc M K : Nat) : Prop where
  /-- the two data bands do not overlap, anywhere either loop reaches -/
  xy     : ∀ m, m < M → ∀ k, k < K → xb + m ≠ yb + k
  /-- the accumulator is not in the `x` band … -/
  xacc   : ∀ m, m < M → xb + m ≠ acc
  /-- … nor is the ancilla -/
  xanc   : ∀ m, m < M → xb + m ≠ anc
  yacc   : ∀ k, k < K → yb + k ≠ acc
  yanc   : ∀ k, k < K → yb + k ≠ anc
  /-- ★ the ancilla is not the accumulator: without this `A` is a claim about the output -/
  accanc : acc ≠ anc
  xdim   : ∀ m, m < M → off + (xb + m) < dim
  ydim   : ∀ k, k < K → off + (yb + k) < dim
  accdim : off + acc < dim
  ancdim : off + anc < dim

/-- **`W` IS SATISFIABLE, AT EVERY WIDTH.** The contiguous layout `x | y | acc | anc` inside
    `dim = off + M + K + 2`. An unsatisfiable `W` makes every theorem below vacuous; this is the
    control against that. -/
theorem nested_W_inhabited (off M K : Nat) :
    NestedWF (off + (M + K + 2)) off 0 M (M + K) (M + K + 1) M K where
  xy     := fun _ hm _ hk => by omega
  xacc   := fun _ hm => by omega
  xanc   := fun _ hm => by omega
  yacc   := fun _ hk => by omega
  yanc   := fun _ hk => by omega
  accanc := by omega
  xdim   := fun _ hm => by omega
  ydim   := fun _ hk => by omega
  accdim := by omega
  ancdim := by omega

/-! ### §3.2 `S` — THE C-SPEC -/

/-- **★★★ `S` — THE NESTED GADGET REALISES THE DOUBLE COMPOSITION.**

    ∀ `dim > 0`, ∀ `off, M, K, xb, yb, acc, anc` satisfying `W`, ∀ fuel `≥ 7`, ∀ `env`, ∀ `aenv`:
    the program elaborates, lowers, extracts, and the extracted unitary permutes every
    computational basis state along `nestedAct`.

    "The gadget is correct given the inner one is" is literal: `Realises_cellCirc` is the only
    fact about the body that enters, and it enters through `Realises_unrollAsc`, twice. -/
theorem nested_S {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off M K xb yb acc anc : Nat) (wf : NestedWF dim off xb yb acc anc M K)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = M)
    (hK : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    Realises dim aenv env 0 (elabAt cellEnv aenv (f + 7) env nested)
      (nestedAct (off + xb) (off + yb) (off + acc) (off + anc) M K) := by
  rw [elab_nested aenv f env off M K xb yb acc anc hoff hM hK hxb hyb hacc hanc]
  refine Realises_embed aenv env 0 off ?_
  rw [Nat.zero_add]
  show Realises dim aenv env off _
    (foldAct (fun m => rowAct (off + xb) (off + yb) (off + acc) (off + anc) K m) M)
  refine Realises_unrollAsc hd aenv env off _ _ M (fun m hm => ?_)
  show Realises dim aenv env off _
    (foldAct (fun k => cellAct ((off + xb) + m) ((off + yb) + k) (off + acc) (off + anc)) K)
  refine Realises_unrollAsc hd aenv env off _ _ K (fun k hk => ?_)
  have h := Realises_cellCirc (dim := dim) aenv env off (xb + m) (yb + k) acc anc
      (wf.xdim m hm) (wf.ydim k hk) wf.accdim wf.ancdim
      (wf.xy m hm k hk) (wf.xacc m hm) (wf.xanc m hm) (wf.yacc k hk) (wf.yanc k hk) wf.accanc
  rw [show off + (xb + m) = (off + xb) + m from (Nat.add_assoc off xb m).symm,
    show off + (yb + k) = (off + yb) + k from (Nat.add_assoc off yb k).symm] at h
  exact h

/-- **`S`, ON THE CANONICAL DENSITY CHANNEL.** The same claim through `c_eval` and the repo's own
    `|f⟩⟨f|` — the form a caller downstream of the lowering wants. -/
theorem nested_S_c_eval {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off M K xb yb acc anc : Nat) (wf : NestedWF dim off xb yb acc anc M K)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = M)
    (hK : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    ∃ C : BaseCom dim,
      (elabAt cellEnv aenv (f + 7) env nested).toBaseCom aenv dim env 0 = some C
      ∧ ∀ fb : Nat → Bool,
          c_eval C (pureOf dim fb)
            = pureOf dim (nestedAct (off + xb) (off + yb) (off + acc) (off + anc) M K fb) := by
  obtain ⟨C, hC, u, hu, hact⟩ :=
    nested_S hd aenv f env off M K xb yb acc anc wf hoff hM hK hxb hyb hacc hanc
  exact ⟨C, hC, fun fb => c_eval_pureOf_label hd C u hu fb _ (hact fb)⟩

/-- **`S`, CONFINEMENT HALF.** Everything except the accumulator comes back unchanged. -/
theorem nested_S_confined (off xb yb acc anc M K w : Nat) (hw : w ≠ off + acc)
    (fb : Nat → Bool) :
    nestedAct (off + xb) (off + yb) (off + acc) (off + anc) M K fb w = fb w :=
  nestedAct_confined _ _ _ _ M K w hw fb

/-! ### §3.3 `A` — ANCILLA CLEANLINESS -/

/-- **★★ `A` — THE BORROWED WIRE IS `|0⟩` AFTER EVERY TRIP OF EITHER LOOP.**

    ∀ m, ∀ j: not only at the end. The obligation is stated on the state the program actually
    reaches, which is why it is `partialAct` and not `nestedAct`. -/
theorem nested_A (off xb yb acc anc K : Nat) (haccanc : acc ≠ anc)
    (fb : Nat → Bool) (h0 : fb (off + anc) = false) (m j : Nat) :
    partialAct (off + xb) (off + yb) (off + acc) (off + anc) K m j fb (off + anc) = false := by
  rw [partialAct_ancilla _ _ _ _ _ _ _
    (fun h => haccanc (Nat.add_left_cancel h).symm) fb, h0]

/-- …and therefore at the end. -/
theorem nested_A_at_end (off xb yb acc anc M K : Nat) (haccanc : acc ≠ anc)
    (fb : Nat → Bool) (h0 : fb (off + anc) = false) :
    nestedAct (off + xb) (off + yb) (off + acc) (off + anc) M K fb (off + anc) = false :=
  nested_A off xb yb acc anc K haccanc fb h0 M 0

/-- **THE PROGRAM PREFIX** — `m` complete outer trips, then `j` inner trips of row `m`. This is
    a `Circ`: "after every trip" is a claim about a program the machine actually runs, not only
    about an intermediate value of a fold. -/
def nestedPrefix (K xb yb acc anc m j : Nat) : Circ :=
  unrollAsc (fun m' => unrollAsc (fun k => cellCirc (xb + m') (yb + k) acc anc) K) m
    ⨾ unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) j

/-- **★★ EVERY PREFIX OF THE PROGRAM REALISES THE CORRESPONDING PREFIX OF THE FOLD.** So the
    `A` obligation below is about the state the hardware is in mid-loop. -/
theorem Realises_nestedPrefix {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off M K xb yb acc anc m j : Nat) (wf : NestedWF dim off xb yb acc anc M K)
    (hm : m < M) (hj : j ≤ K) :
    Realises dim aenv env 0 (Circ.embed (.lit off) (nestedPrefix K xb yb acc anc m j))
      (partialAct (off + xb) (off + yb) (off + acc) (off + anc) K m j) := by
  have cell : ∀ u, u < M → ∀ k, k < K →
      Realises dim aenv env off (cellCirc (xb + u) (yb + k) acc anc)
        (cellAct ((off + xb) + u) ((off + yb) + k) (off + acc) (off + anc)) := by
    intro u hu k hk
    have h := Realises_cellCirc (dim := dim) aenv env off (xb + u) (yb + k) acc anc
        (wf.xdim u hu) (wf.ydim k hk) wf.accdim wf.ancdim
        (wf.xy u hu k hk) (wf.xacc u hu) (wf.xanc u hu) (wf.yacc k hk) (wf.yanc k hk) wf.accanc
    rw [show off + (xb + u) = (off + xb) + u from (Nat.add_assoc off xb u).symm,
      show off + (yb + k) = (off + yb) + k from (Nat.add_assoc off yb k).symm] at h
    exact h
  refine Realises_embed aenv env 0 off ?_
  rw [Nat.zero_add]
  show Realises dim aenv env off _
    (fun f => foldAct (fun k => cellAct ((off + xb) + m) ((off + yb) + k) (off + acc)
                (off + anc)) j
      (foldAct (fun m' => rowAct (off + xb) (off + yb) (off + acc) (off + anc) K m') m f))
  refine Realises_seq aenv env off ?_ ?_
  · refine Realises_unrollAsc hd aenv env off _ _ m (fun u hu => ?_)
    show Realises dim aenv env off _
      (foldAct (fun k => cellAct ((off + xb) + u) ((off + yb) + k) (off + acc) (off + anc)) K)
    exact Realises_unrollAsc hd aenv env off _ _ K
      (fun k hk => cell u (Nat.lt_trans hu hm) k hk)
  · exact Realises_unrollAsc hd aenv env off _ _ j
      (fun k hk => cell m hm k (Nat.lt_of_lt_of_le hk hj))

/-- **★★★ `A` ON THE PROGRAM.** After `m` outer trips and `j` inner trips — for EVERY `m < M` and
    EVERY `j ≤ K` — the program's own lowering leaves the borrowed wire in `|0⟩`. -/
theorem nested_A_program {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off M K xb yb acc anc m j : Nat) (wf : NestedWF dim off xb yb acc anc M K)
    (hm : m < M) (hj : j ≤ K) (fb : Nat → Bool) (h0 : fb (off + anc) = false) :
    ∃ C : BaseCom dim,
      (Circ.embed (.lit off) (nestedPrefix K xb yb acc anc m j)).toBaseCom aenv dim env 0
        = some C
      ∧ c_eval C (pureOf dim fb)
          = pureOf dim (partialAct (off + xb) (off + yb) (off + acc) (off + anc) K m j fb)
      ∧ partialAct (off + xb) (off + yb) (off + acc) (off + anc) K m j fb (off + anc) = false := by
  obtain ⟨C, hC, u, hu, hact⟩ :=
    Realises_nestedPrefix hd aenv env off M K xb yb acc anc m j wf hm hj
  exact ⟨C, hC, c_eval_pureOf_label hd C u hu fb _ (hact fb),
    nested_A off xb yb acc anc K wf.accanc fb h0 m j⟩

/-! ## §4. RESOURCE — the independent path

Nothing in this section mentions a state, a matrix or `dim`. It shares exactly one thing with
§3: the Layer-1 elaboration. -/

/-! ### §4.1 `R` count -/

theorem cost_scale_zero (c : Cost) : Cost.scale 0 c = {} := by
  simp [Cost.scale]

theorem cost_scale_succ (n : Nat) (c : Cost) :
    Cost.scale (n + 1) c = Cost.scale n c + c := by
  show _ = Cost.add _ _
  simp only [Cost.scale, Cost.add, Nat.succ_mul]

/-- **★ THE COUNT RULE FOR A LOOP.** An index-independent body costs `n ×` its own cost, ∀ n, at
    an ABSTRACT body family. -/
theorem costN?_unrollAsc (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) (c : Cost) :
    ∀ n : Nat, (∀ k, k < n → (g k).costN? 0 env aenv = some c) →
      (unrollAsc g n).costN? 0 env aenv = some (Cost.scale n c) := by
  intro n
  induction n with
  | zero => intro _; rw [unrollAsc_zero, cost_scale_zero]; rfl
  | succ n ih =>
      intro h
      rw [unrollAsc_succ]
      show (match (unrollAsc g n).costN? 0 env aenv, (g n).costN? 0 env aenv with
            | some x, some y => some (x + y)
            | _, _ => none) = _
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n),
        cost_scale_succ]

/-- The cost of one trip: two Toffoli (14 T) and one CNOT. -/
theorem costN?_cellCirc (env : VarEnv) (aenv : ArrEnv) (x y t a : Nat) :
    (cellCirc x y t a).costN? 0 env aenv = some { t := 14, toff := 2, cliff := 1 } := rfl

/-- **★★ `R` count — THE EXACT COST, ∀ M ∀ K.** `outer · inner · cost(body)`, as the spec asks,
    and an EQUATION on the shipped `Circ.cost?`, not a bound. -/
theorem nested_R_count (aenv : ArrEnv) (f : Nat) (env : VarEnv) (off M K xb yb acc anc : Nat)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = M)
    (hK : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    Circ.cost? env aenv (elabAt cellEnv aenv (f + 7) env nested)
      = some { t := 14 * (M * K), toff := 2 * (M * K), cliff := M * K } := by
  rw [elab_nested aenv f env off M K xb yb acc anc hoff hM hK hxb hyb hacc hanc]
  show (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M).costN?
      0 env aenv = _
  rw [costN?_unrollAsc env aenv _ (Cost.scale K { t := 14, toff := 2, cliff := 1 }) M
      (fun m _ => costN?_unrollAsc env aenv _ _ K (fun k _ => costN?_cellCirc env aenv _ _ _ _))]
  refine congrArg some ?_
  simp only [Cost.scale]
  congr 1 <;> ring

/-! ### §4.2 `R` space — ★★★ THE ANCILLA IS REUSED

This is the obligation `SPECS.md` flags as needing a rule the repo does not have. The four
lemmas below are that rule, and none of them mentions this gadget. -/

/-- **THE MISSING `Nodup` RULE, PART 1 (the accumulator invariant).** -/
theorem nodup_eraseDupsBy_loop :
    ∀ (l acc : List Nat), acc.Nodup →
      (List.eraseDupsBy.loop (fun x y => x == y) l acc).Nodup := by
  intro l
  induction l with
  | nil => intro acc h; exact List.nodup_reverse.mpr h
  | cons a t ih =>
      intro acc h
      have hstep : List.eraseDupsBy.loop (fun x y => x == y) (a :: t) acc
          = (match acc.any (fun b => a == b) with
             | true  => List.eraseDupsBy.loop (fun x y => x == y) t acc
             | false => List.eraseDupsBy.loop (fun x y => x == y) t (a :: acc)) := rfl
      rw [hstep]
      cases hq : acc.any (fun b => a == b) with
      | true => simpa using ih acc h
      | false =>
          simp only
          refine ih (a :: acc) (List.nodup_cons.mpr ⟨?_, h⟩)
          simp only [List.any_eq_false] at hq
          intro hmem
          exact hq a hmem (by simp)

/-- **THE MISSING `Nodup` RULE, PART 1.** `List.eraseDups` really does deduplicate. Lean core
    ships `List.mem_eraseDups` and no `Nodup` companion, so every length claim about a footprint
    was previously unstatable. -/
theorem nodup_eraseDups (l : List Nat) : l.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop l [] List.nodup_nil

/-- **PART 2.** The repo's own `Circ.footprint` is duplicate-free
    (`footprint = wires.eraseDups.mergeSort`, and `mergeSort` is a permutation). -/
theorem footprint_nodup (env : VarEnv) (aenv : ArrEnv) (c : Circ) :
    (Circ.footprint env aenv c).Nodup :=
  ((List.mergeSort_perm (Circ.wires env aenv c).eraseDups
      (· ≤ ·)).nodup_iff).mpr (nodup_eraseDups _)

theorem mem_footprint_iff (env : VarEnv) (aenv : ArrEnv) (c : Circ) (w : Nat) :
    w ∈ Circ.footprint env aenv c ↔ w ∈ Circ.wires env aenv c := by
  have hperm := List.mergeSort_perm (Circ.wires env aenv c).eraseDups (· ≤ ·)
  constructor
  · intro h; exact List.mem_eraseDups.mp (hperm.mem_iff.mp h)
  · intro h; exact hperm.mem_iff.mpr (List.mem_eraseDups.mpr h)

/-- **★★★ THE CARDINALITY RULE.** A wire budget that COVERS the circuit bounds its footprint —
    counting each wire once, however many gates use it. This is the only reason a reused ancilla
    costs one qubit rather than one per trip. -/
theorem footprint_length_le (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List Nat)
    (h : ∀ w ∈ Circ.wires env aenv c, w ∈ L) :
    (Circ.footprint env aenv c).length ≤ L.length :=
  (List.subperm_of_subset (footprint_nodup env aenv c)
    (fun w hw => h w ((mem_footprint_iff env aenv c w).mp hw))).length_le

/-- **★★★ THE REUSE RULE.** The wires of a loop are the UNION over its trips — so a budget that
    covers ONE trip covers ALL of them. ∀ n, at an abstract body family. -/
theorem wires_unrollAsc_subset (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) (L : List Nat) :
    ∀ n : Nat, (∀ k, k < n → ∀ w ∈ Circ.wires env aenv (g k), w ∈ L) →
      ∀ w ∈ Circ.wires env aenv (unrollAsc g n), w ∈ L := by
  intro n
  induction n with
  | zero =>
      intro _ w hw
      rw [unrollAsc_zero] at hw
      exact absurd hw (by simp [Circ.wires])
  | succ n ih =>
      intro h w hw
      rw [unrollAsc_succ, Circ.wires_seq] at hw
      rcases List.mem_append.mp hw with h1 | h2
      · exact ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) w h1
      · exact h n (Nat.lt_succ_self n) w h2

/-- The wires ONE trip touches — three gates, four distinct wires. -/
theorem wires_cellCirc (env : VarEnv) (aenv : ArrEnv) (x y t a : Nat) :
    Circ.wires env aenv (cellCirc x y t a) = [x, y, a, a, t, x, y, a] := rfl

/-- The wire budget of the nested gadget: the two bands, the accumulator, and the ONE ancilla. -/
def wireBudget (xb yb acc anc M K : Nat) : List Nat :=
  (List.range M).map (fun m => xb + m)
    ++ (List.range K).map (fun k => yb + k)
    ++ [acc, anc]

theorem wireBudget_length (xb yb acc anc M K : Nat) :
    (wireBudget xb yb acc anc M K).length = M + K + 2 := by
  simp [wireBudget, Nat.add_assoc]

theorem mem_wireBudget_x (xb yb acc anc M K m : Nat) (hm : m < M) :
    xb + m ∈ wireBudget xb yb acc anc M K := by
  have h : xb + m ∈ (List.range M).map (fun m => xb + m) :=
    List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
  exact List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_wireBudget_y (xb yb acc anc M K k : Nat) (hk : k < K) :
    yb + k ∈ wireBudget xb yb acc anc M K := by
  have h : yb + k ∈ (List.range K).map (fun k => yb + k) :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_wireBudget_acc (xb yb acc anc M K : Nat) :
    acc ∈ wireBudget xb yb acc anc M K := by
  have h : acc ∈ [acc, anc] := List.mem_cons_self ..
  exact List.mem_append_right _ h

theorem mem_wireBudget_anc (xb yb acc anc M K : Nat) :
    anc ∈ wireBudget xb yb acc anc M K := by
  have h : anc ∈ [acc, anc] := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  exact List.mem_append_right _ h

/-- Every wire the whole nest touches is in the budget — the containment `footprint_length_le`
    consumes. This is where the REUSE happens: `M·K` trips, one budget. -/
theorem nested_wires_subset (env : VarEnv) (aenv : ArrEnv) (M K xb yb acc anc : Nat) :
    ∀ w ∈ Circ.wires env aenv
        (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M),
      w ∈ wireBudget xb yb acc anc M K := by
  refine wires_unrollAsc_subset env aenv _ _ M (fun m hm => ?_)
  refine wires_unrollAsc_subset env aenv _ _ K (fun k hk w hw => ?_)
  rw [wires_cellCirc] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h
  · exact h ▸ mem_wireBudget_x xb yb acc anc M K m hm
  · exact h ▸ mem_wireBudget_y xb yb acc anc M K k hk
  · exact h ▸ mem_wireBudget_anc xb yb acc anc M K
  · exact h ▸ mem_wireBudget_anc xb yb acc anc M K
  · exact h ▸ mem_wireBudget_acc xb yb acc anc M K
  · exact h ▸ mem_wireBudget_x xb yb acc anc M K m hm
  · exact h ▸ mem_wireBudget_y xb yb acc anc M K k hk
  · exact h ▸ mem_wireBudget_anc xb yb acc anc M K

/-- **★★★★ `R` SPACE — THE QUBIT COUNT IS NOT MULTIPLIED BY THE TRIP COUNT.**

    `M + K + 2` wires, ∀ M ∀ K — while `nested_R_count` says the gate count is `3·M·K`. The
    ancilla appears once in the budget and is used `M·K` times. This is the GE2021 recycling
    claim in miniature, and it is the obligation the spec said the repo could not state. -/
theorem nested_R_space (aenv : ArrEnv) (f : Nat) (env : VarEnv) (off M K xb yb acc anc : Nat)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = M)
    (hK : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    (Circ.footprint env aenv (elabAt cellEnv aenv (f + 7) env nested)).length ≤ M + K + 2 := by
  rw [elab_nested aenv f env off M K xb yb acc anc hoff hM hK hxb hyb hacc hanc]
  have hlen : ((wireBudget xb yb acc anc M K).map (fun v => off + v)).length = M + K + 2 := by
    rw [List.length_map, wireBudget_length]
  rw [← hlen]
  refine footprint_length_le env aenv _ _ (fun w hw => ?_)
  have hemb : Circ.wires env aenv
      (Circ.embed (.lit off)
        (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M))
      = (Circ.wires env aenv
          (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M)).map
            (fun v => off + v) := rfl
  rw [hemb] at hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact List.mem_map.mpr ⟨v, nested_wires_subset env aenv M K xb yb acc anc v hv, rfl⟩

/-- **★ SPACE IS ADDITIVE WHILE COUNT IS MULTIPLICATIVE.** At `M = K = n`: at most `2n + 2`
    qubits and exactly `2n²` Toffoli. The gap IS the recycling. -/
theorem nested_R_space_vs_count (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off n xb yb acc anc : Nat)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = n)
    (hK : (GExpr.var "K").eval env aenv = n)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    (Circ.footprint env aenv (elabAt cellEnv aenv (f + 7) env nested)).length ≤ 2 * n + 2
    ∧ ((Circ.cost? env aenv (elabAt cellEnv aenv (f + 7) env nested)).map Cost.toff)
        = some (2 * (n * n)) := by
  constructor
  · have h := nested_R_space aenv f env off n n xb yb acc anc hoff hM hK hxb hyb hacc hanc
    omega
  · rw [nested_R_count aenv f env off n n xb yb acc anc hoff hM hK hxb hyb hacc hanc]
    rfl

/-! ### §4.3 `R` depth — ★ E1's DISJOINTNESS ARGUMENT PROVABLY FAILS HERE

B1 gets depth `1` because its `n` gates sit on pairwise-DISJOINT wires. Here every one of the
`2·M·K` Toffolis touches the SAME borrowed wire, so no two can share a layer and the ASAP
schedule is fully SERIAL. That contrast is what E1's `R` line is about, and the rule below is its
second clause, proved once and for all.

⚠ `FormalRV/Shor/Program/Layering.lean` validates `toffoliDepth` / `maxLayerWidth` by `#guard`
alone (its §4: eight sizes of `serialChain` and `disjointLayer`); the module contains no theorem.
Sibling exercises in this directory state what the schedule IGNORES (Clifford-blindness);
`layerWidthsOf_serial` states what it DOES, at an abstract operation list. -/

/-! #### The `Array` facts the ASAP scheduler runs on -/

theorem getD_modify_cases (arr : Array Nat) (i q v : Nat) :
    (arr.modify i (fun _ => v)).getD q 0 = v
    ∨ (arr.modify i (fun _ => v)).getD q 0 = arr.getD q 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  by_cases h : i = q
  · subst h
    cases arr[i]? with
    | none => right; simp
    | some w => left; simp
  · right; simp [h]

theorem getD_modify_eq (arr : Array Nat) (i v : Nat) (h : i < arr.size) :
    (arr.modify i (fun _ => v)).getD i 0 = v := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  simp [Array.getElem?_eq_getElem h]

theorem getD_modify_ne (arr : Array Nat) (i q v : Nat) (h : i ≠ q) :
    (arr.modify i (fun _ => v)).getD q 0 = arr.getD q 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  simp [h]

theorem getD_replicate_zero (n q : Nat) : (Array.replicate n 0).getD q 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem foldl_modify_size (v : Nat) : ∀ (s : List Nat) (arr : Array Nat),
    (s.foldl (fun a i => a.modify i (fun _ => v)) arr).size = arr.size := by
  intro s
  induction s with
  | nil => intro arr; rfl
  | cons a t ih => intro arr; rw [List.foldl_cons, ih, Array.size_modify]

theorem foldl_modify_notMem (v : Nat) : ∀ (s : List Nat) (arr : Array Nat) (q : Nat),
    q ∉ s → (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = arr.getD q 0 := by
  intro s
  induction s with
  | nil => intro arr q _; rfl
  | cons a t ih =>
      intro arr q hq
      have hane : a ≠ q := by
        intro h; subst h; exact hq (List.mem_cons_self ..)
      rw [List.foldl_cons, ih _ q (fun hm => hq (List.mem_cons_of_mem _ hm)),
        getD_modify_ne _ _ _ _ hane]

theorem foldl_modify_mem (v : Nat) : ∀ (s : List Nat) (arr : Array Nat) (q : Nat),
    q ∈ s → q < arr.size → (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = v := by
  intro s
  induction s with
  | nil => intro _ q hq _; exact absurd hq (by simp)
  | cons a t ih =>
      intro arr q hq hlt
      rw [List.foldl_cons]
      by_cases hqt : q ∈ t
      · exact ih _ q hqt (by rw [Array.size_modify]; exact hlt)
      · rcases List.mem_cons.mp hq with h | h
        · subst h
          rw [foldl_modify_notMem v t _ q hqt, getD_modify_eq _ _ _ hlt]
        · exact absurd h hqt

theorem foldl_modify_cases (v : Nat) : ∀ (s : List Nat) (arr : Array Nat) (q : Nat),
    (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = v
    ∨ (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = arr.getD q 0 := by
  intro s
  induction s with
  | nil => intro arr q; exact Or.inr rfl
  | cons a t ih =>
      intro arr q
      rw [List.foldl_cons]
      rcases ih (arr.modify a (fun _ => v)) q with h | h
      · exact Or.inl h
      · rcases getD_modify_cases arr a q v with h2 | h2
        · exact Or.inl (h.trans h2)
        · exact Or.inr (h.trans h2)

/-! #### `foldl max` — the "latest wire" the scheduler waits on -/

theorem foldl_max_le (r : Nat → Nat) (B : Nat) (hle : ∀ q, r q ≤ B) :
    ∀ (s : List Nat) (acc : Nat), acc ≤ B → s.foldl (fun m q => max m (r q)) acc ≤ B := by
  intro s
  induction s with
  | nil => intro acc h; exact h
  | cons a t ih => intro acc h; exact ih _ (max_le h (hle a))

theorem le_foldl_max (r : Nat → Nat) : ∀ (s : List Nat) (acc : Nat),
    acc ≤ s.foldl (fun m q => max m (r q)) acc := by
  intro s
  induction s with
  | nil => intro acc; exact Nat.le_refl _
  | cons a t ih => intro acc; exact Nat.le_trans (Nat.le_max_left acc (r a)) (ih _)

theorem mem_le_foldl_max (r : Nat → Nat) : ∀ (s : List Nat) (acc q : Nat), q ∈ s →
    r q ≤ s.foldl (fun m q => max m (r q)) acc := by
  intro s
  induction s with
  | nil => intro _ q hq; exact absurd hq (by simp)
  | cons a t ih =>
      intro acc q hq
      rcases List.mem_cons.mp hq with h | h
      · subst h; exact Nat.le_trans (Nat.le_max_right acc (r q)) (le_foldl_max r t _)
      · exact ih _ q h

/-- The ready-time the scheduler reads is exactly the shared wire's, when it dominates. -/
theorem foldl_max_eq (r : Nat → Nat) (w : Nat) (hle : ∀ q, r q ≤ r w) (s : List Nat)
    (hw : w ∈ s) : s.foldl (fun m q => max m (r q)) 0 = r w :=
  Nat.le_antisymm (foldl_max_le r (r w) hle s 0 (Nat.zero_le _))
    (mem_le_foldl_max r s 0 w hw)

/-! #### ★★ THE SERIALISATION RULE -/

theorem stepSched_toff (st : SchedSt) (s : List Nat) :
    stepSched st (true, s)
      = { ready := s.foldl (fun a q => a.modify q
              (fun _ => s.foldl (fun m q => max m (st.ready.getD q 0)) 0 + 1)) st.ready
        , counts :=
            if s.foldl (fun m q => max m (st.ready.getD q 0)) 0 + 1 ≤ st.counts.size
            then st.counts.modify (s.foldl (fun m q => max m (st.ready.getD q 0)) 0 + 1 - 1)
                   (· + 1)
            else st.counts.push 1 } := rfl

theorem stepSched_cliff (st : SchedSt) (s : List Nat) :
    stepSched st (false, s)
      = { st with ready := s.foldl (fun a q => a.modify q
              (fun _ => s.foldl (fun m q => max m (st.ready.getD q 0)) 0)) st.ready } := rfl

/-- **THE SCHEDULER INVARIANT.** Every tracked wire is at or behind the shared wire `w`, and the
    layer histogram is `w`'s ready-time ones. -/
structure SerialInv (bound w : Nat) (st : SchedSt) : Prop where
  size : st.ready.size = bound
  dom  : ∀ q, st.ready.getD q 0 ≤ st.ready.getD w 0
  cnt  : st.counts.toList = List.replicate (st.ready.getD w 0) 1

theorem stepSched_serial (bound w : Nat) (hw : w < bound) (st : SchedSt) (b : Bool)
    (s : List Nat) (hop : w ∈ s) (hinv : SerialInv bound w st) :
    SerialInv bound w (stepSched st (b, s))
      ∧ (stepSched st (b, s)).ready.getD w 0
          = st.ready.getD w 0 + (if b = true then 1 else 0) := by
  obtain ⟨hsz, hdom, hcnt⟩ := hinv
  have hwsz : w < st.ready.size := by rw [hsz]; exact hw
  have hm : s.foldl (fun m q => max m (st.ready.getD q 0)) 0 = st.ready.getD w 0 :=
    foldl_max_eq (fun q => st.ready.getD q 0) w hdom s hop
  have hcsz : st.counts.size = st.ready.getD w 0 := by
    rw [← Array.length_toList, hcnt, List.length_replicate]
  cases b with
  | true =>
      rw [stepSched_toff, hm]
      have hrw : (s.foldl (fun a q => a.modify q (fun _ => st.ready.getD w 0 + 1))
          st.ready).getD w 0 = st.ready.getD w 0 + 1 :=
        foldl_modify_mem _ s st.ready w hop hwsz
      have hif : ¬ (st.ready.getD w 0 + 1 ≤ st.counts.size) := by omega
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [foldl_modify_size, hsz]
      · intro q
        rw [hrw]
        rcases foldl_modify_cases (st.ready.getD w 0 + 1) s st.ready q with h | h
        · rw [h]
        · rw [h]; exact Nat.le_trans (hdom q) (Nat.le_succ _)
      · rw [hrw, if_neg hif]
        show (st.counts.push 1).toList = _
        rw [Array.toList_push, hcnt, ← List.replicate_succ']
      · rw [hrw]; simp
  | false =>
      rw [stepSched_cliff, hm]
      have hrw : (s.foldl (fun a q => a.modify q (fun _ => st.ready.getD w 0))
          st.ready).getD w 0 = st.ready.getD w 0 :=
        foldl_modify_mem _ s st.ready w hop hwsz
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [foldl_modify_size, hsz]
      · intro q
        rw [hrw]
        rcases foldl_modify_cases (st.ready.getD w 0) s st.ready q with h | h
        · rw [h]
        · rw [h]; exact hdom q
      · rw [hrw]; exact hcnt
      · rw [hrw]; rfl

theorem foldl_stepSched_serial (bound w : Nat) (hw : w < bound) :
    ∀ (sups : List (Bool × List Nat)) (st : SchedSt), (∀ op ∈ sups, w ∈ op.2) →
      SerialInv bound w st →
      SerialInv bound w (sups.foldl stepSched st)
        ∧ (sups.foldl stepSched st).ready.getD w 0
            = st.ready.getD w 0 + sups.countP (fun op => op.1) := by
  intro sups
  induction sups with
  | nil => intro st _ hinv; exact ⟨hinv, by simp⟩
  | cons a t ih =>
      intro st hall hinv
      obtain ⟨b, s⟩ := a
      obtain ⟨hinv1, hstep⟩ :=
        stepSched_serial bound w hw st b s (hall (b, s) (List.mem_cons_self ..)) hinv
      obtain ⟨hinv2, hstep2⟩ :=
        ih (stepSched st (b, s)) (fun op hop => hall op (List.mem_cons_of_mem _ hop)) hinv1
      refine ⟨hinv2, ?_⟩
      rw [List.foldl_cons, hstep2, hstep, List.countP_cons]
      cases b <;> simp <;> omega

/-- **★★★ E1's SECOND CLAUSE, PROVED.** If every operation touches a common wire, the ASAP
    schedule is FULLY SERIAL: one Toffoli per layer, `Toffoli-count` layers. No two gates ever
    share a layer, so there is no parallelism to claim. -/
theorem layerWidthsOf_serial (bound w : Nat) (hw : w < bound) (sups : List (Bool × List Nat))
    (h : ∀ op ∈ sups, w ∈ op.2) :
    layerWidthsOf bound sups = List.replicate (sups.countP (fun op => op.1)) 1 := by
  have hinit : SerialInv bound w { ready := Array.replicate bound 0, counts := #[] } := by
    refine ⟨Array.size_replicate .., fun q => ?_, ?_⟩
    · show (Array.replicate bound 0).getD q 0 ≤ _
      rw [getD_replicate_zero, getD_replicate_zero]
    · show (#[] : Array Nat).toList = _
      rw [show ((Array.replicate bound 0).getD w 0) = 0 from getD_replicate_zero bound w]
      rfl
  obtain ⟨hfin, hrw⟩ :=
    foldl_stepSched_serial bound w hw sups { ready := Array.replicate bound 0, counts := #[] }
      h hinit
  show (sups.foldl stepSched { ready := Array.replicate bound 0, counts := #[] }).counts.toList = _
  rw [hfin.cnt, hrw, getD_replicate_zero, Nat.zero_add]

/-! #### The program side: every Toffoli touches the borrowed wire -/

theorem opSupports_cellCirc (env : VarEnv) (aenv : ArrEnv) (off x y t a : Nat) :
    opSupports env aenv off [] [] (cellCirc x y t a)
      = some [(true, [off + x, off + y, off + a]), (false, [off + a, off + t]),
              (true, [off + x, off + y, off + a])] := rfl

/-- The loop rule for the schedule extraction: `n` trips of a body with `c` Toffoli, all touching
    `wq`, give `n · c` Toffoli all touching `wq`. -/
theorem opSupports_unrollAsc_props (env : VarEnv) (aenv : ArrEnv) (off wq : Nat)
    (g : Nat → Circ) (c : Nat) :
    ∀ n : Nat,
      (∀ k, k < n → ∃ l, opSupports env aenv off [] [] (g k) = some l
        ∧ (∀ op ∈ l, wq ∈ op.2) ∧ l.countP (fun op => op.1) = c) →
      ∃ L, opSupports env aenv off [] [] (unrollAsc g n) = some L
        ∧ (∀ op ∈ L, wq ∈ op.2) ∧ L.countP (fun op => op.1) = n * c := by
  intro n
  induction n with
  | zero => intro _; exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
      intro h
      obtain ⟨L, hL, hLmem, hLc⟩ := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      obtain ⟨l, hl, hlmem, hlc⟩ := h n (Nat.lt_succ_self n)
      refine ⟨L ++ l, ?_, ?_, ?_⟩
      · rw [unrollAsc_succ]
        show (match opSupports env aenv off [] [] (unrollAsc g n),
                    opSupports env aenv off [] [] (g n) with
              | some x, some y => some (x ++ y)
              | _, _ => none) = _
        rw [hL, hl]
      · intro op hop
        rcases List.mem_append.mp hop with h1 | h1
        · exact hLmem op h1
        · exact hlmem op h1
      · rw [List.countP_append, hLc, hlc, Nat.succ_mul]

theorem nested_supports (env : VarEnv) (aenv : ArrEnv) (o M K xb yb acc anc : Nat) :
    ∃ L, opSupports env aenv o [] []
        (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M)
          = some L
      ∧ (∀ op ∈ L, o + anc ∈ op.2) ∧ L.countP (fun op => op.1) = M * (K * 2) := by
  refine opSupports_unrollAsc_props env aenv o (o + anc) _ (K * 2) M (fun m _ => ?_)
  refine opSupports_unrollAsc_props env aenv o (o + anc) _ 2 K (fun k _ => ?_)
  refine ⟨_, opSupports_cellCirc env aenv o (xb + m) (yb + k) acc anc, ?_, rfl⟩
  intro op hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with h | h | h <;> subst h <;> simp

/-- One trip's wires reach the whole loop — the coverage direction of `wires_unrollAsc_subset`. -/
theorem mem_wires_unrollAsc_of (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) (w : Nat) :
    ∀ (n k : Nat), k < n → w ∈ Circ.wires env aenv (g k) →
      w ∈ Circ.wires env aenv (unrollAsc g n) := by
  intro n
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro k hk hw
      rw [unrollAsc_succ, Circ.wires_seq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
      · exact List.mem_append_left _ (ih k h hw)
      · exact List.mem_append_right _ (h ▸ hw)

theorem nested_mem_anc (env : VarEnv) (aenv : ArrEnv) (off M K xb yb acc anc : Nat)
    (hM : 0 < M) (hK : 0 < K) :
    off + anc ∈ Circ.wires env aenv
      (Circ.embed (.lit off)
        (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M)) := by
  have hcell : anc ∈ Circ.wires env aenv (cellCirc (xb + 0) (yb + 0) acc anc) := by
    rw [wires_cellCirc]; simp
  have hin : anc ∈ Circ.wires env aenv
      (unrollAsc (fun k => cellCirc (xb + 0) (yb + k) acc anc) K) :=
    mem_wires_unrollAsc_of env aenv _ anc K 0 hK hcell
  have hout : anc ∈ Circ.wires env aenv
      (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M) :=
    mem_wires_unrollAsc_of env aenv _ anc M 0 hM hin
  show off + anc ∈ (Circ.wires env aenv _).map (fun v => off + v)
  exact List.mem_map.mpr ⟨anc, hout, rfl⟩

theorem foldl_max_replicate_one : ∀ (n acc : Nat), acc ≤ 1 →
    (List.replicate n 1).foldl max acc ≤ 1 := by
  intro n
  induction n with
  | zero => intro acc h; exact h
  | succ n ih => intro acc h; exact ih _ (max_le h (Nat.le_refl 1))

/-- **★★★ `R` DEPTH — `2·M·K` LAYERS OF WIDTH ONE.** Every Toffoli touches the borrowed wire, so
    the ASAP schedule serialises completely: the depth EQUALS the Toffoli count and no layer ever
    holds two gates. Compare B1, whose `n` gates fit in ONE layer because their wires are
    disjoint — the same rule, the opposite side of the disjointness hypothesis. -/
theorem nested_R_depth (aenv : ArrEnv) (f : Nat) (env : VarEnv) (off M K xb yb acc anc : Nat)
    (hM0 : 0 < M) (hK0 : 0 < K)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = M)
    (hK : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    toffoliDepth env aenv (elabAt cellEnv aenv (f + 7) env nested) = 2 * (M * K)
    ∧ maxLayerWidth env aenv (elabAt cellEnv aenv (f + 7) env nested) ≤ 1 := by
  rw [elab_nested aenv f env off M K xb yb acc anc hoff hM hK hxb hyb hacc hanc]
  set c : Circ := Circ.embed (.lit off)
    (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M) with hc
  obtain ⟨L, hL, hLmem, hLc⟩ := nested_supports env aenv (0 + off) M K xb yb acc anc
  have hsup : supportsOf env aenv c = L := by
    show (opSupports env aenv 0 [] [] c).getD [] = L
    rw [hc]
    show (opSupports env aenv (0 + off) [] []
      (unrollAsc (fun m => unrollAsc (fun k => cellCirc (xb + m) (yb + k) acc anc) K) M)).getD []
        = L
    rw [hL]
    rfl
  have hmem : off + anc ∈ Circ.wires env aenv c := by
    rw [hc]; exact nested_mem_anc env aenv off M K xb yb acc anc hM0 hK0
  have hbound : (0 + off) + anc < Circ.wireBound env aenv c + 1 := by
    have h1 : (off + anc) + 1 ≤ Circ.wireBound env aenv c :=
      mem_le_foldl_max (fun v => v + 1) (Circ.wires env aenv c) 0 (off + anc) hmem
    omega
  have hlw : layerWidths env aenv c = List.replicate (M * (K * 2)) 1 := by
    show layerWidthsOf (Circ.wireBound env aenv c + 1) (supportsOf env aenv c) = _
    rw [hsup, layerWidthsOf_serial (Circ.wireBound env aenv c + 1) ((0 + off) + anc) hbound L
      hLmem, hLc]
  constructor
  · show (layerWidths env aenv c).length = _
    rw [hlw, List.length_replicate]
    ring
  · show (layerWidths env aenv c).foldl max 0 ≤ 1
    rw [hlw]
    exact foldl_max_replicate_one _ 0 (Nat.zero_le 1)

/-! ## §5. NON-VACUITY — a state it moves, and a configuration where the spec is FALSE -/

/-! ### §5.1 It moves a state -/

/-- **`N` (moves).** With both data bits set and the ancilla clean, one `1 × 1` nest FLIPS the
    accumulator. So neither the gadget nor `nestedAct` is the identity. -/
theorem nested_N_moves (xb yb t a : Nat) (f : Nat → Bool)
    (hx : f xb = true) (hy : f yb = true) (h0 : f a = false) :
    nestedAct xb yb t a 1 1 f t = !(f t) := by
  show update f t (xor (f t) (xor (f a) (f xb && f yb))) t = _
  rw [update_eq, hx, hy, h0]
  cases f t <;> rfl

/-- …and therefore the map is not the identity map. -/
theorem nested_N_moves_ne (xb yb t a : Nat) (f : Nat → Bool)
    (hx : f xb = true) (hy : f yb = true) (h0 : f a = false) :
    nestedAct xb yb t a 1 1 f ≠ f := by
  intro h
  have h' := congrFun h t
  rw [nested_N_moves xb yb t a f hx hy h0] at h'
  cases hft : f t <;> rw [hft] at h' <;> exact Bool.noConfusion h'

/-! ### §5.2 The degenerate configurations the spec names -/

/-- **`N` (false at `n = 0`, E1's degeneracy).** A zero-trip outer loop elaborates to `skip`
    under the `embed` — a successful elaboration of nothing — and its action is the identity. -/
theorem nested_N_zero_trip (aenv : ArrEnv) (f : Nat) (env : VarEnv) (off K xb yb acc anc : Nat)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hM : (GExpr.var "M").eval env aenv = 0)
    (hK : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    elabAt cellEnv aenv (f + 7) env nested = Circ.embed (.lit off) Circ.skip
    ∧ nestedAct xb yb acc anc 0 K = id := by
  refine ⟨?_, rfl⟩
  rw [elab_nested aenv f env off 0 K xb yb acc anc hoff hM hK hxb hyb hacc hanc,
    unrollAsc_zero]

/-- **`N` (the binder condition is load-bearing).** A layout parameter named after a loop binder
    is CAPTURED: it reads the loop INDEX, not the caller's value, and so names a different wire
    on every trip. This is why `nested_W_binders` is part of `W`. -/
theorem nested_N_binder_capture (env : VarEnv) (aenv : ArrEnv) (m k v : Nat)
    (hv : (GExpr.var "m").eval env aenv = v) (hne : m ≠ v) :
    (GExpr.var "m").eval (("k", k) :: ("m", m) :: env) aenv
      ≠ (GExpr.var "m").eval env aenv := by
  rw [Ex1.eval_var_cons_ne (show ("k" == "m") = false from rfl), Ex1.eval_var_cons_self, hv]
  exact hne

/-! ### §5.3 ★★★ THE NAMED FALSIFYING CONFIGURATION

`SPECS.md` §G1 asks for *"an ancilla that aliases the data band, where `A` fails while `S` still
appears to hold — the exact defect no value proof detects."*

⚠ **A SPEC CORRECTION, RECORDED RATHER THAN QUIETLY REPAIRED.** Taken literally, an ancilla
aliasing a wire the cell READS makes the cell's own `CCX x y a` have a repeated index, so it is
refused one level lower — by A3's `W` (pairwise distinctness), not by `A`. It is therefore not a
witness that `A` can fail while `S` holds; it is a witness that the leaf is not the gate it
claims to be. And this gadget's ancilla is restored *unconditionally* (`cellAct_ancilla` needs
only `a ≠ t`), so no aliasing between trips can dirty it either.

The realisable configuration with exactly the requested PROPERTY is the ACCUMULATOR landing in
the `x` band (`W.xacc` violated, `t = x`): every leaf stays well-formed, `S` is still true at
`t`, and the uncompute now reads a wire the cell itself wrote — so the ancilla comes back DIRTY.
That is proved below, and `nested_N_false_at_alias` upgrades it from "the formula differs" to
"no unitary realises `cellAct` there". -/

/-- The action the cell REALLY has when the accumulator aliases the `x` band (`t = x`): the three
    updates, unsimplified, exactly as the three leaves compose. -/
def aliasComp (x y a : Nat) : (Nat → Bool) → (Nat → Bool) :=
  fun f =>
    (fun g : Nat → Bool => update g a (xor (g a) (g x && g y)))
      ((fun g : Nat → Bool => update g x (xor (g x) (g a)))
        ((fun g : Nat → Bool => update g a (xor (g a) (g x && g y))) f))

/-- The aliased cell lowers and extracts exactly as the well-formed one does — the defect is
    invisible to the LOWERING. -/
theorem aliasComp_acts {dim : Nat} (x y a : Nat) (hx : x < dim) (hy : y < dim) (ha : a < dim)
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    ActsOnBasis (cellCom dim x y x a) (aliasComp x y a) := by
  have h1 := ActsOnBasis_CCX (dim := dim) x y a hx hy ha hxy hxa hya
  have h2 := ActsOnBasis_CX (dim := dim) a x ha hx (Ne.symm hxa)
  have hcomp := ActsOnBasis_useq h1 (ActsOnBasis_useq h2 h1)
  exact hcomp

/-- **★ `A` FAILS.** The borrowed wire comes back at `|1⟩` from `|0⟩`. -/
theorem cell_alias_A_fails (x y a : Nat) (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a)
    (f : Nat → Bool) (hx : f x = true) (hy : f y = true) (h0 : f a = false) :
    aliasComp x y a f a = true := by
  have hax : a ≠ x := Ne.symm hxa
  have hyx : y ≠ x := Ne.symm hxy
  simp only [aliasComp, update_eq, update_neq _ _ _ _ hxa, update_neq _ _ _ _ hya,
    update_neq _ _ _ _ hax, update_neq _ _ _ _ hyx, hx, hy, h0]
  rfl

/-- **★ …WHILE `S` STILL HOLDS.** At the accumulator the realised action and the specified one
    AGREE, so every value theorem passes. This is the defect no `S` proof detects. -/
theorem cell_alias_S_holds (x y a : Nat) (hxa : x ≠ a) (f : Nat → Bool) :
    aliasComp x y a f x = cellAct x y x a f x := by
  have hax : a ≠ x := Ne.symm hxa
  simp only [aliasComp, cellAct, update_eq, update_neq _ _ _ _ hxa, update_neq _ _ _ _ hax]

/-- `f_to_vec` is injective on the wires it reads. (`Ex1.basis_vector_inj` composed with
    `Ex1.funbool_to_nat_inj_lt`; neither is re-proved.) -/
theorem f_to_vec_agree_lt (dim : Nat) (g g' : Nat → Bool)
    (h : f_to_vec dim g = f_to_vec dim g') : ∀ i, i < dim → g i = g' i :=
  Ex1.funbool_to_nat_inj_lt dim g g'
    (Ex1.basis_vector_inj (2 ^ dim) _ _ (funbool_to_nat_lt dim g) h)

/-- The two-hot basis label the counterexample runs on. -/
def twoHot (x y : Nat) : Nat → Bool :=
  fun i => if i = x then true else if i = y then true else false

theorem twoHot_x (x y : Nat) : twoHot x y x = true := by simp [twoHot]

theorem twoHot_y (x y : Nat) (h : y ≠ x) : twoHot x y y = true := by simp [twoHot, h]

theorem twoHot_other (x y a : Nat) (hax : a ≠ x) (hay : a ≠ y) : twoHot x y a = false := by
  simp [twoHot, hax, hay]

/-- **★★★ `N` — THE SPEC IS FALSE AT THE NAMED CONFIGURATION.** When the accumulator aliases the
    `x` band, NO unitary realises `cellAct` — so `nested_S`'s `W` hypothesis `xacc` is not
    decoration. And by `cell_alias_S_holds` the failure is invisible at the accumulator: only
    `A` sees it. -/
theorem nested_N_false_at_alias {dim : Nat} (x y a : Nat) (hx : x < dim) (hy : y < dim)
    (ha : a < dim) (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    ¬ ActsOnBasis (cellCom dim x y x a) (cellAct x y x a) := by
  intro hbad
  obtain ⟨u, hu, hact⟩ := hbad
  obtain ⟨u', hu', hact'⟩ := aliasComp_acts x y a hx hy ha hxy hxa hya
  have huu : u = u' := Option.some.inj (hu.symm.trans hu')
  subst huu
  have hfx : twoHot x y x = true := twoHot_x x y
  have hfy : twoHot x y y = true := twoHot_y x y (Ne.symm hxy)
  have hfa : twoHot x y a = false := twoHot_other x y a (Ne.symm hxa) (Ne.symm hya)
  have heq : f_to_vec dim (aliasComp x y a (twoHot x y))
      = f_to_vec dim (cellAct x y x a (twoHot x y)) :=
    (hact' (twoHot x y)).symm.trans (hact (twoHot x y))
  have hcontra := f_to_vec_agree_lt dim _ _ heq a ha
  rw [cell_alias_A_fails x y a hxy hxa hya (twoHot x y) hfx hfy hfa,
    cellAct_ancilla x y x a (Ne.symm hxa) (twoHot x y), hfa] at hcontra
  exact Bool.noConfusion hcontra

/-! ### §5.4 ★★ THE HYPOTHESES ARE SATISFIABLE — the control against a vacuous spec

Every theorem in §3 and §4 carries seven environment equations and (for `S`) a `NestedWF`. If no
environment satisfied them SIMULTANEOUSLY, all of it would be true and empty. Here is the
environment, and here is every headline FIRING at it, at every `off`, `M`, `K`. -/

/-- The layout environment: one binding per parameter the program reads. -/
def layoutEnv (off M K xb yb acc anc : Nat) : VarEnv :=
  [("off", off), ("M", M), ("K", K), ("xb", xb), ("yb", yb), ("acc", acc), ("anc", anc)]

theorem layoutEnv_reads (off M K xb yb acc anc : Nat) (aenv : ArrEnv) :
    (GExpr.var "off").eval (layoutEnv off M K xb yb acc anc) aenv = off
    ∧ (GExpr.var "M").eval (layoutEnv off M K xb yb acc anc) aenv = M
    ∧ (GExpr.var "K").eval (layoutEnv off M K xb yb acc anc) aenv = K
    ∧ (GExpr.var "xb").eval (layoutEnv off M K xb yb acc anc) aenv = xb
    ∧ (GExpr.var "yb").eval (layoutEnv off M K xb yb acc anc) aenv = yb
    ∧ (GExpr.var "acc").eval (layoutEnv off M K xb yb acc anc) aenv = acc
    ∧ (GExpr.var "anc").eval (layoutEnv off M K xb yb acc anc) aenv = anc :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **★★ EVERY HEADLINE FIRES AT ONE ENVIRONMENT.** The contiguous layout `x | y | acc | anc`
    of `nested_W_inhabited`, at `dim = off + M + K + 2`: `S`, `A`, `R` count, `R` space and
    `R` depth, all at once, ∀ off ∀ M ≥ 1 ∀ K ≥ 1 ∀ fuel ≥ 7. Nothing here is a hypothesis. -/
theorem nested_all_fire (aenv : ArrEnv) (f : Nat) (off M K : Nat) (hM : 0 < M) (hK : 0 < K) :
    Realises (off + (M + K + 2)) aenv (layoutEnv off M K 0 M (M + K) (M + K + 1)) 0
        (elabAt cellEnv aenv (f + 7) (layoutEnv off M K 0 M (M + K) (M + K + 1)) nested)
        (nestedAct (off + 0) (off + M) (off + (M + K)) (off + (M + K + 1)) M K)
    ∧ Circ.cost? (layoutEnv off M K 0 M (M + K) (M + K + 1)) aenv
        (elabAt cellEnv aenv (f + 7) (layoutEnv off M K 0 M (M + K) (M + K + 1)) nested)
        = some { t := 14 * (M * K), toff := 2 * (M * K), cliff := M * K }
    ∧ (Circ.footprint (layoutEnv off M K 0 M (M + K) (M + K + 1)) aenv
        (elabAt cellEnv aenv (f + 7) (layoutEnv off M K 0 M (M + K) (M + K + 1)) nested)).length
          ≤ M + K + 2
    ∧ toffoliDepth (layoutEnv off M K 0 M (M + K) (M + K + 1)) aenv
        (elabAt cellEnv aenv (f + 7) (layoutEnv off M K 0 M (M + K) (M + K + 1)) nested)
          = 2 * (M * K) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := layoutEnv_reads off M K 0 M (M + K) (M + K + 1) aenv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nested_S (by omega) aenv f _ off M K 0 M (M + K) (M + K + 1)
      (nested_W_inhabited off M K) h1 h2 h3 h4 h5 h6 h7
  · exact nested_R_count aenv f _ off M K 0 M (M + K) (M + K + 1) h1 h2 h3 h4 h5 h6 h7
  · exact nested_R_space aenv f _ off M K 0 M (M + K) (M + K + 1) h1 h2 h3 h4 h5 h6 h7
  · exact (nested_R_depth aenv f _ off M K 0 M (M + K) (M + K + 1) hM hK
      h1 h2 h3 h4 h5 h6 h7).1

/-- **THE FOOTPRINT IS NOT EMPTY, AND THE ANCILLA IS IN IT.** Without this the `≤ M + K + 2`
    bound could be a claim about a circuit that touches nothing. -/
theorem nested_R_space_nonvacuous (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off M K xb yb acc anc : Nat) (hM : 0 < M) (hK : 0 < K)
    (hoff : (GExpr.var "off").eval env aenv = off)
    (hMv : (GExpr.var "M").eval env aenv = M)
    (hKv : (GExpr.var "K").eval env aenv = K)
    (hxb : (GExpr.var "xb").eval env aenv = xb)
    (hyb : (GExpr.var "yb").eval env aenv = yb)
    (hacc : (GExpr.var "acc").eval env aenv = acc)
    (hanc : (GExpr.var "anc").eval env aenv = anc) :
    off + anc ∈ Circ.footprint env aenv (elabAt cellEnv aenv (f + 7) env nested) := by
  rw [elab_nested aenv f env off M K xb yb acc anc hoff hMv hKv hxb hyb hacc hanc]
  exact (mem_footprint_iff env aenv _ (off + anc)).mpr
    (nested_mem_anc env aenv off M K xb yb acc anc hM hK)

end FormalRV.QParam.ExG

/-! ## §6. Verifier gate — every theorem above, axiom-checked -/

#verify_clean FormalRV.QParam.ExG.cellEnv_find
#verify_clean FormalRV.QParam.ExG.nested_W_binders
#verify_clean FormalRV.QParam.ExG.eval_thru_binders
#verify_clean FormalRV.QParam.ExG.elab_cellCall
#verify_clean FormalRV.QParam.ExG.elab_nested
#verify_clean FormalRV.QParam.ExG.ActsOnBasis_cskip
#verify_clean FormalRV.QParam.ExG.ActsOnBasis_useq
#verify_clean FormalRV.QParam.ExG.ActsOnBasis_CCX
#verify_clean FormalRV.QParam.ExG.ActsOnBasis_CX
#verify_clean FormalRV.QParam.ExG.cellAct_ancilla
#verify_clean FormalRV.QParam.ExG.cellAct_off_target
#verify_clean FormalRV.QParam.ExG.cellCom_acts
#verify_clean FormalRV.QParam.ExG.foldAct_zero
#verify_clean FormalRV.QParam.ExG.foldAct_succ
#verify_clean FormalRV.QParam.ExG.foldAct_fixes
#verify_clean FormalRV.QParam.ExG.nestedAct_eq_partial
#verify_clean FormalRV.QParam.ExG.partialAct_ancilla
#verify_clean FormalRV.QParam.ExG.nestedAct_confined
#verify_clean FormalRV.QParam.ExG.Realises_skip
#verify_clean FormalRV.QParam.ExG.Realises_seq
#verify_clean FormalRV.QParam.ExG.Realises_embed
#verify_clean FormalRV.QParam.ExG.Realises_unrollAsc
#verify_clean FormalRV.QParam.ExG.toBaseCom_cellCirc
#verify_clean FormalRV.QParam.ExG.Realises_cellCirc
#verify_clean FormalRV.QParam.ExG.nested_W_inhabited
#verify_clean FormalRV.QParam.ExG.nested_S
#verify_clean FormalRV.QParam.ExG.nested_S_c_eval
#verify_clean FormalRV.QParam.ExG.nested_S_confined
#verify_clean FormalRV.QParam.ExG.nested_A
#verify_clean FormalRV.QParam.ExG.nested_A_at_end
#verify_clean FormalRV.QParam.ExG.cost_scale_zero
#verify_clean FormalRV.QParam.ExG.cost_scale_succ
#verify_clean FormalRV.QParam.ExG.costN?_unrollAsc
#verify_clean FormalRV.QParam.ExG.costN?_cellCirc
#verify_clean FormalRV.QParam.ExG.nested_R_count
#verify_clean FormalRV.QParam.ExG.nodup_eraseDupsBy_loop
#verify_clean FormalRV.QParam.ExG.nodup_eraseDups
#verify_clean FormalRV.QParam.ExG.footprint_nodup
#verify_clean FormalRV.QParam.ExG.mem_footprint_iff
#verify_clean FormalRV.QParam.ExG.footprint_length_le
#verify_clean FormalRV.QParam.ExG.wires_unrollAsc_subset
#verify_clean FormalRV.QParam.ExG.wires_cellCirc
#verify_clean FormalRV.QParam.ExG.wireBudget_length
#verify_clean FormalRV.QParam.ExG.mem_wireBudget_x
#verify_clean FormalRV.QParam.ExG.mem_wireBudget_y
#verify_clean FormalRV.QParam.ExG.mem_wireBudget_acc
#verify_clean FormalRV.QParam.ExG.mem_wireBudget_anc
#verify_clean FormalRV.QParam.ExG.nested_wires_subset
#verify_clean FormalRV.QParam.ExG.nested_R_space
#verify_clean FormalRV.QParam.ExG.nested_R_space_vs_count
#verify_clean FormalRV.QParam.ExG.getD_modify_cases
#verify_clean FormalRV.QParam.ExG.getD_modify_eq
#verify_clean FormalRV.QParam.ExG.getD_modify_ne
#verify_clean FormalRV.QParam.ExG.getD_replicate_zero
#verify_clean FormalRV.QParam.ExG.foldl_modify_size
#verify_clean FormalRV.QParam.ExG.foldl_modify_notMem
#verify_clean FormalRV.QParam.ExG.foldl_modify_mem
#verify_clean FormalRV.QParam.ExG.foldl_modify_cases
#verify_clean FormalRV.QParam.ExG.foldl_max_le
#verify_clean FormalRV.QParam.ExG.le_foldl_max
#verify_clean FormalRV.QParam.ExG.mem_le_foldl_max
#verify_clean FormalRV.QParam.ExG.foldl_max_eq
#verify_clean FormalRV.QParam.ExG.stepSched_toff
#verify_clean FormalRV.QParam.ExG.stepSched_cliff
#verify_clean FormalRV.QParam.ExG.stepSched_serial
#verify_clean FormalRV.QParam.ExG.foldl_stepSched_serial
#verify_clean FormalRV.QParam.ExG.layerWidthsOf_serial
#verify_clean FormalRV.QParam.ExG.opSupports_cellCirc
#verify_clean FormalRV.QParam.ExG.opSupports_unrollAsc_props
#verify_clean FormalRV.QParam.ExG.nested_supports
#verify_clean FormalRV.QParam.ExG.mem_wires_unrollAsc_of
#verify_clean FormalRV.QParam.ExG.nested_mem_anc
#verify_clean FormalRV.QParam.ExG.foldl_max_replicate_one
#verify_clean FormalRV.QParam.ExG.nested_R_depth
#verify_clean FormalRV.QParam.ExG.nested_N_moves
#verify_clean FormalRV.QParam.ExG.nested_N_moves_ne
#verify_clean FormalRV.QParam.ExG.nested_N_zero_trip
#verify_clean FormalRV.QParam.ExG.nested_N_binder_capture
#verify_clean FormalRV.QParam.ExG.aliasComp_acts
#verify_clean FormalRV.QParam.ExG.cell_alias_A_fails
#verify_clean FormalRV.QParam.ExG.cell_alias_S_holds
#verify_clean FormalRV.QParam.ExG.f_to_vec_agree_lt
#verify_clean FormalRV.QParam.ExG.twoHot_x
#verify_clean FormalRV.QParam.ExG.twoHot_y
#verify_clean FormalRV.QParam.ExG.twoHot_other
#verify_clean FormalRV.QParam.ExG.nested_N_false_at_alias
#verify_clean FormalRV.QParam.ExG.layoutEnv_reads
#verify_clean FormalRV.QParam.ExG.nested_all_fire
#verify_clean FormalRV.QParam.ExG.nested_R_space_nonvacuous
#verify_clean FormalRV.QParam.ExG.Realises_nestedPrefix
#verify_clean FormalRV.QParam.ExG.nested_A_program
