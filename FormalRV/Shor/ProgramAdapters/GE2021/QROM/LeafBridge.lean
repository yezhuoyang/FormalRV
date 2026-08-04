/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
  ════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **The two connectors that close `hleaf` — and both are general.**

  ## What was missing

  `QROM/CoherentReader.qromLeaf_toBaseCom_c_equiv` puts the leaf on the density rail as
  `embedU (Gate.toUCom dim (gateShift off G))` with `G` the `Gate.I`-PADDED fold.  The target,
  `unaryQROMPosCoh` at depth `0`, is `embedU (Gate.toUCom dim (cx_gates_from_indices ctrl
  (wordCnotsAt …)))` over the FILTERED positions.  Equal channels, different terms.

  I twice estimated this step wrongly — first as "genuinely new mathematics", then as "pure
  composition".  It is neither: **two small general lemmas**, both of which the repo wanted anyway.

  | § | lemma | why it is general |
  |---|---|---|
  | §1 | `gflat_foldl_seq` | the `Gate` twin of `EGateFlatten.eflat_foldl_seq` (`:165`), which existed for `EGate` only |
  | §2 | `uc_eval_eq_of_applyNat_eq` | ★ two well-typed gates with the same CLASSICAL action have the same UNITARY — the repo had every ingredient and no statement |

  ## Why §2 is the interesting one

  `uc_eval_toUCom_acts_on_basis` (`Arithmetic/Correctness.lean:229`) says the unitary agrees with
  `Gate.applyNat` on every computational basis state; `matrix_eq_of_basis_action`
  (`Core/PadAction/CCXToffoliComplete.lean:315`) says a matrix is determined by its action on the
  basis; `basis_vector_eq_f_to_vec_nat` (`:365`) converts between the two spellings of a basis vector.
  Composing them gives **classical action determines the unitary, on the well-typed reversible
  fragment** — five lines, and it is exactly the bridge every `eflat`-style weld needs to reach the
  density rail.  Nothing in the repo had said it.

  ⚠ `Gate.WellTyped` is a real side condition, not hygiene: it is what `uc_eval_toUCom_acts_on_basis`
  needs, and it is the only place the ambient `dim` enters.
-/
import FormalRV.Shor.ProgramAdapters.EGateFlatten
import FormalRV.Shor.Program.GateLang
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
import FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance
import FormalRV.Arithmetic.Correctness
import FormalRV.Core.PadAction.CCXToffoliComplete
import FormalRV.Core.GateDecompositions
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.EGateFlatten (gflat)
open FormalRV.Shor.MeasUncompute (EGate)

set_option autoImplicit false

/-! ## §1. `gflat` DISTRIBUTES OVER AN ACCUMULATE FOLD — the `Gate` twin of `eflat_foldl_seq` -/

/-- **★★★ The flattened form of a `Gate` fold is the concatenation of its cells' flattenings.**

`EGateFlatten.eflat_foldl_seq` (`:165`) is this statement for `EGate`; the `Gate` version was absent,
and it is what makes an `I`-padded loop comparable with a filtered list — `gflat Gate.I = []`, so the
padding disappears on its own. -/
theorem gflat_foldl_seq (g : Nat → Gate) :
    ∀ (ks : List Nat) (g0 : Gate),
      gflat (ks.foldl (fun acc k => Gate.seq acc (g k)) g0)
        = gflat g0 ++ ks.flatMap (fun k => gflat (g k)) := by
  intro ks
  induction ks with
  | nil => intro g0; simp
  | cons k ks ih =>
      intro g0
      rw [List.foldl_cons, ih (Gate.seq g0 (g k))]
      show gflat g0 ++ gflat (g k) ++ _ = _
      simp [List.flatMap_cons, List.append_assoc]

/-- ⚠★ **The padding really does vanish** — `gflat` erases `Gate.I`.  Without this the fold and the
filtered list could not have equal flattenings at all. -/
theorem gflat_I : gflat Gate.I = [] := rfl

/-! ## §2. ★★★★★ CLASSICAL ACTION DETERMINES THE UNITARY -/

/-- **★★★★★ TWO WELL-TYPED GATES WITH THE SAME `applyNat` HAVE THE SAME `uc_eval`.**

The bridge every `eflat`-style weld needs in order to reach the density rail, and the repo had all
three ingredients without ever stating it:

* `uc_eval_toUCom_acts_on_basis` — the unitary agrees with `Gate.applyNat` on basis states;
* `basis_vector_eq_f_to_vec_nat` — the two spellings of a basis vector coincide;
* `matrix_eq_of_basis_action` — a matrix is determined by its action on the basis.

⇒ So a LIST equality (`eflat`/`gflat`), which is decidable and association-blind, upgrades to a
MATRIX equality. That is what lets a measured gadget's structural weld carry semantic weight. -/
theorem uc_eval_eq_of_applyNat_eq (dim : Nat) (g h : Gate)
    (hg : Gate.WellTyped dim g) (hh : Gate.WellTyped dim h)
    (hact : ∀ f : Nat → Bool, Gate.applyNat g f = Gate.applyNat h f) :
    uc_eval (Gate.toUCom dim g) = uc_eval (Gate.toUCom dim h) := by
  refine matrix_eq_of_basis_action _ _ (fun k => ?_)
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt,
    uc_eval_toUCom_acts_on_basis dim g hg, uc_eval_toUCom_acts_on_basis dim h hh, hact]

/-- **★★★★ …hence equal flattenings give equal unitaries.**

`EGateFlatten.applyNat_eq_of_eflat_eq` turns a list equality into an action equality; §2 turns that
into a matrix equality.  This is the composite the leaf actually uses. -/
theorem uc_eval_eq_of_gflat_eq (dim : Nat) (g h : Gate)
    (hg : Gate.WellTyped dim g) (hh : Gate.WellTyped dim h)
    (hfl : gflat g = gflat h) :
    uc_eval (Gate.toUCom dim g) = uc_eval (Gate.toUCom dim h) := by
  refine uc_eval_eq_of_applyNat_eq dim g h hg hh (fun f => ?_)
  have h1 : EGate.applyNat (EGate.base g) f = EGate.applyNat (EGate.base h) f := by
    refine FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq ?_ f
    show (gflat g).map Sum.inl = (gflat h).map Sum.inl
    rw [hfl]
  exact h1

/-! ## §3. THE ZERO SHIFT -/

/-- **`gateShift 0` is the identity on gates.**

Needed because `toBaseCom_c_equiv_embedU_toGate` emits `gateShift off g` and the real use is at
`off = 0`, where `0 + a` is NOT definitionally `a` (`Nat.add` recurses on its second argument).  One
induction, and it removes the shift from every leaf statement. -/
theorem gateShift_zero (g : Gate) :
    FormalRV.Shor.Program.GateLang.gateShift 0 g = g := by
  induction g with
  | I => rfl
  | X q => show Gate.X (0 + q) = _; rw [Nat.zero_add]
  | CX a b => show Gate.CX (0 + a) (0 + b) = _; rw [Nat.zero_add, Nat.zero_add]
  | CCX a b c =>
      show Gate.CCX (0 + a) (0 + b) (0 + c) = _
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  | seq a b iha ihb => show Gate.seq _ _ = _; rw [iha, ihb]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gateShift_zero
/-! ## §4. ⚠★★★★★ THE THIRD LOWERING, RECONCILED

The repo has THREE gate lowerings — `Circ.toGate` (total, `GateLang:284`), `Circ.toGate?`
(`Option`, `:989`) and `Circ.toEGate` — and reconciliations between them are systematically absent.
That cost a detour at the QROM leaf (routed around via `gflat`) and it BLOCKS the adder leg outright:
`CircBaseComGateFragment.straightLine_collapses` yields `∃ g, toGate? = some g`, while every
`Gate`-level identification in the repo (`Equiv.adder_toGate`, …) is about the TOTAL `Circ.toGate`.

§4 fixes it once, generically, instead of a third time per gadget.

★ The simplification that makes it cheap: state it at `aenv = []`.  `GExpr.eval` takes the `ArrEnv`
with default `[]`, so `e.eval env []` and `e.eval env` are the SAME term — all the `arrSyms`
bookkeeping disappears, and the array-free side condition becomes the choice of `aenv` rather than a
hypothesis.  That is sound for every gadget whose indices read no table. -/

/-- **★★★★★ ON THE STRAIGHT-LINE FRAGMENT, `toGate?` IS `some ∘ toGate`.**

The two definitions mirror each other arm for arm; the loops are the three `foldl`/`foldr`
characterisations that already exist.

⇒ Any `Circ.toGate`-level identification — `adder_toGate` and friends — now feeds
`straightLine_collapses`, hence reaches `BaseCom`.  This is the lemma that unblocks the adder leg of
the lookup-add. -/
theorem toGate?_eq_some_toGate :
    ∀ (c : Circ), FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine c = true →
      ∀ (env : VarEnv), c.toGate? env [] = some (c.toGate env) := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro _ _; rfl
  | CX a b => intro _ _; rfl
  | CCX a b c => intro _ _; rfl
  | H q => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | Rz q k => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | measure q c => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | cif c b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | prim n args => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | call n args => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | inv b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | ctrl q b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | embed o b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | ite p a b iha ihb =>
      intro h env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine,
        Bool.and_eq_true] at h
      show (if p.eval env [] then a.toGate? env [] else b.toGate? env []) = _
      show (if p.eval env [] then a.toGate? env [] else b.toGate? env [])
        = some (if p.eval env then a.toGate env else b.toGate env)
      by_cases hp : p.eval env []
      · rw [if_pos hp, if_pos hp, iha h.1 env]
      · rw [if_neg hp, if_neg hp, ihb h.2 env]
  | seq a b iha ihb =>
      intro h env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine,
        Bool.and_eq_true] at h
      show (match a.toGate? env [], b.toGate? env [] with
            | some g, some h => some (Gate.seq g h) | _, _ => none) = _
      rw [iha h.1 env, ihb h.2 env]
      rfl
  | forRange v lo hi b ih =>
      intro h env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
      exact FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl env []
        v lo hi b (fun k => b.toGate ((v, lo.eval env [] + k) :: env)) (fun k => ih h _)
  | forRangeH v lo hi b ih =>
      intro h env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
      exact FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeH_foldr env []
        v lo hi b (fun k => b.toGate ((v, lo.eval env [] + k) :: env)) (fun k => ih h _)
  | forRangeDown v hi b ih =>
      intro h env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
      exact FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeDown_foldl env []
        v hi b (fun k => b.toGate ((v, k) :: env)) (fun k => ih h _)

/-- **★★★★★ …HENCE ANY `toGate`-LEVEL IDENTIFICATION REACHES `BaseCom`.**

The packaged consumer form: a straight-line circuit whose total `toGate` is a known gate `g` has a
density image equal to `embedU (toUCom dim (gateShift off g))`.

⇒ `Equiv.adder_toGate` now yields the Cuccaro adder as a channel; the same for every other
`Circ.toGate`-level weld in the repo. -/
theorem toBaseCom_c_equiv_of_toGate (dim : Nat) (hd : 0 < dim) (c : Circ)
    (hfrag : FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine c = true)
    (env : VarEnv) (off : Nat) (g : Gate) (hg : c.toGate env = g) :
    BaseCom.c_equiv ((c.toBaseCom [] dim env off).getD Com.cskip)
      (Com.embedU (Gate.toUCom dim
        (FormalRV.Shor.Program.GateLang.gateShift off g))) := by
  subst hg
  exact FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate
    dim hd [] c hfrag env off _ (toGate?_eq_some_toGate c hfrag env)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toGate?_eq_some_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toBaseCom_c_equiv_of_toGate
/-! ## §4b. ⚠★★★★ THE `ArrEnv`-GENERAL RECONCILIATION — what composition actually needs

§4 is stated at `aenv = []`, which made it cheap.  ⚠ That is NOT enough to compose with the QROM
reader: the reader's channel carries a general `aenv` (it reads the table `T`), and `toBaseCom` has no
`ArrEnv`-irrelevance lemma — I checked `ArrEnvIrrelevance`, which covers `denote` and not `toBaseCom`.

So the array-free side condition has to be a HYPOTHESIS after all.  §4b is §4 with `c.arrSyms = []`
in place of the pinned `aenv`, discharged by `ArrEnvIrrelevance.gexpr_eval_congr` /
`gpred_eval_congr`.  Recorded as a separate section because the cheap version is still the right one
for any consumer working at `aenv = []`.

★ Found by asking what the two legs would need BEFORE composing them, not after. -/

/-- **★★★★ `toGate?` IS `some ∘ toGate` AT ANY `ArrEnv`**, given the circuit reads no array.

The `aenv`-general form.  Every index expression and every `ite` predicate is array-free, so
`gexpr_eval_congr` / `gpred_eval_congr` move them between environments. -/
theorem toGate?_eq_some_toGate_of_arrFree (aenv : ArrEnv) :
    ∀ (c : Circ), FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine c = true →
      c.arrSyms = [] → ∀ (env : VarEnv), c.toGate? env aenv = some (c.toGate env) := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | X q =>
      intro _ ha env
      show some (Gate.X (q.eval env aenv)) = some (Gate.X (q.eval env))
      rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr q ha env aenv []]
  | CX a b =>
      intro _ ha env
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
      show some (Gate.CX (a.eval env aenv) (b.eval env aenv)) = _
      rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr a ha.1 env aenv [],
        FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr b ha.2 env aenv []]
      rfl
  | CCX a b c =>
      intro _ ha env
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
      show some (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv)) = _
      rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr a ha.1.1 env aenv [],
        FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr b ha.1.2 env aenv [],
        FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr c ha.2 env aenv []]
      rfl
  | H q => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | Rz q k => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | measure q c => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | cif c b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | prim n args => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | call n args => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | inv b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | ctrl q b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | embed o b _ => intro h; simp [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
  | ite p a b iha ihb =>
      intro h ha env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine,
        Bool.and_eq_true] at h
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
      show (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv)
        = some (if p.eval env then a.toGate env else b.toGate env)
      rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gpred_eval_congr p ha.1.1 env aenv []]
      by_cases hp : p.eval env []
      · rw [if_pos hp, if_pos hp, iha h.1 ha.1.2 env]
      · rw [if_neg hp, if_neg hp, ihb h.2 ha.2 env]
  | seq a b iha ihb =>
      intro h ha env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine,
        Bool.and_eq_true] at h
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
      show (match a.toGate? env aenv, b.toGate? env aenv with
            | some g, some h => some (Gate.seq g h) | _, _ => none) = _
      rw [iha h.1 ha.1 env, ihb h.2 ha.2 env]
      rfl
  | forRange v lo hi b ih =>
      intro h ha env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl env aenv
        v lo hi b (fun k => b.toGate ((v, lo.eval env aenv + k) :: env))
        (fun k => ih h ha.2 _)]
      rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr lo ha.1.1 env aenv [],
        FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr hi ha.1.2 env aenv []]
      rfl
  | forRangeH v lo hi b ih =>
      intro h ha env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeH_foldr env aenv
        v lo hi b (fun k => b.toGate ((v, lo.eval env aenv + k) :: env))
        (fun k => ih h ha.2 _)]
      rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr lo ha.1.1 env aenv [],
        FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr hi ha.1.2 env aenv []]
      rfl
  | forRangeDown v hi b ih =>
      intro h ha env
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine] at h
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeDown_foldl env aenv
        v hi b (fun k => b.toGate ((v, k) :: env)) (fun k => ih h ha.2 _)]
      rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr hi ha.1 env aenv []]
      rfl

/-- **★★★★ …and the consumer form at any `ArrEnv`.**  This is the version the lookup-add composition
uses, because the QROM reader's leg carries the table's `aenv`. -/
theorem toBaseCom_c_equiv_of_toGate_arrFree (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine c = true)
    (harr : c.arrSyms = []) (env : VarEnv) (off : Nat) (g : Gate) (hg : c.toGate env = g) :
    BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
      (Com.embedU (Gate.toUCom dim
        (FormalRV.Shor.Program.GateLang.gateShift off g))) := by
  subst hg
  exact FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate
    dim hd aenv c hfrag env off _ (toGate?_eq_some_toGate_of_arrFree aenv c hfrag harr env)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toGate?_eq_some_toGate_of_arrFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toBaseCom_c_equiv_of_toGate_arrFree

/-! ## §5. ★★★★ SEQUENTIAL COMPOSITION ON THE DENSITY RAIL

Every remaining weld in the lookup-add is `a ⨾ b` where each factor already has a `c_equiv` to a
library object.  §5 is that step, once: `toBaseCom`'s `.seq` arm maps `.seq` to `Com.useq` verbatim
(`GateLangLower.lean:122`), so the composition is `c_useq_congr` and nothing else. -/

/-- **★★★★ TWO LEGS COMPOSE.**

If `a` and `b` lower and each is `c_equiv` to a target, then `a ⨾ b` lowers to the `useq` of their
images and is `c_equiv` to the `useq` of the targets.

⇒ This is the rule that assembles the measured lookup-add out of read / add / unlookup, each of which
is proved separately.  Stated generically so it is written once rather than per composite. -/
theorem toBaseCom_seq_c_equiv {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b : Circ) (A B A' B' : BaseCom dim)
    (ha : a.toBaseCom aenv dim env off = some A)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hA : BaseCom.c_equiv A A') (hB : BaseCom.c_equiv B B') :
    (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq A B)
      ∧ BaseCom.c_equiv (Com.useq A B) (Com.useq A' B') := by
  refine ⟨?_, BaseCom.c_useq_congr _ _ _ _ hA hB⟩
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [ha, hb]

/-- **★★★ …and the three-leg form**, which is the shape of `gLaRunwayAt` (read ⨾ add ⨾ unlookup).

⚠ Right-nested, matching `⨾`'s `infixr:25`.  A left-nested target needs `c_useq_assoc` — the same
trap that made a per-level release proof in `QROM/CoherentReader` be about a lookalike until it was
anchored by `rfl`. -/
theorem toBaseCom_seq3_c_equiv {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b c : Circ) (A B C A' B' C' : BaseCom dim)
    (ha : a.toBaseCom aenv dim env off = some A)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hc : c.toBaseCom aenv dim env off = some C)
    (hA : BaseCom.c_equiv A A') (hB : BaseCom.c_equiv B B') (hC : BaseCom.c_equiv C C') :
    (Circ.seq a (Circ.seq b c)).toBaseCom aenv dim env off
        = some (Com.useq A (Com.useq B C))
      ∧ BaseCom.c_equiv (Com.useq A (Com.useq B C)) (Com.useq A' (Com.useq B' C')) := by
  obtain ⟨hbc, hbc'⟩ := toBaseCom_seq_c_equiv aenv env off b c B C B' C' hb hc hB hC
  exact toBaseCom_seq_c_equiv aenv env off a (Circ.seq b c) A (Com.useq B C) A'
    (Com.useq B' C') ha hbc hA hbc'

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toBaseCom_seq_c_equiv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toBaseCom_seq3_c_equiv
/-! ## §6. ★★★★ LOOP LOWERING ON THE DENSITY RAIL

`CircBaseComGateFragment.toGate_forRange_foldl` characterises a loop's `toGate?`.  The `toBaseCom`
twin was absent, and every measured loop needs it — the shipped unlookup's X-basis measurement sweep
and its outcome-conditioned reset are both `forRange`s that do NOT lower through `toGate?` at all
(they contain `measure` / `cif`), so the `Gate` route is unavailable for them. -/

/-! ⚠★★ **DUPLICATES REMOVED 2026-07-30.**  This section used to define `toBaseCom_forRange_foldl` and
`toBaseCom_forRangeDown_foldl`.  Both ALREADY EXISTED, with identical statements and the same proof
shape, as `CircBaseComBridge.toBaseCom_forRange_foldl` (`CircBaseComBridge.lean:171`) and
`CircBaseComBridge.toBaseCom_forRangeDown_foldl` (`:233`) — which this module transitively imports.

I wrote the second copies without grepping first.  Use the `CircBaseComBridge` ones; they are the
canonical home (that module owns the `Circ → BaseCom` lowering) and `CircBaseComGateFragment.lean:631`
already depended on them. -/

/-! ## §7. ★★★★★ MEASUREMENT DEFERRAL — a gate that misses the measured wire commutes with it

This is the infrastructure the shipped unlookup's DEFERRED form needs (measure-all, correct,
reset-all, versus the interleaved `measBitUncompute`).  The repo had the special case for one gate —
`QFT/SemiClassical.measure_then_controlled_Rz` and `crz_measure_comm` — and no general statement.

★ It needs NO new matrix theory.  A reversible gate permutes basis states, and a projector is
diagonal on them, so the whole thing reduces to a FRAME condition — "the gate does not change the
measured wire" — through the basis-action machinery of §2: `uc_eval_toUCom_acts_on_basis`,
`basis_vector_eq_f_to_vec_nat`, `matrix_eq_of_basis_action`, plus the two projector-on-basis lemmas.

⚠ The frame hypothesis is the real content and is exactly what the repo's `writeWires`/frame column
already proves for every gadget: `∀ f, Gate.applyNat g f p = f p`. -/

/-- **★★★★★ A GATE FRAMING THE MEASURED WIRE COMMUTES WITH ITS PROJECTOR.**

`uc_eval U * proj p b = proj p b * uc_eval U` whenever `U` is a well-typed reversible gate that leaves
wire `p` alone.  Proved by acting on basis states: both sides send `|f⟩` to `|applyNat g f⟩` gated on
`f p = b`, and the frame makes the two gates agree. -/
theorem uc_eval_proj_comm (dim p : Nat) (hp : p < dim) (b : Bool) (g : Gate)
    (hwt : Gate.WellTyped dim g) (hframe : ∀ f : Nat → Bool, Gate.applyNat g f p = f p) :
    uc_eval (Gate.toUCom dim g) * BaseUCom.proj p dim b
      = BaseUCom.proj p dim b * uc_eval (Gate.toUCom dim g) := by
  refine matrix_eq_of_basis_action _ _ (fun k => ?_)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  -- RHS's inner `uc_eval * f_to_vec` is the only match; the LHS has a `proj` in between.
  rw [uc_eval_toUCom_acts_on_basis dim g hwt]
  cases b with
  | false =>
      rw [proj_false_on_f_to_vec dim p hp (nat_to_funbool dim k.val),
        proj_false_on_f_to_vec dim p hp (Gate.applyNat g (nat_to_funbool dim k.val)),
        hframe (nat_to_funbool dim k.val)]
      by_cases hf : nat_to_funbool dim k.val p
      · rw [if_pos hf, if_pos hf]; simp
      · rw [if_neg hf, if_neg hf]
        exact uc_eval_toUCom_acts_on_basis dim g hwt (nat_to_funbool dim k.val)
  | true =>
      rw [proj_true_on_f_to_vec dim p hp (nat_to_funbool dim k.val),
        proj_true_on_f_to_vec dim p hp (Gate.applyNat g (nat_to_funbool dim k.val)),
        hframe (nat_to_funbool dim k.val)]
      by_cases hf : nat_to_funbool dim k.val p
      · rw [if_pos hf, if_pos hf]
        exact uc_eval_toUCom_acts_on_basis dim g hwt (nat_to_funbool dim k.val)
      · rw [if_neg hf, if_neg hf]; simp

/-- **★★★★★ HENCE MEASUREMENT DEFERS PAST SUCH A GATE.**

`measure p ⨾ U ≡ U ⨾ measure p` as density channels, whenever `U` frames `p`.

⇒ This is the rule that turns the shipped unlookup's DEFERRED form (all measurements, then all
corrections, then all resets) into the interleaved `measBitUncompute` form the coherence theorems are
stated about.  Generic: it is about any framing gate, not about `maskedPhaseFlips`. -/
theorem c_equiv_measure_comm (dim p : Nat) (hp : p < dim) (g : Gate)
    (hwt : Gate.WellTyped dim g) (hframe : ∀ f : Nat → Bool, Gate.applyNat g f p = f p) :
    BaseCom.c_equiv
      (Com.useq (BaseCom.measure p) (Com.embedU (Gate.toUCom dim g)))
      (Com.useq (Com.embedU (Gate.toUCom dim g)) (BaseCom.measure p)) := by
  funext ρ
  have hc := uc_eval_proj_comm dim p hp true g hwt hframe
  have hc' := uc_eval_proj_comm dim p hp false g hwt hframe
  have hct : ∀ b : Bool, (uc_eval (Gate.toUCom dim g) * BaseUCom.proj p dim b).conjTranspose
      = (BaseUCom.proj p dim b * uc_eval (Gate.toUCom dim g)).conjTranspose := by
    intro b; cases b with
    | false => rw [hc']
    | true => rw [hc]
  show uc_eval (Gate.toUCom dim g)
      * (BaseUCom.proj p dim true * ρ * (BaseUCom.proj p dim true).conjTranspose
        + BaseUCom.proj p dim false * ρ * (BaseUCom.proj p dim false).conjTranspose)
      * (uc_eval (Gate.toUCom dim g)).conjTranspose
    = BaseUCom.proj p dim true
        * (uc_eval (Gate.toUCom dim g) * ρ * (uc_eval (Gate.toUCom dim g)).conjTranspose)
        * (BaseUCom.proj p dim true).conjTranspose
      + BaseUCom.proj p dim false
        * (uc_eval (Gate.toUCom dim g) * ρ * (uc_eval (Gate.toUCom dim g)).conjTranspose)
        * (BaseUCom.proj p dim false).conjTranspose
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [show uc_eval (Gate.toUCom dim g)
          * (BaseUCom.proj p dim true * ρ * (BaseUCom.proj p dim true).conjTranspose)
          * (uc_eval (Gate.toUCom dim g)).conjTranspose
        = (uc_eval (Gate.toUCom dim g) * BaseUCom.proj p dim true) * ρ
          * ((uc_eval (Gate.toUCom dim g) * BaseUCom.proj p dim true)).conjTranspose by
      rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc], hc]
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]
  · rw [show uc_eval (Gate.toUCom dim g)
          * (BaseUCom.proj p dim false * ρ * (BaseUCom.proj p dim false).conjTranspose)
          * (uc_eval (Gate.toUCom dim g)).conjTranspose
        = (uc_eval (Gate.toUCom dim g) * BaseUCom.proj p dim false) * ρ
          * ((uc_eval (Gate.toUCom dim g) * BaseUCom.proj p dim false)).conjTranspose by
      rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc], hc']
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.uc_eval_proj_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.c_equiv_measure_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gflat_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gflat_I
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.uc_eval_eq_of_applyNat_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.uc_eval_eq_of_gflat_eq

end FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge
