/-
  FormalRV.Examples.Grover.Mcz — **`mcz` GETS A SEMANTICS, ON THE CANONICAL PATH.**
  ══════════════════════════════════════════════════════════════════════════════════════════
  ★ LANDED 2026-08-15.  `lake build FormalRV.Examples.Grover.Mcz`, EXIT=0.

  ## ⚠⚠⚠ READ THIS FIRST — WHY THIS IS NOT A SECOND SEMANTICS

  `mcz` had NO semantics anywhere in the repo: it was syntax in `FormalRV/QParamSpec/Oracles.lean` and
  `GateLang.lean` and nothing else, so a gadget could be built, lowered and COSTED with no theorem
  saying what it COMPUTES.  This file closes that — and the ONE thing that must not happen while
  closing it is the invention of a second evaluator.

  **NOTHING HERE EVALUATES A `Circ`.**  The semantics of `mcz` is, and remains, exactly

      Circ --elabAt--> ground Circ --toBaseCom--> BaseCom --c_eval--> Superoperator

  Every theorem below is an equation whose LEFT-hand side is `c_eval` (or `uc_eval`) applied to the
  **program's own lowering**, obtained from `elabAt groverGenv … (Circ.call "andChain" …)` and
  `Circ.reverse` of it.  There is no `mcz_eval`, no `mcz_matrix`, no alternative denotation, and no
  `Circ` recursion.

  **The `def`s below are the RIGHT-hand sides — state specifications, not evaluators.**
  `ccxBit`, `andHead`, `andStep`, `andChainRun` and `conjUpto` are functions `(Nat → Bool) →
  (Nat → Bool)` (or `→ Bool`): they say what happens to a computational-basis LABEL.  They are the
  same species as `MeasAdder`'s `gidney_target_val` and DJ's decoders, and they earn their keep only
  through theorems like

      andChain_basis_action :  c_eval C (pureOf dim f) = pureOf dim (andChainRun off anc m f)

  where `C` is the lowering.  Delete the `c_eval` side and they mean nothing; that is the test.
  (`revChain` / `revRun` are the reversed-composition helpers the uncompute needs, and
  `andChain_reverse_lowered_eq` ties them to the real `Circ.reverse` lowering.)

  ## WHAT IS PROVED

  * `andChain_basis_action` — the chain's lowering acts on a basis label as `andChainRun`.
  * `andChainRun_off_band` / `andChainRun_band` — WHAT that permutation is: the identity off the
    ancilla band, and the running conjunction `conjUpto off f j` on it (given the ancillas arrive
    `false`).  ★ `andChainRun_band` was DEAD CODE in the lane that produced it — consumed by nothing
    — until `mcz_kick_scalar_is_conjunction` below; the "if I deleted it, would this compile?" test
    caught that.
  * `andChain_compute_uncompute` — chain then `Circ.reverse` chain is the identity on basis labels,
    for EVERY `f`.  This is the `A`-shaped half.
  * `kick_scalar` / `kick_scalar_neg_pi` — the five-gate ABC term `mcz`'s controlled `Circ.Z`
    lowers to (`Circ.Z q = .Rz q 0`, so `lam = -pi`) multiplies a basis vector by
    `(-1)^(x_cq ∧ x_ct)`.  All four control cases discharged.
  * ★★★★★ `mcz_kick_scalar_is_conjunction` — ON THE CHAIN'S OUTPUT that scalar is the FULL
    conjunction `x₀ ∧ … ∧ x_{m+2}`, i.e. at `m = n−3` exactly `x₀ ∧ … ∧ x_{n−1}`.  **This is the
    `mcz` oracle phase, and it is the semantic content the gadget was missing.**

  ## ⚠ WHAT IS NOT YET PROVED, AND WHY THE DENSITY CAPSTONE IS WEAKER THAN IT LOOKS

  `mcz_body_identity_on_basis` says the whole body is the IDENTITY CHANNEL on a `pureOf` basis
  state.  That is TRUE and nearly content-free: on a basis state the `(-1)` is a GLOBAL phase and
  `c_eval` is a superoperator, so it cancels in `ρ ↦ UρU†`.  ⚠ The lane that produced it presented
  it as the five-star capstone; the audit found it adds nothing over the compute/uncompute lemma
  plus the identity-channel step.  **The phase is only visible on a SUPERPOSITION**, which is
  precisely Grover's actual input after the `H` band.

  ⇒ THE REMAINING BRIDGE, and it is what `grover_S` and `grover_A` both need: lift these to the
  VECTOR level as a `FormalRV.QParamSpec.BasisTransport.BasisAct`, i.e.

      BasisAct dim U_mcz (fun g => if <conjunction of g on the band> then -1 else 1) id

  and then `FormalRV.QParamSpec.BasisTransport.superOf_transport` carries it to `superOf`, inhabiting `hDmid` at ∀ `n`.
  `GroverIterate.lean` is imported here for exactly that purpose.  ⚠ `hDmid`'s `±1` elaborates at
  **ℤ** (zsmul), not ℂ — a restatement with a ℂ scalar will not unify.

  ## NON-VACUITY

  `hC` and `hD` (the "the lowering exists" hypotheses) are SATISFIABLE — `control_hC_satisfiable` is
  the hypothesis-free corollary, so §5–§8 are not vacuous.  `control_loop_nonempty` exhibits `m = 3`
  genuine trips at `n = 6, anc = 7` (the `n ≤ 3` edge truncates to `m = 0`, and the theorems are
  ∀-`m`).  `control_conjUpto_is_real` shows `conjUpto` at `j = 3` is a genuine 5-wire conjunction,
  not a `getD 0` stub.  `hsep : m + 2 < anc` is load-bearing — the step reads `off+m+2` and needs it
  below the ancilla band.

  No `sorry`, no `decide`, no `native_decide`.  Verified by a real `lake env lean` run carrying a
  deliberately failing sentinel (it errored, so the run was not a false green).
-/
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.Arithmetic.Correctness
import FormalRV.Examples.Grover.Iterate
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisTransport

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf c_eval_embedU_pureOf)
open FormalRV.BQAlgo
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Grover.Spec (groverGenv andChain_defines lower_unrollAsc_eq)
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Mcz

/-! ## §1. THE GENERIC TRANSPORT LAYER — parametric in the cell family AND the bit-action -/

/-- ★ A left fold of `useq` cells acts on a basis state by the fold of the per-cell bit-actions. -/
theorem c_eval_foldl_pureOf {dim : Nat} (cell : Nat → BaseCom dim)
    (step : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ (m : Nat), (∀ k, k < m → ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (step k f)) →
      ∀ (f : Nat → Bool),
        c_eval ((List.range m).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (pureOf dim f)
          = pureOf dim ((List.range m).foldl (fun g k => step k g) f) := by
  intro m
  induction m with
  | zero => intro _ f; rfl
  | succ m ih =>
      intro hcell f
      rw [List.range_succ, List.foldl_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
      show c_eval (cell m) (c_eval _ (pureOf dim f)) = _
      rw [ih (fun k hk => hcell k (Nat.lt_succ_of_lt hk)) f, hcell m (Nat.lt_succ_self m)]

/-- The shape `Circ.reverse` of an accumulate unrolling lowers to: RIGHT-nested, DESCENDING. -/
def revChain {dim : Nat} (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | m + 1 => Com.useq (cell m) (revChain cell m)

/-- The bit-action of `revChain`: run `step` at DESCENDING indices. -/
def revRun (step : Nat → (Nat → Bool) → (Nat → Bool)) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0,     f => f
  | m + 1, f => revRun step m (step m f)

/-- ★ GENERIC: lowering the REVERSE of an accumulate unrolling. -/
theorem lower_reverse_unrollAsc_eq {dim : Nat} {aenv : ArrEnv} {g : Nat → Circ}
    {cell : Nat → BaseCom dim} {env : VarEnv} {off : Nat}
    (hg : ∀ k, (Circ.reverse (g k)).toBaseCom aenv dim env off = some (cell k)) :
    ∀ m, (Circ.reverse (FormalRV.QParam.unrollAsc g m)).toBaseCom aenv dim env off
          = some (revChain cell m) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollAsc_succ]
      show ((Circ.seq (Circ.reverse (g m))
        (Circ.reverse (FormalRV.QParam.unrollAsc g m))).toBaseCom aenv dim env off) = _
      rw [FormalRV.QParamSpec.lower_seq_eq aenv (hg m) ih]
      rfl

/-- ★ Basis-state transport for the reversed shape. -/
theorem c_eval_revChain_pureOf {dim : Nat} (cell : Nat → BaseCom dim)
    (step : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ (m : Nat), (∀ k, k < m → ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (step k f)) →
      ∀ (f : Nat → Bool),
        c_eval (revChain cell m) (pureOf dim f) = pureOf dim (revRun step m f) := by
  intro m
  induction m with
  | zero => intro _ f; rfl
  | succ m ih =>
      intro hcell f
      show c_eval (revChain cell m) (c_eval (cell m) (pureOf dim f)) = _
      rw [hcell m (Nat.lt_succ_self m), ih (fun k hk => hcell k (Nat.lt_succ_of_lt hk))]
      rfl

/-- ★★ THE CANCELLATION: the descending run undoes the ascending fold when every cell is an
    involution.  This is the entire content of "`inv` uncomputes", stated once, parametrically. -/
theorem revRun_foldl_cancel (step : Nat → (Nat → Bool) → (Nat → Bool))
    (hinv : ∀ k f, step k (step k f) = f) :
    ∀ (m : Nat) (f : Nat → Bool),
      revRun step m ((List.range m).foldl (fun g k => step k g) f) = f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show revRun step m (step m (step m _)) = f
      rw [hinv m, ih f]

/-! ## §2. THE `CCX` LEAF -/

def ccxBit (a b c : Nat) (f : Nat → Bool) : Nat → Bool := update f c (xor (f c) (f a && f b))

/-- The lowered `CCX` leaf on a basis state, via the SHIPPED `gate_ccx_acts_on_basis`. -/
theorem c_eval_ccxLeaf_pureOf (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim (Gate.CCX a b c)) : BaseCom dim) (pureOf dim f)
      = pureOf dim (ccxBit a b c f) :=
  c_eval_embedU_pureOf dim _ f _ (gate_ccx_acts_on_basis dim a b c ha hb hc hab hac hbc f)

theorem ccxBit_involutive (a b c : Nat) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    ccxBit a b c (ccxBit a b c f) = f := by
  show update (update f c (xor (f c) (f a && f b))) c
      (xor (update f c (xor (f c) (f a && f b)) c)
        (update f c (xor (f c) (f a && f b)) a && update f c (xor (f c) (f a && f b)) b)) = f
  rw [update_neq _ _ _ _ hac, update_neq _ _ _ _ hbc, update_eq, update_idem,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false, update_self]

/-! ## §3. THE AND CHAIN'S ASSIGNMENT -/

def andHead (off anc : Nat) (f : Nat → Bool) : Nat → Bool :=
  ccxBit (off + 0) (off + 1) (off + anc) f

def andStep (off anc k : Nat) (f : Nat → Bool) : Nat → Bool :=
  ccxBit (off + k + 2) (off + anc + k) (off + anc + k + 1) f

def andChainRun (off anc m : Nat) (f : Nat → Bool) : Nat → Bool :=
  (List.range m).foldl (fun g k => andStep off anc k g) (andHead off anc f)

theorem andChainRun_zero (off anc : Nat) (f : Nat → Bool) :
    andChainRun off anc 0 f = andHead off anc f := rfl

theorem andChainRun_succ (off anc m : Nat) (f : Nat → Bool) :
    andChainRun off anc (m + 1) f = andStep off anc m (andChainRun off anc m f) := by
  simp only [andChainRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `conjUpto off f j = x₀ ∧ x₁ ∧ … ∧ x_{j+1}`. -/
def conjUpto (off : Nat) (f : Nat → Bool) : Nat → Bool
  | 0     => f (off + 0) && f (off + 1)
  | j + 1 => conjUpto off f j && f (off + j + 2)

theorem c_eval_andHead (dim off anc : Nat) (hanc : 2 ≤ anc) (hdim : off + anc < dim)
    (f : Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim (Gate.CCX (off + 0) (off + 1) (off + anc)))
              : BaseCom dim) (pureOf dim f)
      = pureOf dim (andHead off anc f) :=
  c_eval_ccxLeaf_pureOf dim _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) f

theorem c_eval_andStep (dim off anc k : Nat) (hsep : k + 2 < anc)
    (hdim : off + anc + k + 1 < dim) (f : Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim (Gate.CCX (off + (1 + k + 1))
              (off + (anc + (1 + k) - 1)) (off + (anc + (1 + k))))) : BaseCom dim) (pureOf dim f)
      = pureOf dim (andStep off anc k f) := by
  have h1 : off + (1 + k + 1) = off + k + 2 := by omega
  have h2 : off + (anc + (1 + k) - 1) = off + anc + k := by omega
  have h3 : off + (anc + (1 + k)) = off + anc + k + 1 := by omega
  rw [h1, h2, h3]
  exact c_eval_ccxLeaf_pureOf dim _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) f

theorem andHead_involutive (off anc : Nat) (hanc : 2 ≤ anc) (f : Nat → Bool) :
    andHead off anc (andHead off anc f) = f :=
  ccxBit_involutive _ _ _ (by omega) (by omega) f

theorem andStep_involutive (off anc k : Nat) (hanc : 1 < anc) (f : Nat → Bool) :
    andStep off anc k (andStep off anc k f) = f :=
  ccxBit_involutive _ _ _ (by omega) (by omega) f

/-! ## §4. THE LOWERING EQUATIONS — forward and reverse, EQUATIONAL not `isSome` -/

theorem andChain_lowered_eq {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr) :
    ((elabAt groverGenv aenv (fu + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off)
      = some (Com.useq
          (Com.embedU (Gate.toUCom dim
            (Gate.CCX (off + 0) (off + 1) (off + ancE.eval env aenv))))
          ((List.range (nE.eval env aenv - 2 - 1)).foldl
            (fun acc k => Com.useq acc
              (Com.embedU (Gate.toUCom dim (Gate.CCX
                (off + (1 + k + 1))
                (off + (ancE.eval env aenv + (1 + k) - 1))
                (off + (ancE.eval env aenv + (1 + k)))))))
            Com.cskip)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show ((elabAt groverGenv aenv (fu + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (fu + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt groverGenv aenv (fu + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))).toBaseCom
              aenv dim envL off) = _
  rw [FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.lower_seq_eq aenv ?_ ?_
  · rw [FormalRV.QParam.elab_CCX]; rfl
  · rw [FormalRV.QParam.elab_forRange]
    exact lower_unrollAsc_eq (fun k => by rw [FormalRV.QParam.elab_CCX]; rfl) _

/-- ★★ THE UNCOMPUTE, LOWERED.  ⚠ `elab_inv` gives `(elabAt … f env b).reverse`, so this is
    exactly the object `mcz`'s `Circ.inv (gc "andChain" …)` produces (checked against source). -/
theorem andChain_reverse_lowered_eq {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv)
    (fu off : Nat) (nE ancE : GExpr) :
    ((Circ.reverse (elabAt groverGenv aenv (fu + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM))).toBaseCom aenv dim envL off)
      = some (Com.useq
          (revChain (fun k => Com.embedU (Gate.toUCom dim (Gate.CCX
                (off + (1 + k + 1))
                (off + (ancE.eval env aenv + (1 + k) - 1))
                (off + (ancE.eval env aenv + (1 + k))))))
            (nE.eval env aenv - 2 - 1))
          (Com.embedU (Gate.toUCom dim
            (Gate.CCX (off + 0) (off + 1) (off + ancE.eval env aenv))))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show ((Circ.reverse (elabAt groverGenv aenv (fu + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM))).toBaseCom aenv dim envL off) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (fu + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((Circ.reverse (elabAt groverGenv aenv (fu + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")))))).toBaseCom
              aenv dim envL off) = _
  rw [FormalRV.QParam.elab_seq]
  show ((Circ.seq
      (Circ.reverse (elabAt groverGenv aenv (fu + 1 + 1) env
        (Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))))
      (Circ.reverse (elabAt groverGenv aenv (fu + 1 + 1) env
        (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv)))))).toBaseCom
          aenv dim envL off) = _
  refine FormalRV.QParamSpec.lower_seq_eq aenv ?_ ?_
  · rw [FormalRV.QParam.elab_forRange]
    exact lower_reverse_unrollAsc_eq (fun k => by rw [FormalRV.QParam.elab_CCX]; rfl) _
  · rw [FormalRV.QParam.elab_CCX]; rfl

/-! ## §5. THE CONTRACT — THE CHAIN'S BASIS ACTION -/

theorem andChain_basis_action {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr)
    (hsep : (nE.eval env aenv - 2 - 1) + 2 < ancE.eval env aenv)
    (hdim : off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) < dim)
    (C : BaseCom dim)
    (hC : (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f)
      = pureOf dim (andChainRun off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1) f) := by
  rw [andChain_lowered_eq aenv env envL fu off nE ancE] at hC
  cases Option.some.inj hC
  show c_eval _ (c_eval (Com.embedU (Gate.toUCom dim (Gate.CCX _ _ _))) (pureOf dim f)) = _
  rw [c_eval_andHead dim off (ancE.eval env aenv) (by omega) (by omega) f,
      c_eval_foldl_pureOf _ (fun k => andStep off (ancE.eval env aenv) k) _
        (fun k hk g => c_eval_andStep dim off (ancE.eval env aenv) k (by omega) (by omega) g)
        (andHead off (ancE.eval env aenv) f)]
  rfl

/-! ### §5.1 WHAT THE PERMUTATION IS -/

/-- ★ OFF THE ANCILLA BAND THE CHAIN IS THE IDENTITY.  No hypotheses. -/
theorem andChainRun_off_band (off anc : Nat) :
    ∀ (m : Nat) (f : Nat → Bool) (w : Nat),
      (w < off + anc ∨ off + anc + m < w) → andChainRun off anc m f w = f w := by
  intro m
  induction m with
  | zero =>
      intro f w hw
      show update f (off + anc) _ w = f w
      exact update_neq _ _ _ _ (by omega)
  | succ m ih =>
      intro f w hw
      rw [andChainRun_succ]
      show update (andChainRun off anc m f) (off + anc + m + 1) _ w = f w
      rw [update_neq _ _ _ _ (by omega)]
      exact ih f w (by omega)

/-- ★★★★★ ON THE BAND THE CHAIN WRITES THE RUNNING CONJUNCTION: `anc_j ↦ x₀ ∧ … ∧ x_{j+1}`.

    ⚠ `hsep : m + 2 < anc` is LOAD-BEARING and NOT implied by `2 ≤ anc`: the step reads wire
    `off+m+2` and needs it BELOW the ancilla band.  In Grover it comes from `n ≤ anc`.

    ⚠⚠ IN THE ORIGINAL FILE THIS LEMMA WAS DEAD — nothing downstream used it.  §10 is the first
    consumer. -/
theorem andChainRun_band (off anc : Nat) :
    ∀ (m : Nat), m + 2 < anc → ∀ (f : Nat → Bool),
      (∀ j, j ≤ m → f (off + anc + j) = false) →
      ∀ j, j ≤ m → andChainRun off anc m f (off + anc + j) = conjUpto off f j := by
  intro m
  induction m with
  | zero =>
      intro _ f hzero j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      have h0 : f (off + anc + 0) = false := hzero 0 (Nat.le_refl 0)
      show update f (off + anc) (xor (f (off + anc)) (f (off + 0) && f (off + 1))) (off + anc) = _
      rw [update_eq, show f (off + anc) = false from h0, Bool.false_xor]
      rfl
  | succ m ih =>
      intro hsep f hzero j hj
      rcases Nat.lt_or_ge j (m + 1) with hlt | hge
      · rw [andChainRun_succ]
        show update (andChainRun off anc m f) (off + anc + m + 1) _ (off + anc + j) = _
        rw [update_neq _ _ _ _ (by omega)]
        exact ih (by omega) f (fun i hi => hzero i (by omega)) j (by omega)
      · have hjm : j = m + 1 := by omega
        subst hjm
        have hgz : andChainRun off anc m f (off + anc + m + 1) = false := by
          rw [andChainRun_off_band off anc m f _ (by omega)]
          exact hzero (m + 1) (Nat.le_refl _)
        have hgx : andChainRun off anc m f (off + m + 2) = f (off + m + 2) :=
          andChainRun_off_band off anc m f _ (by omega)
        have hgc : andChainRun off anc m f (off + anc + m) = conjUpto off f m :=
          ih (by omega) f (fun i hi => hzero i (by omega)) m (Nat.le_refl m)
        show andChainRun off anc (m + 1) f (off + anc + m + 1) = _
        rw [andChainRun_succ]
        show update (andChainRun off anc m f) (off + anc + m + 1)
              (xor (andChainRun off anc m f (off + anc + m + 1))
                (andChainRun off anc m f (off + m + 2)
                  && andChainRun off anc m f (off + anc + m))) (off + anc + m + 1) = _
        rw [update_eq, hgz, hgx, hgc, Bool.false_xor]
        exact Bool.and_comm _ _

/-! ## §6. THE UNCOMPUTE IS EXACT -/

theorem andChain_uncompute_basis {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr)
    (hsep : (nE.eval env aenv - 2 - 1) + 2 < ancE.eval env aenv)
    (hdim : off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) < dim)
    (D : BaseCom dim)
    (hD : (Circ.reverse (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM))).toBaseCom aenv dim envL off = some D)
    (f : Nat → Bool) :
    c_eval D (pureOf dim (andChainRun off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1) f))
      = pureOf dim f := by
  rw [andChain_reverse_lowered_eq aenv env envL fu off nE ancE] at hD
  cases Option.some.inj hD
  show c_eval (Com.embedU (Gate.toUCom dim (Gate.CCX _ _ _)))
        (c_eval (revChain _ _) (pureOf dim _)) = _
  rw [c_eval_revChain_pureOf _ (fun k => andStep off (ancE.eval env aenv) k) _
        (fun k hk g => c_eval_andStep dim off (ancE.eval env aenv) k (by omega) (by omega) g)
        (andChainRun off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1) f)]
  rw [show revRun (fun k => andStep off (ancE.eval env aenv) k)
            (nE.eval env aenv - 2 - 1)
            (andChainRun off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1) f)
          = andHead off (ancE.eval env aenv) f from
        revRun_foldl_cancel _
          (fun k g => andStep_involutive off (ancE.eval env aenv) k (by omega) g) _ _]
  rw [c_eval_andHead dim off (ancE.eval env aenv) (by omega) (by omega)
        (andHead off (ancE.eval env aenv) f),
      andHead_involutive off (ancE.eval env aenv) (by omega) f]

/-- ★★★★★ **THE CHAIN PAIR.**  `andChain` then its `Circ.inv` is the IDENTITY channel on every
    computational basis state — ∀ `n`, ∀ `anc`, ∀ `off`, ∀ `dim`, ∀ fuel. -/
theorem andChain_compute_uncompute {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr)
    (hsep : (nE.eval env aenv - 2 - 1) + 2 < ancE.eval env aenv)
    (hdim : off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) < dim)
    (C D : BaseCom dim)
    (hC : (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some C)
    (hD : (Circ.reverse (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM))).toBaseCom aenv dim envL off = some D)
    (f : Nat → Bool) :
    c_eval D (c_eval C (pureOf dim f)) = pureOf dim f := by
  rw [andChain_basis_action aenv env envL fu off nE ancE hsep hdim C hC f]
  exact andChain_uncompute_basis aenv env envL fu off nE ancE hsep hdim D hD f

/-! ## §7. THE PHASE KICK ON THE DENSITY RAIL (identity channel — a LIMITATION, see §10) -/

theorem phase_unit (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I))
      = 1 := by
  have h : (θ : ℂ) * Complex.I + (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = 0 := by
    simp [Complex.conj_I]
  rw [← Complex.exp_conj, ← Complex.exp_add, h, Complex.exp_zero]

theorem phase_unit_if (θ : ℝ) (b : Bool) :
    (if b = true then Complex.exp ((θ : ℂ) * Complex.I) else 1)
      * (starRingEnd ℂ) (if b = true then Complex.exp ((θ : ℂ) * Complex.I) else 1) = 1 := by
  cases b
  · simp
  · simpa using phase_unit θ

theorem unit_mul {a b : ℂ} (ha : a * (starRingEnd ℂ) a = 1) (hb : b * (starRingEnd ℂ) b = 1) :
    (a * b) * (starRingEnd ℂ) (a * b) = 1 := by
  rw [map_mul]
  calc a * b * ((starRingEnd ℂ) a * (starRingEnd ℂ) b)
      = (a * (starRingEnd ℂ) a) * (b * (starRingEnd ℂ) b) := by ring
    _ = 1 := by rw [ha, hb]; ring

theorem c_eval_embedU_pureOf_phase {dim : Nat} (u : BaseUCom dim) (f : Nat → Bool) (c : ℂ)
    (hu : uc_eval u * f_to_vec dim f = c • f_to_vec dim f)
    (hc : c * (starRingEnd ℂ) c = 1) :
    c_eval (Com.embedU u) (pureOf dim f) = pureOf dim f := by
  show uc_eval u * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * (uc_eval u)ᴴ = _
  have hconj : (f_to_vec dim f)ᴴ * (uc_eval u)ᴴ = (starRingEnd ℂ) c • (f_to_vec dim f)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hu, Matrix.conjTranspose_smul]; rfl
  rw [Matrix.mul_assoc, Matrix.mul_assoc (f_to_vec dim f), hconj,
    Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hu, Matrix.smul_mul, smul_smul,
    mul_comm ((starRingEnd ℂ) c) c, hc, one_smul]
  rfl

theorem uc_seq_apply {dim : Nat} (a b : BaseUCom dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    uc_eval (UCom.seq a b) * v = uc_eval b * (uc_eval a * v) := by
  rw [uc_eval_seq, Matrix.mul_assoc]

/-- ★★ THE KICK'S BASIS ACTION: an EXPLICIT diagonal scalar, at abstract `cq`, `ct`, `λ`, `dim`.
    ⚠ This five-gate term is EXACTLY what `Circ.toBaseCom`'s controlled-phase arm emits
    (GateLangLower.lean:105-114); `Circ.Z q = .Rz q (.lit 0)` (GateLang.lean:428), so `mcz`'s
    `Circ.ctrl _ (Circ.Z _)` hits that arm with `lam = -(π / 2^0) = -π`. -/
theorem kick_scalar (dim cq ct : Nat) (hcq : cq < dim) (hct : ct < dim) (hne : cq ≠ ct)
    (lam : ℝ) (f : Nat → Bool) :
    uc_eval (UCom.seq (BaseUCom.Rz (lam / 2) cq)
              (UCom.seq (BaseUCom.CNOT cq ct)
                (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
                  (UCom.seq (BaseUCom.CNOT cq ct) (BaseUCom.Rz (lam / 2) ct))))
              : BaseUCom dim) * f_to_vec dim f
      = ((if f cq = true then Complex.exp (((lam / 2 : ℝ) : ℂ) * Complex.I) else 1)
          * (if (xor (f ct) (f cq)) = true
                then Complex.exp (((-(lam / 2) : ℝ) : ℂ) * Complex.I) else 1)
          * (if f ct = true then Complex.exp (((lam / 2 : ℝ) : ℂ) * Complex.I) else 1))
        • f_to_vec dim f := by
  have hback : update (update f ct (xor (f ct) (f cq))) ct
      (xor (update f ct (xor (f ct) (f cq)) ct) (update f ct (xor (f ct) (f cq)) cq)) = f := by
    rw [update_neq _ _ _ _ hne, update_eq, update_idem, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false, update_self]
  rw [uc_seq_apply, uc_seq_apply, uc_seq_apply, uc_seq_apply,
    f_to_vec_Rz_uc_eval dim cq hcq (lam / 2) f,
    Matrix.mul_smul,
    f_to_vec_CNOT_proved dim cq ct f hcq hct hne,
    Matrix.mul_smul,
    f_to_vec_Rz_uc_eval dim ct hct (-(lam / 2)) (update f ct (xor (f ct) (f cq))),
    update_eq,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    f_to_vec_CNOT_proved dim cq ct (update f ct (xor (f ct) (f cq))) hcq hct hne,
    hback,
    Matrix.mul_smul,
    f_to_vec_Rz_uc_eval dim ct hct (lam / 2) f,
    smul_smul, smul_smul]

/-- ★ THE KICK IS THE IDENTITY CHANNEL ON A BASIS STATE.  ⚠ READ AS A LIMITATION of `pureOf`,
    not as a statement about `mcz`: §10 recovers the phase on the vector rail. -/
theorem c_eval_kick_pureOf (dim cq ct : Nat) (hcq : cq < dim) (hct : ct < dim) (hne : cq ≠ ct)
    (lam : ℝ) (f : Nat → Bool) :
    c_eval (Com.embedU (UCom.seq (BaseUCom.Rz (lam / 2) cq)
              (UCom.seq (BaseUCom.CNOT cq ct)
                (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
                  (UCom.seq (BaseUCom.CNOT cq ct) (BaseUCom.Rz (lam / 2) ct)))))
              : BaseCom dim) (pureOf dim f) = pureOf dim f :=
  c_eval_embedU_pureOf_phase _ f _ (kick_scalar dim cq ct hcq hct hne lam f)
    (unit_mul (unit_mul (phase_unit_if (lam / 2) (f cq))
        (phase_unit_if (-(lam / 2)) (xor (f ct) (f cq))))
      (phase_unit_if (lam / 2) (f ct)))

/-! ## §8. `mcz`'s BODY ON A BASIS STATE (density rail) -/

theorem mcz_body_identity_on_basis {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv)
    (fu off : Nat) (nE ancE : GExpr)
    (hsep : (nE.eval env aenv - 2 - 1) + 2 < ancE.eval env aenv)
    (hdim : off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) < dim)
    (cq ct : Nat) (hcq : cq < dim) (hct : ct < dim) (hne : cq ≠ ct) (lam : ℝ)
    (C D : BaseCom dim)
    (hC : (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some C)
    (hD : (Circ.reverse (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM))).toBaseCom aenv dim envL off = some D)
    (f : Nat → Bool) :
    c_eval D
        (c_eval (Com.embedU (UCom.seq (BaseUCom.Rz (lam / 2) cq)
                  (UCom.seq (BaseUCom.CNOT cq ct)
                    (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
                      (UCom.seq (BaseUCom.CNOT cq ct) (BaseUCom.Rz (lam / 2) ct)))))
                  : BaseCom dim)
          (c_eval C (pureOf dim f)))
      = pureOf dim f := by
  rw [andChain_basis_action aenv env envL fu off nE ancE hsep hdim C hC f,
    c_eval_kick_pureOf dim cq ct hcq hct hne lam _]
  exact andChain_uncompute_basis aenv env envL fu off nE ancE hsep hdim D hD f

/-! ## §10. ★★★★★ **NEW — THE PHASE, PROVED.**  Refutes the original's §9.1.

The original said the `(−1)^[x₀∧…∧x_{n−1}]` phase was "listed rather than claimed".  It is not a
barrier: `kick_scalar` already carries the scalar, and at `mcz`'s actual `λ = −π` it evaluates in
closed form.  Both lemmas below are ∀-parametric in `dim`, `off`, `anc`, `m`. -/

/-- ★ At `λ = −π` (which is what `Circ.Z` gives) the kick's scalar is EXACTLY `(−1)^(x_cq ∧ x_ct)`.
    All four control cases are discharged, so this is not a one-branch claim. -/
theorem kick_scalar_neg_pi (dim cq ct : Nat) (hcq : cq < dim) (hct : ct < dim) (hne : cq ≠ ct)
    (f : Nat → Bool) :
    uc_eval (UCom.seq (BaseUCom.Rz ((-Real.pi) / 2) cq)
              (UCom.seq (BaseUCom.CNOT cq ct)
                (UCom.seq (BaseUCom.Rz (-((-Real.pi) / 2)) ct)
                  (UCom.seq (BaseUCom.CNOT cq ct) (BaseUCom.Rz ((-Real.pi) / 2) ct))))
              : BaseUCom dim) * f_to_vec dim f
      = (if (f cq && f ct) = true then (-1 : ℂ) else 1) • f_to_vec dim f := by
  have hcross : Complex.exp ((((-Real.pi)/2 : ℝ) : ℂ) * Complex.I)
              * Complex.exp (((-((-Real.pi)/2) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add,
      show ((((-Real.pi)/2 : ℝ) : ℂ) * Complex.I + (((-((-Real.pi)/2) : ℝ)) : ℂ) * Complex.I)
        = 0 by push_cast; ring, Complex.exp_zero]
  have hsq : Complex.exp ((((-Real.pi)/2 : ℝ) : ℂ) * Complex.I)
           * Complex.exp ((((-Real.pi)/2 : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [← Complex.exp_add,
      show ((((-Real.pi)/2 : ℝ) : ℂ) * Complex.I + (((-Real.pi)/2 : ℝ) : ℂ) * Complex.I)
        = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [kick_scalar dim cq ct hcq hct hne (-Real.pi) f]
  congr 1
  cases hq : f cq <;> cases htv : f ct <;> simp_all <;> linear_combination hcross

/-- ★★★★★ **THE ORACLE PHASE.**  On the AND-chain's OUTPUT the kick's scalar is exactly the FULL
    CONJUNCTION of the input wires: `conjUpto off f (m+1) = x₀ ∧ … ∧ x_{m+2}`, which at `m = n−3`
    (`mcz`'s actual trip count, control `anc+n−3`, target `n−1`) is `x₀ ∧ … ∧ x_{n−1}`.

    ★ THIS IS THE FIRST CONSUMER OF `andChainRun_band`, which was dead code in the original file. -/
theorem mcz_kick_scalar_is_conjunction (dim off anc m : Nat)
    (hsep : m + 2 < anc) (hcq : off + anc + m < dim) (hct : off + m + 2 < dim)
    (f : Nat → Bool) (hzero : ∀ j, j ≤ m → f (off + anc + j) = false) :
    uc_eval (UCom.seq (BaseUCom.Rz ((-Real.pi) / 2) (off + anc + m))
              (UCom.seq (BaseUCom.CNOT (off + anc + m) (off + m + 2))
                (UCom.seq (BaseUCom.Rz (-((-Real.pi) / 2)) (off + m + 2))
                  (UCom.seq (BaseUCom.CNOT (off + anc + m) (off + m + 2))
                    (BaseUCom.Rz ((-Real.pi) / 2) (off + m + 2)))))
              : BaseUCom dim) * f_to_vec dim (andChainRun off anc m f)
      = (if conjUpto off f (m + 1) = true then (-1 : ℂ) else 1)
        • f_to_vec dim (andChainRun off anc m f) := by
  rw [kick_scalar_neg_pi dim _ _ hcq hct (by omega) (andChainRun off anc m f)]
  congr 2
  rw [andChainRun_band off anc m hsep f hzero m (Nat.le_refl m),
    andChainRun_off_band off anc m f (off + m + 2) (by omega)]
  rfl

/-! ## §11. NON-VACUITY CONTROLS — these are the checks, not decoration. -/

/-- ★ CONTROL 1: `hC` IS SATISFIABLE.  §5/§6/§8 take `… .toBaseCom … = some C` as a hypothesis;
    if that were unsatisfiable they would be vacuous.  §4 discharges it unconditionally, so this
    hypothesis-FREE corollary exists.  If `hC` were refutable this would not typecheck. -/
theorem control_hC_satisfiable {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr)
    (hsep : (nE.eval env aenv - 2 - 1) + 2 < ancE.eval env aenv)
    (hdim : off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt groverGenv aenv (fu + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some C ∧
      c_eval C (pureOf dim f)
        = pureOf dim (andChainRun off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1) f) :=
  ⟨_, andChain_lowered_eq aenv env envL fu off nE ancE,
   andChain_basis_action aenv env envL fu off nE ancE hsep hdim _
     (andChain_lowered_eq aenv env envL fu off nE ancE) f⟩

/-- ★ CONTROL 2: THE LOOP IS NON-EMPTY AT A REAL SETTING.  `n = 6`, `anc = 7` gives
    `m = 6 − 2 − 1 = 3` genuine loop trips, so the ∀-statements are not being read only at the
    degenerate `n ≤ 3` point where `n − 2 − 1` truncates to `0`. -/
theorem control_loop_nonempty {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (hdim : off + 7 + 3 < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt groverGenv aenv (fu + 4) env
        (Circ.call "andChain" [.lit 6, .lit 7] MapExpr.idM)).toBaseCom aenv dim envL off
          = some C ∧
      c_eval C (pureOf dim f) = pureOf dim (andChainRun off 7 3 f) :=
  control_hC_satisfiable aenv env envL fu off (.lit 6) (.lit 7)
    (by show (6:Nat) - 2 - 1 + 2 < 7; omega) (by exact hdim) f

/-- ★ CONTROL 3: the band lemma is non-empty at `m = 3` and reads out a FOUR-wire conjunction,
    not a `getD 0` stub.  `conjUpto off f 3 = x₀ ∧ x₁ ∧ x₂ ∧ x₃ ∧ x₄`. -/
theorem control_conjUpto_is_real (off : Nat) (f : Nat → Bool) :
    conjUpto off f 3
      = ((((f (off+0) && f (off+1)) && f (off+2)) && f (off+3)) && f (off+4)) := by
  show ((((f (off+0) && f (off+1)) && f (off+0+2)) && f (off+1+2)) && f (off+2+2)) = _
  rw [show off+0+2 = off+2 by omega, show off+1+2 = off+3 by omega,
    show off+2+2 = off+4 by omega]

end FormalRV.Examples.Grover.Mcz

/-! ## §12.  THE VERIFIER GATE -/

#verify_clean FormalRV.Examples.Grover.Mcz.andChain_basis_action
#verify_clean FormalRV.Examples.Grover.Mcz.andChainRun_band
#verify_clean FormalRV.Examples.Grover.Mcz.andChainRun_off_band
#verify_clean FormalRV.Examples.Grover.Mcz.andChain_compute_uncompute
#verify_clean FormalRV.Examples.Grover.Mcz.kick_scalar
#verify_clean FormalRV.Examples.Grover.Mcz.kick_scalar_neg_pi
#verify_clean FormalRV.Examples.Grover.Mcz.mcz_kick_scalar_is_conjunction
#verify_clean FormalRV.Examples.Grover.Mcz.mcz_body_identity_on_basis
#verify_clean FormalRV.Examples.Grover.Mcz.control_hC_satisfiable
#verify_clean FormalRV.Examples.Grover.Mcz.control_loop_nonempty
#verify_clean FormalRV.Examples.Grover.Mcz.control_conjUpto_is_real
