import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.QPE.ControlledGates
import FormalRV.Verifier.ProofGate

/-!
# The recognisers, the phase layer and the release cells

The recognisers of the three shipped release cells (`isMz`, `isMx`, `isMxRz`), pairwise disjoint;
the phase sub-language `dPhase` with its wire conditions `pSafe`; the `EGate` shift and fold
(`shiftEGate_foldl`); the leaf rule `leaf_channel`; the invisibility of a diagonal gate on the
`pureOf` column (`rz_channel_pureOf`, `cphase_channel_pureOf`); the phase layer's channel
(`pSafe_channel_id`); and the channels of the `mz` cell and the `mx_rz` cell
(`mxRzCell_channel_pureOf`).
-/

namespace FormalRV.Shor.ProgramAdapters.CircMzFragment

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircGateBridge
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.EGateShift
open FormalRV.Arithmetic
open FormalRV.Arithmetic (shiftGate)
open scoped Matrix

set_option autoImplicit false

/-! ## §1. The recognisers — the three shipped release cells, and nothing else -/

/-- Recognise exactly `Circ.mz q = .seq (.measure q q) (.cif q (.X q))`.  Deliberately narrower
than `CircEGateBridge.mzPeep?`, which accepts `mzPeepOf q c` for any classical slot `c`; see the
module header for why that is unsound on the density rail. -/
def isMz : Circ → Option GExpr
  | .seq (.measure q c) b => if Circ.seq (Circ.measure q c) b = Circ.mz q then some q else none
  | _ => none

theorem isMz_mz (q : GExpr) : isMz (Circ.mz q) = some q := by
  show (if Circ.seq (Circ.measure q q) (Circ.cif q (Circ.X q)) = Circ.mz q then some q else none)
      = some q
  have h : Circ.seq (Circ.measure q q) (Circ.cif q (Circ.X q)) = Circ.mz q := rfl
  rw [h, ite_eq_left rfl]

/-- Inversion: the recogniser fires only on the shipped cell. -/
theorem isMz_eq_some {c : Circ} {q : GExpr} (h : isMz c = some q) : c = Circ.mz q := by
  unfold isMz at h
  split at h
  · next q' _ b =>
      split at h
      · next heq =>
          have hq : q' = q := by injection h
          subst hq
          exact heq
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- Recognise the X-basis release cell `H q ; mz q` (`Release.mxCell`).  `Circ.denote` sends this to
the identity, so it is exactly the construct the value rail cannot see. -/
def isMx : Circ -> Option GExpr
  | .seq (.H q) b => if b = Circ.mz q then some q else none
  | _ => none

theorem isMx_mx (q : GExpr) : isMx (Circ.seq (Circ.H q) (Circ.mz q)) = some q := by
  show (if Circ.mz q = Circ.mz q then some q else none) = some q
  rw [ite_eq_left rfl]

theorem isMx_eq_some {c : Circ} {q : GExpr} (h : isMx c = some q) :
    c = Circ.seq (Circ.H q) (Circ.mz q) := by
  unfold isMx at h
  split at h
  · next qq b =>
      split at h
      · next heq =>
          have hq : qq = q := by injection h
          subst hq
          rw [heq]
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The paper's `mx_rz` cell, as a `Circ`.

Transcribed from the frozen `powerProductRelease` (`gidneyGadgets` in
`FormalRV/Shor/Program/GidneyPrograms/GadgetLibrary.lean`):

    H q ⨾ measure q q ⨾ cif q ( CZ (pp+S) (addr+i) ⨾ X q )

i.e. an X-basis measure-and-clear whose classical fixup carries a diagonal phase correction `P` in
front of the reset `X`.  `⨾` is `infixr` (`FormalRV/QParam/GateLang/CircAndGadgets.lean`), so the
association is exactly the right-nesting below.  This is the cell `mzPeep?` cannot see. -/
def mxRzCell (q : GExpr) (P : Circ) : Circ :=
  Circ.seq (Circ.H q) (Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq P (Circ.X q))))

/-- Recognise the `mx_rz` cell, returning the released wire and its phase fixup.  Every one of the
four index positions is checked against `q`: a cell that measured one wire and conditioned on
another would be a different circuit on this rail (§10 `isMxRz_refuses_crossed_cell`). -/
def isMxRz : Circ → Option (GExpr × Circ)
  | .seq (.H q) (.seq (.measure q1 c1) (.cif c2 (.seq P (.X q2)))) =>
      if Circ.seq (Circ.H q) (Circ.seq (Circ.measure q1 c1) (Circ.cif c2 (Circ.seq P (Circ.X q2))))
          = mxRzCell q P then some (q, P) else none
  | _ => none

theorem isMxRz_mxRzCell (q : GExpr) (P : Circ) : isMxRz (mxRzCell q P) = some (q, P) := by
  show (if mxRzCell q P = mxRzCell q P then some (q, P) else none) = some (q, P)
  rw [ite_eq_left rfl]

/-- Inversion: the recogniser fires only on a literal `mx_rz` cell. -/
theorem isMxRz_eq_some {c : Circ} {q : GExpr} {P : Circ} (h : isMxRz c = some (q, P)) :
    c = mxRzCell q P := by
  unfold isMxRz at h
  split at h
  · next q0 q1 c1 c2 P0 q2 =>
      split at h
      · next heq =>
          have hq : q0 = q := congrArg Prod.fst (Option.some.inj h)
          have hP : P0 = P := congrArg Prod.snd (Option.some.inj h)
          subst hq; subst hP
          exact heq
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ### The three recognisers are pairwise disjoint on the cells they accept

Needed because `dFrag`/`dSafe`/`dSem` consult them in a fixed order: if two could fire on the same
term the later arms would be unreachable and the fragment's meaning would depend on that order. -/

theorem isMz_none_of_mxRzCell (q : GExpr) (P : Circ) : isMz (mxRzCell q P) = none := rfl

theorem isMx_none_of_mxRzCell (q : GExpr) (P : Circ) : isMx (mxRzCell q P) = none := by
  show (if Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq P (Circ.X q))) = Circ.mz q
        then some q else none) = none
  refine ite_eq_right ?_
  intro h
  have h2 : Circ.cif q (Circ.seq P (Circ.X q)) = Circ.cif q (Circ.X q) := by
    have := h; injection this
  injection h2 with _ h3
  exact absurd h3 (by simp)

theorem isMxRz_none_of_mz (q : GExpr) : isMxRz (Circ.mz q) = none := rfl

theorem isMxRz_none_of_mx (q : GExpr) : isMxRz (Circ.seq (Circ.H q) (Circ.mz q)) = none := rfl

/-! ## §2. The phase sub-language

The `mx_rz` cell's fixup and the vent's `cif` body are both diagonal sub-circuits.  They get their
own tiny grammar (`dPhase`) and their own wire conditions (`pSafe`), kept separate from `dFrag` /
`dSafe` for two reasons:

* layering — the phase layer's channel theorem (§4c) is proved on its own, so `dFrag_channel_pureOf`
  may consume it in the `mx_rz` arm without circularity;
* recursion — `isMxRz` returns the fixup `P` from inside the matched subterm, which the equation
  compiler cannot see as structurally smaller, so `dSafe` could not recurse into it. -/

/-- Circuits that are pure phase: `Rz`, controlled phase, and their sequences, conditionals and
loops.  The `.ite` arm is load-bearing: the frozen `maskedPhaseFlips`
(`gidneyGadgets` in `FormalRV/Shor/Program/GidneyPrograms/GadgetLibrary.lean`) is
`forRange / forRange / ite / ctrl _ (Circ.Z _)`, and without `.ite` the vent's phase body is refused
(measured, §10). -/
def dPhase : Circ → Bool
  | .skip => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b => dPhase a && dPhase b
  | .ite _ a b => dPhase a && dPhase b
  | .forRange _ _ _ b => dPhase b
  | _ => false

/-- Wire conditions for a phase sub-circuit, at the caller's environment and offset.  Mirrors
`dSafe` on exactly the `dPhase` arms; `pSafe_dSafe` (§9) proves it implies `dSafe`. -/
def pSafe (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Prop
  | _, .skip, _, _ => 0 < dim
  | off, .Rz q _, env, aenv => off + q.eval env aenv < dim
  | off, .ctrl q (.Rz t _), env, aenv =>
      off + q.eval env aenv < dim ∧ off + t.eval env aenv < dim
        ∧ q.eval env aenv ≠ t.eval env aenv
  | off, .seq a b, env, aenv => pSafe dim off a env aenv ∧ pSafe dim off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then pSafe dim off a env aenv else pSafe dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
        pSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv
  | _, _, _, _ => False

/-! ## §3. `EGate` plumbing — the shift and the fold -/

theorem shiftEGate_seq (m : Nat) (a b : EGate) :
    shiftEGate m (EGate.seq a b) = EGate.seq (shiftEGate m a) (shiftEGate m b) := rfl

/-- `shiftEGate` commutes with the accumulate-fold the loop arms build from. -/
theorem shiftEGate_foldl (m : Nat) (E : Nat → EGate) :
    ∀ (l : List Nat) (init : EGate),
      shiftEGate m (l.foldl (fun acc k => EGate.seq acc (E k)) init)
        = l.foldl (fun acc k => EGate.seq acc (shiftEGate m (E k))) (shiftEGate m init) := by
  intro l
  induction l with
  | nil => intro init; rfl
  | cons k ks ih => intro init; exact ih (EGate.seq init (E k))

/-- A fold that ignores its index leaves the accumulator alone. -/
theorem foldl_const_id : ∀ (l : List Nat) (f : Nat → Bool),
    l.foldl (fun (g : Nat → Bool) (_ : Nat) => g) f = f := by
  intro l
  induction l with
  | nil => intro f; rfl
  | cons _ ks ih => intro f; exact ih f

/-- `shiftGate` composes additively. -/
theorem shiftGate_comp (m m' : Nat) : ∀ g : Gate,
    shiftGate m (shiftGate m' g) = shiftGate (m' + m) g := by
  intro g
  induction g with
  | I => rfl
  | X _ => simp only [shiftGate, Gate.X.injEq]; omega
  | CX _ _ => simp only [shiftGate, Gate.CX.injEq]; omega
  | CCX _ _ _ => simp only [shiftGate, Gate.CCX.injEq]; omega
  | seq _ _ ih1 ih2 => simp only [shiftGate, ih1, ih2]

/-- …hence so does `shiftEGate`, which is what threads an `embed`'s offset. -/
theorem shiftEGate_comp (m m' : Nat) : ∀ e : EGate,
    shiftEGate m (shiftEGate m' e) = shiftEGate (m' + m) e := by
  intro e
  induction e with
  | base g => show EGate.base _ = EGate.base _; rw [shiftGate_comp]
  | mz q => show EGate.mz _ = EGate.mz _; rw [EGate.mz.injEq]; omega
  | seq _ _ ih1 ih2 => show EGate.seq _ _ = EGate.seq _ _; rw [ih1, ih2]

/-- The bounded loop-lowering rung, list-general.
`CircBaseComBridge.toBaseCom_forRange_foldl` asks for the body's lowering at every `k`; a caller
that only knows its layout inside the loop cannot supply that.  Asking for it anyway is the vacuity
trap — this is the rung to use.  Stated over an arbitrary index list so that both `forRange` (over
`List.range n`) and `forRangeDown` (over `(List.range n).reverse`) instantiate it. -/
theorem toBaseCom_foldl_mem (dim : Nat) (aenv : ArrEnv) (off : Nat) (b : Circ)
    (envOf : Nat → VarEnv) (cell : Nat → BaseCom dim) :
    ∀ (ks : List Nat),
      (∀ k, k ∈ ks → b.toBaseCom aenv dim (envOf k) off = some (cell k)) →
      ∀ (c0 : BaseCom dim),
        ks.foldl (fun acc k =>
          match acc, b.toBaseCom aenv dim (envOf k) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some c0)
          = some (ks.foldl (fun a k => Com.useq a (cell k)) c0) := by
  intro ks
  induction ks with
  | nil => intro _ c0; rfl
  | cons k ks ih =>
      intro hks c0
      simp only [List.foldl_cons, hks k (List.mem_cons_self ..)]
      exact ih (fun j hj => hks j (List.mem_cons_of_mem k hj)) _

/-- The `forRange` instance. -/
theorem toBaseCom_forRange_foldl_mem (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat -> BaseCom dim)
    (hbody : forall k, k < hi.eval env aenv - lo.eval env aenv ->
      b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => Com.useq a (cell k)) Com.cskip) := by
  show (List.range _).foldl _ (some Com.cskip) = _
  exact toBaseCom_foldl_mem dim aenv off b (fun k => (v, lo.eval env aenv + k) :: env) cell _
    (fun k hk => hbody k (List.mem_range.mp hk)) _

/-- The `forRangeDown` instance.  The fold runs over `(List.range hi).reverse`, whose membership
is still `k < hi` — so the per-cell obligation stays bounded. -/
theorem toBaseCom_forRangeDown_foldl_mem (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ) (cell : Nat -> BaseCom dim)
    (hbody : forall k, k < hi.eval env aenv ->
      b.toBaseCom aenv dim ((v, k) :: env) off = some (cell k)) :
    (Circ.forRangeDown v hi b).toBaseCom aenv dim env off
      = some (((List.range (hi.eval env aenv)).reverse).foldl
          (fun a k => Com.useq a (cell k)) Com.cskip) := by
  show ((List.range _).reverse).foldl _ (some Com.cskip) = _
  refine toBaseCom_foldl_mem dim aenv off b (fun k => (v, k) :: env) cell _ (fun k hk => ?_) _
  exact hbody k (List.mem_range.mp (List.mem_reverse.mp hk))

/-! ## §4. The leaf rule

Every reversible leaf goes through `CircTwoRailBridge.straightLine_c_eval_pureOf`, which is already
offset- and `aenv`-general.  The only new content is that `gateShift` and `shiftGate` agree
(`CircGateBridge.gateShift_eq_shiftGate`), so the `Gate` side and the `EGate` side name the same
shifted gate. -/

theorem leaf_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hsl : straightLine c = true) (env : VarEnv) (off : Nat) (g : Gate)
    (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env off = some C) (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (EGate.applyNat (shiftEGate off (EGate.base g)) f) := by
  show c_eval C (pureOf dim f) = pureOf dim (Gate.applyNat (shiftGate off g) f)
  rw [← gateShift_eq_shiftGate off g]
  exact straightLine_c_eval_pureOf dim hd aenv c hsl env off g hg hwt C hC f

/-! ## §4b. A diagonal gate is invisible on the `pureOf` column

`CircTwoRailBridge.c_eval_embedU_pureOf` needs the unitary to map a basis vector to a basis vector
on the nose.  A phase gate does not: it scales.  But the channel conjugates, so a unit-modulus
scalar cancels — which is the whole reason `dSem` may erase `Rz` here. -/

/-- The phase-tolerant conjugation rule. -/
theorem c_eval_embedU_pureOf_phase (dim : Nat) (u : BaseUCom dim) (f f' : Nat -> Bool) (z : ℂ)
    (hz : z * star z = 1)
    (hu : uc_eval u * f_to_vec dim f = z • f_to_vec dim f') :
    c_eval (Com.embedU u) (pureOf dim f) = pureOf dim f' := by
  show uc_eval u * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * (uc_eval u)ᴴ = _
  have h1 : uc_eval u * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * (uc_eval u)ᴴ
      = (uc_eval u * f_to_vec dim f) * (uc_eval u * f_to_vec dim f)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]
  rw [h1, hu, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz,
    one_smul, pureOf]

/-- `Circ.Rz`'s density channel is the identity on basis states — so the `EGate` rail's
erasure of it is sound here.  This is a statement about the diagonal of the channel only; a phase
that is invisible on `pureOf` is emphatically not invisible to interference. -/
theorem rz_channel_pureOf (dim : Nat) (j : Nat) (hj : j < dim) (lam : ℝ) (f : Nat -> Bool) :
    c_eval (Com.embedU (BaseUCom.Rz lam j : BaseUCom dim)) (pureOf dim f) = pureOf dim f := by
  refine c_eval_embedU_pureOf_phase dim _ f f
    (if f j then Complex.exp ((lam : ℂ) * Complex.I) else 1) ?_
    (f_to_vec_Rz_uc_eval dim j hj lam f)
  by_cases h : f j
  · rw [ite_eq_left h]
    show Complex.exp ((lam : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Complex.I))
      = 1
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  · rw [ite_eq_right h]; simp

/-- …and so is a controlled phase.  `Circ.ctrl q (.Rz t k)` — the language's `CZ`/`cphase` —
lowers to `BaseUCom.controlled_Rz`, which `QPE.controlled_Rz_acts_on_basis_correct` shows scales a
basis vector by a unit-modulus phase.  Same conjugation argument as §4b.

⇒ Every `ctrl` in the frozen G25 tree is a controlled phase (measured: no general `ctrl` occurs), so
this one arm removes `ctrl` as a blocker entirely. -/
theorem cphase_channel_pureOf (dim : Nat) (cq ct : Nat) (hq : cq < dim) (ht : ct < dim)
    (hqt : cq ≠ ct) (lam : ℝ) (f : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz cq ct lam : BaseUCom dim))
        (pureOf dim f) = pureOf dim f := by
  refine c_eval_embedU_pureOf_phase dim _ f f
    (if f cq ∧ f ct then Complex.exp ((lam : ℂ) * Complex.I) else 1) ?_
    (FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim cq ct hq ht hqt lam f)
  by_cases h : f cq ∧ f ct
  · rw [ite_eq_left h]
    show Complex.exp ((lam : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Complex.I))
      = 1
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  · rw [ite_eq_right h]; simp

/-! ## §4c. The phase layer's channel — proved on its own

A circuit built only from `Rz` and controlled phases is diagonal, so its density channel fixes every
`|f⟩⟨f|`.  §4c is that statement for a whole sub-circuit rather than one gate.

It is proved by a direct induction on `dPhase`'s six arms, deliberately not as a corollary of
§8's `dFrag_channel_pureOf`.  That is the layering: §8's `mx_rz` arm consumes this theorem, so
routing this one through §8 would be circular.  Six arms is also less work than the corollary. -/

/-- **A phase sub-circuit's density channel fixes every basis state.**

On the diagonal only.  This is precisely the content that makes `mx_rz`'s phase fixup inert for a
`pureOf → pureOf` claim, and precisely the content that would be wrong to quote for interference.

No `0 < dim` hypothesis, deliberately: `pSafe` carries a bound at every leaf (`.skip` asks for
`0 < dim` itself), so dimension-positivity is already implied wherever the statement is inhabited.
Carrying it as well would read as a real requirement and is not one. -/
theorem pSafe_channel_id (dim : Nat) :
    ∀ c : Circ, dPhase c = true →
      ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat), pSafe dim off c env aenv →
        ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
          ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f) = pureOf dim f := by
  intro c
  induction c with
  | skip => intro _ aenv env off _; exact ⟨Com.cskip, rfl, fun _ => rfl⟩
  | Rz q k =>
      intro _ aenv env off hs
      exact ⟨_, rfl, fun f => rz_channel_pureOf dim _ hs _ f⟩
  | ctrl q bb ihb =>
      intro hp aenv env off hs
      cases bb
      case Rz t k =>
          obtain ⟨h1, h2, h3⟩ := hs
          exact ⟨_, rfl, fun f => cphase_channel_pureOf dim _ _ h1 h2 (by omega) _ f⟩
      all_goals exact absurd hp (by simp [dPhase])
  | seq a b iha ihb =>
      intro hp aenv env off hs
      have hp' := Bool.and_eq_true .. |>.mp hp
      obtain ⟨hsa, hsb⟩ : pSafe dim off a env aenv ∧ pSafe dim off b env aenv := hs
      obtain ⟨A, hA, hAv⟩ := iha hp'.1 aenv env off hsa
      obtain ⟨B, hB, hBv⟩ := ihb hp'.2 aenv env off hsb
      refine ⟨Com.useq A B, ?_, fun f => ?_⟩
      · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
          | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [hA, hB]
      · show c_eval B (c_eval A (pureOf dim f)) = _
        rw [hAv f, hBv f]
  | ite p x y ihx ihy =>
      intro hp aenv env off hs
      have hp' := Bool.and_eq_true .. |>.mp hp
      have hs' : (if p.eval env aenv then pSafe dim off x env aenv
                  else pSafe dim off y env aenv) := hs
      by_cases hpe : p.eval env aenv = true
      · rw [ite_eq_left hpe] at hs'
        obtain ⟨C, hC, hv⟩ := ihx hp'.1 aenv env off hs'
        refine ⟨C, ?_, hv⟩
        show (if p.eval env aenv then x.toBaseCom aenv dim env off
              else y.toBaseCom aenv dim env off) = _
        rw [ite_eq_left hpe]; exact hC
      · simp only [Bool.not_eq_true] at hpe
        rw [hpe] at hs'
        simp only [Bool.false_eq_true, ite_false] at hs'
        obtain ⟨C, hC, hv⟩ := ihy hp'.2 aenv env off hs'
        refine ⟨C, ?_, hv⟩
        show (if p.eval env aenv then x.toBaseCom aenv dim env off
              else y.toBaseCom aenv dim env off) = _
        rw [hpe]; simpa using hC
  | forRange v lo hi b ih =>
      intro hp aenv env off hs
      obtain ⟨_, hcell⟩ := hs
      classical
      have hex : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
            = some ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip)
            ∧ ∀ g, c_eval ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD
                  Com.cskip) (pureOf dim g) = pureOf dim g := by
        intro k hk
        obtain ⟨C, hC, hv⟩ := ih hp aenv ((v, lo.eval env aenv + k) :: env) off (hcell k hk)
        rw [hC]; exact ⟨rfl, hv⟩
      refine ⟨(List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => Com.useq a
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip))
        Com.cskip, ?_, fun f => ?_⟩
      · exact toBaseCom_forRange_foldl_mem dim aenv env off v lo hi b _ (fun k hk => (hex k hk).1)
      · rw [foldl_useq_pureOf_mem dim _ (fun g (_ : Nat) => g)
            (List.range (hi.eval env aenv - lo.eval env aenv))
            (fun k hk g => (hex k (List.mem_range.mp hk)).2 g) Com.cskip f f rfl]
        rw [foldl_const_id]
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro hp; exact absurd hp (by simp [dPhase])

/-- …and a phase sub-circuit does fix any scalar multiple of a basis state, which is what the
on-branch of an X-basis measurement is.  This is the hypothesis `meas_body_swap` consumes. -/
theorem dPhase_fixes_smul_pureOf (dim : Nat) (P : Circ) (hP : dPhase P = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : pSafe dim off P env aenv)
    (Pc : BaseCom dim) (hPc : P.toBaseCom aenv dim env off = some Pc)
    (z : ℂ) (g : Nat → Bool) :
    c_eval Pc (z • pureOf dim g) = z • pureOf dim g := by
  obtain ⟨Pc', hPc', hid⟩ := pSafe_channel_id dim P hP aenv env off hs
  have hEq : Pc' = Pc := by rw [hPc'] at hPc; exact Option.some.inj hPc
  rw [← hEq, c_eval_smul, hid g]

/-! ## §5. The `mz` cell on the two rails, and the `cif` rung

`update` (QuantumLib) and `Function.update` (`EGate.applyNat`) are the same map
(`update_eq_Function_update`) — the one place the release cell's two descriptions meet. -/

/-- **A conditional whose body fixes every basis state is the identity on the diagonal.**

The rung the vent needs.  `Circ.cif c b` lowers to `Com.meas (off+c) b' Com.cskip`
(`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`), i.e. it branches on the quantum
wire.  When the body is a phase network both branches are the identity, so the two rails agree —
whichever way the branch falls, and therefore without any claim about what the wire holds.

Since §7c this is no longer the only `cif` the fragment admits: `dSem` has a genuine conditional
arm, so a body that moves amplitude is admitted too, via `cif_channel_pureOf`.  This lemma remains
the cheap route for the phase-bodied case (`ventPhaseup`) and is kept for that.

What this does not say.  The vent (`ventPhaseup`) exists to apply a phase correction conditioned
on a measurement outcome.  This theorem says that correction moves no probability mass, which is why
the diagonal cannot distinguish the vent from a no-op.  It is emphatically not a proof that the vent
is correct; that is a coherence claim and this column cannot see it.

Assembled from the existing `CircMeasuredRailBridge.c_eval_meas_pureOf` — no projector algebra. -/
theorem cifPhase_channel_pureOf (dim j : Nat) (hj : j < dim) (A : BaseCom dim)
    (hA : ∀ f, c_eval A (pureOf dim f) = pureOf dim f) (f : Nat → Bool) :
    c_eval (Com.meas j A Com.cskip) (pureOf dim f) = pureOf dim f := by
  rw [c_eval_meas_pureOf dim j hj A Com.cskip f]
  by_cases h : f j
  · rw [ite_eq_left h, hA]
  · simp only [Bool.not_eq_true] at h; rw [h]; rfl

/-! ## §6. The `mx_rz` cell

`CircMeasuredRailBridge.mxCell_channel_pureOf` proves the X-basis release `H q ; mz q` clears its
wire, by an explicit projector argument.  The frozen `powerProductRelease` release is the paper's
`mx_rz`, which differs in one place: its classical-feedback body is `⟨phase network⟩ ; X q` rather
than `X q`.

§6 says that difference is invisible on the diagonal: if the conditional's extra prefix fixes the
on-branch state, the whole conditional has the same channel.  So the `mx_rz` cell's channel reduces
to `mxCell`'s without redoing the projector algebra — the prefix is discharged by §4c and
`c_eval_smul` (`FormalRV/Core/DensitySem.lean`), because the on-branch state is a scalar multiple of
a basis state. -/

/-- **A conditional's body may be prefixed by anything that fixes the on-branch state.** -/
theorem meas_body_swap (dim j : Nat) (A B : BaseCom dim) (rho : DensityMat dim)
    (hA : c_eval A (FormalRV.Framework.BaseUCom.proj j dim true * rho *
    (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ)
            = FormalRV.Framework.BaseUCom.proj j dim true * rho *
            (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ) :
    c_eval (Com.meas j (Com.useq A B) Com.cskip) rho
      = c_eval (Com.meas j B Com.cskip) rho := by
  show c_eval (Com.useq A B)
    (FormalRV.Framework.BaseUCom.proj j dim true * rho *
    (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ)
      + c_eval Com.cskip (FormalRV.Framework.BaseUCom.proj j dim false * rho *
      (FormalRV.Framework.BaseUCom.proj j dim false)ᴴ)
    = c_eval B (FormalRV.Framework.BaseUCom.proj j dim true * rho *
      (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ)
      + c_eval Com.cskip (FormalRV.Framework.BaseUCom.proj j dim false * rho *
      (FormalRV.Framework.BaseUCom.proj j dim false)ᴴ)
  show c_eval B (c_eval A (FormalRV.Framework.BaseUCom.proj j dim true * rho *
    (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ))
      + c_eval Com.cskip (FormalRV.Framework.BaseUCom.proj j dim false * rho *
      (FormalRV.Framework.BaseUCom.proj j dim false)ᴴ) = _
  rw [hA]

/-! ### §6b. The on-branch state of an X-basis measurement

The last computation the `mx_rz` cell needs.  After `H` and the bare measurement, projecting onto
outcome 1 leaves a scalar multiple of a basis state — `½ · |f[j:=1]⟩⟨f[j:=1]|`.  That is exactly the
shape `dPhase_fixes_smul_pureOf` consumes, so §6's swap applies and the phase prefix drops out.

Stages 1–2 mirror `CircMeasuredRailBridge.mxCell_channel_pureOf`; only the final projection is
new. -/

theorem mxOnBranch (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    FormalRV.Framework.BaseUCom.proj j dim true
        * (c_eval (Com.meas j Com.cskip Com.cskip)
            (c_eval (Com.embedU (BaseUCom.H j : BaseUCom dim)) (pureOf dim f)))
        * (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ
      = ((1 : ℂ) / 2) • pureOf dim (update f j true) := by
  set v0 := f_to_vec dim (update f j false) with hv0
  set v1 := f_to_vec dim (update f j true) with hv1
  set a : ℂ := (Real.sqrt 2 / 2 : ℂ) with ha
  set b : ℂ := (if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ) with hb
  have hp0v0 : FormalRV.Framework.BaseUCom.proj j dim false * v0 = v0 :=
    f_to_vec_proj_eq dim j hj false _ (update_eq f j false)
  have hp0v1 : FormalRV.Framework.BaseUCom.proj j dim false * v1 = 0 :=
    f_to_vec_proj_neq dim j hj false _ (by rw [update_eq]; simp)
  have hp1v0 : FormalRV.Framework.BaseUCom.proj j dim true * v0 = 0 :=
    f_to_vec_proj_neq dim j hj true _ (by rw [update_eq]; simp)
  have hp1v1 : FormalRV.Framework.BaseUCom.proj j dim true * v1 = v1 :=
    f_to_vec_proj_eq dim j hj true _ (update_eq f j true)
  have hHv : uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f = a • v0 + b • v1 :=
    f_to_vec_H_uc_eval dim j hj f
  have hneg : ∀ z : ℂ, z * star z = 1 / 2 → ((-1 : ℂ) * z) * star ((-1 : ℂ) * z) = 1 / 2 := by
    intro z hz
    rw [star_mul', star_neg, star_one]
    calc ((-1 : ℂ) * z) * ((-1 : ℂ) * star z)
        = (z * star z) * ((-1 : ℂ) * (-1 : ℂ)) := by ring
      _ = 1 / 2 := by rw [hz]; ring
  have hbb : b * star b = 1 / 2 := by
    rw [hb]
    by_cases h : f j
    · rw [ite_eq_left h]
      exact hneg _ FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
    · simp only [Bool.not_eq_true] at h
      rw [h]
      simp only [Bool.false_eq_true, ite_false, one_mul]
      exact FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  rw [show c_eval (Com.embedU (BaseUCom.H j : BaseUCom dim)) (pureOf dim f)
        = (a • v0 + b • v1) * (a • v0 + b • v1)ᴴ by
      show uc_eval (BaseUCom.H j : BaseUCom dim) * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
          * (uc_eval (BaseUCom.H j : BaseUCom dim))ᴴ = _
      rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, hHv]]
  rw [show c_eval (Com.meas j Com.cskip Com.cskip)
        ((a • v0 + b • v1) * (a • v0 + b • v1)ᴴ)
        = (a • v0) * (a • v0)ᴴ + (b • v1) * (b • v1)ᴴ by
      show FormalRV.Framework.BaseUCom.proj j dim true * _
            * (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ
          + FormalRV.Framework.BaseUCom.proj j dim false * _
            * (FormalRV.Framework.BaseUCom.proj j dim false)ᴴ = _
      rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
        FormalRV.Shor.MeasuredANDUncompute.conj_outer_product]
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_smul, hp1v0, hp1v1, hp0v0, hp0v1]
      simp only [smul_zero, zero_add, add_zero]
      rw [add_comm]]
  rw [Matrix.mul_add, Matrix.add_mul,
    FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
    FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
    Matrix.mul_smul, Matrix.mul_smul, hp1v0, hp1v1]
  simp only [smul_zero, Matrix.mul_zero, Matrix.conjTranspose_zero, zero_add]
  rw [FormalRV.Shor.MeasuredANDUncompute.smul_outer_product, hbb]
  rfl

/-! ### §6c. The `mx_rz` cell's channel

`lookupPP` and `ventPhaseup` release with the paper's `mx_rz`, whose frozen shape is `mxRzCell`.
§6c proves its channel clears the wire, at `off = 0`.

`Circ.measure q c` lowers to `Com.meas (off + q) (embedU (X c)) cskip`: the outcome is written to
record slot `c`, and the record index is not shifted by `off` (`GateLangLower.lean`, matching
`Circ.runAt`'s `rd s.c`).  For `mxRzCell q P = H q ⨾ measure q q ⨾ cif q (P ⨾ X q)` that has
three consequences.

1. **At `off = 0` the reset is the first node.**  `measure q q` writes its own wire, i.e. it is
   `CircMeasuredRailBridge.resetCell`, so `H q ⨾ measure q q` already lands on
   `pureOf (update f j false)` (`resetCell_after_H_pureOf`) and the trailing `cif q …` reads a wire
   that reset drove to `0` and skips.  ⇒ the phase prefix is discharged by the guard being off;
   `meas_body_swap`, `mxOnBranch` and `dPhase_fixes_smul_pureOf` (§4c/§6/§6b) are not on this path.

2. **At `off ≠ 0` no `pureOf → pureOf` statement holds.**  `H` puts wire `off + q` in an equal
   superposition; `measure q q` then records the outcome on the different wire `q`, and the `cif`
   resets `off + q` from it.  Both branches end with `off + q = 0` but with wire `q` holding
   different bits, so the output is the mixture `½·|…q=0…⟩⟨…| + ½·|…q=1…⟩⟨…|`.  (Contrast the
   Z-basis release: there the outcome is deterministic on a basis state, so
   `CircMeasuredRailBridge.mz_channel_general` gives an exact pure image at every offset.)  §8's
   `dSafe` records the restriction as a wire condition.

3. **The fixup does not run on the `toBaseCom` rail.**  Because the record slot of `measure q q` is
   the qubit, the reset in the first node clears the record, so on the `toBaseCom` rail the cell's
   phase fixup `P` never runs.  `Circ.runAt` keeps its record in a separate classical store and does
   run it.  This theorem cannot see the divergence, because `P` is a `dPhase` circuit and fixes
   every basis state on the diagonal either way (§4c); it is a real rail divergence of the aliased
   cell, and the ∀-record form is `Circ.mzInto q rec`.  ⇒ Do not quote this theorem as evidence that
   the fixup fires. -/

theorem mxRzCell_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q : GExpr) (P : Circ) (hP : dPhase P = true)
    (hq : q.eval env aenv < dim) (hPs : pSafe dim 0 P env aenv) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (mxRzCell q P).toBaseCom aenv dim env 0 = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim (update f (q.eval env aenv) false) := by
  obtain ⟨Pc, hPc, _⟩ := pSafe_channel_id dim P hP aenv env 0 hPs
  have hlow : (mxRzCell q P).toBaseCom aenv dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.H (0 + q.eval env aenv)))
          (Com.useq (Com.meas (0 + q.eval env aenv)
              (Com.embedU (BaseUCom.X (q.eval env aenv))) Com.cskip)
            (Com.meas (q.eval env aenv)
              (Com.useq Pc (Com.embedU (BaseUCom.X (0 + q.eval env aenv)))) Com.cskip))) := by
    simp only [mxRzCell, Circ.toBaseCom, hPc]
  rw [Nat.zero_add] at hlow
  refine ⟨_, hlow, ?_⟩
  show c_eval (Com.meas (q.eval env aenv)
      (Com.useq Pc (Com.embedU (BaseUCom.X (q.eval env aenv)))) Com.cskip)
      (c_eval (resetCell dim (q.eval env aenv))
        (c_eval (Com.embedU (BaseUCom.H (q.eval env aenv) : BaseUCom dim)) (pureOf dim f))) = _
  rw [resetCell_after_H_pureOf dim (q.eval env aenv) hq f,
    c_eval_meas_pureOf dim (q.eval env aenv) hq _ Com.cskip (update f (q.eval env aenv) false),
    ite_eq_right (by rw [update_eq]; simp)]
  rfl

end FormalRV.Shor.ProgramAdapters.CircMzFragment

#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMz_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMz_eq_some
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMx_mx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMx_eq_some
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMxRz_mxRzCell
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMxRz_eq_some
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMz_none_of_mxRzCell
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMx_none_of_mxRzCell
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMxRz_none_of_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMxRz_none_of_mx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.shiftEGate_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.foldl_const_id
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.shiftGate_comp
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.shiftEGate_comp
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.toBaseCom_foldl_mem
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.toBaseCom_forRange_foldl_mem
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.toBaseCom_forRangeDown_foldl_mem
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.leaf_channel
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.c_eval_embedU_pureOf_phase
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.rz_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.cphase_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.pSafe_channel_id
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_fixes_smul_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.cifPhase_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.meas_body_swap
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.mxOnBranch
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.mxRzCell_channel_pureOf
