import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.QPE.ControlledGates
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ THE MEASURED FRAGMENT'S DENSITY CHANNEL — the general rule

`CircTwoRailBridge` §6 carries any *reversible* forward gadget's value to its density channel.  The
G25 step gadgets are not reversible: `gidneyModAddSub`, `gidneyModAddBack`, `conditionalAddPNC`,
`addConstMeasured` and `mzDescending` all contain measurement-based uncomputation, so `slFwd` refuses
them and `Circ.applyNat` is USELESS on them — it sends `.measure` and `.cif` to the IDENTITY
(`GateLang.lean:245-246`), erasing exactly the reset that makes the gadget work.

★ The right target semantics is `EGate`: the `mz` peephole becomes `EGate.mz`, whose `applyNat` is a
genuine `Function.update … false`.  This module proves that on the fragment below, the density
channel of a basis state IS that semantics, offset threaded.

## ⚠ THE CARRIER IS `dSem`, NOT `CircEGateBridge.toEGate` — AND NOT AN `EGate` AT ALL

`toEGate`'s peephole `mzPeep?` fires only when the `cif` body is literally `X q`.  The frozen
`powerProductRelease` (`GidneyPrograms.lean:444-449`) — hence `lookupPP`, hence `gLoop3Step` — uses
the paper's `mx_rz` cell, whose body is `CZ … ⨾ X q`.  On that cell `toEGate` returns the IDENTITY
while the channel CLEARS the wire, so `toEGate` is not a sound target here.

★★ AND `EGate` ITSELF IS NOT ENOUGH.  `EGate = base | mz | seq` has no conditional constructor, but
`gLoop4Step` (`:984`) and `gUnloop3Step` (`:1035`) each carry a `Circ.cif` whose body MOVES
AMPLITUDE.  No fixed `E : EGate` satisfies `EGate.applyNat E f = if f j then … else f` for every
`f`.  §7c therefore takes the carrier to be a FUNCTION, `dSem`, which is all `EGate.applyNat` ever
was — with one honest conditional arm.  ⚠ The density rail was never the obstruction:
`CircMeasuredRailBridge.cif_channel_pureOf` already handles a universally quantified body.

## Why this is not the refuted statement

`mzChan_ne_egate_toCom_mz` shows the two rails' TERMS differ — `toBaseCom` emits an extra leading
bare measurement, so `Com.useq (Com.meas …) (Com.meas …)` is not `Com.meas …`.  That refutation is
about term equality.  It does not touch this theorem, which compares the two rails' ACTION on the
`pureOf` column, where both collapse to the same reset.  ⇒ No `c_equiv`, no `EGate.toCom`.

## The guard, and why each refusal is forced

`dFrag` refuses, and every refusal is attributable:

* `.H` alone — `dSem` sends it to the identity while `toBaseCom` emits a real Hadamard.  `H` is
  admitted ONLY as the head of a recognised X-basis cell (`isMx`, `isMxRz`).
* ★★ `.Rz` is ACCEPTED, and no `rzFree` guard is needed.  `dSem` erases `Rz` to the identity
  while `toBaseCom` emits a real rotation, which looks like a mismatch — but `Rz` is DIAGONAL, so
  `f_to_vec_Rz_uc_eval` (`Core/PadAction/PadActionGateEntry/PhaseGateEntries.lean:121`) scales the
  basis vector by a UNIT-MODULUS phase, and conjugation on `|f⟩⟨f|` cancels it.  ⇒ on the `pureOf`
  column the erasure is SOUND.  (It would NOT be sound on a coherence claim.)
* `.ctrl` other than a controlled phase, `.call`, `.inv`, `.prim` — no basis-state reading.
* a bare `.measure`, and ⚠ a peephole `mzPeepOf q c` with `c ≠ q`.  The second is the subtler one:
  `mzPeep?` maps ANY `mzPeepOf q c` to `EGate.mz q`, which is sound on the DENOTE rail (where `cif`
  reads classical slot `c`) but NOT on the density rail (where `Circ.cif` branches on the QUANTUM
  wire `c`).  `isMz` therefore recognises only the shipped `Circ.mz q`, in which the measured wire
  and the conditioning wire coincide.
* ⚠ a `.cif` whose BODY leaves the fragment.  ⚠⚠ CORRECTED: the `.cif` arm is
  `dFrag (.cif _ b) = dFrag b`, so a conditional whose body MOVES AMPLITUDE is ACCEPTED — that is
  what §7c's carrier change bought, and `dFrag_accepts_cif` (§10) proves it.  What is refused is a
  cif whose body is out of the fragment (`dFrag_refuses_cif_with_bad_body`), and §10's
  `dSafe_cif_bounds_the_guard_wire` pins that the guard WIRE still carries an obligation.
  ⚠ An earlier version of this list claimed the compute-bodied cif was refused and cited a control
  `dFrag_refuses_compute_cif` that no longer exists.  Both were stale.

⇒ So the density guard is strictly stronger than `mzFragment` in TWO independent ways (the
crossed peephole and the bare `H`), and strictly WIDER in one (the conditional).

## ⚠ SCOPE — diagonal only

Every theorem here is `pureOf → pureOf`: it pins the channel's computational-basis diagonal.  That
is enough for the measurement/reset bookkeeping the G25 release column needs.  It does NOT carry
coherence, and no theorem here may be quoted for interference.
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
open FormalRV.BQAlgo
open FormalRV.Arithmetic (shiftGate)
open scoped Matrix

set_option autoImplicit false

/-! ## §1. THE RECOGNISERS — the three shipped release cells, and nothing else -/

/-- Recognise exactly `Circ.mz q = .seq (.measure q q) (.cif q (.X q))`.  ⚠ Deliberately NARROWER
than `CircEGateBridge.mzPeep?`, which accepts `mzPeepOf q c` for any classical slot `c`; see the
module header for why that is unsound on the density rail. -/
def isMz : Circ → Option GExpr
  | .seq (.measure q c) b => if Circ.seq (Circ.measure q c) b = Circ.mz q then some q else none
  | _ => none

theorem isMz_mz (q : GExpr) : isMz (Circ.mz q) = some q := by
  show (if Circ.seq (Circ.measure q q) (Circ.cif q (Circ.X q)) = Circ.mz q then some q else none)
      = some q
  have h : Circ.seq (Circ.measure q q) (Circ.cif q (Circ.X q)) = Circ.mz q := rfl
  rw [h, if_pos rfl]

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

/-- Recognise the X-BASIS release cell `H q ; mz q` (`Release.mxCell`).  `Circ.denote` sends this to
the IDENTITY, so it is exactly the construct the value rail cannot see. -/
def isMx : Circ -> Option GExpr
  | .seq (.H q) b => if b = Circ.mz q then some q else none
  | _ => none

theorem isMx_mx (q : GExpr) : isMx (Circ.seq (Circ.H q) (Circ.mz q)) = some q := by
  show (if Circ.mz q = Circ.mz q then some q else none) = some q
  rw [if_pos rfl]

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

/-- ★★★★★ THE PAPER'S `mx_rz` CELL, as a `Circ`.

Transcribed from the frozen `powerProductRelease` (`GidneyPrograms.lean:444-449`):

    H q ⨾ measure q q ⨾ cif q ( CZ (pp+S) (addr+i) ⨾ X q )

i.e. an X-basis measure-and-clear whose classical fixup carries a DIAGONAL PHASE CORRECTION `P` in
front of the reset `X`.  `⨾` is `infixr` (`GateLang.lean:195`), so the association is exactly the
right-nesting below.  This is the cell `mzPeep?` cannot see. -/
def mxRzCell (q : GExpr) (P : Circ) : Circ :=
  Circ.seq (Circ.H q) (Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq P (Circ.X q))))

/-- Recognise the `mx_rz` cell, returning the released wire AND its phase fixup.  ⚠ Every one of the
four index positions is checked against `q`: a cell that measured one wire and conditioned on
another would be a different circuit on this rail (§10 `isMxRz_refuses_crossed_cell`). -/
def isMxRz : Circ → Option (GExpr × Circ)
  | .seq (.H q) (.seq (.measure q1 c1) (.cif c2 (.seq P (.X q2)))) =>
      if Circ.seq (Circ.H q) (Circ.seq (Circ.measure q1 c1) (Circ.cif c2 (Circ.seq P (Circ.X q2))))
          = mxRzCell q P then some (q, P) else none
  | _ => none

theorem isMxRz_mxRzCell (q : GExpr) (P : Circ) : isMxRz (mxRzCell q P) = some (q, P) := by
  show (if mxRzCell q P = mxRzCell q P then some (q, P) else none) = some (q, P)
  rw [if_pos rfl]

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

/-! ### The three recognisers are pairwise DISJOINT on the cells they accept

Needed because `dFrag`/`dSafe`/`dSem` consult them in a fixed order: if two could fire on the same
term the later arms would be unreachable and the fragment's meaning would depend on that order. -/

theorem isMz_none_of_mxRzCell (q : GExpr) (P : Circ) : isMz (mxRzCell q P) = none := rfl

theorem isMx_none_of_mxRzCell (q : GExpr) (P : Circ) : isMx (mxRzCell q P) = none := by
  show (if Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq P (Circ.X q))) = Circ.mz q
        then some q else none) = none
  refine if_neg ?_
  intro h
  have h2 : Circ.cif q (Circ.seq P (Circ.X q)) = Circ.cif q (Circ.X q) := by
    have := h; injection this
  injection h2 with _ h3
  exact absurd h3 (by simp)

theorem isMxRz_none_of_mz (q : GExpr) : isMxRz (Circ.mz q) = none := rfl

theorem isMxRz_none_of_mx (q : GExpr) : isMxRz (Circ.seq (Circ.H q) (Circ.mz q)) = none := rfl

/-! ## §2. THE PHASE SUB-LANGUAGE

The `mx_rz` cell's fixup and the vent's `cif` body are both DIAGONAL sub-circuits.  They get their
own tiny grammar (`dPhase`) and their own wire conditions (`pSafe`), kept SEPARATE from `dFrag` /
`dSafe` for two reasons:

* layering — the phase layer's channel theorem (§4c) is proved on its own, so `dFrag_channel_pureOf`
  may consume it in the `mx_rz` arm without circularity;
* recursion — `isMxRz` returns the fixup `P` from inside the matched subterm, which the equation
  compiler cannot see as structurally smaller, so `dSafe` could not recurse into it. -/

/-- Circuits that are pure phase: `Rz`, controlled phase, and their sequences, conditionals and
loops.  ⚠ The `.ite` arm is load-bearing: the frozen `maskedPhaseFlips`
(`GidneyPrograms.lean:456-462`) is `forRange / forRange / ite / ctrl _ (Circ.Z _)`, and without
`.ite` the vent's phase body is refused (measured, §10). -/
def dPhase : Circ → Bool
  | .skip => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b => dPhase a && dPhase b
  | .ite _ a b => dPhase a && dPhase b
  | .forRange _ _ _ b => dPhase b
  | _ => false

/-- Wire conditions for a phase sub-circuit, at the caller's environment AND offset.  Mirrors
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

/-! ## §3. `EGate` PLUMBING — the shift and the fold -/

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

/-- …and the fold's action is the fold of the actions. -/
theorem egate_applyNat_foldl (E : Nat → EGate) :
    ∀ (l : List Nat) (init : EGate) (f : Nat → Bool),
      EGate.applyNat (l.foldl (fun acc k => EGate.seq acc (E k)) init) f
        = l.foldl (fun g k => EGate.applyNat (E k) g) (EGate.applyNat init f) := by
  intro l
  induction l with
  | nil => intro init f; rfl
  | cons k ks ih =>
      intro init f
      have := ih (EGate.seq init (E k)) f
      simpa [EGate.applyNat] using this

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

/-- ★★★ THE BOUNDED LOOP-LOWERING RUNG, list-general.
`CircBaseComBridge.toBaseCom_forRange_foldl` asks for the body's lowering at EVERY `k`; a caller that
only knows its layout inside the loop cannot supply that.  ⚠ Asking for it anyway is the vacuity
trap — this is the rung to use.  Stated over an arbitrary index list so that BOTH `forRange` (over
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

/-- ★★ The `forRangeDown` instance.  The fold runs over `(List.range hi).reverse`, whose membership
is still `k < hi` — so the per-cell obligation stays BOUNDED. -/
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

/-! ## §4. THE LEAF RULE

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

/-! ## §4b. ★★★★★ A DIAGONAL GATE IS INVISIBLE ON THE `pureOf` COLUMN

`CircTwoRailBridge.c_eval_embedU_pureOf` needs the unitary to map a basis VECTOR to a basis vector
on the nose.  A phase gate does not: it scales.  But the channel conjugates, so a unit-modulus
scalar cancels — which is the whole reason `dSem` may erase `Rz` here. -/

/-- ★★★★ THE PHASE-TOLERANT CONJUGATION RULE. -/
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

/-- ★★★★★ `Circ.Rz`'s DENSITY CHANNEL IS THE IDENTITY ON BASIS STATES — so the `EGate` rail's
erasure of it is sound here.  ⚠ This is a statement about the DIAGONAL of the channel only; a phase
that is invisible on `pureOf` is emphatically NOT invisible to interference. -/
theorem rz_channel_pureOf (dim : Nat) (j : Nat) (hj : j < dim) (lam : ℝ) (f : Nat -> Bool) :
    c_eval (Com.embedU (BaseUCom.Rz lam j : BaseUCom dim)) (pureOf dim f) = pureOf dim f := by
  refine c_eval_embedU_pureOf_phase dim _ f f
    (if f j then Complex.exp ((lam : ℂ) * Complex.I) else 1) ?_
    (f_to_vec_Rz_uc_eval dim j hj lam f)
  by_cases h : f j
  · rw [if_pos h]
    show Complex.exp ((lam : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Complex.I))
      = 1
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  · rw [if_neg h]; simp

/-- ★★★★★ …AND SO IS A CONTROLLED PHASE.  `Circ.ctrl q (.Rz t k)` — the language's `CZ`/`cphase` —
lowers to `BaseUCom.controlled_Rz`, which `QPE.controlled_Rz_acts_on_basis_correct` shows scales a
basis vector by a unit-modulus phase.  Same conjugation argument as §4b.

⇒ Every `ctrl` in the frozen G25 tree is a controlled PHASE (measured: no general `ctrl` occurs), so
this one arm removes `ctrl` as a blocker entirely. -/
theorem cphase_channel_pureOf (dim : Nat) (cq ct : Nat) (hq : cq < dim) (ht : ct < dim)
    (hqt : cq ≠ ct) (lam : ℝ) (f : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz cq ct lam : BaseUCom dim))
        (pureOf dim f) = pureOf dim f := by
  refine c_eval_embedU_pureOf_phase dim _ f f
    (if f cq ∧ f ct then Complex.exp ((lam : ℂ) * Complex.I) else 1) ?_
    (FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim cq ct hq ht hqt lam f)
  by_cases h : f cq ∧ f ct
  · rw [if_pos h]
    show Complex.exp ((lam : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Complex.I))
      = 1
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  · rw [if_neg h]; simp

/-! ## §4c. ★★★★★ THE PHASE LAYER'S CHANNEL — proved on its own

A circuit built only from `Rz` and controlled phases is DIAGONAL, so its density channel fixes every
`|f⟩⟨f|`.  §4c is that statement for a whole sub-circuit rather than one gate.

★ It is proved by a DIRECT induction on `dPhase`'s six arms, deliberately NOT as a corollary of
§8's `dFrag_channel_pureOf`.  That is the layering: §8's `mx_rz` arm consumes this theorem, so
routing this one through §8 would be circular.  Six arms is also less work than the corollary. -/

/-- **★★★★★ A PHASE SUB-CIRCUIT'S DENSITY CHANNEL FIXES EVERY BASIS STATE.**

⚠ On the DIAGONAL only.  This is precisely the content that makes `mx_rz`'s phase fixup inert for a
`pureOf → pureOf` claim, and precisely the content that would be WRONG to quote for interference.

★ NO `0 < dim` HYPOTHESIS, deliberately: `pSafe` carries a bound at every leaf (`.skip` asks for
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
      · rw [if_pos hpe] at hs'
        obtain ⟨C, hC, hv⟩ := ihx hp'.1 aenv env off hs'
        refine ⟨C, ?_, hv⟩
        show (if p.eval env aenv then x.toBaseCom aenv dim env off
              else y.toBaseCom aenv dim env off) = _
        rw [if_pos hpe]; exact hC
      · simp only [Bool.not_eq_true] at hpe
        rw [hpe] at hs'
        simp only [Bool.false_eq_true, if_false] at hs'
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
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro hp; exact absurd hp (by simp [dPhase])

/-- ★★★ …and a phase sub-circuit DOES fix any scalar multiple of a basis state, which is what the
ON-branch of an X-basis measurement is.  This is the hypothesis `meas_body_swap` consumes. -/
theorem dPhase_fixes_smul_pureOf (dim : Nat) (P : Circ) (hP : dPhase P = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : pSafe dim off P env aenv)
    (Pc : BaseCom dim) (hPc : P.toBaseCom aenv dim env off = some Pc)
    (z : ℂ) (g : Nat → Bool) :
    c_eval Pc (z • pureOf dim g) = z • pureOf dim g := by
  obtain ⟨Pc', hPc', hid⟩ := pSafe_channel_id dim P hP aenv env off hs
  have hEq : Pc' = Pc := by rw [hPc'] at hPc; exact Option.some.inj hPc
  rw [← hEq, c_eval_smul, hid g]

/-! ## §5. THE `mz` CELL ON THE TWO RAILS, AND THE `cif` RUNG

`update` (QuantumLib) and `Function.update` (`EGate.applyNat`) are the same map — the one place the
release cell's two descriptions meet. -/

theorem update_eq_funUpdate (f : Nat → Bool) (c : Nat) (v : Bool) :
    update f c v = Function.update f c v := by
  funext i
  rw [update_apply]
  by_cases h : i = c
  · subst h; rw [if_pos rfl, Function.update_self]
  · rw [if_neg h, Function.update_of_ne h]

/-- ★★★★ **A CONDITIONAL WHOSE BODY FIXES EVERY BASIS STATE IS THE IDENTITY ON THE DIAGONAL.**

The rung the vent needs.  `Circ.cif c b` lowers to `Com.meas (off+c) b' Com.cskip`
(`GateLangLower.lean:80-83`), i.e. it branches on the QUANTUM wire.  When the body is a phase
network both branches are the identity, so the two rails agree — WHICHEVER way the branch falls, and
therefore without any claim about what the wire holds.

⚠ SINCE §7c THIS IS NO LONGER THE ONLY `cif` THE FRAGMENT ADMITS: `dSem` has a genuine conditional
arm, so a body that moves amplitude is admitted too, via `cif_channel_pureOf`.  This lemma remains
the cheap route for the phase-bodied case (`ventPhaseup`) and is kept for that.

⚠ WHAT THIS DOES NOT SAY.  The vent (`ventPhaseup`) exists to apply a PHASE correction conditioned
on a measurement outcome.  This theorem says that correction moves no probability mass, which is why
the diagonal cannot distinguish the vent from a no-op.  It is emphatically NOT a proof that the vent
is correct; that is a coherence claim and this column cannot see it.

★ Assembled from the existing `CircMeasuredRailBridge.c_eval_meas_pureOf` — no projector algebra. -/
theorem cifPhase_channel_pureOf (dim j : Nat) (hj : j < dim) (A : BaseCom dim)
    (hA : ∀ f, c_eval A (pureOf dim f) = pureOf dim f) (f : Nat → Bool) :
    c_eval (Com.meas j A Com.cskip) (pureOf dim f) = pureOf dim f := by
  rw [c_eval_meas_pureOf dim j hj A Com.cskip f]
  by_cases h : f j
  · rw [if_pos h, hA]
  · simp only [Bool.not_eq_true] at h; rw [h]; rfl

/-! ## §6. ★★★★ THE `mx_rz` CELL

`CircMeasuredRailBridge.mxCell_channel_pureOf` proves the X-basis release `H q ; mz q` clears its
wire, by an explicit projector argument.  The frozen `powerProductRelease` release is the paper's
`mx_rz`, which differs in ONE place: its classical-feedback body is `⟨phase network⟩ ; X q` rather
than `X q`.

★ §6 says that difference is invisible on the diagonal: if the conditional's extra prefix fixes the
ON-branch state, the whole conditional has the same channel.  So the `mx_rz` cell's channel reduces
to `mxCell`'s WITHOUT redoing the projector algebra — the prefix is discharged by §4c and
`c_eval_smul` (`Core/DensitySem.lean:503`), because the ON-branch state is a scalar multiple of a
basis state. -/

/-- **★★★★ A CONDITIONAL'S BODY MAY BE PREFIXED BY ANYTHING THAT FIXES THE ON-BRANCH STATE.** -/
theorem meas_body_swap (dim j : Nat) (A B : BaseCom dim) (rho : DensityMat dim)
    (hA : c_eval A (FormalRV.Framework.BaseUCom.proj j dim true * rho * (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ)
            = FormalRV.Framework.BaseUCom.proj j dim true * rho * (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ) :
    c_eval (Com.meas j (Com.useq A B) Com.cskip) rho
      = c_eval (Com.meas j B Com.cskip) rho := by
  show c_eval (Com.useq A B) (FormalRV.Framework.BaseUCom.proj j dim true * rho * (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ)
      + c_eval Com.cskip (FormalRV.Framework.BaseUCom.proj j dim false * rho * (FormalRV.Framework.BaseUCom.proj j dim false)ᴴ)
    = c_eval B (FormalRV.Framework.BaseUCom.proj j dim true * rho * (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ)
      + c_eval Com.cskip (FormalRV.Framework.BaseUCom.proj j dim false * rho * (FormalRV.Framework.BaseUCom.proj j dim false)ᴴ)
  show c_eval B (c_eval A (FormalRV.Framework.BaseUCom.proj j dim true * rho * (FormalRV.Framework.BaseUCom.proj j dim true)ᴴ))
      + c_eval Com.cskip (FormalRV.Framework.BaseUCom.proj j dim false * rho * (FormalRV.Framework.BaseUCom.proj j dim false)ᴴ) = _
  rw [hA]

/-! ### §6b. ★★★★★ THE ON-BRANCH STATE OF AN X-BASIS MEASUREMENT

The last computation the `mx_rz` cell needs.  After `H` and the bare measurement, projecting onto
outcome 1 leaves a SCALAR MULTIPLE of a basis state — `½ · |f[j:=1]⟩⟨f[j:=1]|`.  That is exactly the
shape `dPhase_fixes_smul_pureOf` consumes, so §6's swap applies and the phase prefix drops out.

★ Stages 1–2 mirror `CircMeasuredRailBridge.mxCell_channel_pureOf`; only the final projection is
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
    · rw [if_pos h]
      exact hneg _ FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
    · simp only [Bool.not_eq_true] at h
      rw [h]
      simp only [Bool.false_eq_true, if_false, one_mul]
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

/-! ### §6c. ★★★★★ THE `mx_rz` CELL'S CHANNEL — assembled

`lookupPP` and `ventPhaseup` release with the paper's `mx_rz`, whose frozen shape is `mxRzCell`.
§6c proves its channel clears the wire.

⚠⚠ **RESTATED 2026-08-17 — THE `off` ARGUMENT IS GONE, AND SO IS MOST OF THE OLD PROOF.**
`Circ.measure q c` now lowers to `Com.meas (off + q) (embedU (X c)) cskip`: the outcome is written to
RECORD SLOT `c`, and the record index is **not** shifted by `off` (`GateLangLower.lean`, matching
`Circ.runAt`'s `rd s.c`).  For `mxRzCell q P = H q ⨾ measure q q ⨾ cif q (P ⨾ X q)` that has three
consequences, each recorded rather than papered over.

1. **At `off = 0` the reset moved into the FIRST node.**  `measure q q` writes its own wire, i.e. it
   IS `CircMeasuredRailBridge.resetCell`, so `H q ⨾ measure q q` already lands on
   `pureOf (update f j false)` (`resetCell_after_H_pureOf`) and the trailing `cif q …` reads a wire
   that reset drove to `0` and SKIPS.  ⇒ the phase prefix is discharged by the GUARD BEING OFF, not
   by `meas_body_swap` + `mxOnBranch` + `dPhase_fixes_smul_pureOf`.  Those three are still true and
   still stated (§4c/§6/§6b) — they are simply no longer on this path.

2. **⚠ At `off ≠ 0` THE OLD ∀-OFFSET STATEMENT IS FALSE, not merely unproved.**  `H` puts wire
   `off + q` in an equal superposition; `measure q q` then records the outcome on the DIFFERENT wire
   `q`, and the `cif` resets `off + q` from it.  Both branches end with `off + q = 0` but with wire
   `q` holding DIFFERENT bits, so the output is the genuine MIXTURE
   `½·|…q=0…⟩⟨…| + ½·|…q=1…⟩⟨…|` — not `pureOf` of anything.  No `pureOf → pureOf` statement of this
   cell survives at `off ≠ 0`.  (Contrast the Z-basis release: there the outcome is DETERMINISTIC on
   a basis state, so `CircMeasuredRailBridge.mz_channel_general` still gives an exact pure image at
   every offset.)  Every measurement in the frozen tree lowers at `off = 0`, so no shipped gadget
   loses coverage; §8's `dSafe` now records the restriction as a wire condition.

3. **⚠ AND ONE DIVERGENCE WORTH STATING.**  Because the record slot of `measure q q` IS the qubit,
   the reset in the first node CLEARS THE RECORD — so on the `toBaseCom` rail the cell's phase fixup
   `P` NEVER RUNS.  `Circ.runAt` keeps its record in a separate classical store and DOES run it.  The
   divergence is invisible to THIS theorem, because `P` is a `dPhase` circuit and therefore fixes
   every basis state on the diagonal either way (§4c) — but it is a real rail divergence of the
   ALIASED cell, and the honest ∀-record form is `Circ.mzInto q rec`.  ⇒ Do not quote this theorem
   as evidence that the fixup fires. -/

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
    if_neg (by rw [update_eq]; simp)]
  rfl

/-! ## §7. THE FRAGMENT, ITS WIRE CONDITIONS, AND ITS CARRIER

### ★★★★★ THE TARGET-CARRIER LIMIT — IDENTIFIED, THEN CLOSED

Measured on the frozen program, `gLoop4Step` (`Gidney2025Direct.lean:984`) and `gUnloop3Step`
(`:1035`) each carry a top-level `Circ.cif <slot> (lookupPP ⨾ embed _ gidneyCompare ⨾ mxDescending)`
whose body MOVES AMPLITUDE.  They were the last two gadgets outside the fragment.

⚠ **THE OBVIOUS DIAGNOSIS WAS WRONG, AND THE CORRECTION IS THE POINT.**  It is NOT that the density
rail cannot see such a conditional: `CircMeasuredRailBridge.cif_channel_pureOf` (:330) already gives
its channel, for a body that is UNIVERSALLY QUANTIFIED —

    c_eval C (pureOf dim f) = pureOf dim (if f (off + c) then f' else f)

The obstruction was entirely on the TARGET side.  `EGate` is `base : Gate | mz : Nat | seq`
(`MeasUncompute.lean:42`): no conditional constructor, so no fixed `E : EGate` satisfies
`EGate.applyNat E f = if f j then … else f` for every `f`.  Any `Circ → EGate` translation must
erase the `cif`, which is sound only when both branches fix the state — i.e. only for a phase body.

⇒ So the fix was never a bigger fragment; it was a bigger CARRIER.  §7c replaces the `EGate`-valued
translation with `dSem`, a function, whose conditional arm is exactly `cif_channel_pureOf`'s
conclusion.  Both gadgets are now IN (measured: `Direct/DensityFragment.lean` §3).

⚠ WHAT THAT COST, stated rather than hidden: the fragment's semantics is no longer a measured-gate
SYNTAX.  A consumer that needs a `Gate`/`EGate` TERM — for cost counting, or to weld against
`Gate.applyNat` — must restrict to the conditional-free sub-fragment.  Nothing in the repo needs
that today (`toEGate` is untouched and still available), but it is a real narrowing of what this
column hands upward. -/

/-- The density-safe measured fragment. -/
def dFrag : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b =>
      (isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
        || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
        || (dFrag a && dFrag b)
  | .cif _ b => dFrag b
  | .ite _ a b => dFrag a && dFrag b
  | .forRange _ _ _ b => dFrag b
  | .forRangeDown _ _ b => dFrag b
  | .embed _ b => dFrag b
  | _ => false

/-- Wire conditions, read off the syntax at the caller's environment AND offset.

⚠⚠ **RESTATED 2026-08-17 — TWO ARMS CHANGED WITH THE LOWERING OF `measure`/`cif`.**

* **The three release cells now require `off = 0`.**  A release aliases its record slot to its qubit
  (`Circ.mz q = measure q q ⨾ cif q (X q)`), and `Circ.toBaseCom` no longer shifts record slots, so
  at `off ≠ 0` the two are DIFFERENT wires.  For the Z-basis cell the channel is still exactly
  computable but is no longer "clear wire `off + q`" (`CircMeasuredRailBridge.mz_channel_general`,
  and `mz_general_label_differs` proves the old label wrong); for the two X-BASIS cells the output at
  `off ≠ 0` is a genuine MIXTURE and no `pureOf → pureOf` claim exists at all (§6c note 2).  ⇒ the
  restriction is FORCED, not cosmetic, and it is recorded here — in the wire conditions — rather than
  by silently narrowing §8.  Every measurement in the frozen tree lowers at `off = 0`.
  ★ The ∀-offset release is not lost, it moved: `Circ.mzInto q rec` has a real record slot and
  `CircMeasuredRailBridge.mzInto_channel_pureOf` holds at every offset.
* **A `cif`'s guard bound is on the RECORD SLOT, unshifted.**  `Circ.cif c b` lowers to
  `Com.meas (c.eval env aenv) b' cskip`, the same index `Circ.runAt` reads with `rd s.c`, so the
  obligation is `c.eval env aenv < dim` and not `off + c.eval env aenv < dim`. -/
def dSafe (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Prop
  | _, .skip, _, _ => 0 < dim
  | off, .X q, env, aenv => off + q.eval env aenv < dim
  | off, .CX a b, env, aenv =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
        ∧ a.eval env aenv ≠ b.eval env aenv
  | off, .CCX a b c, env, aenv =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim ∧ off + c.eval env aenv < dim
        ∧ a.eval env aenv ≠ b.eval env aenv ∧ a.eval env aenv ≠ c.eval env aenv
        ∧ b.eval env aenv ≠ c.eval env aenv
  | off, .Rz q _, env, aenv => off + q.eval env aenv < dim
  | off, .ctrl q (.Rz t _), env, aenv =>
      off + q.eval env aenv < dim ∧ off + t.eval env aenv < dim
        ∧ q.eval env aenv ≠ t.eval env aenv
  -- ⚠⚠ THE THREE RELEASE CELLS CARRY `off = 0`, AND IT IS FORCED (see §6c and the note below).
  | off, .seq a b, env, aenv =>
      match isMz (Circ.seq a b) with
      | some q => off = 0 ∧ off + q.eval env aenv < dim
      | none =>
        match isMx (Circ.seq a b) with
        | some q => off = 0 ∧ off + q.eval env aenv < dim
        | none =>
          match isMxRz (Circ.seq a b) with
          | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
          | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv
  -- ⚠ THE GUARD WIRE IS THE RECORD SLOT, UNSHIFTED — `Circ.cif c b` lowers to
  -- `Com.meas (c.eval env aenv) b' cskip`, matching `Circ.runAt`'s `rd s.c`.  The BODY is still
  -- offset-shifted, because a body acts on qubits.
  | off, .cif c b, env, aenv => c.eval env aenv < dim ∧ dSafe dim off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then dSafe dim off a env aenv else dSafe dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
        dSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv
  | off, .forRangeDown v hi b, env, aenv =>
      0 < dim ∧ ∀ k, k < hi.eval env aenv → dSafe dim off b ((v, k) :: env) aenv
  | off, .embed o b, env, aenv => dSafe dim (off + o.eval env aenv) b env aenv
  | _, _, _, _ => False

/-! ### §7b. ★★★★★ `dSafe` AS A VERIFIED DECISION PROCEDURE

`dSafe` is `Prop`-valued and quantifies over loop indices, so it is not a `Decidable` instance and
`by decide` is both forbidden here and would not apply.  What IS available is REFLECTION: a `Bool`
mirror that evaluates the same conditions, plus an `Iff` proved by structural induction.

⚠ THIS IS NOT `decide` IN DISGUISE, and the difference is the whole point.  `by decide` asks the
kernel to trust a `Decidable` instance it did not check; here the bridge from `Bool` to `Prop` is
`dSafeB_iff`, an ordinary theorem with an ordinary induction, and the only thing left to the kernel
is evaluating a `Bool`-valued program on closed data — which is exactly what `rfl` is for.

★ WHAT IT BUYS.  A caller at a concrete layout writes `(dSafeB_iff …).mp rfl`: the wire conditions
of a fully-inlined 2000-gate gadget are discharged by evaluation instead of by 2000 `omega`s.
★ AND THE `Iff` IS TWO-WAY ON PURPOSE — `.mpr` is what makes a NEGATIVE control possible: from
`dSafeB dim … = false` one gets `¬ dSafe dim …`, so "this device is too small" is a theorem rather
than a failed proof attempt.

⚠ WHAT IT DOES NOT BUY: generality.  `rfl` pins ONE layout, exactly as `decide` would.  A theorem
that should hold at every layout must still be proved parametrically; this is the tool for the
CONTROLS and for exhibiting a shipped instance, not a substitute for the parametric statement. -/

/-- `Bool` mirror of `pSafe`, arm for arm. -/
def pSafeB (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Bool
  | _, .skip, _, _ => 0 < dim
  | off, .Rz q _, env, aenv => off + q.eval env aenv < dim
  | off, .ctrl q (.Rz t _), env, aenv =>
      (off + q.eval env aenv < dim) && (off + t.eval env aenv < dim)
        && (q.eval env aenv != t.eval env aenv)
  | off, .seq a b, env, aenv => pSafeB dim off a env aenv && pSafeB dim off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then pSafeB dim off a env aenv else pSafeB dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
        (fun k => pSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)
  | _, _, _, _ => false

/-- `Bool` mirror of `dSafe`, arm for arm. -/
def dSafeB (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Bool
  | _, .skip, _, _ => 0 < dim
  | off, .X q, env, aenv => off + q.eval env aenv < dim
  | off, .CX a b, env, aenv =>
      (off + a.eval env aenv < dim) && (off + b.eval env aenv < dim)
        && (a.eval env aenv != b.eval env aenv)
  | off, .CCX a b c, env, aenv =>
      (off + a.eval env aenv < dim) && (off + b.eval env aenv < dim)
        && (off + c.eval env aenv < dim)
        && (a.eval env aenv != b.eval env aenv) && (a.eval env aenv != c.eval env aenv)
        && (b.eval env aenv != c.eval env aenv)
  | off, .Rz q _, env, aenv => off + q.eval env aenv < dim
  | off, .ctrl q (.Rz t _), env, aenv =>
      (off + q.eval env aenv < dim) && (off + t.eval env aenv < dim)
        && (q.eval env aenv != t.eval env aenv)
  | off, .seq a b, env, aenv =>
      match isMz (Circ.seq a b) with
      | some q => (off == 0) && (off + q.eval env aenv < dim)
      | none =>
        match isMx (Circ.seq a b) with
        | some q => (off == 0) && (off + q.eval env aenv < dim)
        | none =>
          match isMxRz (Circ.seq a b) with
          | some (q, P) =>
              (off == 0) && ((off + q.eval env aenv < dim) && pSafeB dim off P env aenv)
          | none => dSafeB dim off a env aenv && dSafeB dim off b env aenv
  | off, .cif c b, env, aenv => (c.eval env aenv < dim) && dSafeB dim off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then dSafeB dim off a env aenv else dSafeB dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
        (fun k => dSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)
  | off, .forRangeDown v hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv)).all
        (fun k => dSafeB dim off b ((v, k) :: env) aenv)
  | off, .embed o b, env, aenv => dSafeB dim (off + o.eval env aenv) b env aenv
  | _, _, _, _ => false

theorem pSafeB_iff (dim : Nat) : ∀ (c : Circ) (off : Nat) (env : VarEnv) (aenv : ArrEnv),
    pSafeB dim off c env aenv = true ↔ pSafe dim off c env aenv := by
  intro c
  induction c with
  | skip => intro off env aenv; simp [pSafeB, pSafe]
  | Rz _ _ => intro off env aenv; simp [pSafeB, pSafe]
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro off env aenv; simp [pSafeB, pSafe, and_assoc]
      all_goals intro off env aenv; simp [pSafeB, pSafe]
  | seq a b iha ihb =>
      intro off env aenv
      show (pSafeB dim off a env aenv && pSafeB dim off b env aenv) = true ↔
        (pSafe dim off a env aenv ∧ pSafe dim off b env aenv)
      rw [Bool.and_eq_true, iha off env aenv, ihb off env aenv]
  | ite p x y ihx ihy =>
      intro off env aenv
      show (if p.eval env aenv then pSafeB dim off x env aenv else pSafeB dim off y env aenv) = true
        ↔ (if p.eval env aenv then pSafe dim off x env aenv else pSafe dim off y env aenv)
      by_cases hp : p.eval env aenv = true
      · rw [if_pos hp, if_pos hp]; exact ihx off env aenv
      · simp only [Bool.not_eq_true] at hp
        rw [hp]; simp only [Bool.false_eq_true, if_false]; exact ihy off env aenv
  | forRange v lo hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
              (fun k => pSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
              pSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro off env aenv; simp [pSafeB, pSafe]

/-- ★★★★★ **THE REFLECTION BRIDGE.**  `dSafeB` decides `dSafe`. -/
theorem dSafeB_iff (dim : Nat) : ∀ (c : Circ) (off : Nat) (env : VarEnv) (aenv : ArrEnv),
    dSafeB dim off c env aenv = true ↔ dSafe dim off c env aenv := by
  intro c
  induction c with
  | skip => intro off env aenv; simp [dSafeB, dSafe]
  | X _ => intro off env aenv; simp [dSafeB, dSafe]
  | CX _ _ => intro off env aenv; simp [dSafeB, dSafe, and_assoc]
  | CCX _ _ _ => intro off env aenv; simp [dSafeB, dSafe, and_assoc]
  | Rz _ _ => intro off env aenv; simp [dSafeB, dSafe]
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro off env aenv; simp [dSafeB, dSafe, and_assoc]
      all_goals intro off env aenv; simp [dSafeB, dSafe]
  | seq a b iha ihb =>
      intro off env aenv
      cases hmz : isMz (Circ.seq a b) with
      | some q =>
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none => _) = true ↔ _
          rw [hmz]
          show ((off == 0) && decide (off + q.eval env aenv < dim)) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none => _)
          rw [hmz]; simp
      | none =>
      cases hmx : isMx (Circ.seq a b) with
      | some q =>
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none =>
                  match isMx (Circ.seq a b) with
                  | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                  | none => _) = true ↔ _
          rw [hmz, hmx]
          show ((off == 0) && decide (off + q.eval env aenv < dim)) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none =>
               match isMx (Circ.seq a b) with
               | some r => off = 0 ∧ off + r.eval env aenv < dim
               | none => _)
          rw [hmz, hmx]; simp
      | none =>
      cases hmxrz : isMxRz (Circ.seq a b) with
      | some qP =>
          obtain ⟨q, P⟩ := qP
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none =>
                  match isMx (Circ.seq a b) with
                  | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                  | none =>
                    match isMxRz (Circ.seq a b) with
                    | some (r, R) =>
                        (off == 0)
                          && (decide (off + r.eval env aenv < dim) && pSafeB dim off R env aenv)
                    | none => _) = true ↔ _
          rw [hmz, hmx, hmxrz]
          show ((off == 0)
              && (decide (off + q.eval env aenv < dim) && pSafeB dim off P env aenv)) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none =>
               match isMx (Circ.seq a b) with
               | some r => off = 0 ∧ off + r.eval env aenv < dim
               | none =>
                 match isMxRz (Circ.seq a b) with
                 | some (r, R) => off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                 | none => _)
          rw [hmz, hmx, hmxrz, Bool.and_eq_true, Bool.and_eq_true, pSafeB_iff dim P off env aenv]
          simp
      | none =>
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none =>
                  match isMx (Circ.seq a b) with
                  | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                  | none =>
                    match isMxRz (Circ.seq a b) with
                    | some (r, R) =>
                        (off == 0)
                          && (decide (off + r.eval env aenv < dim) && pSafeB dim off R env aenv)
                    | none => dSafeB dim off a env aenv && dSafeB dim off b env aenv) = true ↔ _
          rw [hmz, hmx, hmxrz]
          show (dSafeB dim off a env aenv && dSafeB dim off b env aenv) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none =>
               match isMx (Circ.seq a b) with
               | some r => off = 0 ∧ off + r.eval env aenv < dim
               | none =>
                 match isMxRz (Circ.seq a b) with
                 | some (r, R) => off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                 | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv)
          rw [hmz, hmx, hmxrz, Bool.and_eq_true, iha off env aenv, ihb off env aenv]
  | cif cc bb ihb =>
      intro off env aenv
      show ((cc.eval env aenv < dim) && dSafeB dim off bb env aenv) = true ↔
        (cc.eval env aenv < dim ∧ dSafe dim off bb env aenv)
      rw [Bool.and_eq_true, ihb off env aenv]; simp
  | ite p x y ihx ihy =>
      intro off env aenv
      show (if p.eval env aenv then dSafeB dim off x env aenv else dSafeB dim off y env aenv) = true
        ↔ (if p.eval env aenv then dSafe dim off x env aenv else dSafe dim off y env aenv)
      by_cases hp : p.eval env aenv = true
      · rw [if_pos hp, if_pos hp]; exact ihx off env aenv
      · simp only [Bool.not_eq_true] at hp
        rw [hp]; simp only [Bool.false_eq_true, if_false]; exact ihy off env aenv
  | forRange v lo hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
              (fun k => dSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
              dSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | forRangeDown v hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv)).all
              (fun k => dSafeB dim off b ((v, k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv → dSafe dim off b ((v, k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | embed o b ih => intro off env aenv; exact ih (off + o.eval env aenv) env aenv
  | H _ | measure _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ =>
      intro off env aenv; simp [dSafeB, dSafe]

/-- ★★ The direction a caller uses: evaluate, then lift. -/
theorem dSafe_of_dSafeB {dim off : Nat} {c : Circ} {env : VarEnv} {aenv : ArrEnv}
    (h : dSafeB dim off c env aenv = true) : dSafe dim off c env aenv :=
  (dSafeB_iff dim c off env aenv).mp h

/-- ★★ …and the direction a NEGATIVE control uses: a `false` evaluation REFUTES the wire
conditions, so "this device is too small" becomes a theorem. -/
theorem not_dSafe_of_dSafeB {dim off : Nat} {c : Circ} {env : VarEnv} {aenv : ArrEnv}
    (h : dSafeB dim off c env aenv = false) : ¬ dSafe dim off c env aenv := by
  intro hs
  rw [(dSafeB_iff dim c off env aenv).mpr hs] at h
  exact absurd h (by simp)

/-! ### §7d. ★★★★★ THE `dSafe` INTRODUCTION CALCULUS — one rule per constructor

`dSafeB`/`rfl` (§7b) discharges the wire conditions at ONE layout by evaluation.  That is the right
tool for a control and the wrong tool for a theorem that should hold at every layout: `rfl` pins an
instance exactly as `decide` would.

★ §7d is the parametric route.  One introduction rule per `Circ` constructor, each stated at
SYMBOLIC wire expressions and an arbitrary environment, so a gadget's wire conditions are assembled
from its limbs by ordinary lemma application — no evaluation, no fixed `dim`, no fixed layout.

★ WHY THIS IS THE REUSABLE SHAPE.  `dSafe` is defined by a `match` whose `.seq` arm hides three
recogniser calls; unfolding it by hand at a use site means reproducing that cascade every time (the
existing proofs in this file each carry a six-line `show`).  These rules absorb it once.

⚠ BOUNDEDNESS IS BUILT IN.  Both loop rules quantify over `k < <the loop's own trip count>`, never
over all `k`.  That is deliberate: an unbounded `∀ k` premise whose index outruns the register makes
the conclusion vacuous while still passing `#verify_clean`, and this module has already been bitten
by exactly that shape.

★ EACH RULE IS AN `Iff` WHERE `dSafe` IS AN EQUIVALENCE, and an implication only where the arm
genuinely loses information.  The `Iff`s let a caller ELIMINATE as well as introduce, which is what
a negative control needs. -/

section Introduction

variable {dim off : Nat} {env : VarEnv} {aenv : ArrEnv}

/-! #### Leaves -/

theorem dSafe_skip_iff : dSafe dim off Circ.skip env aenv ↔ 0 < dim := Iff.rfl

theorem dSafe_X_iff {q : GExpr} :
    dSafe dim off (Circ.X q) env aenv ↔ off + q.eval env aenv < dim := Iff.rfl

theorem dSafe_CX_iff {a b : GExpr} :
    dSafe dim off (Circ.CX a b) env aenv
      ↔ (off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
          ∧ a.eval env aenv ≠ b.eval env aenv) := Iff.rfl

theorem dSafe_CCX_iff {a b c : GExpr} :
    dSafe dim off (Circ.CCX a b c) env aenv
      ↔ (off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
          ∧ off + c.eval env aenv < dim
          ∧ a.eval env aenv ≠ b.eval env aenv ∧ a.eval env aenv ≠ c.eval env aenv
          ∧ b.eval env aenv ≠ c.eval env aenv) := Iff.rfl

theorem dSafe_Rz_iff {q k : GExpr} :
    dSafe dim off (Circ.Rz q k) env aenv ↔ off + q.eval env aenv < dim := Iff.rfl

/-- The language's `CZ`/`cphase`.  ⚠ The distinctness clause is load-bearing: `controlled_Rz` on a
single wire is not a controlled phase at all, and §11's demo is where a layout that aliases them is
caught. -/
theorem dSafe_cphase_iff {q t k : GExpr} :
    dSafe dim off (Circ.ctrl q (Circ.Rz t k)) env aenv
      ↔ (off + q.eval env aenv < dim ∧ off + t.eval env aenv < dim
          ∧ q.eval env aenv ≠ t.eval env aenv) := Iff.rfl

theorem dSafe_CZ_iff {a b : GExpr} :
    dSafe dim off (Circ.CZ a b) env aenv
      ↔ (off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
          ∧ a.eval env aenv ≠ b.eval env aenv) := Iff.rfl

/-! #### Structure -/

/-- `embed` THREADS the offset — it does not shift the environment. -/
theorem dSafe_embed_iff {o : GExpr} {b : Circ} :
    dSafe dim off (Circ.embed o b) env aenv ↔ dSafe dim (off + o.eval env aenv) b env aenv :=
  Iff.rfl

theorem dSafe_ite_iff {p : GPred} {a b : Circ} :
    dSafe dim off (Circ.ite p a b) env aenv
      ↔ (if p.eval env aenv then dSafe dim off a env aenv else dSafe dim off b env aenv) :=
  Iff.rfl

/-- ⚠ The branch NOT taken carries no obligation.  Combined with an unbound array symbol evaluating
to `0`, that is how a discharge at an empty `ArrEnv` can be true and nearly empty — saturate the
tables before believing an `ite`-heavy gadget's wire conditions. -/
theorem dSafe_ite_of {p : GPred} {a b : Circ}
    (ha : dSafe dim off a env aenv) (hb : dSafe dim off b env aenv) :
    dSafe dim off (Circ.ite p a b) env aenv := by
  show (if p.eval env aenv then _ else _)
  by_cases h : p.eval env aenv = true
  · rw [if_pos h]; exact ha
  · simp only [Bool.not_eq_true] at h; rw [h]; simpa using hb

/-- The classical-feedback arm: bound the GUARD WIRE, then the body.

⚠ CLAIM RESTATED: the guard bound is `c.eval env aenv < dim`, UNSHIFTED — `Circ.cif` lowers to a
`Com.meas` on the RECORD SLOT, which `Circ.toBaseCom` does not offset (see `dSafe`'s docstring).  The
body's obligation still carries `off`, because a body acts on qubits. -/
theorem dSafe_cif_iff {c : GExpr} {b : Circ} :
    dSafe dim off (Circ.cif c b) env aenv
      ↔ (c.eval env aenv < dim ∧ dSafe dim off b env aenv) := Iff.rfl

/-! #### Sequencing — the arm that hides the recogniser cascade -/

/-- ★★★ THE `seq` RULE.  The three recogniser hypotheses are `rfl` at any concrete head that is
neither `.measure` nor `.H`, which is every composite in the frozen program. -/
theorem dSafe_seq_of {a b : Circ}
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none)
    (ha : dSafe dim off a env aenv) (hb : dSafe dim off b env aenv) :
    dSafe dim off (Circ.seq a b) env aenv := by
  show (match isMz (Circ.seq a b) with
        | some q => off = 0 ∧ off + q.eval env aenv < dim
        | none =>
          match isMx (Circ.seq a b) with
          | some q => off = 0 ∧ off + q.eval env aenv < dim
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
            | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv)
  rw [h0, h1, h2]
  exact ⟨ha, hb⟩

/-- …and its ELIMINATION twin, for callers that must take a composite apart. -/
theorem dSafe_seq_elim {a b : Circ}
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none) (h : dSafe dim off (Circ.seq a b) env aenv) :
    dSafe dim off a env aenv ∧ dSafe dim off b env aenv := by
  have h' : (match isMz (Circ.seq a b) with
        | some q => off = 0 ∧ off + q.eval env aenv < dim
        | none =>
          match isMx (Circ.seq a b) with
          | some q => off = 0 ∧ off + q.eval env aenv < dim
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
            | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := h
  rw [h0, h1, h2] at h'
  exact h'

/-! #### Loops — BOUNDED by construction -/

/-- ★★★ `forRange v lo hi b` visits exactly `k < hi − lo`, binding `v ↦ lo + k`. -/
theorem dSafe_forRange_of {v : String} {lo hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      dSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv) :
    dSafe dim off (Circ.forRange v lo hi b) env aenv := ⟨hd, hb⟩

/-- ★★★ `forRangeDown v hi b` visits exactly `k < hi`, binding `v ↦ k`.  ⚠ The DESCENDING order is
invisible to `dSafe` — the obligation is over the same index set — which is why this rule and
`dSafe_forRange_of` have the same shape even though the two loops emit gates in opposite orders. -/
theorem dSafe_forRangeDown_of {v : String} {hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv → dSafe dim off b ((v, k) :: env) aenv) :
    dSafe dim off (Circ.forRangeDown v hi b) env aenv := ⟨hd, hb⟩

/-! #### The three release cells

Already available as `dSafe_mz`, `dSafe_mx`, `dSafe_mxRz` (§10).  They are introduction rules of
exactly this kind and are listed here so the calculus reads as complete. -/

end Introduction

/-! ### §7f. ★★★★★ THE `dFrag` INTRODUCTION CALCULUS — the syntactic half, symbolically

`dFrag` is `Bool`-valued, so at CONCRETE arguments `rfl` decides it and no calculus is needed.
⚠ At SYMBOLIC arguments it does not: `isMxRz` decides a `Circ` EQUALITY, and `DecidableEq GExpr`
cannot reduce on an opaque `GExpr` variable.  So a name-generic gadget lemma (§7e) can state its
wire conditions but not its membership — unless `dFrag` is ASSEMBLED FROM RULES.

★ §7f is those rules, mirroring §7d one-for-one.  With them, `dFrag` and `dSafe` are both available
at symbolic arguments, which is what lets a ∀-layout CHANNEL be stated at all. -/

section FragIntro

variable {a b : Circ}

theorem dFrag_skip : dFrag Circ.skip = true := rfl
theorem dFrag_X (q : GExpr) : dFrag (Circ.X q) = true := rfl
theorem dFrag_CX (x y : GExpr) : dFrag (Circ.CX x y) = true := rfl
theorem dFrag_CCX (x y z : GExpr) : dFrag (Circ.CCX x y z) = true := rfl
theorem dFrag_Rz (q k : GExpr) : dFrag (Circ.Rz q k) = true := rfl
theorem dFrag_cphase (q t k : GExpr) : dFrag (Circ.ctrl q (Circ.Rz t k)) = true := rfl
theorem dFrag_CZ (x y : GExpr) : dFrag (Circ.CZ x y) = true := rfl

theorem dFrag_embed_iff (o : GExpr) : dFrag (Circ.embed o b) = dFrag b := rfl
theorem dFrag_forRange_iff (v : String) (lo hi : GExpr) :
    dFrag (Circ.forRange v lo hi b) = dFrag b := rfl
theorem dFrag_forRangeDown_iff (v : String) (hi : GExpr) :
    dFrag (Circ.forRangeDown v hi b) = dFrag b := rfl
theorem dFrag_cif_iff (c : GExpr) : dFrag (Circ.cif c b) = dFrag b := rfl

theorem dFrag_ite_of (p : GPred) (ha : dFrag a = true) (hb : dFrag b = true) :
    dFrag (Circ.ite p a b) = true := by
  show (dFrag a && dFrag b) = true
  rw [ha, hb]; rfl

/-- ★★★ THE `seq` RULE.  As in §7d the three recogniser hypotheses are `rfl` at any concrete head
that is neither `.measure` nor `.H` — which is every composite in the frozen program. -/
theorem dFrag_seq_of
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none)
    (ha : dFrag a = true) (hb : dFrag b = true) :
    dFrag (Circ.seq a b) = true := by
  show ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
    || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
    || (dFrag a && dFrag b)) = true
  rw [h0, h1, h2, ha, hb]
  rfl

end FragIntro

/-! ### §7e. ★★★★★ NON-CAPTURE — the side condition a NAME-GENERIC gadget lemma needs

⚠ **WHY THIS IS A BLOCKER AND NOT A CONVENIENCE.**  `Circ.expand` inlines by TEXTUAL SUBSTITUTION
(`Circ.expand1` → `substE`).  So the SAME shipped gadget body appears under DIFFERENT variable
names depending on its caller: `powerProduct`'s first parameter is `k` standing alone, `a` inside
`lookupPP`, and the EXPRESSION `2 * w3` inside `gLoop3Step`.  A wire-condition lemma stated about
`GExpr.var "k"` therefore cannot be cited by ANY of its callers, and a parametric proof cannot
compose.  Naming the arguments as arbitrary `GExpr`s fixes that — but only if they cannot be
CAPTURED by the body's own loop binders, which is a live hazard here: the `gLoop1` capture bug
(`Gidney2025Vocab.lean:35-41`) was exactly a caller's `j` captured by a callee's `j`.

★ `AvoidsVar e x` is that side condition.  It is DECIDABLE (`freeVars` is a `List String`), so at
each concrete call site it discharges by `simp`.

★ REUSE NOTE: `CostSymFast.GExpr.eval_congr` proves the general two-environment congruence, and its
header documents why the head-pinned shape fails under a binder — worth reading before touching
this.  It is not directly usable here because its `look` is `private`, so the one-binder shift is
proved below. -/

/-- `e` does not read the variable `x`, so pushing a binding for `x` cannot change its value. -/
def AvoidsVar (e : GExpr) (x : String) : Prop := x ∉ e.freeVars []

instance (e : GExpr) (x : String) : Decidable (AvoidsVar e x) := by
  unfold AvoidsVar; infer_instance

/-- ★★★ THE SHIFT LEMMA — what lets a caller's argument survive the callee's loop binders. -/
theorem eval_cons_of_avoids {x : String} :
    ∀ (e : GExpr), AvoidsVar e x → ∀ (env : VarEnv) (aenv : ArrEnv) (v : Nat),
      e.eval ((x, v) :: env) aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s =>
      intro h env aenv v
      have hne : ¬ (x = s) := by
        intro hxs; subst hxs; exact h (by simp [FormalRV.Symbolic.NExpr.freeVars])
      show ((((x, v) :: env).find? (fun p => p.1 == s)).map (·.2)).getD 0
          = ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0
      simp [hne]
  | lit n => intro _ _ _ _; rfl
  | add a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv + b.eval _ aenv = a.eval _ aenv + b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | sub a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv - b.eval _ aenv = a.eval _ aenv - b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | mul a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv * b.eval _ aenv = a.eval _ aenv * b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | div a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv / b.eval _ aenv = a.eval _ aenv / b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | pow a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv ^ b.eval _ aenv = a.eval _ aenv ^ b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | mod a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv % b.eval _ aenv = a.eval _ aenv % b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | ifLt p q a b ihp ihq iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show (if p.eval _ aenv < q.eval _ aenv then a.eval _ aenv else b.eval _ aenv)
          = (if p.eval _ aenv < q.eval _ aenv then a.eval _ aenv else b.eval _ aenv)
      rw [ihp h.1.1.1 env aenv v, ihq h.1.1.2 env aenv v, iha h.1.2 env aenv v,
          ihb h.2 env aenv v]
  | idx n i ih =>
      intro h env aenv v
      have hi : AvoidsVar i x := by simpa only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars] using h
      show (match aenv.find? (fun p => p.1 == n) with
            | some p => p.2 (i.eval ((x, v) :: env) aenv)
            | none => 0)
          = (match aenv.find? (fun p => p.1 == n) with
            | some p => p.2 (i.eval env aenv)
            | none => 0)
      rw [ih hi env aenv v]
  -- the table maximum reads `aenv` as `.idx` does and its bound is its only `env` reader
  | tableMax n i ih =>
      intro h env aenv v
      have hi : AvoidsVar i x := by simpa only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars] using h
      show FormalRV.Symbolic.tableMaximum (FormalRV.Symbolic.tableOf aenv n) (i.eval ((x, v) :: env) aenv)
          = FormalRV.Symbolic.tableMaximum (FormalRV.Symbolic.tableOf aenv n) (i.eval env aenv)
      rw [ih hi env aenv v]
  -- ★ A RECORD BAND (`GExpr.recBand`, `00_GRAMMAR.md` §7) transfers like every other node: its
  --   three index expressions are the only things it reads from `env`, and the register contents
  --   come from `aenv`, which this lemma does not move.
  | recBand lo hi st ihlo ihhi ihst =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show decodeRecBand (recRegsOf aenv) (lo.eval _ aenv) (hi.eval _ aenv) (st.eval _ aenv)
          = decodeRecBand (recRegsOf aenv) (lo.eval _ aenv) (hi.eval _ aenv) (st.eval _ aenv)
      rw [ihlo h.1.1 env aenv v, ihhi h.1.2 env aenv v, ihst h.2 env aenv v]

/-- Two binders deep, which is how far every gadget in this development nests. -/
theorem eval_cons2_of_avoids {x y : String} (e : GExpr) (hx : AvoidsVar e x) (hy : AvoidsVar e y)
    (env : VarEnv) (aenv : ArrEnv) (u v : Nat) :
    e.eval ((y, u) :: (x, v) :: env) aenv = e.eval env aenv := by
  rw [eval_cons_of_avoids e hy, eval_cons_of_avoids e hx]

/-- ⚠★★★★ THE CONTROL, ATTRIBUTABLE: the side condition is REAL, not a formality.  An argument that
mentions the callee's binder is genuinely changed by it — which is the `gLoop1` capture bug in one
line. -/
theorem avoids_is_a_real_condition :
    AvoidsVar (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")) "i"
    ∧ ¬ AvoidsVar (GExpr.var "i") "i"
    ∧ (GExpr.var "i").eval [("i", 7)] [] ≠ (GExpr.var "i").eval [] [] := by
  refine ⟨by simp [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars], by simp [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars], ?_⟩
  show (7 : Nat) ≠ 0
  omega

/-! ### §7c. ★★★★★ THE CARRIER — a FUNCTION, because `EGate` cannot express the conditional

`CircEGateBridge.toEGate` lands in `EGate = base : Gate | mz : Nat | seq`
(`MeasUncompute.lean:42`).  That type has **no conditional constructor**, and the frozen program has
one: `gLoop4Step` (`Gidney2025Direct.lean:984`) and `gUnloop3Step` (`:1035`) each carry a top-level
`Circ.cif <slot> (lookupPP ⨾ embed _ gidneyCompare ⨾ mxDescending)` whose body MOVES AMPLITUDE.  No
fixed `E : EGate` satisfies `EGate.applyNat E f = if f j then … else f` for every `f`, so NO
`Circ → EGate` translation can be sound there — this module's own earlier `dEGate` included.

⚠ The obstruction was never on the density rail: `CircMeasuredRailBridge.cif_channel_pureOf` (:330)
already gives that conditional's channel for a UNIVERSALLY QUANTIFIED body.  It was the TARGET.

⇒ `dSem` is the target, as a function `(Nat → Bool) → (Nat → Bool)` — which is all
`EGate.applyNat` ever was.  It is the previous `dEGate`'s ACTION arm for arm, plus one honest
conditional arm.  ★ The proof got SHORTER: the `embed` and loop arms no longer need
`shiftEGate_comp` / `shiftEGate_foldl` / `egate_applyNat_foldl`, because `dSem` threads the offset
directly instead of shifting a term.

⚠ WHAT IS LOST, stated rather than hidden: a function is not a syntax.  A consumer needing a
`Gate`/`EGate` TERM — to count cost, or to weld against `Gate.applyNat` — must restrict to the
conditional-free sub-fragment; `dSem_leaf` below is the shape such a bridge would start from. -/

/-- ★★★★★ **THE CARRIER.**  The fragment's semantics, offset threaded.

Like `toEGate` this is TOTAL and therefore LOSSY off the fragment (`H`, `prim`, an un-inlined
`call`, an unresolved `inv` and a bare `measure` all become the identity).  `dFrag` is the guard
that says all of that is unreachable.

Three differences from `toEGate`, each measured:
* it SEES the `mx_rz` cell (via `isMxRz`), which `toEGate` erases to the identity — that erasure is
  what kept `lookupPP`, hence `gLoop3Step`, out of the fragment;
* it REFUSES the crossed peephole `mzPeepOf q c` with `c ≠ q`, which `toEGate` maps to `mz q` —
  correct on the denote rail, unsound here;
* it has a CONDITIONAL arm, which `EGate` cannot hold. -/
def dSem (aenv : ArrEnv) : Nat → Circ → VarEnv → (Nat → Bool) → (Nat → Bool)
  | _, .skip, _, f => f
  | off, .X q, env, f => Gate.applyNat (shiftGate off (Gate.X (q.eval env aenv))) f
  | off, .CX a b, env, f =>
      Gate.applyNat (shiftGate off (Gate.CX (a.eval env aenv) (b.eval env aenv))) f
  | off, .CCX a b c, env, f =>
      Gate.applyNat (shiftGate off
        (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv))) f
  | _, .H _, _, f => f
  | _, .Rz _ _, _, f => f
  | _, .measure _ _, _, f => f
  | _, .prim _ _, _, f => f
  | _, .call _ _ _, _, f => f
  | off, .ctrl _ b, env, f => dSem aenv off b env f
  | off, .cif c b, env, f =>
      -- ★ THE ARM `EGate` COULD NOT HOLD.  Matches `cif_channel_pureOf`'s conclusion exactly.
      -- ⚠ CLAIM RESTATED 2026-08-17: the guard is read at `c.eval env aenv`, NOT `off + …`.  The
      -- lowering branches on the RECORD SLOT, which it does not offset-shift, exactly as
      -- `Circ.runAt` reads `rd s.c (c.eval env aenv)`.  Both rails now branch on the same index.
      if f (c.eval env aenv) then dSem aenv off b env f else f
  | off, .embed o b, env, f => dSem aenv (off + o.eval env aenv) b env f
  | off, .ite p a b, env, f =>
      if p.eval env aenv then dSem aenv off a env f else dSem aenv off b env f
  | off, .seq a b, env, f =>
      match isMz (Circ.seq a b) with
      | some q => Function.update f (off + q.eval env aenv) false
      | none =>
        match isMx (Circ.seq a b) with
        | some q => Function.update f (off + q.eval env aenv) false
        | none =>
          match isMxRz (Circ.seq a b) with
          | some (q, _) => Function.update f (off + q.eval env aenv) false
          | none => dSem aenv off b env (dSem aenv off a env f)
  | off, .forRange v lo hi b, env, f =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) f
  | off, .forRangeH v lo hi b, env, f =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k g => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) f
  | off, .forRangeDown v hi b, env, f =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun g k => dSem aenv off b ((v, k) :: env) g) f

/-! ### The four `.seq` equations, as rewrite rules -/

theorem dSem_seq_isMz {a b : Circ} {q : GExpr} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (h : isMz (Circ.seq a b) = some q) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none => _) = _
  rw [h]

theorem dSem_seq_isMx {a b : Circ} {q : GExpr} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (h0 : isMz (Circ.seq a b) = none) (h : isMx (Circ.seq a b) = some q) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none =>
          match isMx (Circ.seq a b) with
          | some r => Function.update f (off + r.eval env aenv) false
          | none => _) = _
  rw [h0, h]

theorem dSem_seq_isMxRz {a b : Circ} {q : GExpr} {P : Circ} (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h : isMxRz (Circ.seq a b) = some (q, P)) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none =>
          match isMx (Circ.seq a b) with
          | some r => Function.update f (off + r.eval env aenv) false
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (r, _) => Function.update f (off + r.eval env aenv) false
            | none => _) = _
  rw [h0, h1, h]

theorem dSem_seq_none {a b : Circ} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = dSem aenv off b env (dSem aenv off a env f) := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none =>
          match isMx (Circ.seq a b) with
          | some r => Function.update f (off + r.eval env aenv) false
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (r, _) => Function.update f (off + r.eval env aenv) false
            | none => dSem aenv off b env (dSem aenv off a env f)) = _
  rw [h0, h1, h2]

/-! ## §8. ★★★★★ THE FRAGMENT'S DENSITY CHANNEL

The rule this module exists for: on `dFrag`, with the wire conditions, the density channel of a
basis state is the `dSem` semantics of the circuit, offset threaded.

★ Note what is NOT assumed: no `Gate` is named, no `c_equiv` is used, the gadget may contain
measurement-based uncomputation, and — since §7c — it may contain classical feed-forward whose body
moves amplitude. -/
theorem dFrag_channel_dSem (dim : Nat) (hd : 0 < dim) :
    ∀ c : Circ, dFrag c = true →
      ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat), dSafe dim off c env aenv →
        ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
          ∧ ∀ f : Nat → Bool,
              c_eval C (pureOf dim f) = pureOf dim (dSem aenv off c env f) := by
  intro c
  induction c with
  | skip =>
      intro _ aenv env off hs
      exact ⟨Com.cskip, rfl, fun f =>
        leaf_channel dim hd aenv Circ.skip rfl env off Gate.I rfl hs _ rfl f⟩
  | X q =>
      intro _ aenv env off hs
      refine ⟨Com.embedU (BaseUCom.X (off + q.eval env aenv)), rfl, fun f => ?_⟩
      exact leaf_channel dim hd aenv (Circ.X q) rfl env off (Gate.X (q.eval env aenv)) rfl hs _ rfl f
  | CX a b =>
      intro _ aenv env off hs
      obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)), rfl,
        fun f => ?_⟩
      refine leaf_channel dim hd aenv (Circ.CX a b) rfl env off
        (Gate.CX (a.eval env aenv) (b.eval env aenv)) rfl ?_ _ rfl f
      exact ⟨by omega, by omega, by omega⟩
  | CCX a b c =>
      intro _ aenv env off hs
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
      refine ⟨_, rfl, fun f => ?_⟩
      refine leaf_channel dim hd aenv (Circ.CCX a b c) rfl env off
        (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv)) rfl ?_ _ rfl f
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | Rz q k =>
      intro _ aenv env off hs
      refine ⟨Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
        (off + q.eval env aenv)), rfl, fun f => ?_⟩
      exact rz_channel_pureOf dim _ hs _ f
  | ctrl q bb ihb =>
      intro hfrag aenv env off hs
      cases bb
      case Rz t k =>
          obtain ⟨h1, h2, h3⟩ := hs
          refine ⟨Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
            (off + q.eval env aenv) (off + t.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))), rfl, fun f => ?_⟩
          exact cphase_channel_pureOf dim _ _ h1 h2 (by omega) _ f
      all_goals exact absurd hfrag (by simp [dFrag])
  | cif cc bb ihb =>
      -- ★★★★★ THE CONDITIONAL ARM.  `EGate` could not receive this; `dSem` can.
      -- Reuses `CircMeasuredRailBridge.cif_channel_pureOf`, which is already stated for a
      -- UNIVERSALLY QUANTIFIED body — the body may move amplitude.
      intro hfrag aenv env off hs
      obtain ⟨hc, hbs⟩ : cc.eval env aenv < dim ∧ dSafe dim off bb env aenv := hs
      obtain ⟨B, hB, hBv⟩ := ihb hfrag aenv env off hbs
      refine ⟨Com.meas (cc.eval env aenv) B Com.cskip, ?_, fun f => ?_⟩
      · show (match bb.toBaseCom aenv dim env off with
              | some b' => some (Com.meas (cc.eval env aenv) b' Com.cskip)
              | none => none) = _
        rw [hB]
      · obtain ⟨C, hC, hv⟩ :=
          cif_channel_pureOf dim aenv env off cc bb B hB hc f (dSem aenv off bb env f) (hBv f)
        rw [cif_toBaseCom dim aenv env off cc bb B hB] at hC
        rw [← Option.some.inj hC] at hv
        rw [hv]
        show _ = pureOf dim (if f (cc.eval env aenv) then dSem aenv off bb env f else f)
        rfl
  | seq a b iha ihb =>
      intro hfrag aenv env off hs
      cases hmz : isMz (Circ.seq a b) with
      | some q =>
          -- ⚠ `off = 0` COMES FROM `dSafe`, and it is forced: see `dSafe`'s docstring and §6c.
          have hcell : Circ.seq a b = Circ.mz q := isMz_eq_some hmz
          have h0 : (match isMz (Circ.seq a b) with
                  | some r => off = 0 ∧ off + r.eval env aenv < dim
                  | none =>
                    match isMx (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMxRz (Circ.seq a b) with
                      | some (r, P) =>
                          off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off P env aenv
                      | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
          rw [hmz] at h0
          obtain ⟨hoff, hj⟩ := h0
          subst hoff
          refine ⟨mzChan dim (q.eval env aenv),
            by rw [hcell]; exact mz_toBaseCom' dim aenv env q, fun f => ?_⟩
          rw [mzChan_pureOf dim _ (by omega) f, dSem_seq_isMz aenv env 0 hmz f, Nat.zero_add,
            update_eq_funUpdate]
      | none =>
      cases hmx : isMx (Circ.seq a b) with
      | some q =>
          have hcell : Circ.seq a b = Circ.seq (Circ.H q) (Circ.mz q) := isMx_eq_some hmx
          have h0 : (match isMz (Circ.seq a b) with
                  | some r => off = 0 ∧ off + r.eval env aenv < dim
                  | none =>
                    match isMx (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMxRz (Circ.seq a b) with
                      | some (r, P) =>
                          off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off P env aenv
                      | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
          rw [hmz, hmx] at h0
          obtain ⟨hoff, hj⟩ := h0
          subst hoff
          refine ⟨mxChanX dim (q.eval env aenv),
            by rw [hcell]; exact mxCell_toBaseCom dim aenv env q, fun f => ?_⟩
          rw [mxChanX_pureOf dim _ (by omega) f, dSem_seq_isMx aenv env 0 hmz hmx f, Nat.zero_add,
            update_eq_funUpdate]
      | none =>
      cases hmxrz : isMxRz (Circ.seq a b) with
      | some qP =>
          obtain ⟨q, P⟩ := qP
          have hcell : Circ.seq a b = mxRzCell q P := isMxRz_eq_some hmxrz
          have h0 : (match isMz (Circ.seq a b) with
                  | some r => off = 0 ∧ off + r.eval env aenv < dim
                  | none =>
                    match isMx (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMxRz (Circ.seq a b) with
                      | some (r, R) =>
                          off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                      | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
          rw [hmz, hmx, hmxrz] at h0
          obtain ⟨hoff, hbits⟩ := h0
          subst hoff
          have ha : a = Circ.H q := by
            have h' : Circ.seq a b
                = Circ.seq (Circ.H q)
                    (Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq P (Circ.X q)))) := hcell
            injection h'
          have hP : dPhase P = true := by
            have h : ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
              || (match isMxRz (Circ.seq a b) with | some (_, R) => dPhase R | none => false)
              || (dFrag a && dFrag b)) = true := hfrag
            rw [hmz, hmx, hmxrz] at h
            rcases (by simpa using h : dPhase P = true ∨ (dFrag a = true ∧ dFrag b = true)) with
              hL | hR
            · exact hL
            · rw [ha] at hR; exact absurd hR.1 (by simp [dFrag])
          have hq : q.eval env aenv < dim := by have := hbits.1; omega
          obtain ⟨C, hC, _⟩ :=
            mxRzCell_channel_pureOf dim aenv env q P hP hq hbits.2 (fun _ => false)
          refine ⟨C, by rw [hcell]; exact hC, fun f => ?_⟩
          obtain ⟨C2, hC2, hv2⟩ := mxRzCell_channel_pureOf dim aenv env q P hP hq hbits.2 f
          have hCC : C2 = C := by rw [hC2] at hC; exact Option.some.inj hC
          rw [← hCC, hv2, dSem_seq_isMxRz aenv env 0 hmz hmx hmxrz f, Nat.zero_add,
            update_eq_funUpdate]
      | none =>
          have hab : dFrag a = true ∧ dFrag b = true := by
            have h : ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
              || (match isMxRz (Circ.seq a b) with | some (_, R) => dPhase R | none => false)
              || (dFrag a && dFrag b)) = true := hfrag
            rw [hmz, hmx, hmxrz] at h
            simpa using h
          have hsab : dSafe dim off a env aenv ∧ dSafe dim off b env aenv := by
            have h0 : (match isMz (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMx (Circ.seq a b) with
                      | some r => off = 0 ∧ off + r.eval env aenv < dim
                      | none =>
                        match isMxRz (Circ.seq a b) with
                        | some (r, R) =>
                            off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                        | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
            rw [hmz, hmx, hmxrz] at h0; exact h0
          obtain ⟨A, hA, hAv⟩ := iha hab.1 aenv env off hsab.1
          obtain ⟨B, hB, hBv⟩ := ihb hab.2 aenv env off hsab.2
          refine ⟨Com.useq A B, ?_, fun f => ?_⟩
          · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y) | _, _ => none) = _
            rw [hA, hB]
          · rw [dSem_seq_none aenv env off hmz hmx hmxrz f]
            show c_eval B (c_eval A (pureOf dim f)) = _
            rw [hAv f, hBv _]
  | ite p x y ihx ihy =>
      intro hfrag aenv env off hs
      have hf := Bool.and_eq_true .. |>.mp hfrag
      have hs' : (if p.eval env aenv then dSafe dim off x env aenv else dSafe dim off y env aenv) :=
        hs
      by_cases hp : p.eval env aenv = true
      · rw [if_pos hp] at hs'
        obtain ⟨C, hC, hv⟩ := ihx hf.1 aenv env off hs'
        refine ⟨C, ?_, fun f => ?_⟩
        · show (if p.eval env aenv then x.toBaseCom aenv dim env off
                else y.toBaseCom aenv dim env off) = _
          rw [if_pos hp]; exact hC
        · rw [hv f]
          show _ = pureOf dim (if p.eval env aenv then dSem aenv off x env f
            else dSem aenv off y env f)
          rw [if_pos hp]
      · simp only [Bool.not_eq_true] at hp
        rw [hp] at hs'
        simp only [Bool.false_eq_true, if_false] at hs'
        obtain ⟨C, hC, hv⟩ := ihy hf.2 aenv env off hs'
        refine ⟨C, ?_, fun f => ?_⟩
        · show (if p.eval env aenv then x.toBaseCom aenv dim env off
                else y.toBaseCom aenv dim env off) = _
          rw [hp]; simpa using hC
        · rw [hv f]
          show _ = pureOf dim (if p.eval env aenv then dSem aenv off x env f
            else dSem aenv off y env f)
          rw [hp]; simp
  | forRange v lo hi b ih =>
      intro hfrag aenv env off hs
      obtain ⟨_, hcell⟩ := hs
      classical
      have hex : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
            = some ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip)
            ∧ ∀ g, c_eval ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD
                  Com.cskip) (pureOf dim g)
                = pureOf dim (dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) := by
        intro k hk
        obtain ⟨C, hC, hv⟩ := ih hfrag aenv ((v, lo.eval env aenv + k) :: env) off (hcell k hk)
        rw [hC]; exact ⟨rfl, hv⟩
      refine ⟨(List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => Com.useq a
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip))
        Com.cskip, ?_, fun f => ?_⟩
      · exact toBaseCom_forRange_foldl_mem dim aenv env off v lo hi b _ (fun k hk => (hex k hk).1)
      · exact foldl_useq_pureOf_mem dim _
          (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g)
          (List.range (hi.eval env aenv - lo.eval env aenv))
          (fun k hk g => (hex k (List.mem_range.mp hk)).2 g) Com.cskip f f rfl
  | forRangeDown v hi b ih =>
      -- ⚠ NOT a blocker, and measured: `powerProductRelease` — hence `lookupPP`, hence
      -- `gLoop3Step` — is a `forRangeDown`.  `toBaseCom` and `dSem` fold it identically (foldl over
      -- the REVERSED range), and membership is still `k < n`, so the rung stays BOUNDED.
      intro hfrag aenv env off hs
      obtain ⟨_, hcell⟩ := hs
      classical
      have hex : ∀ k, k < hi.eval env aenv →
          b.toBaseCom aenv dim ((v, k) :: env) off
            = some ((b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip)
            ∧ ∀ g, c_eval ((b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip) (pureOf dim g)
                = pureOf dim (dSem aenv off b ((v, k) :: env) g) := by
        intro k hk
        obtain ⟨C, hC, hv⟩ := ih hfrag aenv ((v, k) :: env) off (hcell k hk)
        rw [hC]; exact ⟨rfl, hv⟩
      refine ⟨((List.range (hi.eval env aenv)).reverse).foldl
        (fun a k => Com.useq a ((b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip))
        Com.cskip, ?_, fun f => ?_⟩
      · exact toBaseCom_forRangeDown_foldl_mem dim aenv env off v hi b _ (fun k hk => (hex k hk).1)
      · exact foldl_useq_pureOf_mem dim _
          (fun g k => dSem aenv off b ((v, k) :: env) g)
          ((List.range (hi.eval env aenv)).reverse)
          (fun k hk g => (hex k (List.mem_range.mp (List.mem_reverse.mp hk))).2 g) Com.cskip f f rfl
  | embed o b ih =>
      intro hfrag aenv env off hs
      obtain ⟨C, hC, hv⟩ := ih hfrag aenv env (off + o.eval env aenv) hs
      exact ⟨C, hC, fun f => hv f⟩
  | H _ | measure _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ =>
      intro hfrag; exact absurd hfrag (by simp [dFrag])

/-! ### §7g. ★★★★★ FULL COHERENCE ON THE REVERSIBLE SUB-FRAGMENT

Everything else in this module is `pureOf → pureOf` — the channel's computational-basis DIAGONAL.
§7g is the one place that is not, and it says exactly how far coherence survives.

★ On the REVERSIBLE sub-fragment the channel is CONJUGATION BY A SINGLE MATRIX, hence determined on
EVERY density matrix, not just the diagonal.  Off-diagonal entries, relative phases and
superpositions are all carried.

⚠ WHY THIS MATTERS FOR HOW THE REST OF THE MODULE IS READ.  It shows the diagonal-only caveat is NOT
a property of this column as a whole.  It enters at exactly one place: the `Com.meas` nodes that the
release cells lower to.  So "we only know the diagonal" is a statement about the MEASURED cells, and
`dRev` is the boundary. -/

/-- The reversible sub-fragment: `dFrag` minus every construct that lowers to a `Com.meas`.  ⚠ No
`.cif`, no bare `.measure`, no `.H` — and therefore none of the three release cells. -/
def dRev : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b => dRev a && dRev b
  | .ite _ a b => dRev a && dRev b
  | .forRange _ _ _ b => dRev b
  | .forRangeDown _ _ b => dRev b
  | .embed _ b => dRev b
  | _ => false

/-- A fold of conjugations is a conjugation. -/
theorem foldl_useq_conj (dim : Nat) (cell : Nat → BaseCom dim) (mat : Nat → Square dim) :
    ∀ (l : List Nat),
      (∀ k, k ∈ l → ∀ rho : DensityMat dim,
        c_eval (cell k) rho = mat k * rho * (mat k)ᴴ) →
      ∀ (acc : BaseCom dim) (Macc : Square dim),
        (∀ rho : DensityMat dim, c_eval acc rho = Macc * rho * Maccᴴ) →
        ∃ M : Square dim, ∀ rho : DensityMat dim,
          c_eval (l.foldl (fun a k => Com.useq a (cell k)) acc) rho = M * rho * Mᴴ := by
  intro l
  induction l with
  | nil => intro _ acc Macc hacc; exact ⟨Macc, hacc⟩
  | cons k ks ih =>
      intro hcell acc Macc hacc
      refine ih (fun j hj => hcell j (List.mem_cons_of_mem k hj))
        (Com.useq acc (cell k)) (mat k * Macc) (fun rho => ?_)
      show c_eval (cell k) (c_eval acc rho) = _
      rw [hacc rho, hcell k (List.mem_cons_self ..) _]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- ★★★★ **THE REVERSIBLE FRAGMENT'S CHANNEL HAS CONJUGATION FORM — ON THE FULL DENSITY MATRIX.**

Not `pureOf → pureOf`: this holds for EVERY `rho`.  The channel is a SINGLE Kraus operator, i.e. it
has no measurement branch — in contrast to the `Com.meas` nodes the release cells lower to.

⚠⚠ **WHAT THIS DOES NOT SAY, and an earlier docstring wrongly did.**  It does NOT say `M` is
UNITARY, and therefore does not by itself say "coherence is fully carried".  There is no wire
hypothesis here, and `uc_eval` is `0` on an out-of-range leaf (`pad_u`, and the `app3` arm is
literally `0`), so at e.g. `Circ.X (GExpr.lit 99)` with `dim = 4` this theorem is discharged with
`M = 0` — the zero map, which carries nothing.  `dRev_conjugation_can_be_degenerate` is the control.
⇒ To conclude coherence at a REAL layout, pair this with the wire conditions (`dSafe`), exactly as
every other theorem in this module does. -/
theorem dRev_channel_is_conjugation (dim : Nat) : ∀ c : Circ, dRev c = true →
    ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat),
      ∃ (C : BaseCom dim) (M : Square dim),
        c.toBaseCom aenv dim env off = some C
          ∧ ∀ rho : DensityMat dim, c_eval C rho = M * rho * Mᴴ := by
  classical
  intro c
  induction c with
  | skip =>
      intro _ aenv env off
      refine ⟨Com.cskip, 1, rfl, fun rho => ?_⟩
      show rho = _
      simp
  | X q =>
      intro _ aenv env off
      exact ⟨_, uc_eval (BaseUCom.X (off + q.eval env aenv) : BaseUCom dim), rfl, fun _ => rfl⟩
  | CX a b =>
      intro _ aenv env off
      exact ⟨_, uc_eval (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)
        : BaseUCom dim), rfl, fun _ => rfl⟩
  | CCX a b c =>
      intro _ aenv env off
      exact ⟨_, uc_eval (FormalRV.BQAlgo.Gate.toUCom dim
        (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv))),
        rfl, fun _ => rfl⟩
  | Rz q k =>
      intro _ aenv env off
      exact ⟨_, uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
        (off + q.eval env aenv) : BaseUCom dim), rfl, fun _ => rfl⟩
  | ctrl q bb ihb =>
      intro hrev aenv env off
      cases bb
      case Rz t k =>
          exact ⟨_, uc_eval (FormalRV.Framework.BaseUCom.controlled_Rz
            (off + q.eval env aenv) (off + t.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))) : BaseUCom dim), rfl, fun _ => rfl⟩
      all_goals exact absurd hrev (by simp [dRev])
  | seq a b iha ihb =>
      intro hrev aenv env off
      have h' := Bool.and_eq_true .. |>.mp hrev
      obtain ⟨A, MA, hA, hAv⟩ := iha h'.1 aenv env off
      obtain ⟨B, MB, hB, hBv⟩ := ihb h'.2 aenv env off
      refine ⟨Com.useq A B, MB * MA, ?_, fun rho => ?_⟩
      · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
          | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [hA, hB]
      · show c_eval B (c_eval A rho) = _
        rw [hAv rho, hBv _, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
  | ite p x y ihx ihy =>
      intro hrev aenv env off
      have h' := Bool.and_eq_true .. |>.mp hrev
      by_cases hp : p.eval env aenv = true
      · obtain ⟨C, M, hC, hv⟩ := ihx h'.1 aenv env off
        refine ⟨C, M, ?_, hv⟩
        show (if p.eval env aenv then x.toBaseCom aenv dim env off
              else y.toBaseCom aenv dim env off) = _
        rw [if_pos hp]; exact hC
      · simp only [Bool.not_eq_true] at hp
        obtain ⟨C, M, hC, hv⟩ := ihy h'.2 aenv env off
        refine ⟨C, M, ?_, hv⟩
        show (if p.eval env aenv then x.toBaseCom aenv dim env off
              else y.toBaseCom aenv dim env off) = _
        rw [hp]; simpa using hC
  | forRange v lo hi b ih =>
      intro hrev aenv env off
      have hk : ∀ k : Nat, ∃ (C : BaseCom dim) (M : Square dim),
          b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C
            ∧ ∀ rho : DensityMat dim, c_eval C rho = M * rho * Mᴴ :=
        fun k => ih hrev aenv ((v, lo.eval env aenv + k) :: env) off
      choose Ck Mk hCk hMk using hk
      obtain ⟨M, hM⟩ :=
        foldl_useq_conj dim Ck Mk (List.range (hi.eval env aenv - lo.eval env aenv))
          (fun k _ => hMk k) Com.cskip 1 (fun rho => by simp)
      exact ⟨_, M, toBaseCom_forRange_foldl_mem dim aenv env off v lo hi b Ck
        (fun k _ => hCk k), hM⟩
  | forRangeDown v hi b ih =>
      intro hrev aenv env off
      have hk : ∀ k : Nat, ∃ (C : BaseCom dim) (M : Square dim),
          b.toBaseCom aenv dim ((v, k) :: env) off = some C
            ∧ ∀ rho : DensityMat dim, c_eval C rho = M * rho * Mᴴ :=
        fun k => ih hrev aenv ((v, k) :: env) off
      choose Ck Mk hCk hMk using hk
      obtain ⟨M, hM⟩ :=
        foldl_useq_conj dim Ck Mk ((List.range (hi.eval env aenv)).reverse)
          (fun k _ => hMk k) Com.cskip 1 (fun rho => by simp)
      exact ⟨_, M, toBaseCom_forRangeDown_foldl_mem dim aenv env off v hi b Ck
        (fun k _ => hCk k), hM⟩
  | embed o b ih =>
      intro hrev aenv env off
      exact ih hrev aenv env (off + o.eval env aenv)
  | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ =>
      intro hrev; exact absurd hrev (by simp [dRev])

/-- The reversible fragment sits inside the measured one. -/
theorem dRev_dFrag : ∀ c : Circ, dRev c = true → dFrag c = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | Rz _ _ => intro _; rfl
  | ctrl _ bb _ =>
      cases bb
      case Rz _ _ => intro _; rfl
      all_goals intro h; exact absurd h (by simp [dRev])
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
        || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
        || (dFrag a && dFrag b)) = true
      rw [iha h'.1, ihb h'.2]; simp
  | ite _ x y ihx ihy =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dFrag x && dFrag y) = true
      rw [ihx h'.1, ihy h'.2]; rfl
  | forRange _ _ _ b ih | forRangeDown _ _ b ih | embed _ b ih => intro h; exact ih h
  | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ =>
      intro h; exact absurd h (by simp [dRev])

/-- ⚠★★★★ WHERE THE BOUNDARY ACTUALLY FALLS.  `dRev` refuses the three release cells — AND every
classical-feedback `.cif`, which `dFrag` accepts.

⚠⚠ CORRECTED: an earlier version of this claimed `dRev` refuses "the three release cells and
nothing else that `dFrag` accepts", and concluded the diagonal-only scope enters at exactly those
cells.  That was FALSE.  `dRev` has no `.cif` arm, so it also excludes the compute-bodied
conditionals of `gLoop4Step` / `gUnloop3Step` — which lower to `Com.meas` too.  The honest statement
is: conjugation form holds on the MEASUREMENT-FREE fragment; every `Com.meas` node is outside it,
whether it comes from a release cell or from a feed-forward conditional. -/
theorem dRev_refuses_measurement_and_feedforward (q : GExpr) :
    dRev (Circ.mz q) = false
    ∧ dRev (Circ.seq (Circ.H q) (Circ.mz q)) = false
    ∧ dRev (mxRzCell q (Circ.CZ (GExpr.lit 0) (GExpr.lit 1))) = false
    ∧ dRev (Circ.cif (GExpr.lit 5) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = true
    ∧ dRev (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ THE DEGENERACY CONTROL for `dRev_channel_is_conjugation`: without a wire bound the
witness matrix can be ZERO, so "conjugation form" is not on its own a coherence claim.  `uc_eval`'s
three-qubit arm is literally `0` (`UnitarySemantics.lean:410`), which exhibits it. -/
theorem dRev_conjugation_can_be_degenerate (dim : Nat) (rho : DensityMat dim) :
    (0 : Square dim) * rho * (0 : Square dim)ᴴ = 0 := by
  simp

/-! ## §9. THE PHASE LAYER SITS INSIDE THE FRAGMENT

Downstream of §8, so no circularity: these say the small language of §2 embeds in the big one. -/

/-- A phase circuit is in the measured fragment. -/
theorem dPhase_dFrag : ∀ c : Circ, dPhase c = true → dFrag c = true := by
  intro c
  induction c with
  | skip => intro _; rfl
  | Rz _ _ => intro _; rfl
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro _; rfl
      all_goals intro h; exact absurd h (by simp [dPhase])
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
        || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
        || (dFrag a && dFrag b)) = true
      rw [iha h'.1, ihb h'.2]
      simp
  | ite _ x y ihx ihy =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dFrag x && dFrag y) = true
      rw [ihx h'.1, ihy h'.2]; rfl
  | forRange _ _ _ b ih => intro h; exact ih h
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-- …and its wire conditions are the fragment's. -/
theorem pSafe_dSafe (dim : Nat) : ∀ (c : Circ), dPhase c = true →
    ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat),
      pSafe dim off c env aenv → dSafe dim off c env aenv := by
  intro c
  induction c with
  | skip => intro _ _ _ _ h; exact h
  | Rz _ _ => intro _ _ _ _ h; exact h
  | ctrl _ bb _ =>
      cases bb
      case Rz _ _ => intro _ _ _ _ h; exact h
      all_goals intro hp; exact absurd hp (by simp [dPhase])
  | seq a b iha ihb =>
      intro hp aenv env off hs
      have hp' := Bool.and_eq_true .. |>.mp hp
      obtain ⟨hsa, hsb⟩ : pSafe dim off a env aenv ∧ pSafe dim off b env aenv := hs
      have hmz : isMz (Circ.seq a b) = none := by
        cases a with
        | measure _ _ => exact absurd hp'.1 (by simp [dPhase])
        | _ => rfl
      have hmx : isMx (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd hp'.1 (by simp [dPhase])
        | _ => rfl
      have hmxrz : isMxRz (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd hp'.1 (by simp [dPhase])
        | _ => rfl
      show (match isMz (Circ.seq a b) with
            | some q => off = 0 ∧ off + q.eval env aenv < dim
            | none =>
              match isMx (Circ.seq a b) with
              | some q => off = 0 ∧ off + q.eval env aenv < dim
              | none =>
                match isMxRz (Circ.seq a b) with
                | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
                | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv)
      rw [hmz, hmx, hmxrz]
      exact ⟨iha hp'.1 aenv env off hsa, ihb hp'.2 aenv env off hsb⟩
  | ite p x y ihx ihy =>
      intro hp aenv env off hs
      have hp' := Bool.and_eq_true .. |>.mp hp
      have hs' : (if p.eval env aenv then pSafe dim off x env aenv
                  else pSafe dim off y env aenv) := hs
      show (if p.eval env aenv then dSafe dim off x env aenv else dSafe dim off y env aenv)
      by_cases hpe : p.eval env aenv = true
      · rw [if_pos hpe] at hs' ⊢; exact ihx hp'.1 aenv env off hs'
      · simp only [Bool.not_eq_true] at hpe
        rw [hpe] at hs' ⊢
        simp only [Bool.false_eq_true, if_false] at hs' ⊢
        exact ihy hp'.2 aenv env off hs'
  | forRange v lo hi b ih =>
      intro hp aenv env off hs
      obtain ⟨hd0, hcell⟩ := hs
      exact ⟨hd0, fun k hk => ih hp aenv _ off (hcell k hk)⟩
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro hp; exact absurd hp (by simp [dPhase])

/-- `dSem` sends a phase circuit to the identity — it erases every rotation. -/
theorem dPhase_dSem_id : ∀ c : Circ, dPhase c = true →
    ∀ (env : VarEnv) (aenv : ArrEnv) (off : Nat) (f : Nat → Bool),
      dSem aenv off c env f = f := by
  intro c
  induction c with
  | skip => intro _ env aenv off f; rfl
  | Rz _ _ => intro _ env aenv off f; rfl
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro _ env aenv off f; rfl
      all_goals intro h; exact absurd h (by simp [dPhase])
  | seq a b iha ihb =>
      intro h env aenv off f
      have h' := Bool.and_eq_true .. |>.mp h
      have hmz : isMz (Circ.seq a b) = none := by
        cases a with
        | measure _ _ => exact absurd h'.1 (by simp [dPhase])
        | _ => rfl
      have hmx : isMx (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd h'.1 (by simp [dPhase])
        | _ => rfl
      have hmxrz : isMxRz (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd h'.1 (by simp [dPhase])
        | _ => rfl
      rw [dSem_seq_none aenv env off hmz hmx hmxrz f, iha h'.1 env aenv off f,
        ihb h'.2 env aenv off f]
  | ite p x y ihx ihy =>
      intro h env aenv off f
      have h' := Bool.and_eq_true .. |>.mp h
      show (if p.eval env aenv then dSem aenv off x env f else dSem aenv off y env f) = f
      by_cases hp : p.eval env aenv = true
      · rw [if_pos hp]; exact ihx h'.1 env aenv off f
      · simp only [Bool.not_eq_true] at hp
        rw [hp]; simp only [Bool.false_eq_true, if_false]; exact ihy h'.2 env aenv off f
  | forRange v lo hi b ih =>
      intro h env aenv off f
      show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) f = f
      have hstep : ∀ (k : Nat) (g : Nat → Bool),
          dSem aenv off b ((v, lo.eval env aenv + k) :: env) g = g :=
        fun k g => ih h _ aenv off g
      have hall : ∀ (l : List Nat) (g : Nat → Bool),
          l.foldl (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) g = g := by
        intro l
        induction l with
        | nil => intro g; rfl
        | cons k ks ihl =>
            intro g
            show ks.foldl _ (dSem aenv off b _ g) = g
            rw [hstep k g]; exact ihl g
      exact hall _ _
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-- **★★★★★ A PHASE SUB-CIRCUIT'S CHANNEL, VIA THE FRAGMENT.**  The §4c statement recovered as a
corollary of §8, confirming the two routes agree.  ⚠ DIAGONAL ONLY. -/
theorem dPhase_channel_id (dim : Nat) (hd : 0 < dim) (c : Circ) (hp : dPhase c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : pSafe dim off c env aenv) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f) = pureOf dim f := by
  obtain ⟨C, hC, hv⟩ := dFrag_channel_dSem dim hd c (dPhase_dFrag c hp) aenv env off
    (pSafe_dSafe dim c hp aenv env off hs)
  exact ⟨C, hC, fun f => by rw [hv f, dPhase_dSem_id c hp env aenv off f]⟩

/-! ## §10. ⚠ CONTROLS — the guard is satisfiable, and each refusal is ATTRIBUTABLE -/

/-- POSITIVE: the shipped Z-basis release cell is in the fragment, at ∀ wire expression. -/
theorem dFrag_mz (q : GExpr) : dFrag (Circ.mz q) = true := by
  show ((isMz (Circ.mz q)).isSome || (isMx (Circ.mz q)).isSome
    || (match isMxRz (Circ.mz q) with | some (_, P) => dPhase P | none => false)
    || (dFrag (Circ.measure q q) && dFrag (Circ.cif q (Circ.X q)))) = true
  rw [isMz_mz]
  rfl

/-- ★★ The Z-basis cell's wire condition, packaged — the form a caller supplies.

⚠ CLAIM RESTATED: `off = 0` is now part of the obligation, because the release aliases its record
slot to its qubit and the lowering no longer shifts record slots (see `dSafe`'s docstring). -/
theorem dSafe_mz (dim off : Nat) (q : GExpr) (env : VarEnv) (aenv : ArrEnv) (hoff : off = 0)
    (h : off + q.eval env aenv < dim) : dSafe dim off (Circ.mz q) env aenv := by
  show (match isMz (Circ.mz q) with
        | some r => off = 0 ∧ off + r.eval env aenv < dim
        | none => _)
  rw [isMz_mz]
  exact ⟨hoff, h⟩

/-- POSITIVE: the X-basis release cell is in the fragment too, at ∀ wire expression. -/
theorem dFrag_mx (q : GExpr) : dFrag (Circ.seq (Circ.H q) (Circ.mz q)) = true := by
  show ((isMz (Circ.seq (Circ.H q) (Circ.mz q))).isSome
    || (isMx (Circ.seq (Circ.H q) (Circ.mz q))).isSome
    || (match isMxRz (Circ.seq (Circ.H q) (Circ.mz q)) with
        | some (_, P) => dPhase P | none => false)
    || (dFrag (Circ.H q) && dFrag (Circ.mz q))) = true
  rw [isMx_mx]
  rfl

/-- ★★ The X-basis cell's wire condition, packaged.  ⚠ CLAIM RESTATED with `off = 0`; here the
restriction is not merely a relabelling — at `off ≠ 0` the cell's output is a genuine MIXTURE (§6c
note 2). -/
theorem dSafe_mx (dim off : Nat) (q : GExpr) (env : VarEnv) (aenv : ArrEnv) (hoff : off = 0)
    (h : off + q.eval env aenv < dim) :
    dSafe dim off (Circ.seq (Circ.H q) (Circ.mz q)) env aenv := by
  show (match isMz (Circ.seq (Circ.H q) (Circ.mz q)) with
        | some r => off = 0 ∧ off + r.eval env aenv < dim
        | none =>
          match isMx (Circ.seq (Circ.H q) (Circ.mz q)) with
          | some r => off = 0 ∧ off + r.eval env aenv < dim
          | none => _)
  rw [show isMz (Circ.seq (Circ.H q) (Circ.mz q)) = none from rfl, isMx_mx]
  exact ⟨hoff, h⟩

/-- ★★★★★ POSITIVE: the paper's `mx_rz` cell is in the fragment, at ∀ wire expression and ∀ phase
fixup.  This is the cell `mzPeep?` — hence `toEGate` — cannot see. -/
theorem dFrag_mxRz (q : GExpr) (P : Circ) (hP : dPhase P = true) :
    dFrag (mxRzCell q P) = true := by
  show ((isMz (mxRzCell q P)).isSome || (isMx (mxRzCell q P)).isSome
    || (match isMxRz (mxRzCell q P) with | some (_, R) => dPhase R | none => false)
    || (dFrag (Circ.H q) && dFrag (Circ.seq (Circ.measure q q)
          (Circ.cif q (Circ.seq P (Circ.X q)))))) = true
  rw [isMz_none_of_mxRzCell, isMx_none_of_mxRzCell, isMxRz_mxRzCell]
  simp [hP]

/-- ★★ …and its wire condition, packaged.  ⚠ CLAIM RESTATED with `off = 0` (§6c note 2). -/
theorem dSafe_mxRz (dim off : Nat) (q : GExpr) (P : Circ) (env : VarEnv) (aenv : ArrEnv)
    (hoff : off = 0) (h : off + q.eval env aenv < dim) (hPs : pSafe dim off P env aenv) :
    dSafe dim off (mxRzCell q P) env aenv := by
  show (match isMz (mxRzCell q P) with
        | some r => off = 0 ∧ off + r.eval env aenv < dim
        | none =>
          match isMx (mxRzCell q P) with
          | some r => off = 0 ∧ off + r.eval env aenv < dim
          | none =>
            match isMxRz (mxRzCell q P) with
            | some (r, R) => off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
            | none => _)
  rw [isMz_none_of_mxRzCell, isMx_none_of_mxRzCell, isMxRz_mxRzCell]
  exact ⟨hoff, h, hPs⟩

/-- ⚠★★★★★ NEGATIVE #1, ATTRIBUTABLE TO `isMz`'s NARROWNESS — and the sharpest control in this
module.  A peephole whose classical slot DIFFERS from the measured wire passes `mzFragment`, because
`mzPeep?` accepts it and the DENOTE rail is right to.  `dFrag` refuses it, because on the density
rail `Circ.cif` branches on the QUANTUM wire, so this circuit measures wire 0 and then conditions on
wire 1 — not a reset of anything. -/
theorem dFrag_refuses_crossed_peephole :
    mzFragment (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
      (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0)))) = true
    ∧ dFrag (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
      (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0)))) = false :=
  ⟨rfl, rfl⟩

/-- ⚠★★★★★ NEGATIVE #2, ATTRIBUTABLE TO `isMxRz`'s four index checks: the same crossing, one level
up, inside an `mx_rz` cell.  Measured on wire 0, conditioned on wire 1 ⇒ REFUSED, and it fails at
the recogniser rather than anywhere downstream. -/
theorem isMxRz_refuses_crossed_cell :
    isMxRz (mxRzCell (GExpr.lit 0) (Circ.CZ (GExpr.lit 2) (GExpr.lit 3)))
        = some ((GExpr.lit 0), Circ.CZ (GExpr.lit 2) (GExpr.lit 3))
    ∧ isMxRz (Circ.seq (Circ.H (GExpr.lit 0))
      (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 0))
        (Circ.cif (GExpr.lit 1)
          (Circ.seq (Circ.CZ (GExpr.lit 2) (GExpr.lit 3)) (Circ.X (GExpr.lit 0)))))) = none :=
  ⟨isMxRz_mxRzCell _ _, rfl⟩

/-- ★★★★★ POSITIVE #4 — **THE CONDITIONAL ARM, AT BOTH BODY KINDS.**  A `cif` whose body is a
PHASE network is in the fragment (that is `ventPhaseup`'s case, where both rails are the identity on
the diagonal), and so is a `cif` whose body MOVES AMPLITUDE (that is `gLoop4Step`'s and
`gUnloop3Step`'s case, where `dSem` genuinely branches).

⚠ The second conjunct is what CHANGED when `dEGate` was replaced by `dSem` (§7c).  Under the old
`EGate`-valued carrier it was `false`, and it HAD to be: `EGate` has no conditional constructor, so
admitting a compute body would have claimed the channel runs nothing while it runs the body. -/
theorem dFrag_accepts_cif :
    dFrag (Circ.cif (GExpr.lit 5) (Circ.CZ (GExpr.lit 0) (GExpr.lit 1))) = true
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.X (GExpr.lit 0))) = true
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = true :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★ NEGATIVE #3, ATTRIBUTABLE TO THE BODY — the conditional arm is not a blanket amnesty.
A `cif` whose BODY leaves the fragment is still refused, so `dFrag` cannot launder an `H`, a bare
`measure`, or an un-inlined `call` by wrapping it in a conditional. -/
theorem dFrag_refuses_cif_with_bad_body :
    dFrag (Circ.cif (GExpr.lit 5) (Circ.H (GExpr.lit 0))) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.call "anything" [] MapExpr.idM)) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.measure (GExpr.lit 0) (GExpr.lit 0))) = false :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠★★★ …and the conditional's GUARD WIRE carries a real obligation: `dSafe` bounds it, so a
`cif` reading a wire off the end of the device is refused. -/
theorem dSafe_cif_bounds_the_guard_wire :
    ¬ dSafe 4 0 (Circ.cif (GExpr.lit 5) (Circ.X (GExpr.lit 0))) [] [] := by
  rintro ⟨h, -⟩
  have h5 : (5 : Nat) < 4 := h
  omega

/-- ★★★ `Circ.Rz` IS IN THE FRAGMENT.  ⚠ CORRECTION to an earlier reading of this column: no
`rzFree` guard is required.  The two rails really do disagree on `Rz` as TERMS, but the disagreement
is a unit-modulus phase, and the `pureOf` column cannot see it (§4b). -/
theorem dFrag_accepts_rz : dFrag (Circ.Rz (GExpr.lit 0) (GExpr.lit 1)) = true := rfl

/-- ⚠★★ NEGATIVE #4 — a BARE `.H` is refused, so the fragment cannot silently absorb a Hadamard
outside a recognised X-basis cell. -/
theorem dFrag_refuses_h : dFrag (Circ.H (GExpr.lit 0)) = false := rfl

/-- ⚠★★ NEGATIVE #5 — `forRangeH` is still refused, and that is a MEASURED choice, not an oversight:
no gadget in the frozen `envD` reachable from `gLoop3Step` / `gLoop4Step` / `gUnloop3Step` contains
one.  `forRangeDown` IS admitted because `powerProductRelease` uses it.  Admitting `forRangeH` needs
`foldr` twins of `toBaseCom_foldl_mem` and `foldl_useq_pureOf_mem`, which nothing currently pays
for. -/
theorem dFrag_refuses_forRangeH :
    dFrag (Circ.forRangeH "k" (GExpr.lit 0) (GExpr.lit 3) (Circ.X (GExpr.lit 0))) = false := rfl

/-- ⚠★★ NOT VACUOUS — a real two-gate phase network is in `dPhase`, and `.ite` (the arm the vent's
`maskedPhaseFlips` needs) is exercised. -/
theorem dPhase_inhabited :
    dPhase (Circ.seq (Circ.Rz (GExpr.lit 0) (GExpr.lit 2))
      (Circ.ctrl (GExpr.lit 0) (Circ.Rz (GExpr.lit 1) (GExpr.lit 3)))) = true
    ∧ dPhase (Circ.forRange "mL" (GExpr.lit 0) (GExpr.lit 4)
        (Circ.ite (GPred.testBit (GExpr.lit 3) (GExpr.lit 1))
          (Circ.CZ (GExpr.lit 0) (GExpr.lit 1)) Circ.skip)) = true :=
  ⟨rfl, rfl⟩

/-- ⚠★★ …and it REFUSES anything that moves amplitude between basis states, which is what makes
`pSafe_channel_id` a real constraint rather than a restatement. -/
theorem dPhase_refuses_x : dPhase (Circ.X (GExpr.lit 0)) = false := rfl

theorem dPhase_refuses_h : dPhase (Circ.H (GExpr.lit 0)) = false := rfl

/-! ## §11. ★★★★ THE RULE FIRES ON A REAL COMPOSITE

`gidneyModAddSub` (`gLoop3Step` limb 4) has the shape *reversible cascade ; loop of release cells ;
reversible tail*, at an `embed` offset.  §11 runs the rule on exactly that shape, so the theorem is
exercised rather than merely stated.  `demoMxRzGadget` does the same for the `mx_rz` column: a
`forRangeDown` of `mx_rz` cells, which is `powerProductRelease`'s shape. -/

/-- A release loop over a stride-2 band, sitting inside an `embed`, after a CX — limb 4's shape. -/
def demoGadget : Circ :=
  Circ.embed (GExpr.var "base")
    (Circ.seq (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
      (Circ.forRange "k" (GExpr.lit 0) (GExpr.lit 3)
        (Circ.mz (GExpr.mul (GExpr.lit 2) (GExpr.var "k")))))

theorem demoGadget_dFrag : dFrag demoGadget = true := by
  show (dFrag (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
    && dFrag (Circ.mz (GExpr.mul (GExpr.lit 2) (GExpr.var "k")))) = true
  rw [dFrag_mz]
  rfl

/-- ⚠★★★ **THE BAND IS AT 0, AND IT CANNOT BE ANYWHERE ELSE — THAT IS THE FINDING.**

    This used to read `[("base", 8)]`, and it was true while `Circ.toBaseCom` DISCARDED the record
    index: `Circ.mz q = measure q q ⨾ cif q (X q)` measured and re-measured the same shifted wire,
    so the cell survived any placement.  The lowering now honours the record index and does NOT
    shift it by `off` (matching `Circ.runAt`), so inside `embed 8` the cell measures QUBIT `8 + q`
    and writes RECORD SLOT `q` — two different wires — and the release no longer closes.
    `dSafe_mz`'s `hoff : off = 0` is exactly that restriction, and it is why the band moved.

    ★ THE PLACED RELEASE IS `Circ.mzInto q rec`, whose channel holds at ∀ offset
    (`CircMeasuredRailBridge.mzInto_channel_pureOf`): naming the record separately is what lets it
    be placed.  `demoGadget_dSafe_refuses_a_placed_band` below pins the refusal, attributably. -/
theorem demoGadget_dSafe : dSafe 32 0 demoGadget [("base", 0)] [] := by
  show dSafe 32 (0 + 0) (Circ.seq (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
      (Circ.forRange "k" (GExpr.lit 0) (GExpr.lit 3)
        (Circ.mz (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))))) [("base", 0)] []
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · show 0 + 0 + 0 < 32 ∧ 0 + 0 + 1 < 32 ∧ (0 : Nat) ≠ 1
    exact ⟨by omega, by omega, by omega⟩
  · omega
  · refine dSafe_mz 32 (0 + 0) _ _ _ rfl ?_
    have hk3 : k < 3 := hk
    show 0 + 0 + 2 * (0 + k) < 32
    omega

/-- ★★ **THE ATTRIBUTABLE REFUSAL.**  Same gadget, same device, band moved off zero — and the
    obligation is now unsatisfiable, for the ONE reason above.  Without this the `base = 0` in
    `demoGadget_dSafe` reads as an arbitrary choice rather than the only admissible one. -/
theorem demoGadget_dSafe_refuses_a_placed_band :
    ¬ dSafe 32 0 demoGadget [("base", 8)] [] := by
  intro h
  obtain ⟨-, -, hk⟩ := h
  -- the loop cell's `dSafe` carries `off = 0` (`dSafe_mz`'s `hoff`), and here `off` is `0 + 8`
  have h0 := (hk 0 (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])).1
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] at h0

/-- **★★★★ THE ENGINE, EXERCISED.**  A measured composite gadget's density channel, obtained from
the general rule with no gadget-specific argument. -/
theorem demoGadget_channel (f : Nat → Bool) :
    ∃ C : BaseCom 32, demoGadget.toBaseCom [] 32 [("base", 0)] 0 = some C
      ∧ c_eval C (pureOf 32 f) = pureOf 32 (dSem [] 0 demoGadget [("base", 0)] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem 32 (by omega) demoGadget demoGadget_dFrag [] [("base", 0)] 0
      demoGadget_dSafe
  exact ⟨C, hC, hv f⟩

/-- ★★★★★ `powerProductRelease`'s SHAPE: a `forRangeDown` of `mx_rz` cells with a `CZ` fixup — the
two constructs this session added, in the arrangement the frozen gadget actually uses. -/
def demoMxRzGadget : Circ :=
  Circ.forRangeDown "i" (GExpr.lit 3)
    (mxRzCell (GExpr.add (GExpr.lit 8) (GExpr.var "i"))
      (Circ.CZ (GExpr.lit 0) (GExpr.add (GExpr.lit 1) (GExpr.var "i"))))

theorem demoMxRzGadget_dFrag : dFrag demoMxRzGadget = true :=
  dFrag_mxRz _ _ rfl

/-- ⚠★★ The wire conditions at a real layout.  ATTRIBUTABLE: the fixup's control and target must
DIFFER, so the `CZ` is `CZ 0 (1+i)` and not `CZ 0 i` — the loop index reaches `0`, and at `CZ 0 i`
this obligation is FALSE at `i = 0`.  That is the branch a bad layout is caught in;
`demoMxRzGadget_dSafe_refuses_aliased_fixup` pins it. -/
theorem demoMxRzGadget_dSafe : dSafe 32 0 demoMxRzGadget [] [] := by
  refine ⟨by omega, fun k hk => ?_⟩
  have hk3 : k < 3 := hk
  refine dSafe_mxRz 32 0 _ _ _ _ rfl ?_ ?_
  · show 0 + (8 + k) < 32; omega
  · show 0 + 0 < 32 ∧ 0 + (1 + k) < 32 ∧ (0 : Nat) ≠ 1 + k
    exact ⟨by omega, by omega, by omega⟩

/-- ⚠★★★★ THE NEGATIVE CONTROL FOR THE ABOVE, failing for the RIGHT reason: with the fixup aliased
to the loop index (`CZ 0 i`), `pSafe`'s distinctness clause is unsatisfiable at `i = 0`.  So
`dSafe`'s phase-fixup obligation is a real constraint on the layout, not a formality. -/
theorem demoMxRzGadget_dSafe_refuses_aliased_fixup :
    ¬ pSafe 32 0 (Circ.CZ (GExpr.lit 0) (GExpr.var "i")) [("i", 0)] [] := by
  rintro ⟨-, -, h⟩
  exact absurd rfl h

/-- **★★★★ THE `mx_rz` COLUMN, EXERCISED.** -/
theorem demoMxRzGadget_channel (f : Nat → Bool) :
    ∃ C : BaseCom 32, demoMxRzGadget.toBaseCom [] 32 [] 0 = some C
      ∧ c_eval C (pureOf 32 f) = pureOf 32 (dSem [] 0 demoMxRzGadget [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem 32 (by omega) demoMxRzGadget demoMxRzGadget_dFrag [] [] 0
      demoMxRzGadget_dSafe
  exact ⟨C, hC, hv f⟩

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
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.egate_applyNat_foldl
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
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.update_eq_funUpdate
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.cifPhase_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.meas_body_swap
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.mxOnBranch
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.mxRzCell_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.pSafeB_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_of_dSafeB
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.not_dSafe_of_dSafeB
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_skip_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_X_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_CX_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_CCX_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_Rz_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_cphase_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_CZ_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_embed_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_ite_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_ite_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_cif_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_seq_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_seq_elim
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_forRange_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_forRangeDown_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_skip
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_X
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_CX
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_CCX
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_Rz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_cphase
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_CZ
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_embed_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_forRange_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_forRangeDown_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_cif_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_ite_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_seq_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons_of_avoids
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons2_of_avoids
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.avoids_is_a_real_condition
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_isMz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_isMx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_isMxRz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_none
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_channel_dSem
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.pSafe_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_dSem_id
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_channel_id
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_mx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_mx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_mxRz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_mxRz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_crossed_peephole
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMxRz_refuses_crossed_cell
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_accepts_cif
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_cif_with_bad_body
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_cif_bounds_the_guard_wire
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_accepts_rz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_h
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_forRangeH
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_refuses_x
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_refuses_h
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoGadget_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoGadget_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoGadget_channel
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_dSafe_refuses_aliased_fixup
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_channel
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.foldl_useq_conj
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_channel_is_conjugation
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_refuses_measurement_and_feedforward
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_conjugation_can_be_degenerate
