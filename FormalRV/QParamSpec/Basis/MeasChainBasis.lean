import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Verifier.ProofGate

/-!
# Composition primitives for measuring callees

This module provides the rail for composing callees that measure, which the pair-channel rules of
`SpecTripleCallFrame` cannot handle because a measurement maps a coherence to a mixture. It defines the
record-band mixture `bandMix`, the bit actions `Frames` that are blind at and above a wire, and the
`BaseCom`-level mixture ledger `MxLC` with its composition `MxLC_seq'`. `MxL_push` pushes a channel
through a band, and `specTriple_of_writer_support` drives a non-relabelling row.

Every composition rule of `SpecTripleCallFrame` takes an `IsPairChannel dim C π` hypothesis,
`c_eval C (outerOf dim f g) = outerOf dim (π f) (π g)` for all `f`, `g`. A pair channel maps a
coherence to a coherence, so those rules compose unitary callees only, and measurement-based
uncomputation (the GE2021 unlookup, the Gidney carry-free adder) is out of their reach. A measuring
callee satisfies instead `MxLC dim base k C F`: `C` sends `pureOf f` to the `2^k`-fold record band
`bandMix dim base k (F f)` whenever the band starts clean.

This module holds the gadget-free primitives on the rail, since `FormalRV/Examples/MeasAdder/`
imports the rail and cannot be imported back. The `Circ`-level ledger `MxL` and every fact that
names a MeasAdder gadget stay in that example.

Two `pureOf`s are in use, `CircTwoRailBridge.pureOf` and `BasisRail.pureOf`, both
`f_to_vec dim f * (f_to_vec dim f)ᴴ` and definitionally equal. Each statement keeps its spelling so
that existing rewrites match syntactically: `bandMix` and the two pushes use
`CircTwoRailBridge.pureOf`, while `MxLC` and the row driver use `BasisRail.pureOf`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisMeasChain

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail (pureOf)
open Matrix

/-! ## §1 `bandMix` — the record band

`bandMix dim cb m g` is the `2^m`-fold, properly normalised mixture over the outcomes of the `m`
record slots `[cb, cb+m)`, on top of the core assignment `g`.  It depends on the program through
`cb` and `m` only: its recursion generates all `2^m` assignments of that slot set with equal
weight, so it is a symmetric function of the set and says nothing about which release wrote which
slot.  The corollary is worth stating plainly: nothing in this definition pins which outcome
lands in which slot; if that is wanted it is a new clause. -/

/-- The record band: `m` clean slots at `cb`, mixed. -/
noncomputable def bandMix (dim cb : Nat) : Nat → (Nat → Bool) → DensityMat dim
  | 0,   g => FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim g
  | m+1, g => ((1 : ℂ) / 2) • (bandMix dim cb m g + bandMix dim cb m (update g (cb + m) true))

/-- At zero releases the mixture is the pure state, so a pure ledger is the `m = 0` instance of
a mixture ledger and nothing has been traded away. -/
theorem bandMix_zero (dim cb : Nat) (g : Nat → Bool) :
    bandMix dim cb 0 g = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim g := rfl

/-- **The band peels from the bottom too, at *every* width.**

`bandMix` is defined peeling the top slot `cb + m`.  This says the bottom slot `cb` may be peeled
instead, re-basing the residual band to `[cb+1, cb+1+m)`, and the two land on the same matrix.
∀ `m`, ∀ `g`, ∀ `cb`, ∀ `dim` — no width instantiated, nothing decided.

**This is the order-blindness statement.**  A measuring program's release order is not the
definition's peel order: a reverse sweep that allocates record slots in time order writes the
bottom slot first and the top slot last, while `bandMix` peels the top first.  This lemma is
exactly what lets the ledger be composed in the PROGRAM's direction — it carries `MxL_push'` and
hence `MxLC_seq'`, the ascending composition rule ("first in time writes the bottom slots").  ⇒ the
descending rule and the ascending rule have the same conclusion; that identity is the
order-blindness, and it is proved parametrically rather than asserted in a docstring. -/
theorem bandMix_succ_low (dim cb : Nat) :
    ∀ (m : Nat) (g : Nat → Bool),
      bandMix dim cb (m + 1) g
        = ((1 : ℂ) / 2) • (bandMix dim (cb + 1) m g
            + bandMix dim (cb + 1) m (update g cb true)) := by
  intro m
  induction m with
  | zero => intro g; rfl
  | succ m ih =>
      intro g
      have hb : cb + (m + 1) = cb + 1 + m := by omega
      have hu : update (update g (cb + (m + 1)) true) cb true
          = update (update g cb true) (cb + 1 + m) true := by
        rw [hb]; exact update_comm g (cb + 1 + m) cb true true (by omega)
      show ((1 : ℂ) / 2) • (bandMix dim cb (m + 1) g
          + bandMix dim cb (m + 1) (update g (cb + (m + 1)) true)) = _
      rw [ih g, ih (update g (cb + (m + 1)) true), hu, hb]
      show _ = ((1 : ℂ) / 2) • (((1 : ℂ) / 2) • (bandMix dim (cb + 1) m g
            + bandMix dim (cb + 1) m (update g (cb + 1 + m) true))
          + ((1 : ℂ) / 2) • (bandMix dim (cb + 1) m (update g cb true)
            + bandMix dim (cb + 1) m (update (update g cb true) (cb + 1 + m) true)))
      simp only [smul_add]
      abel

/-! ## §2 `bandMix` is Hermitian and lives under any projector that only reads below the band -/

theorem bandMix_conjT (dim cb : Nat) : ∀ (m : Nat) (g : BasisFn),
    (bandMix dim cb m g)ᴴ = bandMix dim cb m g := by
  intro m
  induction m with
  | zero => intro g; exact outer_conjTranspose _
  | succ m ih =>
      intro g
      have hs : star ((1:ℂ)/2) = ((1:ℂ)/2) := by simp
      show (((1:ℂ)/2) • (bandMix dim cb m g + bandMix dim cb m (update g (cb+m) true)))ᴴ = _
      rw [Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_add, ih g,
        ih (update g (cb+m) true)]
      rfl

theorem bandMix_support (dim cb : Nat) (P : DensityMat dim) : ∀ (m : Nat) (g : BasisFn),
    (∀ h : BasisFn, (∀ k, k < cb → h k = g k) → P * pureOf dim h = pureOf dim h) →
      P * bandMix dim cb m g = bandMix dim cb m g := by
  intro m
  induction m with
  | zero => intro g hg; exact hg g (fun _ _ => rfl)
  | succ m ih =>
      intro g hg
      show P * (((1:ℂ)/2) • (bandMix dim cb m g + bandMix dim cb m (update g (cb+m) true))) = _
      rw [Matrix.mul_smul, Matrix.mul_add, ih g hg,
        ih (update g (cb+m) true) (fun h hh => hg h (fun k hk => by
          rw [hh k hk, update_neq g (cb+m) k true (by omega)]))]
      rfl

/-! ## §3 `Frames` — a bit-action that is blind at and above a wire

The wire arguments of `Frames_comp` are explicit on purpose.  `fun f => ?G (?F f)` is not a
higher-order pattern, so with them implicit Lean solves `?G := the whole thing`, `?F := id` and
the "proof" ends up being about a different pair of maps than the one written. -/

/-- **`F` is blind at and above `B`.**  It neither writes nor reads any wire `≥ B`.  One
predicate for both halves: `Frames_fixes` gets "does not read" out of "does not write" by taking
the written value to be the value already there. -/
def Frames (B : Nat) (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ (g : Nat → Bool) (s : Nat) (b : Bool), B ≤ s → F (update g s b) = update (F g) s b

theorem Frames_fixes {B : Nat} {F : (Nat → Bool) → (Nat → Bool)} (h : Frames B F)
    (g : Nat → Bool) (s : Nat) (hs : B ≤ s) : F g s = g s := by
  have h1 := h g s (g s) hs
  rw [update_self] at h1
  have h2 := congrFun h1 s
  rwa [update_eq] at h2

theorem Frames_mono {B B' : Nat} {F : (Nat → Bool) → (Nat → Bool)} (h : Frames B F)
    (hle : B ≤ B') : Frames B' F := fun g s b hs => h g s b (Nat.le_trans hle hs)

theorem Frames_id (B : Nat) : Frames B (fun f => f) := fun _ _ _ _ => rfl

theorem Frames_comp (B : Nat) (F G : (Nat → Bool) → (Nat → Bool))
    (hF : Frames B F) (hG : Frames B G) : Frames B (fun f => G (F f)) := by
  intro g s b hs
  show G (F (update g s b)) = _
  rw [hF g s b hs, hG (F g) s b hs]

/-! ## §4 Pushing a channel through a band — both directions -/

/-- **The step that makes the ledger compose (descending).**  Push a channel that writes
the bottom `m` slots through a mixture already spread over the top `k` slots.  The whole proof
is superoperator linearity (`c_eval_add` / `c_eval_smul`) plus `hFb` — and `hFb` is where the
"record base is above everything the data touches" side condition is spent: the later channel must
move the top slots along unchanged. -/
theorem MxL_push {dim : Nat} (base m : Nat) (B : BaseCom dim)
    (Fb : (Nat → Bool) → (Nat → Bool))
    (hB : ∀ h : Nat → Bool, (∀ i, i < m → h (base + i) = false) →
        c_eval B (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim h)
          = bandMix dim base m (Fb h))
    (hFb : Frames (base + m) Fb) :
    ∀ (k : Nat) (g : Nat → Bool), (∀ i, i < m → g (base + i) = false) →
      c_eval B (bandMix dim (base + m) k g) = bandMix dim base (m + k) (Fb g) := by
  intro k
  induction k with
  | zero => intro g hg; exact hB g hg
  | succ k ih =>
      intro g hg
      show c_eval B (((1 : ℂ) / 2) • (bandMix dim (base + m) k g
          + bandMix dim (base + m) k (update g (base + m + k) true))) = _
      rw [c_eval_smul, c_eval_add, ih g hg,
        ih (update g (base + m + k) true)
          (fun i hi => by
            rw [update_neq g (base + m + k) (base + i) true (by omega)]; exact hg i hi),
        hFb g (base + m + k) true (by omega)]
      show _ = ((1 : ℂ) / 2) • (bandMix dim base (m + k) (Fb g)
          + bandMix dim base (m + k) (update (Fb g) (base + (m + k)) true))
      rw [show base + (m + k) = base + m + k from by omega]

/-- **The ascending push — the one a time-ordered release sweep needs.**  Push a channel
`B` that writes the top `k` slots `[T, T+k)` through a mixture already spread over the bottom `m`
slots `[base, base+m)`, where `base + m = T`.

**This is not `MxL_push` with the arguments swapped, and three inductions fail before this one.**
`bandMix` is defined peeling the top slot, so pushing through a bottom-indexed mixture cannot peel
where the definition does.  Inducting on `m` peeling the top of the lower band leaves an interior
hole; inducting on `k` changes `hB`'s shape because `hB` is indexed by `k` and the circuit `B` is
fixed.  What works is `bandMix_succ_low`: peel the bottom slot `base`, re-base the residual band to
`base+1`, and induct on `m` with the top base `T` held fixed — the step goes `(base, m+1) →
(base+1, m)` and `(base+1) + m = base + (m+1) = T`, so `hB` never moves.  `hFb` is spent exactly
once, to commute `Fb` past the bottom-slot write. -/
theorem MxL_push' {dim : Nat} (Bw T k : Nat) (Bc : BaseCom dim)
    (Fb : (Nat → Bool) → (Nat → Bool))
    (hB : ∀ h : Nat → Bool, (∀ i, i < k → h (T + i) = false) →
        c_eval Bc (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim h)
          = bandMix dim T k (Fb h))
    (hFb : Frames Bw Fb) :
    ∀ (m base : Nat), base + m = T → Bw ≤ base →
      ∀ g : Nat → Bool, (∀ i, i < k → g (T + i) = false) →
        c_eval Bc (bandMix dim base m g) = bandMix dim base (m + k) (Fb g) := by
  intro m
  induction m with
  | zero =>
      intro base hT _ g hg
      have hbT : base = T := by omega
      subst hbT
      show c_eval Bc (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim g)
        = bandMix dim base (0 + k) (Fb g)
      rw [Nat.zero_add]
      exact hB g hg
  | succ m ih =>
      intro base hT hBw g hg
      have hg' : ∀ i, i < k → update g base true (T + i) = false := fun i hi => by
        rw [update_neq g base (T + i) true (by omega)]; exact hg i hi
      rw [bandMix_succ_low dim base m g, c_eval_smul, c_eval_add,
        ih (base + 1) (by omega) (by omega) g hg,
        ih (base + 1) (by omega) (by omega) (update g base true) hg',
        hFb g base true (by omega),
        show m + 1 + k = (m + k) + 1 from by omega,
        bandMix_succ_low dim base (m + k) (Fb g)]

/-! ## §5 `MxLC` — the `BaseCom`-level mixture ledger, and R2

This is the rule the `hpair` table cannot state.  `MxLC dim base k C F` is what a measuring
callee satisfies: on a clean record band it maps a pure basis state to the band mixture over the
core `F f`.  `MxLC_seq'` composes two such callees; `MxLC_pure_seq` composes a unitary prefix with
a measuring tail.  Neither asks for `IsPairChannel`, and neither can be derived from it. -/

/-- `C` sends `pureOf f` to the `k`-slot record band at `base` over the core `F f`, whenever the
band starts clean. -/
def MxLC (dim base k : Nat) (C : BaseCom dim) (F : BasisFn → BasisFn) : Prop :=
  ∀ f : BasisFn, (∀ i, i < k → f (base + i) = false) →
    c_eval C (pureOf dim f) = bandMix dim base k (F f)

/-- **R2 — two measuring callees compose.**  `A` runs first and writes the bottom `m`
slots `[base, base+m)`; `B` runs second and writes the top `k` slots `[base+m, base+m+k)`.
Together they write `[base, base+N)` with the composed bit action.  Both actions must be blind at
and above `Bw ≤ base`.

`N` is a separate argument with `hN : m + k = N` rather than a literal `m + k` because use sites
need the total in the form `j+2`, and `1 + (j+1)` is not defeq to `j+2` (`Nat.add` recurses on the
right).  Threading the equation is the difference between a rule that applies and one that needs a
`rw` on the goal at every call. -/
theorem MxLC_seq' {dim : Nat} (Bw base m k N : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (hBw : Bw ≤ base) (hN : m + k = N)
    (ha : MxLC dim base m A Fa) (hb : MxLC dim (base+m) k B Fb)
    (hFa : Frames Bw Fa) (hFb : Frames Bw Fb) :
    MxLC dim base N (Com.useq A B) (fun f => Fb (Fa f)) := by
  subst hN
  intro f hf
  show c_eval B (c_eval A (pureOf dim f)) = _
  rw [ha f (fun i hi => hf i (by omega))]
  exact MxL_push' Bw (base+m) k B Fb (fun h hh => hb h hh) hFb m base rfl hBw (Fa f)
    (fun i hi => by
      rw [Frames_fixes hFa f (base+m+i) (by omega),
        show base+m+i = base+(m+i) from by omega]
      exact hf (m+i) (by omega))

/-- The specialisation for a measurement-free prefix meeting a measured tail: `A` writes no
record slot at all, so there is no band for the composition order to be wrong about. -/
theorem MxLC_pure_seq {dim : Nat} (Bw base m : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (hBw : Bw ≤ base)
    (ha : ∀ f, c_eval A (pureOf dim f) = pureOf dim (Fa f))
    (hb : MxLC dim base m B Fb) (hFa : Frames Bw Fa) :
    MxLC dim base m (Com.useq A B) (fun f => Fb (Fa f)) := by
  intro f hf
  show c_eval B (c_eval A (pureOf dim f)) = _
  rw [ha f]
  exact hb (Fa f) (fun i hi => by
    rw [Frames_fixes hFa f (base+i) (by omega)]; exact hf i hi)

/-! ## §6 The driver for a non-relabelling row

`BasisRail.specTriple_of_basis_relabel` bakes in `c_eval C (pureOf …) = pureOf (act …)`, which a
mixture can never meet.  This is the same theorem with that conjunct removed: it does the
`underBinders` / `asWriter` / `toVec_of_isBasis` plumbing and hands the row a bare
`satisfiesWriter` goal, which a mixture can meet. -/

theorem specTriple_of_writer_support
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        satisfiesWriter de fuel c' dim post
          (c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false)))))) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ hpre]
  exact hc'

/-! ## §7 The gate -/

#verify_clean FormalRV.QParamSpec.BasisMeasChain.bandMix_zero
#verify_clean FormalRV.QParamSpec.BasisMeasChain.bandMix_succ_low
#verify_clean FormalRV.QParamSpec.BasisMeasChain.bandMix_conjT
#verify_clean FormalRV.QParamSpec.BasisMeasChain.bandMix_support
#verify_clean FormalRV.QParamSpec.BasisMeasChain.Frames_fixes
#verify_clean FormalRV.QParamSpec.BasisMeasChain.Frames_mono
#verify_clean FormalRV.QParamSpec.BasisMeasChain.Frames_id
#verify_clean FormalRV.QParamSpec.BasisMeasChain.Frames_comp
#verify_clean FormalRV.QParamSpec.BasisMeasChain.MxL_push
#verify_clean FormalRV.QParamSpec.BasisMeasChain.MxL_push'
#verify_clean FormalRV.QParamSpec.BasisMeasChain.MxLC_seq'
#verify_clean FormalRV.QParamSpec.BasisMeasChain.MxLC_pure_seq
#verify_clean FormalRV.QParamSpec.BasisMeasChain.specTriple_of_writer_support

end FormalRV.QParamSpec.BasisMeasChain
