/-
  FormalRV.QParamSpec.BasisAncillaFreshness
  ─────────────────────────────────────────
  **THE PER-WIRE TRANSPORT CALCULUS — is wire `q` still `|0>`, and does this circuit keep it so?**

  Eight predicates and their leaf, sequencing and loop rules:

  | predicate | on | says |
  |---|---|---|
  | `PZ` | `BaseCom` | preserves `ZeroAt q` |
  | `KZ` | `Circ`    | lowers, and the lowering preserves `ZeroAt q` |
  | `BitAt` / `PB` / `KB` | any bit | ★★★★★★ the BIT-INDEXED transport — `ZeroAt` is its `b = false` instance |
  | `EZ` | `Circ` | ★★★★★★ the loop RELEASE rule — one cell ESTABLISHES, the others PRESERVE |
  | `FreshC` / `KF` | `BaseCom` / `Circ` | ★★★★★ LEAF FRESHNESS — the strengthening `.ctrl` needs, and why `PZ` could not do it |

  ⚠ NOT ABOUT GROVER.  All of it lived in `QParamSpec/FormalRV.Examples.Grover.Ancilla.lean` §1-§2.3 because
  `grover_A` was the first ancilla-cleanliness obligation to need it.  SEVENTEEN `Audit/` sites and
  twelve `QParamSpec/` sites already reached these names through that file — a general rail whose
  only door was an example.

  The Grover-specific consumers (`kz_mcz_call`, `kz_hBand`, ..., `grover_A_holds`) stay with Grover.

  ⚠ THE RELEASE RULE IS THE NON-UNIFORM ONE.  A freshness claim is uniform across trips, so a
  `Ledger Unit` walk proves it.  A RELEASE is ASYMMETRIC — trip `i` is the one that clears wire
  `i`, and the other trips merely have to not disturb it — which is why `ez_unrollAsc_release`
  exists separately from `kz_unrollAsc`.
-/

import FormalRV.QParamSpec.Basis.ZeroAtCalculus
import FormalRV.QParamSpec.Basis.BasisAct
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.Verifier.ProofGate
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisAncillaFreshness

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary c_eval_of_comUnitary)
open Matrix

/-! ## §1. A DIAGONAL `BasisAct` COMMUTES WITH EVERY COMPUTATIONAL-BASIS PROJECTOR. -/

theorem proj_comm_of_basisAct_id (dim q : Nat) (hq : q < dim) (M : Square dim)
    (φ : (Nat → Bool) → ℂ) (h : BasisAct dim M φ id) :
    proj q dim false * M = M * proj q dim false := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun g => ?_)
  have hg : M * f_to_vec dim g = φ g • f_to_vec dim g := h g
  have hp : proj q dim false * f_to_vec dim g
      = if g q then 0 else f_to_vec dim g := proj_false_on_f_to_vec dim q hq g
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hg, Matrix.mul_smul]
  by_cases hgq : g q = true
  · rw [hp, if_pos hgq, smul_zero, Matrix.mul_zero]
  · rw [hp, if_neg hgq, hg]

theorem zeroAt_of_basisAct_id (dim q : Nat) (hq : q < dim) (hd : 0 < dim) (C : BaseCom dim)
    (u : BaseUCom dim) (hu : comUnitary C = some u) (φ : (Nat → Bool) → ℂ)
    (h : BasisAct dim (uc_eval u) φ id) (ρ : DensityMat dim) (hρ : ZeroAt dim q ρ) :
    ZeroAt dim q (c_eval C ρ) := by
  rw [c_eval_of_comUnitary hd C u hu ρ]
  exact zeroAt_conj dim q (uc_eval u) ρ (proj_comm_of_basisAct_id dim q hq _ φ h) hρ

/-! ## §2. THE PER-WIRE TRANSPORT PREDICATE -/

def PZ (dim q : Nat) (C : BaseCom dim) : Prop :=
  ∀ ρ : DensityMat dim, ZeroAt dim q ρ → ZeroAt dim q (c_eval C ρ)

def KZ (dim q : Nat) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ C : BaseCom dim, c.toBaseCom aenv dim envL off = some C → PZ dim q C

theorem pz_cskip (dim q : Nat) : PZ dim q (Com.cskip : BaseCom dim) := zeroAt_cskip dim q

theorem pz_useq {dim q : Nat} {a b : BaseCom dim} (ha : PZ dim q a) (hb : PZ dim q b) :
    PZ dim q (Com.useq a b) := zeroAt_useq dim q a b ha hb

theorem pz_embedU {dim q : Nat} (u : BaseUCom dim) (h : BaseUCom.is_fresh q u) :
    PZ dim q (Com.embedU u) := zeroAt_embedU_fresh dim q u h

theorem pz_meas {dim q m : Nat} {a b : BaseCom dim} (hqm : q ≠ m)
    (ha : PZ dim q a) (hb : PZ dim q b) : PZ dim q (Com.meas m a b) :=
  zeroAt_meas dim q m a b hqm ha hb

/-! ### §2.1 Lowering inversions -/

theorem lower_seq_inv {dim : Nat} (aenv : ArrEnv) {a b : Circ} {envL : VarEnv} {off : Nat}
    {C : BaseCom dim} (h : (a ⨾ b).toBaseCom aenv dim envL off = some C) :
    ∃ Ca Cb : BaseCom dim, a.toBaseCom aenv dim envL off = some Ca
      ∧ b.toBaseCom aenv dim envL off = some Cb ∧ C = Com.useq Ca Cb := by
  have h' : (match a.toBaseCom aenv dim envL off, b.toBaseCom aenv dim envL off with
              | some x, some y => some (Com.useq x y)
              | _, _ => none) = some C := h
  revert h'
  cases ha : a.toBaseCom aenv dim envL off with
  | none => intro h'; exact absurd h' (by simp)
  | some Ca =>
      cases hb : b.toBaseCom aenv dim envL off with
      | none => intro h'; exact absurd h' (by simp)
      | some Cb => intro h'; exact ⟨Ca, Cb, rfl, rfl, (Option.some.inj h').symm⟩

/-- ⚠ **THE GUARD WIRE IS NOT SHIFTED BY `off`.**  `Circ.toBaseCom`'s `.cif` arm reads
    `c.eval envL aenv` RAW (`GateLangLower.lean`), matching `Circ.runAt`, which reads the classical
    store at the unshifted index.  This inversion used to say `off + e.eval …`; that was true only
    while `cif` guarded on the *qubit* it had measured.  Now the guard is a RECORD slot and records
    live in one flat index space starting at 0. -/
theorem lower_cif_inv {dim : Nat} (aenv : ArrEnv) {e : GExpr} {b : Circ} {envL : VarEnv}
    {off : Nat} {C : BaseCom dim} (h : (Circ.cif e b).toBaseCom aenv dim envL off = some C) :
    ∃ Cb : BaseCom dim, b.toBaseCom aenv dim envL off = some Cb
      ∧ C = Com.meas (e.eval envL aenv) Cb Com.cskip := by
  have h' : (match b.toBaseCom aenv dim envL off with
              | some b' => some (Com.meas (e.eval envL aenv) b' Com.cskip)
              | none    => none) = some C := h
  revert h'
  cases hb : b.toBaseCom aenv dim envL off with
  | none => intro h'; exact absurd h' (by simp)
  | some Cb => intro h'; exact ⟨Cb, rfl, (Option.some.inj h').symm⟩

/-! ### §2.2 The circuit-level rules -/

theorem kz_skip {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    KZ dim q aenv envL off Circ.skip := by
  intro C hC
  have h : (Com.cskip : BaseCom dim) = C := Option.some.inj hC
  cases h
  exact pz_cskip dim q

theorem kz_seq {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {a b : Circ}
    (ha : KZ dim q aenv envL off a) (hb : KZ dim q aenv envL off b) :
    KZ dim q aenv envL off (a ⨾ b) := by
  intro C hC
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  exact pz_useq (ha Ca hA) (hb Cb hB)

/-- ★ **`KZ` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`).  The carrier is
    `Unit`: this column transports a PROPERTY (ancilla cleanliness at wire `q`), not a value, so
    the monoid is the trivial one.  The walk itself — `skip`, `⨾`, `unrollAsc` — is the same walk
    the amplitude column (`KSk`) and MeasAdder's five columns use, and it is derived once. -/
def kzLedger (dim q : Nat) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp (KZ dim q aenv envL off) (kz_skip aenv envL off)
    (fun ha hb => kz_seq ha hb)

theorem kz_unrollAsc {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {g : Nat → Circ} :
    ∀ m : Nat, (∀ i, i < m → KZ dim q aenv envL off (g i)) →
      KZ dim q aenv envL off (FormalRV.QParam.unrollAsc g m) :=
  (kzLedger dim q aenv envL off).unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl)

/-! ## §2c ★★★★★★ THE **BIT-INDEXED** TRANSPORT — `ZeroAt` IS ITS `b = false` INSTANCE

⚠⚠ **WHY THIS EXISTS AND WHY IT IS NOT A SECOND RAIL.**  The whole `ZeroAt`/`OneAt`/`PZ`/`KZ`
vocabulary is about ZERO-ness, and `OneAt` (`MeasAdderAncilla`) is already a hand-written parallel
copy of half of it.  A row whose `ensures` is `|u⟩_band` for a SYMBOLIC `u` needs the per-wire fact
at bit `Nat.testBit u i` — sometimes `0`, sometimes `1`, and never known which — so neither family
can state it.  `60_GE2021.prog`'s `readout` is exactly that row.

★ **AND THE BIT WAS NEVER LOAD-BEARING IN THE PROOFS.**  Every `zeroAt_*` fact routes through
`zeroAt_conj` and the `pad_u` commutation lemmas, and those are stated at an ARBITRARY matrix — the
`false` is carried along and never used.  So this section is `zeroAt_*` with one more argument, and
`bitAt_false_eq_zeroAt` pins that it really is the same construction rather than a fork.

⚠ `OneAt` cannot be pinned HERE: it lives in `MeasAdderAncilla`, which is DOWNSTREAM of this file.
That direction is recorded rather than fixed — merging it is a separate refactor with its own
consumers. -/

/-- wire `q` carries the definite bit `b`. -/
def BitAt (dim q : Nat) (b : Bool) (rho : DensityMat dim) : Prop := proj q dim b * rho = rho

/-- ★ **ONE CONSTRUCTION, NOT TWO** — `ZeroAt` IS `BitAt … false`, definitionally. -/
theorem bitAt_false_eq_zeroAt (dim q : Nat) (rho : DensityMat dim) :
    BitAt dim q false rho = ZeroAt dim q rho := rfl

theorem bitAt_conj (d q : Nat) (b : Bool) (U : Square d) (rho : DensityMat d)
    (hc : proj q d b * U = U * proj q d b) (h : BitAt d q b rho) :
    BitAt d q b (U * rho * Uᴴ) := by
  show proj q d b * (U * rho * Uᴴ) = U * rho * Uᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc U (proj q d b) rho, h]

theorem bitAt_cskip (d q : Nat) (b : Bool) (rho : DensityMat d) (h : BitAt d q b rho) :
    BitAt d q b (c_eval Com.cskip rho) := h

theorem bitAt_embedU_fresh (d q : Nat) (b : Bool) (u : BaseUCom d)
    (hfr : BaseUCom.is_fresh q u) (rho : DensityMat d) (h : BitAt d q b rho) :
    BitAt d q b (c_eval (Com.embedU u) rho) :=
  bitAt_conj d q b (uc_eval u) rho
    (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u hfr _) h

theorem bitAt_add (d q : Nat) (b : Bool) (rho sig : DensityMat d)
    (h1 : BitAt d q b rho) (h2 : BitAt d q b sig) : BitAt d q b (rho + sig) := by
  show proj q d b * (rho + sig) = rho + sig
  rw [Matrix.mul_add, h1, h2]

/-- the measurement leaf at a wire OFF the tracked one — `pz_meas`'s shape at a general bit. -/
theorem bitAt_meas_off (d q m : Nat) (b : Bool) (c1 c2 : BaseCom d) (hqm : q ≠ m)
    (h1 : ∀ rho : DensityMat d, BitAt d q b rho → BitAt d q b (c_eval c1 rho))
    (h2 : ∀ rho : DensityMat d, BitAt d q b rho → BitAt d q b (c_eval c2 rho))
    (rho : DensityMat d) (h : BitAt d q b rho) :
    BitAt d q b (c_eval (Com.meas m c1 c2) rho) := by
  show proj q d b
      * (c_eval c1 (proj m d true * rho * (proj m d true)ᴴ)
          + c_eval c2 (proj m d false * rho * (proj m d false)ᴴ)) = _
  rw [Matrix.mul_add,
    h1 _ (bitAt_conj d q b (proj m d true) rho (pad_u_disjoint_comm' d q m _ _ hqm) h),
    h2 _ (bitAt_conj d q b (proj m d false) rho (pad_u_disjoint_comm' d q m _ _ hqm) h)]
  rfl

/-- ★★★★★★ **MEASURING THE TRACKED WIRE ITSELF PRESERVES ITS BIT** — the leaf `pz_meas` cannot
state, because it demands `q ≠ m`.

★ THE ARGUMENT, and it is why the row needs no probability theory: a Z-measurement of a wire
already in a Z-eigenstate has a DETERMINATE outcome.  The off-bit branch is annihilated
(`proj q d b' * proj q d b = 0` for `b' ≠ b`, so that branch's input is literally the zero matrix
and `c_eval _ 0 = 0`), and the surviving branch's input `P_b rho P_b` still carries the bit.
⇒ only the branch programs have to be fresh at `q`. -/
theorem bitAt_meas_self (d q : Nat) (b : Bool) (c1 c2 : BaseCom d)
    (h1 : ∀ rho : DensityMat d, BitAt d q b rho → BitAt d q b (c_eval c1 rho))
    (h2 : ∀ rho : DensityMat d, BitAt d q b rho → BitAt d q b (c_eval c2 rho))
    (rho : DensityMat d) (h : BitAt d q b rho) :
    BitAt d q b (c_eval (Com.meas q c1 c2) rho) := by
  have hkeep : BitAt d q b (proj q d b * rho * (proj q d b)ᴴ) := by
    show proj q d b * (proj q d b * rho * (proj q d b)ᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]
  have hkill : ∀ b' : Bool, b' ≠ b → proj q d b' * rho * (proj q d b')ᴴ = 0 := by
    intro b' hne
    conv_lhs => rw [← h]
    rw [← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne q d b' b hne,
        Matrix.zero_mul, Matrix.zero_mul]
  have hz : ∀ C : BaseCom d, BitAt d q b (c_eval C (0 : DensityMat d)) := by
    intro C
    rw [BaseCom.c_eval_zero]
    show proj q d b * (0 : DensityMat d) = 0
    exact Matrix.mul_zero _
  show BitAt d q b
    (c_eval c1 (proj q d true * rho * (proj q d true)ᴴ)
      + c_eval c2 (proj q d false * rho * (proj q d false)ᴴ))
  cases b with
  | false =>
      rw [hkill true (by decide)]
      exact bitAt_add d q false _ _ (hz c1) (h2 _ hkeep)
  | true =>
      rw [hkill false (by decide)]
      exact bitAt_add d q true _ _ (h1 _ hkeep) (hz c2)

/-- ★ the base case: a BASIS state carries each wire's own bit. -/
theorem bitAt_pureOf (d q : Nat) (f : Nat → Bool) (hq : q < d) :
    BitAt d q (f q) (pureOf d f) := by
  show proj q d (f q) * (f_to_vec d f * (f_to_vec d f)ᴴ)
      = f_to_vec d f * (f_to_vec d f)ᴴ
  rw [← Matrix.mul_assoc]
  cases hfq : f q with
  | false => rw [proj_false_on_f_to_vec d q hq f, hfq]; simp
  | true  => rw [proj_true_on_f_to_vec d q hq f, hfq]; simp

/-! ### §2c-bis THE `Circ`-LEVEL WRAPPER — `PB`/`KB`, exactly `PZ`/`KZ` with the bit -/

def PB (dim q : Nat) (b : Bool) (C : BaseCom dim) : Prop :=
  ∀ rho : DensityMat dim, BitAt dim q b rho → BitAt dim q b (c_eval C rho)

def KB (dim q : Nat) (b : Bool) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ C : BaseCom dim, c.toBaseCom aenv dim envL off = some C → PB dim q b C

/-- ★ and `PZ` IS `PB … false`, definitionally — the pin that keeps this one calculus. -/
theorem pb_false_eq_pz (dim q : Nat) (C : BaseCom dim) : PB dim q false C = PZ dim q C := rfl

theorem kb_skip {dim q : Nat} {b : Bool} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    KB dim q b aenv envL off Circ.skip := by
  intro C hC
  have h : (Com.cskip : BaseCom dim) = C := Option.some.inj hC
  cases h
  exact fun rho hrho => bitAt_cskip dim q b rho hrho

theorem kb_seq {dim q : Nat} {b : Bool} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {x y : Circ}
    (ha : KB dim q b aenv envL off x) (hb : KB dim q b aenv envL off y) :
    KB dim q b aenv envL off (x ⨾ y) := by
  intro C hC
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  exact fun rho hrho => hb Cb hB _ (ha Ca hA rho hrho)

/-- ⚠ A DIRECT INDUCTION rather than a `Ledger` instance: `unrollAsc` is a two-case recursion and
the proof is four lines, so the extra notion buys nothing.  Same walk, no second traversal. -/
theorem kb_unrollAsc {dim q : Nat} {b : Bool} {aenv : ArrEnv} {envL : VarEnv} {off : Nat}
    {g : Nat → Circ} :
    ∀ m : Nat, (∀ i, i < m → KB dim q b aenv envL off (g i)) →
      KB dim q b aenv envL off (FormalRV.QParam.unrollAsc g m) := by
  intro m
  induction m with
  | zero => intro _; exact kb_skip aenv envL off
  | succ n ih =>
      intro hcell
      rw [FormalRV.QParam.unrollAsc_succ]
      exact kb_seq (ih (fun i hi => hcell i (by omega))) (hcell n (by omega))

/-- ★★★★★★ **THE `measure` LEAF, BOTH WAYS.**  `Circ.measure e c'` lowers to
`Com.meas (off + e) (X c') cskip`, and the tracked wire may be the measured one or not — so this
takes the two cases and dispatches, which is precisely what a readout row needs: its loop measures
EVERY wire of the band it is claiming about. -/
theorem kb_measure {dim q : Nat} {b : Bool} (aenv : ArrEnv) (envL : VarEnv) (off : Nat)
    (e c' : GExpr) (hc : q ≠ c'.eval envL aenv) :
    KB dim q b aenv envL off (Circ.measure e c') := by
  intro C hC
  have h' : (Com.meas (off + e.eval envL aenv)
      (Com.embedU (BaseUCom.X (c'.eval envL aenv))) Com.cskip : BaseCom dim) = C :=
    Option.some.inj hC
  cases h'
  intro rho hrho
  -- ⚠ `is_fresh q (X w)` IS `q ≠ w` definitionally, but the unitary must be NAMED or the
  --   implicit stays a metavariable and the ascription cannot fix it (same trap as `kz_X`).
  have hbr : ∀ sig : DensityMat dim, BitAt dim q b sig →
      BitAt dim q b (c_eval (Com.embedU (BaseUCom.X (c'.eval envL aenv))) sig) :=
    fun sig hsig =>
      bitAt_embedU_fresh dim q b (BaseUCom.X (c'.eval envL aenv)) hc sig hsig
  have hsk : ∀ sig : DensityMat dim, BitAt dim q b sig →
      BitAt dim q b (c_eval (Com.cskip : BaseCom dim) sig) :=
    fun sig hsig => bitAt_cskip dim q b sig hsig
  by_cases hq : q = off + e.eval envL aenv
  · -- ⚠ after `rw [hq]` the tracked wire and the measured wire are the SAME TERM; a `subst`
    --   would ELIMINATE `q` and every later mention of it would fail to resolve.
    rw [hq] at hbr hsk hrho ⊢
    exact bitAt_meas_self dim _ b _ _ hbr hsk rho hrho
  · exact bitAt_meas_off dim q _ b _ _ hq hbr hsk rho hrho

/-! ### §2.2b ★★★★★★ **THE LOOP RELEASE RULE — one cell ESTABLISHES, the others PRESERVE**

⚠⚠ **`kz_unrollAsc` CANNOT DO THIS, AND THE REASON IS STRUCTURAL, NOT A GAP.**  `kzLedger` is a
`Ledger Unit`, so its loop rule transports a **uniform** property: every cell must satisfy the same
`KZ`.  A release loop is not uniform — cell `i` is the one that DRIVES wire `q i` to `|0⟩`, and the
other cells merely have to not disturb it.  That asymmetry is the whole content, so it needs its own
induction rather than another `Ledger` instance.

★ **WHY IT IS STILL ONE RULE AND NOT A LANE THEOREM.**  Nothing below mentions Grover, MeasAdder,
`mzInto`, or a record band.  It is stated over an arbitrary cell family `g`, an arbitrary released
wire `q` and an arbitrary slot `sl`; a lane supplies three freshness facts and the cell, never a
rule.  Grover's readout loop and MeasAdder's release loop are both instances. -/

/-- `EZ dim q sl … c` — the lowered `c` **DRIVES** wire `q` to `|0⟩`, from every input state that is
    clean at the slot `sl`.  The `ZeroAt dim sl ρ` premise is what makes this the honest form: a
    release conditioned on a record reading is FALSE from a dirty slot
    (`FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_cell`). -/
def EZ (dim q sl : Nat) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ C : BaseCom dim, c.toBaseCom aenv dim envL off = some C →
    ∀ ρ : DensityMat dim, ZeroAt dim sl ρ → ZeroAt dim q (c_eval C ρ)

/-- ★★★★★★ **A RELEASE SURVIVES A PREFIX THAT LEAVES THE SLOT ALONE.**

`EZ` is *drives wire `q` to `|0⟩` from any input clean at slot `sl`*.  If a circuit `a` merely
PRESERVES cleanliness at `sl` (`KZ`), then `a ⨾ b` releases exactly when `b` does — `a` cannot
spoil the only thing `b` depends on.

★ WHY IT IS NEEDED: `70_Gidney2025.prog`'s `mxDescending` is `mzDescending` with an `H` in front of
every measurement (an X-basis release).  The `H` acts on the wire being released, NOT on its record
slot, so it is exactly a `KZ`-at-`sl` prefix and the release argument is untouched. -/
theorem ez_seq_left {dim q sl : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {a b : Circ}
    (ha : KZ dim sl aenv envL off a) (hb : EZ dim q sl aenv envL off b) :
    EZ dim q sl aenv envL off (a ⨾ b) := by
  intro C hC ρ hρ
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  -- ⚠ no `rw [c_eval_useq]`: that lemma is not in scope in this module, and it is `rfl` anyway
  --   (`Core/DensitySem.lean`), so `exact` closes the goal up to defeq.
  exact hb Cb hB _ (ha Ca hA ρ hρ)

/-- ★★★★★★ **THE RULE.**  In a loop of `m` cells, if

  * cell `i` releases wire `q` given a clean slot `sl`  (`hEst`),
  * every LATER cell `j > i` leaves `q` alone           (`hPresQ`),
  * every EARLIER cell `j < i` leaves the slot alone    (`hPresSl`),

then the whole loop leaves `q` at `|0⟩`, from every input clean at `sl`.

★ THE INDUCTION IS ON THE LOOP BOUND AND IT SPLITS AT `i`, which is exactly what `unrollAsc_succ`
(TAIL peel — `unrollAsc g (m+1) = unrollAsc g m ⨾ g m`) makes available: above `i` the peeled cell
is a PRESERVER and the IH carries the claim; at `i` the prefix `unrollAsc g i` is a uniform
preserver of the SLOT — that part IS `kz_unrollAsc` — and cell `i` then fires.

⚠ `hPresSl` is quantified only over `j < i`, NOT over all `j ≠ i`: cells above `i` may write the
slot freely, because by the time they run the release has already happened.  Demanding more would
make the rule unusable for a loop whose slots are a moving band. -/
theorem ez_unrollAsc_release {dim : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat}
    {g : Nat → Circ} {q sl : Nat} :
    ∀ (m i : Nat), i < m →
      EZ dim q sl aenv envL off (g i) →
      (∀ j, i < j → j < m → KZ dim q aenv envL off (g j)) →
      (∀ j, j < i → KZ dim sl aenv envL off (g j)) →
      EZ dim q sl aenv envL off (FormalRV.QParam.unrollAsc g m) := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
      intro i hi hEst hPQ hPS C hC ρ hρ
      rw [FormalRV.QParam.unrollAsc_succ] at hC
      obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · -- `i < m`: the IH releases `q` in the prefix, and the peeled cell `g m` preserves it.
        exact hPQ m (by omega) (by omega) Cb hB _
          (ih i hlt hEst (fun j hj hjm => hPQ j hj (by omega)) hPS Ca hA ρ hρ)
      · -- `i = m`: the prefix is a UNIFORM slot-preserver, so `kz_unrollAsc` applies, then `g i`.
        subst heq
        exact hEst Cb hB _ (kz_unrollAsc i hPS Ca hA ρ hρ)

theorem kz_X {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e : GExpr)
    (h : q ≠ off + e.eval envL aenv) : KZ dim q aenv envL off (Circ.X e) := by
  intro C hC
  have h' : (Com.embedU (BaseUCom.X (off + e.eval envL aenv)) : BaseCom dim) = C :=
    Option.some.inj hC
  cases h'
  exact pz_embedU _ h

theorem kz_H {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e : GExpr)
    (h : q ≠ off + e.eval envL aenv) : KZ dim q aenv envL off (Circ.H e) := by
  intro C hC
  have h' : (Com.embedU (BaseUCom.H (off + e.eval envL aenv)) : BaseCom dim) = C :=
    Option.some.inj hC
  cases h'
  exact pz_embedU _ h

theorem kz_CX {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (a b : GExpr)
    (ha : q ≠ off + a.eval envL aenv) (hb : q ≠ off + b.eval envL aenv) :
    KZ dim q aenv envL off (Circ.CX a b) := by
  intro C hC
  have h' : (Com.embedU (BaseUCom.CNOT (off + a.eval envL aenv)
      (off + b.eval envL aenv)) : BaseCom dim) = C := Option.some.inj hC
  cases h'
  exact pz_embedU _ ⟨ha, hb⟩

/-- ⚠ **A MEASUREMENT NOW HAS A SECOND WIRE.**  `Circ.toBaseCom`'s `.measure` arm is
    `Com.meas (off + q) (Com.embedU (X (c.eval envL aenv))) Com.cskip` — on outcome 1 it XORs the
    RECORD wire.  So freshness at `q` needs BOTH indices: the measured qubit (shifted by `off`) and
    the record slot (NOT shifted).  The old statement carried only the first, because the record
    index was pattern-matched away by the lowering. -/
theorem kz_measure {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e c' : GExpr)
    (h : q ≠ off + e.eval envL aenv) (hc : q ≠ c'.eval envL aenv) :
    KZ dim q aenv envL off (Circ.measure e c') := by
  intro C hC
  have h' : (Com.meas (off + e.eval envL aenv)
      (Com.embedU (BaseUCom.X (c'.eval envL aenv))) Com.cskip : BaseCom dim) = C :=
    Option.some.inj hC
  cases h'
  exact pz_meas h (pz_embedU _ hc) (pz_cskip dim q)

theorem kz_cif {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {e : GExpr} {b : Circ}
    (h : q ≠ e.eval envL aenv) (hb : KZ dim q aenv envL off b) :
    KZ dim q aenv envL off (Circ.cif e b) := by
  intro C hC
  obtain ⟨Cb, hCb, rfl⟩ := lower_cif_inv aenv hC
  exact pz_meas h (hb Cb hCb) (pz_cskip dim q)

/-! ### §2.3 ★★★★★ **LEAF FRESHNESS — THE STRENGTHENING `.ctrl` NEEDS, AND WHY `PZ` COULD NOT DO IT**

⚠⚠ **THIS IS NOT A SECOND RAIL AND NOT A NEW SEMANTICS.**  `FreshC` is a SYNTACTIC predicate on the
SAME `BaseCom` that the SAME `c_eval` runs; it sits one notch above `PZ` in the SAME calculus and
`pz_of_freshC` is the arrow back down.  Nothing here defines an evaluation, a lowering, or an
elaboration route.

★ **WHY IT IS NEEDED.**  `KZ` had no `.ctrl` rule, and it could not have one: `Circ.toBaseCom`'s
general `.ctrl` arm lowers the body and then hands it to `Com.control?`, which **rebuilds every
`embedU` leaf** (`app1 R ↦ controlled_R`, `app2 CNOT ↦ CCX`).  Knowing that a term PRESERVES
`ZeroAt` says nothing about its leaves, so `PZ` cannot survive that rebuild.  Leaf freshness can.

★★ **AND THE HARD STEP IS REUSE, NOT NEW WORK.**  `Core/ControlCompile.support_control_subset` is
already exactly *"the compiler adds only the control wire"*, and `not_mem_support_iff_is_fresh` is
already its bridge to `is_fresh`.  `freshC_control?` is those two, composed. -/

/-- Every `embedU` leaf of the lowered term is `is_fresh` at `q`, and every measurement wire
    differs from `q`.  ★ Strictly stronger than `PZ` (`pz_of_freshC`), and unlike `PZ` it is
    preserved by `Com.control?`. -/
def FreshC (dim q : Nat) : BaseCom dim → Prop
  | Com.cskip      => True
  | Com.embedU u   => BaseUCom.is_fresh q u
  | Com.useq a b   => FreshC dim q a ∧ FreshC dim q b
  | Com.meas m a b => q ≠ m ∧ FreshC dim q a ∧ FreshC dim q b

/-- ★ **THE ARROW BACK INTO THE EXISTING CALCULUS.**  Leaf freshness ⇒ zero-preservation, by the
    four `pz_*` rules above and nothing else. -/
theorem pz_of_freshC {dim q : Nat} : ∀ C : BaseCom dim, FreshC dim q C → PZ dim q C
  | Com.cskip,      _ => pz_cskip dim q
  | Com.embedU _,   h => pz_embedU _ h
  | Com.useq a b,   h => pz_useq (pz_of_freshC a h.1) (pz_of_freshC b h.2)
  | Com.meas _ a b, h => pz_meas h.1 (pz_of_freshC a h.2.1) (pz_of_freshC b h.2.2)

/-- ★★★★★ **LEAF FRESHNESS SURVIVES THE CONTROL COMPILER.**  ∀ body, ∀ control wire `c ≠ q`.
    ⚠ The `.meas` case is VACUOUS and that is the semantics, not a gap: `Com.control?` REFUSES a
    measured body outright (`Com.control?_meas`), because a controlled measurement is not a
    controlled unitary. -/
theorem freshC_control? {dim q c : Nat} (hqc : q ≠ c) :
    ∀ (C C' : BaseCom dim), Com.control? c C = some C' → FreshC dim q C → FreshC dim q C'
  | Com.cskip, C', h, _ => by
      cases Option.some.inj h; trivial
  | Com.embedU u, C', h, hf => by
      by_cases hc : c ∈ u.support
      · rw [show Com.control? c (Com.embedU u) = none by simp [Com.control?, hc]] at h
        exact absurd h (by simp)
      · rw [Com.control?_embedU_of_not_mem c u hc] at h
        cases Option.some.inj h
        show BaseUCom.is_fresh q (BaseUCom.control c u)
        rw [← FormalRV.Framework.not_mem_support_iff_is_fresh]
        intro hmem
        rcases FormalRV.Framework.support_control_subset c u q hmem with h' | h'
        · exact hqc h'
        · exact ((FormalRV.Framework.not_mem_support_iff_is_fresh q u).mpr hf) h'
  | Com.useq a b, C', h, hf => by
      revert h
      cases ha : Com.control? c a with
      | none => intro h; exact absurd h (by simp [Com.control?, ha])
      | some a' =>
        cases hb : Com.control? c b with
        | none => intro h; exact absurd h (by simp [Com.control?, ha, hb])
        | some b' =>
          intro h
          have hu : Com.control? c (Com.useq a b) = some (Com.useq a' b') := by
            simp [Com.control?, ha, hb]
          rw [hu] at h
          cases Option.some.inj h
          exact ⟨freshC_control? hqc a a' ha hf.1, freshC_control? hqc b b' hb hf.2⟩
  | Com.meas _ _ _, _, h, _ => absurd h (by simp)

/-- The circuit-level twin of `FreshC`, exactly as `KZ` is `PZ`'s. -/
def KF (dim q : Nat) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ C : BaseCom dim, c.toBaseCom aenv dim envL off = some C → FreshC dim q C

theorem kz_of_kf {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {c : Circ}
    (h : KF dim q aenv envL off c) : KZ dim q aenv envL off c :=
  fun C hC => pz_of_freshC C (h C hC)

theorem kf_skip {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    KF dim q aenv envL off Circ.skip := by
  intro C hC; cases Option.some.inj hC; trivial

theorem kf_X {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e : GExpr)
    (h : q ≠ off + e.eval envL aenv) : KF dim q aenv envL off (Circ.X e) := by
  intro C hC; cases Option.some.inj hC; exact h

theorem kf_H {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e : GExpr)
    (h : q ≠ off + e.eval envL aenv) : KF dim q aenv envL off (Circ.H e) := by
  intro C hC; cases Option.some.inj hC; exact h

theorem kf_Rz {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e k : GExpr)
    (h : q ≠ off + e.eval envL aenv) : KF dim q aenv envL off (Circ.Rz e k) := by
  intro C hC; cases Option.some.inj hC; exact h

theorem kf_CX {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (a b : GExpr)
    (ha : q ≠ off + a.eval envL aenv) (hb : q ≠ off + b.eval envL aenv) :
    KF dim q aenv envL off (Circ.CX a b) := by
  intro C hC; cases Option.some.inj hC; exact ⟨ha, hb⟩

theorem kf_seq {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {a b : Circ}
    (ha : KF dim q aenv envL off a) (hb : KF dim q aenv envL off b) :
    KF dim q aenv envL off (a ⨾ b) := by
  intro C hC
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  exact ⟨ha Ca hA, hb Cb hB⟩

/-- ⚠ `.embed` is a pure `off` shift on this rail — the lowering recurses at `off + o`, so the
    rule is a DEFINITIONAL identity and carries no side condition. -/
theorem kf_embed {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {o : GExpr} {b : Circ}
    (hb : KF dim q aenv envL (off + o.eval envL aenv) b) :
    KF dim q aenv envL off (Circ.embed o b) := hb

/-- ★★★★★★ **THE GENERAL `.ctrl` ARM, AT LEAF STRENGTH.**  This is what `KZ` could not state. -/
theorem kf_ctrl_general {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {e : GExpr}
    {b : Circ} (hq : q ≠ off + e.eval envL aenv) (hb : KF dim q aenv envL off b)
    (Cb : BaseCom dim) (hCb : b.toBaseCom aenv dim envL off = some Cb)
    (C : BaseCom dim) (hC : Com.control? (off + e.eval envL aenv) Cb = some C) :
    FreshC dim q C :=
  freshC_control? hq Cb C hC (hb Cb hCb)

/-- ★★★★★ **…AND THE `Rz` ARM THE LOWERING SPECIAL-CASES.**  `Circ.toBaseCom` matches
    `.ctrl q (.Rz t k)` BEFORE the general arm and emits the five-gate ABC expansion directly, so
    this arm never reaches `Com.control?`; it is discharged by freshness of the five leaves.
    ⚠ Both arms must exist or the calculus silently covers only one of them — the shape
    `FormalRV/QParamSpec/Norm.lean`'s survey calls a permissive constant. -/
theorem kf_ctrl_Rz {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e t k : GExpr)
    (hq : q ≠ off + e.eval envL aenv) (ht : q ≠ off + t.eval envL aenv) :
    KF dim q aenv envL off (Circ.ctrl e (Circ.Rz t k)) := by
  intro C hC
  cases Option.some.inj hC
  exact ⟨hq, ⟨hq, ht⟩, ht, ⟨hq, ht⟩, ht⟩

/-- ★ …and the new rules really do reach `KZ`, which is the point of `pz_of_freshC`.  ⚠ This is
    the CONSUMER that keeps §2.3 from being green-and-dead: without it nothing downstream would
    reveal whether `FreshC` is inhabited at a real constructor. -/
theorem kz_ctrl_Rz {dim q : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e t k : GExpr)
    (hq : q ≠ off + e.eval envL aenv) (ht : q ≠ off + t.eval envL aenv) :
    KZ dim q aenv envL off (Circ.ctrl e (Circ.Rz t k)) :=
  kz_of_kf (kf_ctrl_Rz aenv envL off e t k hq ht)

end FormalRV.QParamSpec.BasisAncillaFreshness
