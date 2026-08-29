/-
  FormalRV.QParamSpec.GroverAncilla — ★★★★★ `grover_A` IS DISCHARGED.  Grover is 5 of 6.

  `grover_A_holds : FormalRV.QParamSpec.Grover.grover_A` — the SHIPPED `def` (`Grover.lean:706`),
  unedited, unconditional: ∀ dim, ∀ env, ∀ n k s anc rec, ∀ t ≤ k, ∀ lowering C, ∀ j < n−2.

  ⚠⚠ THE RECORDED ROUTE WAS WRONG, AND THE FILE ALREADY SAID SO.  `Grover.lean` §22's header
  (`Grover.lean:4363`) claims `proj_comm_uncompute` "reduces the whole block to exactly one
  residual commutation, and that is where `grover_A` now sits".  There is NO declaration under that
  header, and §21.0 FINDING 1 (`Grover.lean:4410`) records that `proj_comm_uncompute` is CIRCULAR —
  the converse is proved beside it, so it is a change of variables on the same obligation, not a
  reduction.

  ★ WHAT ACTUALLY CLOSES IT: the `mcz` block's unitary is DIAGONAL in the computational basis, and
  that is already in the tree — `GroverDiffusion.lean:298`'s `mcz_body_basisAct` gives permutation
  `id` with a ±1 phase.  A diagonal `BasisAct` commutes with EVERY `proj q dim false`, so
  `zeroAt_conj`'s hypothesis is met at every wire and there is no A-conjugation obligation at all.
  `proj_comm_uncompute`, its converse, `zeroAt_uncompute` and the §21.3/§21.4 band-product
  apparatus are ALL UNUSED here.

  ⚠ `andChain_compute_uncompute` (GroverMcz.lean:436) is NOT sufficient by itself: it lives on the
  density rail restricted to `pureOf` basis states, and after Grover's opening H band the state is a
  SUPERPOSITION.  What is load-bearing is the same cancellation lifted to the VECTOR rail, which is
  what `mcz_body_basisAct` packages.  §7's CONTROL 4 compiles the fact that the chain ALONE is not
  the identity permutation, so this cannot be obtained gate-by-gate.

  ⚠ HONEST LIMITS, carried from the lane that produced this:
   * the Lean `Prop` `grover_A` is discharged; the PROSE line "the ancillas are clean after every
     diffusion" is NOT literally what it says (`Grover.lean:90-96`, sharpening 7, records that
     "(stated A) ≥ (prose A)" is ARGUED and not compiled).  That gap is unchanged.
   * `grover_A` says nothing at `n = 2` (the band `j < n−2` is empty).  §7's CONTROLS 2/3 pin a
     point (n=4, t=1, anc=4, rec=8, dim=16) where the chain, the ancillas and the `.inv` are all
     live, the lowering EXISTS with `0 < comOps`, and the band has TWO real wires.
   * `KZ` is vacuously true when a lowering fails; CONTROL 1 discharges that parametrically from
     the already-landed `grover_W_holds`.

  ## ⚠ DELTA — THE READOUT CELL MIGRATED FROM `Circ.mzRecord` TO `Circ.mzInto` (2026-08-17)

  `Circ.toBaseCom` now HONOURS a measurement's record index, so the release cell is
  `measure i r ⨾ cif r (X i)` instead of `measure i i ⨾ cif i (CX i r ⨾ X i)`.
  Three statements in this file changed CONTENT as a result, and none of them was weakened:

   * `lower_cif_inv` / `kz_cif` — the guard wire is `e.eval envL aenv`, **not** `off + e.eval …`.
     `cif` now branches on a RECORD slot, and records are not shifted by `off` (`Circ.runAt` reads
     the store at the raw index).  At `off = 0` — every call site here — the two coincide.
   * `kz_measure` — GAINED a second freshness hypothesis `hc : q ≠ c'.eval envL aenv`.  The
     `.measure` arm lowers to `Com.meas (off+q) (embedU (X c)) cskip`, so a measurement now moves
     a second wire; the old statement was sound only because the record index was discarded.
   * `kz_recordBand` — `Circ.mzInto`, one `rw` step shorter, and `hr` is stated on
     `recE.eval … + w` RAW.

  ## ⚠⚠ DELTA 2 — THE RECORD BAND BASE MOVED FROM `rec` TO `rec + n` (2026-08-18)

  NO MECHANISM MOVED; ONE SLOT EXPRESSION DID.  The `.prog` surface declares the program's
  classical register PRIVATELY and 0-BASED (`program[q: rec + n, c: n]` in
  `Exercise/programs/Grover.prog`), and `FormalRV/QParamSpec/Parser.lean` resolves the PROGRAM's slot `c[i]`
  to the physical wire `<program qubits> + i = (rec + n) + i`.  So
  `FormalRV.QParamSpec.Programs.grover`'s readout band is `Circ.mzInto (v "i") (add (add (v "rec") (v "n"))
  (v "i"))`, and the record band is `[rec+n, rec+2n)`.  Two things in THIS file follow it:

   * `kz_groverProg`'s `show` term and its freshness hypothesis `hr`, which is now stated at
     `(GExpr.var "rec").eval env [] + (GExpr.var "n").eval env [] + w`.  ⚠ Left at `rec + w` the
     hypothesis would be freshness against `n` wires the program never touches — still TRUE, but
     useless, and `kz_recordBand` would have nothing to consume.  The `off` shift is still absent:
     records are not shifted (see `kz_recordBand`).
   * §7's CONTROLS 2/3 moved `dim = 12 → 16`, because `GroverW.hdim` is now `rec + n + n ≤ dim`.
     At `dim = 12` the point `(n,anc,rec) = (4,4,8)` no longer satisfies `W` at all.

  ⚠ `kz_recordBand` ITSELF DID NOT MOVE: it is already ∀-parametric in the slot expression `recE`,
  so the migration is entirely in what `kz_groverProg` passes for `recE` (`.var "rec"` →
  `(.var "rec").add (.var "n")`).  That is the whole change.

  ★ `grover_A` ITSELF IS UNCHANGED AND STILL TRUE, AND IT DID NOT GO VACUOUS.  It reads the
  ANCILLA band `anc + j`, not the record band, so the wires it names are exactly the wires it named
  before; nothing about the claim's content moved.  It is the shipped `def` (`Grover.lean:706`),
  taken unedited, and it needs NO `|0⟩`-record hypothesis — unlike the density-rail cells
  (`DJ.recCell_minusAt`, `GroverMcz.gN_recCell_pure`), which gained one.  The reason is structural:
  those compute the cell's ACTION, where a pre-set record would cancel the XOR write and misfire
  the reset; this column only transports `ZeroAt` at wire `anc + j`, and `W`'s band layout
  (`n ≤ anc`, `anc + (n−2) ≤ rec`) puts that wire outside both `{i}` and `{(rec+n)+i}` — the
  second set is now HIGHER than it was, so the separation argument is if anything slacker.
  Freshness is the whole argument, so ancilla cleanliness holds at every record value.

  NO new semantics: every `KZ`/`PZ` is a Prop over `c_eval` and `Circ.toBaseCom`, the unitary is
  EXTRACTED from the lowering by the shipped `comUnitary`, and the only bridge is the shipped
  `c_eval_of_comUnitary`.
-/
import FormalRV.QParamSpec.GroverDiffusion
-- ★ THE ONE STRUCTURAL TRAVERSAL: `KZ`'s `skip`/`⨾`/`unrollAsc` walk is an INSTANCE of
-- `FormalRV.QParamSpec.Core.Ledger`, shared with `KSk` (GroverInit) and MeasAdder's five columns.
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.Verifier.ProofGate

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.BQAlgo
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary c_eval_of_comUnitary)
open FormalRV.QParamSpec.Grover
open FormalRV.QParamSpec.Grover.L1
open FormalRV.QParamSpec.GroverMcz
open FormalRV.QParamSpec (comOps)
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- ⚠ NOT a raise: Lean's default is 200000 and this file lives inside it.  The `1000000` that
-- stood here was headroom for `Circ.mzRecord`'s longer readout cell and is no longer needed.
set_option maxHeartbeats 200000

namespace FormalRV.QParamSpec.GroverAncilla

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
    (`MeasAdderAncilla.zeroAt_release_cell`). -/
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

/-! ## §3. ★★★ THE `mcz` BLOCK KEEPS EVERY WIRE CLEAN — BOTH ARMS OF ITS COMPILE-TIME `ite`. -/

theorem kz_mcz_call {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env aenv) (hanc : nE.eval env aenv ≤ ancE.eval env aenv)
    (hfit : off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) < dim) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (fu + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) := by
  intro C hC
  rcases Nat.lt_or_ge (nE.eval env aenv) 3 with h2 | h3
  · obtain ⟨M, hM, hU⟩ := mcz_cz_arm (dim := dim) aenv env envL fu off nE ancE (by omega)
    rw [hM] at hC
    cases Option.some.inj hC
    exact fun ρ hρ => zeroAt_of_basisAct_id dim q hq (by omega) _ _ hU _
      (basisAct_kickU dim (off + 0) (off + 1) (by omega) (by omega) (by omega)) ρ hρ
  · obtain ⟨M, hM, hU⟩ := mcz_chain_arm (dim := dim) aenv env envL fu off nE ancE h3
    rw [hM] at hC
    cases Option.some.inj hC
    exact fun ρ hρ => zeroAt_of_basisAct_id dim q hq (by omega) _ _ hU _
      (mcz_body_basisAct dim off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1)
        (by omega) (by omega)) ρ hρ

/-! ## §4. THE BANDS -/

theorem kz_hBand {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env aenv → q ≠ off + w) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_H]
  refine kz_H aenv envL off _ ?_
  have hh := h i (by omega)
  show q ≠ off + (0 + i)
  omega

theorem kz_xBand {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env aenv → q ≠ off + w) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_X]
  refine kz_X aenv envL off _ ?_
  have hh := h i (by omega)
  show q ≠ off + (0 + i)
  omega

theorem kz_xMask {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE sE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env aenv → q ≠ off + w) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (g + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (.var "i")) Circ.skip (Circ.X (.var "i"))))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_ite]
  by_cases hb : (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + i) :: env) aenv = true
  · rw [if_pos hb, FormalRV.QParam.elab_skip]
    exact kz_skip aenv envL off
  · rw [if_neg hb, FormalRV.QParam.elab_X]
    refine kz_X aenv envL off _ ?_
    have hh := h i (by omega)
    show q ≠ off + (0 + i)
    omega

/-- ★ **THE READOUT BAND — NOW `Circ.mzInto`, TWO OPERATIONS PER TRIP, NOT THREE.**

    `mzInto i (recE+i)` = `measure i (recE+i) ⨾ cif (recE+i) (X i)`, and the lowered cells are

        was  `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`     (`Circ.mzRecord`)
        now  `meas q (X r) cskip ⨾ meas r (X q) cskip`                (`Circ.mzInto`)

    with `q := off + i` and `r := recE.eval … + i`.  ⚠ `recE` IS THE BAND BASE, NOT THE PARAMETER
    `rec`: `kz_groverProg` instantiates it at `(.var "rec").add (.var "n")`, because the program's
    classical register is private and 0-based and slot `c[i]` resolves to `(rec + n) + i`.  This
    lemma is ∀-parametric in `recE` and so did not move when the band did.
    Two unitary events instead of three — the `CNOT` copy
    is gone, because the measurement itself now writes `r`.  Both `Com.meas` nodes still name only
    `{q, r}`, which is all this column needs.

    ⚠ **THE RECORD INDEX IS NOT SHIFTED BY `off`** — `hr` is therefore stated on `recE.eval … + w`
    RAW, where it used to read `off + (recE.eval … + w)`.  That is a CHANGE OF CONTENT, not a
    weakening: at `off = 0` (every call site in this file) the two agree, and off `0` the new form
    is the one the lowering actually produces.

    ⚠ **NO `|0⟩`-RECORD HYPOTHESIS IS NEEDED HERE, and that is a real asymmetry with the density
    rail.**  `DJ.recCell_minusAt` and `GroverMcz.gN_recCell_pure` must know the record starts at
    `|0⟩` because they compute the cell's ACTION (a second write would cancel the XOR, and the
    reset would misfire).  This column only transports `ZeroAt` at a wire the cell never names, so
    freshness alone suffices and the claim holds at EVERY record value. -/
theorem kz_recordBand {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE recE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env aenv → q ≠ off + w)
    (hr : ∀ x w : Nat, w < nE.eval env aenv →
      q ≠ recE.eval (("i", x) :: env) aenv + w) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  have hh := h i (by omega)
  have hhr := hr (0 + i) i (by omega)
  -- ★ ONE STEP SHORTER: no `elab_seq`/`elab_CX` pair inside the `cif` body any more.
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
  refine kz_seq (kz_measure aenv envL off _ _ ?_ ?_) (kz_cif ?_ (kz_X aenv envL off _ ?_))
  · show q ≠ off + (0 + i); omega
  · show q ≠ recE.eval (("i", 0 + i) :: env) aenv + (0 + i); omega
  · show q ≠ recE.eval (("i", 0 + i) :: env) aenv + (0 + i); omega
  · show q ≠ off + (0 + i); omega

/-! ## §5. THE ORACLE, THE DIFFUSION, THE WHOLE PROGRAM -/

theorem kz_groverOracle_call {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE sE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env aenv) (hanc : nE.eval env aenv ≤ ancE.eval env aenv)
    (hfit : off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) < dim)
    (h : ∀ w : Nat, w < nE.eval env aenv → q ≠ off + w) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (fu + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show KZ dim q aenv envL off (elabAt groverGenv aenv (fu + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (fu + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q aenv envL off (elabAt groverGenv aenv (fu + 9 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i")))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact kz_seq (kz_xMask aenv env envL _ off _ _ h)
    (kz_seq (kz_mcz_call aenv env envL _ off _ _ hq hn hanc hfit)
      (kz_xMask aenv env envL _ off _ _ h))

theorem kz_groverDiffusion {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env aenv)
    (hanc : (GExpr.var "n").eval env aenv ≤ (GExpr.var "anc").eval env aenv)
    (hfit : off + (GExpr.var "anc").eval env aenv
      + ((GExpr.var "n").eval env aenv - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env aenv → q ≠ off + w) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (fu + 13) env FormalRV.QParamSpec.Programs.groverDiffusion) := by
  show KZ dim q aenv envL off (elabAt groverGenv aenv (fu + 9 + 1 + 1 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  exact kz_seq (kz_hBand aenv env envL _ off _ h)
    (kz_seq (kz_xBand aenv env envL _ off _ h)
      (kz_seq (kz_mcz_call aenv env envL _ off _ _ hq hn hanc hfit)
        (kz_seq (kz_xBand aenv env envL _ off _ h)
          (kz_hBand aenv env envL _ off _ h))))

/-- ★★★★★ **THE `k` DIFFUSION ITERATIONS ALONE — AND NOTE WHAT IS *NOT* A HYPOTHESIS.**

⚠⚠ **THERE IS NO `hr` HERE.**  That is the whole point of factoring this out.  `kz_groverProg`
below takes `hr` — freshness against the RECORD band `[rec+n, rec+2n)` — but `hr` is consumed by
exactly one of its three factors, `kz_recordBand` (the readout loop).  The `H` band and the
iterations never address a record wire, so their `KZ` holds at a record wire too, and that is
precisely the fact the input-band release needs: the slot `rec+n+i` must still be CLEAN when trip
`i` of the readout loop runs.

★ SO THIS IS A STRENGTHENING BY SUBTRACTION, not a new proof — the body below is `kz_groverProg`'s
middle factor, moved, unchanged.  `kz_groverProg` now calls it. -/
theorem kz_groverIterations {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env [])
    (hanc : (GExpr.var "n").eval env [] ≤ (GExpr.var "anc").eval env [])
    (hfit : 0 + (GExpr.var "anc").eval env [] + ((GExpr.var "n").eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env [] → q ≠ 0 + w)
    (hkn : ∀ x : Nat, (GExpr.var "n").eval (("t", x) :: env) [] = (GExpr.var "n").eval env [])
    (hka : ∀ x : Nat, (GExpr.var "anc").eval (("t", x) :: env) [] = (GExpr.var "anc").eval env []) :
    KZ dim q [] envL 0 (elabAt groverGenv [] (fu + 15) env
      (Circ.forRange "t" (.lit 0) (.var "k")
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i _ => ?_)
  rw [FormalRV.QParam.elab_seq]
  refine kz_seq (kz_groverOracle_call [] _ envL _ 0 _ _ _ hq ?_ ?_ ?_ ?_)
    (kz_groverDiffusion [] _ envL _ 0 hq ?_ ?_ ?_ ?_)
  · rw [hkn]; exact hn
  · rw [hkn, hka]; exact hanc
  · rw [hkn, hka]; exact hfit
  · rw [hkn]; exact h
  · rw [hkn]; exact hn
  · rw [hkn, hka]; exact hanc
  · rw [hkn, hka]; exact hfit
  · rw [hkn]; exact h

theorem kz_groverProg {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env [])
    (hanc : (GExpr.var "n").eval env [] ≤ (GExpr.var "anc").eval env [])
    (hfit : 0 + (GExpr.var "anc").eval env [] + ((GExpr.var "n").eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env [] → q ≠ 0 + w)
    -- ⚠⚠ THE RECORD BAND BASE IS `rec + n`, NOT `rec`.  The program's classical register is
    -- PRIVATE and 0-BASED (`program[q: rec + n, c: n]`), so `FormalRV/QParamSpec/Parser.lean` resolves slot
    -- `c[i]` to the physical wire `<program qubits> + i = (rec + n) + i`.  Freshness stated at
    -- `rec + w` would be freshness at wires the program never writes — TRUE for free at every
    -- `W`-admitted point, and the proof below would then have nothing to feed `kz_recordBand`.
    -- ⚠ Still RAW, not `0 + (…)`: the record index escapes the `off` shift (see `kz_recordBand`).
    (hr : ∀ w : Nat, w < (GExpr.var "n").eval env [] →
      q ≠ (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env [] + w)
    (hkn : ∀ x : Nat, (GExpr.var "n").eval (("t", x) :: env) [] = (GExpr.var "n").eval env [])
    (hka : ∀ x : Nat, (GExpr.var "anc").eval (("t", x) :: env) [] = (GExpr.var "anc").eval env [])
    (hkr : ∀ x : Nat,
      ((GExpr.var "rec").add (GExpr.var "n")).eval (("i", x) :: env) []
        = (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env []) :
    KZ dim q [] envL 0 (elabAt groverGenv [] (fu + 17) env groverProg) := by
  show KZ dim q [] envL 0 (elabAt groverGenv [] (fu + 15 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "t" (.lit 0) (.var "k")
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  -- ★ THREE FACTORS, AND ONLY THE LAST ONE NEEDS `hr` — see `kz_groverIterations`.
  exact kz_seq (kz_hBand [] env envL _ 0 _ h)
    (kz_seq (kz_groverIterations env envL fu hq hn hanc hfit h hkn hka)
      (kz_recordBand [] env envL _ 0 _ _ h (fun x w hw => by rw [hkr x]; exact hr w hw)))

/-! ## §6. ★★★★★ `grover_A` -/

theorem grover_A_holds : FormalRV.QParamSpec.Grover.grover_A := by
  intro dim env _hw n k s anc rec _henv hW t _ht C hC j hj
  have hn := hW.hn
  have hanc := hW.hanc
  have hrec := hW.hrec
  have hdimW := hW.hdim
  have hqd : anc + j < dim := by omega
  have hkz : KZ dim (anc + j) [] (groverEnv n t s anc rec) 0
      (elabAt groverGenv [] 32 (groverEnv n t s anc rec) groverProg) := by
    refine kz_groverProg (groverEnv n t s anc rec) (groverEnv n t s anc rec) 15 hqd
      ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · show 2 ≤ n; omega
    · show n ≤ anc; omega
    · show 0 + anc + (n - 2 - 1) < dim; omega
    · intro w hw'
      have : w < n := hw'
      omega
    · intro w hw'
      have : w < n := hw'
      -- ★ THE RECORD BAND IS `[rec+n, rec+2n)`.  `W` gives `anc + (n−2) ≤ rec`, and `j < n − 2`,
      -- so the ancilla wire sits STRICTLY BELOW `rec` and a fortiori below `rec + n`.  The old
      -- `anc + j ≠ rec + w` was the same inequality one band lower; it is still true, but it is
      -- freshness against wires the program no longer touches, so it would not discharge this.
      show anc + j ≠ rec + n + w
      omega
  exact hkz C hC _ (zeroAt_pureOf dim (anc + j) _ hqd rfl)

/-! ## §6b. ★★★★★ THE WHOLE BAND `[n, rec + n)` — ANCILLAS **AND** PADDING, IN ONE THEOREM

⚠⚠ **THIS NEEDED NO NEW ARGUMENT, AND THE HANDOFF SAID IT DID.**  `Exercise/HANDOFF_PARSED_OBLIGATIONS.md`
listed "the untouched padding bands `[n, anc)` and `[anc + n − 2, rec + n)`" as a second unnamed
fact owed alongside the ancillas.  They are the SAME fact: `kz_groverProg` is stated at a GENERAL
wire `q` and excludes only the input band (`h`) and the record band (`hr`), so every wire between
them is covered by one instantiation.  `grover_A_holds` above is this theorem at `q = anc + j`.

★ THE ARITHMETIC IS ALL THAT DIFFERS, AND IT COMES STRAIGHT FROM `GroverW`:
  * `q < dim` — from `q < rec + n` and `hdim : rec + n + n ≤ dim`;
  * `q ∉ [0, n)` — from `hlo : n ≤ q`, which is the hypothesis;
  * `q ∉ [rec + n, rec + 2n)` — from `hhi : q < rec + n`, likewise.
So the three bands the `ensures` names above the inputs are ONE claim, not three.

⚠ WHAT IT DOES **NOT** COVER: the input band `[0, n)`.  That band is genuinely different — it is
not untouched, it is MEASURED and reset by `Circ.mzInto`, so it needs the release-cell rule
(`MeasAdderAncilla.zeroAt_mzInto_cell`) and a loop invariant, not a freshness argument.  Excluding
it here is the hypothesis `hlo`, not an oversight. -/
theorem grover_zeroAt_above_inputs (dim n k s anc rec : Nat)
    (hW : GroverW dim n k s anc rec) (q : Nat) (hlo : n ≤ q) (hhi : q < rec + n)
    (C : BaseCom dim) (hC : groverLower dim n k s anc rec = some C) :
    ZeroAt dim q (c_eval C (pureOf dim (fun _ => false))) := by
  have hn := hW.hn
  have hanc := hW.hanc
  have hrec := hW.hrec
  have hdimW := hW.hdim
  have hqd : q < dim := by omega
  have hkz : KZ dim q [] (groverEnv n k s anc rec) 0
      (elabAt groverGenv [] 32 (groverEnv n k s anc rec) groverProg) := by
    refine kz_groverProg (groverEnv n k s anc rec) (groverEnv n k s anc rec) 15 hqd
      ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · show 2 ≤ n; omega
    · show n ≤ anc; omega
    · show 0 + anc + (n - 2 - 1) < dim; omega
    · intro w hw'
      have : w < n := hw'
      show q ≠ 0 + w
      omega
    · intro w hw'
      have : w < n := hw'
      show q ≠ rec + n + w
      omega
  exact hkz C hC _ (zeroAt_pureOf dim q _ hqd rfl)

/-- ★ **CONTROL — THE BAND IS INHABITED, AND BY WIRES `grover_A_holds` CANNOT REACH.**

⚠ A `∀ C, … = some C → …` is met by REFUSAL, which is why §7 below exists; this control therefore
exhibits the lowering FIRST and only then reads the band.

★ THE POINT IS CHOSEN SO THAT ALL THREE SUB-BANDS ARE NON-EMPTY, which the `n = 4, anc = 4` point
used elsewhere in this file cannot do — there `[n, anc) = [4,4)` is EMPTY and the "padding below the
ancillas" case would be vacuously true.  At `dim = 15, n = 4, k = 1, s = 9, anc = 5, rec = 7`:

    inputs   [0, 4)      ← NOT covered here (measured, see §6b's ⚠)
    padding  [4, 5)      = {4}          ← below the ancillas
    ancillas [5, 7)      = {5, 6}       ← the only wires `grover_A_holds` gives
    padding  [7, 11)     = {7,…,10}     ← above the ancillas
    records  [11, 15)

Wires `4` and `9` are outside `[anc, anc + n − 2)`, so `grover_A_holds` — which quantifies
`j < n − 2` at `anc + j` — cannot produce either.  That is what makes this ATTRIBUTABLE to §6b. -/
theorem grover_zeroAt_above_inputs_covers_padding :
    (∃ C : BaseCom 15, groverLower 15 4 1 9 5 7 = some C ∧ 0 < comOps C)
      ∧ ∀ C : BaseCom 15, groverLower 15 4 1 9 5 7 = some C →
          ZeroAt 15 4 (c_eval C (pureOf 15 (fun _ => false)))
            ∧ ZeroAt 15 9 (c_eval C (pureOf 15 (fun _ => false))) := by
  have hW : GroverW 15 4 1 9 5 7 :=
    GroverW.mk (by omega) (by norm_num) (by omega) (by omega) (by omega)
  refine ⟨(grover_W_holds 15 (groverEnv 4 1 9 5 7) ⟨4, 1, 9, 5, 7, rfl, hW⟩).1, ?_⟩
  intro C hC
  exact ⟨grover_zeroAt_above_inputs 15 4 1 9 5 7 hW 4 (by omega) (by omega) C hC,
    grover_zeroAt_above_inputs 15 4 1 9 5 7 hW 9 (by omega) (by omega) C hC⟩

/-! ## §7. ANTI-VACUITY CONTROLS — `grover_A`'s `∀ C, … = some C → …` is not met by refusal -/

/-- ★ CONTROL 1.  At EVERY `W`-admitted point the lowering `grover_A` quantifies over EXISTS and
    does at least one operation — so the implication is discharged against a real `C`, never
    against `none`.  Reuses §11's `grover_W_holds`; no new walk. -/
theorem grover_A_premise_is_satisfiable (dim n t s anc rec : Nat)
    (hW : GroverW dim n t s anc rec) :
    ∃ C : BaseCom dim, groverLower dim n t s anc rec = some C ∧ 0 < comOps C :=
  (grover_W_holds dim (groverEnv n t s anc rec) ⟨n, t, s, anc, rec, rfl, hW⟩).1

/-- ★ CONTROL 2.  A point where the AND chain, the ancillas and the `.inv` are all LIVE and the
    band `j < n − 2` has TWO wires: `n = 4`, `k = t = 1`, `anc = 4`, `rec = 8`, `dim = 16`.

    ⚠ `dim` MOVED `12 → 16`, and NOT to make anything go through: `GroverW.hdim` is now
    `rec + n + n ≤ dim`, because the record band of this configuration is `[rec+n, rec+2n)`
    = `[12,16)`.  At `dim = 12` the point no longer satisfies `W` at all, so the control would be
    unstatable rather than merely unproved.  This is the SAME `16` `Grover.lean`'s
    `grover_W_is_inhabited_with_a_live_chain` moved to; the chain / ancilla / Toffoli content of
    the point is unchanged, and the two ancilla wires under test are still `{4,5}`. -/
theorem grover_A_lowering_exists_at_n_four :
    ∃ C : BaseCom 16, groverLower 16 4 1 9 4 8 = some C ∧ 0 < comOps C :=
  grover_A_premise_is_satisfiable 16 4 1 9 4 8
    (GroverW.mk (by omega) (by norm_num) (by omega) (by omega) (by omega))

/-- ★ CONTROL 3.  …and there `grover_A` really says something: BOTH ancillas are clean. -/
theorem grover_A_two_clean_ancillas :
    ∀ C : BaseCom 16, groverLower 16 4 1 9 4 8 = some C →
      ZeroAt 16 (4 + 0) (c_eval C (pureOf 16 (fun _ => false)))
        ∧ ZeroAt 16 (4 + 1) (c_eval C (pureOf 16 (fun _ => false))) := by
  intro C hC
  have hW : GroverW 16 4 1 9 4 8 :=
    GroverW.mk (by omega) (by norm_num) (by omega) (by omega) (by omega)
  have h := grover_A_holds 16 (groverEnv 4 1 9 4 8)
    ⟨4, 1, 9, 4, 8, rfl, hW⟩
    4 1 9 4 8 rfl hW 1 (Nat.le_refl 1) C hC
  exact ⟨h 0 (by omega), h 1 (by omega)⟩

/-- ★ CONTROL 4 — THE UNCOMPUTE IS LOAD-BEARING.  §1's rule needs the permutation to be `id`.
    The AND chain ALONE has permutation `andChainRun`, which is NOT `id`: at `off = 0`, `anc = 4`,
    `m = 0` it flips the ancilla label.  So §3 cannot be obtained gate-by-gate; it is the
    compute/kick/uncompute BLOCK that is diagonal. -/
theorem control_chain_alone_is_not_the_identity_permutation :
    andChainRun 0 4 0 (fun _ => true) 4 = false ∧ (fun (_ : Nat) => true) 4 = true := by
  refine ⟨?_, rfl⟩
  show Function.update (fun (_ : Nat) => true) (0 + 4)
      (xor ((fun (_ : Nat) => true) (0 + 4))
        ((fun (_ : Nat) => true) (0 + 0) && (fun (_ : Nat) => true) (0 + 1))) 4 = false
  rw [Function.update_self]
  rfl

/-- ★ CONTROL 5 — SHAPE.  The theorem IS the record's `A_holds` field: `groverSpec` accepts it
    in the `hA` slot with `grover_W_holds` already in the `hW` slot.  If `grover_A_holds` were a
    weakened restatement this would be a type error. -/
noncomputable def grover_A_fills_the_record
    (hS : FormalRV.QParamSpec.Grover.grover_S)
    (hRsym : FormalRV.QParamSpec.Grover.grover_R_count_symbolic)
    (hRd : FormalRV.QParamSpec.Grover.grover_R_depth)
    (hN : FormalRV.QParamSpec.Grover.grover_N) : FormalRV.QParamSpec.GadgetSpec :=
  FormalRV.QParamSpec.Grover.groverSpec FormalRV.QParamSpec.Grover.grover_W_holds hS grover_A_holds
    hRsym hRd hN

end FormalRV.QParamSpec.GroverAncilla

#verify_clean FormalRV.QParamSpec.GroverAncilla.grover_A_holds
#verify_clean FormalRV.QParamSpec.GroverAncilla.ez_unrollAsc_release
#verify_clean FormalRV.QParamSpec.GroverAncilla.kz_groverIterations
#verify_clean FormalRV.QParamSpec.GroverAncilla.grover_zeroAt_above_inputs
#verify_clean FormalRV.QParamSpec.GroverAncilla.grover_zeroAt_above_inputs_covers_padding
#verify_clean FormalRV.QParamSpec.GroverAncilla.proj_comm_of_basisAct_id
#verify_clean FormalRV.QParamSpec.GroverAncilla.kz_mcz_call
#verify_clean FormalRV.QParamSpec.GroverAncilla.grover_A_premise_is_satisfiable
#verify_clean FormalRV.QParamSpec.GroverAncilla.grover_A_two_clean_ancillas
#verify_clean FormalRV.QParamSpec.GroverAncilla.control_chain_alone_is_not_the_identity_permutation
-- ★ the slot pin: this is what proves `grover_A_holds` IS the record field and not a lookalike.
#verify_clean FormalRV.QParamSpec.GroverAncilla.grover_A_fills_the_record

-- ★★★★★ §2.3 — LEAF FRESHNESS, the strengthening the `.ctrl` arm needs
#verify_clean FormalRV.QParamSpec.GroverAncilla.pz_of_freshC
#verify_clean FormalRV.QParamSpec.GroverAncilla.freshC_control?
#verify_clean FormalRV.QParamSpec.GroverAncilla.kz_of_kf
#verify_clean FormalRV.QParamSpec.GroverAncilla.kf_seq
#verify_clean FormalRV.QParamSpec.GroverAncilla.kf_embed
#verify_clean FormalRV.QParamSpec.GroverAncilla.kf_ctrl_general
#verify_clean FormalRV.QParamSpec.GroverAncilla.kf_ctrl_Rz
#verify_clean FormalRV.QParamSpec.GroverAncilla.kz_ctrl_Rz

-- reparse-2026-08-29
