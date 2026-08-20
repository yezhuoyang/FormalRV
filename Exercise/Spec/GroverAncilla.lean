/-
  Exercise.Spec.GroverAncilla — ★★★★★ `grover_A` IS DISCHARGED.  Grover is 5 of 6.

  `grover_A_holds : Exercise.Spec.Grover.grover_A` — the SHIPPED `def` (`Grover.lean:706`),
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
  `Exercise/programs/Grover.prog`), and `Exercise/Parser.lean` resolves the PROGRAM's slot `c[i]`
  to the physical wire `<program qubits> + i = (rec + n) + i`.  So
  `Exercise.Programs.grover`'s readout band is `Circ.mzInto (v "i") (add (add (v "rec") (v "n"))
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
import Exercise.Spec.GroverDiffusion
-- ★ THE ONE STRUCTURAL TRAVERSAL: `KZ`'s `skip`/`⨾`/`unrollAsc` walk is an INSTANCE of
-- `Exercise.Core.Ledger`, shared with `KSk` (GroverInit) and MeasAdder's five columns.
import Exercise.Core.Ledger
import FormalRV.Verifier.ProofGate

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.BQAlgo
open FormalRV.Lang (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary c_eval_of_comUnitary)
open Exercise.Spec.Grover
open Exercise.Spec.Grover.L1
open Exercise.Spec.GroverMcz
open Exercise.Spec (comOps)
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- ⚠ NOT a raise: Lean's default is 200000 and this file lives inside it.  The `1000000` that
-- stood here was headroom for `Circ.mzRecord`'s longer readout cell and is no longer needed.
set_option maxHeartbeats 200000

namespace Exercise.Spec.GroverAncilla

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

/-- ★ **`KZ` IS AN INSTANCE OF THE ONE TRAVERSAL** (`Exercise/Core/Ledger.lean`).  The carrier is
    `Unit`: this column transports a PROPERTY (ancilla cleanliness at wire `q`), not a value, so
    the monoid is the trivial one.  The walk itself — `skip`, `⨾`, `unrollAsc` — is the same walk
    the amplitude column (`KSk`) and MeasAdder's five columns use, and it is derived once. -/
def kzLedger (dim q : Nat) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    Exercise.Core.Ledger Unit :=
  Exercise.Core.Ledger.ofProp (KZ dim q aenv envL off) (kz_skip aenv envL off)
    (fun ha hb => kz_seq ha hb)

theorem kz_unrollAsc {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {g : Nat → Circ} :
    ∀ m : Nat, (∀ i, i < m → KZ dim q aenv envL off (g i)) →
      KZ dim q aenv envL off (FormalRV.Lang.unrollAsc g m) :=
  (kzLedger dim q aenv envL off).unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl)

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
  rw [FormalRV.Lang.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.Lang.elab_H]
  refine kz_H aenv envL off _ ?_
  have hh := h i (by omega)
  show q ≠ off + (0 + i)
  omega

theorem kz_xBand {dim q : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env aenv → q ≠ off + w) :
    KZ dim q aenv envL off
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) := by
  rw [FormalRV.Lang.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.Lang.elab_X]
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
  rw [FormalRV.Lang.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.Lang.elab_ite]
  by_cases hb : (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + i) :: env) aenv = true
  · rw [if_pos hb, FormalRV.Lang.elab_skip]
    exact kz_skip aenv envL off
  · rw [if_neg hb, FormalRV.Lang.elab_X]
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
  rw [FormalRV.Lang.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  have hh := h i (by omega)
  have hhr := hr (0 + i) i (by omega)
  -- ★ ONE STEP SHORTER: no `elab_seq`/`elab_CX` pair inside the `cif` body any more.
  rw [Circ.mzInto, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_measure,
    FormalRV.Lang.elab_cif, FormalRV.Lang.elab_X]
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
  rw [FormalRV.Lang.elab_call_idM groverGenv aenv (fu + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q aenv envL off (elabAt groverGenv aenv (fu + 9 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i")))))
  rw [FormalRV.Lang.elab_seq, FormalRV.Lang.elab_seq]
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
      (elabAt groverGenv aenv (fu + 13) env Exercise.Programs.groverDiffusion) := by
  show KZ dim q aenv envL off (elabAt groverGenv aenv (fu + 9 + 1 + 1 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))))
  rw [FormalRV.Lang.elab_seq, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_seq,
    FormalRV.Lang.elab_seq]
  exact kz_seq (kz_hBand aenv env envL _ off _ h)
    (kz_seq (kz_xBand aenv env envL _ off _ h)
      (kz_seq (kz_mcz_call aenv env envL _ off _ _ hq hn hanc hfit)
        (kz_seq (kz_xBand aenv env envL _ off _ h)
          (kz_hBand aenv env envL _ off _ h))))

theorem kz_groverProg {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env [])
    (hanc : (GExpr.var "n").eval env [] ≤ (GExpr.var "anc").eval env [])
    (hfit : 0 + (GExpr.var "anc").eval env [] + ((GExpr.var "n").eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env [] → q ≠ 0 + w)
    -- ⚠⚠ THE RECORD BAND BASE IS `rec + n`, NOT `rec`.  The program's classical register is
    -- PRIVATE and 0-BASED (`program[q: rec + n, c: n]`), so `Exercise/Parser.lean` resolves slot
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
            ⨾ Exercise.Programs.groverDiffusion)
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))))
  rw [FormalRV.Lang.elab_seq, FormalRV.Lang.elab_seq]
  refine kz_seq (kz_hBand [] env envL _ 0 _ h) (kz_seq ?_
    (kz_recordBand [] env envL _ 0 _ _ h (fun x w hw => by rw [hkr x]; exact hr w hw)))
  rw [FormalRV.Lang.elab_forRange]
  refine kz_unrollAsc _ (fun i _ => ?_)
  rw [FormalRV.Lang.elab_seq]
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

/-! ## §6. ★★★★★ `grover_A` -/

theorem grover_A_holds : Exercise.Spec.Grover.grover_A := by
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
    (hS : Exercise.Spec.Grover.grover_S)
    (hRsym : Exercise.Spec.Grover.grover_R_count_symbolic)
    (hRd : Exercise.Spec.Grover.grover_R_depth)
    (hN : Exercise.Spec.Grover.grover_N) : Exercise.Spec.GadgetSpec :=
  Exercise.Spec.Grover.groverSpec Exercise.Spec.Grover.grover_W_holds hS grover_A_holds
    hRsym hRd hN

end Exercise.Spec.GroverAncilla

#verify_clean Exercise.Spec.GroverAncilla.grover_A_holds
#verify_clean Exercise.Spec.GroverAncilla.proj_comm_of_basisAct_id
#verify_clean Exercise.Spec.GroverAncilla.kz_mcz_call
#verify_clean Exercise.Spec.GroverAncilla.grover_A_premise_is_satisfiable
#verify_clean Exercise.Spec.GroverAncilla.grover_A_two_clean_ancillas
#verify_clean Exercise.Spec.GroverAncilla.control_chain_alone_is_not_the_identity_permutation
-- ★ the slot pin: this is what proves `grover_A_holds` IS the record field and not a lookalike.
#verify_clean Exercise.Spec.GroverAncilla.grover_A_fills_the_record
