/-
  FormalRV.Examples.Grover.Ancilla — ★★★★★ `grover_A` IS DISCHARGED.  Grover is 5 of 6.

  `grover_A_holds : FormalRV.Examples.Grover.Spec.grover_A` — the SHIPPED `def` (`Grover.lean:706`),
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

  ⚠ `andChain_compute_uncompute` (FormalRV.Examples.Grover.Mcz.lean:436) is NOT sufficient by itself: it lives on the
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
  `FormalRV/Examples/Grover/GroverLegacy.prog`), and `FormalRV/QParamSpec/Parser.lean` resolves the PROGRAM's slot `c[i]`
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
  (`FormalRV.Examples.DJ.Spec.recCell_minusAt`, `FormalRV.Examples.Grover.Mcz.gN_recCell_pure`), which gained one.  The reason is structural:
  those compute the cell's ACTION, where a pre-set record would cancel the XOR write and misfire
  the reset; this column only transports `ZeroAt` at wire `anc + j`, and `W`'s band layout
  (`n ≤ anc`, `anc + (n−2) ≤ rec`) puts that wire outside both `{i}` and `{(rec+n)+i}` — the
  second set is now HIGHER than it was, so the separation argument is if anything slacker.
  Freshness is the whole argument, so ancilla cleanliness holds at every record value.

  NO new semantics: every `KZ`/`PZ` is a Prop over `c_eval` and `Circ.toBaseCom`, the unitary is
  EXTRACTED from the lowering by the shipped `comUnitary`, and the only bridge is the shipped
  `c_eval_of_comUnitary`.
-/
import FormalRV.Examples.Grover.Diffusion
-- ★ THE ONE STRUCTURAL TRAVERSAL: `KZ`'s `skip`/`⨾`/`unrollAsc` walk is an INSTANCE of
-- `FormalRV.QParamSpec.Core.Ledger`, shared with `KSk` (GroverInit) and MeasAdder's five columns.
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.Verifier.ProofGate
import FormalRV.QParamSpec.Basis.AncillaFreshness
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness
open FormalRV.QParamSpec.BasisTransport

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.BQAlgo
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary c_eval_of_comUnitary)
open FormalRV.Examples.Grover.Spec
open FormalRV.Examples.Grover.Spec.L1
open FormalRV.Examples.Grover.Mcz
open FormalRV.QParamSpec (comOps)
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- ⚠ NOT a raise: Lean's default is 200000 and this file lives inside it.  The `1000000` that
-- stood here was headroom for `Circ.mzRecord`'s longer readout cell and is no longer needed.
set_option maxHeartbeats 200000

namespace FormalRV.Examples.Grover.Ancilla

/-! ## §1-§2.3 THE PER-WIRE TRANSPORT CALCULUS MOVED OUT — `Basis/AncillaFreshness.lean`

★ `PZ`/`KZ`, `BitAt`/`PB`/`KB`, the loop RELEASE rule and leaf FRESHNESS are general: they say
whether a circuit keeps a wire at `|0>`, which every ancilla-cleanliness obligation in the tree
is written in.  Seventeen `Audit/` sites already reached them through this file.  Opened above. -/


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
    rail.**  `FormalRV.Examples.DJ.Spec.recCell_minusAt` and `FormalRV.Examples.Grover.Mcz.gN_recCell_pure` must know the record starts at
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

theorem grover_A_holds : FormalRV.Examples.Grover.Spec.grover_A := by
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
(`FormalRV.Examples.MeasAdder.Ancilla.zeroAt_mzInto_cell`) and a loop invariant, not a freshness argument.  Excluding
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
    (hS : FormalRV.Examples.Grover.Spec.grover_S)
    (hRsym : FormalRV.Examples.Grover.Spec.grover_R_count_symbolic)
    (hRd : FormalRV.Examples.Grover.Spec.grover_R_depth)
    (hN : FormalRV.Examples.Grover.Spec.grover_N) : FormalRV.QParamSpec.GadgetSpec :=
  FormalRV.Examples.Grover.Spec.groverSpec FormalRV.Examples.Grover.Spec.grover_W_holds hS grover_A_holds
    hRsym hRd hN

end FormalRV.Examples.Grover.Ancilla

#verify_clean FormalRV.Examples.Grover.Ancilla.grover_A_holds
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.ez_unrollAsc_release
#verify_clean FormalRV.Examples.Grover.Ancilla.kz_groverIterations
#verify_clean FormalRV.Examples.Grover.Ancilla.grover_zeroAt_above_inputs
#verify_clean FormalRV.Examples.Grover.Ancilla.grover_zeroAt_above_inputs_covers_padding
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.proj_comm_of_basisAct_id
#verify_clean FormalRV.Examples.Grover.Ancilla.kz_mcz_call
#verify_clean FormalRV.Examples.Grover.Ancilla.grover_A_premise_is_satisfiable
#verify_clean FormalRV.Examples.Grover.Ancilla.grover_A_two_clean_ancillas
#verify_clean FormalRV.Examples.Grover.Ancilla.control_chain_alone_is_not_the_identity_permutation
-- ★ the slot pin: this is what proves `grover_A_holds` IS the record field and not a lookalike.
#verify_clean FormalRV.Examples.Grover.Ancilla.grover_A_fills_the_record

-- ★★★★★ §2.3 — LEAF FRESHNESS, the strengthening the `.ctrl` arm needs
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.pz_of_freshC
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.freshC_control?
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.kz_of_kf
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.kf_seq
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.kf_embed
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.kf_ctrl_general
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.kf_ctrl_Rz
#verify_clean FormalRV.QParamSpec.BasisAncillaFreshness.kz_ctrl_Rz

-- reparse-2026-08-29
