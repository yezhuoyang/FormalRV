/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith
  ════════════════════════════════════════════════════════════════════
  ★ CERTIFICATE tier.  **THE FOUR ARITHMETIC GADGETS' MISSING ANTI-VACUITY CLAUSES.**

  A census of `rulesOut*` theorems in `IdealQFT/` covers 25 of the ideal-QFT program's 33 reachable
  gadgets.  Four of the eight uncovered ones are the arithmetic gadgets:

      cuccaroAdder    mulInPlaceConst    gRunwayAdd    maskedPhaseFlips

  This module discharges an anti-vacuity clause for each, **each with an attributable control** in
  the style of `CertInstances.copyWindow_rulesOutIdentity` + `…_fails_at_zero`: a companion theorem
  showing exactly when the clause FAILS, so the clause is seen to have teeth rather than asserted to.

  ## The measure is a COUNT, on the H-faithful rail

  Non-triviality here is `SignedLoweringCert.comOps` — the number of `embedU`/`meas` LEAVES in the
  lowered `BaseCom`.  That is deliberate and it is what makes these statements survive the vacuity
  modes this column keeps rediscovering:

  * **V1** (a spec `Circ.skip` satisfies) — `comOps Com.cskip = 0`, so a skip cannot discharge
    `0 < comOps`.
  * **V2** (empty range / width 0) — `toBaseCom`'s loop arms fold from `some Com.cskip`, so an empty
    loop contributes 0.  §1's and §2's controls exhibit exactly that, at the gadget's own width
    parameter.
  * **V7** (non-triviality by SHAPE) — `≠ Com.cskip` and "has a `useq` head" are both satisfied by
    the ZERO-WIDTH Cuccaro adder, which lowers to `Com.useq Com.cskip Com.cskip`
    (`cuccaroAdder_at_zero_width_is_a_useq_of_skips` + `…_passes_the_retired_shape_tests`).  The
    count is 0 there, so the count is not fooled by what the shape tests were fooled by.
  * **V5** (a statement about a TRANSCRIBED body) — §1 and §2 are about
    `Circ.expand idealEnv … (Circ.call "<gadget>" args)`, i.e. the SHIPPED library body inlined
    through the SHIPPED program environment; §3 and §4 are about the body `idealEnv.find` returns.
    Every one of those is pinned by `rfl` (`cuccaroAdder_expands_to_cAdderB`, `gRunwayAdd_expands`,
    `mpfBody_is_library`, `mulInPlaceBodyA_is_library`).  `gRunwayAdd_expansion_is_rwAdder`
    additionally identifies the expansion with `Runway/Base.rwAdder`, the object the existing runway
    column certifies, so this module is not a parallel transcription of it.
  * **D6 / under-fuelling** — `*_expansion_hasCall_false` records that the expansions really are
    call-free, so `toBaseCom` is not returning `none` (which would make every claim vacuous).
  * **V4** (jointly unsatisfiable hypotheses) — each `rulesOut` theorem is paired with a CONCRETE
    inhabitation (`cuccaroAdder_rulesOutIdentity_hypotheses_inhabited`,
    `gRunwayAdd_rulesOutIdentity_at_the_shipped_parameters`,
    `maskedPhaseFlips_rulesOutIdentity_hypotheses_inhabited`).

  ## ⚠ TWO FINDINGS, recorded rather than smoothed over

  **(1) `RunwayHasAPiece` does not rule out the identity.**  `GadgetSpecs.RunwayHasAPiece`
  (`:307`, discharged as `CertInstances.runway_hasAPiece`) exists "precisely to stop the fold being
  empty".  It guards the OUTER piece loop and nothing else.
  `gRunwayAdd_pieceCount_alone_does_not_ruleOutIdentity` exhibits parameters at which
  `RunwayHasAPiece` holds, the piece count is POSITIVE, and the gadget still lowers to a `BaseCom`
  with `comOps = 0` — because each piece is a `pieceLen`-wide Cuccaro adder and `pieceLen = 0` empties
  the inner chains.  ⇒ the runway's anti-vacuity needs BOTH `0 < pieceCount` and `0 < pieceLen`,
  which is what `gRunwayAdd_rulesOutIdentity` demands.

  **(2) `maskedPhaseFlips`' anti-vacuity is a PHASE count and it reproduces the shipped defect.**
  `GadgetSpecs.MaskedPhaseFlipsIsDiagonal f g := g = f` — the gadget moves NOTHING, so no
  `applyNat`-style bit-value spec can see it, and `CertInstances.maskedPhaseFlips_needsPhaseClause`
  records that `Circ.skip` satisfies the diagonality clause too.  The clause supplied here is
  therefore stated on the DENSITY rail, where `Circ.CZ` has semantics
  (`GE2021/PhaseLayerSemantics`), and it counts emitted controlled-`Z`s.  Its control is not a
  hypothetical: `mpfTableBit_of_unbound_table` + `maskedPhaseFlips_is_the_identity_when_Tbar_is_unbound`
  prove that when `Tbar` is not bound in the `ArrEnv`, `GExpr.eval` resolves the table read to `0`,
  every guard is false, and the whole gadget lowers with `comOps = 0` — which is exactly the defect
  `GE2021Paper.lean:1345-1360` records as having been SHIPPED.  `maskedPhaseFlips_count_discriminates`
  puts the two runs side by side at one circuit and one parameter set.

  ## What is NOT claimed

  These are non-triviality theorems about the LOWERED PROGRAM.  They say the gadget emits real gates
  at non-degenerate parameters; they say nothing about what those gates compute.  The value column
  for these gadgets lives elsewhere (`Runway/Functional`, `Coset/Functional`, `CertInstances` §18+).

  `mulInPlaceConst` is treated ARITHMETICALLY rather than by count (§4): its three stages are calls
  whose full expansion is a windowed shift-and-add, and the vacuity that has actually bitten this
  repo there is not an empty loop but a DEGENERATE CONSTANT — `GE2021Paper.lean:1240-1246` records
  `Ninv = 4111` at `bits = 6`, where truncated `Nat` subtraction made the uncompute's constant `0`
  and the third stage an add-of-zero, with all 83 guards passing.  §4 states the clause that rules
  that out and proves the shipped defect's parameters violate it.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
import FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics
import FormalRV.Shor.ProgramAdapters.SignedLoweringCert
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.SignedTopLevel (comOps)

set_option autoImplicit false

/-! ## §0. `comOps` THROUGH THE THREE LOWERING FOLDS

`CircBaseComBridge` gives `toBaseCom` of each loop form as an explicit `List` fold seeded at
`Com.cskip`.  These push `comOps` through those folds, so a per-cell count becomes a whole-loop
count.  ⚠ The seed is the reason an empty range contributes ZERO — that is V2, and §1/§2's controls
are exactly it. -/

theorem comOps_foldl_useq {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ (l : List Nat) (c0 : BaseCom dim),
      comOps (l.foldl (fun a k => Com.useq a (cell k)) c0)
        = comOps c0 + (l.map (fun k => comOps (cell k))).sum := by
  intro l
  induction l with
  | nil => intro c0; simp
  | cons k ks ih =>
      intro c0
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      show comOps c0 + comOps (cell k) + _ = _
      omega

theorem comOps_foldr_useq {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ (l : List Nat),
      comOps (l.foldr (fun k a => Com.useq (cell k) a) (Com.cskip : BaseCom dim))
        = (l.map (fun k => comOps (cell k))).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      show comOps (cell k) + comOps _ = _
      rw [ih]

theorem sum_map_const (g : Nat → Nat) (m : Nat) (h : ∀ k, g k = m) :
    ∀ l : List Nat, (l.map g).sum = l.length * m := by
  intro l
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, h a]; ring

theorem forRange_comOps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (m : Nat)
    (hbody : ∀ k, ∃ C : BaseCom dim,
        b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C ∧ comOps C = m) :
    ∃ C : BaseCom dim, (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some C
      ∧ comOps C = (hi.eval env aenv - lo.eval env aenv) * m := by
  choose cell hcell hm using hbody
  refine ⟨_, toBaseCom_forRange_foldl dim aenv env off v lo hi b cell hcell, ?_⟩
  rw [comOps_foldl_useq, sum_map_const _ m hm, List.length_range]
  show 0 + _ = _
  omega

theorem forRangeH_comOps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (m : Nat)
    (hbody : ∀ k, ∃ C : BaseCom dim,
        b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C ∧ comOps C = m) :
    ∃ C : BaseCom dim, (Circ.forRangeH v lo hi b).toBaseCom aenv dim env off = some C
      ∧ comOps C = (hi.eval env aenv - lo.eval env aenv) * m := by
  choose cell hcell hm using hbody
  refine ⟨_, toBaseCom_forRangeH_foldr dim aenv env off v lo hi b cell hcell, ?_⟩
  rw [comOps_foldr_useq, sum_map_const _ m hm, List.length_range]

theorem forRangeDown_comOps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ) (m : Nat)
    (hbody : ∀ k, ∃ C : BaseCom dim,
        b.toBaseCom aenv dim ((v, k) :: env) off = some C ∧ comOps C = m) :
    ∃ C : BaseCom dim, (Circ.forRangeDown v hi b).toBaseCom aenv dim env off = some C
      ∧ comOps C = hi.eval env aenv * m := by
  choose cell hcell hm using hbody
  refine ⟨_, toBaseCom_forRangeDown_foldl dim aenv env off v hi b cell hcell, ?_⟩
  rw [comOps_foldl_useq, sum_map_const _ m hm, List.length_reverse, List.length_range]
  show 0 + _ = _
  omega

theorem seq_comOps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (ma mb : Nat)
    (ha : ∃ C : BaseCom dim, a.toBaseCom aenv dim env off = some C ∧ comOps C = ma)
    (hb : ∃ C : BaseCom dim, b.toBaseCom aenv dim env off = some C ∧ comOps C = mb) :
    ∃ C : BaseCom dim, (Circ.seq a b).toBaseCom aenv dim env off = some C
      ∧ comOps C = ma + mb := by
  obtain ⟨x, hx, hmx⟩ := ha
  obtain ⟨y, hy, hmy⟩ := hb
  refine ⟨_, toBaseCom_seq dim aenv env off a b x y hx hy, ?_⟩
  show comOps x + comOps y = _
  omega

/-! ## §1. ★ `cuccaroAdder`

Body (`GidneyPrograms.lean:611-613`), anchored by `Coset/Bodies.cuccaroAdderBody_is_library`:

    cuccaroAdder n q = cuccaroMajChain n q ⨾ cuccaroUmaChainRev n q

Both callees are loops of a three-gate leaf (`MAJ` = CX;CX;CCX, `UMA` = CCX;CX;CX), each gate lowering
to one `Com.embedU`, so the INLINED adder lowers to exactly `6·n` `comOps` leaves.
`Runway/Base.cAdderB` is that inlined form at symbolic parameters;
`cuccaroAdder_expands_to_cAdderB` pins it to the shipped `idealEnv` entry by `rfl`.

⚠ The pre-existing `CertInstances.cuccaroChain_rulesOutIdentity` discharges
`GadgetSpecs.CuccaroChainRulesOutIdentity`, which is a statement about `MajRel` on a machine state —
it never mentions the adder's circuit and it cannot see an empty chain.  This section supplies the
circuit-level clause it does not. -/

open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

theorem cMajBodyB_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (qE : GExpr) :
    ∃ C : BaseCom dim, (cMajBodyB qE).toBaseCom aenv dim env off = some C ∧ comOps C = 3 :=
  ⟨_, rfl, rfl⟩

theorem cUmaBodyB_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (qE : GExpr) :
    ∃ C : BaseCom dim, (cUmaBodyB qE).toBaseCom aenv dim env off = some C ∧ comOps C = 3 :=
  ⟨_, rfl, rfl⟩

theorem cAdderB_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (nE qE : GExpr) :
    ∃ C : BaseCom dim, (cAdderB nE qE).toBaseCom aenv dim env off = some C
      ∧ comOps C = 6 * nE.eval env aenv := by
  have hH := forRangeH_comOps (dim := dim) aenv env off "k" (.lit 0) nE (cMajBodyB qE) 3
    (fun k => cMajBodyB_comOps dim aenv _ off qE)
  have hD := forRangeDown_comOps (dim := dim) aenv env off "k" nE (cUmaBodyB qE) 3
    (fun k => cUmaBodyB_comOps dim aenv _ off qE)
  obtain ⟨C, hres, hm⟩ := seq_comOps aenv env off _ _ _ _ hH hD
  refine ⟨C, hres, ?_⟩
  rw [hm]
  show (nE.eval env aenv - (0 : Nat)) * 3 + nE.eval env aenv * 3 = _
  omega

/-! ### The RELOCATED leaf's `comOps`, on a BRANCHING body

The relocated MAJ/UMA cells are `Circ.ite`s, so `toBaseCom` picks a branch.  BOTH branches are
three gates (`CX;CX;CCX` and `CCX;CX;CX`), so the count is 3 either way and the per-piece total is
still `6·n`.  `ite_comOps` is the generic rule that makes that argument; `mpfCell_comOps` (§3) is
the special case for `ite p (CZ a b) skip` and does not generalise. -/

theorem ite_comOps {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (pe : GPred) (a b : Circ) (m : Nat)
    (ha : ∃ C : BaseCom dim, a.toBaseCom aenv dim env off = some C ∧ comOps C = m)
    (hb : ∃ C : BaseCom dim, b.toBaseCom aenv dim env off = some C ∧ comOps C = m) :
    ∃ C : BaseCom dim, (Circ.ite pe a b).toBaseCom aenv dim env off = some C ∧ comOps C = m := by
  cases hp : pe.eval env aenv
  · obtain ⟨C, hC, hm⟩ := hb
    refine ⟨C, ?_, hm⟩
    show (if pe.eval env aenv then _ else _) = _
    rw [hp]; exact hC
  · obtain ⟨C, hC, hm⟩ := ha
    refine ⟨C, ?_, hm⟩
    show (if pe.eval env aenv then _ else _) = _
    rw [hp]; exact hC

theorem cRelocMajBodyB_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (nE accE addE : GExpr) :
    ∃ C : BaseCom dim, (cRelocMajBodyB nE accE addE).toBaseCom aenv dim env off = some C
      ∧ comOps C = 3 :=
  ite_comOps aenv env off _ _ _ 3 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩

theorem cRelocUmaBodyB_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (nE accE addE : GExpr) :
    ∃ C : BaseCom dim, (cRelocUmaBodyB nE accE addE).toBaseCom aenv dim env off = some C
      ∧ comOps C = 3 :=
  ite_comOps aenv env off _ _ _ 3 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩

theorem cRelocAdderB_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (nE accE addE : GExpr) :
    ∃ C : BaseCom dim, (cRelocAdderB nE accE addE).toBaseCom aenv dim env off = some C
      ∧ comOps C = 6 * nE.eval env aenv := by
  have hM := forRange_comOps (dim := dim) aenv env off "k" (.lit 0) nE
    (cRelocMajBodyB nE accE addE) 3 (fun k => cRelocMajBodyB_comOps dim aenv _ off nE accE addE)
  have hU := forRange_comOps (dim := dim) aenv env off "k" (.lit 0) nE
    (cRelocUmaBodyB nE accE addE) 3 (fun k => cRelocUmaBodyB_comOps dim aenv _ off nE accE addE)
  obtain ⟨C, hres, hm⟩ := seq_comOps aenv env off _ _ _ _ hM hU
  refine ⟨C, hres, ?_⟩
  rw [hm]
  show (nE.eval env aenv - (0 : Nat)) * 3 + (nE.eval env aenv - (0 : Nat)) * 3 = _
  omega

open FormalRV.Shor.Program.GE2021IdealQFT (idealEnv)

/-- ★★★★★ **THE ANCHOR** — the shipped `cuccaroAdder`, inlined through the ideal-QFT program's own
gadget environment, IS the base-symbolic Cuccaro adder.  `rfl`, at every argument expression: edit
either chain and this line fails, and every claim below fails with it. -/
theorem cuccaroAdder_expands_to_cAdderB (nE qE : GExpr) :
    Circ.expand idealEnv 3 (.call "cuccaroAdder" [nE, qE] MapExpr.idM) = cAdderB nE qE := rfl

theorem cuccaroAdder_lowers_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (nE qE : GExpr) :
    ∃ C : BaseCom dim,
      (Circ.expand idealEnv 3 (.call "cuccaroAdder" [nE, qE] MapExpr.idM)).toBaseCom aenv dim env off = some C
        ∧ comOps C = 6 * nE.eval env aenv := by
  rw [cuccaroAdder_expands_to_cAdderB]
  exact cAdderB_comOps dim aenv env off nE qE

/-- ★★★★★ **`cuccaroAdder` RULES OUT THE IDENTITY** — at every positive width, at every argument
expression, environment, offset and `dim`, the shipped adder lowers to a `BaseCom` that emits at
least one gate.

⚠ `0 < nE.eval env aenv` is the GADGET'S OWN width parameter, not a prover-chosen one; the
control below shows it is necessary. -/
theorem cuccaroAdder_rulesOutIdentity (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (nE qE : GExpr) (hn : 0 < nE.eval env aenv) :
    ∃ C : BaseCom dim,
      (Circ.expand idealEnv 3 (.call "cuccaroAdder" [nE, qE] MapExpr.idM)).toBaseCom aenv dim env off = some C
        ∧ 0 < comOps C := by
  obtain ⟨C, hC, hm⟩ := cuccaroAdder_lowers_comOps dim aenv env off nE qE
  exact ⟨C, hC, by omega⟩

/-- ⚠ **THE ATTRIBUTABLE CONTROL** — at width `0` the clause is FALSE, and not for a subtle reason:
BOTH chains are empty, `toBaseCom`'s folds return their `Com.cskip` seeds, and EVERY lowering of the
gadget has `comOps = 0`.  Stated for an arbitrary lowering `C` so it cannot be dodged by picking a
different witness. -/
theorem cuccaroAdder_rulesOutIdentity_fails_at_zero (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (nE qE : GExpr) (hn : nE.eval env aenv = 0) (C : BaseCom dim)
    (hC : (Circ.expand idealEnv 3 (.call "cuccaroAdder" [nE, qE] MapExpr.idM)).toBaseCom aenv dim env off
        = some C) :
    comOps C = 0 := by
  obtain ⟨C', hC', hm⟩ := cuccaroAdder_lowers_comOps dim aenv env off nE qE
  have hCC : C = C' := by rw [hC] at hC'; exact Option.some.inj hC'
  rw [hCC, hm, hn, Nat.mul_zero]

/-! ## §2. ★ `gRunwayAdd` — and the gap `RunwayHasAPiece` leaves open

Body (`GE2021Paper.lean:133-142`), AFTER the contiguous-encoding repair:

    gRunwayAdd bits gSep pieceLen q
      = forRange p < PC (relocAdder pieceLen (q + p·pieceLen)
                                    (q + PC·pieceLen + p·(pieceLen+1)))
      with PC = ⌈(bits+gSep-1)/gSep⌉

i.e. `PC` RELOCATED Cuccaro adds whose accumulator bands tile `[q, q + PC·pieceLen)` flush —
`PC·pieceLen` is `anc/estimate_costs.py:166`'s `reg_len` — and whose addend+carry bands sit
immediately above.  (Pre-repair it was `cuccaroAdder pieceLen (q + p·(2·pieceLen+1))`, the
INTERLEAVED layout.)

Two nested vacuity sources, not one: the PIECE loop can be empty, and each PIECE can be empty.
`GadgetSpecs.RunwayHasAPiece` (discharged as `CertInstances.runway_hasAPiece`) addresses only the
first. -/

/-- ★★★★★ **THE ANCHOR** — the shipped runway adder, inlined through `idealEnv`, is the piece loop
over the RELOCATED Cuccaro adder: contiguous accumulator band, contiguous addend band.  `rfl`, at
every argument expression, so it keeps its anti-lookalike teeth (edit either shipped chain and the
line fails).

⚠ THIS IS THE ONLY STATEMENT IN THE MODULE THAT THE REPAIR CHANGES.  The pre-repair right-hand
side named the interleaved base `qE + p·(2·pieceLen+1)` and the `cuccaroAdder` leaf; both moved.
Fuel 4 is still exactly sufficient (fuel 3 leaves calls), so `gRunwayAdd_expansion_hasCall_false`
needs no change. -/
theorem gRunwayAdd_expands (bitsE gSepE pieceLenE qE : GExpr) :
    Circ.expand idealEnv 4 (.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, qE] MapExpr.idM)
      = Circ.forRange "p" (.lit 0)
          (.div (.sub (.add bitsE gSepE) (.lit 1)) gSepE)
          (cRelocAdderB pieceLenE
            (.add qE (.mul (.var "p") pieceLenE))
            (.add (.add qE (.mul (.div (.sub (.add bitsE gSepE) (.lit 1)) gSepE) pieceLenE))
                  (.mul (.var "p") (.add pieceLenE (.lit 1))))) := rfl

/-- …and it is the SAME OBJECT the existing runway certificate column is about
(`Runway/Base.rwAdder`), so §2 is not a parallel transcription. -/
theorem gRunwayAdd_expansion_is_rwAdder :
    Circ.expand idealEnv 4
        (.call "gRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen", .var "q"] MapExpr.idM) = rwAdder := rfl

theorem gRunwayAdd_lowers_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (bitsE gSepE pieceLenE qE : GExpr) (pieceLen : Nat)
    (hpl : ∀ j, pieceLenE.eval (("p", j) :: env) aenv = pieceLen) :
    ∃ C : BaseCom dim,
      (Circ.expand idealEnv 4
          (.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, qE] MapExpr.idM)).toBaseCom aenv dim env off = some C
        ∧ comOps C
            = ((bitsE.eval env aenv + gSepE.eval env aenv - 1) / gSepE.eval env aenv)
                * (6 * pieceLen) := by
  rw [gRunwayAdd_expands]
  have hbody : ∀ k, ∃ C : BaseCom dim,
      (cRelocAdderB pieceLenE
          (.add qE (.mul (.var "p") pieceLenE))
          (.add (.add qE (.mul (.div (.sub (.add bitsE gSepE) (.lit 1)) gSepE) pieceLenE))
                (.mul (.var "p") (.add pieceLenE (.lit 1))))).toBaseCom aenv dim
        (("p", (GExpr.lit 0).eval env aenv + k) :: env) off = some C
        ∧ comOps C = 6 * pieceLen := by
    intro k
    obtain ⟨C, hC, hm⟩ := cRelocAdderB_comOps dim aenv
      (("p", (GExpr.lit 0).eval env aenv + k) :: env) off pieceLenE
      (.add qE (.mul (.var "p") pieceLenE))
      (.add (.add qE (.mul (.div (.sub (.add bitsE gSepE) (.lit 1)) gSepE) pieceLenE))
            (.mul (.var "p") (.add pieceLenE (.lit 1))))
    exact ⟨C, hC, by rw [hm, hpl]⟩
  obtain ⟨C, hC, hm⟩ := forRange_comOps (dim := dim) aenv env off "p" (.lit 0)
    (.div (.sub (.add bitsE gSepE) (.lit 1)) gSepE) _ (6 * pieceLen) hbody
  refine ⟨C, hC, ?_⟩
  rw [hm]
  show ((bitsE.eval env aenv + gSepE.eval env aenv - 1) / gSepE.eval env aenv - (0 : Nat))
      * (6 * pieceLen) = _
  rw [Nat.sub_zero]

/-- ★★★★★ **`gRunwayAdd` RULES OUT THE IDENTITY** — and it needs BOTH guards: a positive piece
count AND a positive piece width. -/
theorem gRunwayAdd_rulesOutIdentity (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (bitsE gSepE pieceLenE qE : GExpr) (pieceLen : Nat)
    (hpl : ∀ j, pieceLenE.eval (("p", j) :: env) aenv = pieceLen)
    (hpieces : 0 < (bitsE.eval env aenv + gSepE.eval env aenv - 1) / gSepE.eval env aenv)
    (hlen : 0 < pieceLen) :
    ∃ C : BaseCom dim,
      (Circ.expand idealEnv 4
          (.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, qE] MapExpr.idM)).toBaseCom aenv dim env off = some C
        ∧ 0 < comOps C := by
  obtain ⟨C, hC, hm⟩ := gRunwayAdd_lowers_comOps dim aenv env off bitsE gSepE pieceLenE qE
    pieceLen hpl
  exact ⟨C, hC, by rw [hm]; exact Nat.mul_pos hpieces (by omega)⟩

/-- ⚠ **CONTROL A** — with no pieces the clause is FALSE.  This is the failure mode
`GadgetSpecs.RunwayHasAPiece` was written to exclude, and it really does exclude it. -/
theorem gRunwayAdd_rulesOutIdentity_fails_at_no_pieces (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (bitsE gSepE pieceLenE qE : GExpr) (pieceLen : Nat)
    (hpl : ∀ j, pieceLenE.eval (("p", j) :: env) aenv = pieceLen)
    (hpieces : (bitsE.eval env aenv + gSepE.eval env aenv - 1) / gSepE.eval env aenv = 0)
    (C : BaseCom dim)
    (hC : (Circ.expand idealEnv 4
        (.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, qE] MapExpr.idM)).toBaseCom aenv dim env off = some C) :
    comOps C = 0 := by
  obtain ⟨C', hC', hm⟩ := gRunwayAdd_lowers_comOps dim aenv env off bitsE gSepE pieceLenE qE
    pieceLen hpl
  have hCC : C = C' := by rw [hC] at hC'; exact Option.some.inj hC'
  rw [hCC, hm, hpieces, Nat.zero_mul]

/-- ⚠★★★★★★ **CONTROL B — AND THE FINDING.**  `GadgetSpecs.RunwayHasAPiece` HOLDS, the piece count
is POSITIVE, and the shipped `gRunwayAdd` still lowers with `comOps = 0`.

⇒ The existing runway anti-vacuity guards the OUTER loop only.  At `pieceLen = 0` every piece is a
zero-width RELOCATED Cuccaro adder (§1's control applies verbatim: both reloc sweeps run zero trips), so the whole runway emits nothing while the loop that is
supposed to prevent that runs its full trip count.  This is why `gRunwayAdd_rulesOutIdentity` carries
`0 < pieceLen` as a SEPARATE hypothesis rather than deriving it from the piece count. -/
theorem gRunwayAdd_pieceCount_alone_does_not_ruleOutIdentity (dim : Nat) (aenv : ArrEnv)
    (env : VarEnv) (off : Nat) (bitsE gSepE qE : GExpr)
    (hb : 0 < bitsE.eval env aenv) (hg : 0 < gSepE.eval env aenv) :
    GadgetSpecs.RunwayHasAPiece (bitsE.eval env aenv) (gSepE.eval env aenv)
      ∧ 0 < (bitsE.eval env aenv + gSepE.eval env aenv - 1) / gSepE.eval env aenv
      ∧ ∃ C : BaseCom dim,
          (Circ.expand idealEnv 4
              (.call "gRunwayAdd" [bitsE, gSepE, .lit 0, qE] MapExpr.idM)).toBaseCom aenv dim env off = some C
            ∧ comOps C = 0 := by
  have hpc : 0 < (bitsE.eval env aenv + gSepE.eval env aenv - 1) / gSepE.eval env aenv :=
    Nat.div_pos (by omega) hg
  refine ⟨fun _ _ => hpc, hpc, ?_⟩
  obtain ⟨C, hC, hm⟩ := gRunwayAdd_lowers_comOps dim aenv env off bitsE gSepE (.lit 0) qE 0
    (fun _ => rfl)
  exact ⟨C, hC, by rw [hm]; simp⟩

/-! ## §3. ★ `maskedPhaseFlips` — a PHASE-LEVEL anti-vacuity

Body (`GidneyPrograms.lean:456-462`), anchored below and by
`PhaseLayerSemantics.maskedPhaseFlips_is_library`:

    forRange mL < 2^kL. forRange mH < 2^kH.
      ite (bit mH of Tbar[tOff+mL]) (ctrl (ppLow+mL) (Z (ppHigh+mH))) skip

⚠ `GadgetSpecs.MaskedPhaseFlipsIsDiagonal f g := g = f`.  The gadget moves NOTHING, so an
`applyNat`-style clause cannot rule out the identity here — it IS the identity, on values.  The
clause therefore has to count EMITTED PHASE GATES, which is possible only on the density rail:
`Circ.ctrl a (Circ.Z b) = Circ.CZ a b` and `Circ.CZ` lowers to a real `controlled_Rz`
(`PhaseLayerSemantics` §2-§5), while `applyNat`, `denote`, `toGate`, `toGate?` and `toEGate` all
erase it.

The count is over the TABLE: one `CZ` per set bit of `Tbar`, so `comOps` is the number of set bits
of the block, and the anti-vacuity clause is "the table slice is not empty". -/

theorem sum_map_range_pos (g : Nat → Nat) : ∀ (n j : Nat), j < n → 0 < g j →
    0 < ((List.range n).map g).sum := by
  intro n
  induction n with
  | zero => intro j hj _; exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
      intro j hj hg
      rw [List.range_succ, List.map_append, List.sum_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · have := ih j h hg; omega
      · subst h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem sum_map_range_zero (g : Nat → Nat) : ∀ (n : Nat), (∀ k, k < n → g k = 0) →
    ((List.range n).map g).sum = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [List.range_succ, List.map_append, List.sum_append,
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
      simp [h m (Nat.lt_succ_self m)]

theorem forRange_comOps_sum {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (m : Nat → Nat)
    (hbody : ∀ k, ∃ C : BaseCom dim,
        b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C ∧ comOps C = m k) :
    ∃ C : BaseCom dim, (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some C
      ∧ comOps C = ((List.range (hi.eval env aenv - lo.eval env aenv)).map m).sum := by
  choose cell hcell hm using hbody
  refine ⟨_, toBaseCom_forRange_foldl dim aenv env off v lo hi b cell hcell, ?_⟩
  rw [comOps_foldl_useq]
  have : (fun k => comOps (cell k)) = m := funext hm
  rw [this]
  show 0 + _ = _
  omega

/-- `maskedPhaseFlips`' body at symbolic parameters, spelled with `Circ.CZ` (which is
`Circ.ctrl _ (Circ.Z _)` definitionally — `PhaseLayerSemantics.maskedPhaseFlips_cell_is_CZ`). -/
def mpfBody (kLE kHE ppLowE ppHighE tOffE : GExpr) : Circ :=
  Circ.forRange "mL" (.lit 0) (.pow (.lit 2) kLE)
    (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) kHE)
      (Circ.ite (.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH"))
        (Circ.CZ (.add ppLowE (.var "mL")) (.add ppHighE (.var "mH")))
        Circ.skip))

/-- ★★★★★ **THE ANCHOR** — that body IS the ideal-QFT program's `maskedPhaseFlips`, by `rfl`. -/
theorem mpfBody_is_library :
    (idealEnv.find "maskedPhaseFlips").map (·.body)
      = some (mpfBody (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh") (.var "tOff")) := rfl

theorem circCZ_comOps (dim : Nat) (aenv : ArrEnv) (e : VarEnv) (off : Nat) (a b : GExpr) :
    ∃ C : BaseCom dim, (Circ.CZ a b).toBaseCom aenv dim e off = some C ∧ comOps C = 1 :=
  ⟨_, rfl, rfl⟩

theorem mpfCell_comOps (dim : Nat) (aenv : ArrEnv) (e : VarEnv) (off : Nat)
    (p : GPred) (a b : GExpr) :
    ∃ C : BaseCom dim,
      (Circ.ite p (Circ.CZ a b) Circ.skip).toBaseCom aenv dim e off = some C
        ∧ comOps C = (if p.eval e aenv then 1 else 0) := by
  cases hp : p.eval e aenv
  · refine ⟨Com.cskip, ?_, rfl⟩
    show (if p.eval e aenv then _ else _) = _
    rw [hp]; rfl
  · obtain ⟨C, hC, hm⟩ := circCZ_comOps dim aenv e off a b
    refine ⟨C, ?_, ?_⟩
    · show (if p.eval e aenv then _ else _) = _
      rw [hp]; exact hC
    · rw [hm, if_pos rfl]

/-- The table bit the gadget's guard reads at `(mL, mH)`: bit `mH` of `Tbar[tOff + mL]`, evaluated
in the environment the two loop binders build.  ⚠ NOT a prover-chosen predicate — it is the gadget's
own `GPred`, evaluated. -/
def mpfTableBit (aenv : ArrEnv) (env : VarEnv) (tOffE : GExpr) (mL mH : Nat) : Bool :=
  (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH")).eval
    (("mH", mH) :: ("mL", mL) :: env) aenv

theorem mpfInner_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (kHE ppLowE ppHighE tOffE : GExpr) (kH mL : Nat)
    (hkH : (GExpr.pow (.lit 2) kHE).eval (("mL", mL) :: env) aenv = 2 ^ kH) :
    ∃ C : BaseCom dim,
      (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) kHE)
        (Circ.ite (.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH"))
          (Circ.CZ (.add ppLowE (.var "mL")) (.add ppHighE (.var "mH")))
          Circ.skip)).toBaseCom aenv dim (("mL", mL) :: env) off = some C
        ∧ comOps C = ((List.range (2 ^ kH)).map
            (fun mH => if mpfTableBit aenv env tOffE mL mH then 1 else 0)).sum := by
  obtain ⟨C, hC, hm⟩ := forRange_comOps_sum (dim := dim) aenv (("mL", mL) :: env) off "mH"
    (.lit 0) (.pow (.lit 2) kHE) _
    (fun mH => if mpfTableBit aenv env tOffE mL mH then 1 else 0)
    (fun mH => by
      obtain ⟨D, hD, hmD⟩ := mpfCell_comOps dim aenv
        (("mH", (GExpr.lit 0).eval (("mL", mL) :: env) aenv + mH) :: ("mL", mL) :: env) off
        (.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH"))
        (.add ppLowE (.var "mL")) (.add ppHighE (.var "mH"))
      refine ⟨D, hD, ?_⟩
      rw [hmD]
      show (if (GPred.testBit (.idx "Tbar" (tOffE.add (.var "mL"))) (.var "mH")).eval
              (("mH", (0 : Nat) + mH) :: ("mL", mL) :: env) aenv = true then 1 else 0) = _
      rw [Nat.zero_add]
      rfl)
  refine ⟨C, hC, ?_⟩
  rw [hm, hkH]
  rfl

/-- ★★★★★ **THE EXACT PHASE COUNT** — the shipped gadget lowers, and its `comOps` is the number of
SET BITS of the table block it reads.  A `CZ` per set bit, nothing per clear bit. -/
theorem mpfBody_lowers_comOps (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (kL kH : Nat)
    (hkL : (GExpr.pow (.lit 2) kLE).eval env aenv = 2 ^ kL)
    (hkH : ∀ mL, (GExpr.pow (.lit 2) kHE).eval (("mL", mL) :: env) aenv = 2 ^ kH) :
    ∃ C : BaseCom dim,
      (mpfBody kLE kHE ppLowE ppHighE tOffE).toBaseCom aenv dim env off = some C
        ∧ comOps C = ((List.range (2 ^ kL)).map (fun mL =>
              ((List.range (2 ^ kH)).map (fun mH =>
                if mpfTableBit aenv env tOffE mL mH then 1 else 0)).sum)).sum := by
  obtain ⟨C, hC, hm⟩ := forRange_comOps_sum (dim := dim) aenv env off "mL"
    (.lit 0) (.pow (.lit 2) kLE) _
    (fun mL => ((List.range (2 ^ kH)).map
        (fun mH => if mpfTableBit aenv env tOffE mL mH then 1 else 0)).sum)
    (fun k => by
      have hz : (GExpr.lit 0).eval env aenv + k = k := Nat.zero_add k
      rw [hz]
      exact mpfInner_comOps dim aenv env off kHE ppLowE ppHighE tOffE kH k (hkH k))
  refine ⟨C, hC, ?_⟩
  rw [hm, hkL]
  show ((List.range (2 ^ kL - (0 : Nat))).map _).sum = _
  rw [Nat.sub_zero]

/-- ★★★★★★ **`maskedPhaseFlips` RULES OUT THE IDENTITY — ON THE PHASE, WHICH IS THE ONLY PLACE IT
CAN BE DONE.**  One set table bit inside the block forces at least one emitted controlled-`Z`.

⚠ Compare `CertInstances.maskedPhaseFlips_needsPhaseClause`, which proves the diagonality clause is
satisfied by `Circ.skip`.  This is the clause that is not. -/
theorem maskedPhaseFlips_rulesOutIdentity (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (kL kH : Nat)
    (hkL : (GExpr.pow (.lit 2) kLE).eval env aenv = 2 ^ kL)
    (hkH : ∀ mL, (GExpr.pow (.lit 2) kHE).eval (("mL", mL) :: env) aenv = 2 ^ kH)
    (mL mH : Nat) (hmL : mL < 2 ^ kL) (hmH : mH < 2 ^ kH)
    (hbit : mpfTableBit aenv env tOffE mL mH = true) :
    ∃ C : BaseCom dim,
      (mpfBody kLE kHE ppLowE ppHighE tOffE).toBaseCom aenv dim env off = some C
        ∧ 0 < comOps C := by
  obtain ⟨C, hC, hm⟩ := mpfBody_lowers_comOps dim aenv env off kLE kHE ppLowE ppHighE tOffE
    kL kH hkL hkH
  refine ⟨C, hC, ?_⟩
  rw [hm]
  refine sum_map_range_pos _ (2 ^ kL) mL hmL ?_
  exact sum_map_range_pos _ (2 ^ kH) mH hmH (by rw [hbit]; exact Nat.zero_lt_one)

/-- ⚠ **THE ATTRIBUTABLE CONTROL** — on a clear table block the clause is FALSE: every guard is
`false`, every cell lowers to `Com.cskip`, and EVERY lowering has `comOps = 0`.

⚠ Note what this does NOT depend on: the loop ranges `2^kL`, `2^kH` are POSITIVE at every `kL`, `kH`,
so this is not V2.  The gadget's degeneracy is in its GUARD, not its trip count — which is why a
loop-trip anti-vacuity would have missed it entirely. -/
theorem maskedPhaseFlips_rulesOutIdentity_fails_on_a_clear_table (dim : Nat) (aenv : ArrEnv)
    (env : VarEnv) (off : Nat) (kLE kHE ppLowE ppHighE tOffE : GExpr) (kL kH : Nat)
    (hkL : (GExpr.pow (.lit 2) kLE).eval env aenv = 2 ^ kL)
    (hkH : ∀ mL, (GExpr.pow (.lit 2) kHE).eval (("mL", mL) :: env) aenv = 2 ^ kH)
    (hclear : ∀ mL mH, mL < 2 ^ kL → mH < 2 ^ kH → mpfTableBit aenv env tOffE mL mH = false)
    (C : BaseCom dim)
    (hC : (mpfBody kLE kHE ppLowE ppHighE tOffE).toBaseCom aenv dim env off = some C) :
    comOps C = 0 := by
  obtain ⟨C', hC', hm⟩ := mpfBody_lowers_comOps dim aenv env off kLE kHE ppLowE ppHighE tOffE
    kL kH hkL hkH
  have hCC : C = C' := by rw [hC] at hC'; exact Option.some.inj hC'
  rw [hCC, hm]
  refine sum_map_range_zero _ (2 ^ kL) (fun mL hmL => ?_)
  exact sum_map_range_zero _ (2 ^ kH) (fun mH hmH => by rw [hclear mL mH hmL hmH]; rfl)

/-- ⚠★★★★★★ **AND THE CONTROL IS THE SHIPPED DEFECT, NOT A HYPOTHETICAL.**  `GExpr.eval` resolves an
`.idx` read of an UNBOUND array symbol to `0` (`GateLang.lean:65-68`), so an unbound `Tbar` makes
every table bit `false`. -/
theorem mpfTableBit_of_unbound_table (aenv : ArrEnv) (env : VarEnv) (tOffE : GExpr) (mL mH : Nat)
    (hTbar : aenv.find? (fun p => p.1 == "Tbar") = none) :
    mpfTableBit aenv env tOffE mL mH = false := by
  show Nat.testBit
      (match aenv.find? (fun p => p.1 == "Tbar") with
       | some p => p.2 _
       | none => 0) _ = false
  rw [hTbar]
  exact Nat.zero_testBit _

/-- ⚠★★★★★★ **`maskedPhaseFlips` IS AN ELABORATE IDENTITY WHEN `Tbar` IS UNBOUND** — the defect
`GE2021Paper.lean:1345-1360` records as having been SHIPPED, now a theorem.  Both loops run their
full `2^kL · 2^kH` trips and the lowered program has ZERO operations. -/
theorem maskedPhaseFlips_is_the_identity_when_Tbar_is_unbound (dim : Nat) (aenv : ArrEnv)
    (env : VarEnv) (off : Nat) (kLE kHE ppLowE ppHighE tOffE : GExpr) (kL kH : Nat)
    (hkL : (GExpr.pow (.lit 2) kLE).eval env aenv = 2 ^ kL)
    (hkH : ∀ mL, (GExpr.pow (.lit 2) kHE).eval (("mL", mL) :: env) aenv = 2 ^ kH)
    (hTbar : aenv.find? (fun p => p.1 == "Tbar") = none)
    (C : BaseCom dim)
    (hC : (mpfBody kLE kHE ppLowE ppHighE tOffE).toBaseCom aenv dim env off = some C) :
    comOps C = 0 :=
  maskedPhaseFlips_rulesOutIdentity_fails_on_a_clear_table dim aenv env off kLE kHE ppLowE
    ppHighE tOffE kL kH hkL hkH
    (fun mL mH _ _ => mpfTableBit_of_unbound_table aenv env tOffE mL mH hTbar) C hC

theorem maskedPhaseFlips_rulesOutIdentity_hypotheses_inhabited :
    ∃ C : BaseCom 8,
      (mpfBody (.lit 1) (.lit 1) (.lit 0) (.lit 4) (.lit 0)).toBaseCom
          [("Tbar", fun _ => 1)] 8 [] 0 = some C ∧ 0 < comOps C :=
  maskedPhaseFlips_rulesOutIdentity 8 [("Tbar", fun _ => 1)] [] 0 (.lit 1) (.lit 1) (.lit 0)
    (.lit 4) (.lit 0) 1 1 rfl (fun _ => rfl) 0 0 (by norm_num) (by norm_num) rfl

/-! ## §4. ★ `mulInPlaceConst` — the DEGENERATE-CONSTANT clause

Body (`GidneyPrograms.lean:1079-1085`), anchored below:

    mulInPlaceConst bits c cinv reg acc add
      = mulAccConst bits c reg acc add
      ⨾ accYSwapG bits reg 1 acc 1
      ⨾ mulAccConst bits ((2^bits - cinv) mod 2^bits) reg acc add

⚠ **THE VACUITY THAT ACTUALLY BIT THIS REPO HERE IS NOT AN EMPTY LOOP.**  `GE2021Paper.lean:1240-1246`
records `Ninv = 4111` shipped at `bits = 6`: `4111 > 2^6`, so TRUNCATED `Nat` subtraction gave
`2^6 - 4111 = 0`, the uncompute stage's constant was `0`, every one of its shift-and-add steps added
ZERO, and the accumulator was left holding `N·reg` as entangled garbage — with all 83 guards passing.
The gate COUNT was completely unaffected, so a `comOps` clause could not have seen it.

So this section's clause is arithmetic: the uncompute constant is NONZERO, and the two passes are
DISTINCT.  `GadgetSpecs.MulInPlaceNeedsInverse` supplies the premise; `mulInPlace_inverseIsNotFree`
(already in `CertInstances`) shows that premise is not free; what was missing is that the premise
actually EXCLUDES the degenerate constant, and a control identifying where it does not. -/

/-- The uncompute stage's constant, as a `GExpr` — read out of the shipped body below. -/
def mulInPlaceUncomputeConstE (bitsE cinvE : GExpr) : GExpr :=
  .mod (.sub (.pow (.lit 2) bitsE) cinvE) (.pow (.lit 2) bitsE)

def mulInPlaceBodyA (bitsE cE cinvE regBaseE accBaseE addBaseE : GExpr) : Circ :=
  Circ.seq (Circ.call "mulAccConst" [bitsE, cE, regBaseE, accBaseE, addBaseE] MapExpr.idM)
    (Circ.seq (Circ.call "accYSwapG" [bitsE, regBaseE, .lit 1, accBaseE, .lit 1] MapExpr.idM)
      (Circ.call "mulAccConst"
        [bitsE, mulInPlaceUncomputeConstE bitsE cinvE, regBaseE, accBaseE, addBaseE] MapExpr.idM))

/-- ★★★★★ **THE ANCHOR** — the shipped `mulInPlaceConst`, with its uncompute constant NAMED.  `rfl`
against the ideal-QFT program's own environment. -/
theorem mulInPlaceBodyA_is_library :
    (idealEnv.find "mulInPlaceConst").map (·.body)
      = some (mulInPlaceBodyA (.var "bits") (.var "c") (.var "cinv") (.var "regBase")
          (.var "accBase") (.var "addBase")) := rfl

theorem mulInPlaceUncomputeConstE_eval (bitsE cinvE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (mulInPlaceUncomputeConstE bitsE cinvE).eval env aenv
      = (2 ^ bitsE.eval env aenv - cinvE.eval env aenv) % 2 ^ bitsE.eval env aenv := rfl

/-- ★★★★★ **`mulInPlaceConst` RULES OUT THE ADD-OF-ZERO UNCOMPUTE.**  Under the gadget's own
precondition (`GadgetSpecs.MulInPlaceNeedsInverse`, plus `cinv` in range) the third stage's constant
is NONZERO, so the uncompute is a real multiply and not an identity on values. -/
theorem mulInPlace_rulesOutZeroUncompute (bits c cinv : Nat) (hb : 0 < bits)
    (hlt : cinv < 2 ^ bits) (hinv : GadgetSpecs.MulInPlaceNeedsInverse c cinv bits) :
    (2 ^ bits - cinv) % 2 ^ bits ≠ 0 := by
  have h2 : 1 < 2 ^ bits := Nat.one_lt_two_pow (by omega)
  have hcinv : 0 < cinv := by
    rcases Nat.eq_zero_or_pos cinv with h | h
    · exfalso
      rw [h] at hinv
      have h0 : c * 0 % 2 ^ bits = 0 := by rw [Nat.mul_zero, Nat.zero_mod]
      rw [show GadgetSpecs.MulInPlaceNeedsInverse c 0 bits = (c * 0 % 2 ^ bits = 1) from rfl,
        h0] at hinv
      exact absurd hinv (by omega)
    · exact h
  have hmod : (2 ^ bits - cinv) % 2 ^ bits = 2 ^ bits - cinv := Nat.mod_eq_of_lt (by omega)
  omega

/-- ⚠ **CONTROL** — drop the inverse premise and the clause is FALSE at `cinv = 0`. -/
theorem mulInPlace_rulesOutZeroUncompute_fails_at_cinv_zero (bits : Nat) :
    (2 ^ bits - 0) % 2 ^ bits = 0 := by
  rw [Nat.sub_zero, Nat.mod_self]

/-- …and THAT is why the clause matters: at a zero constant EVERY shift-and-add step of the
uncompute adds `0`, at every bit index.  The stage still emits its full gate count. -/
theorem mulAcc_every_step_adds_zero_at_a_zero_constant (bits i : Nat) :
    GadgetSpecs.mulAccStepConst 0 bits i = 0 := by
  show 0 * 2 ^ i % 2 ^ bits = 0
  rw [Nat.zero_mul, Nat.zero_mod]

/-- ★★★★★★ **THE TWO PASSES ARE PROVABLY DISTINCT** — `mulInPlaceConst` is not
`mulAcc(c) ; swap ; mulAcc(c)`.

Suppose the uncompute constant equalled the compute constant mod `2^bits`.  With `c·cinv ≡ 1` that
forces `cinv² ≡ −1 (mod 4)`, and no square is `3 mod 4`.  ⇒ at every `bits ≥ 2` the gadget's own
precondition already guarantees the second pass is a DIFFERENT multiplication, so the anti-vacuity
`twoPass_rulesOutIdenticalPasses` states syntactically is here proved arithmetically for this
gadget. -/
theorem mulInPlace_rulesOutIdenticalPasses (bits c cinv : Nat) (hb : 2 ≤ bits)
    (hlt : cinv < 2 ^ bits) (hinv : GadgetSpecs.MulInPlaceNeedsInverse c cinv bits) :
    (2 ^ bits - cinv) % 2 ^ bits ≠ c % 2 ^ bits := by
  intro heq
  have hinv' : c * cinv % 2 ^ bits = 1 := hinv
  have hM : (4 : Nat) ∣ 2 ^ bits := by
    have h := Nat.pow_dvd_pow 2 hb
    norm_num at h
    exact h
  have h2 : 1 < 2 ^ bits := Nat.one_lt_two_pow (by omega)
  have hcinv : 0 < cinv := by
    rcases Nat.eq_zero_or_pos cinv with h | h
    · exfalso
      rw [h, Nat.mul_zero, Nat.zero_mod] at hinv'
      exact absurd hinv' (by omega)
    · exact h
  have hd : (2 ^ bits - cinv) % 2 ^ bits = 2 ^ bits - cinv := Nat.mod_eq_of_lt (by omega)
  rw [hd] at heq
  have hstep : (2 ^ bits - cinv) * cinv % 2 ^ bits = 1 := by
    have hmm : c * cinv % 2 ^ bits = (c % 2 ^ bits) * (cinv % 2 ^ bits) % 2 ^ bits :=
      Nat.mul_mod _ _ _
    rw [← heq, Nat.mod_eq_of_lt hlt] at hmm
    rw [← hmm]; exact hinv'
  have hsum : (2 ^ bits - cinv) * cinv + cinv * cinv = 2 ^ bits * cinv := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hzero : ((2 ^ bits - cinv) * cinv + cinv * cinv) % 2 ^ bits = 0 := by
    rw [hsum, Nat.mul_mod_right]
  have h4a : ((2 ^ bits - cinv) * cinv + cinv * cinv) % 4 = 0 := by
    have h := Nat.mod_mod_of_dvd ((2 ^ bits - cinv) * cinv + cinv * cinv) hM
    rw [hzero] at h
    omega
  have h4b : (2 ^ bits - cinv) * cinv % 4 = 1 := by
    have h := Nat.mod_mod_of_dvd ((2 ^ bits - cinv) * cinv) hM
    rw [hstep] at h
    omega
  have h4c : cinv * cinv % 4 = 0 ∨ cinv * cinv % 4 = 1 := by
    have hsq : cinv * cinv % 4 = (cinv % 4) * (cinv % 4) % 4 := Nat.mul_mod _ _ _
    have hr : cinv % 4 = 0 ∨ cinv % 4 = 1 ∨ cinv % 4 = 2 ∨ cinv % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · left; rw [hsq, h]
    · right; rw [hsq, h]
    · left; rw [hsq, h]
    · right; rw [hsq, h]
  have hadd : ((2 ^ bits - cinv) * cinv + cinv * cinv) % 4
      = (((2 ^ bits - cinv) * cinv % 4) + (cinv * cinv % 4)) % 4 := Nat.add_mod _ _ _
  rw [h4a, h4b] at hadd
  rcases h4c with h | h <;> rw [h] at hadd <;> omega

/-- ⚠ **THE ATTRIBUTABLE CONTROL** — at `bits = 1` the clause is FALSE: `c = cinv = 1` satisfies the
inverse premise and `(2¹ − 1) mod 2 = 1 mod 2`, so the two passes COINCIDE and the gadget degenerates
to `mulAcc(1) ; swap ; mulAcc(1)`.

⇒ `2 ≤ bits` is load-bearing, and this is precisely defect D5 of `SignedLoweringCert.LoweringCert`
("degenerate parameters — measured at `bits = n = D = 1`"). -/
theorem mulInPlace_rulesOutIdenticalPasses_fails_at_one_bit :
    GadgetSpecs.MulInPlaceNeedsInverse 1 1 1 ∧ (1 : Nat) < 2 ^ 1
      ∧ (2 ^ 1 - 1) % 2 ^ 1 = 1 % 2 ^ 1 :=
  ⟨rfl, by norm_num, rfl⟩

/-- ⚠★★★★★★ **THE SHIPPED DEFECT'S OWN NUMBERS, AS A THEOREM.**  At `N = 15, Ninv = 4111, bits = 6`
the uncompute constant is `0`, `Ninv` is OUT OF RANGE, and the inverse premise FAILS — so
`mulInPlace_rulesOutZeroUncompute` correctly refuses those parameters, and each of its three
hypotheses is doing work.  (`15·4111 ≡ 33 (mod 64)`, matching `GE2021Paper.lean:1242`.) -/
theorem mulInPlace_zeroUncompute_at_the_shipped_defect :
    (2 ^ 6 - 4111) % 2 ^ 6 = 0 ∧ ¬ (4111 < 2 ^ 6)
      ∧ ¬ GadgetSpecs.MulInPlaceNeedsInverse 15 4111 6 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro h
  exact absurd (show (33 : Nat) = 1 from h) (by omega)

/-! ## §5. ⚠ WHY THE MEASURE IS A COUNT, AND THE INHABITATION WITNESSES -/

/-- ⚠★★★★★★ **THE ZERO-WIDTH ADDER PASSES BOTH RETIRED SHAPE TESTS.**  It lowers to
`Com.useq Com.cskip Com.cskip` — which is `≠ Com.cskip` and has a `useq` head.

⇒ V7 in the concrete: had §1's clause been "the lowering is not `cskip`" it would have been
DISCHARGEABLE at width `0`, i.e. it would have proved nothing. -/
theorem cuccaroAdder_at_zero_width_is_a_useq_of_skips (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (qE : GExpr) :
    (Circ.expand idealEnv 3 (.call "cuccaroAdder" [.lit 0, qE] MapExpr.idM)).toBaseCom aenv dim env off
      = some (Com.useq Com.cskip Com.cskip) := rfl

theorem cuccaroAdder_at_zero_width_passes_the_retired_shape_tests (dim : Nat) :
    (Com.useq Com.cskip Com.cskip : BaseCom dim) ≠ Com.cskip
      ∧ comOps (Com.useq Com.cskip Com.cskip : BaseCom dim) = 0 := by
  refine ⟨?_, rfl⟩
  intro h
  simp at h

/-- ★ **V4 — §1's hypotheses are jointly satisfiable**, exhibited at a concrete width. -/
theorem cuccaroAdder_rulesOutIdentity_hypotheses_inhabited :
    ∃ C : BaseCom 64,
      (Circ.expand idealEnv 3 (.call "cuccaroAdder" [.lit 3, .lit 0] MapExpr.idM)).toBaseCom [] 64 [] 0
        = some C ∧ 0 < comOps C :=
  cuccaroAdder_rulesOutIdentity 64 [] [] 0 (.lit 3) (.lit 0) (by show (0 : Nat) < 3; omega)

/-- ★★★★★ **V4 at the PROGRAM'S OWN PARAMETERS** — `GE2021Paper.fullEnvG` binds `bits = 6`,
`gSep = 3`, `pieceLen = 4`, so the shipped runway adder is `2` pieces of a `4`-bit Cuccaro adder and
lowers to **48** operations.  A measured number, not a bound. -/
theorem gRunwayAdd_rulesOutIdentity_at_the_shipped_parameters :
    ∃ C : BaseCom 512,
      (Circ.expand idealEnv 4
          (.call "gRunwayAdd" [.lit 6, .lit 3, .lit 4, .lit 0] MapExpr.idM)).toBaseCom [] 512 [] 0 = some C
        ∧ comOps C = 48 := by
  obtain ⟨C, hC, hm⟩ := gRunwayAdd_lowers_comOps 512 [] [] 0 (.lit 6) (.lit 3) (.lit 4) (.lit 0)
    4 (fun _ => rfl)
  exact ⟨C, hC, by rw [hm]; rfl⟩

/-! ### ⚠ D6 — the expansions really are CALL-FREE

`Circ.toBaseCom` returns `none` on any surviving `.call`, so an under-fuelled expansion would make
every `some C` above unobtainable rather than silently wrong; these record that the fuel is enough. -/

theorem cuccaroAdder_expansion_hasCall_false (nE qE : GExpr) :
    (Circ.expand idealEnv 3 (.call "cuccaroAdder" [nE, qE] MapExpr.idM)).hasCall = false := rfl

theorem gRunwayAdd_expansion_hasCall_false (bitsE gSepE pieceLenE qE : GExpr) :
    (Circ.expand idealEnv 4
      (.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, qE] MapExpr.idM)).hasCall = false := rfl

theorem mpfBody_hasCall_false (kLE kHE ppLowE ppHighE tOffE : GExpr) :
    (mpfBody kLE kHE ppLowE ppHighE tOffE).hasCall = false := rfl

theorem mpfBody_idealEnv_agrees_with_gidneyGadgets :
    (idealEnv.find "maskedPhaseFlips").map (·.body)
      = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "maskedPhaseFlips").map
          (·.body) := rfl

/-- ★★★★★ **V4 at the PROGRAM'S OWN REPAIRED CONSTANTS** — `GE2021Paper.fullEnvG` binds `N = 15`,
`Ninv = 47`, `bits = 6`; the inverse premise HOLDS there (`15·47 ≡ 1 mod 64`), `Ninv` is in range,
and the uncompute constant is `17`, not `0`.

⇒ §4's clause is SATISFIED by the shipped program and VIOLATED by the shipped defect, which is the
whole content of an anti-vacuity clause. -/
theorem mulInPlace_rulesOutZeroUncompute_hypotheses_inhabited :
    GadgetSpecs.MulInPlaceNeedsInverse 15 47 6 ∧ (47 : Nat) < 2 ^ 6
      ∧ (2 ^ 6 - 47) % 2 ^ 6 ≠ 0 :=
  ⟨rfl, by norm_num, mulInPlace_rulesOutZeroUncompute 6 15 47 (by norm_num) (by norm_num) rfl⟩

/-- ★ **V4 for the two-pass clause** — its hypotheses are satisfiable already at `bits = 2`. -/
theorem mulInPlace_rulesOutIdenticalPasses_hypotheses_inhabited :
    GadgetSpecs.MulInPlaceNeedsInverse 3 3 2 ∧ (3 : Nat) < 2 ^ 2
      ∧ (2 ^ 2 - 3) % 2 ^ 2 ≠ 3 % 2 ^ 2 :=
  ⟨rfl, by norm_num, mulInPlace_rulesOutIdenticalPasses 2 3 3 (by norm_num) (by norm_num) rfl⟩

/-- ★★★★★★ **THE PHASE COUNT DISCRIMINATES** — ONE circuit, ONE parameter set, TWO array
environments: with `Tbar` bound the lowering emits gates; with `Tbar` unbound it emits none.

⇒ the clause §3 supplies is not satisfied by everything, and the thing it rejects is the object this
repo actually shipped. -/
theorem maskedPhaseFlips_count_discriminates :
    (∃ C : BaseCom 8,
        (mpfBody (.lit 1) (.lit 1) (.lit 0) (.lit 4) (.lit 0)).toBaseCom
            [("Tbar", fun _ => 1)] 8 [] 0 = some C ∧ 0 < comOps C)
      ∧ (∃ C : BaseCom 8,
        (mpfBody (.lit 1) (.lit 1) (.lit 0) (.lit 4) (.lit 0)).toBaseCom [] 8 [] 0 = some C
          ∧ comOps C = 0) := by
  refine ⟨maskedPhaseFlips_rulesOutIdentity_hypotheses_inhabited, ?_⟩
  obtain ⟨C, hC, -⟩ := mpfBody_lowers_comOps 8 [] [] 0 (.lit 1) (.lit 1) (.lit 0) (.lit 4)
    (.lit 0) 1 1 rfl (fun _ => rfl)
  exact ⟨C, hC, maskedPhaseFlips_is_the_identity_when_Tbar_is_unbound 8 [] [] 0 (.lit 1) (.lit 1)
    (.lit 0) (.lit 4) (.lit 0) 1 1 rfl (fun _ => rfl) rfl C hC⟩

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith

open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith in
section

-- §0 — `comOps` through the three lowering folds.
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.comOps_foldl_useq
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.comOps_foldr_useq
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.sum_map_const
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.forRange_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.forRangeH_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.forRangeDown_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.seq_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.sum_map_range_pos
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.sum_map_range_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.forRange_comOps_sum

-- §1 — `cuccaroAdder`: anchor, count, clause, attributable control.
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cMajBodyB_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cUmaBodyB_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cAdderB_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_expands_to_cAdderB
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_lowers_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_rulesOutIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_rulesOutIdentity_fails_at_zero

-- §2 — `gRunwayAdd`: anchors, count, clause, TWO controls (the second is the finding).
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_expands
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_expansion_is_rwAdder
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_lowers_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_rulesOutIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_rulesOutIdentity_fails_at_no_pieces
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_pieceCount_alone_does_not_ruleOutIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.ite_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cRelocMajBodyB_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cRelocUmaBodyB_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cRelocAdderB_comOps

-- §3 — `maskedPhaseFlips`: anchor, exact phase count, clause, control = the shipped defect.
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mpfBody_is_library
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mpfBody_idealEnv_agrees_with_gidneyGadgets
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.circCZ_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mpfCell_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mpfInner_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mpfBody_lowers_comOps
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.maskedPhaseFlips_rulesOutIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.maskedPhaseFlips_rulesOutIdentity_fails_on_a_clear_table
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mpfTableBit_of_unbound_table
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.maskedPhaseFlips_is_the_identity_when_Tbar_is_unbound

-- §4 — `mulInPlaceConst`: anchor, degenerate-constant clause, controls, the shipped defect.
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlaceBodyA_is_library
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlaceUncomputeConstE_eval
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlace_rulesOutZeroUncompute
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlace_rulesOutZeroUncompute_fails_at_cinv_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulAcc_every_step_adds_zero_at_a_zero_constant
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlace_rulesOutIdenticalPasses
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlace_rulesOutIdenticalPasses_fails_at_one_bit
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlace_zeroUncompute_at_the_shipped_defect

-- §5 — why the measure is a COUNT, D6, and the inhabitation witnesses.
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_at_zero_width_is_a_useq_of_skips
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_at_zero_width_passes_the_retired_shape_tests
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_rulesOutIdentity_hypotheses_inhabited
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_rulesOutIdentity_at_the_shipped_parameters
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.maskedPhaseFlips_rulesOutIdentity_hypotheses_inhabited
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlace_rulesOutZeroUncompute_hypotheses_inhabited
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mulInPlace_rulesOutIdenticalPasses_hypotheses_inhabited
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.maskedPhaseFlips_count_discriminates
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.cuccaroAdder_expansion_hasCall_false
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.gRunwayAdd_expansion_hasCall_false
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith.mpfBody_hasCall_false

end
