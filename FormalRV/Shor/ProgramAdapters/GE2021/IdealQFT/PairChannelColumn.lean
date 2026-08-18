/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE CIRCUIT COLUMN FOR THE IDEAL-QFT PROGRAM — the analogue of
  `Audit/Gidney2025/MainTheorem.gidney25_succeeds`'s conjunct (3), and the MEASURED boundary of how
  far it can go.**

  G25's conjunct (3) is `∀ dim off, 0 < dim → ∀ iE env aenv, dSafe … → PairChan …` on
  `gOnePrimeOn iE`.

  ## ⚠★★★★★★ CORRECTION 2026-08-04 — THE LITERAL FORM IS **VACUOUS**, NOT FALSE

  An earlier revision of this header said the same statement with `ge2021IdealQFTFullShor` in the
  subject slot is "not merely unproved, it is FALSE".  **That is wrong, and wrong in the direction
  that matters.**  Carried WITH its `dSafe` guard — exactly as G25 conjunct (3) carries it — the
  statement is VACUOUSLY TRUE, because the guard is unsatisfiable on this program:

  * `CircMzFragment.dSafe` is `False` on every `.call` (its catch-all arm), and the shipped
    program's HEAD factor is `Circ.call "cosetPrepFromZero" …` — both MEASURED, and recorded as
    `shipped_dSafe_is_unsatisfiable` / `literal_goal_is_vacuously_true` in §5a below;
  * `dSafe` is `False` on `.H` too, so the INSTANTIATED program is outside the fragment as well
    (`dSafeB` is `false` at every width probed: 10, 600, 1000, 100000).

  ⇒ this is precisely this repo's documented "`dSafe` never satisfiable" vacuity mode, and it
  INVERTS the diagnosis: the literal goal is not false, it is CONTENT-FREE, and it must be RESTATED
  before anything can be said about it.

  ## ★ WHAT THIS MEANS ARCHITECTURALLY — the transplant has a precondition

  G25's architecture transplants only to programs INSIDE the `dFrag`/`dSafe` fragment.  The
  ideal-QFT program is outside it BY CONSTRUCTION: `dSafe` excludes `.H`, and coherent Hadamards are
  the entire point of the ideal-QFT variant.  So "copy `gidney25_succeeds`" is the right
  architecture and the WRONG RAIL.  The rail that admits `H` already exists and is the one to build
  on: `CircPairFragment.forRange_H_toBaseCom` (:602) and `forRange_H_then_dFrag` (:626), which
  transport `forRange (H q) ⨾ <dFrag gadget>` — and `hadamards`' shipped body is EXACTLY
  `forRange "i" (lit 0) (var "n") (Circ.H (add (var "base") (var "i")))`
  (`GidneyPrograms.lean:73-75`), the precise shape those lemmas eat.

  ## ⚠ WHY THE UNGUARDED WHOLE-PROGRAM FORM IS FALSE

  ⚠ The §5 theorems below are TRUE and non-trivial, but they refute `PairChan` WITHOUT the `dSafe`
  guard — a DIFFERENT statement from the guarded one corrected above.  Read them as: no pair-channel
  claim can cover a Hadamard, so the fragment boundary is real.

  `PairChan dim aenv env off c` says the lowered channel sends `|f⟩⟨g|` to `κ f g • |πf⟩⟨πg|` with
  `κ f f = 1` and `π = dSem`.  At `g = f` that forces
  `c_eval C (pureOf f) = pureOf (dSem f)` (`CircPairFragment.diagonal_coefficient_is_pinned`):
  **a pair channel takes every computational basis state to a computational basis state.**  A
  Hadamard provably does not (`embedU_H_moves_every_basis_state`, §5) — and the ideal-QFT program is
  built out of Hadamards: MEASURED at `idealEnvG`, `#eval`-counted per stage,

  | stage (header numbering) | subject | `.H` nodes | `dFrag` | in this column? |
  |---|---|---|---|---|
  | (1) `cosetPrepFromZero` ×2 | coset/runway prep | 2 each | `false` | ✗ — opens with an `H` band |
  | (2) `hadamards expWire (numMults·wExp)` | the ideal-QFT source | 6 | `false` | ✗ — pure `H` band |
  | (3) `Circ.X ctrl` | hold the lookup control | 0 | `true` | **✓ §4** |
  | (4) `gModExpIdealLoaded` | windowed modexp | **324** | `false` | ✗ |
  | (5) `gIdealIQFT` | the coherent inverse QFT | 6 | `false` | ✗ — §5 REFUTES its read cell |
  | (6) `gExpAllMeasure` | exponent readout | 0 | `false` | **✓ §4** (via §2, not via `dFrag`) |
  | (7) accumulator readout | `forRange … Circ.mz …` | 0 | `true` | **✓ §4** |

  `dFrag ge2021IdealQFTFullShorInst = false` and `dRev … = false` are `rfl` in §5, so the census is
  kernel-checked, not asserted.

  ## WHAT IS PROVED

  * §1 — the two STRUCTURAL RULES the column needs and the repo did not have: `pairChan_seq` and
    `pairChan_forRange` at the `Circ` level (`CircPairFragment` had `isPair_useq` / `isPair_foldl`
    only at the `BaseCom` level, welded into one monolithic `dFrag` induction).  Plus
    `pairChan_superposition` / `prefix_then_pairChan`, which are `CircPairFragment`'s §5/§5b with the
    `dFrag` hypothesis replaced by `PairChan` — so they now accept §2's cells too.
  * §2 — ★ `Circ.mzRecord` AT PAIR STRENGTH.  This is a genuine EXTENSION of the reachable set:
    `mzRecord q rec = measure q q ⨾ cif q (CX q rec ⨾ X q)` is **outside `dFrag`**
    (`mzRecord_not_dFrag`) because `isMz` deliberately refuses anything but the bare release cell,
    and `dSafe` is `False` on it.  It is nonetheless a pair channel, and `dSem` already computes its
    label map correctly.  This is what buys stage (6).
  * §4 — the column: stages (3), (6) and (7), each `∀ dim off env aenv`, and the **composed
    READOUT TAIL** `gExpAllMeasure ⨾ readoutStage` — the program's entire post-QFT half.
  * §5 — the boundary, as theorems: a bare `H` has no pair channel at all
    (`H_has_no_pair_channel`), and `A ⨾ H q` has none whenever `A` does
    (`no_pairChan_of_trailing_H`) — instantiated at the SHIPPED coherent read cell
    (`idealReadCell_has_no_pair_channel`), whose obstruction is therefore attributable to the
    closing Hadamard and to nothing else.
  * §6 — anti-vacuity: the ∀-hypotheses are SATISFIED at the shipped layout
    (`readoutTail_pairChan_at_shipped_layout`), and the safety hypothesis genuinely bites
    (`readoutStage_not_dSafe_at_30`).

  ## ⚠ WHAT IS **NOT** PROVED

  * Nothing here says the modexp computes `g^e mod N`, nor that the ladder is an inverse Fourier
    transform, nor anything about outcome probabilities.  `PairChan` is a statement about the SHAPE
    of the channel, not about which value it computes — the same reading `MainTheorem` §1b insists
    on for G25.
  * The subjects of §4 are the SHIPPED gadget bodies, resolved through `idealEnv.find` by `rfl`
    (`expAllMeasureBody_is_shipped`, `idealReadCell_is_shipped`) and anchored into the frozen
    program by `rfl` (`readoutTail_is_the_program_tail`, `holdCtrl_is_the_program_stage`).  The
    composed `readoutTail` replaces the program's `.call "gExpAllMeasure"` by that body — which is
    what `Circ.instantiate` does, but this module states it as a composition rather than deriving it
    from an instantiation lemma.
  * `¬ PairChan` is proved for the ideal read CELL, not for the whole program: a composite's
    `PairChan` does not decompose, so the cell-level refutation does not lift by itself.  What DOES
    lift is the reading of the census table above.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each
  deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairFragment
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option maxRecDepth 40000

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GateLang.GExpr
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircPairFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT
  (idealEnv idealEnvG ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap (readoutStage)
open Matrix

/-! ## §1. ★★★★★★ THE STRUCTURAL RULES

`CircPairFragment` proves `isPair_useq` and `isPair_foldl` at the `BaseCom` level and then consumes
them inside ONE `dFrag` induction.  A caller who wants to compose two gadgets that are pair channels
for DIFFERENT reasons — one by `dFrag`, one by §2 — cannot use that induction.  §1 lifts the two
rules to the `Circ` level, where `PairChan` lives, so the column can be built stage by stage. -/

/-- **★★★★★★ THE `seq` RULE, AT THE `Circ` LEVEL.**  Two pair channels in sequence are a pair
channel, and the label map is `dSem`'s own composition.

⚠ The three recogniser hypotheses are not bureaucracy: `dSem` on a `.seq` FIRST asks whether the
whole term is one of the three release cells, and on those the label map is a wire clear rather than
a composition.  Demanding `none` is exactly the side condition that makes the conclusion about the
composition.  At every concrete call site below they are `rfl`. -/
theorem pairChan_seq (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (hmz : isMz (Circ.seq a b) = none) (hmx : isMx (Circ.seq a b) = none)
    (hmxrz : isMxRz (Circ.seq a b) = none)
    (ha : PairChan dim aenv env off a) (hb : PairChan dim aenv env off b) :
    PairChan dim aenv env off (Circ.seq a b) := by
  obtain ⟨A, hA, hAp⟩ := ha
  obtain ⟨B, hB, hBp⟩ := hb
  refine ⟨Com.useq A B, ?_, ?_⟩
  · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hB]
  · obtain ⟨κ, h1, hv⟩ := isPair_useq dim A B _ _ hAp hBp
    exact ⟨κ, h1, fun f g => by
      simp only [dSem_seq_none aenv env off hmz hmx hmxrz]
      exact hv f g⟩

/-- **★★★★★★ THE `forRange` RULE, AT THE `Circ` LEVEL.**  A loop whose body is a pair channel at
every binding of the loop variable is a pair channel, with `dSem`'s own `foldl` as its label map.

★ The engine is `isPair_foldl` and `toBaseCom_forRange_foldl_mem`; nothing is re-derived. -/
theorem pairChan_forRange (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (hcell : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      PairChan dim aenv ((v, lo.eval env aenv + k) :: env) off b) :
    PairChan dim aenv env off (Circ.forRange v lo hi b) := by
  classical
  choose cell hcellL hcellP using
    (fun k (hk : k < hi.eval env aenv - lo.eval env aenv) => hcell k hk)
  let CELL : Nat → BaseCom dim := fun k =>
    if hk : k < hi.eval env aenv - lo.eval env aenv then cell k hk else Com.cskip
  let PI : Nat → (Nat → Bool) → (Nat → Bool) := fun k f =>
    dSem aenv off b ((v, lo.eval env aenv + k) :: env) f
  have hCELL : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (CELL k) := by
    intro k hk; simp only [CELL, dif_pos hk]; exact hcellL k hk
  have hCELLp : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
      IsPair dim (CELL k) (PI k) := by
    intro k hk
    have hk' := List.mem_range.mp hk
    simp only [CELL, dif_pos hk']
    exact hcellP k hk'
  refine ⟨(List.range (hi.eval env aenv - lo.eval env aenv)).foldl
    (fun a k => Com.useq a (CELL k)) Com.cskip,
    toBaseCom_forRange_foldl_mem dim aenv env off v lo hi b CELL hCELL, ?_⟩
  obtain ⟨κ, h1, hv⟩ := isPair_foldl dim CELL PI
    (List.range (hi.eval env aenv - lo.eval env aenv)) hCELLp Com.cskip id (isPair_cskip dim)
  exact ⟨κ, h1, fun f g => hv f g⟩

/-- **★★★★★ ANY PAIR CHANNEL TRANSPORTS AN ARBITRARY SUPERPOSITION.**  `CircPairFragment`'s
`dFrag_superposition` with the `dFrag` hypothesis replaced by `PairChan` — so §2's cells, which are
NOT `dFrag`, get the superposition statement too. -/
theorem pairChan_superposition (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (c : Circ)
    (hc : PairChan dim aenv env off c)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ (C : BaseCom dim) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, κ f f = 1)
      ∧ c_eval C (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y))
          = ∑ x ∈ S, ∑ y ∈ S,
              ((α x * star (α y)) * κ (F x) (F y))
                • outerOf dim (dSem aenv off c env (F x)) (dSem aenv off c env (F y)) := by
  obtain ⟨C, hC, κ, h1, hv⟩ := hc
  refine ⟨C, κ, hC, h1, ?_⟩
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [c_eval_smul, hv (F x) (F y), smul_smul]

/-- **★★★★★ A SUPERPOSITION-PREPARING PREFIX, THEN ANY PAIR CHANNEL.**  `prefix_then_dFrag`
generalised the same way.  ⇒ This is the shape the ideal-QFT program's H-carrying stages actually
have (`cosetPrepFromZero` is `hadamards ⨾ <reversible arithmetic>`), and `CircPairFragment`'s
`foldl_H_of_pure` supplies `hA` for a Hadamard band. -/
theorem prefix_then_pairChan (dim : Nat) (A : BaseCom dim) (c : Circ)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hc : PairChan dim aenv env off c)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) (rho0 : DensityMat dim)
    (hA : c_eval A rho0 = ∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) :
    ∃ (C : BaseCom dim) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, κ f f = 1)
      ∧ c_eval (Com.useq A C) rho0
          = ∑ x ∈ S, ∑ y ∈ S, ((α x * star (α y)) * κ (F x) (F y))
              • outerOf dim (dSem aenv off c env (F x)) (dSem aenv off c env (F y)) := by
  obtain ⟨C, κ, hC, h1, hv⟩ := pairChan_superposition dim aenv env off c hc S α F
  refine ⟨C, κ, hC, h1, ?_⟩
  show c_eval C (c_eval A rho0) = _
  rw [hA]; exact hv

/-! ## §2. ★★★★★★ `Circ.mzRecord` AT PAIR STRENGTH — REACHING PAST `dFrag`

`Circ.mzRecord q rec = measure q q ⨾ cif q (CX q rec ⨾ X q)` is GE2021's RECYCLING primitive: it
measures `q`, copies the outcome onto a fresh record wire, and resets `q`.

⚠ It is outside the `dFrag` fragment, and that is not an oversight: `isMz` is deliberately narrower
than the peephole recogniser (`CircMzFragment` §1), so `mzRecord` matches none of the three release
cells and falls through to `dFrag (.measure …) && …`, which is `false`.  `dSafe` is `False` on it for
the same reason.  So `dFrag_pair_channel` cannot see stage (6) at all, at any layout.

It is nonetheless a pair channel — and `dSem` already computes its label map CORRECTLY (§2's
`mzRecord_dSem`), because `dSem`'s `.cif` arm reads the guard off the label.  ⇒ The extension is a
theorem about the shipped primitive, not a change to the fragment. -/

/-- The record cell's guarded body: copy the outcome, then clear the wire. -/
def recBody (q rec : GExpr) : Circ := Circ.seq (Circ.CX q rec) (Circ.X q)

/-- `mzRecord` is not the bare `mz` release cell — `isMz` refuses it. -/
theorem mzRecord_isMz (q rec : GExpr) : isMz (Circ.mzRecord q rec) = none := by
  cases h : isMz (Circ.mzRecord q rec) with
  | none => rfl
  | some r => exact absurd (isMz_eq_some h) (by simp [Circ.mzRecord, Circ.mz])

/-- …nor an X-basis release cell. -/
theorem mzRecord_isMx (q rec : GExpr) : isMx (Circ.mzRecord q rec) = none := rfl

/-- …nor an `mx_rz` cell. -/
theorem mzRecord_isMxRz (q rec : GExpr) : isMxRz (Circ.mzRecord q rec) = none := rfl

/-- ⚠★★★★ **AND SO IT IS OUTSIDE `dFrag`.**  The negative control for §2: without it, "the column
covers stage (6)" would look like a corollary of the existing induction, which it provably is not. -/
theorem mzRecord_not_dFrag (q rec : GExpr) : dFrag (Circ.mzRecord q rec) = false := by
  show ((isMz (Circ.mzRecord q rec)).isSome || (isMx (Circ.mzRecord q rec)).isSome
    || (match isMxRz (Circ.mzRecord q rec) with | some (_, P) => dPhase P | none => false)
    || (dFrag (Circ.measure q q) && dFrag (Circ.cif q (recBody q rec)))) = false
  rw [mzRecord_isMz, mzRecord_isMx, mzRecord_isMxRz]
  rfl

/-- ★★★★ **`dSem` ALREADY GETS THE RECORD CELL RIGHT.**  A bare `.measure` is the identity on labels
and the `.cif` arm reads the guard off the label, so `dSem` of the whole cell is exactly
"if the wire reads 1, copy and clear; otherwise do nothing".  ⇒ Nothing about §2 required changing
the carrier. -/
theorem mzRecord_dSem (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q rec : GExpr)
    (h : Nat → Bool) :
    dSem aenv off (Circ.mzRecord q rec) env h
      = cifSem (off + q.eval env aenv) (fun x => dSem aenv off (recBody q rec) env x) h := by
  have hz : isMz (Circ.seq (Circ.measure q q) (Circ.cif q (recBody q rec))) = none :=
    mzRecord_isMz q rec
  have hx : isMx (Circ.seq (Circ.measure q q) (Circ.cif q (recBody q rec))) = none :=
    mzRecord_isMx q rec
  have hxr : isMxRz (Circ.seq (Circ.measure q q) (Circ.cif q (recBody q rec))) = none :=
    mzRecord_isMxRz q rec
  show dSem aenv off (Circ.seq (Circ.measure q q) (Circ.cif q (recBody q rec))) env h = _
  rw [dSem_seq_none aenv env off hz hx hxr h]
  rfl

/-- **★★★★★★ THE RECYCLING PRIMITIVE IS A PAIR CHANNEL.**

`|f⟩⟨g| ↦ κ f g • |πf⟩⟨πg|` with `κ f f = 1`, `π = dSem`.  The coefficient is built by composition:
the bare measurement contributes `[f n = g n]` (`measure_pair`) and the feed-forward `.cif`
contributes `cifKappa` (`cif_pair_channel`) — so the theorem says exactly which coherence a recycled
readout destroys, rather than asserting that none is destroyed.

★ Every ingredient already existed; what was missing was that they compose over a cell the `dFrag`
induction structurally cannot enter. -/
theorem mzRecord_pairChan (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr)
    (hq : off + q.eval env aenv < dim) (hr : off + rec.eval env aenv < dim)
    (hne : q.eval env aenv ≠ rec.eval env aenv) :
    PairChan dim aenv env off (Circ.mzRecord q rec) := by
  classical
  obtain ⟨B, hB, κB, h1B, hvB⟩ :=
    pairChan_of_dRev dim hd (recBody q rec) rfl aenv env off ⟨⟨hq, hr, hne⟩, hq⟩
  refine ⟨Com.useq (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
      (Com.meas (off + q.eval env aenv) B Com.cskip), ?_, ?_⟩
  · show (match (Circ.measure q q).toBaseCom aenv dim env off,
            (Circ.cif q (recBody q rec)).toBaseCom aenv dim env off with
          | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [cif_lowers_to_meas dim aenv env off q (recBody q rec) B hB]
    rfl
  · have hA : IsPair dim (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip : BaseCom dim) id :=
      ⟨fun f g => if f (off + q.eval env aenv) = g (off + q.eval env aenv) then (1 : ℂ) else 0,
       fun f => by simp, fun f g => measure_pair dim _ hq f g⟩
    have hBp : IsPair dim (Com.meas (off + q.eval env aenv) B Com.cskip)
        (cifSem (off + q.eval env aenv) (fun f => dSem aenv off (recBody q rec) env f)) :=
      ⟨cifKappa (off + q.eval env aenv) κB,
       fun f => cifKappa_diagonal _ κB h1B f,
       fun f g => cif_pair_channel dim _ hq B _ κB hvB f g⟩
    obtain ⟨κ, h1, hv⟩ := isPair_useq dim _ _ _ _ hA hBp
    refine ⟨κ, h1, fun f g => ?_⟩
    show c_eval _ (outerOf dim f g)
        = κ f g • outerOf dim (dSem aenv off (Circ.mzRecord q rec) env f)
                              (dSem aenv off (Circ.mzRecord q rec) env g)
    rw [mzRecord_dSem aenv env off q rec f, mzRecord_dSem aenv env off q rec g]
    exact hv f g

/-- ⚠★★★★ **THE LABEL MAP IS THE PHYSICALLY RIGHT ONE, MEASURED.**  `dSem` is TOTAL and therefore
LOSSY off `dFrag` — a bare `.measure` is the identity on labels — so "`dSem` computes it" needs a
witness rather than an argument.  On `mzRecord 3 7`: an input reading `1` on wire 3 leaves wire 3
CLEARED and wire 7 SET; an input reading `0` leaves both at `0`.  Four `rfl`s, so §2's `π` is not
silently the identity. -/
theorem mzRecord_dSem_copies_and_clears :
    dSem arrs 0 (Circ.mzRecord (lit 3) (lit 7)) [] (fun i => decide (i = 3)) 3 = false
  ∧ dSem arrs 0 (Circ.mzRecord (lit 3) (lit 7)) [] (fun i => decide (i = 3)) 7 = true
  ∧ dSem arrs 0 (Circ.mzRecord (lit 3) (lit 7)) [] (fun _ => false) 3 = false
  ∧ dSem arrs 0 (Circ.mzRecord (lit 3) (lit 7)) [] (fun _ => false) 7 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §3. THE SUBJECTS — resolved through `idealEnv.find`, anchored into the frozen program

Nothing below is transcribed.  Each body is checked against `idealEnv.find` by `rfl`, and each stage
is checked to be a factor of `ge2021IdealQFTFullShor` by `rfl`. -/

/-- Stage (3): hold the lookup control at |1⟩ (`GE2021IdealQFT.lean:223`). -/
def holdCtrlStageBody : Circ := Circ.X (var "ctrl")

/-- Stage (6)'s gadget body: the whole exponent register measured, recorded and reset. -/
def expAllMeasureBody : Circ :=
  Circ.forRange "g" (lit 0) (mul (var "numMults") (var "wExp"))
    (Circ.mzRecord (add (var "expWire") (var "g")) (add (var "recBase") (var "g")))

/-- Stage (5)'s inner cell: one exponent qubit's coherent ladder, then its closing Hadamard. -/
def idealReadCell : Circ :=
  Circ.seq
    (Circ.forRange "t" (mul (div (mul (var "m") (var "wExp")) (var "nA")) (var "nA"))
        (add (mul (var "m") (var "wExp")) (var "i"))
      (Circ.cphase (add (var "expWire") (var "t"))
                   (add (var "expWire") (add (mul (var "m") (var "wExp")) (var "i")))
                   (sub (add (mul (var "m") (var "wExp")) (var "i")) (var "t"))))
    (Circ.H (add (var "expWire") (add (mul (var "m") (var "wExp")) (var "i"))))

/-- ★★★★ **IT IS THE SHIPPED GADGET.**  `gExpAllMeasure`'s body, straight out of `idealEnv`. -/
theorem expAllMeasureBody_is_shipped :
    (idealEnv.find "gExpAllMeasure").map (fun d => d.body) = some expAllMeasureBody := rfl

/-- ⚠★★★★★ **WHY §4 MAY STATE THE TAIL WITH THE BODY IN PLACE OF THE CALL.**  `gExpAllMeasure`'s
parameter list is `["wExp","expWire","recBase","numMults"]` and the program's call site
(`readoutTail_is_the_program_tail`) passes each parameter its OWN name as a `var`.  So the
substitution `Circ.instantiate` performs on this body is the IDENTITY on names, and
`expAllMeasureBody` read at the ambient environment is the call's meaning rather than a lookalike. -/
theorem expAllMeasure_params_match_the_call_site :
    (idealEnv.find "gExpAllMeasure").map (fun d => d.params)
      = some ["wExp", "expWire", "recBase", "numMults"] := rfl

/-- ★★★★ …and `gIdealIQFTRead`'s body is the `forRange` over §3's cell. -/
theorem idealReadCell_is_shipped :
    (idealEnv.find "gIdealIQFTRead").map (fun d => d.body)
      = some (Circ.forRange "i" (lit 0) (var "wExp") idealReadCell) := rfl

/-- ★★★★ **THE ANCHOR FOR §4's COMPOSITE.**  The last two factors of the frozen program are the
`gExpAllMeasure` call and `readoutStage`, in that order, seven `.seq` levels down. -/
theorem readoutTail_is_the_program_tail :
    ∃ p1 p2 p3 p4 p5 p6 : Circ,
      ge2021IdealQFTFullShor
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq p5 (Circ.seq p6
            (Circ.seq (Circ.call "gExpAllMeasure"
                [var "wExp", var "expWire", var "recBase", var "numMults"] MapExpr.idM)
              readoutStage)))))) :=
  ⟨_, _, _, _, _, _, rfl⟩

/-- ★★★★ …and stage (3) is the frozen program's fourth factor. -/
theorem holdCtrl_is_the_program_stage :
    ∃ p1 p2 p3 tail : Circ,
      ge2021IdealQFTFullShor
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq holdCtrlStageBody tail))) :=
  ⟨_, _, _, _, rfl⟩

/-! ## §4. ★★★★★★ THE COLUMN -/

/-- **★★★★★ STAGE (3) IS A PAIR CHANNEL, ∀ WIDTH, OFFSET AND ENVIRONMENT.** -/
theorem holdCtrl_pairChan (dim off : Nat) (hd : 0 < dim) (env : VarEnv) (aenv : ArrEnv)
    (hs : dSafe dim off holdCtrlStageBody env aenv) :
    PairChan dim aenv env off holdCtrlStageBody :=
  pairChan_of_dRev dim hd _ rfl aenv env off hs

/-- The accumulator readout IS inside the fragment — its cell is the bare `Circ.mz`. -/
theorem readoutStage_dFrag : dFrag readoutStage = true := rfl

/-- **★★★★★ STAGE (7), THE ACCUMULATOR READOUT, IS A PAIR CHANNEL.** -/
theorem readoutStage_pairChan (dim off : Nat) (hd : 0 < dim) (env : VarEnv) (aenv : ArrEnv)
    (hs : dSafe dim off readoutStage env aenv) :
    PairChan dim aenv env off readoutStage :=
  dFrag_pair_channel dim hd _ readoutStage_dFrag aenv env off hs

/-- **★★★★★★ STAGE (6), THE EXPONENT READOUT, IS A PAIR CHANNEL — AT EVERY WIDTH, OFFSET AND
PARAMETER SETTING.**

⚠ Read the hypothesis honestly: it is the per-index wire condition `dSafe` WOULD have imposed if
`mzRecord` were in its domain (it is not — §2).  Stating it explicitly is what makes the theorem
parametric in the paper's schedule rather than pinned to the toy environment. -/
theorem expAllMeasureBody_pairChan (dim off : Nat) (hd : 0 < dim) (env : VarEnv) (aenv : ArrEnv)
    (hw : ∀ k, k < (mul (var "numMults") (var "wExp")).eval env aenv →
      off + (add (var "expWire") (var "g")).eval (("g", 0 + k) :: env) aenv < dim
      ∧ off + (add (var "recBase") (var "g")).eval (("g", 0 + k) :: env) aenv < dim
      ∧ (add (var "expWire") (var "g")).eval (("g", 0 + k) :: env) aenv
          ≠ (add (var "recBase") (var "g")).eval (("g", 0 + k) :: env) aenv) :
    PairChan dim aenv env off expAllMeasureBody := by
  refine pairChan_forRange dim aenv env off "g" (lit 0)
    (mul (var "numMults") (var "wExp")) _ (fun k hk => ?_)
  have hk' : k < (mul (var "numMults") (var "wExp")).eval env aenv := by
    simpa using hk
  obtain ⟨h1, h2, h3⟩ := hw k hk'
  exact mzRecord_pairChan dim hd aenv _ off _ _ h1 h2 h3

/-- The program's post-QFT half: the exponent readout followed by the accumulator readout. -/
def readoutTail : Circ := Circ.seq expAllMeasureBody readoutStage

/-- **★★★★★★ THE WHOLE READOUT TAIL OF THE IDEAL-QFT PROGRAM IS A PAIR CHANNEL, AT EVERY WIDTH,
OFFSET AND ENVIRONMENT.**

This is the largest contiguous stage set of `ge2021IdealQFTFullShor` for which the statement is
TRUE — everything earlier carries a Hadamard, and §5 proves a Hadamard has no pair channel.

⇒ Consequence, via `pairChan_superposition`: whatever superposition the coherent QFT leaves on the
exponent register, the entire readout transports it to the corresponding `dSem`-relabelled
superposition with pair weights `κ`, `κ f f = 1`.  That is the honest statement of what the two
readouts do to coherence. -/
theorem readoutTail_pairChan (dim off : Nat) (hd : 0 < dim) (env : VarEnv) (aenv : ArrEnv)
    (hw : ∀ k, k < (mul (var "numMults") (var "wExp")).eval env aenv →
      off + (add (var "expWire") (var "g")).eval (("g", 0 + k) :: env) aenv < dim
      ∧ off + (add (var "recBase") (var "g")).eval (("g", 0 + k) :: env) aenv < dim
      ∧ (add (var "expWire") (var "g")).eval (("g", 0 + k) :: env) aenv
          ≠ (add (var "recBase") (var "g")).eval (("g", 0 + k) :: env) aenv)
    (hs : dSafe dim off readoutStage env aenv) :
    PairChan dim aenv env off readoutTail :=
  pairChan_seq dim aenv env off _ _ rfl rfl rfl
    (expAllMeasureBody_pairChan dim off hd env aenv hw)
    (readoutStage_pairChan dim off hd env aenv hs)

/-! ## §5. ⚠★★★★★★ THE BOUNDARY — why the UNGUARDED whole-program form is FALSE

⚠ See §5a: the GUARDED form (with `dSafe`, as G25 carries it) is VACUOUSLY TRUE, not false. -/

/-- **★★★★★★ A HADAMARD MOVES EVERY COMPUTATIONAL BASIS STATE.**

`c_eval (embedU (H n)) (pureOf g) ≠ pureOf g` for every `g`, at every in-range wire.

★ The proof is a conjugation, not an index computation: project onto the OPPOSITE value of `g n`.
`proj_outerOf` kills three of `embedU_H_outer`'s four terms and keeps the fourth with coefficient
`½`, while the right-hand side is annihilated outright — so `½ • |h⟩⟨h| = 0` with `|h⟩⟨h| ≠ 0`. -/
theorem embedU_H_moves_every_basis_state (dim n : Nat) (hn : n < dim) (g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H n) : BaseCom dim) (pureOf dim g)
      ≠ pureOf dim g := by
  intro key
  rw [← outerOf_self, embedU_H_outer dim n hn g g] at key
  have h0 : update g n false n = false := by simp [update]
  have h1 : update g n true n = true := by simp [update]
  cases hg : g n
  · have hconj := congrArg (fun M : DensityMat dim =>
        FormalRV.Framework.BaseUCom.proj n dim true * M
          * (FormalRV.Framework.BaseUCom.proj n dim true).conjTranspose) key
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      proj_outerOf dim n hn true, hg, h0, h1] at hconj
    simp only [Bool.false_eq_true, reduceIte, star_zero, mul_zero, star_one,
      one_mul, mul_one, zero_smul, smul_zero, zero_add, add_zero, one_smul] at hconj
    exact absurd hconj (by
      intro hz
      rcases smul_eq_zero.mp hz with h | h
      · norm_num at h
      · exact outerOf_self_ne_zero dim (update g n true) h)
  · have hconj := congrArg (fun M : DensityMat dim =>
        FormalRV.Framework.BaseUCom.proj n dim false * M
          * (FormalRV.Framework.BaseUCom.proj n dim false).conjTranspose) key
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      proj_outerOf dim n hn false, hg, h0, h1] at hconj
    simp only [Bool.true_eq_false, reduceIte, star_zero, mul_zero,
      star_one, mul_one, zero_smul, smul_zero, zero_add, add_zero, one_smul] at hconj
    exact absurd hconj (by
      intro hz
      rcases smul_eq_zero.mp hz with h | h
      · norm_num at h
      · exact outerOf_self_ne_zero dim (update g n false) h)

/-- **★★★★★★ A BARE HADAMARD HAS NO PAIR CHANNEL.**

`dSem` sends `.H` to the identity, so `PairChan` would force the Hadamard channel to fix every basis
state — which the theorem above refutes.

⇒ This is why the goal "`PairChan` for `ge2021IdealQFTFullShor`" is FALSE rather than open: the
program's superposition source is exactly this constructor. -/
theorem H_has_no_pair_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr)
    (hq : off + q.eval env aenv < dim) : ¬ PairChan dim aenv env off (Circ.H q) := by
  rintro ⟨C, hC, hp⟩
  have hCe : Com.embedU (FormalRV.Framework.BaseUCom.H (off + q.eval env aenv)) = C := by
    have h0 : (Circ.H q).toBaseCom aenv dim env off
        = some (Com.embedU (FormalRV.Framework.BaseUCom.H (off + q.eval env aenv))) := rfl
    rw [h0] at hC; exact Option.some_inj.mp hC
  refine embedU_H_moves_every_basis_state dim _ hq (fun _ => false) ?_
  rw [hCe]
  exact diagonal_coefficient_is_pinned dim C _ hp (fun _ => false)

/-- A `.seq` ending in a bare `H` is none of the three release cells. -/
theorem trailingH_isMz (a : Circ) (q : GExpr) : isMz (Circ.seq a (Circ.H q)) = none := by
  cases h : isMz (Circ.seq a (Circ.H q)) with
  | none => rfl
  | some r => exact absurd (isMz_eq_some h) (by simp [Circ.mz])

theorem trailingH_isMx (a : Circ) (q : GExpr) : isMx (Circ.seq a (Circ.H q)) = none := by
  cases h : isMx (Circ.seq a (Circ.H q)) with
  | none => rfl
  | some r => exact absurd (isMx_eq_some h) (by simp [Circ.mz])

theorem trailingH_isMxRz (a : Circ) (q : GExpr) : isMxRz (Circ.seq a (Circ.H q)) = none := by
  cases h : isMxRz (Circ.seq a (Circ.H q)) with
  | none => rfl
  | some rP => exact absurd (isMxRz_eq_some h) (by simp [mxRzCell])

/-- **★★★★★★ A TRAILING HADAMARD DESTROYS THE PAIR FORM.**

If `A` is a pair channel then `A ⨾ H q` is not.  ★ The argument is exactly the composition rule read
backwards: both `PairChan`s pin the diagonal action, and dividing one by the other leaves the
Hadamard fixing a basis state — impossible. -/
theorem no_pairChan_of_trailing_H (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a : Circ) (q : GExpr) (hq : off + q.eval env aenv < dim)
    (ha : PairChan dim aenv env off a) :
    ¬ PairChan dim aenv env off (Circ.seq a (Circ.H q)) := by
  rintro ⟨D, hD, hDp⟩
  obtain ⟨A, hA, hAp⟩ := ha
  have hDe : Com.useq A
      (Com.embedU (FormalRV.Framework.BaseUCom.H (off + q.eval env aenv))) = D := by
    have h0 : (Circ.seq a (Circ.H q)).toBaseCom aenv dim env off
        = some (Com.useq A
            (Com.embedU (FormalRV.Framework.BaseUCom.H (off + q.eval env aenv)))) := by
      show (match a.toBaseCom aenv dim env off, (Circ.H q).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [hA]; rfl
    rw [h0] at hD; exact Option.some_inj.mp hD
  have hcomp := diagonal_coefficient_is_pinned dim D _ hDp (fun _ => false)
  rw [← hDe] at hcomp
  have hsem : dSem aenv off (Circ.seq a (Circ.H q)) env (fun _ => false)
      = dSem aenv off a env (fun _ => false) :=
    dSem_seq_none aenv env off (trailingH_isMz a q) (trailingH_isMx a q)
      (trailingH_isMxRz a q) (fun _ => false)
  rw [hsem] at hcomp
  have hcomp2 : c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H (off + q.eval env aenv))
        : BaseCom dim) (c_eval A (pureOf dim (fun _ => false)))
      = pureOf dim (dSem aenv off a env (fun _ => false)) := hcomp
  have hpre := diagonal_coefficient_is_pinned dim A _ hAp (fun _ => false)
  rw [hpre] at hcomp2
  exact embedU_H_moves_every_basis_state dim _ hq
    (dSem aenv off a env (fun _ => false)) hcomp2

/-- **⚠★★★★★★ THE SHIPPED COHERENT-QFT READ CELL HAS NO PAIR CHANNEL — AND THE OBSTRUCTION IS THE
CLOSING HADAMARD, ATTRIBUTABLY.**

The controlled-phase ladder alone IS a pair channel (`dFrag`, supplied here as the hypothesis's
discharge), so the refutation cannot be blamed on the ladder, on the cross-block `t` bound, or on
measurement — the cell is measurement-free.  It is the `H` and nothing else.

⇒ Read together with §4: the ideal QFT is precisely the part of GE2021's algorithm that this column
CANNOT cover, which is the same boundary `CircPairFragment` §5b records for `gApproxModexp`. -/
theorem idealReadCell_has_no_pair_channel (dim off : Nat) (hd : 0 < dim)
    (env : VarEnv) (aenv : ArrEnv)
    (hladder : dSafe dim off
      (Circ.forRange "t" (mul (div (mul (var "m") (var "wExp")) (var "nA")) (var "nA"))
        (add (mul (var "m") (var "wExp")) (var "i"))
        (Circ.cphase (add (var "expWire") (var "t"))
                     (add (var "expWire") (add (mul (var "m") (var "wExp")) (var "i")))
                     (sub (add (mul (var "m") (var "wExp")) (var "i")) (var "t")))) env aenv)
    (hH : off + (add (var "expWire") (add (mul (var "m") (var "wExp")) (var "i"))).eval env aenv
        < dim) :
    ¬ PairChan dim aenv env off idealReadCell :=
  no_pairChan_of_trailing_H dim aenv env off _ _ hH
    (dFrag_pair_channel dim hd _ rfl aenv env off hladder)

/-- ⚠★★★★★ **THE CENSUS, KERNEL-CHECKED.**  The shipped instantiated program is NOT in the density
fragment, so `dFrag_pair_channel` does not apply to it at any layout. -/
theorem idealQFTInst_not_dFrag : dFrag ge2021IdealQFTFullShorInst = false := rfl

/-- …and not reversible either, so `pairChan_of_dRev` does not apply. -/
theorem idealQFTInst_not_dRev : dRev ge2021IdealQFTFullShorInst = false := rfl

/-! ## §6. ⚠ ANTI-VACUITY — the hypotheses are satisfiable, and they bite -/

/-- The wire hypothesis of §4, DISCHARGED at the shipped layout: `expWire = 400`, `recBase = 500`,
`numMults · wExp = 6`, so the six exponent wires and the six record wires are disjoint and both fit
below `dim = 600`. -/
theorem shipped_hw : ∀ k, k < (mul (var "numMults") (var "wExp")).eval idealEnvG arrs →
      0 + (add (var "expWire") (var "g")).eval (("g", 0 + k) :: idealEnvG) arrs < 600
      ∧ 0 + (add (var "recBase") (var "g")).eval (("g", 0 + k) :: idealEnvG) arrs < 600
      ∧ (add (var "expWire") (var "g")).eval (("g", 0 + k) :: idealEnvG) arrs
          ≠ (add (var "recBase") (var "g")).eval (("g", 0 + k) :: idealEnvG) arrs := by
  intro k hk
  have hk6 : k < 6 := hk
  have e1 : (add (var "expWire") (var "g")).eval (("g", 0 + k) :: idealEnvG) arrs
      = 400 + (0 + k) := rfl
  have e2 : (add (var "recBase") (var "g")).eval (("g", 0 + k) :: idealEnvG) arrs
      = 500 + (0 + k) := rfl
  rw [e1, e2]
  omega

/-- **⚠★★★★★ §4's ∀-STATEMENT IS NOT EMPTY.**  Both hypotheses hold together at a concrete
`(dim, off, env, aenv) = (600, 0, idealEnvG, arrs)`, so `readoutTail_pairChan` has a witness.

`dSafe` is discharged by REFLECTION (`dSafeB_iff`), not by `decide`: the bridge is an ordinary
induction and only a `Bool` evaluation is left to the kernel. -/
theorem readoutTail_pairChan_at_shipped_layout :
    PairChan 600 arrs idealEnvG 0 readoutTail :=
  readoutTail_pairChan 600 0 (by norm_num) idealEnvG arrs shipped_hw
    ((dSafeB_iff 600 readoutStage 0 idealEnvG arrs).mp rfl)

/-- ⚠★★★★ **AND THE SAFETY HYPOTHESIS GENUINELY BITES.**  At `dim = 30` the accumulator readout
reaches past the end of the device, so `dSafe` is FALSE there — `readoutStage_pairChan` is not
secretly hypothesis-free. -/
theorem readoutStage_not_dSafe_at_30 : ¬ dSafe 30 0 readoutStage idealEnvG arrs := by
  intro h
  have h1 : dSafeB 30 0 readoutStage idealEnvG arrs = true :=
    (dSafeB_iff 30 readoutStage 0 idealEnvG arrs).mpr h
  have h2 : dSafeB 30 0 readoutStage idealEnvG arrs = false := rfl
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- ⚠★★★★★ **AND THE LOOPS ARE NOT EMPTY.**  `pairChan_forRange` seeds at `Com.cskip`, so an empty
range would make §4's conclusion a theorem about the IDENTITY — the exact degeneracy this repo has
shipped before.  The exponent loop runs `numMults · wExp = 6` times at the shipped layout. -/
theorem exp_loop_is_not_empty :
    (mul (var "numMults") (var "wExp")).eval idealEnvG arrs = 6 := rfl

/-- …and the composite touches 30 distinct wires, so it is not the identity circuit. -/
theorem readoutTail_emits :
    (Circ.wires idealEnvG arrs readoutTail).eraseDups.length = 30 := rfl

/-! ## §7. Verifier gate -/

#verify_clean pairChan_seq
#verify_clean pairChan_forRange
#verify_clean pairChan_superposition
#verify_clean prefix_then_pairChan
#verify_clean mzRecord_isMz
#verify_clean mzRecord_isMx
#verify_clean mzRecord_isMxRz
#verify_clean mzRecord_not_dFrag
#verify_clean mzRecord_dSem
#verify_clean mzRecord_pairChan
#verify_clean mzRecord_dSem_copies_and_clears
#verify_clean expAllMeasureBody_is_shipped
#verify_clean expAllMeasure_params_match_the_call_site
#verify_clean idealReadCell_is_shipped
#verify_clean readoutTail_is_the_program_tail
#verify_clean holdCtrl_is_the_program_stage
#verify_clean holdCtrl_pairChan
#verify_clean readoutStage_dFrag
#verify_clean readoutStage_pairChan
#verify_clean expAllMeasureBody_pairChan
#verify_clean readoutTail_pairChan
#verify_clean embedU_H_moves_every_basis_state
#verify_clean H_has_no_pair_channel
#verify_clean trailingH_isMz
#verify_clean trailingH_isMx
#verify_clean trailingH_isMxRz
#verify_clean no_pairChan_of_trailing_H
#verify_clean idealReadCell_has_no_pair_channel
#verify_clean idealQFTInst_not_dFrag
#verify_clean idealQFTInst_not_dRev
#verify_clean shipped_hw
#verify_clean readoutTail_pairChan_at_shipped_layout
#verify_clean readoutStage_not_dSafe_at_30
#verify_clean exp_loop_is_not_empty
#verify_clean readoutTail_emits


/-! ## §5a. ⚠★★★★★★ THE GUARD IS UNSATISFIABLE — the literal G25 form says NOTHING here

The two theorems this module most needs, because without them §5 reads as though the guarded goal
had been refuted. It has not: it is vacuous. -/

/-- ★ `dSafe` is `False` on the shipped program, at EVERY width, offset and environment: its head
factor is `Circ.call "cosetPrepFromZero" …` and `dSafe`'s catch-all sends every `.call` to `False`. -/
theorem shipped_dSafe_is_unsatisfiable (dim off : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ¬ dSafe dim off FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor env aenv :=
  fun h => h.1

/-- ★★★★★★ ⇒ THE LITERAL TRANSCRIPTION OF G25 CONJUNCT (3) IS VACUOUSLY TRUE.

Anything at all may be concluded from the unsatisfiable guard, so this theorem is evidence of
NOTHING about the program. It is stated so that the vacuity is machine-checked rather than argued,
and so that no future reader mistakes §5 for a refutation of it. -/
theorem literal_goal_is_vacuously_true :
    ∀ (dim off : Nat), 0 < dim → ∀ (env : VarEnv) (aenv : ArrEnv),
      dSafe dim off FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor env aenv →
      PairChan dim aenv env off FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor :=
  fun dim off _ env aenv hs => absurd hs (shipped_dSafe_is_unsatisfiable dim off env aenv)

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn.shipped_dSafe_is_unsatisfiable
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn.literal_goal_is_vacuously_true
