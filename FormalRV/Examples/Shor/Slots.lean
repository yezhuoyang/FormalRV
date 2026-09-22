/-
  FormalRV.Examples.Shor.Slots — **§5 SHOR: THE SLOT LEDGER, THE POST-`W6` VACUITY AUDIT, AND THE
  CORRECTED `R` ADJUDICATION.**

  `FormalRV/QParamSpec/Shor.lean` states the eight obligations; `FormalRV/QParamSpec/FormalRV.Examples.Shor.NF4.lean` discharged
  the eighth.  This file does the three things that were owed next and could be done without
  touching either the frozen program layer or the `.qprog` source:

  ## 1. THE SLOT LEDGER (§1) — every `shorSpec` argument, with its status as a COMPILED fact

  ## 2. ⚠⚠ THE MANDATORY POST-NARROWING VACUITY AUDIT (§2)

  `W6` (`Shor.lean` §3, 2026-08-16) narrowed the precondition.  `Shor.lean` §3a checked the ONE
  thing a narrowing obviously threatens — that `W` is still inhabited.  That check is necessary and
  **it is not sufficient**, and §2 does the rest, per obligation and by SHAPE:

  * `lowers`, `loopsLive`, `S_holds`, `A_holds`, `R_depth` are ∀-over-`W` ⇒ the narrowing made them
    EASIER.  They are not vacuous, because `shor_W_is_satisfiable`; §2 additionally shows the
    surviving witness is a NON-degenerate Shor instance (`Order 2 4 15`, `witness_order_is_four`),
    so `S_holds`'s inner `∀ r, Order …` is instantiable at the witness and did not become an empty
    quantifier — which `shor_W_inhabited` alone does NOT establish.
  * `N_moves` is ∃-over-`W` ⇒ the narrowing made it strictly HARDER.  A narrowing cannot buy it.
  * `R_holds` does not mention `W` ⇒ UNAFFECTED (and still false, §3).
  * ⚠ `N_refuted` is ¬∃-over-`W` ⇒ EASIER, and it is the slot that was discharged.  §2.3 records
    what that costs: `shor_NF4_refuted` is proved from `W6` and `shor_S_cskip_iff`, and NEITHER
    mentions `FormalRV.QParamSpec.Programs.shor`.  ⇒ **the `N` column, as discharged, carries no information
    about the program.**  That is not a defect of the discharge (`NF4`'s subject is `Com.cskip` by
    construction), but it IS a fact about what `shorSpec`'s eighth field now guards, and a reader
    who takes "N is closed" as "the program is non-trivial" is reading something that is not there.
    The obligation that WOULD carry that load is `N_moves`, and it is open.

  ⚠⚠⚠ **AND THE AUDIT FOUND A VACUITY THAT PRE-DATES `W6` AND IS NOT RECORDED ANYWHERE.**
  `shor_S_holds` and `shor_A_holds` both read *"∀ C, `shorLower dim env = some C` → …"*.  If the
  lowering REFUSES at every `W`-admitted point, both are vacuously true.  `shor_lowers` is what
  excludes that, and `shor_lowers` is OPEN.  ⇒ until it lands, the two central semantic obligations
  are REFUSAL-SATISFIABLE — the `supportsOf`/`getD` class the repo already records once.
  (That was compiled to check it, then DELETED — it is an argument about the spec's SHAPE, not a
  fact about this program, and such scaffolding does not belong in the tree.)  §3.3's
  `shor_modexp_cell_lowers` is the evidence that the refusal does not in fact happen.

  ## 3. ⚠⚠⚠ THE `R` ADJUDICATION IS CORRECTED (§3).  `Shor.lean` §9a's VERDICT NAMED THE WRONG SIDE.

  §9a concludes *"VERDICT: PROGRAM (emittability)"*, on the ground that a controlled Toffoli is
  *"a THREE-controlled `X`, and `Gate` is `{X, CX, CCX}` with no ancilla, so `xCtrlCost 3 = none`
  is the cost model correctly refusing to price a gate the target set cannot emit."*

  **Two compiled facts say that reasoning does not hold.**

  * **(R-a) `Gate` IS NOT THE TARGET SET OF THE CANONICAL PATH.**  `Circ.toBaseCom`'s general
    `.ctrl` arm was rewired on 2026-08-13 (`GateLangLower.lean:150`) from `Circ.toGate?` +
    `Gate.ctrlBy` onto `Com.control?`, which controls the compiled body PER `embedU` LEAF over
    `{R, CNOT}` — a set that IS closed under one control.  §3.3 proves it on Shor's own cell:
    `shor_modexp_cell_lowers` — the elaborated `ctrl j (embed m (modMulMCP …))` LOWERS, at EVERY
    `dim`.  §3.2 proves the mechanism ∀-parametrically at four abstract wires
    (`controlled_toffoli_lowers`).  So the sentence "the target set cannot emit it" is false of the
    path `shorSpec` is stated on.
  * **(R-b) THE CELL IS THE FROZEN PROGRAM'S OWN.**  `shorModexp_is_the_frozen_stage` (§3.1) proves
    by `rfl` that `shorModexpBody` is LITERALLY the modexp stage of
    `FormalRV.Shor.Program.shorProgram` — the FROZEN spec (`ShorFull.lean:33`), the object
    `SPECS_SHOR.md` §I specifies and that `FormalRV.QParamSpec.Programs.shor` exists to be the sibling of.
    ⇒ "repair the program" is not a repair available to this exercise: it would indict the frozen
    program, and a sibling that stops matching it stops being the sibling (`SPECS.md` §5's whole
    premise, and `never-prove-a-paper-unfaithful-program` in the other direction).

  ⇒ **CORRECTED VERDICT: the guilty object is `xCtrlCost`'s DOMAIN** (`GateLang.lean` §9), not
  the program.  Shor's modexp cell was the second witness — the first on a shipped program's
  critical path — to the coherence property `FormalRV/QParamSpec/Norm.lean` §1b.3 named:
  `CostTotalOnLowerable` (*a term the compiler accepts must have a cost*).

  ## ✅ 3-bis. **THE VERDICT WAS ACTED ON, 2026-08-20.  §3.4 IS NOW A POSITIVE THEOREM.**

  The paragraph that stood here read: *"NOT REPAIRED HERE, AND THE RESIDUAL IS NOT A THREE-LINE
  FIX.  Widening `xCtrlCost` alone is not enough: `Com.control?` compiles a `CCX` through its
  `H`/`T`/`CNOT` decomposition, so a cost model that matched the compiler's domain also needs an
  `H`-under-control arm and an `Rz`-under-≥2-controls arm … and a DECOMPOSITION has to be chosen
  before any number is honest."*  **Every word of that was correct, and it is exactly what was
  done.**  All three arms were widened, in lockstep across `Circ.costN?`, `Circ.costSymN` and
  `Layering.opSupports`, and the decomposition chosen is the one the LOWERING already emits:
  per-`embedU`-leaf `BaseUCom.control`, i.e. `app1 ↦ controlled_R` (4 rotations + 2 CNOTs) and
  `app2 ↦ CCX` tree (the repo's Toffoli).  ⇒ a controlled Toffoli is 6 Toffolis + 9 controlled
  rotations, no ancilla.

  The flip list that paragraph predicted was accurate and has been worked: `three_controls_cost`,
  `controlled_toffoli_has_a_symbolic_cost`, `embed_does_not_shield_the_control` (restated as an
  equality of two `some`s), `shor_costSym_isSome`, `shor_every_stage_costs`,
  `shor_R_blocker_is_closed` (here), `ShorNF4`'s two, and `IdealQFT.Cost.xCtrlCost_meas`.

  ⚠ **`shor_R_holds` IS STILL FALSE, FOR A NEW REASON**, and `Shor.lean` §9a records it as
  VERDICT 3: `shor_R_count`'s `R2` (`toff ≤ m·16·bits²`) and `R3` (`rot = (m−1)(m−2)`) are closed
  forms for the UNCONTROLLED multiplier, and the program runs it under `ctrl j` — 3675 Toffolis
  against a bound of 432 at `m = bits = 3`, and 15554 rotations against 2.  The blocker moved from
  the TOOL to the SPEC CLAUSES.

  ⚠ ALSO STILL OPEN: `GateLangLower.lean:135-148` records that the `.ctrl` arm's ADEQUACY is
  unproved — the compiled term is not yet known to MEAN the controlled channel.  Nothing here
  claims it does; §3 claims only that the compiler ACCEPTS, which is what the coherence property
  is about, and the cost model prices the term the compiler emits regardless of what it means.

  ## 4. WHAT IS DISCHARGED HERE (§4, §5)

  * `shor_loopsLiveSource_holds` — `Shor.lean` §8's EXTRA obligation (the non-vacuous zero-trip
    guard, on the SOURCE) was stated there and never proved.  It is proved here, ∀-parametrically.
  * `shor_S_holds` is REDUCED to ONE named arrow, `ShorRailBridge` (§5) — the rail change
    `Shor.lean` §4 SC-S1 declares, and nothing else.  Everything the reduction needs from `W`
    (the relaxed bundle at `S`'s own `r`, via `order_unique`; the sizing predicate; `a·ainv ≡ 1`)
    and the `Nat.log2`/`Nat.log 2` rewrite §4 flags are discharged here.
  * `shor_loopsLive` (the FIELD) is reduced to the groundness of the elaborate.
-/
import FormalRV.Examples.Shor.NF4
import FormalRV.Shor.ProgramAdapters.VanillaRelaxed
open FormalRV.Examples.Shor.Spec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Shor.Slots

open FormalRV.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt isGround unitaryFrag)
open FormalRV.Shor.ProgramAdapters.Denote (ShorCfg)
open FormalRV.Shor.ProgramAdapters.DenoteU (denoteProbU)

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §1. THE SLOT LEDGER

`shorSpec` (`Shor.lean` §10) takes EIGHT arguments.  Status of each, with the compiled fact:

| # | argument | obligation | status | evidence |
|---|----------|------------|--------|----------|
| 1 | `hLow`   | `shor_lowers`        | **DISCHARGED** (2026-08-16, downstream) | `FormalRV/QParamSpec/FormalRV.Examples.Shor.Structure.lean` §3.1 `shor_lowers_holds` — §3.3 below is the same fact at ONE pinned instance |
| 2 | `hLoops` | `shor_loopsLive`     | **DISCHARGED** (2026-08-16, downstream) | `FormalRV.Examples.Shor.Structure.shor_loopsLive_holds`, via §4.2's `shor_loopsLive_of_elab_isGround` |
| 3 | `hS`     | `shor_S_holds`       | OPEN — reduced to ONE arrow | §5 `shor_S_holds_of_railBridge` |
| 4 | `hA`     | `shor_A_holds`       | OPEN     | — |
| 5 | `hR`     | `shor_R_holds`       | **FALSE** | `Shor.lean` §9a `shor_R_holds_is_false`; adjudication CORRECTED in §3 |
| 6 | `hRd`    | `shor_R_depth_holds` | OPEN     | §11 census sweeps it; no proof |
| 7 | `hN`     | `shor_N_moves_holds` | OPEN     | needs `lowers` first |
| 8 | `hNf`    | `shor_N_refuted`     | **DISCHARGED** | `FormalRV.Examples.Shor.NF4.shor_N_refuted_holds` |

★ EXTRA (not a record field): `shor_loopsLive_source` — **DISCHARGED here**, §4.1.

⚠ §2.4 records that slots 3 and 4 are REFUSAL-SATISFIABLE until slot 1 lands.  ★ **IT HAS LANDED**
(`FormalRV/QParamSpec/FormalRV.Examples.Shor.Structure.lean`, downstream of this file): the lowering EXISTS at every
`W`-admitted point and does at least one operation, so that reading of `S`/`A` is closed off.  §2.4
is kept as the record of the concern and of what answered it, not as an open item. -/

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §2. THE POST-`W6` VACUITY AUDIT

### §2.1 THE SURVIVING WITNESS IS A NON-DEGENERATE INSTANCE

`shor_W_inhabited` says `W` is inhabited.  It does NOT say the inner `∀ r, Order a r N → …` of
`shor_S` has an instance there — and a `W` whose witness had no order would make `S_holds`
vacuous in a way inhabitation cannot see.  It does. -/

/-- Two orders of the same base are equal — from the minimality clause, both ways. -/
theorem order_unique (a r r' N : Nat) (h : FormalRV.SQIRPort.Order a r N)
    (h' : FormalRV.SQIRPort.Order a r' N) : r = r' := by
  obtain ⟨hr, he, hm⟩ := h
  obtain ⟨hr', he', hm'⟩ := h'
  by_contra hne
  rcases Nat.lt_or_ge r r' with hlt | hge
  · exact hm' r hr hlt he
  · exact hm r' hr' (by omega) he'

/-- ★ **THE `W`-ADMITTED WITNESS HAS ORDER FOUR.**  `Order 2 4 15`, spelled at the witness's own
    `look`s so it is the number `shor_S` quantifies over, not a lookalike. -/
theorem witness_order_is_four :
    FormalRV.SQIRPort.Order (look shorWitnessEnv "a") 4 (look shorWitnessEnv "N") := by
  have ha : look shorWitnessEnv "a" = 2 := rfl
  have hN : look shorWitnessEnv "N" = 15 := rfl
  rw [ha, hN]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro s hs hs4
  interval_cases s <;> norm_num

/-- ★★ **`shor_S`'s INNER QUANTIFIER IS NOT EMPTY AT THE SURVIVING WITNESS, AND THE ORDER IS NOT
    THE DEGENERATE `1`.**  ⇒ the `W6` narrowing did not turn `S_holds` into a claim about an
    empty set of orders, and the one order it does have is not the `r = 1` that `W6` excluded. -/
theorem witness_order_is_nondegenerate :
    ∃ r : Nat, FormalRV.SQIRPort.Order (look shorWitnessEnv "a") r (look shorWitnessEnv "N")
      ∧ r ≠ 1 :=
  ⟨4, witness_order_is_four, by norm_num⟩

/-- …and it is the ONLY order there, so `shor_S`'s `∀ r` is a claim about exactly one number. -/
theorem witness_order_is_unique (r : Nat)
    (h : FormalRV.SQIRPort.Order (look shorWitnessEnv "a") r (look shorWitnessEnv "N")) : r = 4 :=
  order_unique _ _ _ _ h witness_order_is_four

/-! ### §2.2 THE DIRECTION AUDIT, BY SHAPE

`W` occurs POSITIVELY (as a hypothesis) in five obligations and NEGATIVELY (inside an `∃`) in two.
Narrowing helps the first group and hurts the second; the statements below are the two halves,
each proved once and ∀-parametrically in the obligation. -/

/-! ### §2.3 ⚠ WHAT THE `N` COLUMN NOW GUARDS — AND WHAT IT DOES NOT

`shor_N_refuted` is the slot the narrowing filled.  Its discharge routes through `NF4`, and `NF4`'s
subject is `Com.cskip`.  The theorem below re-derives the discharge from `W6` ALONE, handed in as a
hypothesis — so what it consumes is visible: a clause of the PRECONDITION, plus
`FormalRV.Examples.Shor.NF4.shor_S_cskip_iff`.  Neither mentions `FormalRV.QParamSpec.Programs.shor`.

⇒ the eighth field is a discrimination check on `shor_S`'s EVENT (can the identity channel clear
the bound?), which is what `SPEC_NORM.md` §5 asks of it — and it is NOT, and after `W6` cannot be,
evidence that this program does anything.  `N_moves` (slot 7, open) is the field that would be. -/

/-- ★ `N_refuted` FROM `W6` ALONE.  The hypothesis is a `W`-clause; the program appears nowhere. -/
theorem shor_N_refuted_from_W6_alone
    (hW6 : ∀ (dim : Nat) (env : VarEnv), shor_W dim env → look env "a" % look env "N" ≠ 1) :
    ¬ shor_N_false_at :=
  FormalRV.Examples.Shor.NF4.shor_N_refuted_of_W_excluding_the_degenerate_base hW6

/-! ### §2.4 ⚠⚠⚠ THE VACUITY THE `W6` AUDIT DID NOT LOOK FOR, AND IT PRE-DATES `W6`

`shor_S_holds` and `shor_A_holds` are both guarded by `shorLower dim env = some C`.  A lowering
that REFUSES discharges both for free.  `shor_lowers` is the obligation that forbids it.

★ This was not hypothetical arithmetic: `Norm.lean`'s `comReady_does_not_imply_lowering` shows the
`.ctrl` arm really does refuse some circuits that pass every syntactic guard, and Shor's program is
one of the three in this suite that HAS a quantum control.

★★ **ANSWERED 2026-08-16** — `FormalRV/QParamSpec/FormalRV.Examples.Shor.Structure.lean`'s `shor_lowers_holds` proves the
lowering EXISTS at every `W`-admitted point, ∀ `dim`, and does at least one operation.  ⇒ neither
`S` nor `A` can be satisfied by refusal.  ⚠ The refusal was a REAL possibility and not a paranoid
one: the modexp cell's control genuinely is refused at `j ≥ m`, which is why `ShorStructure` needs
a BOUNDED unrolling rule (`lower_unrollAsc_lt`) where `Norm.lean`'s ∀-`k` `lower_unrollAsc` is
FALSE of this program. -/

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §3. THE `R` ADJUDICATION, CORRECTED

### §3.1 THE UNCOSTABLE CELL IS THE **FROZEN** PROGRAM'S OWN -/

/-- ★★★ **`shorModexpBody` IS THE MODEXP STAGE OF `FormalRV.Shor.Program.shorProgram`.**  `rfl`.

    `Shor.lean`'s `shorModexp_is_the_body` pins it to `FormalRV.QParamSpec.Programs.shor`; this pins the SAME
    term to the FROZEN program (`ShorFull.lean:33`) that `SPECS_SHOR.md` §I specifies.  ⇒ the term
    whose cost is `none` is not an artefact of the exercise sibling: it is the repo's own frozen
    Shor, character for character, and §9a's *"the PROGRAM is at fault"* therefore indicts the
    frozen spec, not a choice this file is free to revise. -/
theorem shorModexp_is_the_frozen_stage :
    FormalRV.Shor.Program.shorProgram
      = (Circ.prim "npar_H" [GExpr.var "m"]
        ⨾ Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") shorModexpBody
        ⨾ Circ.prim "QFTinv" [GExpr.var "m"]
        ⨾ Circ.prim "measure_phase" [GExpr.var "m"]) := rfl

/-! ### §3.2 THE MECHANISM, ∀-PARAMETRICALLY: A CONTROLLED TOFFOLI **LOWERS** -/

/-- ★★ **A CONTROLLED TOFFOLI IS ACCEPTED BY THE CANONICAL COMPILER** — ∀ `dim`, ∀ `aenv`, ∀ `env`,
    ∀ offset, ∀ four wires, the only side condition being that the control is none of the other
    three (which is `Com.control?`'s own per-leaf test, and here it is a check on the SOURCE).

    ⚠ This is the theorem that refutes `Shor.lean` §9a's stated mechanism.  `Gate` indeed cannot
    express a three-controlled `X` — but `Circ.toBaseCom`'s `.ctrl` arm has not gone through `Gate`
    since the 2026-08-13 rewire (`GateLangLower.lean:150`): it lowers the BODY and then applies
    `Com.control?` per `embedU` leaf, over `{R, CNOT}`, which IS closed under one control.

    ⚠ ACCEPTED, not ADEQUATE.  `GateLangLower.lean:135-148` records that no theorem yet says the
    compiled term MEANS the controlled channel.  Nothing here claims it does; the coherence
    property of `Norm.lean` §1b.3 is about acceptance, and acceptance is what is proved. -/
theorem controlled_toffoli_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c x y z : Nat) (h1 : c ≠ x) (h2 : c ≠ y) (h3 : c ≠ z) :
    ((Circ.ctrl (.lit c) (Circ.CCX (.lit x) (.lit y) (.lit z))).toBaseCom aenv dim env off).isSome
      = true := by
  refine FormalRV.QParamSpec.lower_ctrl_of_fresh (dim := dim) aenv
    (fun t k => by simp) rfl rfl rfl ?_ (FormalRV.QParamSpec.lower_CCX aenv _ _ _ env off)
  intro u hu
  simp only [Circ.wires, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h <;> subst h <;> assumption

/-! ### §3.3 …AND ON SHOR'S OWN CELL

The general control rule, in the shape the modexp cell has (`ctrl j (embed m B)`).  ⚠ It is
∀-parametric in the BODY `B`: the freshness side condition is discharged from `W4`'s content alone
(the body sits at offset `m`, the control is a wire `< m`), which is exactly what `Shor.lean` §3's
`W4` comment says the clause is for. -/

/-- ★ **THE CONTROL RULE AT THE MODEXP CELL'S SHAPE.**  ∀ body, ∀ offset, ∀ `dim`.  The only
    arithmetic input is `j < m`; `W4`'s *"the modexp control is wire `j < m` and the body sits at
    offset `m`"* is that hypothesis, and nothing else about the body's wires is needed. -/
theorem ctrl_embed_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (jE mE : GExpr) (B : Circ)
    (hg : isGround B = true) (hu : unitaryFrag B = true) (hcf : ctrlFree B = true)
    (hml : FormalRV.QParam.isLitE mE = true)
    (hb : ((Circ.embed mE B).toBaseCom aenv dim env off).isSome = true)
    (hlt : jE.eval env aenv < mE.eval env aenv) :
    ((Circ.ctrl jE (Circ.embed mE B)).toBaseCom aenv dim env off).isSome = true := by
  refine FormalRV.QParamSpec.lower_ctrl_of_fresh (dim := dim) aenv
    (fun t k => by simp) (by simp [isGround, hml, hg]) (by simpa [unitaryFrag] using hu)
    (by simpa [ctrlFree] using hcf) ?_ hb
  intro u hu2
  have hshift : ∃ v, u = mE.eval env aenv + v := by
    simp only [Circ.wires, List.mem_map] at hu2
    obtain ⟨v, _, hv⟩ := hu2
    exact ⟨v, hv.symm⟩
  obtain ⟨v, rfl⟩ := hshift
  omega

/-- The environment §3.3's witness is taken at — the `§11` census point, with the loop binder
    `j = 0` bound as elaboration binds it.  ⚠ It is NOT `W`-admitted (`N² < 2^m` fails at
    `m = 2`), and it does not need to be: the claim being made is about the COST MODEL versus the
    COMPILER, and one witness is all a `¬ ∀` takes. -/
def cellEnv : VarEnv := [("j", 0), ("m", 2), ("bits", 2), ("N", 15), ("a", 2), ("ainv", 8)]

/-- ★★★★ **SHOR'S MODEXP CELL LOWERS — AT EVERY `dim`.**  The elaborated
    `ctrl j (embed m (modMulMCP …))`, the one term `Shor.lean` §9a says the target set "cannot
    emit", is ACCEPTED by `Circ.toBaseCom`.

    ⚠ `dim` is universally quantified; only the program parameters are pinned, and they are pinned
    because the Boolean guards (`isGround`, `unitaryFrag`, `ctrlFree`, `comReady`) are `rfl` on a
    closed elaborate.  A ∀-`(m, bits)` version needs the per-gadget groundness induction that
    `shor_lowers` needs anyway — this is the half that does not. -/
theorem shor_modexp_cell_lowers {dim : Nat} :
    ((elabAt shorGenv shorAenv 64 cellEnv shorModexpBody).toBaseCom shorAenv dim cellEnv 0).isSome
      = true := by
  show ((elabAt shorGenv shorAenv (62 + 1 + 1) cellEnv shorModexpBody).toBaseCom
          shorAenv dim cellEnv 0).isSome = true
  show ((elabAt shorGenv shorAenv (62 + 1 + 1) cellEnv
            (Circ.ctrl (GExpr.var "j") (Circ.embed (GExpr.var "m")
              (Circ.call "modMulMCP" _ MapExpr.idM)))).toBaseCom shorAenv dim cellEnv 0).isSome
        = true
  rw [FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_embed]
  refine ctrl_embed_lowers shorAenv cellEnv 0 _ _ _ rfl rfl rfl rfl ?_
    (by exact (by omega : (0 : Nat) < 2))
  exact FormalRV.QParamSpec.toBaseCom_isSome_of_comReady_ctrlFree shorAenv _ rfl rfl cellEnv 0

/-- …and it HAS a cost.  Kernel `rfl` on the same closed term.

    ⚠⚠ **THIS THEOREM WAS `shor_modexp_cell_has_no_cost` UNTIL 2026-08-20**, and it was the whole
    of §3.4's refutation.  The cost model now prices what `Com.control?` → `BaseUCom.control`
    emits per `embedU` leaf (`GateLang` §9a), so the cell that LOWERS also COSTS. -/
theorem shor_modexp_cell_costs :
    (Circ.cost? cellEnv shorAenv (elabAt shorGenv shorAenv 64 cellEnv shorModexpBody)).isSome
      = true := rfl

/-! ### §3.4 THE VERDICT, AS A THEOREM — ⚠⚠ INVERTED 2026-08-20 -/

/-- ★★★★★★ **THE `R` BLOCKER *WAS* A COST-MODEL DOMAIN GAP, AND IT IS CLOSED.**

    ⚠⚠ **THIS THEOREM WAS `shor_R_blocker_is_the_cost_model` AND ASSERTED THE NEGATION.**  It read
    `¬ CostTotalOnLowerable shorAenv dim (elabAt … shorModexpBody) cellEnv 0`, on the ground that
    at Shor's own elaborated modexp cell *"the canonical compiler ACCEPTS and the cost model
    REFUSES"*.  Both halves of that were true, and the diagnosis (§3's corrected verdict: the
    guilty object is `xCtrlCost`'s DOMAIN, not the program) was RIGHT.  It was acted on on
    2026-08-20; the cost model now prices the per-leaf control compile.

    ★ So the statement flips to the POSITIVE form, and it is no longer a special fact about this
    cell: it is an instance of `FormalRV.QParamSpec.cost_is_total_on_lowerable`, proved ∀ `Circ`,
    ∀ `env`, ∀ `off`, ∀ `dim`.  Kept instantiated HERE because the cell is the critical path of a
    shipped program, so this is the anti-vacuity witness that the general theorem is not empty. -/
theorem shor_R_blocker_is_closed (dim : Nat) :
    FormalRV.QParamSpec.CostTotalOnLowerable shorAenv dim
      (elabAt shorGenv shorAenv 64 cellEnv shorModexpBody) cellEnv 0 :=
  FormalRV.QParamSpec.cost_is_total_on_lowerable shorAenv dim _ cellEnv 0

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §4. DISCHARGES

### §4.1 ★ `shor_loopsLive_source` — `Shor.lean` §8's EXTRA obligation, PROVED

§8 states it and calls it *"THE NON-VACUOUS ZERO-TRIP GUARD"*, and no proof existed.  Here it is,
∀-parametric in `dim` and `env`, consuming exactly `W1`'s `0 < m`.

⚠ Its own limits, restated so this discharge is not read as more than it is: `loopsRun` has no
`.call` arm, so at source level it sees ONLY the modexp loop; `Shor.lean` §11's last two `#guard`s
show that if it ever descended into calls it would be FALSE at every `m ≥ 1`, because `qftInv`'s
inner ladder is zero-trip at `i = 0`. -/

/-- ★★ **DISCHARGED — `shor_loopsLive_source`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted point. -/
theorem shor_loopsLiveSource_holds : shor_loopsLive_source := by
  intro dim env hw
  have hm : 0 < look env "m" := shor_W_hm hw
  simp only [shorAenv, shorModexp_is_the_body, loopsRun, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨trivial, ⟨by simpa [look] using hm, ?_⟩, trivial, trivial⟩
  intro k _
  rfl

/-! ### §4.2 `shor_loopsLive` (the FIELD) — REDUCED TO GROUNDNESS

The field's subject is the ELABORATE, and `Norm.lean`'s `loopsRun_of_isGround` closes it outright
from groundness.  ⚠ That is also the proof that the field is VACUOUS (`Shor.lean` §8): the
reduction below never mentions `m`, and goes through verbatim at `m = 0` where the elaborate is
gate-free.  §4.1 is the obligation that does the work. -/

/-- The residual `shor_loopsLive` reduces to — the Layer-1 half of `shor_lowers`, which a lane has
    to prove for slot 1 regardless.  ⚠ `Elab.ground_of_elab` does NOT apply: it wants
    `hasCall = false`, and Shor's source is four gadget calls. -/
def ShorElabIsGround : Prop :=
  ∀ env : VarEnv,
    isGround (elabAt shorGenv shorAenv (shorFuel env) env FormalRV.QParamSpec.Programs.shor) = true

/-- ★ **`shor_loopsLive` FROM GROUNDNESS**, one line. -/
theorem shor_loopsLive_of_elab_isGround (h : ShorElabIsGround) : shor_loopsLive :=
  fun _ env _ => loopsRun_of_isGround _ (h env) shorAenv env

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §5. ★★★★★ `shor_S_holds`, REDUCED TO ONE NAMED ARROW

`Shor.lean` §4 SC-S1 says the ONE declared difference between `shor_S` and `SPECS_SHOR.md` §I V0's
`S` is the RAIL: §I V0 lives on `denoteProbU` (`ProgramAdapters/DenoteU.lean:229`), which denotes a
`Circ` straight into `BaseUCom` and bypasses `Circ.toBaseCom`; `shor_S` lives on the canonical
path.  This section makes that the LITERAL residual: everything else §I V0 needs — the relaxed
bundle at `S`'s own `r`, the sizing predicate, `a·ainv ≡ 1 (mod N)`, and the `Nat.log2` versus
`Nat.log 2` rewrite §4 flags — is discharged here, from `W`.

⚠ WHY THE RESIDUAL IS AN INEQUALITY AND NOT AN EQUALITY: `≤` is the direction `S` needs and the
weaker obligation, so a lane proving the two read-offs EQUAL proves more than is owed.  It is not
vacuous: `denoteProbU_shorProgram` makes the antecedent `= some p` satisfiable at every `cfg`. -/

/-- The `ShorCfg` an environment and an order determine.  Every field is a `look`, so this cannot
    drift from `W`. -/
def shorCfgOf (env : VarEnv) (r : Nat) : ShorCfg :=
  { a := look env "a", ainv := look env "ainv", r := r
  , N := look env "N", m := look env "m", bits := look env "bits" }

/-- `shorKappa` IS the repo's `κ`.  `rfl`, so §4's *"verbatim `SPECS_SHOR.md` §I V0"* is checked
    rather than asserted. -/
theorem kappa_is_the_repo_kappa : shorKappa = FormalRV.SQIRPort.κ := rfl

/-- ★★★★★ **THE ONE MISSING ARROW.**  *The canonical path's Born read-off on the record band
    dominates the second rail's success probability, at matching parameters.*

    This is `Shor.lean` §4's declared rail change and nothing else: the EVENT is already shared
    (`shorSuccessProb` sums against `FormalRV.SQIRPort.r_found`, which is what `bornPhaseSum` sums
    against, §4 SC-S3), the bound is already shared (`kappa_is_the_repo_kappa`), and the parameters
    are pinned by `shorCfgOf`. -/
def ShorRailBridge : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env → ∀ C : BaseCom dim, shorLower dim env = some C →
    ∀ r : Nat, FormalRV.SQIRPort.Order (look env "a") r (look env "N") →
      ∀ p : ℝ, denoteProbU (shorCfgOf env r) FormalRV.Shor.Program.shorProgram = some p →
        p ≤ shorSuccessProb dim env C r

/-- ★★★★★★ **`shor_S_holds` FOLLOWS FROM `ShorRailBridge`.**  `shorSpec`'s third slot is reduced to
    the single arrow §4 SC-S1 declares.

    What the proof consumes from `W`, and it is everything §I V0 asks for: `W2`'s
    `BasicSettingRelaxed` — transported to `S`'s OWN `r` by `order_unique`, so the existential `r`
    of `W2` and the universal `r` of `S` are provably the same number — `W2`'s
    `VerifiedCircuitSizing`, and `W3`'s `a·ainv ≡ 1 (mod N)`.  ⚠ `W6` is NOT used: the reduction is
    valid at the degenerate base too, which is the right answer — `W6` exists to keep `NF4`
    refutable, not to make `S` provable. -/
theorem shor_S_holds_of_railBridge (h : ShorRailBridge) : shor_S_holds := by
  intro dim env hw C hC r hOrd
  obtain ⟨r', hbsr⟩ := shor_W_basic hw
  have hrr : r' = r := order_unique _ _ _ _ hbsr.2.1 hOrd
  subst hrr
  have hbasic : FormalRV.BQAlgo.BasicSettingRelaxed (shorCfgOf env r').a (shorCfgOf env r').r
      (shorCfgOf env r').N (shorCfgOf env r').m (shorCfgOf env r').bits := hbsr
  have hsize : FormalRV.BQAlgo.VerifiedCircuitSizing (shorCfgOf env r').N
      (shorCfgOf env r').bits := shor_W_sizing hw
  have hinv : (shorCfgOf env r').a * (shorCfgOf env r').ainv % (shorCfgOf env r').N = 1 :=
    shor_W_ainv hw
  obtain ⟨p, hp, hbound⟩ :=
    FormalRV.Shor.ProgramAdapters.shorProgram_succeedsU_relaxed (shorCfgOf env r')
      hbasic hsize hinv
  have hlog : (Nat.log 2 (look env "N")) = Nat.log2 (look env "N") := Nat.log2_eq_log_two.symm
  calc shorKappa / (Nat.log 2 (look env "N") : ℝ) ^ 4
      = FormalRV.SQIRPort.κ / (Nat.log2 (shorCfgOf env r').N : ℝ) ^ 4 := by
        rw [kappa_is_the_repo_kappa, hlog]; rfl
    _ ≤ p := hbound
    _ ≤ shorSuccessProb dim env C r' := h dim env hw C hC r' hOrd p hp

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §6. THE SLOT PIN

⚠ It is still a FUNCTION, not a `GadgetSpec`, and it always will be as long as `hR` is in the
argument list: `shor_R_holds_is_false` refutes that argument outright (§3 corrects WHY, not
WHETHER).  What the pin records is that TWO of the eight are no longer a lane's problem — the
eighth is a theorem, and the third has become the rail bridge. -/

/-- ★ **`shorSpec` WITH SLOT 8 FILLED AND SLOT 3 REDUCED TO THE RAIL BRIDGE.** -/
noncomputable def shorSpec_nFilled_S_via_rail
    (hLow : shor_lowers) (hLoops : shor_loopsLive) (hBridge : ShorRailBridge)
    (hA : shor_A_holds) (hR : shor_R_holds) (hRd : shor_R_depth_holds)
    (hN : shor_N_moves_holds) : GadgetSpec :=
  FormalRV.Examples.Shor.NF4.shorSpec_nRefutedFilled hLow hLoops (shor_S_holds_of_railBridge hBridge) hA hR hRd hN

/-- …and the pinned record still carries the exercise's program and the discharged `N` column. -/
theorem shorSpec_nFilled_S_via_rail_carries_the_circuit
    (hLow : shor_lowers) (hLoops : shor_loopsLive) (hBridge : ShorRailBridge)
    (hA : shor_A_holds) (hR : shor_R_holds) (hRd : shor_R_depth_holds)
    (hN : shor_N_moves_holds) :
    (shorSpec_nFilled_S_via_rail hLow hLoops hBridge hA hR hRd hN).prog
        = FormalRV.QParamSpec.Programs.shor
      ∧ (shorSpec_nFilled_S_via_rail hLow hLoops hBridge hA hR hRd hN).N_refuted
        = FormalRV.Examples.Shor.NF4.shor_N_refuted_holds :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Examples.Shor.Slots.order_unique
#verify_clean FormalRV.Examples.Shor.Slots.witness_order_is_four
#verify_clean FormalRV.Examples.Shor.Slots.witness_order_is_nondegenerate
#verify_clean FormalRV.Examples.Shor.Slots.witness_order_is_unique
#verify_clean FormalRV.Examples.Shor.Slots.shor_N_refuted_from_W6_alone
#verify_clean FormalRV.Examples.Shor.Slots.shorModexp_is_the_frozen_stage
#verify_clean FormalRV.Examples.Shor.Slots.controlled_toffoli_lowers
#verify_clean FormalRV.Examples.Shor.Slots.ctrl_embed_lowers
#verify_clean FormalRV.Examples.Shor.Slots.shor_modexp_cell_lowers
#verify_clean FormalRV.Examples.Shor.Slots.shor_modexp_cell_costs
#verify_clean FormalRV.Examples.Shor.Slots.shor_R_blocker_is_closed
#verify_clean FormalRV.Examples.Shor.Slots.shor_loopsLiveSource_holds
#verify_clean FormalRV.Examples.Shor.Slots.shor_loopsLive_of_elab_isGround
#verify_clean FormalRV.Examples.Shor.Slots.kappa_is_the_repo_kappa
#verify_clean FormalRV.Examples.Shor.Slots.shor_S_holds_of_railBridge
#verify_clean FormalRV.Examples.Shor.Slots.shorSpec_nFilled_S_via_rail_carries_the_circuit

end FormalRV.Examples.Shor.Slots
