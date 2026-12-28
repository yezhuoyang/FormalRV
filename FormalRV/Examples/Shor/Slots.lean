import FormalRV.Examples.Shor.NF4
import FormalRV.Shor.ProgramAdapters.VanillaRelaxed

/-!
# Shor spec slots: vacuity audit, controlled-Toffoli lowering, and the `S` reduction

This module works through the obligations of the vanilla Shor record `shorSpec`. It checks `shor_W`
beyond inhabitation: the witness has the non-degenerate order `4` (`witness_order_is_four`,
`order_unique`), and the discharged `N` column follows from the non-degenerate-base clause alone
(`NF4.shor_N_refuted_of_W_excluding_the_degenerate_base`). It proves that the modexp body is the
frozen `shorProgram` stage (`shorModexp_is_the_frozen_stage`), that a Toffoli under one control
lowers on the canonical path (`controlled_toffoli_lowers`) and so does Shor's own modexp cell
(`shor_modexp_cell_lowers`), which also costs (`shor_modexp_cell_costs`,
`shor_R_blocker_is_closed`). It discharges the source-side loop guard `shor_loopsLiveSource_holds`,
reduces `shor_loopsLive` to groundness of the elaborate (`ShorElabIsGround`) and `shor_S_holds` to
the single bridge `ShorRailBridge` (`shor_S_holds_of_railBridge`), and assembles
`shorSpec_nFilled_S_via_rail`.

## Controlled gates on the canonical path

The `{X, CX, CCX}` `Gate` set is not the target of the canonical path: the `.ctrl` arm of
`Circ.toBaseCom` compiles through `Com.control?`, which controls the compiled body per `embedU` leaf
over `{R, CNOT}`, a set closed under one control. `Circ.costN?`, `Circ.costSymN` and
`Layering.opSupports` price the same decomposition (`app1` to `controlled_R`, 4 rotations and 2
CNOTs; `app2` to the CCX tree), so a controlled Toffoli costs 6 Toffolis and 9 controlled rotations
with no ancilla.

## Scope

That a term compiled by `Com.control?` is the controlled channel is `c_eval_control?_eq`
(`FormalRV/QPE/ControlCompileChannel.lean`), which this module does not use. The results here claim
only that the compiler accepts the cell and that the cost model prices the term it emits. The
discharged `N` column follows from a `W` clause and `shor_S_cskip_iff` alone, so it carries no
information about the program; `N_moves` does, and `R.lean` derives it from `S`.
-/

open FormalRV.Examples.Shor.Spec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Shor.Slots

open FormalRV.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt isGround unitaryFrag)
open FormalRV.Shor.ProgramAdapters.Denote (ShorCfg)
open FormalRV.Shor.ProgramAdapters.DenoteU (denoteProbU)

/-!
## §2. Vacuity checks

### §2.1 The witness has a non-trivial order

`shor_W_inhabited` says `W` is inhabited. `shor_S` also quantifies over the orders `r` of `a`, and
it would be vacuous at a point without one. The theorems below give the order at the witness. -/

/-- Two orders of the same base are equal — from the minimality clause, both ways. -/
theorem order_unique (a r r' N : Nat) (h : FormalRV.SQIRPort.Order a r N)
    (h' : FormalRV.SQIRPort.Order a r' N) : r = r' := by
  obtain ⟨hr, he, hm⟩ := h
  obtain ⟨hr', he', hm'⟩ := h'
  by_contra hne
  rcases Nat.lt_or_ge r r' with hlt | hge
  · exact hm' r hr hlt he
  · exact hm r' hr' (by omega) he'

/-- **The `W`-admitted witness has order four.**  `Order 2 4 15`, stated with the `look`s of the
witness, so `4` is the number `shor_S` quantifies over there. -/
theorem witness_order_is_four :
    FormalRV.SQIRPort.Order (look shorWitnessEnv "a") 4 (look shorWitnessEnv "N") := by
  have ha : look shorWitnessEnv "a" = 2 := rfl
  have hN : look shorWitnessEnv "N" = 15 := rfl
  rw [ha, hN]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro s hs hs4
  interval_cases s <;> norm_num

/-- **`shor_S`'s inner quantifier is not empty at the witness, and the order is not the degenerate
`1`** that `W6` excludes. -/
theorem witness_order_is_nondegenerate :
    ∃ r : Nat, FormalRV.SQIRPort.Order (look shorWitnessEnv "a") r (look shorWitnessEnv "N")
      ∧ r ≠ 1 :=
  ⟨4, witness_order_is_four, by norm_num⟩

/-- …and it is the only order there, so `shor_S`'s `∀ r` is a claim about exactly one number. -/
theorem witness_order_is_unique (r : Nat)
    (h : FormalRV.SQIRPort.Order (look shorWitnessEnv "a") r (look shorWitnessEnv "N")) : r = 4 :=
  order_unique _ _ _ _ h witness_order_is_four

/-! ### §2.3 What `shor_N_refuted` says

Its proof goes through `NF4`, whose subject is `Com.cskip`, and uses `W6` and
`FormalRV.Examples.Shor.NF4.shor_S_cskip_iff`. Neither mentions `FormalRV.QParamSpec.Programs.shor`.
So the field checks that `shor_S` excludes the identity channel; it says nothing about what this
program does. `shor_N_moves` is the field about the program. -/

/-! ### §2.4 `S` and `A` are conditional on the lowering

`shor_S_holds` and `shor_A_holds` are both guarded by `shorLower dim env = some C`.  A lowering
that refuses discharges both for free.  `shor_lowers` is the obligation that forbids it.

`Norm.lean`'s `comReady_does_not_imply_lowering` shows the `.ctrl` arm refuses some circuits that
pass every syntactic guard, and Shor's program has a quantum control.
`FormalRV.Examples.Shor.Structure.shor_lowers_holds` proves the lowering exists at every
`W`-admitted point, ∀ `dim`, and does at least one operation, so neither `S` nor `A` can be
satisfied by refusal.  The modexp cell's control is refused at `j ≥ m`, which is why
`Structure.lean` needs a bounded unrolling rule (`lower_unrollAsc_lt`) where `Norm.lean`'s ∀-`k`
`lower_unrollAsc` is false of this program. -/

/-!
## §3. The modexp cell: it lowers and it costs

### §3.1 The cell is the frozen program's own -/

/-- **`shorModexpBody` is the modexp stage of `FormalRV.Shor.Program.shorProgram`.**  `rfl`.

    `FormalRV/Examples/Shor/GadgetSpec.lean`'s `shorModexp_is_the_body` pins it to
    `FormalRV.QParamSpec.Programs.shor`; this pins the same term to the frozen program
    (`ShorFull.lean`) that `SPECS_SHOR.md` §I specifies. -/
theorem shorModexp_is_the_frozen_stage :
    FormalRV.Shor.Program.shorProgram
      = (Circ.prim "npar_H" [GExpr.var "m"]
        ⨾ Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") shorModexpBody
        ⨾ Circ.prim "QFTinv" [GExpr.var "m"]
        ⨾ Circ.prim "measure_phase" [GExpr.var "m"]) := rfl

/-! ### §3.2 The mechanism, ∀-parametrically: a controlled Toffoli lowers -/

/-- **A controlled Toffoli is accepted by the canonical compiler** — ∀ `dim`, ∀ `aenv`, ∀ `env`,
    ∀ offset, ∀ four wires, the only side condition being that the control is none of the other
    three (which is `Com.control?`'s own per-leaf test, and here it is a check on the source).

    `Gate` cannot express a three-controlled `X`, but `Circ.toBaseCom`'s `.ctrl` arm does not go
    through `Gate` (`GateLangLower.lean`): it lowers the body and then applies `Com.control?` per
    `embedU` leaf, over `{R, CNOT}`, which is closed under one control.

    The statement is about acceptance only. The channel of the compiled term is `c_eval_control?_eq`
    in `FormalRV/QPE/ControlCompileChannel.lean`. -/
theorem controlled_toffoli_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c x y z : Nat) (h1 : c ≠ x) (h2 : c ≠ y) (h3 : c ≠ z) :
    ((Circ.ctrl (.lit c) (Circ.CCX (.lit x) (.lit y) (.lit z))).toBaseCom aenv dim env off).isSome
      = true := by
  refine FormalRV.QParamSpec.lower_ctrl_of_fresh (dim := dim) aenv
    (fun t k => by simp) rfl rfl rfl ?_ (FormalRV.QParamSpec.lower_CCX aenv _ _ _ env off)
  intro u hu
  simp only [Circ.wires, nexpr_eval, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h <;> subst h <;> assumption

/-! ### §3.3 …and on shor's own cell

The general control rule, in the shape the modexp cell has (`ctrl j (embed m B)`).  It is
∀-parametric in the body `B`: the freshness side condition is discharged from `W4`'s content alone
(the body sits at offset `m`, the control is a wire `< m`), which is exactly what
`FormalRV/Examples/Shor/GadgetSpec.lean` §3's `W4` comment says the clause is for. -/

/-- **The control rule at the modexp cell's shape.**  ∀ body, ∀ offset, ∀ `dim`.  The only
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
    `j = 0` bound as elaboration binds it.  It is not `W`-admitted (`N² < 2^m` fails at
    `m = 2`), and it does not need to be: the claim being made is about the cost model versus the
    compiler, and one witness is all a `¬ ∀` takes. -/
def cellEnv : VarEnv := [("j", 0), ("m", 2), ("bits", 2), ("N", 15), ("a", 2), ("ainv", 8)]

/-- **Shor's modexp cell lowers — at every `dim`.**  The elaborated
    `ctrl j (embed m (modMulMCP …))`, is accepted by `Circ.toBaseCom`.

    `dim` is universally quantified; only the program parameters are pinned, and they are pinned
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

/-- …and it has a cost.  Kernel `rfl` on the same closed term: the cost model prices what
    `Com.control?` → `BaseUCom.control` emits per `embedU` leaf (`GateLang` §9a), so the cell that
    lowers also costs. -/
theorem shor_modexp_cell_costs :
    (Circ.cost? cellEnv shorAenv (elabAt shorGenv shorAenv 64 cellEnv shorModexpBody)).isSome
      = true := rfl

/-! ### §3.4 The cost model is total on the cell -/

/-- **Every lowering of Shor's modexp cell has a cost.**  An instance of
    `FormalRV.QParamSpec.cost_is_total_on_lowerable`, proved ∀ `Circ`, ∀ `env`, ∀ `off`, ∀ `dim`,
    instantiated at the modexp cell. -/
theorem shor_R_blocker_is_closed (dim : Nat) :
    FormalRV.QParamSpec.CostTotalOnLowerable shorAenv dim
      (elabAt shorGenv shorAenv 64 cellEnv shorModexpBody) cellEnv 0 :=
  FormalRV.QParamSpec.cost_is_total_on_lowerable shorAenv dim _ cellEnv 0

/-!
## §4. The loop guards

### §4.1 `shor_loopsLive_source`

The extra obligation of `FormalRV/Examples/Shor/GadgetSpec.lean` §8, proved for every `dim` and
`env` from `W1`'s `0 < m`. It is limited: `loopsRun` has no `.call` arm, so at source level it sees
only the modexp loop; the last two `#guard`s of `FormalRV/Examples/Shor/GadgetSpec.lean` §11
show that if it ever descended into calls it would be false at every `m ≥ 1`, because `qftInv`'s
inner ladder is zero-trip at `i = 0`. -/

/-- **`shor_loopsLive_source` holds**: ∀ `dim`, ∀ `env`, at every `W`-admitted point. -/
theorem shor_loopsLiveSource_holds : shor_loopsLive_source := by
  intro dim env hw
  have hm : 0 < look env "m" := shor_W_hm hw
  simp only [shorAenv, shorModexp_is_the_body, loopsRun, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨trivial, ⟨by simpa [look] using! hm, ?_⟩, trivial, trivial⟩
  intro k _
  rfl

/-! ### §4.2 `shor_loopsLive` (the field) — reduced to groundness

The field's subject is the elaborate, and `Norm.lean`'s `loopsRun_of_isGround` closes it outright
from groundness.  That is also the proof that the field is vacuous
(`FormalRV/Examples/Shor/GadgetSpec.lean` §8): the reduction below never mentions `m`, and goes
through verbatim at `m = 0` where the elaborate is gate-free.  §4.1 is the obligation with
content. -/

/-- The proposition `shor_loopsLive` reduces to: the elaborated program is ground.
    `FormalRV.Examples.Shor.Structure.shorElabIsGround_holds` proves it.
    `FormalRV.QParam.ground_of_elab` does not apply: it wants `hasCall = false`, and Shor's source
    is four gadget calls. -/
def ShorElabIsGround : Prop :=
  ∀ env : VarEnv,
    isGround (elabAt shorGenv shorAenv (shorFuel env) env FormalRV.QParamSpec.Programs.shor) = true

/-- **`shor_loopsLive` from groundness**, one line. -/
theorem shor_loopsLive_of_elab_isGround (h : ShorElabIsGround) : shor_loopsLive :=
  fun _ env _ => loopsRun_of_isGround _ (h env) shorAenv env

/-!
## §5. `shor_S_holds`, reduced to `ShorRailBridge`

`shor_S` and `SPECS_SHOR.md` §I V0's `S` differ in the circuit semantics
(`FormalRV/Examples/Shor/GadgetSpec.lean` §4): §I V0 is stated on `denoteProbU`
(`FormalRV/Shor/ProgramAdapters/DenoteU.lean`), which denotes a `Circ` straight into `BaseUCom` and
bypasses `Circ.toBaseCom`; `shor_S` is stated on the lowered `BaseCom`. `ShorRailBridge` is that
difference as a proposition. Everything else §I V0 needs — the relaxed bundle at `S`'s own `r`, the
sizing predicate, `a·ainv ≡ 1 (mod N)`, and the `Nat.log2` versus `Nat.log 2` rewrite — is proved
here from `W`.

The bridge is an inequality because `≤` is the direction `S` needs. Its antecedent `= some p` is
satisfiable at every `cfg` (`denoteProbU_shorProgram`). -/

/-- The `ShorCfg` an environment and an order determine.  Every field is a `look`, so this cannot
    drift from `W`. -/
def shorCfgOf (env : VarEnv) (r : Nat) : ShorCfg :=
  { a := look env "a", ainv := look env "ainv", r := r
  , N := look env "N", m := look env "m", bits := look env "bits" }

/-- `shorKappa` is `FormalRV.SQIRPort.κ`, by `rfl`. -/
theorem kappa_is_the_repo_kappa : shorKappa = FormalRV.SQIRPort.κ := rfl

/-- **The missing step**, a proposition that is not proved: at matching parameters,
`shorSuccessProb` of the lowered program is at least the success probability `denoteProbU` of
`shorProgram`.

Both sides use the event `FormalRV.SQIRPort.r_found` and the bound `κ` (`kappa_is_the_repo_kappa`),
and `shorCfgOf` fixes the parameters. -/
def ShorRailBridge : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env → ∀ C : BaseCom dim, shorLower dim env = some C →
    ∀ r : Nat, FormalRV.SQIRPort.Order (look env "a") r (look env "N") →
      ∀ p : ℝ, denoteProbU (shorCfgOf env r) FormalRV.Shor.Program.shorProgram = some p →
        p ≤ shorSuccessProb dim env C r

/-- **`shor_S_holds` follows from `ShorRailBridge`.** The proof uses from `W` what §I V0 asks for:
    `W2`'s `BasicSettingRelaxed` — transported to `S`'s own `r` by `order_unique`, so the
    existential `r` of `W2` and the universal `r` of `S` are provably the same number — `W2`'s
    `VerifiedCircuitSizing`, and `W3`'s `a·ainv ≡ 1 (mod N)`.  `W6` is not used, so the reduction
    holds at the degenerate base too. -/
theorem shor_S_holds_of_railBridge (h : ShorRailBridge) : shor_S_holds := by
  intro dim env hw C hC r hOrd
  obtain ⟨r', hbsr⟩ := shor_W_basic hw
  have hrr : r' = r := order_unique _ _ _ _ hbsr.2.1 hOrd
  subst hrr
  have hbasic : FormalRV.Arithmetic.BasicSettingRelaxed (shorCfgOf env r').a (shorCfgOf env r').r
      (shorCfgOf env r').N (shorCfgOf env r').m (shorCfgOf env r').bits := hbsr
  have hsize : FormalRV.Arithmetic.VerifiedCircuitSizing (shorCfgOf env r').N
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

/-!
## §6. The partially filled record

It is a function and not a `GadgetSpec`: `shor_R_holds` is open (`NF4.lean` §H). Of the eight
arguments of `shorSpec`, the eighth is supplied by a theorem and the third is replaced by
`ShorRailBridge`. -/

/-- **`shorSpec` with slot 8 filled and slot 3 reduced to the rail bridge.** -/
noncomputable def shorSpec_nFilled_S_via_rail
    (hLow : shor_lowers) (hLoops : shor_loopsLive) (hBridge : ShorRailBridge)
    (hA : shor_A_holds) (hR : shor_R_holds) (hRd : shor_R_depth_holds)
    (hN : shor_N_moves_holds) : GadgetSpec :=
  FormalRV.Examples.Shor.NF4.shorSpec_nRefutedFilled hLow hLoops
    (shor_S_holds_of_railBridge hBridge) hA hR hRd hN

/-- The record carries the program `FormalRV.QParamSpec.Programs.shor` and the proof of
`shor_N_refuted`. -/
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
