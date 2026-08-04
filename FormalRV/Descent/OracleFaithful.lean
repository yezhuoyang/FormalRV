/-
  FormalRV.Descent.OracleFaithful
  ───────────────────────────────
  **CLOSING `ShorCapstone` §D.6 — the stage-2 pipeline is FAITHFUL, not merely structural.**

  `ShorCapstone` produces `shorOracleGate` from the frozen program's stage-2 loop by four passes,
  and proves the pipeline's STRUCTURAL guarantees (`noCall`, `embedFree`, `ctrlFree`).  Its own
  honest-scope §D.6 records what was missing: that the emitted `Gate` has the same ACTION as the
  frozen loop.  Without it the capstone reads "the PPM program realizes the QPE closed form of the
  `Gate` the compiler produced", which is weaker than it looks.

  The semantic theorem already existed — `CtrlElim.elimCtrl_applyNat` — gated on a side condition
  `CtrlElim.ElimOK` that nobody had discharged for the frozen program.  This module discharges it.

  ## Why it is discharge-able here and not in general

  `ElimOK` at a `forRange` node quantifies over the loop's iterations.  At the frozen program's own
  parameters (`E2 : m = 2`) that range is `k ∈ {0,1}` — FINITE and CONCRETE — so each of the ten
  `ctrl`-node conjuncts becomes a closed computation.  Nine are `decide`; the tenth (`GIndep`) is a
  Prop and needs the "not captured" constructor, which `CtrlElim` lacks (it ships only weakenings).
  §1 supplies it.

  MEASURED FIRST (`#eval`, before any proof): `Circ.loopVars B = ["r","w","b","k",…]` — the gadget
  library's own binders, and **`"j"` is not among them**, which is exactly why the control wire is
  not captured by the loop it sits under.
-/
import FormalRV.Descent.ShorCapstone
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 400000

namespace FormalRV.Descent.OracleFaithful

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gadgets (shorGadgets)
open FormalRV.Descent.CtrlElim
open GExpr

/-! ## §1. The missing `GIndep` constructor. -/

/-- **A variable not among the binders is not captured by them.**  `CtrlElim` ships `GIndep_nil`,
`GIndep_lit` and four weakenings, but no way to BUILD a `GIndep` for a variable — which is the one
the frozen program needs, since its control wire is the loop binder `"j"` and the gadget library's
binders are `"r"`, `"w"`, `"b"`, `"k"`, `"s"`. -/
theorem GIndep_var_of_not_mem (v : String) (vs : List String) (h : v ∉ vs) :
    GIndep (GExpr.var v) vs := by
  intro w hw k env
  have hne : ¬ (w = v) := fun he => h (he ▸ hw)
  simp [GExpr.eval, hne]

/-- `GIndep` is closed under `add` — needed because `pushEmbed` rewrites the control index to
`0 + j`, not `j`. -/
theorem GIndep_add {a b : GExpr} {vs : List String}
    (ha : GIndep a vs) (hb : GIndep b vs) : GIndep (a.add b) vs := by
  intro w hw k env
  show a.eval _ + b.eval _ = a.eval env + b.eval env
  rw [ha w hw k env, hb w hw k env]

/-- The shape the frozen program actually presents after `pushEmbed`: `0 + j`. -/
theorem notCaptured (vs : List String) (h : "j" ∉ vs) :
    GIndep ((GExpr.lit 0).add (GExpr.var "j")) vs :=
  GIndep_add (GIndep_lit 0 vs) (GIndep_var_of_not_mem "j" vs h)

/-! ## §2. The frozen program's stage-2 circuit, after the two structural passes. -/

/-- The pushed, call-free stage-2 loop — exactly what `CtrlElim.Circ.elimCtrl` consumes inside
`ShorCapstone.shorOracleNorm`. -/
def pushedOracle : Circ :=
  Circ.pushEmbed (lit 0) (Circ.expand shorGadgets 22 ShorCapstone.shorOracleCirc)

/-- Its loop body (a `ctrl` node). -/
def oracleBody : Circ :=
  match pushedOracle with | .forRange _ _ _ b => b | _ => .skip

/-- The controlled sub-circuit. -/
def oracleInner : Circ :=
  match oracleBody with | .ctrl _ b => b | _ => .skip

/-- The environment at loop iteration `k`. -/
def Ek (k : Nat) : VarEnv := ("j", k) :: ShorCapstone.E2

/-! ### Measured before proving — the ten conjuncts, at both iterations. -/

#guard oracleInner.ctrlFree = true
#guard oracleInner.basisDefined = true
#guard oracleInner.classicalFree = true
#guard ¬ ("j" ∈ Circ.loopVars oracleInner)
#guard FormalRV.Resource.width (Circ.toGate (Ek 0) oracleInner) = 13
#guard FormalRV.Resource.width (Circ.toGate (Ek 1) oracleInner) = 13
#guard avoids 0 (Circ.toGate (Ek 0) oracleInner) = true
#guard avoids 1 (Circ.toGate (Ek 1) oracleInner) = true
#guard FormalRV.PauliRotation.opsOK (Circ.toGate (Ek 0) oracleInner) = true
#guard FormalRV.PauliRotation.opsOK (Circ.toGate (Ek 1) oracleInner) = true
#guard FormalRV.Resource.width (Circ.toGate (Ek 0) oracleBody) = 13
#guard FormalRV.Resource.width (Circ.toGate (Ek 1) oracleBody) = 13

/-! ## §3. `ElimOK`, discharged at the frozen program's own parameters. -/

/-- **★★ THE SIDE CONDITION, DISCHARGED.**  Every one of `ElimOK`'s conjuncts holds for the frozen
program's stage-2 loop at `E2`.  This is what `ShorCapstone` §D.6 said was missing. -/
theorem elimOK_at_E2 :
    ElimOK (fun _ => GExpr.lit 13) 13 ShorCapstone.E2 pushedOracle := by
  intro k hk
  have hk2 : k < 2 := by simpa [ShorCapstone.E2, GExpr.eval] using hk
  interval_cases k
  · exact ⟨by decide,
      by decide, by decide, by decide,
      notCaptured _ (by decide), GIndep_lit 13 _,
      by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide,
      by decide, by decide, by decide,
      notCaptured _ (by decide), GIndep_lit 13 _,
      by decide, by decide, by decide, by decide, by decide⟩

/-! ## §4. FAITHFULNESS. -/

/-- **★★★ THE STAGE-2 PIPELINE IS FAITHFUL.**  On any state whose scratch wires start clean, the
control-eliminated circuit acts exactly as the frozen program's own stage-2 loop.

Together with `ShorCapstone`'s structural theorems and
`ProgramAdapters.CircGateBridge.applyNat_eq_toGate`, this is what upgrades the capstone from
"…of the `Gate` the compiler produced" to "…of the frozen program's stage-2 loop". -/
theorem oracle_elimSound :
    ElimSound 13 ShorCapstone.E2 pushedOracle (ShorCapstone.shorOracleNorm 13) := by
  have hsome : Circ.elimCtrl (fun _ => GExpr.lit 13) 0 pushedOracle
      = some (ShorCapstone.shorOracleNorm 13) := by decide
  exact elimCtrl_applyNat (fun _ => GExpr.lit 13) 13 pushedOracle _ hsome
    ShorCapstone.E2 elimOK_at_E2

#verify_clean FormalRV.Descent.OracleFaithful.GIndep_var_of_not_mem
#verify_clean FormalRV.Descent.OracleFaithful.GIndep_add
#verify_clean FormalRV.Descent.OracleFaithful.notCaptured
#verify_clean FormalRV.Descent.OracleFaithful.elimOK_at_E2
#verify_clean FormalRV.Descent.OracleFaithful.oracle_elimSound

end FormalRV.Descent.OracleFaithful
