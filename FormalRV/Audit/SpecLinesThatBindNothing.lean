/-
  FormalRV.Audit.SpecLinesThatBindNothing —
  ★★★★★★★★ **THE `.prog` LINES THAT ADD NO OBLIGATION — AS COMPILED THEOREMS, NOT AS AN AUDIT.**

  THE RULE THIS FILE SERVES.  Nothing may be proved that is not read from the `.prog`; and equally,
  nothing may be WRITTEN in the `.prog` that is not proved.  A line a reviewer checks against the
  paper, and which binds nothing, is the same defect as a hidden Lean obligation — it just points
  the other way.

  ⚠⚠ `specCostOK` PRICES FIVE `ResKey`s AND ENDS `| _ => True`.  Measured over the shipped
  artifacts, that leaves 321 written lines that no obligation reads:

        depth 78 · ops 122 · qubits 74 · toffdepth 25 · width 22

  ★ WHY THIS FILE EXISTS RATHER THAN A NOTE.  A grep finds that today and has to be re-run forever.
  A THEOREM cannot rot: each one below says "adding this line to a parsed block changes NOTHING",
  and it is provable EXACTLY WHILE the hole is open.  The day someone prices `depth`, its theorem
  becomes FALSE and this file stops compiling — which is the signal that the hole closed, delivered
  by the build instead of by another audit.

  ⚠ THESE ARE NOT CONTROLS TO BE KEPT.  Each is a TRIPWIRE whose deletion is the deliverable.

  ★ NOTE THE SHAPE: every statement below takes a PARSED block `b` and adds a line to it.  Nothing
  here builds a `SpecBlock` by hand — a proof about a spec that does not come from a file has no
  standing in this repo.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamMeaning

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SpecLinesThatBindNothing

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (Cost)

/-- ★★ **THE GENERAL SHAPE.**  A resource key whose `specCostOK` arm is the catch-all contributes
nothing: prepending it to a parsed block's `resource` leaves the obligation unchanged. -/
theorem cost_obligation_unchanged_by (k : ResKey)
    (hk : ∀ (cost : Cost) (x : ℤ),
      (match k with
        | .toffoli  => (cost.toff  : ℤ) = x
        | .t        => (cost.t     : ℤ) = x
        | .clifford => (cost.cliff : ℤ) = x
        | .rot      => (cost.rot   : ℤ) = x
        | .meas     => (cost.meas  : ℤ) = x
        | _         => True))
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (k, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost := by
  constructor
  · intro h key val hmem
    exact h key val (List.mem_cons_of_mem _ hmem)
  · intro h key val hmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ heq
      exact hk cost (toI (SExpr.evalF de fuel c val))
    · exact h key val hmem'

/-- ⚠⚠ **`depth:` BINDS NOTHING.**  78 lines in the shipped artifacts.  `specLayeringOK` prices it,
but `specSat` does not conjoin `specLayeringOK` — and cannot where it currently lives, because
`circDepth` is not upstream of `QParamMeaning`. -/
theorem depth_line_binds_nothing (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.depth, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  cost_obligation_unchanged_by ResKey.depth (fun _ _ => trivial) b de fuel c cost v

/-- ⚠⚠ **`ops:` BINDS NOTHING.**  122 lines — the most-written unenforced key in the corpus. -/
theorem ops_line_binds_nothing (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.ops, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  cost_obligation_unchanged_by ResKey.ops (fun _ _ => trivial) b de fuel c cost v

/-- ⚠⚠ **`qubits:` BINDS NOTHING.**  74 lines.  No checker exists for it anywhere. -/
theorem qubits_line_binds_nothing (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.qubits, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  cost_obligation_unchanged_by ResKey.qubits (fun _ _ => trivial) b de fuel c cost v

/-- ⚠⚠ **`toffdepth:` BINDS NOTHING.**  25 lines.  `specLayeringOK` prices it; `specSat` does not. -/
theorem toffdepth_line_binds_nothing (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.toffdepth, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  cost_obligation_unchanged_by ResKey.toffdepth (fun _ _ => trivial) b de fuel c cost v

/-- ⚠⚠ **`width:` BINDS NOTHING.**  22 lines.  No checker exists for it anywhere. -/
theorem width_line_binds_nothing (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.width, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  cost_obligation_unchanged_by ResKey.width (fun _ _ => trivial) b de fuel c cost v

/-! ## §2 THE CONTRAST — A PRICED KEY DOES BIND

★ Without this, the five theorems above could be read as "`specCostOK` ignores everything".  It
does not: a `toffoli:` line constrains the cost, and here is the point at which it bites. -/

/-- ★★ **A PRICED KEY IS NOT IGNORED.**  A block whose `resource` demands `toffoli = 1` is NOT
satisfied by a cost of `0` — so the five theorems above are about those five keys specifically,
not about a checker that never checks anything. -/
theorem toffoli_line_does_bind (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hzero : SExpr.evalF de fuel c (SExpr.lit 1) = ((1 : Nat) : ℂ)) :
    ¬ specCostOK { b with resource := (ResKey.toffoli, SExpr.lit 1) :: b.resource }
        de fuel c { toff := 0, t := 0, cliff := 0, rot := 0, meas := 0 } := by
  intro h
  have := h ResKey.toffoli (SExpr.lit 1) (List.mem_cons_self ..)
  simp only [hzero, toI] at this
  norm_num at this

end FormalRV.Audit.SpecLinesThatBindNothing
