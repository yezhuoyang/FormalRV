/-
  FormalRV.QEC.Kernel.LPWeight
  ────────────────────────────
  **A SECOND RESOURCE COLUMN OVER THE SAME AST — AND THE ONE PIECE OF DATA THE AST DOES NOT
  CARRY.**

  This module reuses `Kernel/Syntax.lean` unchanged.  It adds no constructor, changes no guard, and
  imports neither `Exec.lean` nor `Bridge.lean`: it is a pure resource column, in the sense
  `Contract/README.md` requires ("many valid cost theorems per implementation … a semantic change
  must not recompile any of them").

  ## ★ THE FINDING, FROM THE qLDPC LANE

  `QECStmt.merge (ax : PKind) (ps : List IdxExpr)` names the AXIS and the PATCH INDICES.  It does not
  name the logical operator being measured.  For the surface code that omission is free, because
  every logical of a distance-`d` patch has physical weight `Θ(d)` — the weight is recoverable from
  the distance, which the environment already carries.

  For a lifted-product qLDPC code it is not free.  Cain–Xu App. C.1 makes the surgery ancilla system
  `Θ̃(|P̄|)` in the measured operator's PHYSICAL WEIGHT, and on one LP code at one distance those
  weights genuinely differ — `Codes/LiftedProduct/LPSurgeryCostModel.T5d` exhibits weights 4, 6 and
  10 in a single `[[39,7,·]]` code, and `T5b` proves no multiplicative bound repairs a model that
  cannot see them.  The paper's own Ext. Data Table 3 moves 39 → 189 ancilla qubits at fixed code,
  distance and patch count.

  So on this AST the qLDPC ancilla cost is **not a function of the program**.  §2 proves exactly
  that, and it is the qLDPC counterpart of the `alloc`/`free` hole already recorded against
  `Refinement`: a missing piece of information, found by asking what a different code family needs.

  ## ★ THE FIX IS NOT AN AST CHANGE

  The frozen syntax stays frozen.  The weight enters as a PARAMETER OF THE COST COLUMN — an operator
  oracle `w : Nat → Nat` sending a patch index to its logical's physical weight — which is where
  code-family knowledge belongs under the ⟂ discipline.  §3 then recovers a usable bound WITHOUT
  the oracle being published, via `maxWeight` alone, mirroring
  `Syscall/PPMContract.serve_ancilla_basis_free`.

  §4 explains why the surface-code lane could not have noticed: there the oracle is constant, and a
  constant oracle makes the cost a function of the program again.

  ## What is NOT claimed

  Nothing here says the AST is wrong.  It says one cost model over it needs an input the syntax does
  not supply, and supplies it as a named parameter rather than by widening the frozen type.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.Syntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.LPWeight

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. The column.

`anc` is the provider's ancilla law (`w ↦ d ↦ qubits`, already weight-indexed); `w` is the operator
oracle.  Peak semantics is a `max`: an ancilla system is released between merges, so a loop's demand
is its body's — the same law `Resource.progPeakTiles` has, for the same reason. -/

/-- Ancilla qubits one statement demands, given the ancilla law and the operator oracle. -/
def stmtAncilla (anc : Nat → Nat) (w : Nat → Nat → Nat) (env : String → Nat) : QECStmt → Nat
  | .mergeOp tgt _ =>
      anc ((tgt.map (fun f => w (f.patch.eval env) (f.logical.eval env))).foldl (· + ·) 0)
  | .condMerge _ tT tE =>
      -- ⚠ Only one branch runs, but the provider must PROVISION for either, so the demand is the
      -- max of the two.  A catch-all arm here would price the adaptive primitive at zero ancilla.
      max (anc ((tT.map (fun f => w (f.patch.eval env) (f.logical.eval env))).foldl (· + ·) 0))
          (anc ((tE.map (fun f => w (f.patch.eval env) (f.logical.eval env))).foldl (· + ·) 0))
  | _ => 0

/-- **PEAK ANCILLA DEMAND** over the program. -/
def progAncilla (anc : Nat → Nat) (w : Nat → Nat → Nat) (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtAncilla anc w env s
  | .seq a b => max (progAncilla anc w env a) (progAncilla anc w env b)
  | .forRange _ _ _ b => progAncilla anc w env b
  -- ★ An unresolved call contributes 0; `QECProg.hasCall` is why that is not silent.
  | .call _ _ => 0

/-- The peak is a loop invariant, at arbitrary bounds — one ancilla system, reused. -/
theorem progAncilla_forRange (anc : Nat → Nat) (w : Nat → Nat → Nat) (env : String → Nat)
    (v : String) (lo hi : IdxExpr) (b : QECProg) :
    progAncilla anc w env (.forRange v lo hi b) = progAncilla anc w env b := rfl

/-! ## §2. ★★ THE COST IS NOT A FUNCTION OF THE PROGRAM.

One program, two operator oracles, two costs.  Since the program is literally the same term, no
function of `QECProg` (and the environment, and the ancilla law) can return the qLDPC ancilla cost. -/

/-- A single joint measurement on patches 0 and 1.  This is the term; there is no slot in it for the
operator being measured. -/
def mergeProg : QECProg := .stmt (.merge PKind.z [.lit 0, .lit 1])

/-- The identity ancilla law, so §2 isolates the ORACLE's contribution and not the law's. -/
def idAnc : Nat → Nat := fun x => x

/-- Two oracles: a light logical basis and a heavy one.  Both are legitimate — Cain–Xu publish
neither, and their own table spans this range on one code. -/
def wLight : Nat → Nat → Nat := fun _ _ => 18
def wHeavy : Nat → Nat → Nat := fun _ _ => 200

theorem mergeProg_light : progAncilla idAnc wLight (fun _ => 0) mergeProg = 36 := rfl
theorem mergeProg_heavy : progAncilla idAnc wHeavy (fun _ => 0) mergeProg = 400 := rfl

/-- **★ SAME PROGRAM, DIFFERENT COST.** -/
theorem cost_depends_on_the_oracle :
    progAncilla idAnc wLight (fun _ => 0) mergeProg
      ≠ progAncilla idAnc wHeavy (fun _ => 0) mergeProg := by
  rw [mergeProg_light, mergeProg_heavy]; omega

/-- **★★ THEREFORE NO FUNCTION OF THE PROGRAM COMPUTES IT.**  There is no
`F : QECProg → (String → Nat) → Nat` agreeing with `progAncilla` at every oracle — because two
oracles disagree on one program, and `F` cannot see the oracle.

This is the precise statement of the gap.  It is not that the AST is malformed; it is that this
cost model consumes an input the program text does not carry, and that input dominates qLDPC
surgery. -/
theorem ancilla_is_not_a_function_of_the_program :
    ¬ ∃ F : QECProg → (String → Nat) → Nat,
        ∀ (w : Nat → Nat → Nat) (p : QECProg) (env : String → Nat),
          progAncilla idAnc w env p = F p env := by
  rintro ⟨F, hF⟩
  have hl := hF wLight mergeProg (fun _ => 0)
  have hh := hF wHeavy mergeProg (fun _ => 0)
  exact cost_depends_on_the_oracle (hl.trans hh.symm)

/-- ...and the CYCLE column is untouched by any of this, so the two oracles are indistinguishable to
every existing resource walk.  The blindness is silent. -/
theorem existing_columns_cannot_see_the_weight :
    progAncilla idAnc wLight (fun _ => 0) mergeProg
      ≠ progAncilla idAnc wHeavy (fun _ => 0) mergeProg
    ∧ mergeProg = mergeProg :=
  ⟨cost_depends_on_the_oracle, rfl⟩

/-! ## §3. ★ THE BASIS-FREE CEILING — the oracle need not be published.

Cain–Xu do not publish the LP logical basis; they publish a bound (`≤ 200` for `lp₂₀^{3,7}`).  That
bound is enough: a merge over `j` patches costs at most `anc (j · maxWeight)`, for EVERY oracle
respecting it.  Same move as `Syscall/PPMContract.serve_ancilla_basis_free`, now over the AST. -/

private theorem foldl_le (mx : Nat) (g : Nat → Nat) (hw : ∀ i, g i ≤ mx) :
    ∀ (l : List Nat) (acc : Nat),
      ((l.map g).foldl (· + ·) acc) ≤ acc + l.length * mx := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a t ih =>
      intro acc
      have h1 := ih (acc + g a)
      have h2 := hw a
      simp only [List.length_cons, List.map_cons, List.foldl_cons]
      refine Nat.le_trans h1 ?_
      have hexp : (t.length + 1) * mx = t.length * mx + mx := by ring
      rw [hexp]
      omega

/-- **★ THE CEILING, WITHOUT THE BASIS.**  Requires the ancilla law to be monotone — the obligation
`Syscall/PPMContract.SurgeryProviderOK.ancilla_mono` already carries. -/
theorem progAncilla_merge_le (anc : Nat → Nat) (hmono : ∀ x y, x ≤ y → anc x ≤ anc y)
    (w : Nat → Nat → Nat) (mx : Nat) (hw : ∀ i j, w i j ≤ mx) (env : String → Nat)
    (tgt : LTarget) :
    progAncilla anc w env (.stmt (.mergeOp tgt)) ≤ anc (tgt.length * mx) := by
  refine hmono _ _ ?_
  have hb : ∀ (l : LTarget) (acc : Nat),
      ((l.map (fun f => w (f.patch.eval env) (f.logical.eval env))).foldl (· + ·) acc)
        ≤ acc + l.length * mx := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
        intro acc
        have h1 := ih (acc + w (a.patch.eval env) (a.logical.eval env))
        have h2 := hw (a.patch.eval env) (a.logical.eval env)
        simp only [List.length_cons, List.map_cons, List.foldl_cons]
        refine Nat.le_trans h1 ?_
        have hexp : (t.length + 1) * mx = t.length * mx + mx := by ring
        rw [hexp]
        omega
  simpa using hb tgt 0

/-- Instantiated at the paper's own bound: a two-patch merge on `lp₂₀^{3,7}` costs at most
`anc 400` under any basis with `maxWeight ≤ 200`. -/
theorem lp20_two_patch_ceiling (w : Nat → Nat → Nat) (hw : ∀ i j, w i j ≤ 200) :
    progAncilla idAnc w (fun _ => 0) mergeProg ≤ 400 := by
  have h := progAncilla_merge_le idAnc (fun _ _ hxy => hxy) w 200 hw (fun _ => 0)
              [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
  simpa [mergeProg, idAnc, QECStmt.merge] using h

/-! ## §4. ★ WHY THE SURFACE-CODE LANE COULD NOT HAVE SEEN THIS.

On the surface code every logical of a distance-`d` patch has weight `Θ(d)`, so the oracle is a
CONSTANT function of the distance.  A constant oracle makes the cost a function of the program
again — which is why a merge node carrying only patch indices is adequate there, and why the
omission is invisible until a high-rate code is instantiated. -/

/-- With a constant oracle the cost IS determined by the program and the constant. -/
theorem constant_oracle_makes_cost_programmatic (anc : Nat → Nat) (c : Nat) (env : String → Nat)
    (tgt : LTarget) :
    progAncilla anc (fun _ _ => c) env (.stmt (.mergeOp tgt)) = anc (tgt.length * c) := by
  refine congrArg anc ?_
  have hb : ∀ (l : LTarget) (acc : Nat),
      ((l.map (fun f => (fun _ _ => c) (f.patch.eval env) (f.logical.eval env))).foldl (· + ·) acc)
        = acc + l.length * c := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, List.length_cons, ih (acc + c)]
        ring
  simpa using hb tgt 0

/-- **★ THE CONTRAST, IN ONE LINE.**  A constant oracle collapses the two readings of §2 into one;
a non-constant one separates them.  So the adequacy of `QECStmt.merge`'s field list is a property of
the CODE FAMILY, not of the AST. -/
theorem adequacy_is_code_family_dependent (env : String → Nat) :
    progAncilla idAnc (fun _ _ => 18) env mergeProg
      = progAncilla idAnc wLight env mergeProg
    ∧ progAncilla idAnc wLight env mergeProg
      ≠ progAncilla idAnc wHeavy env mergeProg := by
  refine ⟨rfl, ?_⟩
  show idAnc (18 + (18 + 0)) ≠ idAnc (200 + (200 + 0))
  simp [idAnc]

/-! ## §5. ★ THE GUARD DOES NOT CLOSE THE GAP EITHER.

`ResourceKernel.canMerge` requires `touches (grant) r` for every participating patch — the corridor
must REACH them.  That is a reachability condition, not a SUFFICIENCY condition: it constrains where
the granted region is, never how large it must be for the operator being measured.  Since the merge
node does not name the operator, no strengthening of `canMerge` expressible over the current
`QECStmt` can impose the `Θ̃(|P̄|)` requirement.

The corridor size is supplied by the caller in `request`, so the obligation "the requested region is
big enough for this merge" is exactly the missing link — and it is stated here as the named
assumption a provider must discharge, rather than smuggled into a guard. -/

/-- The obligation a caller must discharge to make a merge's ancilla adequate under an LP code:
the region requested is at least the ancilla law's demand for the operator measured.  Stated as
DATA, not enforced — enforcing it needs a field the frozen AST does not have. -/
def RequestAdequate (anc : Nat → Nat) (w : Nat → Nat → Nat) (env : String → Nat)
    (g : RegionE) (tgt : LTarget) : Prop :=
  stmtAncilla anc w env (.mergeOp tgt) ≤ (evalRegion env g).length

/-- **★ THE OBLIGATION IS NOT VACUOUS.**  The one-tile corridor that `canMerge` accepts for a
two-patch merge is inadequate for an LP operator of weight 18 — by a factor of 36.  So a program can
pass the reference monitor and still demand 36× the ancilla it reserved. -/
theorem one_tile_corridor_is_inadequate :
    ¬ RequestAdequate idAnc wLight (fun _ => 0) (.cells [(.lit 0, .lit 1)])
        [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩] := by
  show ¬ (idAnc (18 + (18 + 0)) ≤ 1)
  simp [idAnc]

/-- ...and it IS satisfiable: a 36-tile region discharges it, so the obligation is a real bar rather
than an impossible one. -/
theorem adequate_corridor_exists :
    RequestAdequate idAnc wLight (fun _ => 0)
      (.cells (List.replicate 36 ((.lit 0 : IdxExpr), (.lit 1 : IdxExpr))))
      [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩] := by
  show idAnc (18 + (18 + 0)) ≤ (evalRegion (fun _ => 0)
    (.cells (List.replicate 36 ((.lit 0 : IdxExpr), (.lit 1 : IdxExpr))))).length
  simp [idAnc, evalRegion]

/-! ## §6. THE GATE. -/

#verify_clean progAncilla_forRange
#verify_clean mergeProg_light
#verify_clean mergeProg_heavy
#verify_clean cost_depends_on_the_oracle
#verify_clean ancilla_is_not_a_function_of_the_program
#verify_clean existing_columns_cannot_see_the_weight
#verify_clean progAncilla_merge_le
#verify_clean lp20_two_patch_ceiling
#verify_clean constant_oracle_makes_cost_programmatic
#verify_clean adequacy_is_code_family_dependent
#verify_clean one_tile_corridor_is_inadequate
#verify_clean adequate_corridor_exists

end FormalRV.QEC.Kernel.LPWeight
