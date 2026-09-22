/-
  FormalRV.QEC.Kernel.Gadgets
  ───────────────────────────
  **THE CONCRETE SYNDROME-EXTRACTION CIRCUIT, AND THE TWO MAGIC GADGETS.**

  Three gaps are closed here.

  ## §1–2. Syndrome extraction as a CIRCUIT, not a round count

  `extract r` contributed `r` to the cycle column and nothing else — no `prep`, no `cx`, no `meas`.
  §1 charges it the repo's own per-round structure: one `prep` and one `meas` per stabilizer check
  per round, and `cxPerCheck` CNOTs per check (`ResourceLayers.PhysSpec`,
  `PhysCircuit.CheckBlock.ops`).  §2 proves the charge IS `ResourceLayers.surgeryPhys`, so this is
  the repo's circuit model instantiated, not a second one.

  ⚠ The check count depends on the merged code, i.e. on the merge's ARITY.  The walk therefore takes
  the arity as a PARAMETER supplied by the caller, rather than inferring it: the syscall discipline
  forbids nested seams (`Syscall`), so within one surgery block the arity is fixed and the caller
  knows it.  Threading it implicitly through the AST would be guessing.

  ## §3. The T gate by state teleportation

  The logical `|T⟩` is a SYSTEM CALL (`QECStmt.magic .tState`) — its distillation is out of scope by
  the owner's scoping.  What is compiled here is the teleportation circuit that CONSUMES it: a joint
  `Z̄⊗Z̄` merge against the magic patch, its extraction, and a decode before the outcome-conditioned
  correction.  The correction itself is a CLIFFORD (an `S`), tracked in the frame and therefore free
  at this layer — `QECStmt` has no frame node for exactly that reason.

  ## §4. `CCZ` from eight `|T⟩`

  Cain–Xu's `CCZ` gadget consumes **8** `|T⟩` states.  It is modelled here as eight T-teleportations
  — which is its magic, seam, syscall and extraction cost — plus a Clifford fixup that is free at
  this layer.

  ⚠ **STATED, NOT CLAIMED**: the number 8 is the paper's, and the RESOURCE SHAPE (8 draws, 8 merges,
  8 decodes) is what is modelled.  The exact Clifford tail of the paper's construction is NOT
  transcribed, so this is not a paper-faithful circuit transcription and must not be cited as one.
  It is a faithful account of the gadget's magic and surgery cost, and nothing more.
-/
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Kernel.Syscall
import FormalRV.QEC.Parametric.ResourceLayers
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Gadgets

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ResourceLayers
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource

/-! ## §1. Syndrome extraction, charged as a circuit.

One `prep` and one `meas` per check per round, `cxPerCheck` CNOTs per check.  Since preps and
measurements are equal and CNOTs are derived from them, ONE walk carries all three columns. -/

/-- Stabilizer checks one statement measures, at merge arity `k` and distance `d`. -/
def stmtChecks (P : PhysSpec) (d k : Nat) (env : String → Nat) : QECStmt → Nat
  | .extract r _ => r.eval env * P.checksPerRound k d
  | _ => 0

/-- **CHECKS MEASURED BY A PROGRAM**, summed exactly over the loop. -/
def progChecks (P : PhysSpec) (d k : Nat) (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtChecks P d k env s
  | .seq a b => progChecks P d k env a + progChecks P d k env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progChecks P d k (upd env v i) body)
  -- ★ An unresolved call measures 0 checks; `QECProg.hasCall` is why that is not silent.
  | .call _ _ => 0

/-- Preps: one per check per round. -/
def progPreps (P : PhysSpec) (d k : Nat) (env : String → Nat) (p : QECProg) : Nat :=
  progChecks P d k env p

/-- Measurements: one per check per round — equal to the preps, as `CheckBlock.ops` has it. -/
def progMeas (P : PhysSpec) (d k : Nat) (env : String → Nat) (p : QECProg) : Nat :=
  progChecks P d k env p

/-- CNOTs: the check count times the fan.  DERIVED, not typed. -/
def progCX (P : PhysSpec) (d k : Nat) (env : String → Nat) (p : QECProg) : Nat :=
  progChecks P d k env p * P.cxPerCheck

/-! ## §2. ★ THE CHARGE IS THE REPO'S OWN CIRCUIT MODEL. -/

/-- **★★ ONE `extract` COSTS EXACTLY `ResourceLayers.surgeryPhys`.**  So this is the existing
circuit model instantiated on the AST, not a competing account of what a syndrome round costs. -/
theorem stmtChecks_is_surgeryPhys (P : PhysSpec) (d k : Nat) (env : String → Nat) (r : IdxExpr) :
    stmtChecks P d k env (.extract r) = (surgeryPhys P k d (r.eval env)).preps := rfl

/-- ...and the CNOT and measurement columns agree with it too. -/
theorem extract_columns_agree (P : PhysSpec) (d k : Nat) (env : String → Nat) (r : IdxExpr) :
    progCX P d k env (.stmt (.extract r)) = (surgeryPhys P k d (r.eval env)).cxs
      ∧ progMeas P d k env (.stmt (.extract r)) = (surgeryPhys P k d (r.eval env)).measGates :=
  ⟨rfl, rfl⟩

/-- **★ PREPS AND MEASUREMENTS BALANCE**, at every program — one reset and one readout per check. -/
theorem preps_eq_meas (P : PhysSpec) (d k : Nat) (env : String → Nat) (p : QECProg) :
    progPreps P d k env p = progMeas P d k env p := rfl

/-- **★ AND EXTRACTION IS NO LONGER FREE.**  A `d`-round extraction on a 2-patch merge at `d = 25`
measures `2(d²−1)+1 = 1249` checks per round, so `31 225` checks, `31 225` preps, `31 225`
measurements and `124 900` CNOTs.  Before this module all four were zero. -/
theorem extraction_is_not_free :
    progChecks rotatedPhys 25 2 (fun _ => 0) (.stmt (.extract (.lit 25))) = 31225
      ∧ progCX rotatedPhys 25 2 (fun _ => 0) (.stmt (.extract (.lit 25))) = 124900 := by
  refine ⟨by decide, by decide⟩

/-- **★ AND A NON-EXTRACTING STATEMENT COSTS NOTHING** — the control. -/
theorem syscalls_emit_no_checks (P : PhysSpec) (d k : Nat) (env : String → Nat) (g : RegionE) :
    progChecks P d k env (.stmt (.request g)) = 0
      ∧ progChecks P d k env (.stmt .release) = 0
      ∧ progChecks P d k env (.stmt (.magic .tState (.lit 1))) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ### ★ EQUATION LEMMAS — so a block's cost COMPOSES instead of being unfolded.

⚠ Without these, discharging a per-gadget constant forces `whnf` through the whole compiled block,
which exhausts the elaborator once eight surgery blocks are nested.  Stating the `seq`/`stmt` arms
as rewrite rules makes the same constant a few `simp` steps.  This is a TOOLING fix, not a change of
model: every lemma below is `rfl`. -/

@[simp] theorem progChecks_seq (P : PhysSpec) (d k : Nat) (env : String → Nat) (a b : QECProg) :
    progChecks P d k env (.seq a b) = progChecks P d k env a + progChecks P d k env b := rfl

@[simp] theorem progChecks_extract (P : PhysSpec) (d k : Nat) (env : String → Nat) (r : IdxExpr) :
    progChecks P d k env (.stmt (.extract r)) = r.eval env * P.checksPerRound k d := rfl

@[simp] theorem progChecks_request (P : PhysSpec) (d k : Nat) (env : String → Nat) (g : RegionE) :
    progChecks P d k env (.stmt (.request g)) = 0 := rfl

@[simp] theorem progChecks_release (P : PhysSpec) (d k : Nat) (env : String → Nat) :
    progChecks P d k env (.stmt .release) = 0 := rfl

@[simp] theorem progChecks_split (P : PhysSpec) (d k : Nat) (env : String → Nat) :
    progChecks P d k env (.stmt .split) = 0 := rfl

@[simp] theorem progChecks_decode (P : PhysSpec) (d k : Nat) (env : String → Nat) (r : IdxExpr) :
    progChecks P d k env (.stmt (.decode r)) = 0 := rfl

@[simp] theorem progChecks_magic (P : PhysSpec) (d k : Nat) (env : String → Nat)
    (kd : MagicKind) (c : IdxExpr) : progChecks P d k env (.stmt (.magic kd c)) = 0 := rfl

@[simp] theorem progChecks_mergeOp (P : PhysSpec) (d k : Nat) (env : String → Nat) (t : LTarget) :
    progChecks P d k env (.stmt (.mergeOp t)) = 0 := rfl

@[simp] theorem progChecks_condMerge (P : PhysSpec) (d k : Nat) (env : String → Nat)
    (sel : List IdxExpr) (tT tE : LTarget) :
    progChecks P d k env (.stmt (.condMerge sel tT tE)) = 0 := rfl

/-! ## §3. ★ THE T GATE BY STATE TELEPORTATION.

Seven statements: draw the state, take a corridor, merge `Z̄⊗Z̄`, extract, split, hand the corridor
back, decode.  The `S` correction is a Clifford and is tracked in the frame — free here. -/

/-- The routing corridor for the teleportation merge. -/
def teleCorridor : RegionE := (.cells [(.lit 0, .lit 1)])

/-- **ONE `T` GATE**, consuming one system-supplied `|T⟩`. -/
def tGadget (data magicPatch : IdxExpr) (d : IdxExpr) : QECProg :=
  .seq (.stmt (.magic .tState (.lit 1)))
    (.seq (.stmt (.request teleCorridor))
      (.seq (.stmt (.mergeOp [⟨data, .lit 0, PKind.z⟩, ⟨magicPatch, .lit 0, PKind.z⟩]))
        (.seq (.stmt (.extract d))
          (.seq (.stmt .split)
            (.seq (.stmt .release) (.stmt (.decode d)))))))

/-- **★ THE T GADGET IS SYSCALL-DISCIPLINED** — it returns the corridor it takes. -/
theorem tGadget_syscallOK :
    Syscall.syscallOK (tGadget (.lit 0) (.lit 1) (.lit 25)) = true := by decide

/-- **★ ITS COST.**  One magic state, one seam, and four system calls — magic, request, release and
decode.  The decode is what a feed-forward correction must wait for. -/
theorem tGadget_cost (env : String → Nat) (data mp : IdxExpr) (d : IdxExpr) :
    Resource.progMagic env (tGadget data mp d) = 1
      ∧ Resource.progMerges env (tGadget data mp d) = 1
      ∧ Resource.progSyscalls env (tGadget data mp d) = 4
      ∧ Resource.progCycles env (tGadget data mp d) = d.eval env :=
  ⟨rfl, rfl, rfl, by simp [tGadget, Resource.progCycles, Resource.stmtCycles]⟩

/-- **★ AND ITS CONCRETE EXTRACTION CIRCUIT** at `d = 25` on the two-patch merge. -/
theorem tGadget_checks :
    progChecks rotatedPhys 25 2 (fun _ => 0) (tGadget (.lit 0) (.lit 1) (.lit 25)) = 31225 := by
  decide

/-! ## §4. ★ `CCZ` FROM EIGHT `|T⟩` — the Cain–Xu gadget's resource shape. -/

/-- **THE `CCZ` GADGET**: eight T-teleportations.  Written as a LOOP, so its printed size does not
depend on the eight. -/
def cczFrom8T (d : IdxExpr) : QECProg :=
  .forRange "u" (.lit 0) (.lit 8) (tGadget (.var "u") (.add (.var "u") (.lit 100)) d)

/-- **★ THE `CCZ` GADGET IS SYSCALL-DISCIPLINED**, including across the loop — its body is
balanced, so eight trips leak nothing. -/
theorem cczFrom8T_syscallOK : Syscall.syscallOK (cczFrom8T (.lit 25)) = true := by decide

/-- **★★ IT CONSUMES EXACTLY EIGHT MAGIC STATES**, opens eight seams and issues 32 system calls. -/
theorem cczFrom8T_cost (d : IdxExpr) (env : String → Nat) :
    Resource.progMagic env (cczFrom8T d) = 8
      ∧ Resource.progMerges env (cczFrom8T d) = 8
      ∧ Resource.progSyscalls env (cczFrom8T d) = 32 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cczFrom8T, tGadget, Resource.progMagic, Resource.progMerges, Resource.progSyscalls,
          Resource.stmtMagic, Resource.stmtMerges, Resource.stmtSyscalls, sumOver, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **★ ITS RUNTIME IS EIGHT EXTRACTIONS** — the T-teleportations are sequential here, so the gadget
costs `8d` cycles.  A parallelised factory would do better; this models the serial gadget. -/
theorem cczFrom8T_cycles (D : Nat) (env : String → Nat) :
    Resource.progCycles env (cczFrom8T (.lit D)) = 8 * D := by
  simp [cczFrom8T, tGadget, Resource.progCycles, Resource.stmtCycles, sumOver, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  ring

/-- **★★ AND ITS CONCRETE SYNDROME-EXTRACTION CIRCUIT** at `d = 25`: eight two-patch merges of 25
rounds each, `8 × 31 225 = 249 800` checks — so `249 800` preps, `249 800` measurements and
`999 200` CNOTs for one `CCZ`. -/
theorem cczFrom8T_checks :
    progChecks rotatedPhys 25 2 (fun _ => 0) (cczFrom8T (.lit 25)) = 249800
      ∧ progCX rotatedPhys 25 2 (fun _ => 0) (cczFrom8T (.lit 25)) = 999200 := by
  refine ⟨by decide, by decide⟩

/-- **★ THE SYSCALL LATENCY OF ONE `CCZ`.**  Under `demoSyscalls`: eight magic draws at 10 cycles,
eight corridor round-trips at 2, eight decodes at `25 + 10`.  A gadget whose syscalls were free
would report zero here. -/
theorem cczFrom8T_latency (env : String → Nat) :
    Resource.progSyscallLatency demoSyscalls env (cczFrom8T (.lit 25)) = 8 * 47 := by
  simp [cczFrom8T, tGadget, Resource.progSyscallLatency, Resource.stmtSyscallLatency,
        demoSyscalls, sumOver, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **★ THE FACTORY BANK IS A PEAK, NOT A SUM** — eight draws reuse one bank, so the gadget occupies
four factory tiles, not thirty-two. -/
theorem cczFrom8T_factory_is_peak :
    Resource.progFactoryTiles demoSyscalls (cczFrom8T (.lit 25)) = 4 := rfl

/-! ## §5. THE GATE. -/

#verify_clean stmtChecks_is_surgeryPhys
#verify_clean extract_columns_agree
#verify_clean preps_eq_meas
#verify_clean extraction_is_not_free
#verify_clean syscalls_emit_no_checks
#verify_clean tGadget_syscallOK
#verify_clean tGadget_cost
#verify_clean tGadget_checks
#verify_clean cczFrom8T_syscallOK
#verify_clean cczFrom8T_cost
#verify_clean cczFrom8T_cycles
#verify_clean cczFrom8T_checks
#verify_clean cczFrom8T_latency
#verify_clean cczFrom8T_factory_is_peak

end FormalRV.QEC.Kernel.Gadgets
