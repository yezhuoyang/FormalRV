/-
  Audit · cain-xu-2026 · THE HEADLINE, ON THE COMPILED PROGRAM
  ───────────────────────────────────────────────────────────
  **★★★ RESOURCE OBLIGATIONS OF A PROGRAM THE COMPILER PRODUCED AND THE KERNEL ACCEPTS.**

  `ShorScheduleAdmission`'s subject was a hand-written `QECProg` that no compiler emits and that the
  kernel's syscall discipline REFUSES.  Its magic column was a typed numeral.  Its decoder column
  was computed at a 21-block toy register while its space and time columns were at RSA scale.

  Every one of those is repaired here.

  * **SUBJECT** — `loweredShor`, i.e. `Board.compileB` of `ShorIndexed.shorI`, the non-degenerate
    source program whose loop indices genuinely reach the wires.  `CompiledAdmission.compileB_syscallOK`
    says it runs, ∀ layout and ∀ distance.
  * **COLUMNS** — merges from `ShorGrounded.shor_grounded`, cycles from
    `ShorD25.compiled_cycles_eq_d_merges`, magic from §2's `magic_eq_merges`, board patches from
    `Board.board_of_compileB`, checks from `CompiledAdmission.lpShor_checks`.  Nothing typed.
  * **SCALE** — the register width is read off `ShorIndexed`'s own band layout (`R + 2·N + 3`), so
    the decoder column and the space column describe the same machine.
  * **DIRECTION** — §5 states obligations ADMISSION FORCES (`admitted → …`), so they are lower
    bounds on what a machine must provide, derived from an upper-bounded quantity only where that is
    the conservative direction.

  ## ★★★ AND THE FINDING §6 PRODUCES

  With the columns and `ToffoliBracket`'s circuit bound both in hand, they can be compared — and
  they disagree.  The compiled schedule draws `297,700,515,840` magic states, while the arithmetic
  it is supposed to implement needs at least `4096 · 336 · 2048²` = `5,772,436,045,824`.  The
  schedule under-provisions magic by more than **19×**.  That is a defect of the source program's
  cost model, and it is now a theorem rather than an impression.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.CompiledAdmission
import FormalRV.QEC.Semantics.ExtractionAtScale
import FormalRV.QEC.Semantics.BankedAdmission
import FormalRV.QEC.Kernel.ShorGrounded
import FormalRV.Audit.CainXu2026.ToffoliBracket
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.CH

open FormalRV.PPM.Prog
open FormalRV.QEC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Kernel.ShorIndexed
open FormalRV.QEC.Kernel.ShorResource
open FormalRV.QEC.Kernel.ShorGrounded
open FormalRV.QEC.Semantics.CA
open FormalRV.QEC.Semantics.BA (Bank admitBanked workloadBanked rsaBank)
open FormalRV.QEC.Codes.LP.Basis (lp15)

/-! ## §1. ★★ TWO ∀-SOURCE COMPILER FACTS THE REPOSITORY LACKED. -/

private theorem sumOver_congr (f g : Nat → Nat) (h : ∀ i, f i = g i) :
    ∀ (n start : Nat), Resource.sumOver start n f = Resource.sumOver start n g
  | 0, _ => rfl
  | n + 1, start => by
      show f start + Resource.sumOver (start + 1) n f = g start + Resource.sumOver (start + 1) n g
      rw [h start, sumOver_congr f g h n (start + 1)]

/-- **★★ THE COMPILER NEVER TOUCHES THE BOARD.**  No arm of `compileStmt` emits `alloc` or `free`,
so a compiled body leaves the register ledger alone — ∀ source program, by induction rather than by
`simp` at one instance.  This is the hypothesis `Board.board_of_compileB` needs. -/
theorem compileK_touchesBoard (L : Layout) (d : IdxExpr) : ∀ (q : QecProgS),
    Residency.touchesBoard (compileK L d q) = false
  | .skip => rfl
  | .stmt s => by cases s <;> rfl
  | .seq a b => by
      show (Residency.touchesBoard (compileK L d a)
            || Residency.touchesBoard (compileK L d b)) = false
      rw [compileK_touchesBoard L d a, compileK_touchesBoard L d b]; rfl
  | .forRange _ _ _ b => compileK_touchesBoard L d b

/-! ## §2. ★★ MAGIC EQUALS MERGES ON A MAGIC-ONLY SOURCE.

Every `tBlock` carries exactly one magic draw and one seam, so on a program built only from
`magicT` and `magicCCZ` the two columns coincide.  `shorI` is such a program, which is what lets
`ShorGrounded.shor_grounded` price the magic column too. -/

/-- A statement whose compilation draws one magic state per seam. -/
def magicBalanced : QecStmtS → Bool
  | .magicT _ _ => true
  | .magicCCZ _ _ _ _ _ _ => true
  | _ => false

/-- ...lifted to programs. -/
def allMagic : QecProgS → Bool
  | .skip => true
  | .stmt s => magicBalanced s
  | .seq a b => allMagic a && allMagic b
  | .forRange _ _ _ b => allMagic b

/-- **★★ ON A MAGIC-ONLY SOURCE THE MAGIC COLUMN IS THE SEAM COLUMN**, ∀ layout, ∀ distance, ∀ env.
-/
theorem magic_eq_merges (L : Layout) (d : IdxExpr) : ∀ (q : QecProgS) (env : String → Nat),
    allMagic q = true →
    progMagic env (compileK L d q) = progMerges env (compileK L d q)
  | .skip, _, _ => rfl
  | .stmt s, env, h => by
      cases s with
      | magicT _ _ => rfl
      | magicCCZ _ _ _ _ _ _ => rfl
      | meas _ _ => exact absurd h (by simp [allMagic, magicBalanced])
      | measSel _ _ _ _ => exact absurd h (by simp [allMagic, magicBalanced])
      | frameUpd _ => exact absurd h (by simp [allMagic, magicBalanced])
      | condFrame _ _ => exact absurd h (by simp [allMagic, magicBalanced])
  | .seq a b, env, h => by
      have hab : allMagic a = true ∧ allMagic b = true := by
        simpa [allMagic, Bool.and_eq_true] using h
      show progMagic env (compileK L d a) + progMagic env (compileK L d b)
          = progMerges env (compileK L d a) + progMerges env (compileK L d b)
      rw [magic_eq_merges L d a env hab.1, magic_eq_merges L d b env hab.2]
  | .forRange v lo hi b, env, h => by
      have hb : allMagic b = true := by simpa [allMagic] using h
      show Resource.sumOver _ _ (fun i => progMagic (upd env v i) (compileK L d b))
          = Resource.sumOver _ _ (fun i => progMerges (upd env v i) (compileK L d b))
      exact sumOver_congr _ _ (fun i => magic_eq_merges L d b (upd env v i) hb) _ _

theorem shorI_is_magic_only : allMagic shorI = true := rfl

/-- **★★★ THE COMPILED SHOR PROGRAM'S MAGIC COLUMN, IN CLOSED FORM** — ∀ layout, ∀ distance, keyed
on the environment rather than on a fixed one. -/
theorem shor_magic_grounded (L : Layout) (d : IdxExpr) (env : String → Nat) (R A T : Nat)
    (hR : env "R" = R) (hA : env "A" = A) (hT : env "T" = T) :
    progMagic env (compileK L d shorI) = totalSeamsN R A T := by
  rw [magic_eq_merges L d shorI env shorI_is_magic_only]
  exact shor_grounded L d env R A T hR hA hT

/-! ## §3. ★★ THE SUBJECT: THE COMPILED, BOARD-WRAPPED, RUNNABLE PROGRAM. -/

/-- The register file: `count` addressed logical patches, one per `lp15` block, each occupying
**27 physical qubits** — 15 data plus one ancilla per check, the width `ExtractionAtScale` proves
the verified extraction round runs on.  So the tile column IS the physical-qubit column. -/
def shorRegs : Board.RegFile := { row := .lit 1, width := .lit 27, count := .var "W" }

/-- **THE LOWERED VANILLA SHOR** — the compiler's own output, board-wrapped so the register is on
the ledger. Parametric in the layout and the code distance. -/
def loweredShor (L : Layout) (d : IdxExpr) : QECProg := Board.compileB shorRegs L d shorI

/-- **★★★ IT RUNS.**  ∀ layout, ∀ distance: the lowered program satisfies the kernel's syscall
discipline.  The hand-written schedule it replaces did not. -/
theorem loweredShor_runs (L : Layout) (d : IdxExpr) :
    Kernel.Syscall.syscallOK (loweredShor L d) = true :=
  compileB_syscallOK shorRegs L d shorI

/-- **★★ THE BOARD IS THE REGISTER.**  `W` addressed logical patches, read off the AST. -/
theorem loweredShor_board (L : Layout) (d : IdxExpr) (env : String → Nat) (n : Nat)
    (hW : env "W" = n + 1) :
    Residency.progBoardPatches env (loweredShor L d) = n + 1 :=
  Board.board_of_compileB shorRegs L d shorI env n hW (compileK_touchesBoard L d shorI)

/-! ## §4. ★★ THE RSA-2048 INSTANCE, AT ONE SCALE.

`ShorIndexed`'s bands are `x` at `[0,R)`, `y` at `[R,R+N)`, `w` at `[R+N,R+2N)` and three magic
patches at `R+2N`, so the register is `R + 2N + 3` addressed logical qubits.  The width is therefore
READ OFF the program's own layout, not chosen. -/

/-- Register width of the indexed program: exponent band, product band, work band, three magic
patches. -/
def regWidth (R N : Nat) : Nat := R + 2 * N + 3

/-- RSA-2048: a 4096-qubit exponent register, 2048-bit modulus. -/
def rsaEnv : String → Nat :=
  fun s => if s = "R" then 4096 else if s = "N" then 2048
           else if s = "A" then 2048 else if s = "T" then 4095
           else if s = "W" then regWidth 4096 2048 else 0

theorem rsa_regWidth : regWidth 4096 2048 = 8195 := by decide

theorem rsaEnv_R : rsaEnv "R" = 4096 := rfl
theorem rsaEnv_A : rsaEnv "A" = 2048 := rfl
theorem rsaEnv_T : rsaEnv "T" = 4095 := rfl
theorem rsaEnv_W : rsaEnv "W" = 8194 + 1 := rfl
theorem rsaEnv_W' : rsaEnv "W" = 8195 := rfl

/-- **★★★ SEAMS AND MAGIC AT RSA-2048** — ∀ layout, ∀ distance. -/
theorem rsa_magic (L : Layout) (d : IdxExpr) :
    progMagic rsaEnv (compileK L d shorI) = 297700515840 := by
  rw [shor_magic_grounded L d rsaEnv 4096 2048 4095 rsaEnv_R rsaEnv_A rsaEnv_T]
  exact total_seams_2048

/-- **★★ AND THE DECODER LOAD, DERIVED** — `12` checks per `lp15` block times the register width. -/
theorem rsa_checks : 12 * regWidth 4096 2048 = 98340 := by decide

/-- The `lp15` register carrying it: `15 · 8195` physical qubits, `12 · 8195` checks per round. -/
theorem rsa_code_shape :
    (Semantics.DS.lpShorCode (regWidth 4096 2048)).n = 122925
    ∧ checksOf (Semantics.DS.lpShorCode (regWidth 4096 2048)) = 98340 := by
  refine ⟨?_, ?_⟩
  · rw [lpShor_qubits]; decide
  · rw [lpShor_checks]; decide

/-! ## §5. ★★★ WHAT ADMISSION FORCES ON THE COMPILED PROGRAM — ∀ DEVICE. -/

/-- **★★★ THE MAGIC SUPPLY, ON THE COMPILED PROGRAM.**  ∀ device, ∀ spec, ∀ deadline: admitting the
lowered RSA-2048 Shor program forces the factories to deliver its `297,700,515,840` magic states
within the deadline.  The left-hand side is `progMagic` of the compiler's output. -/
theorem rsa_admitted_implies_magic (M : Device) (cb : Nat) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (d : IdxExpr)
    (h : admitCompiled M cb S rsaEnv mf dl (compileK L d shorI) = true) :
    297700515840 ≤ M.factoryCount * mf * dl := by
  have hm := admitted_implies_magic M cb S rsaEnv mf dl (compileK L d shorI) h
  rw [rsa_magic L d] at hm
  exact hm

/-- **★★★ THE DECODER, ON THE COMPILED PROGRAM.**  ∀ device: admitting the board-wrapped program at
`12` checks per block forces a decoder service of at least `98,340` checks per round — the same
register the space and time columns describe, not a toy one. -/
theorem rsa_admitted_implies_decoder (M : Device) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (d : IdxExpr)
    (h : admitCompiled M 12 S rsaEnv mf dl (loweredShor L d) = true) :
    98340 ≤ M.decoderChecksPerRound := by
  have hd := admitted_implies_decoder M 12 S rsaEnv mf dl (loweredShor L d) h
  rw [loweredShor_board L d rsaEnv 8194 rsaEnv_W] at hd
  exact hd

set_option maxRecDepth 20000 in
/-- **★★★ THE DEADLINE COVERS THE SURGERY.**  At code distance `D`, the compiled program occupies
`297,700,515,840 · D` cycles before a single system call is charged — `compiled_cycles_eq_d_merges`
∀ source program, instantiated here. -/
theorem rsa_admitted_implies_deadline (M : Device) (cb : Nat) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (D : Nat)
    (h : admitCompiled M cb S rsaEnv mf dl (compileK L (.lit D) shorI) = true) :
    297700515840 * D ≤ dl := by
  have hc := admitted_implies_deadline M cb S rsaEnv mf dl (compileK L (.lit D) shorI) h
  have hcyc : progCycles rsaEnv (compileK L (.lit D) shorI)
      = progMerges rsaEnv (compileK L (.lit D) shorI) * D :=
    ShorD25.compiled_cycles_eq_d_merges L D shorI rsaEnv
  have hm : progMerges rsaEnv (compileK L (.lit D) shorI) = 297700515840 :=
    shor_grounded L (.lit D) rsaEnv 4096 2048 4095 rsaEnv_R rsaEnv_A rsaEnv_T
  rw [hcyc, hm] at hc
  omega

/-- **★★★ AT CAIN–XU'S 1 ms CYCLE AND `d = 25`: AT LEAST 2,067,364 HOURS.**  ≈ 236 years, from the
surgery column alone — before decoding latency, routing or factory service.  ∀ device. -/
theorem rsa_hours_lower_bound (M : Device) (cb : Nat) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout)
    (h : admitCompiled M cb S rsaEnv mf dl (compileK L (.lit 25) shorI) = true) :
    2067364 ≤ dl / 3600000 := by
  have hb := rsa_admitted_implies_deadline M cb S mf dl L 25 h
  calc (2067364 : Nat) = 297700515840 * 25 / 3600000 := by decide
    _ ≤ dl / 3600000 := Nat.div_le_div_right hb

/-- **★★★ THE PHYSICAL-QUBIT COUNT — THE THEOREM THAT DID NOT EXIST.**  ∀ device, ∀ layout,
∀ distance: admitting the lowered RSA-2048 Shor program forces a floor of at least **221,265
physical qubits** for the data register alone.

`8195` addressed logical patches at `27` physical qubits each, the patch count read off the AST by
`Board.board_of_compileB` and the per-patch width equal to `ExtractionAtScale.lpShor_width 8195` —
the register the verified extraction round runs on.  Before `SpaceColumn`, `progPeakTiles`'s
`maxOver` reported **27** here, so this axis was satisfied by a corridor and a factory bank alone. -/
theorem rsa_admitted_implies_qubits (M : Device) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (d : IdxExpr)
    (h : admitCompiled M 12 S rsaEnv mf dl (loweredShor L d) = true) :
    221265 ≤ M.maxCells := by
  have hf := admitted_implies_floor M 12 S rsaEnv mf dl (loweredShor L d) h
  have hheld : Semantics.SC.progHeldTiles rsaEnv (loweredShor L d) = 221265 := by
    show Semantics.SC.progHeldTiles rsaEnv (Board.compileB shorRegs L d shorI) = 221265
    rw [Semantics.SC.compileB_held shorRegs L d shorI rsaEnv 27 (fun _ => rfl)]
    show rsaEnv "W" * 27 = 221265
    rw [rsaEnv_W']
  have hfp : Semantics.SC.progFootprint rsaEnv (loweredShor L d)
      = Semantics.SC.progHeldTiles rsaEnv (loweredShor L d)
        + Semantics.SC.progTransientTiles rsaEnv (loweredShor L d) := rfl
  rw [hfp, hheld] at hf
  omega

/-- **★★★ AND THE PATCH CAPACITY IS NOW BINDING.**  `Syscall.admit` never reads `maxPatches`
(`CA.admit_ignores_maxPatches`, by `rfl`); `admitCompiled` does.  ∀ device: the lowered program
needs `8195` logical patches on the board. -/
theorem rsa_admitted_implies_patches (M : Device) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (d : IdxExpr)
    (h : admitCompiled M 12 S rsaEnv mf dl (loweredShor L d) = true) :
    8195 ≤ M.maxPatches := by
  have hp := admitted_implies_patches M 12 S rsaEnv mf dl (loweredShor L d) h
  rw [loweredShor_board L d rsaEnv 8194 rsaEnv_W] at hp
  exact hp

/-- **★★ THE SPACE COLUMN AND THE VERIFIED CIRCUIT DESCRIBE ONE REGISTER.**  `221,265` is both the
floor the admission test demands and the qubit width the extraction round was proved to run on. -/
theorem qubits_agree_with_the_extraction_register :
    27 * 8195 = 221265
    ∧ (Semantics.DS.lpShorCode 8195).n + (Semantics.DS.lpShorCode 8195).hx.length
        + (Semantics.DS.lpShorCode 8195).hz.length = 221265 := by
  refine ⟨by decide, ?_⟩
  rw [Semantics.EAS.lpShor_width]

/-! ### ★★★ THE SAME OBLIGATIONS WITH THE FACTORY BANK CHARGED.

`admitCompiled`'s decoder column is the DATA register only — a distilling factory runs syndrome
extraction every round and its syndrome must be decoded, and `Residency.stmtLedger` sends `.magic`
to `Ledger.id`.  `admitBanked` charges it.  These are the corrected figures. -/

/-- **★★★ THE CORRECTED DECODER OBLIGATION.**  ∀ device: `100,620` checks per round, of which
`2,280` are the factory bank's and were previously decoded by nobody. -/
theorem rsa_banked_implies_decoder (M : Device) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (d : IdxExpr)
    (h : admitBanked M lp15 rsaBank S rsaEnv mf dl (loweredShor L d) = true) :
    100620 ≤ M.decoderChecksPerRound := by
  have hd := Semantics.BA.admitted_implies_decoder_with_bank M lp15 rsaBank S rsaEnv mf dl
    (loweredShor L d) h
  rw [loweredShor_board L d rsaEnv 8194 rsaEnv_W] at hd
  have hv : (8194 + 1 + rsaBank.blocks) * checksOf lp15 = 100620 := by
    rw [lp15_checks]; decide
  omega

/-- **★★★ THE CORRECTED QUBIT FLOOR.**  ∀ device: `226,395` physical qubits — `221,265` for the data
register and `5,130` for the bank. -/
theorem rsa_banked_implies_qubits (M : Device) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (d : IdxExpr)
    (h : admitBanked M lp15 rsaBank S rsaEnv mf dl (loweredShor L d) = true) :
    226395 ≤ M.maxCells := by
  have hq := Semantics.BA.admitted_implies_qubits_with_bank M lp15 rsaBank S rsaEnv mf dl
    (loweredShor L d) h
  have hheld : Semantics.SC.progHeldTiles rsaEnv (loweredShor L d) = 221265 := by
    show Semantics.SC.progHeldTiles rsaEnv (Board.compileB shorRegs L d shorI) = 221265
    rw [Semantics.SC.compileB_held shorRegs L d shorI rsaEnv 27 (fun _ => rfl)]
    show rsaEnv "W" * 27 = 221265
    rw [rsaEnv_W']
  have hfp : Semantics.SC.progFootprint rsaEnv (loweredShor L d)
      = Semantics.SC.progHeldTiles rsaEnv (loweredShor L d)
        + Semantics.SC.progTransientTiles rsaEnv (loweredShor L d) := rfl
  have hbq : rsaBank.qubits lp15 = 5130 := by
    show rsaBank.blocks * (lp15.n + checksOf lp15) = 5130
    rw [lp15_checks]; decide
  rw [hfp, hheld, hbq] at hq
  omega

/-- **★★ AND THE BOARD MUST HOLD `8,385` PATCHES** — `8,195` data plus `190` factory. -/
theorem rsa_banked_implies_patches (M : Device) (S : SyscallSpec) (mf dl : Nat)
    (L : Layout) (d : IdxExpr)
    (h : admitBanked M lp15 rsaBank S rsaEnv mf dl (loweredShor L d) = true) :
    8385 ≤ M.maxPatches := by
  have hp := Semantics.BA.admitted_implies_patches_with_bank M lp15 rsaBank S rsaEnv mf dl
    (loweredShor L d) h
  rw [loweredShor_board L d rsaEnv 8194 rsaEnv_W] at hp
  have hv : rsaBank.blocks = 190 := by decide
  omega

/-- **★★ WHAT CHARGING THE BANK COSTS, SIDE BY SIDE.**  Both figures derived from `lp15`'s matrices
and the AST; the delta is the factory's own syndrome, which no headline previously carried. -/
theorem banking_the_factory_costs :
    98340 < 100620 ∧ 221265 < 226395 ∧ 8195 < 8385 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §6. ★★★ THE FINDING: THE SCHEDULE UNDER-PROVISIONS MAGIC.

Both sides are now theorems about real objects — the compiled program's draw, and the circuit's
requirement — so they can be compared.  They do not agree. -/

/-- `T` states the arithmetic needs: 4096 controlled modular multiplications at RSA-2048 width,
each at least `336 · 2048²` (`ToffoliBracket.controlled_tcount_lower`). -/
def circuitTLowerBound : Nat := 4096 * (336 * 2048 ^ 2)

theorem circuitTLowerBound_val : circuitTLowerBound = 5772436045824 := by decide

/-- **★★★ THE COMPILED SCHEDULE DRAWS 19× TOO FEW MAGIC STATES.**  ∀ layout, ∀ distance: the
program's own magic column is `297,700,515,840`, while the modular arithmetic it is supposed to
implement needs at least `5,772,436,045,824` — a shortfall of more than a factor of 19.

Neither number is typed: the left is `progMagic` of the compiler's output, the right is
`4096 ×` a lower bound proved about `modmult_MCP_gate`.  The disagreement is therefore a real defect
of `ShorIndexed`'s cost model — its `magicCCZ`-per-Toffoli accounting does not scale with the
multiplier's width — and not a modelling choice.

✅ **CLOSED** by `Audit.CainXu2026.FaithfulSchedule`: the defect is at the INSTANTIATION, not in the
program (`shorI`'s `A` and `T` are already `.var`s).  `faithfulWidths_are_faithful` gives a
structural choice — `A = 83·bits`, `T = bits` — provisioning the arithmetic at every width `≥ 6`, and
`faithful_schedule_provisions` proves the compiled schedule then covers every controlled power.
⚠ It costs `38×` in runtime; this theorem records what the cheap number was hiding. -/
theorem schedule_underprovisions_magic (L : Layout) (d : IdxExpr) :
    progMagic rsaEnv (compileK L d shorI) * 19 < circuitTLowerBound := by
  rw [rsa_magic L d, circuitTLowerBound]
  decide

/-- **★★ SO THE HONEST DEADLINE IS THE LARGER ONE.**  ∀ device: a schedule that DID provision the
circuit's magic would face a magic-supply obligation `19×` larger than the one §5 derives.  Stated
conditionally on faithfulness, which is the seam this repository has not closed. -/
theorem faithful_schedule_needs_more (M : Device) (mf dl : Nat) (magicDrawn : Nat)
    (hfaithful : circuitTLowerBound ≤ magicDrawn)
    (hsupply : magicDrawn ≤ M.factoryCount * mf * dl) :
    5772436045824 ≤ M.factoryCount * mf * dl := by
  rw [circuitTLowerBound_val] at hfaithful
  omega

/-! ## §8. ★★★ PER-PARAMETER NON-VACUITY, ON A COMPILED PROGRAM.

§5's obligations are necessary conditions, and a necessary condition proves nothing if no machine
ever satisfies it.  These exhibit a COMPILED program (so the kernel accepts it) that one machine
admits and that each single parameter change refuses.  The subject is the compiler's output, not a
hand-written record. -/

def tinyRegs : Board.RegFile := { row := .lit 1, width := .lit 1, count := .lit 4 }

def tinyLayout : Layout := { name := "one tile", corridor := fun _ => .cells [(.lit 0, .lit 1)] }

/-- Three magic-state teleportations — the smallest source program with every system call in it. -/
def tinySource : QecProgS :=
  .forRange "i" (.lit 0) (.lit 3) (.stmt (.magicT (.lit 0) (.lit 1)))

/-- The compiled, board-wrapped subject. -/
def tiny : QECProg := Board.compileB tinyRegs tinyLayout (.lit 2) tinySource

def tinyEnv : String → Nat := fun _ => 0

/-- **★ IT RUNS** — same ∀-source discipline theorem, at this instance. -/
theorem tiny_runs : Kernel.Syscall.syscallOK tiny = true :=
  compileB_syscallOK tinyRegs tinyLayout (.lit 2) tinySource

def tinySpec : SyscallSpec :=
  { name := "demo"
    requestLatency := 1
    releaseLatency := 1
    decodeLatency := fun r => r
    magicLatency := fun _ n => 2 * n
    magicTiles := fun _ => 4 }

private theorem tinySpec_magic_pos (k : MagicKind) (n : Nat) (h : 0 < n) :
    0 < tinySpec.magicLatency k n := by
  have : tinySpec.magicLatency k n = 2 * n := rfl
  omega

private theorem tinySpec_factory_pos (k : MagicKind) : 0 < tinySpec.magicTiles k := by
  have : tinySpec.magicTiles k = 4 := rfl
  omega

/-- **★ THE SPEC CHARGES FOR EVERY SYSTEM CALL** — so none of the refusals below comes from a
degenerate cost model. -/
theorem tinySpec_ok : SyscallSpecOK tinySpec where
  decode_pos := fun _ h => h
  magic_pos := tinySpec_magic_pos
  factory_pos := tinySpec_factory_pos

def tinyBoard : Device :=
  { name := "demo board", maxPatches := 8, maxCells := 12
    factoryCount := 2, decoderChecksPerRound := 48 }

/-- **★★ THE COLUMNS, READ OFF THE COMPILED PROGRAM.**  Four board patches × twelve checks per
`lp15` block is the decoder load; the magic and cycle columns are the compiler's own. -/
theorem tiny_columns :
    (workloadOfCompiled 12 tinySpec tinyEnv tiny).magicStates = 3
    ∧ (workloadOfCompiled 12 tinySpec tinyEnv tiny).peakChecksPerRound = 48
    ∧ (workloadOfCompiled 12 tinySpec tinyEnv tiny).cycles = 24
    ∧ (workloadOfCompiled 12 tinySpec tinyEnv tiny).peakAncilla = 9 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **★★★ ADMITTED** — so §5's obligations are not vacuously true. -/
theorem tiny_admitted : admitCompiled tinyBoard 12 tinySpec tinyEnv 1 24 tiny = true := by decide

/-- **1 · DECODER BANDWIDTH.**  One check per round short and the compiled program is refused. -/
theorem tiny_decoder_bandwidth_bites :
    admitCompiled { tinyBoard with decoderChecksPerRound := 47 } 12 tinySpec tinyEnv 1 24 tiny
      = false := by decide

/-- **2 · DECODER LATENCY.**  A slower decoder pushes it past the deadline. -/
theorem tiny_decode_latency_bites :
    admitCompiled tinyBoard 12 { tinySpec with decodeLatency := fun r => 5 * r } tinyEnv 1 24 tiny
      = false := by decide

/-- **3 · FACTORY SERVICE TIME.** -/
theorem tiny_magic_latency_bites :
    admitCompiled tinyBoard 12 { tinySpec with magicLatency := fun _ n => 9 * n } tinyEnv 1 24 tiny
      = false := by decide

/-- **4 · ROUTING SETUP AND TEARDOWN.**  Corridor request/release are on the critical path, once
per seam — a fact about the COMPILER's block, not about a hand-written body. -/
theorem tiny_routing_latency_bites :
    admitCompiled tinyBoard 12 { tinySpec with requestLatency := 6, releaseLatency := 6 } tinyEnv
      1 24 tiny = false := by decide

/-- **5 · FACTORY FOOTPRINT.**  The magic bank competes with the corridor for floor space. -/
theorem tiny_factory_tiles_bites :
    admitCompiled tinyBoard 12 { tinySpec with magicTiles := fun _ => 40 } tinyEnv 1 24 tiny
      = false := by decide

/-- **6 · NUMBER OF FACTORIES.** -/
theorem tiny_factory_count_bites :
    admitCompiled { tinyBoard with factoryCount := 0 } 12 tinySpec tinyEnv 1 24 tiny
      = false := by decide

/-- **7 · FLOOR SIZE.** -/
theorem tiny_floor_bites :
    admitCompiled { tinyBoard with maxCells := 3 } 12 tinySpec tinyEnv 1 24 tiny = false := by
  decide

/-- **8 · CODE RATE.**  The checks-per-block figure is a parameter of the CODE: a code presenting
more checks per block is refused on the same machine running the same program.  This is the axis
that was previously a hand-typed constant. -/
theorem tiny_code_rate_bites :
    admitCompiled tinyBoard 13 tinySpec tinyEnv 1 24 tiny = false := by decide

set_option maxRecDepth 40000 in
/-- **9 · BOARD PATCH CAPACITY.**  Previously decoration — `Syscall.admit` never reads it. -/
theorem tiny_maxPatches_bites :
    admitCompiled { tinyBoard with maxPatches := 3 } 12 tinySpec tinyEnv 1 24 tiny = false := by
  decide

set_option maxRecDepth 100000 in
/-- **★★★ AND THE MACHINE CHOOSES BETWEEN COMPILED CIRCUITS.**  Same board, same spec, same
deadline: three teleportations run, thirty do not.  The system model restricts which compiled
programs are allowed — the direction that makes an admission layer worth having. -/
theorem board_chooses_between_compiled_circuits :
    admitCompiled tinyBoard 12 tinySpec tinyEnv 1 24 tiny = true
    ∧ admitCompiled tinyBoard 12 tinySpec tinyEnv 1 24
        (Board.compileB tinyRegs tinyLayout (.lit 2)
          (.forRange "i" (.lit 0) (.lit 30) (.stmt (.magicT (.lit 0) (.lit 1))))) = false := by
  refine ⟨tiny_admitted, by decide⟩

set_option maxRecDepth 40000 in
/-- **★★ AND A WIDER REGISTER IS REFUSED ON THE DECODER AXIS** — same program shape, more addressed
logical patches, so more checks per round.  The register width now genuinely gates admission. -/
theorem wider_register_is_refused :
    admitCompiled tinyBoard 12 tinySpec tinyEnv 1 24
      (Board.compileB { tinyRegs with count := .lit 5 } tinyLayout (.lit 2) tinySource)
      = false := by decide

/-! ## §7. THE GATE. -/

#verify_clean compileK_touchesBoard
#verify_clean magic_eq_merges
#verify_clean shorI_is_magic_only
#verify_clean shor_magic_grounded
#verify_clean loweredShor_runs
#verify_clean loweredShor_board
#verify_clean rsa_regWidth
#verify_clean rsaEnv_W
#verify_clean rsa_magic
#verify_clean rsa_checks
#verify_clean rsa_code_shape
#verify_clean rsa_admitted_implies_magic
#verify_clean rsa_admitted_implies_decoder
#verify_clean rsa_admitted_implies_deadline
#verify_clean rsa_hours_lower_bound
#verify_clean rsa_admitted_implies_qubits
#verify_clean rsa_admitted_implies_patches
#verify_clean qubits_agree_with_the_extraction_register
#verify_clean tiny_maxPatches_bites
#verify_clean rsa_banked_implies_decoder
#verify_clean rsa_banked_implies_qubits
#verify_clean rsa_banked_implies_patches
#verify_clean banking_the_factory_costs
#verify_clean circuitTLowerBound_val
#verify_clean schedule_underprovisions_magic
#verify_clean faithful_schedule_needs_more
#verify_clean tiny_runs
#verify_clean tinySpec_ok
#verify_clean tiny_columns
#verify_clean tiny_admitted
#verify_clean tiny_decoder_bandwidth_bites
#verify_clean tiny_decode_latency_bites
#verify_clean tiny_magic_latency_bites
#verify_clean tiny_routing_latency_bites
#verify_clean tiny_factory_tiles_bites
#verify_clean tiny_factory_count_bites
#verify_clean tiny_floor_bites
#verify_clean tiny_code_rate_bites
#verify_clean board_chooses_between_compiled_circuits
#verify_clean wider_register_is_refused

end FormalRV.Audit.CainXu2026.CH
