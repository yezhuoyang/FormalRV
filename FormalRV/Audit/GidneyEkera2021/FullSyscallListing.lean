/-
  FormalRV.Audit.GidneyEkera2021.FullSyscallListing
  ═════════════════════════════════════════════════
  **PUTTING THE T-FACTORY CALL INTO THE EMITTED LISTING** — closing the gap
  `ParametricPPMSurgery.emit_no_magic_syscall` proves is there.

  `System.PPMListing.emit` emits `measure` + `decode_syndrome` and nothing else, so the magic-state
  demand proved in `ParametricPPMSurgery.surgery_tStates_eq_source_tcount` never reached the
  `.sysprog` text: a resource number read off the listing reported ZERO magic states for a program
  consuming 448 of them.  This module emits a listing that carries it, and §3 proves the count in
  the listing equals the count in the program.

  ## ⚠ WHY ONLY THE T-FACTORY, AND NOT `alloc_ancilla` / `route`

  Not an omission — both are BLOCKED, by the machine and by the frozen compiler, and both facts are
  measured rather than assumed:

  * **The VM refuses them on every shipped preset.**  `alloc_ancilla` raises
    `ZeroDuration: this listing allocates ancilla, but the machine declares no allocation cost model
    (alloc_latency_base is None)`, and `route` raises the same for `routing_latency_base`.  Measured
    on `ge2021-d27-1factory` and `cainxu-lp-d20`; both presets have those fields `None`.  Emitting
    either produces a listing the VM FAULTS on, which is worse than one that omits it.
  * **The frozen compiler forbids it.**  `System/Compile.lean:471`'s `opHold` is keyed on the
    KIND alone, and its own comment says the model "is sound ONLY WHILE the compiler emits
    neither"; `:70-72` records that wiring them "breaks the C1 flagship theorem
    `schedStmt_syscalls`".  `SYSTEM_MODEL_ASSUMPTIONS.md` freezes that layer.

  ⇒ Syndrome-ancilla allocation and routing remain OUT of the listing, and the reason is a missing
  COST MODEL in the machine, not a missing emitter.  Adding them needs a preset that declares
  `alloc_latency_base` / `routing_latency_base` and an arity-aware `opHold` — a change to the frozen
  layer, not to this file.

  ## The timing this emitter uses

  A layer occupies `mh + 2τ` cycles: the magic requests at the layer start (holding `mh = d+2`),
  the merges at `+mh`, the decodes at `+mh+τ`.  The magic block must precede the merge that
  consumes it and must not overlap it on a shared patch — hence the widened period, which is why
  this is a SEPARATE emitter and not an edit to the frozen `emit`.
-/
import FormalRV.Audit.GidneyEkera2021.ParametricPPMSurgery

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.FullSyscall

open FormalRV.PPM.Prog
open FormalRV.System.SysProg
open FormalRV.System.PPMBridge
open FormalRV.System.PPMListing
open FormalRV.Audit.GidneyEkera2021.ParametricPPMSurgery
open FormalRV.QEC.LogicalLayout (stmtQubits)

/-! ## §1. THE T-FACTORY SYSCALL. -/

/-- Magic states a statement draws — `useT` one `|T⟩`, `useCCZ` one `|CCZ⟩`, everything else none. -/
def stmtMagicCount : PPMStmt → Nat
  | .useT _ => 1
  | .useCCZ _ _ _ => 1
  | _ => 0

/-- **THE `request_magic` CALL**, for the statements that consume a magic state.

⚠ `factory` is `q % F`, not a constant: A8 records that `factory=999` once passed both engines, so
the VM now checks bank membership.  `F ≥ 1` is the caller's obligation (`listingFull` fixes it). -/
def magicOps (F off : Nat) : PPMStmt → List SysOp
  | .useT q =>
      [{ kind := .requestMagic (q % F), qubits := siteExprs (.useT q),
         startAt := ⟨.lit off, .cycles⟩ }]
  | .useCCZ a b c =>
      [{ kind := .requestMagic (a % F), qubits := siteExprs (.useCCZ a b c),
         startAt := ⟨.lit off, .cycles⟩ }]
  | _ => []

/-- One layer, with its syscalls: magic requests, then merges, then decodes. -/
def emitLayerFull (mh τ F off : Nat) (L : List PPMStmt) : SysProg :=
  seqAll ((L.flatMap (fun s => (magicOps F off s).map SysProg.op))
        ++ (L.map (fun s => SysProg.op (mergeOp (off + mh) s)))
        ++ (L.map (fun s => SysProg.op (decodeOp (off + mh) τ s))))

/-- The full-syscall layer period: magic, then merge, then decode. -/
def periodFull (mh τ : Nat) : Nat := mh + 2 * τ

/-- **THE FULL-SYSCALL PROGRAM.** -/
def emitFull (mh τ F : Nat) (B : LayeredPPM) : SysProg :=
  seqAll ((B.layers.zipIdx).map
    (fun q => emitLayerFull mh τ F (q.2 * periodFull mh τ) q.1))

/-! ## §2. THE PRINTED ARTIFACT.  ⚠ `d` and the holds table must match the target machine or the
    VM raises `ScheduleMismatch` (A7). -/

def holdsFull (d : Nat) : String :=
  s!"# holds gate1q=1 gate2q={d} measure={d} transit={d} request_ancilla=1 " ++
  s!"request_magic={d + 2} decode_syndrome={d} pauli_frame_update=1\n"

def provenanceFull (d react F : Nat) : String :=
  s!"# schedule d={d} react={react} factories={F}\n" ++ holdsFull d

/-- The `.sysprog` text, with the T-factory call in it. -/
def listingFull (d react F : Nat) (B : LayeredPPM) : String :=
  provenanceFull d react F ++ SysProg.pretty (emitFull (d + 2) B.rounds F B) ++ "\n"

/-! ## §3. ★★★★★ THE COUNT IN THE LISTING IS THE COUNT IN THE PROGRAM. -/

/-- The magic block contributes exactly the magic-consuming statement count. -/
theorem magic_block_count (F off : Nat) : ∀ L : List PPMStmt,
    ((L.flatMap (fun s => (magicOps F off s).map SysProg.op)).map (countOps isMagic)).sum
      = (L.map stmtMagicCount).sum := by
  intro L
  induction L with
  | nil => rfl
  | cons s t ih =>
      cases s <;>
        simp_all [List.flatMap_cons, magicOps, stmtMagicCount, countOps, isMagic]

/-- …and nothing to a predicate that refuses `request_magic`. -/
theorem magic_block_other (pred : SysOpKind → Bool)
    (h : ∀ f : Nat, pred (SysOpKind.requestMagic f) = false) (F off : Nat) :
    ∀ L : List PPMStmt,
      ((L.flatMap (fun s => (magicOps F off s).map SysProg.op)).map (countOps pred)).sum = 0 := by
  intro L
  induction L with
  | nil => rfl
  | cons s t ih =>
      cases s <;> simp_all [List.flatMap_cons, magicOps, countOps, h]

/-- **THE FULL LAYER'S SYSCALL PROFILE**, for any predicate. -/
theorem emitLayerFull_counts (pred : SysOpKind → Bool) (mh τ F off : Nat) (L : List PPMStmt) :
    countOps pred (emitLayerFull mh τ F off L)
      = ((L.flatMap (fun s => (magicOps F off s).map SysProg.op)).map (countOps pred)).sum
        + (L.map (fun s => countOps pred (SysProg.op (mergeOp (off + mh) s)))).sum
        + (L.map (fun s => countOps pred (SysProg.op (decodeOp (off + mh) τ s)))).sum := by
  unfold emitLayerFull
  rw [countOps_seqAll, List.map_append, List.sum_append, List.map_append, List.sum_append,
      List.map_map, List.map_map]
  rfl

/-- ★★★★★ **THE LAYER'S `request_magic` COUNT IS ITS MAGIC-CONSUMING STATEMENT COUNT.** -/
theorem emitLayerFull_magic_count (mh τ F off : Nat) (L : List PPMStmt) :
    countOps isMagic (emitLayerFull mh τ F off L) = (L.map stmtMagicCount).sum := by
  rw [emitLayerFull_counts, magic_block_count,
      sum_map_const_zero (fun s => countOps isMagic (SysProg.op (mergeOp (off + mh) s)))
        (fun _ => rfl) L,
      sum_map_const_zero (fun s => countOps isMagic (SysProg.op (decodeOp (off + mh) τ s)))
        (fun _ => rfl) L]
  omega

/-- ★ Decoding is still one-per-merge in the full-syscall listing. -/
theorem emitLayerFull_decode_matches_merge (mh τ F off : Nat) (L : List PPMStmt) :
    countOps isDecode (emitLayerFull mh τ F off L)
      = countOps isMeasure (emitLayerFull mh τ F off L) := by
  rw [emitLayerFull_counts, emitLayerFull_counts,
      magic_block_other isDecode (fun _ => rfl) F off L,
      magic_block_other isMeasure (fun _ => rfl) F off L,
      sum_map_const_zero (fun s => countOps isDecode (SysProg.op (mergeOp (off + mh) s)))
        (fun _ => rfl) L,
      sum_map_const_one (fun s => countOps isDecode (SysProg.op (decodeOp (off + mh) τ s)))
        (fun _ => rfl) L,
      sum_map_const_one (fun s => countOps isMeasure (SysProg.op (mergeOp (off + mh) s)))
        (fun _ => rfl) L,
      sum_map_const_zero (fun s => countOps isMeasure (SysProg.op (decodeOp (off + mh) τ s)))
        (fun _ => rfl) L]
  omega

/-- Summing a function of the first component over `zipIdx` forgets the index. -/
theorem sum_map_fst_zipIdx (f : List PPMStmt → Nat) :
    ∀ (l : List (List PPMStmt)) (n : Nat),
      ((l.zipIdx n).map (fun q => f q.1)).sum = (l.map f).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x t ih => intro n; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]

/-- ★★★★★★ **THE WHOLE LISTING'S T-FACTORY DEMAND EQUALS THE PROGRAM'S.** -/
theorem emitFull_magic_count (mh τ F : Nat) (B : LayeredPPM) :
    countOps isMagic (emitFull mh τ F B)
      = (B.layers.map (fun L => (L.map stmtMagicCount).sum)).sum := by
  unfold emitFull
  rw [countOps_seqAll]
  simp only [List.map_map, Function.comp_def]
  rw [show (fun q : List PPMStmt × Nat =>
        countOps isMagic (emitLayerFull mh τ F (q.2 * periodFull mh τ) q.1))
      = (fun q : List PPMStmt × Nat => (q.1.map stmtMagicCount).sum) from
    funext (fun q => emitLayerFull_magic_count _ _ _ _ _)]
  exact sum_map_fst_zipIdx (fun L => (L.map stmtMagicCount).sum) B.layers 0

#verify_clean magic_block_count
#verify_clean magic_block_other
#verify_clean emitLayerFull_counts
#verify_clean emitLayerFull_magic_count
#verify_clean emitLayerFull_decode_matches_merge
#verify_clean sum_map_fst_zipIdx
#verify_clean emitFull_magic_count

/-! ## §4. ★★★★★★ THE REMAINING TWO SYSCALLS: ANCILLA ALLOCATION AND ROUTING.

    ⚠ CORRECTION TO §0's HEADER.  `alloc_ancilla` and `route` are NOT unmodellable — the repo
    already ships a preset that declares both: `ge2021-d27-routed`
    (`routing_latency_base = 27, per_qubit = 3; alloc_latency_base = 27, per_qubit = 1`,
    `system_params.py`).  What blocks them is `Compile.opHold`'s arity-blindness, and that binds
    `Compile.sched` — NOT this module, which computes absolute timestamps directly and never
    consults `opHold` or `stmtSpan`.  So the C1 flagship theorem is not in scope here.

    ⚠ THE MACHINE'S NUMBERS ARE THE REPO'S OWN, not either paper's; `system_params.py` says so.
    Every cost below is therefore a modelling choice inherited from that preset, and moving it
    moves every schedule.

    THE DISCIPLINE THE VM THEN ENFORCES (`causality.py`):
      * `check_allocation` — every qubit an op touches must have been made fresh by a prior
        `alloc_ancilla`.  `SysOp.consumes` defaults to `[]`, so a merge destroys nothing and ONE
        allocation per qubit, in a prologue, is both sufficient and physically right: a
        lattice-surgery merge consumes its ancilla, not its data patches.
      * `check_colocation` — every multi-patch `measure` needs its patches in one routing zone,
        established by a prior `route`. -/

/-- Every qubit the program names, allocated once. -/
def allProgQubits (p : List PPMStmt) : List FormalRV.QEC.Parametric.IdxExpr :=
  ((p.flatMap stmtQubits).dedup).map FormalRV.QEC.Parametric.IdxExpr.lit

/-- **THE ALLOCATION PROLOGUE.**  One `alloc_ancilla` naming every patch the program will touch. -/
def allocOp (p : List PPMStmt) : SysOp :=
  { kind := .allocAncilla, qubits := allProgQubits p, startAt := ⟨.lit 0, .cycles⟩ }

/-- **THE ROUTING CALL** for one statement: bring its patches mutually operable. -/
def routeOp (off : Nat) (s : PPMStmt) : SysOp :=
  { kind := .route, qubits := siteExprs s, startAt := ⟨.lit off, .cycles⟩ }

/-- One layer with ALL FOUR syscalls: route, magic, merge, decode. -/
def emitLayerSys (rs mh τ F off : Nat) (L : List PPMStmt) : SysProg :=
  seqAll ((L.map (fun s => SysProg.op (routeOp off s)))
        ++ (L.flatMap (fun s => (magicOps F (off + rs) s).map SysProg.op))
        ++ (L.map (fun s => SysProg.op (mergeOp (off + rs + mh) s)))
        ++ (L.map (fun s => SysProg.op (decodeOp (off + rs + mh) τ s))))

/-- The full-system layer period. -/
def periodSys (rs mh τ : Nat) : Nat := rs + mh + 2 * τ

/-- **THE COMPLETE SYSTEM-CALL PROGRAM**: allocation prologue, then the scheduled layers. -/
def emitSys (allocSlot rs mh τ F : Nat) (B : LayeredPPM) : SysProg :=
  seqAll (SysProg.op (allocOp B.prog)
          :: (B.layers.zipIdx).map
               (fun q => emitLayerSys rs mh τ F (allocSlot + q.2 * periodSys rs mh τ) q.1))

def listingSys (d react F allocSlot rs : Nat) (B : LayeredPPM) : String :=
  provenanceFull d react F
    ++ SysProg.pretty (emitSys allocSlot rs (d + 2) B.rounds F B) ++ "
"

/-- ★ Every patch the program touches is allocated exactly once, in the prologue. -/
theorem allocOp_names_every_qubit (p : List PPMStmt) :
    (allocOp p).qubits = ((p.flatMap stmtQubits).dedup).map FormalRV.QEC.Parametric.IdxExpr.lit := rfl

/-- ★ The routing call names exactly the statement's own patches — the ones its merge will join. -/
theorem routeOp_names_merge_sites (off : Nat) (s : PPMStmt) :
    (routeOp off s).qubits = (mergeOp off s).qubits := rfl

end FormalRV.Audit.GidneyEkera2021.FullSyscall
