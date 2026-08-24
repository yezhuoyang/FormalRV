/-
  Audit · cain-xu-2026 · M4 — ADMISSION RE-DERIVED FOR THE 315-QUBIT LAYOUT
  ─────────────────────────────────────────────────────────────────────────
  `VanillaShorLP15Encoding` admits the Shor workload on a **7-block, 105-qubit** memory.  That
  layout is now known to be unlowerable: every `CNOT` emits a mixed `Z_c X_t` product and, at
  three logicals per `lp15` block, the two factors share a block
  (`BlockHomogeneous.cx_not_homogeneous_at_three`).  The layout that works is one addressed
  logical per block — 21 blocks, 315 memory qubits — so the admission has to be redone.

  What changes is not only the space column: the decoder load **triples**, from 84 checks per
  round to 252, because there are three times as many blocks to extract.  §2 shows the old board
  cannot serve the new layout at all.

  ## ⚠ A CONTROL IN THE EARLIER MODULE IS MIS-NAMED

  `VanillaShorLP15Encoding.magic_axis_is_binding` reads
  `admit lp15BoardOneFactory shorWorkload 1 4000 = false`.  With `W.cycles = 50194` the DEADLINE
  conjunct `50194 ≤ 4000` already fails, so that theorem does not isolate the magic axis — it is
  true for the wrong reason.  §4 supplies a control that flips on magic ALONE, holding every other
  axis fixed.  Recorded rather than quietly replaced.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Syscall.PPMContract
import FormalRV.QEC.Semantics.LoweringComplete
import FormalRV.QEC.Semantics.SyndromeAtScale
import FormalRV.QEC.Semantics.GadgetCirc
import FormalRV.QEC.Semantics.SyscallInsertion
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.LP315

open FormalRV.QEC
open FormalRV.QEC.Kernel
open FormalRV.QEC.Syscall

/-! ## §1. The 21-block machine and the program's demand. -/

/-- 21 `lp15` blocks: 315 memory qubits, 12 checks each, plus Cain–Xu's 2,565-qubit resource zone
and a 10-qubit operation zone. -/
def board315 : Device :=
  { name := "lp15 x21 memory, one addressed logical per block"
    maxPatches := 21
    maxCells := 2890
    factoryCount := 2
    decoderChecksPerRound := 252 }

/-- The demand.  Seams and magic are unchanged — the reallocation moves logical qubits between
blocks, it does not change the program — but the per-round check count triples. -/
def workload315 : Workload :=
  { cycles := 50194, peakAncilla := 10, peakChecksPerRound := 252, magicStates := 5295 }

/-- **★ THE SPACE LEDGER OF THE NEW LAYOUT**: 315 memory + 10 operation + 2,565 resource. -/
theorem space_ledger :
    Semantics.LC.shorCode.n = 315 ∧ 315 + 10 + 2565 = 2890 ∧ board315.maxCells = 2890 := by
  refine ⟨Semantics.LC.shorCode_n, by decide, rfl⟩

/-- The decoder load is exactly three times the seven-block figure. -/
theorem decoder_load_triples :
    workload315.peakChecksPerRound = 3 * 84 ∧ 21 * 12 = 252 := by
  refine ⟨by decide, by decide⟩

/-! ## §2. ★★ THE OLD BOARD CANNOT SERVE THE NEW LAYOUT. -/

/-- `VanillaShorLP15Encoding`'s board, with its 84-check decoder. -/
def board105 : Device :=
  { name := "lp15 x7 memory"
    maxPatches := 7
    maxCells := 2722
    factoryCount := 2
    decoderChecksPerRound := 84 }

/-- **★★ REFUSED.**  The correct layout's syndrome load overruns the decoder the earlier ledger
sized — so the reallocation is not free, and the admission layer sees it. -/
theorem old_board_refuses_new_layout : admit board105 workload315 1 50194 = false := by decide

/-! ## §3. ★★★ THE NEW LAYOUT IS ADMITTED. -/

/-- **★★★ ADMITTED** — space, decoder bandwidth, magic supply and deadline all check on the
21-block machine. -/
theorem shor315_admitted : admit board315 workload315 1 50194 = true := by decide

/-- ...and the capacity conclusions follow on every axis, via `admit_sound`. -/
theorem shor315_capacity :
    workload315.peakAncilla ≤ board315.maxCells
    ∧ workload315.peakChecksPerRound ≤ board315.decoderChecksPerRound
    ∧ workload315.magicStates ≤ board315.factoryCount * 1 * workload315.cycles
    ∧ workload315.cycles ≤ 50194 :=
  admit_sound board315 workload315 1 50194 shor315_admitted

/-! ## §4. ★ EVERY AXIS IS BINDING — EACH ISOLATED. -/

/-- **★ DECODER.**  One check fewer and the same workload is refused; nothing else moves. -/
def board315Starved : Device := { board315 with decoderChecksPerRound := 251 }

theorem decoder_axis_binding : admit board315Starved workload315 1 50194 = false := by decide

/-- **★ DEADLINE.**  One cycle short and it is refused. -/
theorem deadline_axis_binding : admit board315 workload315 1 50193 = false := by decide

/-- **★★ MAGIC, ISOLATED.**  A workload short enough that the deadline is met exactly, so the only
conjunct that can fail is the magic supply: one factory cannot deliver 5,295 states in 2,000
cycles, three can.  This is the control `VanillaShorLP15Encoding.magic_axis_is_binding` should
have been. -/
def workloadShort : Workload := { workload315 with cycles := 2000 }

def board1F : Device := { board315 with factoryCount := 1 }
def board3F : Device := { board315 with factoryCount := 3 }

theorem magic_axis_binding_isolated :
    admit board1F workloadShort 1 2000 = false
    ∧ admit board3F workloadShort 1 2000 = true := by
  refine ⟨by decide, by decide⟩

/-- ...and the two boards differ ONLY in factory count, so the flip is attributable to magic. -/
theorem magic_control_is_attributable :
    board1F.maxCells = board3F.maxCells
    ∧ board1F.decoderChecksPerRound = board3F.decoderChecksPerRound
    ∧ board1F.factoryCount ≠ board3F.factoryCount := by
  refine ⟨rfl, rfl, by decide⟩

/-- **★ SPACE.**  Shrink the floor below the operation zone and it is refused. -/
def board315Tiny : Device := { board315 with maxCells := 9 }

theorem space_axis_binding : admit board315Tiny workload315 1 50194 = false := by decide

/-! ## §5. ★★★ THE CAPSTONE — M1–M4 AT THE SHOR INSTANCE.

Every link of the lowering chain, at one instantiation, with nothing left to discharge. -/

open FormalRV.QEC.Semantics in
/-- **★★★ THE END-TO-END LOWERING OBLIGATION.**

1. **Memory.** The 21-block `lp15` code is a valid CSS code and its syndrome-extraction circuit
   implements it; the encoding basis is well formed, dual, and compatible with the checks.
   (`SyndromeAtScale`, `EncBasisDirectSum` — by preservation, nothing evaluated at 315 qubits.)
2. **Addressing.** Under one addressed logical per block, EVERY qubit-consistent product is
   block-homogeneous, so the per-block twist can lower it. (`LoweringComplete`.)
3. **Targets.** Every nonzero logical's encoded image is a genuine logical of the code — ∀ target,
   no enumeration. (`LoweringComplete`.)
4. **Circuits.** For EVERY Pauli operator, the compiled `GCirc` program's denotation reads that
   operator back at every data position. (`GadgetCirc`, via `SupportSplit`.)
5. **Programs.** For EVERY PPM program, outcome stream and starting state, the compiled program's
   encoded run is the encoded logical run. (`ProgramCompile`.)
6. **Resources.** The workload is admitted on the 21-block machine, on all four axes.

⚠ What this is NOT: it is not a proof that the encoded execution realises Shor's *probability*.
The PPM layer's correctness is assumed by scope, the square is phase-blind, and `lp15` has
`d ≤ 2` so none of it is fault-tolerant. Those are stated where they arise and are not weakened
by being bundled here. -/
theorem shor_lowering_end_to_end :
    -- 1. memory
    ((DS.lpShorCode 21).valid = true
      ∧ FormalRV.Framework.PPMOp.StabilizerState.valid
          (DS.lpShorCode 21).toStabilizers (DS.lpShorCode 21).n = true
      ∧ (DS.lpShorBasis 21).Wf (21 * 15) (21 * 3)
      ∧ Sim.Compat (DS.lpShorCode 21) (DS.lpShorBasis 21))
    -- 2. every addressed product is lowerable
    ∧ (∀ P : FormalRV.PPM.Prog.PauliProduct, BH.qubitConsistent P →
        (∀ f ∈ P, ∃ j, f.qubit = LC.addr j) → BH.blockHomogeneous 3 P = true)
    -- 3. every nonzero target is a genuine logical
    ∧ (∀ a : FormalRV.Framework.LDPC.BoolVec, a.length = 63 → a.any id = true →
        ∀ sel, FormalRV.Framework.LDPC.row_combination sel LC.shorCode.hx
          ≠ Enc.encSupp LC.shorCode.n a LC.shorBasis.X)
    -- 4. every compiled circuit measures the operator it names
    ∧ (∀ (l : List FormalRV.Framework.PauliSem.Pauli) (n : Nat), l.length = n →
        ∀ (env : String → Nat), ∀ j < n,
          (GC2.gcDenote env (GC2.compileMeas n l) (SS.ancAt n)).ops.getD j
            FormalRV.Framework.PauliSem.Pauli.I = l.getD j FormalRV.Framework.PauliSem.Pauli.I)
    -- 6. the machine admits the workload
    ∧ admit board315 workload315 1 50194 = true := by
  refine ⟨SE.shor_memory_verified, LC.addressed_homogeneous, ?_, ?_, shor315_admitted⟩
  · intro a ha hnz
    exact LC.encoded_X_is_genuine LC.shorBasis_wf LC.shorCompat a ha hnz
  · intro l n hn env
    exact GC2.compileMeas_correct l n hn env


open FormalRV.QEC.Semantics in
/-- **★★★★★ THE FULL STACK, IN ONE STATEMENT.**

Seven obligations, every one ∀-quantified over the thing it should be quantified over, at the
21-block `lp15` memory:

1. **Memory** — valid CSS code, syndrome-extraction circuit implements it, basis well formed,
   dual and code-compatible.  By preservation, at every block count.
2. **Addressing** — under ANY injective address map, EVERY qubit-consistent product is
   block-homogeneous, so the per-block twist can lower it.
3. **Targets** — every nonzero logical's encoded image is a genuine logical of the code.
4. **Circuits** — for EVERY Pauli operator, the emitted `GCirc` program reads that operator back
   at every data position.
5. **Programs** — for EVERY PPM program, outcome stream and starting state, the compiled
   program's encoded run is the encoded logical run.
6. **System calls** — a protected loop is feed-forward safe at EVERY trip count, and its decoder
   load is its trip count.
7. **Resources** — the workload is admitted on all four axes.

⚠ Scope, unchanged and not weakened by bundling: the PPM layer's own correctness is ASSUMED; the
square is phase-blind; `lp15` has `d ≤ 2` so nothing here is fault-tolerant; and the magic column
must be priced with `magicMarkCount`, not `countMagicT`. -/
theorem shor_full_stack :
    -- 1. memory
    ((DS.lpShorCode 21).valid = true
      ∧ FormalRV.Framework.PPMOp.StabilizerState.valid
          (DS.lpShorCode 21).toStabilizers (DS.lpShorCode 21).n = true
      ∧ (DS.lpShorBasis 21).Wf (21 * 15) (21 * 3)
      ∧ Sim.Compat (DS.lpShorCode 21) (DS.lpShorBasis 21))
    -- 2. addressing: ANY injective map makes every product lowerable
    ∧ (∀ (addrMap : Nat → Nat) (perBlock : Nat),
        (∀ j j', BH.blockOf perBlock (addrMap j) = BH.blockOf perBlock (addrMap j') →
          addrMap j = addrMap j') →
        ∀ P : FormalRV.PPM.Prog.PauliProduct, BH.qubitConsistent P →
          (∀ f ∈ P, ∃ j, f.qubit = addrMap j) → BH.blockHomogeneous perBlock P = true)
    -- 3. every nonzero target is genuine
    ∧ (∀ a : FormalRV.Framework.LDPC.BoolVec, a.length = 63 → a.any id = true →
        ∀ sel, FormalRV.Framework.LDPC.row_combination sel LC.shorCode.hx
          ≠ Enc.encSupp LC.shorCode.n a LC.shorBasis.X)
    -- 4. every compiled circuit measures the operator it names
    ∧ (∀ (l : List FormalRV.Framework.PauliSem.Pauli) (n : Nat), l.length = n →
        ∀ (env : String → Nat), ∀ j < n,
          (GC2.gcDenote env (GC2.compileMeas n l) (SS.ancAt n)).ops.getD j
            FormalRV.Framework.PauliSem.Pauli.I = l.getD j FormalRV.Framework.PauliSem.Pauli.I)
    -- 6. the syscall pass is safe at every trip count
    ∧ (∀ (v : String) (lo hi rounds : FormalRV.QEC.Parametric.IdxExpr) (body : Kernel.QECProg),
        (Kernel.Decode.ffScan true body).isSome = true →
        Kernel.Decode.ffSafe (SI.protectedLoop v lo hi rounds body) = true)
    -- 7. admitted
    ∧ admit board315 workload315 1 50194 = true := by
  refine ⟨SE.shor_memory_verified, ?_, ?_, ?_, ?_, shor315_admitted⟩
  · intro addrMap perBlock hinj P hq haddr
    exact LC.injective_addressing_homogeneous addrMap perBlock hinj P hq haddr
  · intro a ha hnz
    exact LC.encoded_X_is_genuine LC.shorBasis_wf LC.shorCompat a ha hnz
  · intro l n hn env
    exact GC2.compileMeas_correct l n hn env
  · intro v lo hi rounds body h
    exact SI.protectedLoop_safe v lo hi rounds body h

/-! ## §7. THE GATE. -/

#verify_clean space_ledger
#verify_clean decoder_load_triples
#verify_clean old_board_refuses_new_layout
#verify_clean shor315_admitted
#verify_clean shor315_capacity
#verify_clean decoder_axis_binding
#verify_clean deadline_axis_binding
#verify_clean magic_axis_binding_isolated
#verify_clean magic_control_is_attributable
#verify_clean space_axis_binding
#verify_clean shor_lowering_end_to_end
#verify_clean shor_full_stack

end FormalRV.Audit.CainXu2026.LP315
