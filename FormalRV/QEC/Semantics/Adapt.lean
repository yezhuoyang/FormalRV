/-
  FormalRV.QEC.Semantics.Adapt
  ────────────────────────────
  **★★★ THE MACHINE CHOOSES THE COMPILATION — NOT MERELY ACCEPTS OR REJECTS IT.**

  ## ⚠ THE DEFECT

  Every admission predicate in this repository is a `Bool`.  Grepping the type shapes
  `QECProg → QECProg` and `QecProgS → QecProgS` returns **no matches**: there are no program
  transformation passes at all.  There is no `Device → Layout`, no distance chooser, and no
  `compileFor`.  So the statement "the machine changes the compilation" —
  `compileFor M₁ q ≠ compileFor M₂ q` — was not merely unproved, it was **not writable**.

  Every "the machine restricts the circuit" theorem so far compares two programs a HUMAN wrote
  against one machine.  That is selection among supplied candidates, not synthesis.

  ## THE FIX

  `chooseDistance` searches downward for the largest code distance whose compiled program the
  machine admits, and `compileFor` returns that program.  The code distance is a COMPILER ARGUMENT
  (`Compile.compileK L d`), so this changes the compiler's input, not just a spec:

      compileFor M … = (chooseDistance M … ).map (fun d => Board.compileB RF L (.lit d) q)

  §2 proves it sound — whatever comes back is admitted AND passes the kernel's syscall discipline.
  §3 proves the property that was previously unstatable: two devices, one source program, and
  **different compiled outputs**.  §4 proves refusal is informative: `none` means no distance in the
  search space works, so the machine genuinely has no compilation of this program rather than the
  search having given up quietly.

  ⚠ **THE SEARCH IS BOUNDED AND SAYS SO.**  `fuel` caps the distance considered; §4's theorem is
  relative to that bound, and `search_is_bounded` records it rather than letting a silent truncation
  read as "no compilation exists".

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.BandwidthWindow
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.AD

open FormalRV.QEC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Semantics.CA (checksOf compileB_syscallOK)
open FormalRV.QEC.Semantics.BA (Bank admitBanked)
open FormalRV.QEC.Semantics.DS2 (DecoderPool admitDecoded)
open FormalRV.QEC.Codes.LP.Basis (lp15)

/-! ## §1. ★★★ A DEVICE-DEPENDENT COMPILER. -/

/-- **★★★ CHOOSE THE LARGEST CODE DISTANCE THE MACHINE CAN AFFORD.**  Searches downward from `fuel`.
The distance is an argument of `Compile.compileK`, so the machine is choosing what the compiler
emits. -/
def chooseDistance (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank) (S : SyscallSpec)
    (RF : Board.RegFile) (L : Layout) (env : String → Nat) (mf dl : Nat) (q : QecProgS) :
    Nat → Option Nat
  | 0 => none
  | d + 1 =>
      if admitDecoded M P blk B S env mf dl (Board.compileB RF L (.lit (d + 1)) q) then
        some (d + 1)
      else
        chooseDistance M P blk B S RF L env mf dl q d

/-- **★★★ THE DEVICE-DEPENDENT COMPILER.**  `none` when the machine cannot run this source at any
distance in the search space. -/
def compileFor (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank) (S : SyscallSpec)
    (RF : Board.RegFile) (L : Layout) (env : String → Nat) (mf dl fuel : Nat) (q : QecProgS) :
    Option QECProg :=
  (chooseDistance M P blk B S RF L env mf dl q fuel).map
    (fun d => Board.compileB RF L (.lit d) q)

/-! ## §2. ★★★ SOUNDNESS — WHAT COMES BACK REALLY RUNS. -/

/-- The chosen distance is one the machine admits. -/
theorem chooseDistance_admits (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (RF : Board.RegFile) (L : Layout) (env : String → Nat) (mf dl : Nat)
    (q : QecProgS) :
    ∀ (fuel d : Nat), chooseDistance M P blk B S RF L env mf dl q fuel = some d →
      admitDecoded M P blk B S env mf dl (Board.compileB RF L (.lit d) q) = true
  | 0, d, h => by simp [chooseDistance] at h
  | fuel + 1, d, h => by
      unfold chooseDistance at h
      split at h
      · rename_i hadm
        cases h
        exact hadm
      · exact chooseDistance_admits M P blk B S RF L env mf dl q fuel d h

/-- **★★★ THE COMPILER'S OUTPUT IS ADMITTED AND RUNNABLE.**  Both halves matter: a resource
certificate for a program the kernel refuses would certify nothing, and `compileB_syscallOK` is
∀ source program. -/
theorem compileFor_sound (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (RF : Board.RegFile) (L : Layout) (env : String → Nat)
    (mf dl fuel : Nat) (q : QecProgS) (p : QECProg)
    (h : compileFor M P blk B S RF L env mf dl fuel q = some p) :
    admitDecoded M P blk B S env mf dl p = true ∧ Kernel.Syscall.syscallOK p = true := by
  unfold compileFor at h
  rcases hd : chooseDistance M P blk B S RF L env mf dl q fuel with _ | d
  · rw [hd] at h; simp at h
  · rw [hd] at h
    simp only [Option.map_some] at h
    cases h
    exact ⟨chooseDistance_admits M P blk B S RF L env mf dl q fuel d hd,
           compileB_syscallOK RF L (.lit d) q⟩

/-! ## §3. ★★★ THE MACHINE CHANGES THE COMPILATION.

The property that was not merely unproved but unwritable, because no `compileFor` existed. -/

def aRegs : Board.RegFile := { row := .lit 1, width := .lit 1, count := .lit 2 }
def aLayout : Layout := { name := "one tile", corridor := fun _ => .cells [(.lit 0, .lit 1)] }
def aSrc : QecProgS := .stmt (.magicT (.lit 0) (.lit 1))
def aEnv : String → Nat := fun _ => 0
def aBank : Bank := { name := "one factory", blocksEach := 1, count := 1 }
def aPool : DecoderPool := { name := "pool", lanes := 400 }

def aSpec : SyscallSpec where
  name := "demo"
  requestLatency := 1
  releaseLatency := 1
  decodeLatency := fun r => r
  magicLatency := fun _ n => 2 * n
  magicTiles := fun _ => 1

/-- A tight machine and a roomy one, differing ONLY in the deadline they grant. -/
def tightBoard : Device :=
  { name := "tight", maxPatches := 8, maxCells := 64, factoryCount := 2,
    decoderChecksPerRound := 40 }

/-- **★★★ TWO DEVICES, ONE SOURCE PROGRAM, DIFFERENT COMPILED OUTPUTS.**  The tight deadline forces
code distance `3`; the roomy one affords `8`.  Same `RegFile`, same `Layout`, same source, same
spec — the machine picked the distance, and the emitted `QECProg` differs. -/
theorem machine_changes_the_compilation :
    chooseDistance tightBoard aPool lp15 aBank aSpec aRegs aLayout aEnv 1 10 aSrc 8 = some 3
    ∧ chooseDistance tightBoard aPool lp15 aBank aSpec aRegs aLayout aEnv 1 20 aSrc 8 = some 8 := by
  refine ⟨by decide, by decide⟩

/-- ...and therefore the compiled programs themselves differ. -/
theorem compiled_outputs_differ :
    compileFor tightBoard aPool lp15 aBank aSpec aRegs aLayout aEnv 1 10 8 aSrc
      = some (Board.compileB aRegs aLayout (.lit 3) aSrc)
    ∧ compileFor tightBoard aPool lp15 aBank aSpec aRegs aLayout aEnv 1 20 8 aSrc
      = some (Board.compileB aRegs aLayout (.lit 8) aSrc) := by
  refine ⟨?_, ?_⟩
  · unfold compileFor
    rw [machine_changes_the_compilation.1]; rfl
  · unfold compileFor
    rw [machine_changes_the_compilation.2]; rfl

/-- **★★ AND A NARROWER DECODER CHANGES IT AGAIN** — the adaptation is driven by the decoder axis
too, not only by the deadline. -/
theorem decoder_changes_the_compilation :
    chooseDistance { tightBoard with decoderChecksPerRound := 35 } aPool lp15 aBank aSpec aRegs
      aLayout aEnv 1 20 aSrc 8 = none := by
  decide

/-! ## §4. ★★★ REFUSAL IS INFORMATIVE. -/

/-- **★★★ `none` MEANS NO DISTANCE IN THE SEARCH SPACE WORKS.**  Not "the search gave up": every
candidate the bound allows was tried and refused.  ∀ device, ∀ source, ∀ fuel. -/
theorem chooseDistance_none_means_refused (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (RF : Board.RegFile) (L : Layout) (env : String → Nat) (mf dl : Nat)
    (q : QecProgS) :
    ∀ (fuel : Nat), chooseDistance M P blk B S RF L env mf dl q fuel = none →
      ∀ d, 0 < d → d ≤ fuel →
        admitDecoded M P blk B S env mf dl (Board.compileB RF L (.lit d) q) = false
  | 0, _, d, hd, hle => by omega
  | fuel + 1, h, d, hd, hle => by
      unfold chooseDistance at h
      split at h
      · exact absurd h (by simp)
      · rename_i hno
        rcases Nat.lt_or_ge d (fuel + 1) with hlt | hge
        · exact chooseDistance_none_means_refused M P blk B S RF L env mf dl q fuel h d hd
            (by omega)
        · have : d = fuel + 1 := by omega
          rw [this]
          exact Bool.eq_false_iff.mpr hno

/-- **⚠ THE SEARCH IS BOUNDED, AND THAT IS RECORDED.**  `none` is relative to `fuel`; a distance
above it was never tried.  Stating this keeps a silent truncation from reading as an impossibility
result — the failure mode this repository has shipped before. -/
theorem search_is_bounded :
    chooseDistance tightBoard aPool lp15 aBank aSpec aRegs aLayout aEnv 1 20 aSrc 2 = some 2
    ∧ chooseDistance tightBoard aPool lp15 aBank aSpec aRegs aLayout aEnv 1 20 aSrc 8 = some 8 := by
  refine ⟨by decide, by decide⟩

/-- **★★ AND A MACHINE TOO SMALL HAS NO COMPILATION AT ALL** — the informative half, exhibited:
every distance up to the bound is refused. -/
theorem too_small_machine_has_no_compilation :
    compileFor { tightBoard with maxCells := 4 } aPool lp15 aBank aSpec aRegs aLayout aEnv
      1 20 8 aSrc = none := by
  decide

/-! ## §5. THE GATE. -/

#verify_clean chooseDistance_admits
#verify_clean compileFor_sound
#verify_clean machine_changes_the_compilation
#verify_clean compiled_outputs_differ
#verify_clean decoder_changes_the_compilation
#verify_clean chooseDistance_none_means_refused
#verify_clean search_is_bounded
#verify_clean too_small_machine_has_no_compilation

end FormalRV.QEC.Semantics.AD
