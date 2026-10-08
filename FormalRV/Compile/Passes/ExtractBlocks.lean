import FormalRV.Compile.Passes.SurgeryTemplate

/-!
# Extraction over a block list that may exceed the merge (fan-out link, step 1)

`extract_phase` extracts the checks of exactly the merge's parent blocks. The fused fan-out block
extracts every block of its family range, selected or not. This is the same statement for any block
list `bs` whose blocks are in the codespace and whose checks commute with the merged logical `P`.
For blocks inside the merge, the commutation is `Model.Laws.check_commutes`. For the others, it
is the locality law (`Model.Local.check_comm_logical`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.QecSemantics

open Matrix Classical FormalRV.QParamQEC.Syntax FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.QEC.Semantics.Instr FormalRV.PauliRotation
open scoped Kronecker

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **The extraction phase over any block list.** On a measurement branch, every check of `bs`
reads `0`, when the state is in the codespace of `bs` and each check commutes with `P`. -/
theorem extract_phase_blocks (M : Model d) (hM : M.Laws) (P ρ : Matrix d d ℂ)
    (bs : List (String × Nat)) (hcode : M.InCodespace bs ρ)
    (hcomm : ∀ S ∈ bs.flatMap M.checks, S * P = P * S) (y R : Nat) (c : Config) (b : Bool) :
    mix ((Kernel.schedule (extractSchedule (bs.flatMap M.checks) y
        (R * (bs.flatMap M.checks).length))).apply
          (c.with (sourceBranch P ρ b ⊗ₖ plusState))) =
      mix [({ c with syndrome :=
        (clearedSyndrome c.syndrome y (R * (bs.flatMap M.checks).length)) } :
          Config).with (sourceBranch P ρ b ⊗ₖ plusState)] := by
  rw [schedule_fixed, extract_writes]
  intro p hp
  obtain ⟨S, hS, hp1⟩ := extract_member _ y R p hp
  obtain ⟨blk, hblk, hSb⟩ := List.mem_flatMap.mp hS
  have hfix := hcode blk hblk S hSb
  have hstab := source_branch_stabilized P S ρ b hfix.1 hfix.2 (hcomm S hS)
  have hm := parent_measure S (sourceBranch P ρ b) (hM.check_hermitian blk S hSb) hstab.1 hstab.2
  rw [hp1]
  exact ⟨by rw [hm]; rfl, by rw [hm]; rfl⟩

/-- `extract_phase` is the case `bs = parentBlocks t`. -/
theorem extract_phase_of_blocks (M : Model d) (hM : M.Laws) (P ρ : Matrix d d ℂ)
    (t : List GroundFactor) (hP : M.logical t = some P) (hcode : M.InCodespace (parentBlocks t) ρ)
    (y R : Nat) (c : Config) (b : Bool) :
    mix ((Kernel.schedule (extractSchedule ((parentBlocks t).flatMap M.checks) y
        (R * ((parentBlocks t).flatMap M.checks).length))).apply
          (c.with (sourceBranch P ρ b ⊗ₖ plusState))) =
      mix [({ c with syndrome :=
        (clearedSyndrome c.syndrome y (R * ((parentBlocks t).flatMap M.checks).length)) } :
          Config).with (sourceBranch P ρ b ⊗ₖ plusState)] :=
  extract_phase_blocks M hM P ρ _ hcode (hM.check_commutes t P hP) y R c b

end FormalRV.Compile.Passes.QecSemantics
