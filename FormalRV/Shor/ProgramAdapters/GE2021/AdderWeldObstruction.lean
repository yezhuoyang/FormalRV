/-
  FormalRV.Shor.ProgramAdapters.GE2021.AdderWeldObstruction
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE RECORD OF WHY THE MEASURED ADDER'S RELEASE HAD TO CHANGE.**

  ## ✅ STATUS 2026-08-14 — THIS MODULE NOW DESCRIBES A **SUPERSEDED** PROGRAM

  The program HAS BEEN CORRECTED.  `GidneyPrograms.lean` §2's three release cells —
  `gidneyMeasLastRev` / `gidneyMeasInteriorRev` / `gidneyMeasFirstRev` — no longer end in
  `Circ.mz (3i+2)`.  They now end in `measANDNRelease (3i) (3i+1) (3i+2)` (`GidneyPrograms.lean`
  §2.0), which is `MeasuredANDNUncompute.measANDNUncompute` written in `GateLang`: an X-BASIS
  measurement (`H` then `measure`) followed by the conditional Clifford phase fixup
  `X t ⨾ CZ r t ⨾ X t` and the reset `X c`.

  ⚠ **NOTHING BELOW IS DELETED, AND NOTHING BELOW IS STALE.**  Every theorem in this file is stated
  about an ARBITRARY `Com.meas q A B` at abstract `dim` — it never mentioned `GidneyPrograms` and
  does not depend on it.  What changed is the module's ROLE:

    · it WAS a live obstruction — "the shipped program cannot be welded to the physical circuit";
    · it IS a **proved negative control** — the permanent record of what the superseded Z-basis
      release did, and therefore of what the correction bought.  §3 exhibits an admissible pair the
      OLD cell destroyed and the SHIPPED cell keeps.

  A correction whose necessity nobody can still check is a correction on trust.  These theorems are
  that check, and they must stay green.

  ## Why this module exists

  The repo's density-layer results about the measured Gidney adder
  (`Shor/MeasuredAdderCarryPhys.lean`, and `GE2021/MeasuredAdderSuperposition.lean` above it) are all
  about `gidneyAdderMeasuredPhys` — a PHYSICAL `BaseCom` circuit whose carry release is
  `MeasuredANDNUncompute.measANDNUncompute`: an X-BASIS measurement with a `X t; CZ r t; X t` fixup.

  The program USED TO release its carries with `Circ.mz`, which is `measure q q ⨾ cif q (X q)`
  (`GateLang.lean:226`) — a COMPUTATIONAL-BASIS measure-and-reset, with no `H`, no `CZ` and no phase
  fixup at all.  A weld between the two — "the frozen program's density channel equals the physical
  circuit's" — would have closed the biggest structural gap in the semantic column.
  **It is FALSE, and §3 proves it.**

  ⚠ The old cell computed `a+b` correctly on every COMPUTATIONAL-BASIS input and was wrong only on
  superpositions, so no value test, fuzz corpus or gate-count guard could ever have seen it.  That
  is what made a THEOREM necessary here, and what makes this file worth keeping after the fix.

  ## The proof, in one line

  A Z-basis measurement ANNIHILATES an off-diagonal pair whose two branches disagree on the measured
  wire (§1).  Two admissible carry-fire branches CAN disagree there (§2).  The physical release maps
  that same pair to a NONZERO outer product (`measANDNUncompute_outer`).  ⇒ different channels (§3).

  ## What this meant for the programme — and what was done about it

  It was NOT a licence to ignore the frozen program.  It said the structural gap could not be closed
  by proving a weld; it had to be closed by **shipping a corrected release** — exactly as the QROM
  read was handled (`unaryQROMSegCoh`, backed by `measANDUncompute_perfect`).  The ∀-superposition
  ladder a corrected adder release needs already existed
  (`MeasuredANDNUncompute.measANDNUncompute_perfect` / `_coherent`), so the blocker was gone.
  ⇒ 2026-08-14, under explicit owner authorisation to CORRECT THE PROGRAM rather than weaken the
  spec, the three cells were replaced.  `GidneyPrograms.lean`'s regression pins (§5, "REGRESSION PINS
  FOR THE CORRECTED CARRY RELEASE") make the change detectable: the fixup is present at every width,
  no Z-basis `mz` cell survives in the adder, and each counter is shown to fire on the cell it is
  meant to detect.

  ## Relation to the QROM finding

  This is the exact analogue of `QROM/ReleaseDefect.release_hypothesis_fails`, for the adder.  The
  QROM read got a 32-line in-file warning and a corrected twin; the adder got neither, and its defect
  was recorded in prose only (`Arithmetic/MeasuredAdder/MeasuredAdderDef.lean:32-45` states the
  correct physics and says `EGate.mz` is "only the Boolean model").  §3 turned that into a theorem,
  and the theorem is what forced the program change.
-/
import FormalRV.Shor.MeasuredANDNUncompute
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021AdderWeldObstruction

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredANDNUncompute (measANDNUncompute measANDNUncompute_outer)
open Matrix

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ A Z-BASIS MEASUREMENT KILLS A DISAGREEING OFF-DIAGONAL PAIR -/

/-- **★★★★★ ANY `Com.meas` ANNIHILATES AN OFF-DIAGONAL PAIR THAT DISAGREES ON THE MEASURED WIRE.**

Both Kraus terms vanish: the outcome-1 projector kills the `⟨f₂|` side and the outcome-0 projector
kills the `|f₁⟩` side.  Holds for ARBITRARY branch programs — the branches never even run.

⇒ This is the mechanism of decoherence, stated once.  It is what makes a computational-basis release
destructive, and it is independent of the adder. -/
theorem meas_annihilates_disagreeing_offdiagonal {dim : Nat} (q : Nat) (hq : q < dim)
    (A B : BaseCom dim) (f₁ f₂ : Nat → Bool)
    (h₁ : f₁ q = true) (h₂ : f₂ q = false) :
    c_eval (Com.meas q A B) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = 0 := by
  show c_eval A (proj q dim true * (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        * (proj q dim true).conjTranspose)
      + c_eval B (proj q dim false * (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        * (proj q dim false).conjTranspose) = 0
  -- outcome 1: the `⟨f₂|` side is annihilated.
  have t1 : proj q dim true * (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      * (proj q dim true).conjTranspose = 0 := by
    have hkill : (proj q dim true * f_to_vec dim f₂) = 0 := by
      rw [proj_true_on_f_to_vec dim q hq, if_neg (by rw [h₂]; simp)]
    have hadj : (f_to_vec dim f₂)ᴴ * (proj q dim true).conjTranspose = 0 := by
      rw [← Matrix.conjTranspose_mul, hkill, Matrix.conjTranspose_zero]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hadj]
    simp
  -- outcome 0: the `|f₁⟩` side is annihilated.
  have t0 : proj q dim false * (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      * (proj q dim false).conjTranspose = 0 := by
    have hkill : (proj q dim false * f_to_vec dim f₁) = 0 := by
      rw [proj_false_on_f_to_vec dim q hq, if_pos h₁]
    rw [← Matrix.mul_assoc, hkill]
    simp
  rw [t1, t0, c_eval_zero, c_eval_zero, add_zero]

/-! ## §2. TWO ADMISSIBLE CARRY-FIRE BRANCHES THAT DISAGREE ON THE CARRY

At fire time each Gidney carry holds `read ∧ ¬target` (`MeasuredAdderDef.lean:32-45`, and
`Gidney.post_forward_final_cx_invariant`).  That constraint does NOT pin the carry across branches. -/

/-- Branch 1: `read = 1`, `target = 0`, so the carry fires to `1`. -/
def br1 (r t c : Nat) : Nat → Bool :=
  fun q => if q = r then true else if q = t then false else if q = c then true else false

/-- Branch 2: `read = 0`, `target = 0`, so the carry stays `0`. -/
def br2 (r t c : Nat) : Nat → Bool :=
  fun q => if q = r then false else if q = t then false else if q = c then false else false

/-- ⚠★★★★ **Both branches satisfy the ANDN carry constraint, and they DISAGREE on the carry.**

⇒ The physical release's own hypothesis class contains a pair the frozen release cannot survive. -/
theorem branches_admissible_and_disagree (r t c : Nat)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c) :
    (br1 r t c c = ((br1 r t c r) && !(br1 r t c t)))
    ∧ (br2 r t c c = ((br2 r t c r) && !(br2 r t c t)))
    ∧ br1 r t c c = true ∧ br2 r t c c = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [br1, br2, htc, Ne.symm hrt, Ne.symm hrc, Ne.symm htc]

/-! ## §3. ⚠★★★★★ THE OBSTRUCTION -/

/-- **⚠★★★★★ THE SUPERSEDED Z-BASIS RELEASE AND THE PHYSICAL X-BASIS RELEASE ARE DIFFERENT
CHANNELS.**  (Name kept for the citations in `FormalRV/QParamSpec/MeasAdder.lean:44` and
`Seam/MeasuredEndToEnd.lean:311`; "frozen" here means the release the program carried BEFORE
2026-08-14, not the one it ships now.)

On the admissible pair of §2 that release — whose lowering begins with `Com.meas` on the carry wire —
gives `0`, while the physical `measANDNUncompute` gives the (nonzero) outer product of the two
cleaned branches.

⇒ **No weld from the OLD measured adder to `gidneyAdderMeasuredPhys` existed**, on the density rail
or any other faithful rail.  The structural gap could not be closed by proving an equivalence; it had
to be closed by shipping a corrected release, the way `unaryQROMSegCoh` was shipped for the QROM
read — and as of 2026-08-14 that is what the program does.

⚠ Note what is and is not shown: this exhibits ONE pair on which the two channels differ.  That is
exactly what refutes a weld — a weld would have to hold on every state. -/
theorem frozen_release_differs_from_physical (dim r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c)
    (A B : BaseCom dim) :
    c_eval (Com.meas c A B)
        (f_to_vec dim (br1 r t c) * (f_to_vec dim (br2 r t c))ᴴ) = 0
    ∧ c_eval (measANDNUncompute dim r t c)
        (f_to_vec dim (br1 r t c) * (f_to_vec dim (br2 r t c))ᴴ)
      = f_to_vec dim (update (br1 r t c) c false)
        * (f_to_vec dim (update (br2 r t c) c false))ᴴ := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := branches_admissible_and_disagree r t c hrt hrc htc
  exact ⟨meas_annihilates_disagreeing_offdiagonal c hc A B _ _ hb1 hb2,
    measANDNUncompute_outer r t c hr ht hc hrt hrc htc _ _ ha1 ha2⟩

/-- ⚠★★★★ **…and the physical output really is NONZERO**, so §3's two sides genuinely differ rather
than both being `0`.

A basis outer product `|g₁⟩⟨g₂|` has entry `1` at `(funbool_to_nat g₁, funbool_to_nat g₂)`.
⇒ The frozen release destroys a coherence the physical release keeps. -/
theorem basis_outer_ne_zero (dim : Nat) (g₁ g₂ : Nat → Bool) :
    f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ ≠ 0 := by
  intro h
  have hk := congrFun (congrFun h ⟨funbool_to_nat dim g₁, funbool_to_nat_lt dim g₁⟩)
    ⟨funbool_to_nat dim g₂, funbool_to_nat_lt dim g₂⟩
  rw [Matrix.mul_apply] at hk
  simp only [Fin.sum_univ_one, Matrix.conjTranspose_apply,
    f_to_vec_apply_eq dim g₁ ⟨funbool_to_nat dim g₁, funbool_to_nat_lt dim g₁⟩ 0 rfl,
    f_to_vec_apply_eq dim g₂ ⟨funbool_to_nat dim g₂, funbool_to_nat_lt dim g₂⟩ 0 rfl] at hk
  simp at hk

/-- **⚠★★★★★ THEREFORE NO WELD EXISTS** — for the SUPERSEDED release.

If the old release's channel equalled the physical one, the admissible pair of §2 would force a
nonzero basis outer product to be `0`.  ⇒ The structural gap between the Z-basis measured adder and
`gidneyAdderMeasuredPhys` was not a missing proof: it was a genuine difference between two circuits,
closable only by CHANGING the program — which is what was done on 2026-08-14
(`GidneyPrograms.lean` §2.0 `measANDNRelease`).  This theorem is the record of why. -/
theorem no_weld_exists (dim r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c) (A B : BaseCom dim)
    (hweld : c_eval (Com.meas c A B)
        (f_to_vec dim (br1 r t c) * (f_to_vec dim (br2 r t c))ᴴ)
      = c_eval (measANDNUncompute dim r t c)
        (f_to_vec dim (br1 r t c) * (f_to_vec dim (br2 r t c))ᴴ)) : False := by
  obtain ⟨hzero, hphys⟩ :=
    frozen_release_differs_from_physical dim r t c hr ht hc hrt hrc htc A B
  rw [hzero, hphys] at hweld
  exact basis_outer_ne_zero dim (update (br1 r t c) c false) (update (br2 r t c) c false)
    hweld.symm

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderWeldObstruction.meas_annihilates_disagreeing_offdiagonal
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderWeldObstruction.branches_admissible_and_disagree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderWeldObstruction.frozen_release_differs_from_physical
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderWeldObstruction.basis_outer_ne_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderWeldObstruction.no_weld_exists

end

end FormalRV.Shor.ProgramAdapters.GE2021AdderWeldObstruction
