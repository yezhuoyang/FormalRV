/-
  FormalRV.QEC.Semantics.SyscallInsertion
  ───────────────────────────────────────
  **★★★ THE SYSTEM CALLS, INSERTED CORRECTLY — BY CONSTRUCTION, AT EVERY TRIP COUNT.**

  `Kernel/DecodeColumn` gave the decoder a protocol: a feed-forward may not read syndrome that has
  not been decoded (`ffSafe`), and showed four attributable controls including
  `loopFF_refused` — a loop whose body feeds forward without decoding is REJECTED.

  What it did not give is the pass that fixes that.  This module supplies it:

      protectedRound r body  =  extract r ; decode r ; body
      protectedLoop v lo hi r body  =  forRange v lo hi (protectedRound r body)

  and proves the loop is `ffSafe` **at every trip count**, for every body that does not itself
  re-extract.  That is what "the system calls are inserted correctly" means for a PARAMETRIC
  program: not a checked instance, but a theorem about the shape, ∀ bounds.

  ★ The insertion is also what makes the resource columns non-zero: `progDecodes` of a protected
  loop is its trip count, which is the number the decoder-bandwidth axis of
  `PPMContract.admit` consumes.

  ## ⚠⚠ CORRECTION — THIS PASS EMITS PROGRAMS THE KERNEL REFUSES

  `protectedRound` puts `extract` FIRST, before any seam is open.  `Syscall.stmtScan`'s extract arm
  returns `none` unless `σ.merging`, and the dynamic guard `canExtract` agrees, so
  `syscallOK (protectedRound r body) = false` for EVERY body — the shape is un-runnable, and the
  `ffSafe` theorems below establish only the weakest of the kernel's three scans.  The correct order
  is the compiler's own (`Compile.surgeryBlock`): request ; merge ; extract ; split ; release ;
  decode.  Use `QEC.Semantics.CompiledAdmission.compileK_syscallOK`, which proves the discipline
  ∀ source program, and see `CompiledAdmission.protected_round_shape_is_refused` for the
  attributable control.

  ## ⚠ WHAT `ffSafe` DOES AND DOES NOT SEE

  It is an ORDERING discipline: decode-before-use.  It does not model decoder accuracy, and it
  does not know that an `extract` must precede a `decode` for that decode to mean anything —
  §4 makes that limit explicit with a control rather than leaving it implied.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.DecodeColumn
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.SI

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Decode

/-! ## §1. ★ THE PASS. -/

/-- **ONE PROTECTED ROUND**: extract the syndrome, decode it, then run the body.  Any feed-forward
in `body` is therefore reading decoded syndrome. -/
def protectedRound (rounds : IdxExpr) (body : QECProg) : QECProg :=
  .seq (.stmt (.extract rounds)) (.seq (.stmt (.decode rounds)) body)

/-- **THE PROTECTED LOOP** — the parametric shape a real schedule has: one protected round per
trip, with symbolic bounds. -/
def protectedLoop (v : String) (lo hi rounds : IdxExpr) (body : QECProg) : QECProg :=
  .forRange v lo hi (protectedRound rounds body)

/-! ## §2. ★★★ SAFETY, BY CONSTRUCTION. -/

/-- The scan of a protected round always reaches the body in the DECODED state, whatever state it
started in — the `extract` clears the flag and the `decode` sets it again. -/
theorem ffScan_protectedRound (d : Bool) (rounds : IdxExpr) (body : QECProg) :
    ffScan d (protectedRound rounds body) = ffScan true body := rfl

/-- **★★ ONE ROUND IS SAFE** whenever its body is safe from the decoded state. -/
theorem protectedRound_safe (rounds : IdxExpr) (body : QECProg)
    (h : (ffScan true body).isSome = true) :
    ffSafe (protectedRound rounds body) = true := by
  unfold ffSafe
  rw [ffScan_protectedRound]
  exact h

/-- **★★★ AND THE LOOP IS SAFE AT EVERY TRIP COUNT.**  `ffScan`'s `forRange` arm deliberately
starts the body from the UNDECODED state — it does not assume a previous trip ran — so a loop is
safe exactly when one round is.  Parametric in the bounds: no instance is checked. -/
theorem protectedLoop_safe (v : String) (lo hi rounds : IdxExpr) (body : QECProg)
    (h : (ffScan true body).isSome = true) :
    ffSafe (protectedLoop v lo hi rounds body) = true := by
  unfold ffSafe protectedLoop
  show (match ffScan false (protectedRound rounds body) with
        | none => none | some e => some e).isSome = true
  rw [ffScan_protectedRound]
  cases hb : ffScan true body with
  | none => rw [hb] at h; simp at h
  | some _ => rfl

/-- A body of pure merges is safe from the decoded state — the common case, and what makes
`protectedLoop_safe`'s hypothesis discharge in practice. -/
theorem merge_body_safe (tgt : LTarget) : (ffScan true (.stmt (.mergeOp tgt))).isSome = true := rfl

/-- ...as is a feed-forward, once decoded. -/
theorem condMerge_body_safe (sel : List IdxExpr) (a b : LTarget) :
    (ffScan true (.stmt (.condMerge sel a b))).isSome = true := rfl

/-! ## §3. ★★ THE RESOURCE COLUMNS THE PASS CREATES. -/

/-- One decoder call per round. -/
theorem protectedRound_decodes (env : String → Nat) (rounds : IdxExpr) (body : QECProg) :
    progDecodes env (protectedRound rounds body) = 1 + progDecodes env body := by
  show 0 + (1 + progDecodes env body) = _
  omega

/-- **★★ THE DECODER LOAD OF A PROTECTED LOOP IS ITS TRIP COUNT** — the number the
decoder-bandwidth axis of `PPMContract.admit` has to absorb, now produced by the pass rather than
asserted. -/
theorem protectedLoop_decodes (env : String → Nat) (v : String) (lo hi rounds : IdxExpr)
    (k : Nat) (hk : hi.eval env - lo.eval env = k) :
    progDecodes env (protectedLoop v lo hi rounds (.stmt (.mergeOp []))) = k := by
  have huni : ∀ i, progDecodes (upd env v i)
      (protectedRound rounds (.stmt (.mergeOp []))) = 1 := fun _ => rfl
  show Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
      (fun i => progDecodes (upd env v i) (protectedRound rounds (.stmt (.mergeOp [])))) = k
  rw [hk, Resource.sumOver_uniform _ 1 huni]
  omega

/-! ## §4. ★ CONTROLS — the pass is doing the work. -/

/-- **★★ WITHOUT THE PASS, REFUSED.**  A loop that feeds forward on freshly-extracted syndrome is
rejected; the same loop wrapped by `protectedRound` is accepted.  Same body, same bounds — only
the inserted syscalls differ. -/
theorem pass_is_load_bearing :
    ffSafe (.forRange "j" (.lit 0) (.var "k")
      (.seq (.stmt (.extract (.lit 3)))
        (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩]
                                    [⟨.lit 1, .lit 0, PKind.z⟩])))) = false
    ∧ ffSafe (protectedLoop "j" (.lit 0) (.var "k") (.lit 3)
        (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩]
                                    [⟨.lit 1, .lit 0, PKind.z⟩]))) = true := by
  refine ⟨by decide, protectedLoop_safe _ _ _ _ _ (condMerge_body_safe _ _ _)⟩

/-- **⚠ THE LIMIT, MADE EXPLICIT.**  `ffSafe` is an ORDERING discipline: a `decode` with no
preceding `extract` still sets the flag, so the scan accepts it.  Decoding nothing is not a
protocol violation the ordering check can see — it is a correctness question about the decoder,
which this layer does not model. -/
theorem decode_without_extract_is_accepted :
    ffSafe (.seq (.stmt (.decode (.lit 3)))
      (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩]
                                  [⟨.lit 1, .lit 0, PKind.z⟩]))) = true := by decide

/-- **★ AND THE PASS IS NOT VACUOUS** — it emits both syscalls, and the round is bigger than its
body. -/
theorem pass_emits_both :
    progDecodes (fun _ => 0) (protectedRound (.lit 3) .skip) = 1
    ∧ progDecodeRounds (fun _ => 0) (protectedRound (.lit 7) .skip) = 7 := by
  refine ⟨rfl, rfl⟩

/-! ## §5. THE GATE. -/

#verify_clean ffScan_protectedRound
#verify_clean protectedRound_safe
#verify_clean protectedLoop_safe
#verify_clean merge_body_safe
#verify_clean condMerge_body_safe
#verify_clean protectedRound_decodes
#verify_clean protectedLoop_decodes
#verify_clean pass_is_load_bearing
#verify_clean decode_without_extract_is_accepted
#verify_clean pass_emits_both

end FormalRV.QEC.Semantics.SI
