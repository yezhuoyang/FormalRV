/-
  FormalRV.QEC.Kernel.DecodeColumn
  ────────────────────────────────
  **THE DECODER, AS A SYSTEM CALL — its resource column and its protocol discipline.**

  `Kernel/Syntax.lean` now carries `QECStmt.decode (rounds : IdxExpr)`, and `QECOp.decode` grounds
  it, so the decoder is a node of the program rather than a background service.  That matters
  for three reasons, and this module supplies one column per reason:

  1. **IT IS COUNTABLE.**  `progDecodes` walks the program text.  Before the node existed the
     4.2 million syndrome measurements of `VanillaShorLP15Corrected` were produced and nothing
     consumed them; there was no syntactic object to count.
  2. **IT HAS LATENCY.**  A feed-forward cannot proceed until the decode returns.  `§2`'s
     `progReaction` charges that, and it is the quantity that makes a schedule
     reaction-limited rather than cycle-limited.
  3. **IT HAS A DISCIPLINE.**  A conditional operation may not run on undecoded syndrome.
     `§3`'s `ffScan` is the decidable check, and it is the decoder's analogue of "no merge
     without a grant" — the property `LasProtocol` enforces for routing and nothing enforced
     for decoding.

  ## ⚠ WHAT IS AND IS NOT MODELLED

  No decoder ALGORITHM, accuracy, or failure probability appears here.  Those are numerics and
  sit outside what this layer verifies (resource, and local compilation correctness).  What is
  modelled is the decoder as a RESOURCE with a bandwidth obligation and an ordering obligation
  — which is exactly what `Device.decoderChecksPerRound` was declared for and, until now, never
  read by anything on the program side.

  This module imports `Syntax` only: it is a resource/protocol column, not a semantics, and it
  must not be able to lean on `Exec`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.Syntax
import FormalRV.QEC.Kernel.Resource
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Decode

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. The decoder's resource column. -/

/-- Decoder invocations one statement makes. -/
def stmtDecodes : QECStmt → Nat
  | .decode _ _ => 1
  | _ => 0

/-- Syndrome rounds one statement submits to the decoder. -/
def stmtDecodeRounds (env : String → Nat) : QECStmt → Nat
  | .decode r _ => r.eval env
  | _ => 0

/-- **DECODER INVOCATIONS**, exactly summed over the loop's trip values — the same shape
`Resource.progCycles` uses, and for the same reason (`LoopSound`'s triangular counterexample). -/
def progDecodes (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtDecodes s
  | .seq a b => progDecodes env a + progDecodes env b
  | .forRange v lo hi body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progDecodes (upd env v i) body)
  -- ★ An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- Syndrome-extraction invocations one statement makes. -/
def stmtExtracts : QECStmt → Nat
  | .extract _ _ => 1
  | _ => 0

/-- **SYNDROME EXTRACTIONS**, exactly summed — the twin of `progDecodes`.

⚠⚠ **THIS COLUMN WAS MISSING, AND THAT IS WHY THE CORPUS'S ONE NEGATIVE CONTROL COULD NOT FIRE.**
`19_wrong_resource_control.qec` exists to be REFUSED: it declares `extracts: 5` against a loop that
extracts `r` times.  Every other key it writes — `merges`, `decodes` — had a column, `extracts` did
not, and so the one number the file was built around was the one number nothing could count.  A
gate green on everything is not a gate; a gate whose single red case is unreachable is the same
thing wearing a control's clothes. -/
def progExtracts (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtExtracts s
  | .seq a b => progExtracts env a + progExtracts env b
  | .forRange v lo hi body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progExtracts (upd env v i) body)
  -- ★ An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **SYNDROME ROUNDS SUBMITTED**, likewise exact. -/
def progDecodeRounds (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtDecodeRounds env s
  | .seq a b => progDecodeRounds env a + progDecodeRounds env b
  | .forRange v lo hi body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progDecodeRounds (upd env v i) body)
  -- ★ An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-! ## §2. Reaction latency.

Each decode blocks for `reaction` cycles before its result may be used.  The total is a
LOWER bound on the runtime that the cycle column alone does not see: a program can be short in
surgery cycles and long in reaction. -/

/-- Cycles spent waiting on the decoder. -/
def progReaction (reaction : Nat) (env : String → Nat) (p : QECProg) : Nat :=
  reaction * progDecodes env p

theorem progReaction_eq (reaction : Nat) (env : String → Nat) (p : QECProg) :
    progReaction reaction env p = reaction * progDecodes env p := rfl

/-- **★ REACTION IS A SEPARATE AXIS FROM SURGERY CYCLES.**  A program of one decode and no
extraction costs zero surgery cycles and a full reaction time — so a schedule scored only on
`progCycles` reports zero for work that takes `reaction` cycles to finish. -/
theorem reaction_invisible_to_cycles (reaction : Nat) (env : String → Nat) :
    Resource.progCycles env (.stmt (.decode (.lit 3))) = 0
    ∧ progReaction reaction env (.stmt (.decode (.lit 3))) = reaction := by
  refine ⟨rfl, ?_⟩
  show reaction * 1 = reaction
  omega

/-! ## §3. ★★ THE DISCIPLINE: NO FEED-FORWARD ON UNDECODED SYNDROME.

`condMerge` chooses its measured operator from earlier outcome slots — it is the adaptive
primitive.  Running it before the syndrome that produced those outcomes has been decoded is the
decoder's analogue of merging without a grant.  `ffScan` threads one bit: *has the syndrome
since the last extraction been decoded?* -/

/-- Scan a program, threading "syndrome since the last `extract` has been decoded".
`none` is a refusal.  The `forRange` arm is CONSERVATIVE: the body must be safe from the
undecoded state, which is the harder entry, so a loop cannot smuggle a feed-forward past the
check by relying on a previous trip's decode. -/
def ffScan : Bool → QECProg → Option Bool
  | d, .skip => some d
  | d, .stmt s =>
      match s with
      | .extract _ _ => some false
      | .decode _ _ => some true
      | .condMerge _ _ _ => if d then some d else none
      | _ => some d
  | d, .seq a b =>
      match ffScan d a with
      | none => none
      | some d' => ffScan d' b
  | _, .forRange _ _ _ b =>
      match ffScan false b with
      | none => none
      | some e => some e
  -- ★★ A CALL IS **REFUSED**, NOT THREADED — and note this is the OPPOSITE direction from the
  --   cost columns' `0`, for the right reason.  This is a SAFETY predicate, so the conservative
  --   answer is the one that declines to certify: an unresolved callee could extract and then
  --   feed-forward, and threading `d` unchanged would certify a program nobody looked inside.
  --   A cost that is too low and a safety claim that is too strong are both the same mistake;
  --   refusing here and charging 0 there are both "resolve first" (`QECProg.hasCall`).
  | _, .call _ _ => none

/-- A program is feed-forward safe if the scan accepts it from the undecoded state. -/
def ffSafe (p : QECProg) : Bool := (ffScan false p).isSome

/-- **★★ THE VIOLATING PROGRAM IS REFUSED.**  Extract, then feed-forward, with no decode between:
the conditional reads outcomes whose syndrome has not been processed. -/
def badFF : QECProg :=
  .seq (.stmt (.extract (.lit 3)))
       (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩] [⟨.lit 1, .lit 0, PKind.z⟩]))

theorem badFF_refused : ffSafe badFF = false := by decide

/-- **★ AND THE CORRECT ONE IS ACCEPTED** — the same program with the decoder call inserted.
Same shape, same operators; only the syscall differs, so the refusal is attributable to it. -/
def goodFF : QECProg :=
  .seq (.stmt (.extract (.lit 3)))
    (.seq (.stmt (.decode (.lit 3)))
      (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩] [⟨.lit 1, .lit 0, PKind.z⟩])))

theorem goodFF_accepted : ffSafe goodFF = true := by decide

/-- **★ A LATER EXTRACTION INVALIDATES AN EARLIER DECODE.**  Decode, extract again, then
feed-forward: refused, because the second round's syndrome is undecoded.  This is the case a
"has decoded at least once" flag would wrongly accept. -/
def staleFF : QECProg :=
  .seq (.stmt (.extract (.lit 3)))
    (.seq (.stmt (.decode (.lit 3)))
      (.seq (.stmt (.extract (.lit 3)))
        (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩] [⟨.lit 1, .lit 0, PKind.z⟩]))))

theorem staleFF_refused : ffSafe staleFF = false := by decide

/-- **★ THE LOOP ARM IS CONSERVATIVE.**  A body that feeds forward without decoding is refused
even though a previous trip decoded — because the check does not assume a trip ran before. -/
def loopFF : QECProg :=
  .forRange "j" (.lit 0) (.var "k")
    (.seq (.stmt (.extract (.lit 3)))
      (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩] [⟨.lit 1, .lit 0, PKind.z⟩])))

theorem loopFF_refused : ffSafe loopFF = false := by decide

/-- ...and the loop with the decode inside its body is accepted, at every trip count, because
the body is checked from the undecoded state. -/
def loopFFgood : QECProg :=
  .forRange "j" (.lit 0) (.var "k")
    (.seq (.stmt (.extract (.lit 3)))
      (.seq (.stmt (.decode (.lit 3)))
        (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩] [⟨.lit 1, .lit 0, PKind.z⟩]))))

theorem loopFFgood_accepted : ffSafe loopFFgood = true := by decide

/-! ## §4. ★ THE COLUMN IS NOT CONSTANT. -/

/-- The decode count reads the program. -/
theorem decodes_read_the_program (env : String → Nat) :
    progDecodes env goodFF = 1 ∧ progDecodes env badFF = 0 := by
  refine ⟨rfl, rfl⟩

/-- Rounds submitted read the argument, not just the node count. -/
theorem rounds_read_the_argument (env : String → Nat) :
    progDecodeRounds env (.stmt (.decode (.lit 3))) = 3
    ∧ progDecodeRounds env (.stmt (.decode (.lit 7))) = 7 := by
  refine ⟨rfl, rfl⟩

/-- **★ A LOOP'S DECODE LOAD SCALES WITH THE TRIP COUNT** — one decoder call per round of a
`k`-trip ladder, at every `k`.  This is the number a decoder-bandwidth budget must absorb. -/
theorem loop_decode_load (k : Nat) :
    progDecodes (upd (fun _ => 0) "k" k) loopFFgood = k := by
  have huni : ∀ i, progDecodes (upd (upd (fun _ => 0) "k" k) "j" i)
      (.seq (.stmt (.extract (.lit 3)))
        (.seq (.stmt (.decode (.lit 3)))
          (.stmt (.condMerge [.lit 0] [⟨.lit 0, .lit 0, PKind.z⟩]
                             [⟨.lit 1, .lit 0, PKind.z⟩])))) = 1 := fun _ => rfl
  show Resource.sumOver _ _ _ = k
  rw [Resource.sumOver_uniform _ 1 huni]
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd]

/-! ## §5. THE GATE. -/

#verify_clean progReaction_eq
#verify_clean reaction_invisible_to_cycles
#verify_clean badFF_refused
#verify_clean goodFF_accepted
#verify_clean staleFF_refused
#verify_clean loopFF_refused
#verify_clean loopFFgood_accepted
#verify_clean decodes_read_the_program
#verify_clean rounds_read_the_argument
#verify_clean loop_decode_load

end FormalRV.QEC.Kernel.Decode
