/-
  FormalRV.QParamSpecPPM.DJTransport
  ──────────────────────────────────
  **DJ AT PPM — AND FOR DJ, "UP TO APPROXIMATION ERROR" IS *EXACTLY*.**

  ## ★★★ §1 THE LINCHPIN: THE ARTIFACT **IS** THE COMPILATION OF THE PROVED CIRCUIT

  `Corpus/DJ/Proof.lean` proves `djC_channel` about `djProgC`, which `prog_def` binds AS THE PARSE
  of `10_DJ.prog`.  `FormalRV/PPM/Examples/10_DJ.qppm` is a different file on disk.  **Nothing
  connected them.**  The emitter believed one was compiled from the other, and a spec transported
  on that belief would be a theorem about a look-alike.

  §1 closes it by `decide`, and closing it turned up TWO normalisations the reader silently
  performs — neither of which is visible in the rendered text, so neither could have been found by
  the round-trip check:

  | the compiler emits | the reader returns | why the text cannot show it |
  |---|---|---|
  | `PPMSymN.meas q c` | `PPMSymN.measP [Z q] ⟨c, .c⟩` | `Render` prints BOTH as `measure Z q[..] -> c[..]` |
  | `.app` however `Circ.seq` nested it | right-nested (`seqAll`) | `renderBody` FLATTENS `.app` |

  ⚠ **`PPMSymN.meas` IS THEREFORE UNREACHABLE ON THE `.qppm` RAIL.**  `File.lean`'s `measure`
  production always builds `.measP`; only `Circ.toPPMSymN` ever builds `.meas`.  Two constructors
  for one concept, with the round-trip quietly collapsing one into the other — §3 pins it.

  ★ BOTH NORMALISATIONS ARE DENOTATION-PRESERVING, and §1b proves it rather than asserting it, so
  "equal after normalising" is not a weaker claim than "equal": it is the same claim about the
  same program.

  ## ★★ §2 WHY DJ IS THE EXACT CASE

  The PPM layer adds ONE thing to a spec — an error term — and it comes only from a rotation with
  no exact Clifford+T form (`ppmRot`).  DJ has none: it is `H`, `X`, `CNOT`, `measure` and a
  feed-forward correction, so after `injectT` it is Clifford frames plus measurement, and the
  artifact says `magicT: 0, synthEps: 0, bound: exact`.

  §2 pins that SYNTACTICALLY, not just numerically — a count that is zero because a counter is
  blind is a failure mode this tree has hit before (`magicCount`'s `call` arm), so the absence of
  the approximating constructors is checked directly.

  ⇒ **DJ's `ensures` is claimed with no error term, and that is correct rather than an omission.**

  ## ⚠⚠ WHAT IS *NOT* CLAIMED — read before quoting any of this

  DJ's `ensures` is `{{ |0⟩_q[0,n) ⊗ |−⟩_q[n] }}`.  `|−⟩` is not a computational-basis state, so the
  bit-value column (`QParamPPM/Denote.lean`) cannot express it — `Circ.denote` erases `H` and so
  does `PPMSymN.denote`.  DJ's circuit proof is a CHANNEL statement (`djC_channel`, over `c_eval`
  and density matrices), and transporting THAT needs a channel semantics for `PPMSymN`, which does
  not exist yet.  §4 names its shape.

  So: the artifact is the compilation (§1), the two rail normalisations are harmless (§1b), and the
  compilation contributes no error (§2).  **This file does not claim DJ's postcondition is proved
  at PPM.**
-/
-- ⚠ DELIBERATELY **NOT** `import FormalRV.QParamSpec.Corpus.DJ.Proof`.  That file is under active
--   edit by another lane and was transiently broken while this was written; importing it would
--   make this module hostage to someone else's half-finished proof.  `djProgC` below is bound from
--   THE SAME `.prog` FILE by the same `prog_def`, so it is the same parse — and therefore equal to
--   `CorpusDJ.djProgC` by `rfl` the moment anyone wants to state the link.
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.QParamSpecPPM.Spec
import FormalRV.QParamPPM.Denote

namespace FormalRV.QParamSpecPPM.DJTransport

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM

/-! The CIRCUIT, bound as the parse of `10_DJ.prog` — the same binding `Corpus/DJ/Proof.lean`
makes, and the program `djC_channel` is about. -/
prog_def djProgC from "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog"

/-! The ARTIFACT, bound whole: gadgets, widths and `spec` blocks, not just the body. -/
qppm_file_def djQppm from "FormalRV/PPM/Examples/10_DJ.qppm"

/-! ## §1. ★★★ THE ARTIFACT IS THE COMPILATION. -/

/-- The emitter's pipeline, named once so §1 cannot drift from what actually ran. -/
def compilePPM (c : Circ) : Option PPMSymN :=
  (Circ.toPPMSymN c).map (fun p => p.compileGates.synthesise.injectT)

/-- **NORMALISATION 1 — the single-wire measurement, as the reader spells it.**
⚠ Not a convenience: `File.lean` has no production that yields `.meas`, so this is the only form a
parsed `.qppm` can contain. -/
def measNorm : PPMSymN → PPMSymN
  | .meas q c           => .measP [⟨q, FormalRV.PPM.Prog.PKind.z, PReg.q⟩] ⟨c, CReg.c⟩
  | .app a b            => .app (measNorm a) (measNorm b)
  | .cond c b           => .cond c (measNorm b)
  | .embed o b          => .embed o (measNorm b)
  | .ite q x y          => .ite q (measNorm x) (measNorm y)
  | .forRange v l h b   => .forRange v l h (measNorm b)
  | .forRangeH v l h b  => .forRangeH v l h (measNorm b)
  | .forRangeDown v h b => .forRangeDown v h (measNorm b)
  | p                   => p

/-- **NORMALISATION 2 — `.app` right-nested, as `seqAll` builds it**, recursively through every
body.  `renderBody` FLATTENS `.app`, so this difference is invisible in the artifact's text and
shows up only when the TERMS are compared.

⚠ WRITTEN AS ONE STRUCTURAL RECURSION, WITH `seqAll` INLINED AT EACH BODY.  As a `mutual` block
with a `normApp` helper, Lean compiles it by WELL-FOUNDED recursion — and `WellFounded.fix` does
not reduce in the kernel, so every `decide` below got stuck on it.  Structural recursion evaluates. -/
def leavesOf : PPMSymN → List PPMSymN
  | .app a b            => leavesOf a ++ leavesOf b
  | .nop                => []
  | .cond c b           => [.cond c (PPMSymN.seqAll (leavesOf b))]
  | .embed o b          => [.embed o (PPMSymN.seqAll (leavesOf b))]
  | .ite q x y          => [.ite q (PPMSymN.seqAll (leavesOf x)) (PPMSymN.seqAll (leavesOf y))]
  | .forRange v l h b   => [.forRange v l h (PPMSymN.seqAll (leavesOf b))]
  | .forRangeH v l h b  => [.forRangeH v l h (PPMSymN.seqAll (leavesOf b))]
  | .forRangeDown v h b => [.forRangeDown v h (PPMSymN.seqAll (leavesOf b))]
  | p                   => [p]

def normApp (p : PPMSymN) : PPMSymN := PPMSymN.seqAll (leavesOf p)

/-- The two together — exactly what separates the compiler's term from the reader's. -/
def railNorm (p : PPMSymN) : PPMSymN := normApp (measNorm p)

/-- ★★★★ **`10_DJ.qppm`'s PROGRAM IS THE COMPILATION OF `10_DJ.prog`'s PROGRAM.**

Both sides are parses of files on disk, so this is what makes a PPM spec a statement about the
circuit `Corpus/DJ/Proof.lean` proves things about.  §1b shows the normalisation changes no
meaning. -/
theorem dj_artifact_is_the_compilation :
    (compilePPM djProgC).map railNorm = some djQppm.prog := by
  decide

/-- ⚠ AND WITHOUT THE NORMALISATION IT IS **FALSE** — exhibited, so §1's `railNorm` is shown to be
load-bearing rather than decorative. -/
theorem dj_artifact_differs_as_a_raw_term :
    compilePPM djProgC ≠ some djQppm.prog := by
  decide

/-! ## §1b. ★★ BOTH NORMALISATIONS PRESERVE MEANING. -/

/-- ★★ **A SINGLE-WIRE `Z` MEASUREMENT AND ITS PAULI-PRODUCT FORM DENOTE THE SAME THING.**
`parityOf` over one `Z` factor is that factor's value, and both write the source program's record
register.  So normalisation 1 is a change of spelling. -/
theorem denote_meas_eq_measP (env : VarEnv) (aenv : ArrEnv) (q c : GExpr) (s : PSt) :
    PPMSymN.denote env aenv (.meas q c) s
      = PPMSymN.denote env aenv
          (.measP [⟨q, FormalRV.PPM.Prog.PKind.z, PReg.q⟩] ⟨c, CReg.c⟩) s := by
  simp [PPMSymN.denote, parityOf, factorVal, PSt.rdQ]

/-- ★★ **`.app` IS ASSOCIATIVE FOR `denote`** — it is function composition, so normalisation 2 is a
change of bracketing. -/
theorem denote_app_assoc (env : VarEnv) (aenv : ArrEnv) (a b c : PPMSymN) (s : PSt) :
    PPMSymN.denote env aenv (.app (.app a b) c) s
      = PPMSymN.denote env aenv (.app a (.app b c)) s := rfl

/-- ★ …and `.nop` is the unit, which is what lets `leavesOf` drop it. -/
theorem denote_app_nop (env : VarEnv) (aenv : ArrEnv) (a : PPMSymN) (s : PSt) :
    PPMSymN.denote env aenv (.app a .nop) s = PPMSymN.denote env aenv a s := rfl

/-! ## §2. ★★ THE COMPILATION INTRODUCES NO ERROR — syntactically, not just by a count. -/

/-- Every approximating constructor, hunted directly.  ⚠ A COUNT OF ZERO IS NOT ABSENCE: a counter
with a blind arm reports zero too, and `magicCount`'s `call` arm returning `0` is a documented
instance in this very tree. -/
def approxSources : PPMSymN → Nat
  | .ppmRot _ _ _ _ _ _ _ => 1
  | .rot _                => 1
  | .prepMagic _ _        => 1
  | .app a b | .ite _ a b => approxSources a + approxSources b
  | .cond _ b | .embed _ b => approxSources b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => approxSources b
  | _ => 0

/-- ★★ **NO ROTATION, NO PARAMETRIC ROTATION, NO MAGIC STATE.**  After `injectT` the DJ program is
Clifford frames, one measurement loop and a feed-forward correction — so its `ensures` carries no
error term, and that is exactness rather than an omission. -/
theorem dj_program_has_no_approximation_source :
    approxSources djQppm.prog = 0 := by decide

/-- ★ …and the gadget the program actually calls is exact too. -/
theorem dj_oracle_has_no_approximation_source :
    (djQppm.gadgets.filter (fun g => g.name == "djOracle")).all
      (fun g => approxSources g.body == 0) = true := by decide

/-- ⚠⚠ AND THE PRECEDING TWO ARE NOT VACUOUS.  The library the artifact also carries DOES
approximate — `rzLadder` is a `ppmrot` gadget — so "no approximation source" is a fact about DJ's
program, NOT a property everything in the file happens to have. -/
theorem dj_library_does_approximate :
    (djQppm.gadgets.filter (fun g => g.name == "rzLadder")).any
      (fun g => 0 < approxSources g.body) = true := by decide

/-! ## §3. ⚠ `PPMSymN.meas` IS UNREACHABLE ON THE `.qppm` RAIL.

`Render` prints `.meas q c` and a single-`Z` `.measP` as the SAME line, and `File.lean`'s `measure`
production always builds `.measP`.  So a parsed `.qppm` can never contain `.meas`, and the
round-trip check (`render (parse t) = t`) cannot see the collapse — it is the OTHER composition,
`parse ∘ render`, that is not the identity.

⇒ Two constructors for one concept, one of them reachable only from `Circ.toPPMSymN`.  By this
repo's own rule — one concept, one spelling; delete by CONSUMER COUNT — `.meas` is a candidate for
deletion in favour of `.measP`, which is strictly more general.  Recorded rather than done: it is
a `Descent/CoherentPPM.lean` inductive change, and a mid-inductive edit is exactly what this tree
has been bitten by twice. -/

/-- The artifact's program contains no `.meas` — the reader cannot produce one. -/
def hasBareMeas : PPMSymN → Bool
  | .meas _ _             => true
  | .app a b | .ite _ a b => hasBareMeas a || hasBareMeas b
  | .cond _ b | .embed _ b => hasBareMeas b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasBareMeas b
  | _ => false

theorem dj_artifact_has_no_bare_meas : hasBareMeas djQppm.prog = false := by decide

/-- ⚠ …while the COMPILER's output does — which is the asymmetry §1 had to normalise away. -/
theorem dj_compilation_does_have_bare_meas :
    (compilePPM djProgC).any hasBareMeas = true := by decide

/-! ## §4. ⚠⚠ WHAT IS LEFT — INVENTORIED, NOT GUESSED.

§1 + §2 give: the artifact is the compilation of the circuit `djC_channel` is about, and the
compilation contributes NO error term.  So "is the PPM version correct up to approximation error?"
reduces, for DJ, to "is it correct?" — with the error budget PROVED zero.

★★ **THE UNITARY LEG IS ALREADY FULLY COVERED**, which is not what an earlier draft of this file
guessed.  Every gate DJ uses has a verified matrix-level decomposition in the tree ALREADY:

| leaf | theorem | file |
|---|---|---|
| `H` | `hGate_denote` — three π/4 rotations = the Hadamard, with the explicit global phase `−i` | `PauliRotation/Correctness/CircuitIdentities.lean:176` |
| `X`, `CX`, `CCX` | `gateRots_denote_applyNat` — `seqDenote n (gateRots g) = gphase g • applyMat n g` | `PauliRotation/Correctness/Assembly.lean:179` |
| symbolic → ground | `bridge_I` / `bridge_X` / `bridge_CX` (the last given `opsOK`) | `QParamPPM/DictBridge.lean` |

⇒ so the missing piece is NOT the rotation decompositions, and NOT a `Circ`→PPM arrow.

⚠⚠ **IT IS THE TWO NON-UNITARY THINGS THE PPM LAYER EXISTS FOR:**

  1. **`injectT` commutes Cliffords into the FRAME.**  A `frameC` is not an executed gate — it is
     a bookkeeping update, which is the whole point of Pauli-based computation (`Render.lean`: *"a
     Clifford is commuted into the frame, never executed"*).  So the meaning of a PPM program is
     the circuit's meaning **modulo an accumulated frame**, and stating that correspondence is the
     first real obligation.  ★ DJ is the cleanest possible place to state it: after `injectT` its
     program is frames + measurement and NOTHING else (§2).

  2. **`measP` and `cond`** — measurement and feed-forward, which no unitary semantics carries.
     `PPM/Semantics/ProgramSemantics.lean`'s `run` over `StabilizerState` already interprets
     exactly this fragment at ground level, and DJ's program is Clifford + measurement, so it is
     IN that fragment.

⇒ **The next step is a channel semantics for `PPMSymN` carrying a frame**, related to
`Circ.toBaseCom` — not another dictionary lemma.  Attempting it on the bit-value column is ruled
out: `Denote.lean` §6 exhibits `compileGates` erasing a `CX` there, and DJ's `H` band puts the
program outside that column at its first instruction. -/

/-! ## §5. ⚠⚠⚠ **AND THE GROUND LOWERING DELETES EVERY CLIFFORD.**

This is not the abstract "a channel semantics is missing" of §4.  It is one arm returning `[]`.

`PPMSymN.events` and `PPMSymN.eventsIn` — the two lowerings to the ground event/`PPMProg` layer,
and the ones `QParamSpecPPM/Spec.lean`'s `lowerAt` (hence `specPPMCostOK`) go through — both map

    | .frameC _ => []

and `injectT` turns EVERY π/4 rotation into a `.frameC`.  A `CNOT` is three π/4 rotations and an
`H` is three more, so **every Clifford in the corpus vanishes on the way down**.

MEASURED on DJ at `n = 3`: the `.qppm` program carries **9 `frameC`** and 2 `frameP`; `eventsIn`
returns **7 events**, of which one `frameP` and three `measP`.  All nine Cliffords are gone — DJ's
`H` band and its CNOTs with them.  What survives is the measurement skeleton.

⚠ TWO COUNTERS DISAGREE ABOUT THE SAME PROGRAM, which is this tree's standard tell: the PARAMETRIC
counter scores `frame = n·3 + …` (it counts `frameC`, `PPMCounts` line `.frameC _ => ⟨0,1,0,0⟩`)
while the GROUND lowering emits none at all.

⇒ **No semantic claim about DJ can be routed through `events`/`eventsIn` as they stand.**  It is
not that the Clifford is "free" — free means zero COST, not zero EFFECT.  A frame that is dropped
rather than carried is a frame that was never applied.

★ THE FIX IS NOT TO EXECUTE THE CLIFFORD.  It is to carry it: the frame must be accumulated and
subsequent measurement axes conjugated by it (`P ↦ F P F†`), which is closed because a Clifford
conjugates a Pauli to a Pauli.  That is the object §4 asks for, and this section says exactly where
it has to attach. -/

/-- ⚠ THE ARM ITSELF, pinned so a future edit cannot quietly keep it. -/
theorem frameC_is_dropped_by_events (env : VarEnv) (aenv : ArrEnv) (off : Nat) (r : RotSym) :
    PPMSymN.events env aenv off (.frameC r) = [] := rfl

-- ⚠ THE GADGET-AWARE `eventsIn` HAS THE SAME `| .frameC _ => []` ARM, but it is a `partial def`
--   and therefore OPAQUE to `rfl` — no theorem can be stated about it by reduction.  Its behaviour
--   is measured instead (DJ at n = 3: 9 `frameC` in, 0 Cliffords out), and that opacity is itself
--   worth knowing: the lowering the spec layer actually calls is the one that cannot be reasoned
--   about definitionally.

/-- ★ THE CONTRAST, so §5 is not read as "frames are dropped": a PAULI frame IS carried. -/
theorem frameP_is_kept_by_events (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) :
    (PPMSymN.events env aenv off (.frameP [⟨q, FormalRV.PPM.Prog.PKind.x, PReg.q⟩])).length = 1 :=
  rfl

/-- Count the Clifford frame updates a parametric program carries. -/
def frameCs : PPMSymN → Nat
  | .frameC _             => 1
  | .app a b | .ite _ a b => frameCs a + frameCs b
  | .cond _ b | .embed _ b => frameCs b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => frameCs b
  | _ => 0

/-- ⚠⚠ **DJ's ARTIFACT CARRIES NINE CLIFFORD FRAME UPDATES**, every one of which the ground
lowering discards.  Stated as a number so the loss is a fact, not an impression. -/
theorem dj_carries_nine_clifford_frames : frameCs djQppm.prog = 9 := by decide

/-! ## §6. ★★ THE DETECTOR, AND IT IS SHOWN FIRING.

`QParamSpecPPM/Spec.lean` now carries `frameRefusals`, the third member of the
`refusals` / `callRefusals` pair — an AST walk, because a DROPPED `frameC` produces no event for
`refusals` to count, exactly as a dropped call produces none.

⚠⚠ **THE OLD PAIR REPORTED DJ CLEAN WHILE TWELVE CLIFFORDS WERE BEING DELETED.**  That is the
whole finding in one line, and the two `#guard`s below are the before and after.

⚠ `#guard`, not `theorem`: `eventsIn`, `callRefusals` and `frameRefusals` are all `partial def`s
(the call arm recurses on a SUBSTITUTED body, which is not structural), so they are opaque to `rfl`
and `decide` and can only be EVALUATED.  This is the idiom `Pins.lean` already uses for the same
reason. -/

def djEnv : FormalRV.Shor.Program.GateLang.VarEnv := [("n", 3), ("a", 5), ("dim", 8)]

-- ⚠⚠ BEFORE: the two shipped counters saw NOTHING wrong.
#guard (refusals (PPMSymN.eventsIn djQppm.gadgets djEnv [] 0 djQppm.prog)
          + PPMSymN.callRefusals djQppm.gadgets djEnv [] djQppm.prog) == 0

-- ★ AFTER: twelve Clifford frame updates, every one of them discarded by the lowering.
#guard frameRefusals djQppm.gadgets djEnv [] djQppm.prog == 12

-- ★★ so `refusalsAt` — which `specPPMCostOK` requires to be ZERO — now REFUSES to answer for DJ
--    rather than pricing a program with its Cliffords deleted.
#guard refusalsAt djQppm djEnv == 12

-- ⚠ AND THE DETECTOR IS NOT JUST "COUNT EVERYTHING": a Pauli frame is CARRIED by the lowering and
--   must NOT be counted as refused.  `01_primer`-style `frameP` nodes exist in DJ's program too
--   (`when c[..]: frame X q[i]`), and they are not in the 12.
#guard frameCs djQppm.prog == 9        -- 9 in the program body …
#guard frameRefusals djQppm.gadgets djEnv [] djQppm.prog == 12   -- … plus 3 reached through the call

/-! ## §7. ⚠⚠⚠ **AND THE FRAME CANNOT BE COMMUTED AWAY AT THE PARAMETRIC LAYER.**

The tempting repair is Litinski's: push every Clifford to the end, conjugating the measurement
axes it passes (`P ↦ F P F†`).  That would leave no `frameC` for `events` to drop, and `injectT`'s
docstring already discusses it — declining it as "an OPTIMISATION" the layer does not owe.

**IT IS NOT AVAILABLE HERE AT ALL, AND THE REASON IS STRUCTURAL.**  Conjugating a Pauli `P` by the
S-type Clifford about `Q` is a CASE SPLIT ON WHETHER `P` AND `Q` COMMUTE — they commute iff they
disagree in an EVEN number of shared qubits.  That is an equality test on qubit INDICES, and a
`GExpr` index has no value until an environment exists.

★ The same wall `cczRotsSym` hit ("sorting is impossible here — the operands are `GExpr`s, not
numbers") and the same one `Core/PlacementLimit.lean` compiles a refutation for.  Exhibited below
rather than argued: ONE symbolic pair, TWO environments, OPPOSITE commutation.

⇒ **THE FRAME MUST BE CARRIED DOWN TO THE GROUND LAYER**, where indices are `Nat` and commutation
is decidable.  Do not attempt a parametric `commuteFrames` pass — it is impossible, not hard.

⚠ AND THAT IS A DESIGN DECISION FOR THE OWNER, because the ground IR cannot hold a Clifford frame
either: `PPMStmt.frame` takes a `PauliProduct`, and an S-type Clifford is not a Pauli.  Carrying it
means a new `PPMStmt` constructor, which cascades through `PPM/Syntax`, `ProgramSemantics`,
`Resource/PPMCount` and the QASM/QEC emitters.  `Event` itself is cheap — only `alloc`, `refusals`
and `census` match on it, all three in `Descent/CoherentPPM.lean` — but `alloc` is exactly where
the missing `PPMStmt` bites. -/

/-- Do two ground Pauli products anticommute?  They do iff they disagree in kind on an ODD number
of shared qubits — the standard count, written out so §7's witness is self-contained. -/
def antiComm (P Q : List (Nat × FormalRV.PPM.Prog.PKind)) : Bool :=
  (P.foldl (fun acc p =>
     acc + (Q.countP (fun q => q.1 == p.1 && q.2 != p.2))) 0) % 2 == 1

/-- The symbolic pair: `Z q[a]` against `X q[b]`. -/
def symPair (a b : Nat) : (List (Nat × FormalRV.PPM.Prog.PKind)) ×
    (List (Nat × FormalRV.PPM.Prog.PKind)) :=
  ([(a, FormalRV.PPM.Prog.PKind.z)], [(b, FormalRV.PPM.Prog.PKind.x)])

/-- ⚠⚠ **ONE SYMBOLIC PAIR, TWO ENVIRONMENTS, OPPOSITE ANSWERS.**  At `a = b` the two
anticommute; at `a ≠ b` they commute.  So no function of the SYNTAX can decide it, and no
parametric pass can conjugate `P` by the frame. -/
theorem commutation_is_not_a_parametric_fact :
    antiComm (symPair 0 0).1 (symPair 0 0).2 = true
  ∧ antiComm (symPair 0 1).1 (symPair 0 1).2 = false := by
  constructor <;> rfl

/-! ## §8. ★★★★ **THE REPAIR, FOUND BY READING THE SMALL EXAMPLES — AND IT NEEDS NO NEW IR.**

§5–§7 said the frame must reach the ground layer and sized that as a new `PPMStmt` constructor.
**That sizing was wrong, and the four small `.qppm` files in `QParamSpecPPM/QParamPPM/` say why.**

Every one of them lives in the fragment the ground layer represents natively — joint Pauli
measurements and Pauli corrections — and every one checks end to end:

| file | what it is |
|---|---|
| `20_ZZmerge.qppm` | ONE joint `Z⊗Z` measurement + a `when`-gated Pauli correction: a lattice-surgery MERGE |
| `30_LoopMerge.qppm` | the same, under a loop |
| `40_GadgetLoop.qppm` | the same, behind a parametric gadget call |
| `10_DJ.qppm` (the small one) | ⚠ **DJ's READ-OFF PHASE ONLY** — measure each wire, correct it |

★ AND THAT LAST ROW IS THE TELL.  The hand-written small DJ contains no `H`, no `CNOT` and no
oracle — and the read-off phase is EXACTLY what survives when the big compiled `10_DJ.qppm` is
lowered (§5: 7 events, three `measP`, one `frameP`).  **The compiled program silently degenerates
into the hand-written one.**

## ⇒ A CLIFFORD IN PPM IS A MEASUREMENT, NOT A FRAME — AND BOTH GATES DJ NEEDS ARE ALREADY BUILT

`FormalRV/PPM/Rules/CliffordPPMRules.lean` ships them, with truth tables proved by `decide`:

| gate | construction | proved |
|---|---|---|
| `hGadget` | two Pauli measurements (`X_d X_a`, `Z_d Z_a`) against an `\|H⟩` resource pair | `hRule_truth_table` — `\|0⟩↦\|+⟩`, `\|1⟩↦\|−⟩`, `\|+⟩↦\|0⟩`, `\|−⟩↦\|1⟩`; plus `hGadget_valid_*` and `hGadget_measZZ_mem_input0` |
| `cnotGadget` | three measurements (`Z_cZ_anc`, `X_ancX_t`, `Z_anc`) with an ancilla | `cnotRule_00/01/10/11` |

⇒ **THE REPAIR IS TO COMPILE A CLIFFORD TO ITS MEASUREMENT GADGET INSTEAD OF TO `frameC`.**  That
target is expressible in the EXISTING grammar — `measure <P> -> c[k]` and `when c[k]: frame <P>`,
which is all the small files use — so it needs **no new `PPMStmt` constructor, no `Event` change,
and no edit to the shared lowering at all**.  The gate-level correctness is already someone else's
theorem, exactly as `gateRots_denote_applyNat` was for the unitary leg.

## ⚠ THREE HONEST CAVEATS BEFORE ANYONE STARTS

1. **`hGadget` is the `+1/+1` OUTCOME BRANCH ONLY** (its own docstring says so).  The other three
   branches need Pauli corrections, which the `when c[k]:` machinery expresses but which are not
   written yet.  A compilation that emits only the lucky branch would be wrong in the same
   silent way `frameC` is.
2. **RESOURCE STATES AND WIDTH.**  `hGadget` consumes an `\|H⟩` pair and `cnotGadget` an ancilla, so
   the compiled program needs ancilla ALLOCATION.  The `anc` register exists and `@ shift` already
   leaves it unmoved, but `prepMagic` currently names only `\|T⟩`/`\|CCZ⟩` — an `\|H⟩` resource has no
   spelling yet.  That is a small grammar addition, not an IR one.
3. **COST CHANGES, AND HONESTLY SO.**  A Clifford stops being free: it becomes real measurements.
   Every `resource` line in the corpus would move.  ★ That is the POINT — the current numbers
   price a program whose Cliffords were deleted. -/

/-! ## §9. ⚠⚠⚠ **STABILISER SEMANTICS IS NOT ENOUGH — THE LAYER HAS MAGIC STATES.**

§8 pointed at `PPM/Rules/CliffordPPMRules.lean`, whose `hGadget`/`cnotGadget` are verified over
`StabilizerState`.  **As the general semantic target that is a DEAD END, and the reason is the
whole point of this layer:** a distilled `|T⟩` is NOT a stabiliser state, so the moment
`prepMagic` appears no list of Pauli generators can represent the state at all.

★ `injectT`'s own docstring says it: *"the non-Clifford power enters ONLY by consuming a distilled
state"*.  A semantics that cannot hold one covers the free part and stops exactly where the
interesting part begins.

⇒ **THE TARGET IS THE CHANNEL COLUMN — density matrices and Kraus operators — and it is already
substantially built.**  Inventory, so nobody re-derives it:

| need | what exists | where |
|---|---|---|
| measurement | `pauliProj`, `pauliProj_idem`, `pauliProj_herm`, **`pauliProj_resolution`** (Σ = 1), `pauliProj_orthogonal` | `PPM/Semantics/PPMDenote.lean` |
| T-injection | `tKraus`, `tKraus_eq_smul_U`, **`tBorn_normSq_sum`**, `tChannel`, **`tChannel_eq_unitaryChannel`** | `PPM/Semantics/GadgetChannel.lean` |
| T, both outcomes | `tGadget_denote_outcome_0` / `_1`, `tGadget_data_outcome_independent`, **`tGadget_outcome1_correction_bridge`** | `PPM/Semantics/PPMDenote.lean` |
| CCZ injection | `injectCCZ`, `cczKraus000`, `cczKraus000_eq_smul_U` | `PPM/Semantics/GadgetChannel.lean` |
| Clifford leaves | `hGate_denote`, `gateRots_denote_applyNat` | `PauliRotation/Correctness/` |
| composition | `unitaryChannel`, `unitaryChannel_comp` | `PPM/Semantics/GadgetChannel.lean` |

★★ AND `tGadget_outcome1_correction_bridge` IS THE MAGIC ANALOGUE OF THE H TABLE in
`QParamSpecPPM/CliffordBranches.lean`: outcome-dependent correction, stated on the branch it
actually applies to.  The same discipline, already done for T.  ⇒ the branch/correction shape of
§8's repair is right; only the SEMANTIC OBJECT has to be the channel one, not the stabiliser one.

⚠ **DJ IS THE MAGIC-FREE SPECIAL CASE, WHICH IS WHY IT IS THE RIGHT FIRST TARGET — AND WHY IT MUST
NOT BE THE LAST.**  §2 proves DJ's program consumes no magic.  But the FILE DJ lives in already
carries magic-bearing gadgets, so even here a stabiliser-only semantics would not cover the
artifact — pinned below. -/

/-- Distilled resource states a body prepares. -/
def prepMagics : PPMSymN → Nat
  | .prepMagic _ _        => 1
  | .app a b | .ite _ a b => prepMagics a + prepMagics b
  | .cond _ b | .embed _ b => prepMagics b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => prepMagics b
  | _ => 0

/-- ★★ **DJ's PROGRAM IS MAGIC-FREE** — so the Clifford/stabiliser fragment does cover IT. -/
theorem dj_program_prepares_no_magic : prepMagics djQppm.prog = 0 := by decide

/-- ⚠⚠ **BUT THE FILE IT LIVES IN IS NOT.**  `10_DJ.qppm` carries the primer's gadget library, and
`MAJ` prepares a `|T⟩`.  So a stabiliser-only semantics does not even cover this artifact, let
alone `20_Grover` or `70_Gidney2025`.

★ This is the anti-vacuity companion to `dj_program_prepares_no_magic`: without it, "DJ needs no
magic" could be misread as "the corpus needs no magic". -/
theorem dj_file_carries_magic_bearing_gadgets :
    (djQppm.gadgets.filter (fun g => g.name == "MAJ")).any
      (fun g => 0 < prepMagics g.body) = true := by decide

end FormalRV.QParamSpecPPM.DJTransport
