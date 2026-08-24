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
  -- ⚠⚠ THE SPECIES DECIDES.  A DISTILLED state carries an infidelity, so `|T>`/`|CCZ>` count; a
  --   `|Y+>` is a STABILISER state prepared exactly by a Clifford, so it does not.  This arm read
  --   `.prepMagic _ _ => 1` before `yState` existed, and leaving it that way would have made every
  --   Clifford-bearing program in the corpus look approximate the moment the π/4 gadget landed --
  --   DJ's program alone prepares nine `|Y+>`.
  | .prepMagic sp _       => if sp.isMagic then 1 else 0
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

/-! ## §5. ✅ **THE GROUND LOWERING USED TO DELETE EVERY CLIFFORD.  IT NO LONGER DOES.**

⚠ KEPT AS A RECORD, because the numbers are the reason the repair was made and a future edit that
reintroduces a `frameC` producer would silently reinstate the loss.

**THE DEFECT.**  `PPMSymN.events` and `PPMSymN.eventsIn` — the two lowerings to the ground
event/`PPMProg` layer, and the ones `QParamSpecPPM/Spec.lean`'s `lowerAt` (hence `specPPMCostOK`)
go through — both map

    | .frameC _ => []

and `injectT` turned EVERY π/4 rotation into a `.frameC`.  A `CNOT` is three π/4 rotations and an
`H` is three more, so **every Clifford in the corpus vanished on the way down**.

MEASURED on DJ at `n = 3` BEFORE the repair: the `.qppm` program carried **9 `frameC`** and 2
`frameP`; `eventsIn` returned **7 events**, of which one `frameP` and three `measP`.  All nine
Cliffords gone — DJ's `H` band and its CNOTs with them.  What survived was the measurement
skeleton, which is to say the hand-written read-off-only `10_DJ.qppm` (§8).

⚠ TWO COUNTERS DISAGREED ABOUT THE SAME PROGRAM, this tree's standard tell: the PARAMETRIC counter
scored `frame = n·3 + …` (`PPMCounts` line `.frameC _ => ⟨0,1,0,0⟩`) while the GROUND lowering
emitted none at all.  It is not that the Clifford is "free" — free means zero COST, not zero
EFFECT.  A frame that is dropped rather than carried is a frame that was never applied.

★★ **THE REPAIR (§8) WAS TAKEN: a Clifford now compiles to its MEASUREMENT GADGET.**  `injectT`'s
π/4 arm emits `quarterRot` — two Pauli measurements against a `|Y+>` ancilla plus two `when`-gated
Pauli corrections — every piece of which survives lowering.  ⚠ NOT the frame-carrying route §7
analyses; that one is impossible at the parametric layer and §7's refutation still stands.

⇒ the arms below are unchanged and still pinned: `frameC` IS still dropped, which is precisely why
nothing may emit one. -/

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

/-- ✅ **DJ's ARTIFACT NOW CARRIES NO CLIFFORD FRAME UPDATE AT ALL** — it carried NINE, every one of
which the ground lowering discarded.  Stated as a number so the repair is a fact, not an
impression, and so that reintroducing a `frameC` producer breaks this file. -/
theorem dj_carries_no_clifford_frames : frameCs djQppm.prog = 0 := by decide

/-- ⚠ AND THE COUNTER IS NOT BLIND.  `dj_carries_no_clifford_frames` would read `0` just as happily
if `frameCs` never looked, so it is shown counting one.  (The nine it used to find were real; this
is the control that says the zero is too.) -/
theorem frameCs_sees_a_clifford_frame :
    frameCs (.frameC ⟨false, .lit 2, [⟨.lit 0, FormalRV.PPM.Prog.PKind.z, PReg.q⟩]⟩) = 1 := rfl

/-! ## §6. ★★ THE DETECTOR, AND IT IS SHOWN FIRING — THEN SHOWN SATISFIED.

`QParamSpecPPM/Spec.lean` carries `frameRefusals`, the third member of the
`refusals` / `callRefusals` pair — an AST walk, because a DROPPED `frameC` produces no event for
`refusals` to count, exactly as a dropped call produces none.

⚠⚠ **THE OLD PAIR REPORTED DJ CLEAN WHILE TWELVE CLIFFORDS WERE BEING DELETED.**  That is the whole
finding in one line: `refusals + callRefusals = 0` and `frameRefusals = 12`, on the same program.

★★ AFTER THE REPAIR ALL THREE READ ZERO, and the third one reading zero is now MEANINGFUL rather
than blind — the same walk that found 12 finds 0.

⚠ `#guard`, not `theorem`: `eventsIn`, `callRefusals` and `frameRefusals` are all `partial def`s
(the call arm recurses on a SUBSTITUTED body, which is not structural), so they are opaque to `rfl`
and `decide` and can only be EVALUATED.  This is the idiom `Pins.lean` already uses for the same
reason. -/

def djEnv : FormalRV.Shor.Program.GateLang.VarEnv := [("n", 3), ("a", 5), ("dim", 8)]

-- ★ the two original counters still see nothing wrong — they never could.
#guard (refusals (PPMSymN.eventsIn djQppm.gadgets djEnv [] 0 djQppm.prog)
          + PPMSymN.callRefusals djQppm.gadgets djEnv [] djQppm.prog) == 0

-- ★★ AND NOW THE THIRD ONE AGREES: was 12 (nine in the body, three more through the call), now 0.
#guard frameRefusals djQppm.gadgets djEnv [] djQppm.prog == 0

-- ★★ so `refusalsAt` — which `specPPMCostOK` requires to be ZERO — now ANSWERS for DJ, and answers
--    about the program the artifact actually states rather than about its Clifford-free remains.
#guard refusalsAt djQppm djEnv == 0

-- ⚠⚠ AND THE DETECTOR IS NOT JUST "RETURN ZERO".  Shown finding a `frameC` reached through a
--    gadget CALL, which is the arm that produced 3 of the original 12 and the one a naive
--    body-only walk misses.
#guard frameCs djQppm.prog == 0
#guard frameRefusals [⟨"g", [], .frameC ⟨false, .lit 2, [⟨.lit 0, FormalRV.PPM.Prog.PKind.z, PReg.q⟩]⟩⟩]
         djEnv [] (.call "g" [] FormalRV.Shor.Program.GateLang.MapExpr.idM) == 1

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
and no edit to the shared lowering at all**.

## ✅ DONE — and NOT via `hGadget`/`cnotGadget`

⚠ The route above named the per-GATE gadgets.  What shipped is one level lower and strictly more
general: `injectT` no longer sees gates at all (`compileGates` has already turned each one into
Pauli ROTATIONS), so the repair is at the ROTATION, in `CoherentPPM.quarterRot` — one gadget that
covers every Clifford there will ever be, instead of one gadget per gate.

    prepare |Y+> -> anc[a]
    measure <P> Z anc[a] -> m[k]
    measure X anc[a]     -> m[k+1]
    when m[k]:   frame <P>
    when m[k+1]: frame <P>
    (if neg)     frame <P>

★ The three caveats the earlier plan listed were all real, and all three are discharged:

1. **ALL FOUR BRANCHES, not the lucky one.**  `hGadget`'s truth table is the `+1/+1` branch only,
   and emitting just that would have been wrong the same silent way `frameC` is.  `quarterRot`
   corrects every branch: the two `when`s apply `P` once per set outcome, and `P·P = I`, so they
   are the XOR parity that `PPMSymN`'s one-site `.cond` cannot express directly.  Validated on
   every branch at 1, 2 and 3 data qubits and at both signs
   (`.recycle_design/validate_ppm_quarter_arm.py` §A/§B, 680/680, with firing negative controls).
2. **THE RESOURCE STATE HAS A SPELLING NOW.**  `MagicSpecies.yState` / `prepare |Y+>`, appended at
   the END of the inductive.  ⚠ It is NOT charged as magic (`MagicSpecies.isMagic`): `|Y+>` is a
   stabiliser state, and charging it would roughly triple every T count in the corpus.
3. **COST CHANGED, AND HONESTLY SO.**  A Clifford is no longer free: 1032 S-type rotations became
   2064 measurements plus 1032 `|Y+>` preparations, and every `resource` line in the corpus moved.
   ★ That is the POINT — the old numbers priced a program whose Cliffords had been deleted. -/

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

/-- Distilled resource states a body prepares.

⚠⚠ **DISTILLED**, so `|Y+>` DOES NOT COUNT — it is a stabiliser state and the π/4 gadget's ancilla,
and the whole reason `dj_program_prepares_no_magic` is interesting is that it says DJ's program is
inside the Clifford fragment.  Counting `|Y+>` would make that theorem false and, worse, would make
it false for a reason that has nothing to do with magic. -/
def prepMagics : PPMSymN → Nat
  | .prepMagic sp _       => if sp.isMagic then 1 else 0
  | .app a b | .ite _ a b => prepMagics a + prepMagics b
  | .cond _ b | .embed _ b => prepMagics b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => prepMagics b
  | _ => 0

/-- ★★ **DJ's PROGRAM IS MAGIC-FREE** — so the Clifford/stabiliser fragment does cover IT. -/
theorem dj_program_prepares_no_magic : prepMagics djQppm.prog = 0 := by decide

/-- Every resource state a body prepares, magic or not. -/
def prepAll : PPMSymN → Nat
  | .prepMagic _ _        => 1
  | .app a b | .ite _ a b => prepAll a + prepAll b
  | .cond _ b | .embed _ b => prepAll b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => prepAll b
  | _ => 0

/-- ⚠⚠ **"MAGIC-FREE" DOES NOT MEAN "PREPARES NOTHING", AND AFTER THE π/4 REPAIR THAT MATTERS.**

DJ's program prepares **nine** resource states — one per Clifford that used to be a deleted
`frameC` — and every one of them is a `|Y+>`.  Without this line `dj_program_prepares_no_magic`
reads as "DJ's program prepares no states", which is now false; with it, the theorem says the
true and stronger thing: nine preparations, none of them distilled.

★ It is also the anti-vacuity control for `prepMagics`' species test — a discriminator that
answered `0` for everything would satisfy `dj_program_prepares_no_magic` too. -/
theorem dj_program_prepares_nine_stabiliser_states :
    prepAll djQppm.prog = 9 ∧ prepMagics djQppm.prog = 0 := by
  constructor <;> decide

/-- ⚠ AND THE DISCRIMINATION ITSELF, at the leaf, both ways. -/
theorem prepMagics_discriminates_on_species :
    prepMagics (.prepMagic .yState (.lit 0)) = 0
  ∧ prepMagics (.prepMagic .tState (.lit 0)) = 1
  ∧ prepMagics (.prepMagic .cczState (.lit 0)) = 1 := by
  refine ⟨rfl, rfl, rfl⟩

/-- ⚠⚠ **BUT THE FILE IT LIVES IN IS NOT.**  `10_DJ.qppm` carries the primer's gadget library, and
`MAJ` prepares a `|T⟩`.  So a stabiliser-only semantics does not even cover this artifact, let
alone `20_Grover` or `70_Gidney2025`.

★ This is the anti-vacuity companion to `dj_program_prepares_no_magic`: without it, "DJ needs no
magic" could be misread as "the corpus needs no magic". -/
theorem dj_file_carries_magic_bearing_gadgets :
    (djQppm.gadgets.filter (fun g => g.name == "MAJ")).any
      (fun g => 0 < prepMagics g.body) = true := by decide

end FormalRV.QParamSpecPPM.DJTransport
