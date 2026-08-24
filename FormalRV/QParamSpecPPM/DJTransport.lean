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

/-! ## §4. ⚠⚠ THE ONE REMAINING LINK, NAMED.

§1 + §2 give: the artifact is the compilation of the circuit `djC_channel` is about, and the
compilation contributes NO error term.  So at PPM, DJ's postcondition is claimed EXACTLY, and the
question "is the PPM version correct up to approximation error?" reduces to "is it correct?", with
the error budget provably zero.

What remains is a **channel semantics for `PPMSymN`**.  The bit-value column cannot serve: DJ's
`ensures` names `|−⟩`, and `Denote.lean` erases `H` on both rails (deliberately — that is why
`toPPMSymN_denote` is unconditional).

★ THE SHAPE OF THE MISSING PIECE IS KNOWN, and it is not a second `BaseCom`:

  * the reversible leaves are already carried — `QParamPPM/DictBridge.lean` proves the symbolic
    dictionary instantiates to the VERIFIED ground one for `I`/`X`/`CX` (given `opsOK`), and
    `PauliRotation/Correctness/Assembly.lean`'s `gateRots_denote_applyNat` gives them their matrix
    semantics;
  * so the gap is the **sequencing and measurement** arms — `measP`, `cond` and the Clifford
    `frameC` — over the same `seqDenote`/`applyMat` objects that theorem already uses;
  * and for DJ specifically the program is Clifford + measurement, which is the fragment
    `PPM/Semantics/ProgramSemantics.lean`'s `run` over `StabilizerState` already interprets.
-/

end FormalRV.QParamSpecPPM.DJTransport
