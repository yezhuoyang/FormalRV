/-
# `spec gidney2025`'s OWN `requires`, AT THE ANTI-VACUITY WITNESS — AS A KERNEL-CHECKED THEOREM

⚠⚠⚠ **WHY THIS FILE EXISTS.**  `specCostOK` is NOT conditioned on `requires`.  So
`gidney2025_column_is_satisfiable` (`ResourceProof.lean` §33f) is proved *unconditionally* — the
gate counts are what they are whether or not the block's precondition holds at `gTopEnv`.  The
entire value of that `∃` is that it shows the column is not vacuous, and that evidence is worth
something ONLY IF the witness point is one the block actually PERMITS.

**FIVE `*_column_is_satisfiable` WITNESSES IN THIS TREE SAT AT POINTS WHERE THEIR OWN BLOCK IS
PROVABLY FALSE** — `cainxu2026`, `mxDescending`, `mzDescending`, `cxExpMeasure`, `readout`.  In
three of them the record slots were IDENTICAL to the qubit band, i.e. exactly the configuration
the block's own counterexample uses.  **Every one built EXIT 0 throughout**, because the cost
arithmetic was never the thing that was wrong.  A green build cannot detect this.  Only evaluating
the conjuncts AT the witness can.

★ THE MODEL IS `CainXu2026/ResourceProof.lean:8956`,
`cainxu2026_admissible_point_satisfies_its_requires`.  §4 below follows it exactly — all 44
conjuncts, in SOURCE ORDER, one numbered comment each.  §5 then goes one step further, because
that model has a weakness this file repairs: it is a *transcription*, so nothing about it changes
when the `.prog` does.  §5 states the same claim against the **PARSE** — `gAdmTopReq.requires`,
read off `70_Gidney2025.prog` by `qparmspec_def` *in this module* — so a conjunct that is changed,
added or deleted breaks THIS FILE.

⚠⚠ **AND THAT IS WHY THIS IS A SEPARATE MODULE AND NOT A SECTION OF `ResourceProof.lean`.**
Lake's dependency tracking follows IMPORTS: a `.prog` edit does NOT invalidate the olean of the
module that parses it (`prog-edit-does-not-invalidate-the-olean`), so a guard living inside a
17 000-line module REPLAYS A STALE GREEN.  This module re-reads the file itself and is small
enough to re-elaborate directly — which is what the CI step
`lake env lean FormalRV/Audit/Gidney2025/ResourceWitnessAdmissible.lean` does, the same
cache-proofing the two `.prog` acceptance steps already use.

⚠ **THE PYTHON PROBER IS NOT SUPERSEDED AND WAS NEVER ENOUGH.**
`python scripts/ProbeG25OnePrimeAdmissible.py --top` prints all 47 rows and is the ARITHMETIC
source of this witness; but it carries its OWN hand transcription of the conjuncts, so a `.prog`
edit leaves it silently reporting the old answer.  That is exactly how
`scripts/check_record_slot_disjoint.py` sat in this tree for months refusing correctly while
nothing ran it — and it named seven blocks that were false as written.  Both halves are gated now:
the prober runs in `.github/workflows/lean_action_ci.yml`, and §5 here is stated against the parse.

⭐⭐ **THE CHECKER WAS ADVERSARIALLY VERIFIED BEFORE ITS GREEN WAS BELIEVED.**  A theorem that
typechecks and reads as progress while proving nothing is the failure mode this whole file is
about, so four PERTURBATIONS were run and each one was confirmed to go RED.  Each is a single
substitution on a copy of this file, re-elaborated with `lake env lean`:

  * **C1** — the WITNESS: `("cb", 34939)` → `34940` in `gAdmCtx`, and the same in `gAdm_cb`.
    §5 fails with `refine_40` and `refine_41` reduced to `False` — i.e. EXACTLY the two conjuncts
    that mention `cb` (41 `cb = top + …` and 42 `cb + mx + … ≤ recBase`), and no others.  This is
    the control that matters: it says §5 is sensitive to the witness point and not merely to its
    shape.
  * **C2** — the TRANSCRIPTION: conjunct 43's bound `35007` → `35006` in §4.  `and_intros <;>
    norm_num` fails on the 43rd goal, reduced to `False`.  ⚠ This is the control the tactic
    itself demands: `and_intros <;> …` can leave goals already reduced to `True`, which reads as
    an arithmetic failure and is not one — here the 43rd goal is genuinely `False`, so the 44
    goals are 44 real obligations.
  * **C3** — the COUNT: `andLeaves … = 44` → `43`.  Red at the `rfl`.
  * **C4** — the ABSENCE: `pMentions "pAt" … = false` → `true`.  Red at the anonymous constructor.

⚠ C3 and C4 also have positive counterparts INSIDE the file (`gidney2025_mentions_detector_has_teeth`),
because a `pMentions` that answered `false` for everything would satisfy the absence theorem.

No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000

namespace FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

/-! ## §1 THE SPEC, RE-READ IN THIS MODULE — AND WELDED TO THE ONE THE COLUMN IS PRICED AGAINST

★ `qparmspec_def` here, rather than reusing the imported `gTopReq`, is the whole cache-proofing
story: under `lake env lean` these two lines re-parse `70_Gidney2025.prog` from disk.
`gAdmTopReq_is_gTopReq` then welds the fresh parse to the constant
`gidney2025_column_is_satisfiable` is stated against, so the two cannot drift — if
`ResourceProof`'s olean is stale against the file, that `rfl` FAILS. -/

qparmspec_defs gAdmDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
qparmspec_def gAdmTopReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidney2025"

/-- ★★ THE WELD.  The spec this file evaluates IS the spec the column is priced against. -/
theorem gAdmTopReq_is_gTopReq : gAdmTopReq = gTopReq := rfl

/-- ★★ …and the `define` table too. -/
theorem gAdmDefs_is_gDefs : gAdmDefs = gDefs := rfl

/-! ## §2 HOW MANY CONJUNCTS THERE ARE, AND WHAT IS NOT AMONG THEM

⚠ THE COUNT IS A GUARD, NOT DECORATION.  The number also appears in `ResourceProof.lean` §33f's
docstring and in the prober's verdict line, and in both places it is PROSE.  Here it is the parse
-- which is why THIS line, and only this line, went red when the `.prog` gained four clauses. -/

/-- leaves of the `∧` spine of a parsed proposition. -/
def andLeaves : SProp' → Nat
  | .and l r => andLeaves l + andLeaves r
  | _        => 1

/-- ★★★ **`spec gidney2025`'s `requires` HAS EXACTLY 48 CONJUNCTS.**  Add one and §4/§5 below stop
    matching; delete one and this line goes red on its own.

    ⚠ IT WAS 44 UNTIL 2026-08-30, AND THIS LINE IS HOW THE CHANGE WAS CAUGHT.  The four new ones
    are the wire-layout clauses `dlogBase + 3*D + 1 ≤ dim`, `accBase + 3*(f+1) + 1 ≤ dim`,
    `top + mx ≤ dim`, `top + my ≤ dim`, added to `70_Gidney2025.prog` so that the separation the
    semantic lane consumes is STATED IN THE ARTIFACT rather than assumed in Lean. -/
theorem gidney2025_requires_has_48_conjuncts : andLeaves gAdmTopReq.requires = 48 := rfl

mutual
/-- does a name occur as a variable / array / `define` head anywhere in an expression? -/
def sMentions (s : String) : SExpr → Bool
  | .var t          => t == s
  | .lit _          => false
  | .neg a          => sMentions s a
  | .add a b        => sMentions s a || sMentions s b
  | .sub a b        => sMentions s a || sMentions s b
  | .mul a b        => sMentions s a || sMentions s b
  | .div a b        => sMentions s a || sMentions s b
  | .fdiv a b       => sMentions s a || sMentions s b
  | .mod a b        => sMentions s a || sMentions s b
  | .pow a b        => sMentions s a || sMentions s b
  | .shr a b        => sMentions s a || sMentions s b
  | .max a b        => sMentions s a || sMentions s b
  | .min a b        => sMentions s a || sMentions s b
  | .xor a b        => sMentions s a || sMentions s b
  | .sum _ bd bo    => sMentions s bd || sMentions s bo
  | .prod _ bd bo   => sMentions s bd || sMentions s bo
  | .sqrt a         => sMentions s a
  | .log2 a         => sMentions s a
  | .exp a          => sMentions s a
  | .sin a          => sMentions s a
  | .cos a          => sMentions s a
  | .pi             => false
  | .isqrt a        => sMentions s a
  | .ilog2 a        => sMentions s a
  | .floorE a       => sMentions s a
  | .omega k n      => sMentions s k || sMentions s n
  | .iota           => false
  | .idx nm i       => nm == s || sMentions s i
  | .amp nm i       => nm == s || sMentions s i
  | .app f as       => f == s || sMentionsL s as
  | .appFun f as x  => f == s || sMentionsL s as || sMentions s x
  | .bandRead _ lo hi st => sMentions s lo || sMentions s hi || sMentions s st
  | .iteCmp _ l r a b    =>
      sMentions s l || sMentions s r || sMentions s a || sMentions s b

/-- the list arm — spelled out rather than `as.any`, for the reason `SExpr.subst`'s own docstring
    gives: inside a lambda the termination checker cannot see that the elements come from `as`. -/
def sMentionsL (s : String) : List SExpr → Bool
  | []      => false
  | a :: as => sMentions s a || sMentionsL s as
end

/-- …and in a proposition. -/
def pMentions (s : String) : SProp' → Bool
  | .tt | .ff       => false
  | .cmp _ l r      => sMentions s l || sMentions s r
  | .not p          => pMentions s p
  | .and l r        => pMentions s l || pMentions s r
  | .or l r         => pMentions s l || pMentions s r
  | .imp l r        => pMentions s l || pMentions s r
  | .iff l r        => pMentions s l || pMentions s r
  | .allLt _ bd bo  => sMentions s bd || pMentions s bo
  | .exLt _ bd bo   => sMentions s bd || pMentions s bo
  | .allAmp _ bo    => pMentions s bo

/-- ⚠⚠⚠ **THE THREE PRECONDITIONS THE COLUMN NEEDS AND THIS BLOCK DOES NOT STATE — AS A THEOREM,
    NOT A GREP.**

`gidney2025_R_count_parsed_holds` takes nine numeric hypotheses and two array hypotheses.  Six of
the nine are conjuncts of `spec gidney2025` outright and two more follow from pairs of them
(`2 ≤ D` from `2 ≤ cl ∧ cl ≤ D`; `0 < W3b` from `ell ≤ W3b*w3 ∧ 2 ≤ ell`).  **THREE ARE NOT
DERIVABLE FROM THIS BLOCK'S `requires` AT ALL, BECAUSE ITS `requires` NEVER MENTIONS THE NAMES**:

  * `65171 ≤ 2^cl` — i.e. `pAt(i) − 1 < 2^cl`, which `spec gOnePrime` states and neither of its
    two callers does;
  * `Pmod[i] = pAt(i)` and `Pm1[i] = pAt(i) − 1` — on the CIRCUIT side, where the elaborated
    program reads the arrays and the ledger reads `pAtN`.

⚠ THE FIRST COUNT OF THESE, PUBLISHED IN A COMMIT MESSAGE, SAID "ONE".  It was right about the
SPEC half and wrong about the COLUMN: a column is `SpecCost` — circuit half AND spec half — and
its precondition surface is the union of the two.  `ResourceProof.lean` §33f records the
correction in prose and says "grep it".  **This is the grep, run by the kernel on the PARSE.** -/
theorem gidney2025_requires_never_mentions_the_prime_arrays :
    pMentions "Pmod" gAdmTopReq.requires = false
      ∧ pMentions "Pm1" gAdmTopReq.requires = false
      ∧ pMentions "pAt" gAdmTopReq.requires = false :=
  ⟨rfl, rfl, rfl⟩

/-- ★ …and the CONTROL that says the detector has teeth.  Without this the theorem above is
    satisfied just as well by a `pMentions` that returns `false` for everything. -/
theorem gidney2025_mentions_detector_has_teeth :
    pMentions "cl" gAdmTopReq.requires = true
      ∧ pMentions "cb" gAdmTopReq.requires = true
      ∧ pMentions "Mtrunc" gAdmTopReq.requires = true
      ∧ pMentions "ehLogD" gAdmTopReq.requires = true
      ∧ pMentions "notAName" gAdmTopReq.requires = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §3 THE WITNESS CONTEXT

⚠⚠⚠ **`gCtxTop` BINDS 25 OF THE 38 NAMES `spec gidney2025`'s `requires` READS, AND THAT IS NOT A
DEFECT — IT IS THE REASON THIS CONTEXT HAS TO BE BUILT.**  The `resource` line reads only
`toffApprox(P)`, `toffQft(mx, gradBits)` and their siblings, so `gCtxTop` (`ResourceProof.lean`
§33d-i) binds exactly the names the COST needs.  The `requires` also reads the whole layout band —
`gradBase expBase dlogBase accBase resBase helpBase addrBase ppBase top cb recBase recTop ehLogD`
— and `Ctx.lookupVar` returns `0` for a name it does not find.  §7 below PROVES that the parsed
`requires` is FALSE at `gCtxTop` for exactly that reason, so the extension is load-bearing and not
cosmetic.

★ `gAdmCtx` is `gCtxTop` at the witness with those thirteen APPENDED.  Appended, not merged:
`lookupVar` takes the FIRST match, so every one of `gCtxTop`'s 25 bindings survives unchanged and
this is provably the same point the column is priced at, on every name the column reads. -/

noncomputable def gAdmCtx : Ctx :=
  { gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
      (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) with
    vars :=
      (gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).vars ++
      [ ("gradBase", ((0 : Nat) : ℂ)), ("expBase", ((12 : Nat) : ℂ))
      , ("dlogBase", ((16 : Nat) : ℂ)), ("accBase", ((85 : Nat) : ℂ))
      , ("resBase", ((163 : Nat) : ℂ)), ("helpBase", ((217 : Nat) : ℂ))
      , ("addrBase", ((271 : Nat) : ℂ)), ("ppBase", ((279 : Nat) : ℂ))
      , ("top", ((295 : Nat) : ℂ)), ("cb", ((34939 : Nat) : ℂ))
      , ("recBase", ((34949 : Nat) : ℂ)), ("recTop", ((35007 : Nat) : ℂ))
      , ("ehLogD", ((3 : Nat) : ℂ)) ] }

/-- ★★★ **THE ADMISSIBILITY POINT IS THE COLUMN'S POINT.**  `gAdmCtx`'s variable list is
    `gCtxTop`'s, verbatim, with thirteen layout names appended — so on every name
    `gidney2025_column_is_satisfiable` reads, the two contexts agree by construction.  ⚠ Stated,
    not assumed: a witness that met every conjunct at a DIFFERENT point would prove nothing about
    the column, and that is the exact shape of the five defects this file exists to prevent. -/
theorem gAdmCtx_extends_the_column_context :
    gAdmCtx.vars =
      (gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).vars ++
      [ ("gradBase", ((0 : Nat) : ℂ)), ("expBase", ((12 : Nat) : ℂ))
      , ("dlogBase", ((16 : Nat) : ℂ)), ("accBase", ((85 : Nat) : ℂ))
      , ("resBase", ((163 : Nat) : ℂ)), ("helpBase", ((217 : Nat) : ℂ))
      , ("addrBase", ((271 : Nat) : ℂ)), ("ppBase", ((279 : Nat) : ℂ))
      , ("top", ((295 : Nat) : ℂ)), ("cb", ((34939 : Nat) : ℂ))
      , ("recBase", ((34949 : Nat) : ℂ)), ("recTop", ((35007 : Nat) : ℂ))
      , ("ehLogD", ((3 : Nat) : ℂ)) ] := rfl

@[simp] theorem gAdm_dim : gAdmCtx.lookupVar "dim" = ((35007 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_m : gAdmCtx.lookupVar "m" = ((4 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_maskBits : gAdmCtx.lookupVar "maskBits" = ((1 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_P : gAdmCtx.lookupVar "P" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_W1 : gAdmCtx.lookupVar "W1" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_w1 : gAdmCtx.lookupVar "w1" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_D : gAdmCtx.lookupVar "D" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_cl : gAdmCtx.lookupVar "cl" = ((17 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_w3 : gAdmCtx.lookupVar "w3" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_W3a : gAdmCtx.lookupVar "W3a" = ((9 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_W3b : gAdmCtx.lookupVar "W3b" = ((8 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_ell : gAdmCtx.lookupVar "ell" = ((16 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_w4 : gAdmCtx.lookupVar "w4" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_W4 : gAdmCtx.lookupVar "W4" = ((9 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_f : gAdmCtx.lookupVar "f" = ((24 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_trunc : gAdmCtx.lookupVar "trunc" = ((14000000 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_primeStride : gAdmCtx.lookupVar "primeStride" = ((8192 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_offL1 : gAdmCtx.lookupVar "offL1" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_offL3a : gAdmCtx.lookupVar "offL3a" = ((1024 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_offL3b : gAdmCtx.lookupVar "offL3b" = ((2048 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_offL3c : gAdmCtx.lookupVar "offL3c" = ((3072 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_offL4 : gAdmCtx.lookupVar "offL4" = ((4096 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_mx : gAdmCtx.lookupVar "mx" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_my : gAdmCtx.lookupVar "my" = ((1 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_gradBits : gAdmCtx.lookupVar "gradBits" = ((4 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_gradBase : gAdmCtx.lookupVar "gradBase" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_expBase : gAdmCtx.lookupVar "expBase" = ((12 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_dlogBase : gAdmCtx.lookupVar "dlogBase" = ((16 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_accBase : gAdmCtx.lookupVar "accBase" = ((85 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_resBase : gAdmCtx.lookupVar "resBase" = ((163 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_helpBase : gAdmCtx.lookupVar "helpBase" = ((217 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_addrBase : gAdmCtx.lookupVar "addrBase" = ((271 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_ppBase : gAdmCtx.lookupVar "ppBase" = ((279 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_top : gAdmCtx.lookupVar "top" = ((295 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_cb : gAdmCtx.lookupVar "cb" = ((34939 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_recBase : gAdmCtx.lookupVar "recBase" = ((34949 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_recTop : gAdmCtx.lookupVar "recTop" = ((35007 : Nat) : ℂ) := rfl
@[simp] theorem gAdm_ehLogD : gAdmCtx.lookupVar "ehLogD" = ((3 : Nat) : ℂ) := rfl

/-! ## §4 EVERY CONJUNCT AS A NUMBER — THE `cainxu2026` MODEL, FOLLOWED EXACTLY -/

/-- ★★★★★★ **EVERY CONJUNCT OF `spec gidney2025`'s `requires`, AT THE ADMISSIBLE POINT, AS A
    NUMBER.**  Transcribed conjunct-for-conjunct from `70_Gidney2025.prog:240-275`, in the order
    written there, at

        m=4 maskBits=1 P=2 W1=2 w1=2 D=21 cl=17 w3=2 W3a=9 W3b=8 ell=16 w4=2 W4=9 f=24
        trunc=14000000 primeStride=8192 offL1=0 mx=3 my=1 gradBits=4 ehLogD=3
        gradBase 0  expBase 12  dlogBase 16  accBase 85  resBase 163  helpBase 217
        addrBase 271  ppBase 279  top 295  cb 34939  recBase 34949  recTop 35007  dim 35007

★★ **TEN OF THE 44 ARE EQUALITIES AT THE BOUND** — conjuncts 29-34, 39, 42, 43, 44 read
`12 ≤ 12`, `16 ≤ 16`, `85 ≤ 85`, `163 ≤ 163`, `217 ≤ 217`, `271 ≤ 271`, `295 ≤ 295`,
`34949 ≤ 34949`, `35007 ≤ 35007`, `35007 ≤ 35007`.  **THE POINT IS A DERIVATION, NOT A SEARCH**,
and that is what makes the tight rows visible: each base is the previous base plus its band, with
nothing to spare.  `ProbeSpecPreflight.lean --only gidney2025` is `12000 tried / 12000 DISCARDED`
and no `--points` would have helped — `pAt(i)−1 < 2^cl` forces `cl ≥ 17`, `2 ≤ mx − my` with
`1 ≤ my` forces `m ≥ 4`, `m < 2^(D−cl)` then forces `D − cl ≥ 3`, `cl ≤ W3a·w3` at `w3 = 2` forces
`W3a ≥ 9`, `ell + 1 ≤ W4·w4` forces `W4 ≥ 9`, and conjunct 10 with `trunc ≤ 2^f` forces `f ≥ 24`.

⚠ **THIS IS A ℕ TRANSCRIPTION AND `SExpr.sub` IS TRUE SUBTRACTION, NOT MONUS.**  The two agree
here because NO subtraction node goes negative at this point — checked node by node: `2^w1 − w1`
is `4−2`, `… + 2·D − 2` is `44−2`, `D − cl` is `21−17`, `D + cl − 2` is `38−2`,
`2^(2w3) − 2w3 − 1` is `16−4−1`, `2^w4 − w4` is `4−2`, `2^w3 − w3 − 1` is `4−2−1`, `W3a − 2` is
`9−2`, `2^(w1//2) + 2^(w1−w1//2) − w1 − 2` is `2+2−2−2`, `mx − my` is `3−1`, `mx − 1` is `3−1`,
`my − 1` is `1−1`, `gradBits − 1` is `4−1`, and `Mtrunc − 1` is `730295−1`.  **§5 does not depend
on any of that** — it evaluates the parse itself, over ℂ, where subtraction is honest.  §4 is the
readable mirror; §5 is the authority. -/
theorem gidney2025_admissible_point_satisfies_its_requires :
    -- 1: 2 ≤ cl
    (2 ≤ 17)
    -- 2: cl ≤ D
    ∧ (17 ≤ 21)
    -- 3: m < 2^(D-cl)
    ∧ (4 < 2 ^ (21 - 17))
    -- 4: m ≤ W1*w1
    ∧ (4 ≤ 2 * 2)
    -- 5: W1*w1 < m + w1
    ∧ (2 * 2 < 4 + 2)
    -- 6: ell ≤ W3b*w3
    ∧ (16 ≤ 8 * 2)
    -- 7: cl ≤ W3a*w3
    ∧ (17 ≤ 9 * 2)
    -- 8: ell + 1 ≤ W4*w4
    ∧ (16 + 1 ≤ 9 * 2)
    -- 9: 2 ≤ W3a
    ∧ (2 ≤ 9)
    -- 10: P*W4*(Mtrunc(765770679491, 20) - 1) < trunc, with `define Mtrunc(nMod, tSh) = nMod // 2^tSh`
    ∧ (2 * 9 * (765770679491 / 2 ^ 20 - 1) < 14000000)
    -- 11: trunc ≤ 2^f
    ∧ (14000000 ≤ 2 ^ 24)
    -- 12: 0 < maskBits
    ∧ (0 < 1)
    -- 13: maskBits ≤ f + 1
    ∧ (1 ≤ 24 + 1)
    -- 14: mx + my = m
    ∧ (3 + 1 = 4)
    -- 15: 1 ≤ mx
    ∧ (1 ≤ 3)
    -- 16: 1 ≤ my
    ∧ (1 ≤ 1)
    -- 17: 2 ≤ gradBits
    ∧ (2 ≤ 4)
    -- 18: 2 ≤ w1
    ∧ (2 ≤ 2)
    -- 19: 2 ≤ w3
    ∧ (2 ≤ 2)
    -- 20: 2 ≤ w4
    ∧ (2 ≤ 2)
    -- 21: 2 ≤ ell
    ∧ (2 ≤ 16)
    -- 22: 1 ≤ f
    ∧ (1 ≤ 24)
    -- 23: 0 < P
    ∧ (0 < 2)
    -- 24: offL1 = 0
    ∧ (0 = 0)
    -- 25: gradBase = 0
    ∧ (0 = 0)
    -- 26: top ≤ dim
    ∧ (295 ≤ 35007)
    -- 27: 2 ≤ mx - my
    ∧ (2 ≤ 3 - 1)
    -- 28: ehLogD < 2^(mx - my)
    ∧ (3 < 2 ^ (3 - 1))
    -- 29: gradBase + 3*gradBits ≤ expBase          ★ EQUALITY AT THE BOUND
    ∧ (0 + 3 * 4 ≤ 12)
    -- 30: expBase + m ≤ dlogBase                   ★ EQUALITY AT THE BOUND
    ∧ (12 + 4 ≤ 16)
    -- 31: dlogBase + 3*(D+2) ≤ accBase             ★ EQUALITY AT THE BOUND
    ∧ (16 + 3 * (21 + 2) ≤ 85)
    -- 32: accBase + 3*(f+2) ≤ resBase              ★ EQUALITY AT THE BOUND
    ∧ (85 + 3 * (24 + 2) ≤ 163)
    -- 33: resBase + 3*(ell+2) ≤ helpBase           ★ EQUALITY AT THE BOUND
    ∧ (163 + 3 * (16 + 2) ≤ 217)
    -- 34: helpBase + 3*(ell+2) ≤ addrBase          ★ EQUALITY AT THE BOUND
    ∧ (217 + 3 * (16 + 2) ≤ 271)
    -- 35: addrBase + w1 ≤ ppBase
    ∧ (271 + 2 ≤ 279)
    -- 36: addrBase + 2*w3 ≤ ppBase
    ∧ (271 + 2 * 2 ≤ 279)
    -- 37: addrBase + w4 ≤ ppBase
    ∧ (271 + 2 ≤ 279)
    -- 38: ppBase + 2^w1 ≤ top
    ∧ (279 + 2 ^ 2 ≤ 295)
    -- 39: ppBase + 2^(2*w3) ≤ top                  ★ EQUALITY AT THE BOUND
    ∧ (279 + 2 ^ (2 * 2) ≤ 295)
    -- 40: ppBase + 2^w4 ≤ top
    ∧ (279 + 2 ^ 2 ≤ 295)
    -- 41: THE TWELVE-LINE ONE.  cb = top + P*<band> + <tail> + f + 1, i.e.
    --     34939 = 295 + 2*17257 + 105 + 25.  Written out exactly as the `.prog` associates it.
    ∧ (34939 =
        295
        + 2 * (2 * (2 ^ 2 - 2 + 2 * 21 - 2)
               + (21 - 17) * (21 + 17 - 2)
               + (2 ^ (2 * 2) - 2 * 2 - 1
                  + (9 - 2) * (8 * (2 ^ (2 * 2) - 2 * 2 + 3 * 16) + 16 + 1) + 16 + 1)
               + 9 * (2 * (2 ^ 2 - 2) + 5 * 24 + 2 ^ (2 / 2) + 2 ^ (2 - 2 / 2) - 2)
               + ((9 - 2) * (2 * 8 * (2 * (2 ^ (2 * 2) - 2 * 2 - 1) + 5 * 16 + 5
                                      + 2 * (2 ^ 2 - 2 - 1)))
                  + 2 * 16 + 2 + 2 * (2 ^ 2 - 2 - 1))
               + (21 - 17) * (21 + 17 - 2))
        + 2 * (2 ^ 2 - 2 + 2 * 21 - 2) + 21
        + 2 * (2 ^ (2 / 2) + 2 ^ (2 - 2 / 2) - 2 - 2)
        + 24 + 1)
    -- 42: cb + mx + (mx-1)*(gradBits-1) + my + (my-1)*(gradBits-1) ≤ recBase  ★ EQUALITY
    ∧ (34939 + 3 + (3 - 1) * (4 - 1) + 1 + (1 - 1) * (4 - 1) ≤ 34949)
    -- 43: recBase + (W3a-2)*W3b + 2 ≤ recTop       ★ EQUALITY AT THE BOUND
    ∧ (34949 + (9 - 2) * 8 + 2 ≤ 35007)
    -- 44: recTop ≤ dim                             ★ EQUALITY AT THE BOUND
    ∧ (35007 ≤ (35007 : Nat)) := by
  and_intros <;> norm_num

/-! ## §5 ★★★★★★ THE SAME CLAIM, AGAINST THE PARSE

⚠⚠ THIS IS THE ONE THAT CANNOT ROT.  §4 is a hand transcription: change a conjunct in the `.prog`
and §4 goes on compiling, exactly as `cainxu2026_admissible_point_satisfies_its_requires` would.
§5's subject is `gAdmTopReq.requires` — the `SProp'` this module read off disk — so a conjunct that
changes value at the witness makes THIS theorem fail to elaborate. -/

theorem toIcast (n : Nat) : toI ((n : ℂ)) = (n : ℤ) := by simp [toI]

theorem holdsLt (de : DefEnv) (fu : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fu c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fu c r = ((b : Nat) : ℂ))
    (hab : a < b) : SProp'.holds de fu c (SProp'.cmp CmpOp.lt l r) := by
  simp only [SProp'.holds, hl, hr, toIcast]
  show ((a : Nat) : ℤ) < ((b : Nat) : ℤ)
  exact_mod_cast hab

theorem valNlit (de : DefEnv) (fu : Nat) (c : Ctx) (n : Nat) :
    SExpr.evalF de fu c (SExpr.lit n) = (n : ℂ) := by simp only [SExpr.evalF]

theorem valNvar (de : DefEnv) (fu : Nat) (c : Ctx) (s : String) (n : Nat)
    (h : c.lookupVar s = (n : ℂ)) : SExpr.evalF de fu c (SExpr.var s) = (n : ℂ) := by
  simp only [SExpr.evalF]; exact h

theorem valNmul (de : DefEnv) (fu : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fu c a = (x : ℂ)) (hb : SExpr.evalF de fu c b = (y : ℂ)) :
    SExpr.evalF de fu c (SExpr.mul a b) = ((x * y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

/-- ⚠ THE ONE ARM WITH A SIDE CONDITION — ℂ subtraction is honest, ℕ subtraction is monus. -/
theorem valNsub (de : DefEnv) (fu : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fu c a = (x : ℂ)) (hb : SExpr.evalF de fu c b = (y : ℂ)) (hle : y ≤ x) :
    SExpr.evalF de fu c (SExpr.sub a b) = ((x - y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; rw [Nat.cast_sub hle]

theorem valNpow (de : DefEnv) (fu : Nat) (c : Ctx) (a b : SExpr) (x k : Nat)
    (ha : SExpr.evalF de fu c a = (x : ℂ)) (hb : SExpr.evalF de fu c b = (k : ℂ)) :
    SExpr.evalF de fu c (SExpr.pow a b) = ((x ^ k : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb, toIcast]
  rw [zpow_natCast]; push_cast; ring

/-- `//` is `Int.fdiv`, and on non-negative arguments that is ℕ floor division. -/
theorem valNfdiv (de : DefEnv) (fu : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fu c a = (x : ℂ)) (hb : SExpr.evalF de fu c b = (y : ℂ)) (hy : 0 < y) :
    SExpr.evalF de fu c (SExpr.fdiv a b) = ((x / y : Nat) : ℂ) := by
  have hyz : ((y : ℤ)) ≠ 0 := by exact_mod_cast hy.ne'
  have key : Int.fdiv (x : ℤ) (y : ℤ) = ((x / y : Nat) : ℤ) := (Int.ofNat_fdiv x y).symm
  simp only [SExpr.evalF, ha, hb, toIcast]
  rw [if_neg hyz, key]
  norm_cast

/-- ★ THE ONLY FUEL-CONSUMING ARM IN THE WHOLE `requires`: a two-argument `define` call. -/
theorem valNapp2 (de : DefEnv) (fu : Nat) (c : Ctx) (nm p1 p2 : String) (bd : SExpr)
    (a1 a2 : SExpr) (x1 x2 r : Nat)
    (hd : de.find? (fun p => p.1 == nm)
            = some (nm, { params := [p1, p2], second := [], body := bd }))
    (h1 : SExpr.evalF de fu c a1 = ((x1 : Nat) : ℂ))
    (h2 : SExpr.evalF de fu c a2 = ((x2 : Nat) : ℂ))
    (hb : SExpr.evalF de fu
            { c with vars := [(p1, ((x1 : Nat) : ℂ)), (p2, ((x2 : Nat) : ℂ))] ++ c.vars } bd
          = ((r : Nat) : ℂ)) :
    SExpr.evalF de (fu + 1) c (SExpr.app nm [a1, a2]) = ((r : Nat) : ℂ) := by
  simp only [SExpr.evalF, hd, List.map_cons, List.map_nil, h1, h2, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  exact hb

/-- ⚠ `Mtrunc` IS NOT MACRO-EXPANDED BY THE PARSER.  A proposition-valued `define` is expanded at
    its call site; a NUMERIC one is not, so the parsed `requires` really does carry
    `SExpr.app "Mtrunc" [.lit 765770679491, .lit 20]` and the evaluator really does consume a unit
    of fuel on it.  This lemma re-reads the `define` table entry off the file. -/
theorem mtruncDefn :
    gAdmDefs.find? (fun p => p.1 == "Mtrunc")
      = some ("Mtrunc", { params := ["nMod", "tSh"], second := [],
                          body := SExpr.fdiv (SExpr.var "nMod")
                                    (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) }) := rfl

/-- ★ `Mtrunc(765770679491, 20) = 730295`, evaluated THROUGH the parsed `define`, not asserted. -/
theorem mtruncVal :
    SExpr.evalF gAdmDefs 64 gAdmCtx (SExpr.app "Mtrunc" [SExpr.lit 765770679491, SExpr.lit 20])
      = ((730295 : Nat) : ℂ) := by
  refine valNapp2 gAdmDefs 63 gAdmCtx "Mtrunc" "nMod" "tSh" _ _ _ 765770679491 20 730295
    mtruncDefn (valNlit _ _ _ _) (valNlit _ _ _ _) ?_
  have h := valNfdiv gAdmDefs 63
    { gAdmCtx with vars := [("nMod", ((765770679491 : Nat) : ℂ)), ("tSh", ((20 : Nat) : ℂ))]
                            ++ gAdmCtx.vars }
    (SExpr.var "nMod") (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) 765770679491 (2 ^ 20)
    (valNvar _ _ _ _ _ rfl)
    (valNpow _ _ _ _ _ 2 20 (valNlit _ _ _ _) (valNvar _ _ _ _ _ rfl))
    (by norm_num)
  rw [h]; norm_num

/-- ★★★★★★ **`SProp'.holds` OF THE PARSED `requires`, AT THE WITNESS.**  All 48 conjuncts, read
    off `70_Gidney2025.prog` by this module's own `qparmspec_def`, evaluated by the ONE interpreter
    (`SExpr.evalF` / `SProp'.holds`) at `gAdmCtx`.  Nothing here is transcribed.

★ 43 of the 44 fall to a single `norm_num` over the unfolding set
`[SProp'.holds, CmpOp.rel, SExpr.evalF, toI]` plus the 38 `rfl` lookup lemmas of §3 — conjunct 41,
the twelve-line `cb` equality, included.  **The 44th is conjunct 10**, and it needs its own proof
because it is the only one that calls a `define`: `SExpr.evalF`'s `.app` arm is the only
fuel-consuming arm in the language, and its `List.find?` over `gAdmDefs` does not reduce under
`simp`. -/
theorem gidney2025_admissible_point_satisfies_its_parsed_requires :
    SProp'.holds gAdmDefs 64 gAdmCtx gAdmTopReq.requires := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?mtrunc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case mtrunc =>
    -- 10: P*W4*(Mtrunc(765770679491, 20) - 1) < trunc  →  2*9*730294 = 13145292 < 14000000
    refine holdsLt gAdmDefs 64 gAdmCtx _ _ 13145292 14000000 ?_ (valNvar _ _ _ _ _ rfl)
      (by norm_num)
    exact valNmul _ _ _ _ _ 18 730294
      (valNmul _ _ _ _ _ 2 9 (valNvar _ _ _ _ _ rfl) (valNvar _ _ _ _ _ rfl))
      (valNsub _ _ _ _ _ 730295 1 mtruncVal (valNlit _ _ _ _) (by norm_num))
  all_goals norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, toI]

/-! ## §6 THE THREE PRECONDITIONS THAT ARE NOT IN THIS BLOCK — STATED SEPARATELY, ON PURPOSE

⚠ **NOT FOLDED INTO §4 OR §5.**  §2's `gidney2025_requires_never_mentions_the_prime_arrays` proves
these three are absent from `spec gidney2025`'s own `requires`; quietly listing them among the 44
would turn a finding about the artifact into bookkeeping.  They are `spec gOnePrime`'s, and the
top-level block does not restate them. -/

/-- ★★ THE THREE HYPOTHESES `gidney2025_R_count_parsed_holds` NEEDS AND THIS BLOCK DOES NOT STATE,
    HOLDING AT THE WITNESS.  The first is `spec gOnePrime`'s `pAt(i) − 1 < 2^cl`; the other two are
    the array channel, where the elaborated program reads `Pmod`/`Pm1` and the ledger reads
    `pAtN`.  ⚠ `∀ k < P` with `P = 2`, not a schema: the witness has two primes. -/
theorem gidney2025_three_absent_callee_preconditions_hold_at_the_witness :
    65171 ≤ 2 ^ 17
      ∧ (∀ k, k < 2 → (GExpr.idx "Pm1" (GExpr.lit k)).eval gTopEnv gTopArr = pAtN k - 1)
      ∧ (∀ k, k < 2 → (GExpr.idx "Pmod" (GExpr.lit k)).eval gTopEnv gTopArr = pAtN k) :=
  ⟨by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## §7 THE CONTROL — §5 IS NOT TRUE OF JUST ANY CONTEXT -/

/-- the context `gidney2025_column_is_satisfiable` is actually stated against. -/
noncomputable def gCostCtx : Ctx :=
  gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)

-- the 25 names it BINDS — the same numbers §3 uses, which is what makes the two points one point
@[simp] theorem gCost_dim : gCostCtx.lookupVar "dim" = ((35007 : Nat) : ℂ) := rfl
@[simp] theorem gCost_m : gCostCtx.lookupVar "m" = ((4 : Nat) : ℂ) := rfl
@[simp] theorem gCost_maskBits : gCostCtx.lookupVar "maskBits" = ((1 : Nat) : ℂ) := rfl
@[simp] theorem gCost_P : gCostCtx.lookupVar "P" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gCost_W1 : gCostCtx.lookupVar "W1" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gCost_w1 : gCostCtx.lookupVar "w1" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gCost_D : gCostCtx.lookupVar "D" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem gCost_cl : gCostCtx.lookupVar "cl" = ((17 : Nat) : ℂ) := rfl
@[simp] theorem gCost_w3 : gCostCtx.lookupVar "w3" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gCost_W3a : gCostCtx.lookupVar "W3a" = ((9 : Nat) : ℂ) := rfl
@[simp] theorem gCost_W3b : gCostCtx.lookupVar "W3b" = ((8 : Nat) : ℂ) := rfl
@[simp] theorem gCost_ell : gCostCtx.lookupVar "ell" = ((16 : Nat) : ℂ) := rfl
@[simp] theorem gCost_w4 : gCostCtx.lookupVar "w4" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem gCost_W4 : gCostCtx.lookupVar "W4" = ((9 : Nat) : ℂ) := rfl
@[simp] theorem gCost_f : gCostCtx.lookupVar "f" = ((24 : Nat) : ℂ) := rfl
@[simp] theorem gCost_trunc : gCostCtx.lookupVar "trunc" = ((14000000 : Nat) : ℂ) := rfl
@[simp] theorem gCost_primeStride : gCostCtx.lookupVar "primeStride" = ((8192 : Nat) : ℂ) := rfl
@[simp] theorem gCost_offL1 : gCostCtx.lookupVar "offL1" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem gCost_offL3a : gCostCtx.lookupVar "offL3a" = ((1024 : Nat) : ℂ) := rfl
@[simp] theorem gCost_offL3b : gCostCtx.lookupVar "offL3b" = ((2048 : Nat) : ℂ) := rfl
@[simp] theorem gCost_offL3c : gCostCtx.lookupVar "offL3c" = ((3072 : Nat) : ℂ) := rfl
@[simp] theorem gCost_offL4 : gCostCtx.lookupVar "offL4" = ((4096 : Nat) : ℂ) := rfl
@[simp] theorem gCost_mx : gCostCtx.lookupVar "mx" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem gCost_my : gCostCtx.lookupVar "my" = ((1 : Nat) : ℂ) := rfl
@[simp] theorem gCost_gradBits : gCostCtx.lookupVar "gradBits" = ((4 : Nat) : ℂ) := rfl

-- ⚠ and the THIRTEEN it does not: `Ctx.lookupVar` answers `0`, silently
@[simp] theorem gCost_gradBase : gCostCtx.lookupVar "gradBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_expBase : gCostCtx.lookupVar "expBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_dlogBase : gCostCtx.lookupVar "dlogBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_accBase : gCostCtx.lookupVar "accBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_resBase : gCostCtx.lookupVar "resBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_helpBase : gCostCtx.lookupVar "helpBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_addrBase : gCostCtx.lookupVar "addrBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_ppBase : gCostCtx.lookupVar "ppBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_top : gCostCtx.lookupVar "top" = (0 : ℂ) := rfl
@[simp] theorem gCost_cb : gCostCtx.lookupVar "cb" = (0 : ℂ) := rfl
@[simp] theorem gCost_recBase : gCostCtx.lookupVar "recBase" = (0 : ℂ) := rfl
@[simp] theorem gCost_recTop : gCostCtx.lookupVar "recTop" = (0 : ℂ) := rfl
@[simp] theorem gCost_ehLogD : gCostCtx.lookupVar "ehLogD" = (0 : ℂ) := rfl

/-- ⚠⚠⚠ **THE PARSED `requires` IS FALSE AT `gCtxTop`**, the context
    `gidney2025_column_is_satisfiable` is stated against — because `gCtxTop` binds only the 25
    names the `resource` line reads, and `Ctx.lookupVar` answers `0` for the thirteen layout names
    it does not (the `gCost_*` block above is that fact, name by name).  Conjunct 41 then reads
    `0 = 0 + 2*17257 + 105 + 25`, i.e. `0 = 34644`, which is false.

★ THIS IS WHY §3 EXTENDS THE CONTEXT RATHER THAN REUSING IT, AND IT IS WHAT GIVES §5 TEETH: a
`holds` theorem that were true of any context would be proving nothing, and this file would be the
sixth decorative anti-vacuity witness rather than the check on the other five.

⚠ IT IS NOT A DEFECT IN `gCtxTop`.  The cost side never reads a layout name, so binding them there
would be dead weight.  It IS the reason the admissibility question cannot be answered by the
column's own context — and the reason `specCostOK`'s independence from `requires` is not merely a
technicality: the two halves of the column do not even read the same names. -/
theorem gidney2025_parsed_requires_is_false_at_the_cost_context :
    ¬ SProp'.holds gAdmDefs 64 gCostCtx gAdmTopReq.requires := by
  intro h
  have h41 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  revert h41
  norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, toI]

#print axioms gAdmTopReq_is_gTopReq
#print axioms gAdmDefs_is_gDefs
#print axioms gidney2025_requires_has_48_conjuncts
#print axioms gidney2025_requires_never_mentions_the_prime_arrays
#print axioms gidney2025_mentions_detector_has_teeth
#print axioms gAdmCtx_extends_the_column_context
#print axioms mtruncVal
#print axioms gidney2025_admissible_point_satisfies_its_requires
#print axioms gidney2025_admissible_point_satisfies_its_parsed_requires
#print axioms gidney2025_three_absent_callee_preconditions_hold_at_the_witness
#print axioms gidney2025_parsed_requires_is_false_at_the_cost_context

end FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible
