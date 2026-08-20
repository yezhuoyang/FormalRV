/-
  Exercise.Spec.Norm — **THE SPEC RECORD THE FIVE `SPECS.md` SECTIONS INSTANTIATE.**

  ## Why a NEW structure — the survey, and what each candidate fails on

  Project rule: *a spec carries its circuit*, and *reuse before you build*.  Five circuit-carrying
  spec records exist in the tree.  None fits, and the reasons are concrete, not stylistic:

  | candidate | file:line | why it cannot carry `W/S/A/R/N` |
  |---|---|---|
  | `GadgetCert`     | `SignedGadgetCert.lean:55`   | **no circuit at all** (`map/Pre/Rel/value/phase`).  `SignedCircuitCert.lean:11-13` names it as the abstraction every vacuity in this development slipped through. |
  | `CircuitCert`    | `SignedCircuitCert.lean:135` | carries `body : Circ`, but `realizes : RealizedBy` funnels through `SignedGadget = ∃ u, LowersToUnitary ∧ SignedBy u m`, and `SignedBasisAction` (`SignedBasisAction.lean:72-74`) reads `uc_eval u * f_to_vec f = ±  f_to_vec (π f)` — a SIGNED BASIS PERMUTATION.  **`H` is not one**, and all five exercises open with an H layer.  Three of them also MEASURE.  `RealizedBy.unitary` additionally pins `aenv := []`, which `§4 Lookup`'s array table needs non-empty. |
  | `LoweringCert`   | `SignedLoweringCert.lean:119`| the best `W`-record in the repo (six historic vacuities, one field each) — but `hCallFree`/`hLowers` **hard-code `envReady`**, the Gidney-2025 gadget environment, so no `Exercise` program can inhabit it by construction.  It is also on `Circ.expand`, not the canonical `instantiate`.  No `S`, `A`, `R`, `N`. |
  | `G25ProgramSpec` | `ProgramCarryingSpec.lean:58`| fields are equations between named G25 circuit constants.  Not generic. |
  | `GadgetSpecEntry`| `GadgetSpecLedger.lean:214`  | a `deriving Repr` LEDGER of `String` citations.  Bookkeeping, not an obligation anything discharges. |

  And the one place that DOES cover all five categories — `FormalRV/Lang/Ex{D,G,H,I}*.lean` — has
  **no record**: `qft_A` (`ExH_QFT.lean:559`), `qft_R_count` (`:772`), `qft_R_depth` (`:1265`),
  `nested_A`/`nested_R_count`/`nested_R_depth` (`ExG_NestedShape.lean:560,665,1181`), `ctrl_W`
  (`ExD_CtrlEmbedIte.lean:386`), `adder_A`/`adder_R_count` (`ExI_Adder.lean:480,571`) are
  free-standing theorems whose `W` is carried as explicit ∀-hypotheses (`hfit : q + (2*n+1) ≤ dim`)
  or as a `Prop`-structure over the gadget environment (`Ex2.IsCuccaroEnv genv`, `Ex2_Adder.lean:165`).
  Never a typeclass.  That convention makes a missing obligation invisible again — the exact failure
  `SPEC_NORM.md` exists to prevent.

  ⇒ `GadgetSpec` is a MERGE, not a sixth system.  It takes `CircuitCert`'s "the circuit is a FIELD
  and a mandatory field mentions it", `GadgetCert`'s "`Pre` is a FIELD so reading the record tells
  you what was proved", `LoweringCert`'s "non-triviality is a COUNT, not a shape", and the
  `Lang/Ex*` naming — and turns the five prose lines into five FIELDS, so a missing line is a TYPE
  ERROR.  It defines no semantics, no evaluator and no cost model: every field's type is built from
  `elabAt`, `Circ.toBaseCom`, `c_eval`, `Circ.pevalAt` and `Circ.costSym`, all shipped.

  ## THE TWO PATHS ARE STRUCTURALLY SEPARATE

  `S`/`A` mention `BaseCom` and never `Cost`; `R` mentions `CostExpr` and never `BaseCom`.  They
  share only the program.

  ⚠ **`R` DOES NOT GO THROUGH `elabAt`, AND MUST NOT.**  `Circ.instantiate` (`GateLang.lean:1261`)
  unrolls `forRange` at `hi.eval env aenv`, so elaborating to remove a `.call` ALSO unrolls every
  loop — and at an unbound parameter the bound evaluates to `0` and the loop VANISHES.  The R-side
  entry point is therefore `Circ.pevalAt` (`GateLang.lean:507`), whose own docstring says it keeps
  loops symbolic and is "what `costSymN` consumes to produce a PARAMETRIC resource expression".
  `GadgetSpec.R_holds_at_every_env` (§3) then delivers ∀-parametricity from `costSymN_sound`.

  ⚠ **THIS IS ALSO WHY `Lang.circCostSym?` IS NOT USED.**  That entry point's `fuel` goes through
  `elabAt` (`Unitary.lean:723-725`), so its docstring's "Fuel is raised only to inline a `.call`" is
  not what the code does.  Routed around rather than repaired — `FormalRV/` is frozen.

  ## ⚠ THE ONE COPIED DEFINITION, AND WHY IT IS COPIED

  `comOps` and `loopsRun` are `SignedLoweringCert.lean:58` and `:85` VERBATIM.  They are copied, not
  imported, for one reason: that module's import closure is 670 files and reaches
  `Semantics/BaseCom/CircBaseComCongr.lean`, which **does not currently build** (`:144:66` and
  `:421:66`, `unsolved goals`, git-clean, introduced by HEAD `b3f66286`).  An `Exercise/` file may
  not edit `FormalRV/` to fix it.  Both are `Nat`/`Bool` measures on already-defined objects — not a
  semantics, not an evaluator — and §5 pins them equal to nothing else.  ★ DELETE THESE AND `import
  FormalRV.Shor.ProgramAdapters.SignedLoweringCert` THE MOMENT THAT MODULE IS GREEN.
-/
import FormalRV.Lang.Unitary
-- ★ 2026-08-20 — for `measFree`, the CANONICAL measurement-free predicate on `BaseCom`
-- (`CircBaseComMeasFragment.lean:51`).  Imported rather than re-declared: §1b.3's totality proof
-- needs it and a second copy would be a second rail.  ⚠ This is NOT the module the header's "one
-- copied definition" note is about — that is `SignedLoweringCert`, whose closure reaches the RED
-- `CircBaseComCongr.lean`.  This one's closure is `Core.DensitySem` + `Verifier.ProofGate` and it
-- builds green on its own.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComMeasFragment
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Exercise.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Lang (elabAt comUnitary c_eval_of_comUnitary)
open Matrix

/-! ## §1. THE TWO ANTI-VACUITY MEASURES — copied, with provenance -/

/-- Operations in a lowered program: `embedU` and `meas` LEAVES.  **VERBATIM from
`SignedLoweringCert.lean:58`** (see the header for why it is copied and not imported).

⚠ `cskip` is `0` and `useq cskip cskip` is `0`, which is exactly why this retires both `≠ Com.cskip`
and "has a `useq` head" — the two shape tests this repo was fooled by. -/
def comOps {dim : Nat} : BaseCom dim → Nat
  | .cskip => 0
  | .useq a b => comOps a + comOps b
  | .embedU _ => 1
  | .meas _ a b => 1 + comOps a + comOps b

/-- Does every loop in `c` have a POSITIVE trip count at `env`?  **VERBATIM from
`SignedLoweringCert.lean:85`.**  Walks binders exactly as the lowering does, so a program passing it
has no empty loop anywhere. -/
def loopsRun (aenv : ArrEnv) : VarEnv → Circ → Bool
  | env, .forRange v lo hi b =>
      let l := lo.eval env aenv
      let h := hi.eval env aenv
      decide (l < h) && (List.range (h - l)).all (fun k => loopsRun aenv ((v, l + k) :: env) b)
  | env, .forRangeH v lo hi b =>
      let l := lo.eval env aenv
      let h := hi.eval env aenv
      decide (l < h) && (List.range (h - l)).all (fun k => loopsRun aenv ((v, l + k) :: env) b)
  | env, .forRangeDown v hi b =>
      let h := hi.eval env aenv
      decide (0 < h) && (List.range h).all (fun k => loopsRun aenv ((v, k) :: env) b)
  | env, .seq a b => loopsRun aenv env a && loopsRun aenv env b
  | env, .ite _ a b => loopsRun aenv env a && loopsRun aenv env b
  | env, .cif _ b => loopsRun aenv env b
  | env, .ctrl _ b => loopsRun aenv env b
  | env, .embed _ b => loopsRun aenv env b
  | _, _ => true

/-- **★ A GROUND CIRCUIT HAS NO LOOP TO RUN.**  `loopsRun` inspects the three `forRange`
constructors and otherwise recurses or returns `true`; `FormalRV.Lang.isGround` forbids all three
outright.  ∀ circuit, ∀ `aenv`, ∀ `env`.

⚠ This is what makes `GadgetSpec.loopsLive` DISCHARGEABLE — and, read the other way, it is the
proof that the field is VACUOUS as the record states it (`Exercise/Spec/DJ.lean` §9 FINDING 1):
`loopsLive`'s subject is `elabAt … prog`, elaboration unrolls every `forRange` into a `.seq`
chain, and this lemma then hands back `true` with no reference to any trip count. A lane must
ALSO carry the guard on the SOURCE (`DJObligations.loopsLiveSource`) for it to mean anything. -/
theorem loopsRun_of_isGround :
    ∀ (c : Circ), FormalRV.Lang.isGround c = true →
      ∀ (aenv : ArrEnv) (env : VarEnv), loopsRun aenv env c = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ =>
      intro _ _ _; rfl
  -- the four constructors `isGround` forbids: refused by HYPOTHESIS, not by a catch-all
  | call _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | ite _ _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | forRange _ _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | forRangeH _ _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | forRangeDown _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | cif _ b ih =>
      intro h aenv env
      exact ih ((by simpa [FormalRV.Lang.isGround] using h : _ ∧ _).2) aenv env
  | ctrl _ b ih =>
      intro h aenv env
      exact ih ((by simpa [FormalRV.Lang.isGround] using h : _ ∧ _).2) aenv env
  | embed _ b ih =>
      intro h aenv env
      exact ih ((by simpa [FormalRV.Lang.isGround] using h : _ ∧ _).2) aenv env
  | seq a b iha ihb =>
      intro h aenv env
      have h' := Bool.and_eq_true_iff.mp (by simpa [FormalRV.Lang.isGround] using h)
      simp only [loopsRun, iha h'.1 aenv env, ihb h'.2 aenv env, Bool.and_self]

/-! ## §1b. ⚠ WHAT THE SYNTACTIC GUARDS ACTUALLY GUARANTEE — a design finding, and a repair

`Circ` carries NINE syntactic guards — `isGround`, `hasCall`, `noCall`, `comReady`, `classicalOK`,
`basisDefined`, `reverseOk`, `loopsRun`, `costDefined`.  They are named for the properties they are
supposed to certify.  **Almost nothing in the tree relates them to each other, or to the property
the name asserts.**  `loopsRun_of_isGround` above is one of the few, and it did not exist until
this lane needed it.

⚠⚠ **AND ONE OF THE NAMES IS FALSE.**  `Circ.comReady`'s docstring (`GateLangLower.lean:46-48`)
reads *"the fragment `toBaseCom` accepts: anything except an un-inlined `call`, an unresolved
`inv`, or a `prim`"*.  That enumeration is INCOMPLETE, and the two theorems below prove it: the
`.ctrl` arm has a FOURTH refusal that `comReady` does not see.  A lane that reads the docstring and
concludes "`comReady` ⟹ the lowering succeeds" is reasoning from a claim the code does not make —
and it is exactly the claim `GadgetSpec.lowers` needs.

★ THE REPAIR IS TO EXTEND `comReady`, NOT TO ADD A GUARD.  `GateLangLower.lean` is in the frozen
program layer, so the missing conjunct is carried here as `ctrlFree` and marked for merging.  This
is a completion of an existing guard, not a tenth one. -/

/-- The conjunct `Circ.comReady` is MISSING.  ★ MERGE THIS INTO `comReady` when the frozen layer
    opens; it is not a new guard, it is the fourth arm of an existing one.

    ★ **THE CONTROLLED-PHASE ARM IS NOT AN EXCEPTION — IT IS THE FRAGMENT'S ACTUAL BOUNDARY.**
    `Circ.toBaseCom` has a DEDICATED arm for `.ctrl q (.Rz t k)` (`GateLangLower.lean:105`, the
    ABC-decomposed `CRz`) which emits a single `Com.embedU` and never consults `Com.control?` —
    so it can never refuse.  An earlier version of this definition returned `false` on EVERY
    `.ctrl`, which made `toBaseCom_isSome_of_comReady_ctrlFree` inapplicable to every program
    containing a controlled phase — i.e. to `mcz`, and therefore to §2 Grover, since
    `Circ.Z q = Rz q 0`.  That was the GUARD being wrong, not the programs. -/
def ctrlFree : Circ → Bool
  | .ctrl _ (.Rz _ _) => true
  | .ctrl _ _ => false
  | .cif _ b | .embed _ b => ctrlFree b
  | .ite _ a b | .seq a b => ctrlFree a && ctrlFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ctrlFree b
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _
  | .prim _ _ | .call _ _ _ => true

/-- ⚠⚠ **`comReady` DOES NOT CHARACTERISE THE FRAGMENT `toBaseCom` ACCEPTS.**  ∀ `q`, ∀ `dim`,
    ∀ `env`, ∀ `off`: the self-controlled `X` passes `comReady` and the lowering REFUSES it.

    ★ The refusal is CORRECT — `ctrl q (X q)` is not a circuit, and `Com.control?`'s per-leaf guard
    `c ∉ u.support` is what catches it (`FormalRV.Lang.Ex4.toBaseCom_ctrl_on_own_wire_is_refused`
    records the same fact as a soundness GAIN).  What is wrong is the DOCSTRING, and any lane that
    trusted it. -/
theorem comReady_does_not_imply_lowering {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q : GExpr) :
    (Circ.ctrl q (Circ.X q)).comReady = true
      ∧ Circ.toBaseCom aenv dim (Circ.ctrl q (Circ.X q)) env off = none := by
  refine ⟨rfl, ?_⟩
  show (match (Circ.X q).toBaseCom aenv dim env off with
        | some bc => Com.control? (off + q.eval env aenv) bc
        | none    => none) = none
  exact Com.control?_embedU_of_mem _ _ (by simp [BaseUCom.X])

/-- …and the gap is EXACTLY the `.ctrl` arm: `ctrlFree` is false on the witness and `comReady` is
    true, so the missing conjunct is separating and not decorative. -/
theorem ctrlFree_is_the_missing_conjunct (q : GExpr) :
    (Circ.ctrl q (Circ.X q)).comReady = true ∧ ctrlFree (Circ.ctrl q (Circ.X q)) = false :=
  ⟨rfl, rfl⟩

/-- The accumulating `useq` fold that `toBaseCom` emits for `forRange` / `forRangeDown` stays
    `some` when the seed and every cell do.  ∀ list, ∀ seed. -/
private theorem foldl_useq_isSome {dim : Nat} (cell : Nat → Option (BaseCom dim))
    (hc : ∀ k, (cell k).isSome = true) :
    ∀ (l : List Nat) (seed : Option (BaseCom dim)), seed.isSome = true →
      (l.foldl (fun acc k => match acc, cell k with
                             | some x, some y => some (Com.useq x y)
                             | _, _ => none) seed).isSome = true := by
  intro l
  induction l with
  | nil => intro seed h; exact h
  | cons k ks ih =>
      intro seed h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hc k)
      exact ih _ (by simp [List.foldl, hx, hy])

/-- …and the head-first fold `forRangeH` emits. -/
private theorem foldr_useq_isSome {dim : Nat} (cell : Nat → Option (BaseCom dim))
    (hc : ∀ k, (cell k).isSome = true) :
    ∀ (l : List Nat),
      (l.foldr (fun k acc => match cell k, acc with
                             | some x, some y => some (Com.useq x y)
                             | _, _ => none) (some Com.cskip)).isSome = true := by
  intro l
  induction l with
  | nil => rfl
  | cons k ks ih =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hc k)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ih
      simp [List.foldr, hx, hy]

/-- **★★★★★ THE TOTALITY THEOREM `comReady`'s NAME PROMISES — now with the fourth conjunct.**

    On the fragment `comReady && ctrlFree`, the canonical lowering SUCCEEDS: ∀ circuit, ∀ `aenv`,
    ∀ `dim`, ∀ `env`, ∀ `off`.  Nothing is instantiated; the three loop arms are discharged by the
    fold lemmas at an abstract trip count.

    ★ THIS IS THE SHARED HALF OF `GadgetSpec.lowers`.  Every lane needs "the elaborate lowers"
    before `S` is about anything, and before this theorem each lane had to re-derive it — the
    only "lowers" facts in `FormalRV/Lang/` were `EmbedIsAMap.{embRd,plcRd}_lowers`, two `rfl`s at
    one concrete circuit at `dim = 8`, which is instantiation and not a rule.

    ⚠ The `ctrlFree` hypothesis is not a weakening of convenience: `comReady_does_not_imply_lowering`
    shows the statement is FALSE without it.  A lane whose program HAS a quantum control (`§2
    Grover`, `§3 MeasAdder`, `§5 Shor`) owes the per-leaf side condition `control ∉ support`
    instead — that is a `W` line, and `Com.control?_embedU_of_not_mem` is where it discharges. -/
theorem toBaseCom_isSome_of_comReady_ctrlFree {dim : Nat} (aenv : ArrEnv) :
    ∀ (c : Circ), c.comReady = true → ctrlFree c = true →
      ∀ (env : VarEnv) (off : Nat), (c.toBaseCom aenv dim env off).isSome = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ => intro _ _ _ _; rfl
  -- the three `comReady` refuses, and the one it MISSES: all by hypothesis, none by a catch-all
  | call _ _ _ => intro h; exact absurd h (by simp [Circ.comReady])
  | prim _ _ => intro h; exact absurd h (by simp [Circ.comReady])
  -- ★ the controlled-PHASE sub-case is now ADMITTED, and it closes by `rfl`: the dedicated
  --   `CRz` arm emits a `Com.embedU` outright.  Every other body is still refused by hypothesis.
  | ctrl _ b _ =>
      intro _ h2 env off
      cases b <;> first
        | rfl
        | exact absurd h2 (by simp [ctrlFree])
  | cif cq b ih =>
      intro h1 h2 env off
      obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp
        (ih (by simpa [Circ.comReady] using h1) (by simpa [ctrlFree] using h2) env off)
      -- ⚠ 2026-08-18: the guard index is the RECORD index and is **NOT** shifted by `off`
      -- (`GateLangLower.lean`'s `.cif` arm reads `c.eval env aenv`, matching `Circ.runAt`'s
      -- `rd s.c (c.eval env aenv)`).  This `show` used to write `off + cq.eval env aenv`.
      show (match b.toBaseCom aenv dim env off with
            | some b' => some (Com.meas (cq.eval env aenv) b' Com.cskip)
            | none => none).isSome = true
      rw [hb]; rfl
  | embed o b ih =>
      intro h1 h2 env off
      exact ih (by simpa [Circ.comReady] using h1) (by simpa [ctrlFree] using h2) env _
  | ite p a b iha ihb =>
      intro h1 h2 env off
      have c1 := Bool.and_eq_true_iff.mp (by simpa [Circ.comReady] using h1)
      have c2 := Bool.and_eq_true_iff.mp (by simpa [ctrlFree] using h2)
      show (if p.eval env aenv then a.toBaseCom aenv dim env off
            else b.toBaseCom aenv dim env off).isSome = true
      cases p.eval env aenv
      · simpa using ihb c1.2 c2.2 env off
      · simpa using iha c1.1 c2.1 env off
  | seq a b iha ihb =>
      intro h1 h2 env off
      have c1 := Bool.and_eq_true_iff.mp (by simpa [Circ.comReady] using h1)
      have c2 := Bool.and_eq_true_iff.mp (by simpa [ctrlFree] using h2)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (iha c1.1 c2.1 env off)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ihb c1.2 c2.2 env off)
      show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none).isSome = true
      rw [hx, hy]; rfl
  | forRange v lo hi b ih =>
      intro h1 h2 env off
      exact foldl_useq_isSome _
        (fun k => ih (by simpa [Circ.comReady] using h1) (by simpa [ctrlFree] using h2) _ off) _
        (some Com.cskip) rfl
  | forRangeH v lo hi b ih =>
      intro h1 h2 env off
      exact foldr_useq_isSome _
        (fun k => ih (by simpa [Circ.comReady] using h1) (by simpa [ctrlFree] using h2) _ off) _
  | forRangeDown v hi b ih =>
      intro h1 h2 env off
      exact foldl_useq_isSome _
        (fun k => ih (by simpa [Circ.comReady] using h1) (by simpa [ctrlFree] using h2) _ off) _
        (some Com.cskip) rfl

/-! ### §1b.2 THE DOMAIN, PRESENTED COMPOSITIONALLY — introduction rules, not a predicate

★ **THE SIMPLIFICATION.**  `ctrlFree` above is a patch: it buys totality by EXCLUDING the one
constructor whose side condition is semantic, so the three programs that actually use quantum
control get nothing from it.  The standard presentation is not a bigger Boolean analysis — it is
the set of INTRODUCTION RULES for "this term lowers", one per constructor, with each rule carrying
its own side condition.  Then a lane discharges `lowers` by COMPOSITION, mirroring the program's
own structure, and the control rule below covers `§2 Grover`, `§3 MeasAdder` and `§5 Shor` with no
extra machinery.

⚠ Read the control rule: its hypothesis is `Com.control?` SUCCEEDING on the compiled body.  That
is the wire-disjointness condition of the projector identity, and it is a `W` LINE — it belongs in
the spec's precondition, which is exactly where the missing progress theorem had stopped it from
being written.  Nothing here is a new semantics: every rule is an equation about the shipped
`Circ.toBaseCom`. -/

section Domain
variable {dim : Nat} (aenv : ArrEnv)

/-- Leaves always lower. -/
theorem lower_skip (env : VarEnv) (off : Nat) :
    (Circ.skip.toBaseCom aenv dim env off).isSome = true := rfl
theorem lower_X (q : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.X q).toBaseCom aenv dim env off).isSome = true := rfl
theorem lower_CX (a b : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.CX a b).toBaseCom aenv dim env off).isSome = true := rfl
theorem lower_CCX (a b c : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.CCX a b c).toBaseCom aenv dim env off).isSome = true := rfl
theorem lower_H (q : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.H q).toBaseCom aenv dim env off).isSome = true := rfl
theorem lower_Rz (q k : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.Rz q k).toBaseCom aenv dim env off).isSome = true := rfl
theorem lower_measure (q c : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.measure q c).toBaseCom aenv dim env off).isSome = true := rfl

/-- Sequencing. -/
theorem lower_seq {a b : Circ} {env : VarEnv} {off : Nat}
    (ha : (a.toBaseCom aenv dim env off).isSome = true)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((a ⨾ b).toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none).isSome = true
  rw [hx, hy]; rfl

/-- Classical feed-forward. -/
theorem lower_cif {c : GExpr} {b : Circ} {env : VarEnv} {off : Nat}
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((Circ.cif c b).toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  -- ⚠ 2026-08-18: `c` is a RECORD index, not a qubit index, so it is NOT offset by `off`.
  -- The lowering arm emits `Com.meas (c.eval env aenv) …`; this `show` used to write
  -- `off + c.eval env aenv`.  Only the written-out term changed — the rule is the same rule.
  show (match b.toBaseCom aenv dim env off with
        | some b' => some (Com.meas (c.eval env aenv) b' Com.cskip) | none => none).isSome = true
  rw [hy]; rfl

/-- Register embedding — it is exactly a shift of the offset. -/
theorem lower_embed {o : GExpr} {b : Circ} {env : VarEnv} {off : Nat}
    (hb : (b.toBaseCom aenv dim env (off + o.eval env aenv)).isSome = true) :
    ((Circ.embed o b).toBaseCom aenv dim env off).isSome = true := hb

/-- The compile-time branch: whichever arm is taken must lower. -/
theorem lower_ite {p : GPred} {a b : Circ} {env : VarEnv} {off : Nat}
    (ha : (a.toBaseCom aenv dim env off).isSome = true)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((Circ.ite p a b).toBaseCom aenv dim env off).isSome = true := by
  show (if p.eval env aenv then a.toBaseCom aenv dim env off
        else b.toBaseCom aenv dim env off).isSome = true
  cases p.eval env aenv
  · simpa using hb
  · simpa using ha

/-- **★ THE CONTROL RULE — and its side condition is the point.**

    A controlled block lowers exactly when the block lowers AND the control-introduction succeeds
    on the result.  ⚠ That second hypothesis is the wire-disjointness of the projector identity
    `ctrl-U = |0⟩⟨0|⊗I + |1⟩⟨1|⊗U`, which is FALSE when the control lies in the block's support —
    so it cannot be checked structurally, and it is a `W` obligation, not a compiler detail.
    `Com.control?_embedU_of_not_mem` is where a lane discharges it per leaf. -/
theorem lower_ctrl {q : GExpr} {b : Circ} {env : VarEnv} {off : Nat} {C : BaseCom dim}
    (hnotRz : ∀ t k : GExpr, b ≠ Circ.Rz t k)
    (hb : b.toBaseCom aenv dim env off = some C)
    (hc : (Com.control? (off + q.eval env aenv) C).isSome = true) :
    ((Circ.ctrl q b).toBaseCom aenv dim env off).isSome = true := by
  have harm : (Circ.ctrl q b).toBaseCom aenv dim env off
      = match b.toBaseCom aenv dim env off with
        | some bc => Com.control? (off + q.eval env aenv) bc
        | none    => none := by
    cases b <;> first
      | rfl
      | exact absurd rfl (hnotRz _ _)
  rw [harm, hb]; exact hc

/-- Ascending loops — at an ABSTRACT trip count. -/
theorem lower_forRange {v : String} {lo hi : GExpr} {b : Circ} {env : VarEnv} {off : Nat}
    (hb : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true) :
    ((Circ.forRange v lo hi b).toBaseCom aenv dim env off).isSome = true :=
  foldl_useq_isSome _ hb _ (some Com.cskip) rfl

theorem lower_forRangeH {v : String} {lo hi : GExpr} {b : Circ} {env : VarEnv} {off : Nat}
    (hb : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true) :
    ((Circ.forRangeH v lo hi b).toBaseCom aenv dim env off).isSome = true :=
  foldr_useq_isSome _ hb _

theorem lower_forRangeDown {v : String} {hi : GExpr} {b : Circ} {env : VarEnv} {off : Nat}
    (hb : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true) :
    ((Circ.forRangeDown v hi b).toBaseCom aenv dim env off).isSome = true :=
  foldl_useq_isSome _ hb _ (some Com.cskip) rfl

/-- **THE THREE ELIMINATION FACTS** — the constructors that never lower.  Stated so that a lane
    which fails to discharge `lowers` can see WHICH obstruction it hit. -/
theorem lower_call_never (n : String) (args : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) :
    (Circ.call n args m).toBaseCom aenv dim env off = none := rfl
theorem lower_prim_never (n : String) (args : List GExpr) (env : VarEnv) (off : Nat) :
    (Circ.prim n args).toBaseCom aenv dim env off = none := rfl


/-- The EQUATIONAL form of sequencing — it names the resulting term, which the `isSome` form does
    not.  Needed wherever a lane must say something about the lowering (e.g. `0 < comOps`) and not
    merely that it exists. -/
theorem lower_seq_eq {a b : Circ} {env : VarEnv} {off : Nat} {Ca Cb : BaseCom dim}
    (ha : a.toBaseCom aenv dim env off = some Ca)
    (hb : b.toBaseCom aenv dim env off = some Cb) :
    ((a ⨾ b).toBaseCom aenv dim env off) = some (Com.useq Ca Cb) := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [ha, hb]

/-- The ELABORATED form of an ascending loop lowers when every cell does.  ∀ trip count.
    (`Circ.instantiate` unrolls a `forRange` into this fold, so a lane that has already elaborated
    needs THIS rule and not `lower_forRange`.) -/
theorem lower_unrollAsc {g : Nat → Circ} {env : VarEnv} {off : Nat}
    (hg : ∀ k, ((g k).toBaseCom aenv dim env off).isSome = true) :
    ∀ n, ((FormalRV.Lang.unrollAsc g n).toBaseCom aenv dim env off).isSome = true := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [FormalRV.Lang.unrollAsc_succ]; exact lower_seq aenv ih (hg n)


/-- The ELABORATED head-first loop (`forRangeH`) lowers when every cell does.  ∀ trip count.
    ⚠ Generalised over the cell family, because `unrollHead` re-indexes it at each peel. -/
theorem lower_unrollHead :
    ∀ (n : Nat) (g : Nat -> Circ) (env : VarEnv) (off : Nat),
      (∀ k, ((g k).toBaseCom aenv dim env off).isSome = true) ->
      ((FormalRV.Lang.unrollHead g n).toBaseCom aenv dim env off).isSome = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
      intro g env off hg
      rw [FormalRV.Lang.unrollHead_succ]
      exact lower_seq aenv (hg 0) (ih (fun k => g (k + 1)) env off (fun k => hg (k + 1)))

/-- The descending accumulator `Circ.instantiate` builds for `forRangeDown`. -/
theorem lower_downFrom :
    ∀ (n : Nat) (g : Nat -> Circ) (env : VarEnv) (off : Nat) (seed : Circ),
      (∀ k, ((g k).toBaseCom aenv dim env off).isSome = true) ->
      ((seed).toBaseCom aenv dim env off).isSome = true ->
      ((FormalRV.Lang.downFrom g seed n).toBaseCom aenv dim env off).isSome = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hs; exact hs
  | succ n ih =>
      intro g env off seed hg hs
      rw [FormalRV.Lang.downFrom_succ]
      exact ih g env off _ hg (lower_seq aenv hs (hg n))

/-- The ELABORATED descending loop (`forRangeDown`) lowers when every cell does.  ∀ trip count. -/
theorem lower_unrollDown (g : Nat -> Circ) (env : VarEnv) (off : Nat) (n : Nat)
    (hg : ∀ k, ((g k).toBaseCom aenv dim env off).isSome = true) :
    ((FormalRV.Lang.unrollDown g n).toBaseCom aenv dim env off).isSome = true := by
  rw [FormalRV.Lang.unrollDown]
  exact lower_downFrom aenv n g env off Circ.skip hg (lower_skip aenv env off)

/-! ### CORRECTION — THE CONTROL SIDE CONDITION IS *SYNTACTIC*, AND THE RULE IS TOTAL

`lower_ctrl` above takes "control-introduction succeeds on the compiled body" as a HYPOTHESIS.
That is not knowing how to compile: it hands the caller a proof obligation about the TARGET.  The
standard discipline is the opposite one —

  * **freshness is a well-formedness condition on the SOURCE**: the control wire is not among the
    body's wires.  After elaboration every index is a literal, so this is decidable BY COMPUTATION;
  * **the compiler is then TOTAL** on well-formed input, and its per-leaf support test is
    DISCHARGED by a preservation lemma instead of being re-imposed on the user.

That preservation lemma is the missing piece and is proved below.  It also says what `ctrlFree` is
really for: not "exclude quantum control", but **the body of a control must itself be
control-free**.  Nested control is MULTI-control, a different compilation problem, and in this
development it is correctly a GADGET (`mcz` in `Exercise/Oracles.lean` builds it from `CCX` chains
and ancillas) rather than a compiler feature. -/

/-- The `CRz` arm's control-introduction, in isolation.  `.ctrl q (.Rz t k)` compiles to ONE
    `Com.embedU` whose support is exactly `{off+q, off+t}` (`GateLangLower.lean:105`), so freshness
    on the SOURCE wires `[q, t]` is already the per-leaf test `Com.control?` performs.

    Kept as a named lemma rather than inlined into the induction below: the case split there is on
    a constructor whose fields are inaccessible, and binding them by position is exactly the kind
    of silent misnaming this file exists to prevent. -/
private theorem control?_isSome_ctrl_Rz (q t k : GExpr) (env : VarEnv) (off : Nat)
    (C : BaseCom dim)
    (hC : (Circ.ctrl q (Circ.Rz t k)).toBaseCom aenv dim env off = some C)
    (w : Nat) (hw : ∀ u, u ∈ (Circ.ctrl q (Circ.Rz t k)).wires env aenv → w ≠ off + u) :
    (Com.control? w C).isSome = true := by
  have h1 := hw (q.eval env aenv) (by simp [Circ.wires])
  have h2 := hw (t.eval env aenv) (by simp [Circ.wires])
  cases Option.some.inj hC
  rw [Com.control?_embedU_of_not_mem _ _ (by simp [BaseUCom.Rz, BaseUCom.CNOT, h1, h2])]
  rfl

/-- **THE PRESERVATION LEMMA: freshness at the SOURCE discharges the compiler per-leaf test.**

    For a GROUND, measurement-free, control-free body: if `w` differs from every source wire
    shifted by the offset, then control-introduction SUCCEEDS on the compiled term.

    Groundness is what makes the induction finite AND the condition decidable — after elaboration
    there are no loops and no symbolic indices.  Measurement-freedom kills the two arms
    `Com.control?` refuses, by HYPOTHESIS rather than by a catch-all. -/
theorem control?_isSome_of_fresh :
    ∀ (c : Circ), FormalRV.Lang.isGround c = true → FormalRV.Lang.unitaryFrag c = true ->
      ctrlFree c = true ->
      ∀ (env : VarEnv) (off : Nat) (C : BaseCom dim),
        c.toBaseCom aenv dim env off = some C ->
        ∀ w : Nat, (∀ u, u ∈ c.wires env aenv → w ≠ off + u) ->
          (Com.control? w C).isSome = true := by
  intro c
  induction c with
  | skip =>
      intro _ _ _ env off C hC w _
      cases Option.some.inj hC; rfl
  | X q =>
      intro _ _ _ env off C hC w hw
      cases Option.some.inj hC
      rw [Com.control?_embedU_of_not_mem _ _
        (by simpa [BaseUCom.X] using hw _ (by simp [Circ.wires]))]
      rfl
  | H q =>
      intro _ _ _ env off C hC w hw
      cases Option.some.inj hC
      rw [Com.control?_embedU_of_not_mem _ _
        (by simpa [BaseUCom.H] using hw _ (by simp [Circ.wires]))]
      rfl
  | Rz q k =>
      intro _ _ _ env off C hC w hw
      cases Option.some.inj hC
      rw [Com.control?_embedU_of_not_mem _ _
        (by simpa [BaseUCom.Rz] using hw _ (by simp [Circ.wires]))]
      rfl
  | CX a b =>
      intro _ _ _ env off C hC w hw
      cases Option.some.inj hC
      have h1 := hw (a.eval env aenv) (by simp [Circ.wires])
      have h2 := hw (b.eval env aenv) (by simp [Circ.wires])
      rw [Com.control?_embedU_of_not_mem _ _ (by simp [BaseUCom.CNOT, h1, h2])]
      rfl
  | CCX a b c =>
      intro _ _ _ env off C hC w hw
      cases Option.some.inj hC
      have h1 := hw (a.eval env aenv) (by simp [Circ.wires])
      have h2 := hw (b.eval env aenv) (by simp [Circ.wires])
      have h3 := hw (c.eval env aenv) (by simp [Circ.wires])
      rw [Com.control?_embedU_of_not_mem _ _
        (by simp [FormalRV.BQAlgo.Gate.toUCom, BaseUCom.CCX, BaseUCom.H, BaseUCom.CNOT,
          BaseUCom.T, BaseUCom.TDAG, h1, h2, h3])]
      rfl
  | measure _ _ => intro _ h; exact absurd h (by simp [FormalRV.Lang.unitaryFrag])
  | cif _ _ _ => intro _ h; exact absurd h (by simp [FormalRV.Lang.unitaryFrag])
  -- ★ the controlled-PHASE sub-case, ADMITTED by the widened `ctrlFree` and discharged the same
  --   way `CX`/`CCX` are: the `CRz` arm is ONE `Com.embedU` whose support is exactly `{q, t}`,
  --   and freshness says `w` is neither.  Nested control is still refused by hypothesis, which
  --   is what the section header means by "the body of a control must itself be control-free".
  | ctrl q b _ =>
      intro _ _ hcf env off C hC w hw
      cases b
      case Rz => exact control?_isSome_ctrl_Rz aenv q _ _ env off C hC w hw
      all_goals exact absurd hcf (by simp [ctrlFree])
  | prim _ _ => intro _ _ _ _ _ _ hC; exact absurd hC (by simp [Circ.toBaseCom])
  | call _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | ite _ _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | forRange _ _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | forRangeH _ _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | forRangeDown _ _ _ _ => intro h; exact absurd h (by simp [FormalRV.Lang.isGround])
  | embed o b ih =>
      intro hg hu hcf env off C hC w hw
      refine ih (by simpa [FormalRV.Lang.isGround] using
                    (Bool.and_eq_true_iff.mp (by simpa [FormalRV.Lang.isGround] using hg)).2)
        (by simpa [FormalRV.Lang.unitaryFrag] using hu) (by simpa [ctrlFree] using hcf) env _ C hC w ?_
      intro u hu2
      have hmem : o.eval env aenv + u ∈ (Circ.embed o b).wires env aenv := by
        show o.eval env aenv + u ∈ (b.wires env aenv).map (fun v => o.eval env aenv + v)
        exact List.mem_map.mpr ⟨u, hu2, rfl⟩
      have := hw _ hmem
      omega
  | seq a b iha ihb =>
      intro hg hu hcf env off C hC w hw
      have g2 := Bool.and_eq_true_iff.mp (by simpa [FormalRV.Lang.isGround] using hg)
      have u2 := Bool.and_eq_true_iff.mp (by simpa [FormalRV.Lang.unitaryFrag] using hu)
      have f2 := Bool.and_eq_true_iff.mp (by simpa [ctrlFree] using hcf)
      cases ha : a.toBaseCom aenv dim env off with
      | none =>
          exfalso
          have : (a ⨾ b).toBaseCom aenv dim env off = none := by
            show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
                  | some x, some y => some (Com.useq x y) | _, _ => none) = none
            rw [ha]
          rw [this] at hC; exact absurd hC (by simp)
      | some Ca =>
        cases hb : b.toBaseCom aenv dim env off with
        | none =>
            exfalso
            have : (a ⨾ b).toBaseCom aenv dim env off = none := by
              show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
                    | some x, some y => some (Com.useq x y) | _, _ => none) = none
              rw [ha, hb]
            rw [this] at hC; exact absurd hC (by simp)
        | some Cb =>
            have hsplit : C = Com.useq Ca Cb := by
              rw [lower_seq_eq aenv ha hb] at hC; exact (Option.some.inj hC).symm
            subst hsplit
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
              (iha g2.1 u2.1 f2.1 env off Ca ha w
                (fun u hu3 => hw u (by simp only [Circ.wires, List.mem_append]; exact Or.inl hu3)))
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
              (ihb g2.2 u2.2 f2.2 env off Cb hb w
                (fun u hu3 => hw u (by simp only [Circ.wires, List.mem_append]; exact Or.inr hu3)))
            rw [Com.control?_useq w hx hy]; rfl

/-- **THE CONTROL RULE, TOTAL.**  A control over a ground, measurement-free, control-free body
    compiles, and the ONLY side condition is that the control wire is not among the body wires — a
    decidable check on the SOURCE.

    This is what `lower_ctrl` should have been.  The caller no longer proves anything about the
    target; well-formedness of the source is the whole obligation, which is where the spec norm
    already puts preconditions. -/
theorem lower_ctrl_of_fresh {q : GExpr} {b : Circ} {env : VarEnv} {off : Nat}
    (hnotRz : ∀ t k : GExpr, b ≠ Circ.Rz t k)
    (hg : FormalRV.Lang.isGround b = true) (hu : FormalRV.Lang.unitaryFrag b = true) (hcf : ctrlFree b = true)
    (hfresh : ∀ u, u ∈ b.wires env aenv → q.eval env aenv ≠ u)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((Circ.ctrl q b).toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hb
  refine lower_ctrl aenv hnotRz hC ?_
  exact control?_isSome_of_fresh aenv b hg hu hcf env off C hC _
    (fun u hu2 => by have := hfresh u hu2; omega)

/-- The controlled-PHASE arm bypasses control-introduction entirely and is unconditionally total.
    Kept separate on purpose: it is the second lowering for one construct that `CANONICAL.md`
    records as `CtrlArmStable`, and folding it into the general rule would hide that. -/
theorem lower_ctrl_Rz (q t k : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.ctrl q (Circ.Rz t k)).toBaseCom aenv dim env off).isSome = true := rfl


end Domain

/-! ### §1b.3 ★★★★★ THE TWO ANALYSES NOW AGREE ABOUT THEIR DOMAIN

`SPEC_NORM` makes correctness and resource INDEPENDENT: they share the elaborator and nothing else,
and §2's record enforces that structurally (`S`/`A` never mention `Cost`; `R` never mentions
`BaseCom`).  ⚠ Independent is not the same as unrelated.  **A term the compiler ACCEPTS must have a
cost** — otherwise the resource line is silently a statement about a SMALLER language than the
semantics line, and no reader can tell which one a program was checked against.

⚠⚠ **THIS SECTION USED TO CONTAIN THE REFUTATION.**  It shipped `cost_is_not_total_on_lowerable`,
whose witness was `ctrl 0 (H 1)` — a term `Circ.toBaseCom` accepts and the cost walk refused,
because the cost walk's control arms were pinned to `Gate.ctrlBy`'s three-gate domain while the
LOWERING had moved to the per-leaf `Com.control?` compile on 2026-08-13.  On 2026-08-20 the cost
model was widened to price what the lowering actually emits (`GateLang` §9a), and the obligation
is a THEOREM.  ★ `cost_is_total_on_lowerable` below REPLACES that refutation, and with it
`ShorR.controlled_toffoli_refutes_CostTotalOnLowerable` and
`ShorSlots.shor_R_blocker_is_the_cost_model`.

⚠ **IT IS AN INCLUSION AND CANNOT BE AN EQUALITY.**  `Com.control?` refuses one more thing than
the cost model can see: a control wire lying inside a leaf's `support`.  `Circ.costSymN` takes no
`VarEnv`/`ArrEnv`, so it cannot evaluate a wire to test that, and no widening of the cost model
could.  That side condition is a `W`-level obligation and stays there (`lower_ctrl_of_fresh`, §1b).
The theorem below is therefore "lowers ⇒ costed", never the converse. -/

/-- **★ THE COHERENCE PROPERTY THE TWO PATHS OWE EACH OTHER**, at one term. -/
def CostTotalOnLowerable (aenv : ArrEnv) (dim : Nat) (c : Circ) (env : VarEnv) (off : Nat) : Prop :=
  (c.toBaseCom aenv dim env off).isSome = true → (Circ.cost? env aenv c).isSome = true

section CostTotal
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment (measFree)

variable {dim : Nat} (aenv : ArrEnv)

/-- **A control compiles only over a MEASUREMENT-FREE command.**  `Com.control?`'s `meas` arm is
    `none` and its `useq` arm needs both halves, so a successful compile certifies the input had no
    `Com.meas` anywhere.

    This is the hypothesis-generator for the `.ctrl` case of the totality theorem: it is what lets
    the induction step from "the whole controlled term lowered" to "the body may be costed at a
    HIGHER control depth", which is the only place the depth index moves — and the only place the
    cost walk's two surviving refusals (`.measure`/`.cif` above depth 0) could have bitten. -/
theorem measFree_of_control? (w : Nat) :
    ∀ (C C' : BaseCom dim), Com.control? w C = some C' → measFree C := by
  intro C
  induction C with
  | cskip => intro _ _; exact trivial
  | embedU u => intro _ _; exact trivial
  | useq a b iha ihb =>
      intro C' h
      obtain ⟨a', b', ha, hb, _⟩ := Com.control?_useq_inv w h
      exact ⟨iha a' ha, ihb b' hb⟩
  | meas n c₁ c₂ _ _ => intro C' h; exact absurd h (by simp)

/-- The general `.ctrl` lowering arm, INVERTED — for a body that is not the special controlled-phase
    shape.  `Circ.toBaseCom` matches `.ctrl q (.Rz t k)` BEFORE `.ctrl q b`, so recovering the
    general equation needs the same `cases b` discharge `lower_ctrl` uses in the forward direction. -/
theorem ctrl_body_lowers {q : GExpr} {b : Circ} {env : VarEnv} {off : Nat} {C : BaseCom dim}
    (hnotRz : ∀ t k : GExpr, b ≠ Circ.Rz t k)
    (hC : (Circ.ctrl q b).toBaseCom aenv dim env off = some C) :
    ∃ bc, b.toBaseCom aenv dim env off = some bc
        ∧ Com.control? (off + q.eval env aenv) bc = some C := by
  have harm : (Circ.ctrl q b).toBaseCom aenv dim env off
      = match b.toBaseCom aenv dim env off with
        | some bc => Com.control? (off + q.eval env aenv) bc
        | none    => none := by
    cases b <;> first
      | rfl
      | exact absurd rfl (hnotRz _ _)
  rw [harm] at hC
  cases hb : b.toBaseCom aenv dim env off with
  | none => rw [hb] at hC; exact absurd hC (by simp)
  | some bc => rw [hb] at hC; exact ⟨bc, rfl, hC⟩

/-! #### The two fold shapes.

`Circ.costN?` folds LEFT for all three loop constructors.  `Circ.toBaseCom` folds left for
`forRange`/`forRangeDown` and RIGHT for `forRangeH` (head-first association, `GateLangLower.lean:197`).
So the transfer needs one INVERSION lemma per lowering shape — "the fold produced a term, therefore
every cell produced one, and measurement-freeness of the result reaches every cell" — plus one
TOTALITY lemma for the cost shape. -/

/-- The lowering's left-fold step, named so the inversion lemmas can talk about it. -/
private def useqL (F : Nat → Option (BaseCom dim)) :
    Option (BaseCom dim) → Nat → Option (BaseCom dim) :=
  fun acc k => match acc, F k with
    | some x, some y => some (Com.useq x y)
    | _, _ => none

/-- The lowering's right-fold step (`forRangeH`). -/
private def useqR (F : Nat → Option (BaseCom dim)) :
    Nat → Option (BaseCom dim) → Option (BaseCom dim) :=
  fun k acc => match F k, acc with
    | some x, some y => some (Com.useq x y)
    | _, _ => none

/-- The cost walk's left-fold step. -/
private def addL (G : Nat → Option Cost) : Option Cost → Nat → Option Cost :=
  fun acc k => match acc, G k with
    | some x, some y => some (x + y)
    | _, _ => none

private theorem useqL_none (F : Nat → Option (BaseCom dim)) (k : Nat) :
    useqL F none k = none := by
  show (match (none : Option (BaseCom dim)), F k with
        | some x, some y => some (Com.useq x y) | _, _ => none) = none
  cases F k <;> rfl

private theorem foldl_useqL_none (F : Nat → Option (BaseCom dim)) :
    ∀ (l : List Nat), l.foldl (useqL F) none = none
  | [] => rfl
  | k :: ks => by rw [List.foldl_cons, useqL_none]; exact foldl_useqL_none F ks

/-- **INVERTING THE LEFT LOWERING FOLD.**  If it produced `C` then the seed succeeded and every cell
    succeeded; and `measFree C` reaches both, because each is a `Com.useq` component of `C`. -/
private theorem foldl_useqL_pieces (F : Nat → Option (BaseCom dim)) :
    ∀ (l : List Nat) (acc : Option (BaseCom dim)) (C : BaseCom dim),
      l.foldl (useqL F) acc = some C →
      (∃ A, acc = some A ∧ (measFree C → measFree A))
        ∧ (∀ k ∈ l, ∃ Ck, F k = some Ck ∧ (measFree C → measFree Ck)) := by
  intro l
  induction l with
  | nil =>
      intro acc C h
      exact ⟨⟨C, h, fun hC => hC⟩, fun k hk => absurd hk (by simp)⟩
  | cons k ks ih =>
      intro acc C h
      rw [List.foldl_cons] at h
      obtain ⟨⟨B, hB, hBm⟩, hrest⟩ := ih _ C h
      cases hacc : acc with
      | none =>
          exfalso; rw [hacc, useqL_none] at hB; exact absurd hB (by simp)
      | some A =>
          cases hFk : F k with
          | none =>
              exfalso
              rw [hacc] at hB
              rw [show useqL F (some A) k = none from by
                    show (match (some A : Option (BaseCom dim)), F k with
                          | some x, some y => some (Com.useq x y) | _, _ => none) = none
                    rw [hFk]] at hB
              exact absurd hB (by simp)
          | some Ck =>
              rw [hacc] at hB
              rw [show useqL F (some A) k = some (Com.useq A Ck) from by
                    show (match (some A : Option (BaseCom dim)), F k with
                          | some x, some y => some (Com.useq x y) | _, _ => none) = _
                    rw [hFk]] at hB
              have hBeq : B = Com.useq A Ck := (Option.some.inj hB).symm
              subst hBeq
              refine ⟨⟨A, rfl, fun hC => (hBm hC).1⟩, ?_⟩
              intro j hj
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact ⟨Ck, hFk, fun hC => (hBm hC).2⟩
              · exact hrest j hj'

/-- **INVERTING THE RIGHT LOWERING FOLD** (`forRangeH`). -/
private theorem foldr_useqR_pieces (F : Nat → Option (BaseCom dim)) :
    ∀ (l : List Nat) (acc : Option (BaseCom dim)) (C : BaseCom dim),
      l.foldr (useqR F) acc = some C →
      ∀ k ∈ l, ∃ Ck, F k = some Ck ∧ (measFree C → measFree Ck) := by
  intro l
  induction l with
  | nil => intro acc C _ k hk; exact absurd hk (by simp)
  | cons k ks ih =>
      intro acc C h
      rw [List.foldr_cons] at h
      cases hFk : F k with
      | none =>
          exfalso
          rw [show useqR F k (ks.foldr (useqR F) acc) = none from by
                show (match F k, ks.foldr (useqR F) acc with
                      | some x, some y => some (Com.useq x y) | _, _ => none) = none
                rw [hFk]] at h
          exact absurd h (by simp)
      | some Ck =>
          cases hrest : ks.foldr (useqR F) acc with
          | none =>
              exfalso
              rw [show useqR F k (ks.foldr (useqR F) acc) = none from by
                    show (match F k, ks.foldr (useqR F) acc with
                          | some x, some y => some (Com.useq x y) | _, _ => none) = none
                    rw [hFk, hrest]] at h
              exact absurd h (by simp)
          | some R =>
              rw [show useqR F k (ks.foldr (useqR F) acc) = some (Com.useq Ck R) from by
                    show (match F k, ks.foldr (useqR F) acc with
                          | some x, some y => some (Com.useq x y) | _, _ => none) = _
                    rw [hFk, hrest]] at h
              have hCeq : C = Com.useq Ck R := (Option.some.inj h).symm
              subst hCeq
              intro j hj
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact ⟨Ck, hFk, fun hC => hC.1⟩
              · obtain ⟨Cj, hCj, hm⟩ := ih acc R hrest j hj'
                exact ⟨Cj, hCj, fun hC => hm hC.2⟩

/-- **THE COST FOLD IS TOTAL WHEN EVERY CELL IS.**  The `Option`-accumulating fold cannot refuse
    once no step refuses. -/
private theorem foldl_addL_isSome (G : Nat → Option Cost) :
    ∀ (l : List Nat) (acc : Option Cost),
      acc.isSome = true → (∀ k ∈ l, (G k).isSome = true) →
      (l.foldl (addL G) acc).isSome = true := by
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons k ks ih =>
      intro acc hacc hall
      rw [List.foldl_cons]
      refine ih _ ?_ (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hacc
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall k (List.mem_cons_self ..))
      show (match acc, G k with | some x, some y => some (x + y) | _, _ => none).isSome = true
      rw [hx, hy]; rfl

/-- ★★★★★ **THE GENERAL FORM: A TERM THE COMPILER ACCEPTS HAS A COST, AT EVERY CONTROL DEPTH THE
    LOWERING CAN REACH.**

    The induction needs `n` generalised — the `.ctrl` case costs its body at `n + 1` — and it needs
    ONE extra hypothesis, `n = 0 ∨ measFree C`, because the two refusals the cost walk KEEPS
    (`.measure` and `.cif` above depth 0) are exactly the two the LOWERING keeps as well, and the
    lowering keeps them via `Com.control?`'s `meas` arm rather than via a depth counter.  At
    depth 0 the disjunct is free; above 0 it is supplied by `measFree_of_control?` at the `.ctrl`
    node that raised the depth in the first place.  That is the whole content of the proof: the
    inclusion closes because the two rails refuse for THE SAME REASON, expressed differently.

    ⚠ It is an inclusion, not an equivalence — `Com.control?` also refuses a control lying inside a
    leaf's support, a `W`-level side condition the cost model cannot see. -/
theorem costN?_isSome_of_lowers :
    ∀ (c : Circ) (n : Nat) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      c.toBaseCom aenv dim env off = some C →
      (n = 0 ∨ measFree C) →
      (c.costN? n env aenv).isSome = true := by
  intro c
  induction c with
  | skip => intro n env off C _ _; rfl
  | X q => intro n env off C _ _; exact xCtrlCost_isSome n
  | CX a b => intro n env off C _ _; exact xCtrlCost_isSome (n + 1)
  | CCX a b c => intro n env off C _ _; exact xCtrlCost_isSome (n + 2)
  | H q => intro n env off C _ _; exact hCtrlCost_isSome n
  | Rz q k =>
      intro n env off C _ _
      show (match n with
            | 0 => some (rzCost (k.eval env aenv))
            | 1 => some (crzCost (k.eval env aenv))
            | m + 2 => some (rzCtrlCost m)).isSome = true
      match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
  -- ★ `.measure` KEEPS its refusal above depth 0 — and so does the lowering, because a `Com.meas`
  --   is not `measFree`, so `Com.control?` refused it.  The disjunct therefore forces `n = 0`.
  | measure q r =>
      intro n env off C hC hn
      have hCeq : C = Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (r.eval env aenv))) Com.cskip := (Option.some.inj hC).symm
      subst hCeq
      rcases hn with rfl | hm
      · rfl
      · exact absurd hm (by simp [measFree])
  | prim nm args => intro n env off C hC _; exact absurd hC (by simp [Circ.toBaseCom])
  | call nm args pl => intro n env off C hC _; exact absurd hC (by simp [Circ.toBaseCom])
  -- ★ `.cif` — same argument as `.measure`: it lowers to a `Com.meas`, so it too is refused above
  --   depth 0 by BOTH rails, and at depth 0 the body is costed at depth 0.
  | cif ce bd ih =>
      intro n env off C hC hn
      cases hb : bd.toBaseCom aenv dim env off with
      | none =>
          exfalso
          rw [show (Circ.cif ce bd).toBaseCom aenv dim env off = none from by
                show (match bd.toBaseCom aenv dim env off with
                      | some b' => some (Com.meas (ce.eval env aenv) b' Com.cskip)
                      | none => none) = none
                rw [hb]] at hC
          exact absurd hC (by simp)
      | some Cb =>
          have hCeq : C = Com.meas (ce.eval env aenv) Cb Com.cskip := by
            rw [show (Circ.cif ce bd).toBaseCom aenv dim env off
                  = some (Com.meas (ce.eval env aenv) Cb Com.cskip) from by
                  show (match bd.toBaseCom aenv dim env off with
                        | some b' => some (Com.meas (ce.eval env aenv) b' Com.cskip)
                        | none => none) = _
                  rw [hb]] at hC
            exact (Option.some.inj hC).symm
          subst hCeq
          rcases hn with rfl | hm
          · exact ih 0 env off Cb hb (Or.inl rfl)
          · exact absurd hm (by simp [measFree])
  -- ★★ THE CASE THE WHOLE THEOREM IS ABOUT.
  | ctrl qe bd ih =>
      intro n env off C hC _
      show (Circ.costN? (n + 1) env aenv bd).isSome = true
      by_cases hRz : ∀ t k : GExpr, bd ≠ Circ.Rz t k
      · obtain ⟨bc, hbc, hctl⟩ := ctrl_body_lowers aenv hRz hC
        exact ih (n + 1) env off bc hbc (Or.inr (measFree_of_control? _ _ _ hctl))
      · -- the controlled-PHASE arm: it has its own lowering and its own price at every depth,
        -- so no hypothesis about the lowered term is needed at all.
        push_neg at hRz
        obtain ⟨t, k, rfl⟩ := hRz
        show (match n + 1 with
              | 0 => some (rzCost (k.eval env aenv))
              | 1 => some (crzCost (k.eval env aenv))
              | m + 2 => some (rzCtrlCost m)).isSome = true
        match n with
        | 0 => rfl
        | _ + 1 => rfl
  | embed oe bd ih =>
      intro n env off C hC hn
      exact ih n env (off + oe.eval env aenv) C hC hn
  | ite pe ba bb iha ihb =>
      intro n env off C hC hn
      show (if pe.eval env aenv then Circ.costN? n env aenv ba
            else Circ.costN? n env aenv bb).isSome = true
      cases hp : pe.eval env aenv
      · simp only [Bool.false_eq_true, if_false]
        refine ihb n env off C ?_ hn
        rw [show (Circ.ite pe ba bb).toBaseCom aenv dim env off
              = bb.toBaseCom aenv dim env off from by
              show (if pe.eval env aenv then ba.toBaseCom aenv dim env off
                    else bb.toBaseCom aenv dim env off) = _
              rw [hp]; rfl] at hC
        exact hC
      · simp only [if_true]
        refine iha n env off C ?_ hn
        rw [show (Circ.ite pe ba bb).toBaseCom aenv dim env off
              = ba.toBaseCom aenv dim env off from by
              show (if pe.eval env aenv then ba.toBaseCom aenv dim env off
                    else bb.toBaseCom aenv dim env off) = _
              rw [hp]; rfl] at hC
        exact hC
  | seq ba bb iha ihb =>
      intro n env off C hC hn
      cases ha : ba.toBaseCom aenv dim env off with
      | none =>
          exfalso
          rw [show (ba ⨾ bb).toBaseCom aenv dim env off = none from by
                show (match ba.toBaseCom aenv dim env off, bb.toBaseCom aenv dim env off with
                      | some x, some y => some (Com.useq x y) | _, _ => none) = none
                rw [ha]] at hC
          exact absurd hC (by simp)
      | some Ca =>
        cases hb : bb.toBaseCom aenv dim env off with
        | none =>
            exfalso
            rw [show (ba ⨾ bb).toBaseCom aenv dim env off = none from by
                  show (match ba.toBaseCom aenv dim env off, bb.toBaseCom aenv dim env off with
                        | some x, some y => some (Com.useq x y) | _, _ => none) = none
                  rw [ha, hb]] at hC
            exact absurd hC (by simp)
        | some Cb =>
            have hCeq : C = Com.useq Ca Cb := by
              rw [lower_seq_eq aenv ha hb] at hC; exact (Option.some.inj hC).symm
            subst hCeq
            have hna : n = 0 ∨ measFree Ca := hn.imp id (fun h => h.1)
            have hnb : n = 0 ∨ measFree Cb := hn.imp id (fun h => h.2)
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (iha n env off Ca ha hna)
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ihb n env off Cb hb hnb)
            show (match Circ.costN? n env aenv ba, Circ.costN? n env aenv bb with
                  | some x, some y => some (x + y) | _, _ => none).isSome = true
            rw [hx, hy]; rfl
  | forRange v lo hi bd ih =>
      intro n env off C hC hn
      refine foldl_addL_isSome _ _ (some {}) rfl ?_
      intro k _
      obtain ⟨Ck, hCk, hm⟩ :=
        (foldl_useqL_pieces (fun k => bd.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off)
          (List.range (hi.eval env aenv - lo.eval env aenv)) (some Com.cskip) C hC).2 k (by
            simpa using ‹k ∈ List.range (hi.eval env aenv - lo.eval env aenv)›)
      exact ih n ((v, lo.eval env aenv + k) :: env) off Ck hCk (hn.imp id hm)
  | forRangeH v lo hi bd ih =>
      intro n env off C hC hn
      refine foldl_addL_isSome _ _ (some {}) rfl ?_
      intro k _
      obtain ⟨Ck, hCk, hm⟩ :=
        foldr_useqR_pieces (fun k => bd.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off)
          (List.range (hi.eval env aenv - lo.eval env aenv)) (some Com.cskip) C hC k
          (by simpa using ‹k ∈ List.range (hi.eval env aenv - lo.eval env aenv)›)
      exact ih n ((v, lo.eval env aenv + k) :: env) off Ck hCk (hn.imp id hm)
  | forRangeDown v hi bd ih =>
      intro n env off C hC hn
      refine foldl_addL_isSome _ _ (some {}) rfl ?_
      intro k _
      obtain ⟨Ck, hCk, hm⟩ :=
        (foldl_useqL_pieces (fun k => bd.toBaseCom aenv dim ((v, k) :: env) off)
          ((List.range (hi.eval env aenv)).reverse) (some Com.cskip) C hC).2 k
          (by simpa using ‹k ∈ (List.range (hi.eval env aenv)).reverse›)
      exact ih n ((v, k) :: env) off Ck hCk (hn.imp id hm)

/-- ★★★★★ **A TERM THE COMPILER ACCEPTS HAS A COST.**

    This is `cost_is_not_total_on_lowerable` with the sign flipped, and the flip is the whole point
    of the 2026-08-20 cost-model repair.  The old witness — `ctrl 0 (H 1)`, a controlled Hadamard —
    now costs `{ cliff := 2, rot := 4 }`: the `controlled_R` block `BaseUCom.control` really emits.

    ⇒ The resource line and the semantics line are statements about the SAME language.  A reader of
    a `GadgetSpec` no longer has to ask which of the two a program was checked against. -/
theorem cost_is_total_on_lowerable :
    ∀ (aenv : ArrEnv) (dim : Nat) (c : Circ) (env : VarEnv) (off : Nat),
      CostTotalOnLowerable aenv dim c env off := by
  intro aenv dim c env off hlow
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hlow
  exact costN?_isSome_of_lowers aenv c 0 env off C hC (Or.inl rfl)

/-- ★ **THE OLD WITNESS, PRICED.**  Kept as an anti-vacuity pin: the term that used to refute the
    obligation is exhibited with the number the repaired model gives it, so a future narrowing of
    the cost walk fails HERE rather than silently reinstating the refutation. -/
theorem controlled_H_now_costs :
    Circ.cost? [] [] (Circ.ctrl (.lit 0) (Circ.H (.lit 1))) = some { cliff := 2, rot := 4 } := rfl

/-- ★ And a controlled Toffoli — the `FormalRV/Lang/ExJK_ModExp.lean` §5 witness — is 6 Toffolis
    and 9 controlled rotations, with NO borrowed ancilla. -/
theorem controlled_toffoli_now_costs :
    Circ.cost? [] [] (Circ.ctrl (.lit 0) (Circ.CCX (.lit 1) (.lit 2) (.lit 3)))
      = some { t := 42, toff := 6, cliff := 18, rot := 36 } := rfl

end CostTotal

/-! ## §2. THE RECORD -/

/-- **★★★★★★ ONE GADGET, ONE SPEC, FIVE CATEGORIES, EVERY LINE A FIELD.**

`SPEC_NORM.md`'s priority order, top to bottom.  `none` is expressible (`W := fun _ _ => True`,
`A := fun _ _ => True` for "none borrowed") but OMISSION IS NOT: a lane that skips `A` cannot
construct the record.

The circuit is a field, and so is the environment that resolves its `call`s — that second half is
what `LoweringCert` got wrong by baking in `envReady`. -/
structure GadgetSpec where
  /-- The gadget's name.  The norm's theorem names are `<name>_W` … `<name>_N`. -/
  name : String
  /-- ★ **THE CIRCUIT.**  A field, not an afterthought. -/
  prog : Circ
  /-- ★ **WHERE ITS `call`s RESOLVE.**  A field — `LoweringCert` hard-coded this and became
      uninhabitable outside one column. -/
  genv : GadgetEnv
  /-- ★ Array parameters (`§4 Lookup`'s table `T`).  A field for the same reason. -/
  aenv : ArrEnv
  /-- Elaboration fuel at each parameter point.  `Lang.circUnitary?`'s proved-sufficient default is
      `depth prog`; a lane that needs more says so HERE rather than inside a proof. -/
  fuel : VarEnv → Nat

  -- ══ `W` — WELL-FORMEDNESS, HIGHEST PRIORITY ══
  /-- ★ **THE PRECONDITION**, as a FIELD over `(dim, env)`: reading the record tells you which
      parameter points the spec claims, without reading any proof (`GadgetCert`'s one good idea).
      Wire distinctness, band-fits-`dim`, arity, `n ≥ 1` all live here.  The language cannot state
      them, so absent from this field means absent, full stop. -/
  W : Nat → VarEnv → Prop

  -- ══ `S` — SEMANTIC ACTION, ON THE CANONICAL PATH ══
  /-- ★ **THE GUARANTEE**, about the LOWERING of `prog` — not about a map that happens to be
      mentioned nearby.  `CircuitCert.realizes` is the precedent: the obligation's type names the
      circuit, so the circuit cannot be decoration. -/
  S : ∀ dim : Nat, VarEnv → BaseCom dim → Prop
  /-- ⚠ **THE ANTI-VACUITY GUARD FOR `S`, AND IT IS MANDATORY.**  `S_holds` alone is vacuous if the
      lowering is `none` (`LoweringCert` D1: `none = none`) or `cskip` (D2/D3: a zero-trip loop, and
      a `useq` chain of `cskip`s passes both retired shape tests). -/
  lowers : ∀ (dim : Nat) (env : VarEnv), W dim env →
    ∃ C : BaseCom dim,
      (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C ∧ 0 < comOps C
  /-- ⚠ **AND NO LOOP IS EMPTY AT A `W`-ADMITTED POINT** (`LoweringCert` D5).  Without this a lane
      can take `W := True` and "prove" `S` at `n = 0`, where four of the repo's six G25 loops already
      succeed vacuously.  This is what forces `W` to exclude the degenerate parameter points. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), W dim env →
    loopsRun aenv env (elabAt genv aenv (fuel env) env prog) = true
  /-- **THE `S` OBLIGATION.**  ∀-parametric in `dim` and `env` by construction. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → ∀ C : BaseCom dim,
    (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C → S dim env C

  -- ══ `A` — ANCILLA CLEANLINESS, MANDATORY, NEVER FOLDED INTO `S` ══
  /-- ★ **WHAT MUST BE CLEAN.**  Its own field because no value proof detects its failure.
      "None borrowed" is written `fun _ _ => True` — explicitly.  Omission is not the same as none,
      and here omission does not typecheck. -/
  A : Nat → VarEnv → Prop
  A_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → A dim env

  -- ══ `R` — RESOURCE, AN INDEPENDENT PATH SHARING ONLY THE PROGRAM ══
  /-- Parameters fixed at compile time for costing (window widths; `§4 Lookup`'s recursion guard).
      ⚠ **THE LOOP BOUNDS MUST NOT BE HERE** — `peval1` folds only `known`-decidable `ite`s and
      leaves every loop symbolic, which is what keeps `R` a spec rather than a per-size test. -/
  rknown : VarEnv
  /-- Call-inlining fuel for `pevalAt`.  Unrelated to `fuel`: that one elaborates, this one does not. -/
  rfuel : Nat
  /-- ★ **THE COUNT**, as a predicate on the SYMBOLIC cost.  Nothing in this field's type mentions
      `BaseCom`, `c_eval` or a matrix — that is the independence of the two paths, structurally. -/
  R_count : CostExpr → Prop
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt genv aenv rknown rfuel prog) = some ce ∧ R_count ce
  /-- ★ **DEPTH IS A PARALLELISM CLAIM** and gets its own field, because where depth is below the
      gate count the wire-disjointness argument IS the obligation.  `ExG_NestedShape.lean:1181` and
      `ExI_Adder`'s two-sided layering model are the shapes to reuse; "none claimed" is `True`. -/
  R_depth : Prop
  R_depth_holds : R_depth

  -- ══ `N` — NON-VACUITY, GUARDS ALL OF THE ABOVE ══
  /-- ★ **A STATE THE GADGET MOVES.**  An ∃-statement; a `∀ f, f = f` here is the defect
      `GadgetSpecLedger.lean:305` documents. -/
  N_moves : Prop
  N_moves_holds : N_moves
  /-- ★ **A NAMED CONFIGURATION WHERE THE SPEC IS FALSE**, stated so that the FIELD IS ITS REFUTATION
      (`G25ProgramSpec`'s `hHead_can_fail`, `flipCert_does_not_match_itself`).  A lane that cannot
      name one has not written a spec. -/
  N_false_at : Prop
  N_refuted : ¬ N_false_at

/-! ## §3. THE RECORD IS LOAD-BEARING — what any `GadgetSpec` yields, with no extra hypothesis -/

/-- **★★★★★ `S` HOLDS ON THE PROGRAM'S OWN LOWERING, AND THAT LOWERING DOES SOMETHING.**

From an ARBITRARY `GadgetSpec` at any `W`-admitted point: the elaboration of `prog` lowers, the
result performs at least one operation, and `S` holds of it.  This is the theorem that cannot be
stated for `GadgetCert` — it has no circuit to name — and it is the formal content of "the spec is
proved on the real circuit". -/
theorem GadgetSpec.S_on_the_circuit (G : GadgetSpec) (dim : Nat) (env : VarEnv)
    (hw : G.W dim env) :
    ∃ C : BaseCom dim,
      (elabAt G.genv G.aenv (G.fuel env) env G.prog).toBaseCom G.aenv dim env 0 = some C
        ∧ 0 < comOps C
        ∧ G.S dim env C := by
  obtain ⟨C, hC, hops⟩ := G.lowers dim env hw
  exact ⟨C, hC, hops, G.S_holds dim env hw C hC⟩

/-- **★★★★★ THE `R` FIELD IS ∀-PARAMETRIC BY CONSTRUCTION.**

One symbolic cost expression satisfies `R_count`, and it computes the shipped concrete count
`Circ.costN?` at EVERY environment and EVERY array environment.  So an R-spec discharged through
this field is a statement about all sizes, not a measurement at one.

REUSE: `CostSym.costSymN_sound`, unchanged.  Nothing here elaborates. -/
theorem GadgetSpec.R_holds_at_every_env (G : GadgetSpec) :
    ∃ ce : CostExpr, G.R_count ce ∧
      ∀ (env' : VarEnv) (aenv' : ArrEnv),
        Circ.costN? 0 env' aenv' (Circ.pevalAt G.genv G.aenv G.rknown G.rfuel G.prog)
          = some (ce.eval env' aenv') := by
  obtain ⟨ce, hsym, hR⟩ := G.R_holds
  exact ⟨ce, hR, fun env' aenv' =>
    costSymN_sound aenv' (Circ.pevalAt G.genv G.aenv G.rknown G.rfuel G.prog) 0 ce env' hsym⟩

/-! ## §4. NON-VACUITY — the bar admits a real gadget

⚠ `LoweringCert`'s lesson: a structure nothing can satisfy blocks defects by blocking everything.
The witness below is deliberately the SMALLEST honest one — one `CNOT`, at ABSTRACT `dim`, mirroring
`SignedLoweringCert.lean:185`'s `cxCert`.  It is an INHABITATION check, not a spec: rule 3 says
instantiation is a sanity check and never the claim. -/

/-- The probe program: one `CNOT`, wires `0` and `1`. -/
def probeProg : Circ := Circ.CX (.lit 0) (.lit 1)

/-- **★★★★★ EVERY FIELD DISCHARGED, INCLUDING THE FOUR ANTI-VACUITY ONES.**

`lowers` needs a concrete `BaseCom` with `0 < comOps` — a `cskip` or a gateless `useq` cannot supply
it.  `N_refuted` needs a configuration that is actually false. -/
noncomputable def probeSpec : GadgetSpec where
  name := "probe"
  prog := probeProg
  genv := []
  aenv := []
  fuel := fun _ => 1
  W := fun dim _ => 0 < dim
  S := fun dim _ C => ∀ ρ : DensityMat dim,
    c_eval C ρ = uc_eval (BaseUCom.CNOT 0 1) * ρ * (uc_eval (BaseUCom.CNOT 0 1))ᴴ
  lowers := fun _ _ _ => ⟨Com.embedU (BaseUCom.CNOT 0 1), rfl, Nat.zero_lt_one⟩
  loopsLive := fun _ _ _ => rfl
  S_holds := fun dim _ hw C hC => by
    have hCe : (Com.embedU (BaseUCom.CNOT 0 1) : BaseCom dim) = C := Option.some.inj hC
    subst hCe
    exact c_eval_of_comUnitary hw _ _ rfl
  A := fun _ _ => True                     -- none borrowed, written explicitly
  A_holds := fun _ _ _ => trivial
  rknown := []
  rfuel := 0
  R_count := fun ce => ce.eval [] [] = { cliff := 1 }
  R_holds := ⟨.lit { cliff := 1 }, rfl, rfl⟩
  R_depth := True                          -- one gate: no parallelism claimed
  R_depth_holds := trivial
  -- ⚠ A PROBE STANDS IN FOR THE STATE-MOVEMENT CLAIM.  A real lane MUST state `N_moves` on
  -- `c_eval` (or on `uc_eval` through `Lang.circUnitary?`).  Here it is only "the lowering is not
  -- the empty program", which is the weakest honest reading and is marked as such.
  -- ★ `Circ.applyNat` is DELIBERATELY not used: `SEMANTICS_ALLOWLIST` tags it LEGACY and
  -- `ExI_Adder.lean:56` records that no legacy rail may appear in an obligation.
  N_moves := ∃ C : BaseCom 2,
    (elabAt [] [] 1 [] probeProg).toBaseCom [] 2 [] 0 = some C ∧ 0 < comOps C
  N_moves_holds := ⟨Com.embedU (BaseUCom.CNOT 0 1), rfl, Nat.zero_lt_one⟩
  -- ★ THE DISCRIMINATION CHECK ON `R_count`: it must NOT also accept a two-Clifford cost.
  N_false_at := (CostExpr.lit { cliff := 2 }).eval [] [] = ({ cliff := 1 } : Cost)
  N_refuted := by
    intro h
    have h1 : (2 : Nat) = 1 := congrArg Cost.cliff h
    omega

/-- …and the witness really is the probe program, not a lookalike. -/
theorem probeSpec_prog : probeSpec.prog = probeProg := rfl

/-- ⚠ **THE GUARD FIELDS ARE NOT FREE.**  The degenerate witnesses that fooled earlier rounds —
`cskip`, and a `useq` chain of `cskip`s — both have `comOps = 0`, so neither can supply `lowers`;
and a zero-trip loop fails `loopsLive`.  This is the bar `SignedLoweringCert` set, re-erected here. -/
theorem probeSpec_guards_are_real {dim : Nat} :
    comOps (Com.cskip : BaseCom dim) = 0
      ∧ comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 0) (Circ.X (.lit 0))) = false
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.lit 0))) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5. ⚠ THE THREE RESIDUALS THE LANES INHERIT — stated, not implied

**(a) `S` FOR A MEASURED PROGRAM HAS NO HELPER YET.**  `§1 DJ`, `§3 MeasAdder` and `§5 Shor` all
measure, so their `S` is a probability statement over `c_eval` on a density operator, not a ket
equation.  `circUnitary?` returns `none` on them BY DESIGN (`Unitary.lean:781`, `:789` — `.cif`
lowers to `Com.meas`).  The `S` field's type admits it (`c_eval` is a channel), but `FormalRV/Lang/`
ships no probability read-off, so the S-lane must build one AS A MERGE.

**(b) ✅ CLOSED 2026-08-17 — `R` IS NO LONGER BLOCKED BY `.inv`.**  This residual used to read:
*"`Circ.costSymN` returns `none` on `.inv`, so `Circ.costSym (Circ.pevalAt …) = none` for Grover at
every `rknown`/`rfuel`"* — Grover's `mcz` uncomputes its AND chain with `Circ.inv`
(`Exercise/Oracles.lean`).  That refusal is GONE: `Circ.costN?`, `Circ.costSymN` and
`Layering.opSupports` now charge an `.inv` its BODY'S tally, in lockstep, under the single guard
`Circ.revCostOk` (`GateLang.lean` §8b).  `costSymN_sound` is re-proved through the paired arm, so
the two walks still agree.

⚠ THE PAIRING IS THE WHOLE POINT: widening one side alone would have made `costSymN_sound` FALSE,
not merely unproved.  And the guard is load-bearing rather than decorative — a NESTED `.inv` fails
it (`Circ.reverse` PEELS the node, so the tallies genuinely differ), which
`nested_inv_still_blocks_the_symbolic_cost` compiles.

⚠ `Circ.peval1` STILL PRESERVES `.inv` (`GateLang.lean:493`), and that is now a feature rather than
the blocker: the node survives partial evaluation and is COSTED where it stands, instead of having
to be unrolled by `Circ.instantiate` first.

**(c) ALL FIVE PROGRAMS HAVE `Circ.costSym = none` AS WRITTEN**, because `costSymN` refuses `.call`
and all five are call-based — which is exactly why `R_holds` is stated on `Circ.pevalAt … prog` and
not on `prog`. -/

/-- ⚠ **RESIDUAL (c), AS A COMPILED FACT.**  A `.call` has no symbolic cost, so `R` must be stated
downstream of `pevalAt` — the reason the record carries `rknown` and `rfuel` at all. -/
theorem call_blocks_the_symbolic_cost :
    Circ.costSym (Circ.call "anything" [] MapExpr.idM) = none := rfl

#verify_clean Exercise.Spec.loopsRun_of_isGround
#verify_clean Exercise.Spec.comReady_does_not_imply_lowering
#verify_clean Exercise.Spec.ctrlFree_is_the_missing_conjunct
#verify_clean Exercise.Spec.toBaseCom_isSome_of_comReady_ctrlFree
#verify_clean Exercise.Spec.lower_skip
#verify_clean Exercise.Spec.lower_X
#verify_clean Exercise.Spec.lower_CX
#verify_clean Exercise.Spec.lower_CCX
#verify_clean Exercise.Spec.lower_H
#verify_clean Exercise.Spec.lower_Rz
#verify_clean Exercise.Spec.lower_measure
#verify_clean Exercise.Spec.lower_seq
#verify_clean Exercise.Spec.lower_cif
#verify_clean Exercise.Spec.lower_embed
#verify_clean Exercise.Spec.lower_ite
#verify_clean Exercise.Spec.lower_ctrl
#verify_clean Exercise.Spec.lower_forRange
#verify_clean Exercise.Spec.lower_forRangeH
#verify_clean Exercise.Spec.lower_forRangeDown
#verify_clean Exercise.Spec.lower_call_never
#verify_clean Exercise.Spec.lower_prim_never
#verify_clean Exercise.Spec.lower_seq_eq
#verify_clean Exercise.Spec.lower_unrollAsc
#verify_clean Exercise.Spec.lower_unrollHead
#verify_clean Exercise.Spec.lower_downFrom
#verify_clean Exercise.Spec.lower_unrollDown
#verify_clean Exercise.Spec.control?_isSome_of_fresh
#verify_clean Exercise.Spec.lower_ctrl_of_fresh
#verify_clean Exercise.Spec.lower_ctrl_Rz
#verify_clean Exercise.Spec.cost_is_total_on_lowerable
#verify_clean Exercise.Spec.costN?_isSome_of_lowers
#verify_clean Exercise.Spec.measFree_of_control?
#verify_clean Exercise.Spec.ctrl_body_lowers
#verify_clean Exercise.Spec.GadgetSpec.S_on_the_circuit
#verify_clean Exercise.Spec.GadgetSpec.R_holds_at_every_env
#verify_clean Exercise.Spec.probeSpec_prog
#verify_clean Exercise.Spec.probeSpec_guards_are_real
#verify_clean Exercise.Spec.call_blocks_the_symbolic_cost

end Exercise.Spec
