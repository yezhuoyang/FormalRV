/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadFrameTransport
  ═════════════════════════════════════════════════════════════
  ★★★★★ **THE READ FRAME TRANSPORT — the three named pieces, at the circuit level.**

  `Seam/ReadInstantiation.lean` reduced part (C) of the seam to ONE open link, `ReadMatchesPrototype`,
  and named the three — and only three — differences between the frozen program's read stage and the
  recycled prototype `RecycledLadderCapstone.recycledLadderStageRec`:

    R1  **the recording gate.**  `Circ.mzRecord q rec` lowers to TWO `Com.meas` nodes at the same wire
        (`Circ.mzRecord = measure q ; cif q (CX q rec ; X q)`, `GateLang.lean:222`), whereas the
        prototype's tail is the SINGLE `Com.meas 0 (recordResetBody 0 (rec k)) cskip`.
    R2  **ladder direction / index frame.**  TWO separate things, and this module closes only one of
        them — see the scope note below.
          (a) INDEX FRAME: `toBaseCom`'s `.forRange` arm folds over `List.range (hi−lo)` with the
              loop variable substituted as `lo + k` (`GateLangLower.lean:126-132`); the prototype
              folds over `List.range' (k+1) (w−(k+1))` with the element itself as the fold index.
          (b) STAGE ORDER: the program reads ASCENDING in `i`; the prototype counts DOWN
              (`recycledLadderCountdown`, `k = w−1 … 0`).
    R3  **register width.**  The prototype recycles the single wire `0`; the program recycles `wExp`
        wires per window, one per bit `i`, at `expWire + i`.

  ⚠ **WHAT THIS MODULE ACTUALLY ESTABLISHES — corrected 2026-08-01 after an adversarial audit.**

  The audit's charge, which was reproduced and is FAIR: the transport target `ladderStageRecAt` is
  DEFINED IN THIS FILE, generalised until it matches the program term-for-term, so R2 and R3 are not
  "consumed" so much as absorbed into parameters.  The honest ledger:

  * **R1 is genuine new mathematical content** — measurement idempotence, §1.
  * **The lowering is TOTAL and has an explicit closed form** (`frozenReadInner_toBaseCom`,
    `frozenReadBody_toBaseCom`).  That is real and load-bearing: `toBaseCom!` is `.getD Com.cskip`,
    so a `none` would silently make every downstream weld a theorem about `skip`.
  * **`ladderStageRecAt` is a FAITHFUL generalisation** of `recycledLadderStageRec`
    (`ladderStageRecAt_zero_eq_prototype`, by `rfl`) — at wire `0` and at the PROTOTYPE's own index
    set `List.range' (k+1) (w−(k+1))`.
  * ✅ **The PROGRAM-instance identification now EXISTS** — `Seam/ReadPrototypeIdentification`.
    `readStageAt_is_shifted_prototype` proves the frozen program's read stage IS
    `shiftCom M (recycledLadderStageRec …)` at explicit, CONSTRUCTED prototype parameters, where
    `shiftCom` is the uniform wire relabelling `q ↦ M + q`.  The only side condition is that the
    record band sits at or above the recycled wire.  An earlier version of this header said no such
    theorem existed; that is now out of date, and this is the correction.
  * ✅ **`foldl_range'_eq_foldl_range` (R2a) IS used** — by `ReadPrototypeIdentification.ladderStageRecAt_reindex`,
    which is what converts the prototype's `List.range'` ladder into `toBaseCom`'s `List.range` frame.
    An earlier version of this header called it proved-but-unused; that was true when written.

  With that stated, the contents:

    §1  R1 — `mzRecordLowered_c_eval`: the leading measure-and-forget is absorbed by the recording
        measurement at the same wire.  The mechanism is projector idempotence + orthogonality
        (`proj_mul_proj`, `proj_mul_proj_ne`), which is exactly where the SAME-WIRE hypothesis enters:
        at different wires the cross term does not vanish and there is no collapse.
        `mzRecord_toBaseCom_eq` is the `rfl` anchor to `Circ.mzRecord` itself — the LHS is the frozen
        program's gate, not a lookalike.
    §2  R2(a) — `foldl_range'_eq_foldl_range`, the index dictionary between the two fold frames, and
        `recycledLadderFold_range_frame` restating the prototype's ladder in `toBaseCom`'s frame.
        ⚠ INDEX frame only; R2(b), the stage ORDER, is untouched — and ⚠ neither lemma is used by §4
        or §6.  They are dictionary, not proof.
    §3  R3 — `ladderStageRecAt`, the prototype's stage at an ARBITRARY reused wire, with
        `ladderStageRecAt_zero_eq_prototype : … = recycledLadderStageRec …` by `rfl` AT WIRE 0.
        Width is then a fold over `i`.  ⚠ The generalisation is faithful; the identification of the
        program's instance with a prototype instance is NOT here (see the ledger above).
    §4  ★★★★★ THE TRANSPORT — `frozenReadInner_c_eval_eq_ladderStageRecAt`: the frozen read
        gadget's per-bit body (`frozenReadInner`, quoted verbatim in §4a), lowered by `toBaseCom` in
        the environment `toBaseCom` itself builds, has the SAME CHANNEL as the prototype's stage at
        wire `off + (expWire + i)`.  §5 pins by `rfl` that `ge2021Gadgets`'s `"gExpWindowRead"` entry
        IS `forRange "i" 0 (v "wExp") frozenReadInner`, so no lookalike is involved.

  ⚠ WHAT THIS IS NOT — three limits, stated so no reader has to discover them.

  1. **R2(b), the stage ORDER, is NOT closed here.**  Every theorem below is per-stage or is a fold
     in the program's own ascending order.  Reconciling that with the prototype's countdown is the
     outcome relabelling `σ` — measured as pure bit-reversal by
     `.recycle_design/validate_program_read_vs_sciqft.py` (worst branch probability `1.000000` at
     n = 2,3,4) and already carried as a PARAMETER by `ReadInstantiation.ReadMatchesPrototype`.
     Naming it, not closing it.
  2. **The target is `recycledLadderStageRec`, not `recStageFaithful`.**  The prototype's faithful
     stage is `recStageFaithful w k ang rec pk = embedU (H 0) ⨾ embedU (pk k) ⨾ recycledLadderStageRec`
     (`RecycledFaithfulQFT.lean:58-61`).  `ladderStageRecAt` generalises the SUFFIX only.  The
     `H 0 ; pk k` prefix is supplied by the program's SEPARATE prep (`gExpWindowPrep`) and multiply
     (`gMultiplicationRwLoaded`) factors — the other two limbs of the interleaved window body `prep ⨾ mult ⨾ read`
     that `CircForRangeChannel.windowFold_congr_threeFactor` composes.  This module owns the read
     limb and nothing else.
  3. **This is a CIRCUIT identity, not a marginal one.**  Equal `c_eval` is strictly stronger than
     the marginal-level `ReadMatchesPrototype`, but it is not the same statement: `ReadMatchesPrototype`
     compares BAND MARGINALS of two different-dimension objects under `σ` and `idx`.  Nothing here
     should be read as closing it.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadInstantiation
import FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport

open FormalRV.Framework
open FormalRV.Framework.BaseUCom (proj proj_mul_proj proj_mul_proj_ne)
open FormalRV.Framework.BaseCom (c_eval measure)
open FormalRV.Shor.Program.GateLang
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody)
open FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
  (recycledLadderFold recycledLadderStageRec)

set_option autoImplicit false

noncomputable section

/-! ## §1. R1 — THE RECORDING GATE: TWO `meas` NODES COLLAPSE TO ONE

`Circ.mzRecord q rec = .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))`.  Under `toBaseCom`
the `.measure` arm emits `Com.meas Q cskip cskip` (a measure-and-forget) and the `.cif` arm emits
`Com.meas Q body cskip`.  The prototype has only the second.  They agree because measuring twice in
the same basis is measuring once. -/

/-- The measure-and-forget channel is absorbed on the `b` branch: conjugating the decohered state by
    `proj n dim b` gives the same thing as conjugating `ρ`.

    Both halves of the mechanism are visible here — `proj_mul_proj` keeps the matching term and
    `proj_mul_proj_ne` kills the cross term.  The cross term is the ONLY place the two `meas` nodes
    being at the SAME wire is used; at different wires it is not zero and R1 is false. -/
private theorem proj_conj_decohere {dim : Nat} (n : Nat) (b : Bool) (ρ : DensityMat dim) :
    proj n dim b
        * (proj n dim true * ρ * (proj n dim true).conjTranspose
            + proj n dim false * ρ * (proj n dim false).conjTranspose)
        * (proj n dim b).conjTranspose
      = proj n dim b * ρ * (proj n dim b).conjTranspose := by
  have hsame : ∀ c : Bool,
      proj n dim c * (proj n dim c * ρ * (proj n dim c).conjTranspose)
          * (proj n dim c).conjTranspose
        = proj n dim c * ρ * (proj n dim c).conjTranspose := by
    intro c
    have h1 : proj n dim c * proj n dim c = proj n dim c := proj_mul_proj n dim c
    have h2 : (proj n dim c).conjTranspose * (proj n dim c).conjTranspose
        = (proj n dim c).conjTranspose := by
      rw [← Matrix.conjTranspose_mul, h1]
    calc proj n dim c * (proj n dim c * ρ * (proj n dim c).conjTranspose)
            * (proj n dim c).conjTranspose
        = (proj n dim c * proj n dim c) * ρ
            * ((proj n dim c).conjTranspose * (proj n dim c).conjTranspose) := by
          simp only [Matrix.mul_assoc]
      _ = proj n dim c * ρ * (proj n dim c).conjTranspose := by rw [h1, h2]
  have hcross : ∀ c d : Bool, c ≠ d →
      proj n dim c * (proj n dim d * ρ * (proj n dim d).conjTranspose)
          * (proj n dim c).conjTranspose = 0 := by
    intro c d hcd
    have h0 : proj n dim c * proj n dim d = 0 := proj_mul_proj_ne n dim c d hcd
    calc proj n dim c * (proj n dim d * ρ * (proj n dim d).conjTranspose)
            * (proj n dim c).conjTranspose
        = (proj n dim c * proj n dim d) * ρ
            * ((proj n dim d).conjTranspose * (proj n dim c).conjTranspose) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  cases b
  · rw [Matrix.mul_add, Matrix.add_mul,
        hcross false true (by simp), hsame false, zero_add]
  · rw [Matrix.mul_add, Matrix.add_mul,
        hsame true, hcross true false (by simp), add_zero]

/-- **★★★★★ R1 — MEASURE-AND-FORGET IS ABSORBED BY A LATER `meas` AT THE SAME WIRE.**

`measure n ; meas n b₁ b₀  ⩮  meas n b₁ b₀`.

This is the general fact behind R1; §1b instantiates it at the frozen program's `Circ.mzRecord`. -/
theorem c_eval_measure_useq_meas {dim : Nat} (n : Nat) (b₁ b₀ : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq (measure n) (Com.meas n b₁ b₀)) ρ = c_eval (Com.meas n b₁ b₀) ρ := by
  show c_eval b₁ (proj n dim true
          * (c_eval Com.cskip (proj n dim true * ρ * (proj n dim true).conjTranspose)
              + c_eval Com.cskip (proj n dim false * ρ * (proj n dim false).conjTranspose))
          * (proj n dim true).conjTranspose)
        + c_eval b₀ (proj n dim false
          * (c_eval Com.cskip (proj n dim true * ρ * (proj n dim true).conjTranspose)
              + c_eval Com.cskip (proj n dim false * ρ * (proj n dim false).conjTranspose))
          * (proj n dim false).conjTranspose)
      = _
  simp only [BaseCom.c_eval_skip]
  rw [proj_conj_decohere n true ρ, proj_conj_decohere n false ρ]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.c_eval_measure_useq_meas

/-- ⚠ **THE COLLAPSE IS NOT A REFLEXIVITY** — the two commands are structurally different.

`measCount` counts `Com.meas` nodes.  The frozen program's recording gate lowers to a command with
TWO of them; the prototype's tail has ONE.  So `c_eval_measure_useq_meas` is a genuine channel
identity between different syntax, not `rfl` in disguise. -/
def measCount {dim : Nat} : BaseCom dim → Nat
  | Com.cskip      => 0
  | Com.embedU _   => 0
  | Com.useq a b   => measCount a + measCount b
  | Com.meas _ a b => 1 + measCount a + measCount b

/-! ### §1b — the frozen program's gate, and its collapse -/

/-- The frozen program's `Circ.mzRecord q rec`, lowered — written out so the anchor below is `rfl`. -/
def mzRecordLowered (dim Q R : Nat) : BaseCom dim :=
  Com.useq (measure Q) (Com.meas Q (recordResetBody Q R) Com.cskip)

/-- **★★★★★ THE `rfl` ANCHOR.**  `Circ.mzRecord`'s lowering IS `mzRecordLowered` — in particular its
    `|1⟩` branch is DEFINITIONALLY the prototype's `recordResetBody`, at the shifted wires.

    Without this the collapse below would be a theorem about a lookalike. -/
theorem mzRecord_toBaseCom_eq (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q rec : GExpr) :
    (Circ.mzRecord q rec).toBaseCom aenv dim env off
      = some (mzRecordLowered dim (off + q.eval env aenv) (off + rec.eval env aenv)) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.mzRecord_toBaseCom_eq

/-- **★★★★★ R1, AT THE FROZEN PROGRAM'S GATE.**  The lowered `Circ.mzRecord` has the SAME CHANNEL as
    the prototype's single recording measurement. -/
theorem mzRecordLowered_c_eval (dim Q R : Nat) (ρ : DensityMat dim) :
    c_eval (mzRecordLowered dim Q R) ρ
      = c_eval (Com.meas Q (recordResetBody Q R) Com.cskip) ρ :=
  c_eval_measure_useq_meas Q _ _ ρ

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.mzRecordLowered_c_eval

/-- ⚠ The attributable non-vacuity control for §1: the two sides of `mzRecordLowered_c_eval` have
    DIFFERENT `Com.meas` counts (2 vs 1), so no reflexivity or defeq shortcut can be responsible. -/
theorem mzRecordLowered_measCount (dim Q R : Nat) :
    measCount (mzRecordLowered dim Q R) = 2
      ∧ measCount (Com.meas Q (recordResetBody Q R) (Com.cskip : BaseCom dim)) = 1 :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.mzRecordLowered_measCount

/-! ## §2. R2 — THE INDEX FRAME

`toBaseCom`'s `.forRange` arm folds over `List.range (hi−lo)` with the loop variable bound to
`lo + k`; the prototype's ladder folds over `List.range' (k+1) (w−(k+1))` with the element itself.
These are the same fold under `List.range' lo n = (List.range n).map (lo + ·)`. -/

/-- **★★★★★ R2 — THE INDEX DICTIONARY.**  A left fold over `List.range' lo n` is a left fold over
    `List.range n` with the index shifted by `lo` — exactly the reframing between the prototype's
    ladder and `toBaseCom`'s `.forRange`. -/
theorem foldl_range'_eq_foldl_range {α : Type*} (f : α → Nat → α) (init : α) (lo n : Nat) :
    (List.range' lo n).foldl f init = (List.range n).foldl (fun c k => f c (lo + k)) init := by
  rw [List.range'_eq_map_range, List.foldl_map]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.foldl_range'_eq_foldl_range

/-- **R2 at the ladder.**  The prototype's `recycledLadderFold` — a fold of `scCPhase` gates from the
    already-recorded wires into the reused wire — rewritten in `toBaseCom`'s `List.range` frame. -/
theorem recycledLadderFold_range_frame {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) :
    recycledLadderFold (dim := dim) w k ang rec
      = (List.range (w - (k + 1))).foldl
          (fun c j => Com.useq c (scCPhase (rec (k + 1 + j)) 0 (ang k (k + 1 + j)))) Com.cskip :=
  foldl_range'_eq_foldl_range _ _ _ _

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.recycledLadderFold_range_frame

/-! ## §3. R3 — THE PROTOTYPE'S STAGE AT AN ARBITRARY REUSED WIRE

The prototype hard-codes the reused wire as `0`.  The program recycles one wire per bit of the
window.  `ladderStageRecAt` is the same stage with the wire, the control map and the angle map as
parameters; `ladderStageRecAt_zero_eq_prototype` shows it is a strict generalisation (by `rfl`), so
nothing is smuggled in. -/

/-- The recycled ladder stage at reused wire `q`: a `scCPhase` ladder from the already-recorded
    controls `ctl j` (`j ∈ js`) into `q`, then `H q`, then the recording measurement onto `rec`. -/
def ladderStageRecAt {dim : Nat} (q : Nat) (js : List Nat) (ctl : Nat → Nat)
    (ang : Nat → ℝ) (rec : Nat) : BaseCom dim :=
  Com.useq (js.foldl (fun c j => Com.useq c (scCPhase (ctl j) q (ang j))) Com.cskip)
    (Com.useq (Com.embedU (BaseUCom.H q)) (Com.meas q (recordResetBody q rec) Com.cskip))

/-- **★★★★★ R3 — `ladderStageRecAt` IS the prototype's stage, at wire `0`.**  By `rfl`: the
    generalisation to an arbitrary reused wire adds nothing and changes nothing. -/
theorem ladderStageRecAt_zero_eq_prototype {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) :
    ladderStageRecAt (dim := dim) 0 (List.range' (k + 1) (w - (k + 1))) rec (ang k) (rec k)
      = recycledLadderStageRec w k ang rec := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.ladderStageRecAt_zero_eq_prototype

/-! ## §4. ★★★★★ THE TRANSPORT — THE FROZEN READ BODY IS `ladderStageRecAt`

The read gadget's per-bit body is

    forRange "t" LO HI (cphaseC (recBase+t) (expWire+i) ((m·wExp+i) − t))
      ⨾ H (expWire+i)
      ⨾ mzRecord (expWire+i) (recBase + m·wExp + i)

(`GE2021Paper.lean:497-505`; `⨾` is `infixr`, so the body is `.seq ladder (.seq H record)`).
`Circ.cphaseC c b k = .cif c (.Rz b k)` lowers to `Com.meas C (embedU (Rz (−π/2^k) B)) cskip`, which
is DEFINITIONALLY `scCPhase C B (−π/2^k)`.  So after R1 the two objects coincide. -/

/-- A `.forRange` whose body lowers totally lowers to the `Option`-free fold of its cells. -/
private theorem foldl_toBaseCom_cells {dim : Nat} (F : Nat → Option (BaseCom dim))
    (g : Nat → BaseCom dim) (hF : ∀ k, F k = some (g k)) (l : List Nat) (acc : BaseCom dim) :
    l.foldl (fun a k => match a, F k with
                        | some x, some y => some (Com.useq x y)
                        | _, _ => none) (some acc)
      = some (l.foldl (fun c k => Com.useq c (g k)) acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, hF x]; exact ih _

/-- **The `.forRange` lowering, `Option`-free.** -/
theorem forRange_toBaseCom_of_total {dim : Nat} (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (env : VarEnv) (off : Nat) (g : Nat → BaseCom dim)
    (hb : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (g k)) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun c k => Com.useq c (g k)) Com.cskip) :=
  foldl_toBaseCom_cells _ g hb _ _

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.forRange_toBaseCom_of_total

/-- `Circ.cphaseC` lowers to `scCPhase` — definitionally. -/
theorem cphaseC_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (c b k : GExpr) :
    (Circ.cphaseC c b k).toBaseCom aenv dim env off
      = some (scCPhase (off + c.eval env aenv) (off + b.eval env aenv)
          (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.cphaseC_toBaseCom

/-! ### §4a — THE FROZEN OBJECT, QUOTED

`frozenReadInner` is the read gadget's inner body copied VERBATIM from
`GE2021Paper.gExpWindowRead` — free variables and all.  `frozenReadGadget_body` (§5) pins by `rfl`
that `ge2021Gadgets`'s entry really is `forRange "i" 0 (v "wExp") frozenReadInner`, so the transport
below is a theorem about the frozen program's own AST, not about a literal-substituted copy of it. -/

/-- The frozen read gadget's INNER body, verbatim. -/
def frozenReadInner : Circ :=
  Circ.forRange "t"
        (.mul (.div (.mul (.var "m") (.var "wExp")) (.var "nA")) (.var "nA"))
        (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
      (Circ.cphaseC (.add (.var "recBase") (.var "t"))
                    (.add (.var "expWire") (.var "i"))
                    (.sub (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "t")))
    ⨾ Circ.H (.add (.var "expWire") (.var "i"))
    ⨾ Circ.mzRecord (.add (.var "expWire") (.var "i"))
                    (.add (.add (.var "recBase") (.mul (.var "m") (.var "wExp"))) (.var "i"))

/-- The gadget's five parameters, as the `VarEnv` the caller supplies. -/
def readEnvBase (wExp expWire recBase m nA : Nat) : VarEnv :=
  [("wExp", wExp), ("expWire", expWire), ("recBase", recBase), ("m", m), ("nA", nA)]

/-- The `VarEnv` `toBaseCom` presents to the inner body: the loop variable `"i"` prepended — which is
    exactly what the `.forRange` arm does (`GateLangLower.lean:126-132`). -/
def readEnv (wExp expWire recBase m nA i : Nat) : VarEnv :=
  ("i", i) :: readEnvBase wExp expWire recBase m nA

/-- The block base the 2026-07-31 cross-block repair introduced: `⌊m·wExp/nA⌋·nA`. -/
def blockBase (wExp m nA : Nat) : Nat := (m * wExp / nA) * nA

/-- The frozen inner body's LOWERING, written out.  `frozenReadInner_toBaseCom` proves this is what
    `toBaseCom` actually emits; `frozenReadInner_c_eval_eq_ladderStageRecAt` identifies its channel
    with the prototype's stage. -/
def frozenReadInnerLowered (dim off wExp expWire recBase m nA i : Nat) : BaseCom dim :=
  Com.useq
    ((List.range (m * wExp + i - blockBase wExp m nA)).foldl
      (fun cc k => Com.useq cc
        (scCPhase (off + (recBase + (blockBase wExp m nA + k))) (off + (expWire + i))
          (-(Real.pi / (2 : ℝ) ^ (m * wExp + i - (blockBase wExp m nA + k))))))
      Com.cskip)
    (Com.useq (Com.embedU (BaseUCom.H (off + (expWire + i))))
      (mzRecordLowered dim (off + (expWire + i)) (off + (recBase + m * wExp + i))))

/-- **★★★★ THE FROZEN INNER BODY LOWERS TOTALLY, AND TO THIS.**

Total (`some`, never `none`) matters on its own: `toBaseCom!` is `.getD Com.cskip`, so a `none`
anywhere would silently make every downstream weld a theorem about `skip`. -/
theorem frozenReadInner_toBaseCom {dim : Nat} (aenv : ArrEnv)
    (off wExp expWire recBase m nA i : Nat) :
    frozenReadInner.toBaseCom aenv dim (readEnv wExp expWire recBase m nA i) off
      = some (frozenReadInnerLowered dim off wExp expWire recBase m nA i) := by
  set E := readEnv wExp expWire recBase m nA i with hE
  have hlo : (GExpr.mul (.div (.mul (.var "m") (.var "wExp")) (.var "nA")) (.var "nA")).eval E aenv
      = blockBase wExp m nA := by simp [hE, readEnv, readEnvBase, GExpr.eval, blockBase]
  have hhi : (GExpr.add (.mul (.var "m") (.var "wExp")) (.var "i")).eval E aenv = m * wExp + i := by
    simp [hE, readEnv, readEnvBase, GExpr.eval]
  have hcell : ∀ k : Nat,
      (Circ.cphaseC (.add (.var "recBase") (.var "t")) (.add (.var "expWire") (.var "i"))
          (.sub (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "t"))).toBaseCom aenv dim
            (("t", (GExpr.mul (.div (.mul (.var "m") (.var "wExp")) (.var "nA"))
                      (.var "nA")).eval E aenv + k) :: E) off
        = some (scCPhase (off + (recBase + (blockBase wExp m nA + k))) (off + (expWire + i))
            (-(Real.pi / (2 : ℝ) ^ (m * wExp + i - (blockBase wExp m nA + k))))) := by
    intro k
    rw [cphaseC_toBaseCom, hlo]
    simp [hE, readEnv, readEnvBase, GExpr.eval, blockBase]
  have hfold := forRange_toBaseCom_of_total (dim := dim) aenv "t"
    (.mul (.div (.mul (.var "m") (.var "wExp")) (.var "nA")) (.var "nA"))
    (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
    (Circ.cphaseC (.add (.var "recBase") (.var "t")) (.add (.var "expWire") (.var "i"))
      (.sub (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "t"))) E off _ hcell
  rw [hhi, hlo] at hfold
  show (match (Circ.forRange "t"
                  (.mul (.div (.mul (.var "m") (.var "wExp")) (.var "nA")) (.var "nA"))
                  (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
                  (Circ.cphaseC (.add (.var "recBase") (.var "t"))
                    (.add (.var "expWire") (.var "i"))
                    (.sub (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
                      (.var "t")))).toBaseCom aenv dim E off,
              (Circ.H (.add (.var "expWire") (.var "i")) ⨾
                Circ.mzRecord (.add (.var "expWire") (.var "i"))
                  (.add (.add (.var "recBase") (.mul (.var "m") (.var "wExp")))
                    (.var "i"))).toBaseCom aenv dim E off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hfold]
  simp [frozenReadInnerLowered, Circ.toBaseCom, mzRecord_toBaseCom_eq, hE, readEnv, readEnvBase,
    GExpr.eval, Nat.add_assoc]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.frozenReadInner_toBaseCom

/-- The prototype stage the frozen read bit transports to. -/
def readStageAt (dim off wExp expWire recBase m nA i : Nat) : BaseCom dim :=
  ladderStageRecAt (dim := dim) (off + (expWire + i))
    (List.range (m * wExp + i - blockBase wExp m nA))
    (fun k => off + (recBase + (blockBase wExp m nA + k)))
    (fun k => -(Real.pi / (2 : ℝ) ^ (m * wExp + i - (blockBase wExp m nA + k))))
    (off + (recBase + m * wExp + i))

/-- **★★★★★ THE READ FRAME TRANSPORT, PER BIT — ON THE FROZEN AST.**

The frozen read gadget's inner body, lowered by `toBaseCom` in the environment `toBaseCom` itself
builds, has the SAME CHANNEL as the prototype's recycled ladder stage at the reused wire
`off + (expWire + i)`, with

  * indices    `js = List.range (m·wExp + i − base)`, `base = blockBase = ⌊m·wExp/nA⌋·nA`     (R2),
  * controls   `ctl k = off + (recBase + (base + k))`            (the record map, R2's bookkeeping),
  * angles     `ang k = −π / 2^((m·wExp+i) − (base + k))`,
  * record     `off + (recBase + m·wExp + i)`,
  * reused wire `off + (expWire + i)`                    (R3 — one per bit, not the fixed wire `0`).

All three named differences are consumed here: R1 by `mzRecordLowered_c_eval`, R2 by the `lo + k`
index shift inside `forRange_toBaseCom_of_total`, R3 by `ladderStageRecAt`'s wire parameter. -/
theorem frozenReadInner_c_eval_eq_ladderStageRecAt {dim : Nat}
    (off wExp expWire recBase m nA i : Nat) (ρ : DensityMat dim) :
    c_eval (frozenReadInnerLowered dim off wExp expWire recBase m nA i) ρ
      = c_eval (readStageAt dim off wExp expWire recBase m nA i) ρ := by
  show c_eval (mzRecordLowered dim (off + (expWire + i)) (off + (recBase + m * wExp + i)))
        (c_eval (Com.embedU (BaseUCom.H (off + (expWire + i))))
          (c_eval _ ρ)) = _
  rw [mzRecordLowered_c_eval]
  rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.frozenReadInner_c_eval_eq_ladderStageRecAt

/-- **The two together**, in the form a caller who only has `toBaseCom`'s `Option` output wants. -/
theorem frozenReadInner_toBaseCom_c_eval {dim : Nat} (aenv : ArrEnv)
    (off wExp expWire recBase m nA i : Nat) (c : BaseCom dim)
    (hc : frozenReadInner.toBaseCom aenv dim (readEnv wExp expWire recBase m nA i) off = some c)
    (ρ : DensityMat dim) :
    c_eval c ρ = c_eval (readStageAt dim off wExp expWire recBase m nA i) ρ := by
  rw [frozenReadInner_toBaseCom] at hc
  rw [← Option.some.inj hc]
  exact frozenReadInner_c_eval_eq_ladderStageRecAt off wExp expWire recBase m nA i ρ

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.frozenReadInner_toBaseCom_c_eval

/-! ## §5. THE ANCHOR — `frozenReadInner` IS the frozen gadget's inner body -/

/-- The frozen read gadget, quoted from `GE2021Paper.ge2021Gadgets`. -/
def frozenReadGadget : Option GadgetDef :=
  FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowRead"

/-- **★★★★★ THE ANCHOR — `ge2021Gadgets`'s read entry IS `forRange "i" 0 (v "wExp") frozenReadInner`.**

By `rfl`, so §4's transport is a theorem about the frozen program's own AST. -/
theorem frozenReadGadget_body :
    (frozenReadGadget.map GadgetDef.body)
      = some (Circ.forRange "i" (.lit 0) (.var "wExp") frozenReadInner) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.frozenReadGadget_body

/-- ⚠ The frozen gadget's parameter list, pinned — `nA` (the 2026-07-31 cross-block repair) is
    present.  A transport aimed at the PRE-repair gadget would be aimed at a defective circuit. -/
theorem frozenReadGadget_params :
    (frozenReadGadget.map GadgetDef.params)
      = some ["wExp", "expWire", "recBase", "m", "nA"] := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.frozenReadGadget_params

/-! ## §6. THE WINDOW FOLD — R3's WIDTH, ASSEMBLED

The read gadget is `forRange "i" 0 (v "wExp") frozenReadInner`, i.e. `wExp` per-bit stages in
ascending `i`.  §6 lowers that fold and transports it stage by stage, so the register width is a
fold over `i` and not new theory — which is exactly what R3 claimed. -/

/-- Equal channels compose through a `useq` left fold. -/
theorem foldl_useq_c_eval_congr {dim : Nat} (g h : Nat → BaseCom dim)
    (hgh : ∀ k ρ, c_eval (g k) ρ = c_eval (h k) ρ) (l : List Nat) :
    ∀ (a b : BaseCom dim), (∀ ρ, c_eval a ρ = c_eval b ρ) →
      ∀ ρ, c_eval (l.foldl (fun c k => Com.useq c (g k)) a) ρ
            = c_eval (l.foldl (fun c k => Com.useq c (h k)) b) ρ := by
  induction l with
  | nil => intro a b hab ρ; exact hab ρ
  | cons x xs ih =>
      intro a b hab ρ
      refine ih _ _ (fun σ => ?_) ρ
      show c_eval (g x) (c_eval a σ) = c_eval (h x) (c_eval b σ)
      rw [hab σ, hgh x]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.foldl_useq_c_eval_congr

/-- The whole read gadget's body, lowered. -/
theorem frozenReadBody_toBaseCom {dim : Nat} (aenv : ArrEnv)
    (off wExp expWire recBase m nA : Nat) :
    (Circ.forRange "i" (.lit 0) (.var "wExp") frozenReadInner).toBaseCom aenv dim
        (readEnvBase wExp expWire recBase m nA) off
      = some ((List.range wExp).foldl
          (fun cc kk => Com.useq cc (frozenReadInnerLowered dim off wExp expWire recBase m nA kk))
          Com.cskip) := by
  have hcell : ∀ kk : Nat,
      frozenReadInner.toBaseCom aenv dim
          (("i", (GExpr.lit 0).eval (readEnvBase wExp expWire recBase m nA) aenv + kk)
            :: readEnvBase wExp expWire recBase m nA) off
        = some (frozenReadInnerLowered dim off wExp expWire recBase m nA kk) := by
    intro kk
    have : (("i", (GExpr.lit 0).eval (readEnvBase wExp expWire recBase m nA) aenv + kk)
              :: readEnvBase wExp expWire recBase m nA)
        = readEnv wExp expWire recBase m nA kk := by
      simp [readEnv, GExpr.eval]
    rw [this]
    exact frozenReadInner_toBaseCom aenv off wExp expWire recBase m nA kk
  have h := forRange_toBaseCom_of_total (dim := dim) aenv "i" (.lit 0) (.var "wExp")
    frozenReadInner (readEnvBase wExp expWire recBase m nA) off _ hcell
  rw [h]
  congr 2

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.frozenReadBody_toBaseCom

/-- **★★★★★ THE WHOLE READ GADGET, TRANSPORTED.**

The frozen `gExpWindowRead` body's channel is the `wExp`-fold of the PROTOTYPE's recycled ladder
stages, one per recycled wire `off + (expWire + i)`.  R3 (register width) is discharged: the width is
carried by the fold, and each cell is `ladderStageRecAt`. -/
theorem frozenReadBody_c_eval_eq_stageFold {dim : Nat} (aenv : ArrEnv)
    (off wExp expWire recBase m nA : Nat) (c : BaseCom dim)
    (hc : (Circ.forRange "i" (.lit 0) (.var "wExp") frozenReadInner).toBaseCom aenv dim
        (readEnvBase wExp expWire recBase m nA) off = some c)
    (ρ : DensityMat dim) :
    c_eval c ρ
      = c_eval ((List.range wExp).foldl
          (fun cc i => Com.useq cc (readStageAt dim off wExp expWire recBase m nA i))
          Com.cskip) ρ := by
  rw [frozenReadBody_toBaseCom] at hc
  rw [← Option.some.inj hc]
  exact foldl_useq_c_eval_congr _ _
    (fun k σ => frozenReadInner_c_eval_eq_ladderStageRecAt off wExp expWire recBase m nA k σ)
    (List.range wExp) Com.cskip Com.cskip (fun _ => rfl) ρ

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.frozenReadBody_c_eval_eq_stageFold

/-- ⚠ **A LIST FACT ONLY.**  Its previous docstring claimed this showed "each cell contains a
    recording measurement … not a statement about the identity channel".  It shows no such thing — it
    mentions no cell, no `BaseCom` and no measurement.  An audit flagged that correctly.  The cell
    content is established by `readStageAt_contains_recording_meas` below; this only says the fold
    index set is non-empty. -/
theorem readStageFold_is_nonempty (wExp : Nat) (h : 0 < wExp) :
    (List.range wExp).length = wExp ∧ (List.range wExp) ≠ [] := by
  refine ⟨List.length_range, ?_⟩
  intro hnil
  have hz : (List.range wExp).length = 0 := by rw [hnil]; rfl
  rw [List.length_range] at hz
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.readStageFold_is_nonempty

/-- ★★★ **EACH TRANSPORTED CELL REALLY CONTAINS A RECORDING MEASUREMENT.**

`measCount` counts `Com.meas` nodes.  Every `readStageAt` cell has at least one, so
`frozenReadBody_c_eval_eq_stageFold` is not a fold of unitaries and its cells are not `Com.cskip`.
This is the control `readStageFold_is_nonempty` was mislabelled as. -/
theorem readStageAt_contains_recording_meas (dim off wExp expWire recBase m nA i : Nat) :
    1 ≤ measCount (readStageAt dim off wExp expWire recBase m nA i) := by
  show 1 ≤ measCount _ + (0 + (1 + measCount _ + 0))
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.readStageAt_contains_recording_meas

/-- ⚠ **PURE ARITHMETIC — the band-disjointness is the HYPOTHESIS, not the content.**

    Its previous docstring sold this as evidence that "the transported stage records onto a wire
    DIFFERENT from the one it recycles".  It is not: `h` is strictly stronger than the conclusion, so
    this is `omega` restating its own input — the guard-oracle anti-pattern.  An audit flagged it and
    that is correct.

    The substantive claim (that the frozen program's record band really does sit above its exponent
    band, so `h` HOLDS at the intended wire layout) is a fact about the wire assignment and is NOT
    proved anywhere in this file.  Named, not dressed up. -/
theorem record_above_exponent_implies_distinct_wires (off wExp expWire recBase m i : Nat)
    (h : expWire + i < recBase + m * wExp + i) :
    off + (expWire + i) ≠ off + (recBase + m * wExp + i) := by omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport.record_above_exponent_implies_distinct_wires

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport
