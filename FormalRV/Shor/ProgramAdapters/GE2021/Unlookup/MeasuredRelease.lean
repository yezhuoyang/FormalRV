/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
  ═════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **The frozen program's MEASUREMENT-BASED UNCOMPUTE step, on the density
  rail.**

  ## Which gadget, and why this one

  `powerProductRelease` (`GidneyPrograms.lean:318`) is the repo's paper-faithful measured uncompute:

      forRangeDown i < k.  forRange S in [1, 2^i).
        H (pp+S+2^i) ⨾ measure (pp+S+2^i) ⨾ cif (pp+S+2^i) (CZ (pp+S) (addr+i) ⨾ X (pp+S+2^i))

  X-basis measure, outcome-conditioned CZ correction, layer by layer — what GE2021 main.tex:595 asks
  for, citing Berry et al. appendix C.  It is a LEAF (no `call` in its body), which is why it is the
  cheapest gadget in the program to close vertically.

  ## ⚠★★★★★ WHY THIS CANNOT BE DONE ON `Circ.denote`

  `Circ.Z q = .Rz q 0` and `Circ.CZ a b = .ctrl a (.Rz b 0)` (`GateLang.lean:199-202`), and
  `Circ.denote` sends `.Rz` to the IDENTITY (`GateLang.lean:936`).  So under `denote` the entire
  outcome-conditioned correction — the whole content of measurement-based uncomputation — is `skip`.
  A `denote`-level theorem about this gadget would be a true theorem about a circuit with its phases
  deleted.

  ⇒ The statement has to live on `c_eval : BaseCom dim → Superoperator dim` (`Core/DensitySem.lean:36`),
  whose `Com.meas` arm is the genuine two-projector channel.  That is what §2 does.

  ## The one lemma that was missing

  `Circ.measure q c` lowers to `Com.meas q cskip cskip = measure q`, and `Circ.cif c b` lowers to
  `Com.meas c b cskip` (`GateLangLower.lean:78-83`) — so the program's *measure-then-condition* idiom
  lowers to TWO measurements of the same wire, where `MeasuredLookupUncompute.measBitUncompute` has
  one.  §1 is the bridge: measuring a wire twice is measuring it once.  It is elementary — projector
  idempotence and orthogonality — and it was not in `Core/DensitySem.lean`.

  ## Scope

  §1 is ∀-`dim`, ∀-branch.  §2 identifies the program's step with `measBitUncompute` up to `c_equiv`,
  which is what lets `MeasuredLookupUncompute.measWordUncompute_perfect` and
  `Gidney2025.…DeferredMeasurePrimitive.coherentClearWord_qrom` apply to the shipped term.  Composing
  the loop over `(i, S)` and discharging those theorems' phase hypothesis `hP` are separate steps and
  are NOT done here.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)

set_option autoImplicit false

/-! ## §1. ★★★★★ MEASURING A WIRE TWICE IS MEASURING IT ONCE -/

/-- **★★★★★ MEASUREMENT IDEMPOTENCE ACROSS A BRANCH.**

`measure n` followed by a branch on `n` has the same channel as the branch alone.  Projector
idempotence kills the matching cross terms and orthogonality kills the others.

⇒ This is what reconciles the program's `measure q ⨾ cif q body` idiom — two `Com.meas` nodes on the
same wire — with `measBitUncompute`'s single one.  Not in `Core/DensitySem.lean`; it is the bridge the
whole measured fragment was missing. -/
theorem c_equiv_measure_meas (dim n : Nat) (A B : BaseCom dim) :
    c_equiv (Com.useq (FormalRV.Framework.BaseCom.measure n) (Com.meas n A B)) (Com.meas n A B) := by
  funext ρ
  show c_eval (Com.meas n A B) (c_eval (FormalRV.Framework.BaseCom.measure n : BaseCom dim) ρ) = c_eval (Com.meas n A B) ρ
  rw [c_eval_measure]
  show c_eval A (proj n dim true
        * (proj n dim true * ρ * (proj n dim true).conjTranspose
            + proj n dim false * ρ * (proj n dim false).conjTranspose)
        * (proj n dim true).conjTranspose)
      + c_eval B (proj n dim false
        * (proj n dim true * ρ * (proj n dim true).conjTranspose
            + proj n dim false * ρ * (proj n dim false).conjTranspose)
        * (proj n dim false).conjTranspose)
    = c_eval A (proj n dim true * ρ * (proj n dim true).conjTranspose)
      + c_eval B (proj n dim false * ρ * (proj n dim false).conjTranspose)
  have hHH : ∀ b : Bool, (proj n dim b).conjTranspose * (proj n dim b).conjTranspose
      = (proj n dim b).conjTranspose := by
    intro b
    rw [← Matrix.conjTranspose_mul, proj_mul_proj]
  have hcollapse : ∀ (b : Bool),
      proj n dim b
        * (proj n dim true * ρ * (proj n dim true).conjTranspose
            + proj n dim false * ρ * (proj n dim false).conjTranspose)
        * (proj n dim b).conjTranspose
      = proj n dim b * ρ * (proj n dim b).conjTranspose := by
    intro b
    rw [Matrix.mul_add, Matrix.add_mul]
    cases b with
    | false =>
        rw [show proj n dim false * (proj n dim true * ρ * (proj n dim true).conjTranspose)
              = (proj n dim false * proj n dim true) * ρ * (proj n dim true).conjTranspose by
              simp [Matrix.mul_assoc],
            proj_mul_proj_ne n dim false true (by decide)]
        rw [show proj n dim false * (proj n dim false * ρ * (proj n dim false).conjTranspose)
              = (proj n dim false * proj n dim false) * ρ * (proj n dim false).conjTranspose by
              simp [Matrix.mul_assoc],
            proj_mul_proj n dim false]
        simp [Matrix.mul_assoc, hHH]
    | true =>
        rw [show proj n dim true * (proj n dim true * ρ * (proj n dim true).conjTranspose)
              = (proj n dim true * proj n dim true) * ρ * (proj n dim true).conjTranspose by
              simp [Matrix.mul_assoc],
            proj_mul_proj n dim true]
        rw [show proj n dim true * (proj n dim false * ρ * (proj n dim false).conjTranspose)
              = (proj n dim true * proj n dim false) * ρ * (proj n dim false).conjTranspose by
              simp [Matrix.mul_assoc],
            proj_mul_proj_ne n dim true false (by decide)]
        simp [Matrix.mul_assoc, hHH]
  rw [hcollapse true, hcollapse false]

/-- ⚠★★ **The idempotence is not vacuous: the two `Com.meas` nodes are genuinely different terms.**
Without §1 the program's lowering and `measBitUncompute` are distinct `BaseCom`s, so the identification
in §2 needs a semantic step and cannot be `rfl`. -/
theorem measure_meas_is_not_syntactically_meas (dim n : Nat) (A B : BaseCom dim) :
    Com.useq (FormalRV.Framework.BaseCom.measure n) (Com.meas n A B) ≠ Com.meas n A B := by
  intro h
  exact absurd h (by simp [FormalRV.Framework.BaseCom.measure])

/-! ## §2. THE PROGRAM'S MEASURED-UNCOMPUTE STEP -/

/-- The program's per-bit measured uncompute, schematically: X-basis measure `q`, then on outcome `1`
apply the correction and reset.  `powerProductRelease`'s inner body is this at
`q := pp + S + 2^i` and `body := CZ (pp+S) (addr+i)`. -/
def measStep (q : GExpr) (body : Circ) : Circ :=
  Circ.seq (Circ.H q) (Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq body (Circ.X q))))

/-- **★★★ THE LOWERING.**  Explicit, so the identification in the next theorem is about the real
image of `Circ.toBaseCom` rather than a hand-written lookalike. -/
theorem measStep_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q : GExpr) (body : Circ) (P : BaseCom dim)
    (hb : body.toBaseCom aenv dim env off = some P) :
    (measStep q body).toBaseCom aenv dim env off
      = some (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
          (Com.useq (FormalRV.Framework.BaseCom.measure (off + q.eval env aenv))
            (Com.meas (off + q.eval env aenv)
              (Com.useq P (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip))) := by
  show (Circ.seq (Circ.H q) (Circ.seq (Circ.measure q q)
      (Circ.cif q (Circ.seq body (Circ.X q))))).toBaseCom aenv dim env off = _
  simp only [Circ.toBaseCom, hb]
  rfl

/-- **★★★★★ THE PROGRAM'S STEP IS `measBitUncompute`.**

Up to `c_equiv` — the semantic equality on the density rail — the frozen gadget's per-bit measured
uncompute IS the object `MeasuredLookupUncompute`'s coherence theorems are stated about.

⇒ With this, `measWordUncompute_perfect` and `coherentClearWord_qrom` are about the SHIPPED TERM.  The
remaining hypothesis of those theorems is `hP`: that the correction `P` realises the diagonal
`(-1)^(T[addr]_j)`.  For `powerProductRelease` that correction is a `CZ`, and discharging `hP` is the
next step. -/
theorem measStep_c_equiv_measBitUncompute (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q : GExpr) (body : Circ) (P : BaseUCom dim)
    (hb : body.toBaseCom aenv dim env off = some (Com.embedU P)) :
    ∃ C, (measStep q body).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (measBitUncompute dim (off + q.eval env aenv) P) := by
  refine ⟨_, measStep_toBaseCom aenv dim env off q body (Com.embedU P) hb, ?_⟩
  show c_equiv (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
      (Com.useq (FormalRV.Framework.BaseCom.measure (off + q.eval env aenv))
        (Com.meas (off + q.eval env aenv)
          (Com.useq (Com.embedU P) (Com.embedU (BaseUCom.X (off + q.eval env aenv))))
          Com.cskip))) _
  funext ρ
  show c_eval (Com.useq (FormalRV.Framework.BaseCom.measure (off + q.eval env aenv))
      (Com.meas (off + q.eval env aenv) _ Com.cskip))
      (c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv))) ρ) = _
  rw [congrFun (c_equiv_measure_meas dim (off + q.eval env aenv)
    (Com.useq (Com.embedU P) (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip) _]
  rfl

/-! ## §3. ★★★★★ THE CORRECTED QROM RELEASE IS GIDNEY'S AND-UNCOMPUTE

§2 needs the correction to lower to a single `Com.embedU`.  The corrected reader
(`GidneyPrograms.unaryQROMSegCoh`) writes it as `H addr ⨾ CX ctrl addr ⨾ H addr`, which lowers to a
`useq` of THREE `embedU`s — so §2 does not apply as stated.  §3a generalises it to a correction that is
merely `c_equiv` to an `embedU`, and §3b performs that collapse. -/

/-- **★★★ §2, generalised: the correction need only be EQUIVALENT to a unitary.** -/
theorem measStep_c_equiv_measBitUncompute_of_equiv (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) (q : GExpr) (body : Circ) (P : BaseUCom dim) (B : BaseCom dim)
    (hb : body.toBaseCom aenv dim env off = some B)
    (hBP : c_equiv B (Com.embedU P)) :
    ∃ C, (measStep q body).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (measBitUncompute dim (off + q.eval env aenv) P) := by
  refine ⟨_, measStep_toBaseCom aenv dim env off q body B hb, ?_⟩
  have hstep := c_equiv_measure_meas dim (off + q.eval env aenv)
    (Com.useq B (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip
  refine c_equiv_trans (c_useq_congr _ _ _ _ (c_equiv_refl _) hstep) ?_
  exact c_useq_congr _ _ _ _ (c_equiv_refl _)
    (c_meas_congr _ (c_useq_congr _ _ _ _ hBP (c_equiv_refl _)) (c_equiv_refl _))

/-- The CZ correction as the corrected reader writes it — the framework's own definition of `CZ`
(`Core/QuantumGate.lean:171`), spelled in `Circ`. -/
def czBody (a b : GExpr) : Circ :=
  Circ.seq (Circ.H b) (Circ.seq (Circ.CX a b) (Circ.H b))

/-- **★★★★ THE COLLAPSE.**  `H b ⨾ CX a b ⨾ H b` lowers to three `embedU`s and is equivalent to the
single `embedU (BaseUCom.CZ a b)` — two uses of `c_equiv_useq_embedU_embedU`, no matrix work.

⇒ This is why the corrected gadget spells the correction this way instead of as `Circ.CZ`: the latter
lowers to a five-gate `controlled_Rz` at `λ = -π`, which would leave an unproved `uc_eval` identity. -/
theorem czBody_c_equiv_embedU_CZ (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (a b : GExpr) :
    ∃ B, (czBody a b).toBaseCom aenv dim env off = some B
      ∧ c_equiv B (Com.embedU
          (BaseUCom.CZ (off + a.eval env aenv) (off + b.eval env aenv) : BaseUCom dim)) := by
  refine ⟨_, rfl, ?_⟩
  show c_equiv (Com.useq (Com.embedU (BaseUCom.H (off + b.eval env aenv)))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)))
        (Com.embedU (BaseUCom.H (off + b.eval env aenv))))) _
  refine c_equiv_trans (c_useq_congr _ _ _ _ (c_equiv_refl _)
    (c_equiv_useq_embedU_embedU _ _)) ?_
  exact c_equiv_useq_embedU_embedU _ _

/-- **★★★★★ THE CORRECTED READER'S RELEASE IS `measANDUncompute`.**

The per-level step of `GidneyPrograms.unaryQROMSegCoh`, lowered to the density rail, is exactly
Gidney's measurement-based AND-uncompute — the object `MeasuredANDUncompute.measANDUncompute_perfect`
proves coherence-transparent on arbitrary superpositions.

⇒ This is the per-level obligation of the induction that identifies the corrected reader with
`MeasuredBabbushReadChannel.unaryQROMPosCoh`.  With it, the remaining work is the structural
recursion, for which `c_useq_congr` supplies every step. -/
theorem andRelease_c_equiv_measANDUncompute (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (ctrl addr anc : GExpr) :
    ∃ C, (measStep anc (czBody ctrl addr)).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (FormalRV.Shor.MeasuredANDUncompute.measANDUncompute dim
          (off + ctrl.eval env aenv) (off + addr.eval env aenv) (off + anc.eval env aenv)) := by
  obtain ⟨B, hB, hBP⟩ := czBody_c_equiv_embedU_CZ aenv dim env off ctrl addr
  exact measStep_c_equiv_measBitUncompute_of_equiv aenv dim env off anc (czBody ctrl addr)
    (BaseUCom.CZ (off + ctrl.eval env aenv) (off + addr.eval env aenv)) B hB hBP

/-! ## §4. ⚠★★★★★ THE ANCHOR — the theorem that would have caught the lookalike

§3 proves things about `measStep anc (czBody ctrl addr)`.  That is worth nothing unless the frozen
gadget's release IS that term, and on 2026-07-30 it was NOT: `⨾` is `infixr:25`
(`GateLang.lean:195`), so `H ⨾ CX ⨾ H ⨾ X` is `seq H (seq CX (seq H X))` — fully right-nested —
while `measStep q body` builds `cif q (seq body (X q))` with `body = seq H (seq CX H)`, i.e. LEFT-nested
at the top.  Two different `Circ`s, and `toBaseCom`'s `.seq` arm maps `.seq` to `Com.useq` verbatim, so
they lower to two different `BaseCom`s.

★ The proof was correct and the CLAIM about it was false — the exact failure this repo's anti-lookalike
rule exists to prevent, committed while writing an anti-lookalike anchor for a different gadget.  The
gadget now carries explicit parentheses, and §4 pins them by `rfl` so they cannot drift again. -/

/-- **⚠★★★★★ THE FROZEN CORRECTED READER'S BODY, WITH ITS RELEASE AS `measStep ∘ czBody`.**

`rfl` against `gidneyGadgets`.  Edit the gadget's association — or its release — and this fails.

⇒ This is what makes §3 a theorem about the program rather than about a term that resembles it. -/
theorem qromSegCohBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSegCoh").map (·.body))
      = some (Circ.ite (GPred.nonzero (.var "d"))
          (Circ.seq
            (Circ.CCX (.var "ctrl") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))
              (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
            (Circ.seq
              (Circ.call "unaryQROMSegCoh"
                [ .sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase", .var "posBase"
                , .var "posStride", .var "segLen", .var "segStride"
                , .add (.var "ancBase") (.sub (.var "d") (.lit 1))
                , .add (.var "base") (.pow (.lit 2) (.sub (.var "d") (.lit 1)))
                , .var "tOff", .var "cb" ] MapExpr.idM)
              (Circ.seq
                (Circ.CX (.var "ctrl") (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
                (Circ.seq
                  (Circ.call "unaryQROMSegCoh"
                    [ .sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase"
                    , .var "posBase", .var "posStride", .var "segLen", .var "segStride"
                    , .add (.var "ancBase") (.sub (.var "d") (.lit 1)), .var "base"
                    , .var "tOff", .var "cb" ] MapExpr.idM)
                  (Circ.seq
                    (Circ.CX (.var "ctrl") (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
                    -- ★ THE RELEASE, as `measStep` of `czBody` — the whole point of this anchor
                    (measStep (.add (.var "ancBase") (.sub (.var "d") (.lit 1)))
                      (czBody (.var "ctrl")
                        (.add (.var "addrBase") (.sub (.var "d") (.lit 1))))))))))
          (Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (.idx "T" (.add (.var "tOff") (.var "base")))
                (.sub (.sub (.var "W") (.lit 1)) (.var "j")))
              (Circ.CX (.var "ctrl")
                (.add (.add (.var "posBase")
                        (.mul (.var "segStride")
                          (.div (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen"))))
                  (.mul (.var "posStride")
                    (.mod (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen")))))
              Circ.skip))) := rfl

/-- ⚠★★ **AND THE ASSOCIATION IS WHAT WAS WRONG** — the right-nested spelling is NOT `measStep`.

Kept as a permanent negative control: it is the exact term the gadget held before the fix, and it is a
different `Circ`.  Without it, a future edit dropping the parentheses would look harmless. -/
theorem right_nested_release_is_not_measStep :
    (Circ.seq (Circ.H (.lit 2))
      (Circ.seq (Circ.measure (.lit 2) (.lit 2))
        (Circ.cif (.lit 2)
          (Circ.seq (Circ.H (.lit 1))
            (Circ.seq (Circ.CX (.lit 0) (.lit 1))
              (Circ.seq (Circ.H (.lit 1)) (Circ.X (.lit 2))))))))
      ≠ measStep (.lit 2) (czBody (.lit 0) (.lit 1)) := by
  intro h
  exact absurd h (by decide)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.qromSegCohBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.right_nested_release_is_not_measStep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep_c_equiv_measBitUncompute_of_equiv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.czBody_c_equiv_embedU_CZ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.andRelease_c_equiv_measANDUncompute
/-! ## §5. ★★★★★ THE SHIPPED UNLOOKUP, AS THE SPEC WRITES IT

⚠★ A note on method, because it cost a stall.  An audit of `ge2021Unlookup` against GE2021 found a
real ancilla-profile deviation (the power-product phaseup allocates ~2√(2^w) fresh wires where the
paper recycles the measured output register).  That is an AUDIT finding and it is recorded on the
gadget.  **It is not a reason to decline to prove.**  The frozen program is the spec; a proof about it
is a proof about the spec, whatever a paper says.  §5 proves what the gadget says.

The body is SEVEN factors, right-nested (`⨾` is `infixr:25`):

    measureAll ⨾ pp_low ⨾ pp_high ⨾ fixupAll ⨾ rel_low ⨾ rel_high ⨾ resetAll

§5a names them and pins the shape by `rfl`; §5b characterises the two pure-`Circ` stages — the
X-basis measurement sweep and the outcome-conditioned reset — which are the ones that carry the
measurement semantics.  The three `call` factors need `Circ.instantiate` first and are separate. -/

/-- The word position of output bit `i`, as the shipped unlookup spells it. -/
def unlkPos (posBaseE posStrideE segLenE segStrideE : GExpr) : GExpr :=
  .add (.add posBaseE (.mul segStrideE (.div (.var "i") segLenE)))
    (.mul posStrideE (.mod (.var "i") segLenE))

/-- Stage 1: X-basis measure every output wire, outcome left ON the wire. -/
def unlkMeasureAll (WE posBaseE posStrideE segLenE segStrideE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) WE
    (Circ.seq (Circ.H (unlkPos posBaseE posStrideE segLenE segStrideE))
      (Circ.measure (unlkPos posBaseE posStrideE segLenE segStrideE)
        (unlkPos posBaseE posStrideE segLenE segStrideE)))

/-- Stage 7: return the measured wires to `|0⟩`, conditioned on their own outcomes. -/
def unlkResetAll (WE posBaseE posStrideE segLenE segStrideE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) WE
    (Circ.cif (unlkPos posBaseE posStrideE segLenE segStrideE)
      (Circ.X (unlkPos posBaseE posStrideE segLenE segStrideE)))

/-- The `Tbar` ROW BASE the fixup reads at outcome bit `i`: `tOff·(W·2^⌊w/2⌋) + i·2^⌊w/2⌋`.

⚠★★★★★ **THE `tOff` TERM IS THE 2026-08-12 MEASURED-UNLOOKUP SLICE REPAIR** — the fixup is a
function of THE TABLE THAT WAS READ, and this expression used to be `i·2^⌊w/2⌋` alone, i.e. slice 0
for every window.

⚠ THIS EXPRESSION EXISTS TWICE in the column — here and as `Unlookup/Bodies.flipRowBase`, which
`Bodies` needs because it expands `maskedPhaseFlips` one level further.  The two modules do not
import each other, so nothing states their equality directly; what keeps them together is that BOTH
are `rfl` against the same frozen `ge2021Unlookup` body (`ge2021Unlookup_shape` here,
`unlkAt_is_expansion` there).  Change the program and both break; change one copy and it breaks
alone.  Do not add a third. -/
def unlkRowBase (WE wE tOffE : GExpr) : GExpr :=
  .add (.mul tOffE (.mul WE (.pow (.lit 2) (.div wE (.lit 2)))))
       (.mul (.var "i") (.pow (.lit 2) (.div wE (.lit 2))))

/-- **★★★★ THE SHIPPED UNLOOKUP'S SHAPE, PINNED BY `rfl`.**

Its first factor is `unlkMeasureAll` and its last is `unlkResetAll` — so §5b's characterisations are
about the program, not about terms that resemble it.

⚠ Right-nested throughout: `⨾` is `infixr:25`, which is the association that made an earlier proof in
this file be about a lookalike until it was anchored. -/
theorem ge2021Unlookup_shape :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "ge2021Unlookup").map (·.body))
      = some (Circ.seq
          (unlkMeasureAll (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
            (.var "segStride"))
          (Circ.seq
            (Circ.call "powerProduct"
              [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM)
            (Circ.seq
              (Circ.call "powerProduct"
                [.sub (.var "w") (.div (.var "w") (.lit 2)),
                 .add (.var "addrBase") (.div (.var "w") (.lit 2)), .var "ppHigh"] MapExpr.idM)
              (Circ.seq
                (Circ.forRange "i" (.lit 0) (.var "W")
                  (Circ.cif (unlkPos (.var "posBase") (.var "posStride") (.var "segLen")
                      (.var "segStride"))
                    (Circ.call "maskedPhaseFlips"
                      [.div (.var "w") (.lit 2), .sub (.var "w") (.div (.var "w") (.lit 2)),
                       .var "ppLow", .var "ppHigh",
                       unlkRowBase (.var "W") (.var "w") (.var "tOff")] MapExpr.idM)))
                (Circ.seq
                  (Circ.call "powerProductRelease"
                    [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM)
                  (Circ.seq
                    (Circ.call "powerProductRelease"
                      [.sub (.var "w") (.div (.var "w") (.lit 2)),
                       .add (.var "addrBase") (.div (.var "w") (.lit 2)), .var "ppHigh"] MapExpr.idM)
                    (unlkResetAll (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                      (.var "segStride")))))))) := rfl

/-- ⚠★★ **The three `call` factors are exactly why the whole gadget needs `Circ.instantiate` first.**

`toBaseCom`'s `.call` arm is `none` (`GateLangLower.lean:146`), so the middle five factors do not
lower at all until expanded.  The two stages §5b characterises are the two that DO lower as written —
and they are the ones carrying the measurement semantics.

★ **UPDATE 2026-07-31 — "until expanded" now has a resolution, so read this as "expand first", NOT
as "these factors are out of reach".**  `CircBaseComCongr.beta_call_instantiate_toBaseCom` steps a
`Circ.call` to its callee body with parameters bound, on the density rail;
`GE2021/CallFactorsLower.lean` applies it to these three callees by name.  This theorem stays because
it is still TRUE of the un-instantiated call — both facts hold at once. -/
theorem unlk_middle_needs_expansion :
    ((Circ.call "powerProduct"
      [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM).toBaseCom [] 8 [] 0).isNone
      = true := rfl

/-! ### §5b. THE TWO PURE STAGES, ON THE DENSITY RAIL

Both are `forRange`s containing `measure` / `cif`, so they do NOT lower through `toGate?` at all — the
`Gate` route is unavailable and `CircBaseComBridge.toBaseCom_forRange_foldl` is what reaches them. -/

/-- **★★★ STAGE 1 LOWERS: the X-basis measurement sweep.**

Each iteration is `embedU (H p) ⨾ measure p` — a Hadamard then a genuine two-projector branch on the
same wire, with the outcome left on it for the later `cif` to read. -/
theorem unlkMeasureAll_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    (unlkMeasureAll WE posBaseE posStrideE segLenE segStrideE).toBaseCom aenv dim env off
      = some ((List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun a k => Com.useq a
            (Com.useq
              (Com.embedU (BaseUCom.H (off +
                (unlkPos posBaseE posStrideE segLenE segStrideE).eval
                  (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))
              (Com.meas (off +
                (unlkPos posBaseE posStrideE segLenE segStrideE).eval
                  (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv) Com.cskip Com.cskip)))
          Com.cskip) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
    "i" (.lit 0) WE _ _ (fun _ => rfl)

/-- **★★★ STAGE 7 LOWERS: the outcome-conditioned reset.**

Each iteration is `Com.meas p (embedU (X p)) cskip` — the wire is measured again and flipped exactly
on outcome `1`, which is what returns it to `|0⟩`.

⚠ That second measurement is not redundant bookkeeping: `BaseCom` has no classical memory, so `cif`
must re-measure.  `c_equiv_measure_meas` (§1) is what reconciles it with a single measurement. -/
theorem unlkResetAll_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    (unlkResetAll WE posBaseE posStrideE segLenE segStrideE).toBaseCom aenv dim env off
      = some ((List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun a k => Com.useq a
            (Com.meas (off +
              (unlkPos posBaseE posStrideE segLenE segStrideE).eval
                (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)
              (Com.embedU (BaseUCom.X (off +
                (unlkPos posBaseE posStrideE segLenE segStrideE).eval
                  (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))
              Com.cskip))
          Com.cskip) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
    "i" (.lit 0) WE _ _ (fun _ => rfl)

/-- ⚠★★★ **AND THE TWO STAGES ARE `measBitUncompute` PULLED APART.**

Per wire, stage 1 contributes `H p ; meas p` and stage 7 contributes `meas p (X p) skip`; a single
`measBitUncompute dim p P` is `H p ; meas p (P ; X p) skip`.  So the shipped unlookup is the DEFERRED
form: all measurements first, all corrections in the middle, all resets last.

⇒ Identifying the two forms is a commutation argument — the corrections are diagonal on registers the
remaining measurements do not touch — and that, not the lowering, is the substantive remaining step
for this gadget.  Stated here so the shape of that obligation is explicit rather than discovered.

★★★★★ **DISCHARGED (per wire) in `Unlookup/Deferral.lean`.**  `Deferral.deferred_single_wire` proves
`H p ⨾ meas p ⨾ cif p U ⨾ cif p (X p) ⩮ measBitUncompute dim p U` for any correction whose unitary
commutes with the projectors at `p`, and `Deferral.shipped_unlookup_wire_defers` instantiates it at
THIS gadget's own `unlkPos`-derived wire — the very index the two `foldl` bodies above emit.

★★★★★ **AND THE SWEEP-LEVEL LIFT IS DONE TOO** — `Unlookup/SweepDeferral.shipped_sweep_defers` fuses the
three `foldl`s the two theorems above produce into `∏ₖ measBitUncompute`, using
`PosDistinct.unlkPos_inj` for the layout and `FoldAlgebra.three_sweeps_fuse` for the assembly.

⚠ What remains is NOT about the deferral: three obligations on the CORRECTION family (that
`maskedPhaseFlips` is supported off the output register), which cannot be stated concretely until
`Circ.instantiate` expands this gadget's `call` factors. -/
theorem unlk_stages_are_measBitUncompute_deferred (dim q : Nat) (P : BaseUCom dim) :
    measBitUncompute dim q P
      = Com.useq (Com.embedU (BaseUCom.H q))
          (Com.meas q (Com.useq (Com.embedU P) (Com.embedU (BaseUCom.X q))) Com.cskip) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.unlkMeasureAll_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.unlkResetAll_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.unlk_stages_are_measBitUncompute_deferred
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.ge2021Unlookup_shape
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.unlk_middle_needs_expansion
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.c_equiv_measure_meas
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measure_meas_is_not_syntactically_meas
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep_c_equiv_measBitUncompute

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease
