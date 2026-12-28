import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier.ProofGate

/-!
# Measurement-based uncompute steps on the density semantics

The measured uncompute `powerProductRelease` and the QROM release are X-basis
measurements with an outcome-conditioned `CZ` correction, and because `Circ.denote` sends `Rz`
(hence `Z` and `CZ`) to the identity, their content can only be stated on `c_eval`, whose `Com.meas`
arm is the two-projector channel. This module proves that measuring a wire twice across a branch is
measuring it once (`c_equiv_measure_meas`) and gives the exact lowering of the per-bit step
`measStep q s body` (`measStep_toBaseCom`), which is `measBitUncompute` plus an outcome recorded on
wire `s`; its lowering at the alias `s := q` is `measStep_at_the_alias_never_corrects`.
It collapses the corrected reader's `H ⨾ CX ⨾ H` correction to one `embedU` of `CZ`
(`czBody_c_equiv_embedU_CZ`) and pins the reader's body to the library form
(`qromSegCohBody_is_library`). For the unlookup `ge2021Unlookup` it pins the shape by `rfl`
(`ge2021Unlookup_shape`), lowers its measure-all and reset-all stages (`unlkMeasureAll_toBaseCom`,
`unlkResetAll_toBaseCom`), and unfolds `measBitUncompute` for comparison
(`unlk_stages_are_measBitUncompute_deferred`).

## Which gadget

`powerProductRelease` is the measured uncompute GE2021 asks for (main.tex:595, citing Berry et al.,
appendix C): layer by layer, X-basis measure each power-product wire and, on outcome 1, apply the
`CZ` correction and reset the wire. Its inner body is `measStep` with `body := CZ …`, and it
contains no `call`.

## Scope

§1 holds at every `dim` and for every pair of branches. This module does not compose the step over
the loop indices and does not discharge the phase hypothesis `hP` of `measWordUncompute_perfect`.
-/

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)

set_option autoImplicit false

/-! ## §1. Measuring a wire twice is measuring it once -/

/-- **Measurement idempotence across a branch.**

`measure n` followed by a branch on `n` has the same channel as the branch alone.  Projector
idempotence kills the matching cross terms and orthogonality kills the others.

The program writes `measure q ⨾ cif q body`, two `Com.meas` nodes on the same wire, and
`measBitUncompute` has a single one. This theorem relates the two. -/
theorem c_equiv_measure_meas (dim n : Nat) (A B : BaseCom dim) :
    c_equiv (Com.useq (FormalRV.Framework.BaseCom.measure n) (Com.meas n A B))
    (Com.meas n A B) := by
  funext ρ
  show c_eval (Com.meas n A B) (c_eval (FormalRV.Framework.BaseCom.measure n : BaseCom dim) ρ) =
    c_eval (Com.meas n A B) ρ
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

/-- The two sides of `c_equiv_measure_meas` are different terms, so the identification is semantic
and cannot be `rfl`. -/
theorem measure_meas_is_not_syntactically_meas (dim n : Nat) (A B : BaseCom dim) :
    Com.useq (FormalRV.Framework.BaseCom.measure n) (Com.meas n A B) ≠ Com.meas n A B := by
  intro h
  exact absurd h (by simp [FormalRV.Framework.BaseCom.measure])

/-! ## §2. The program's measured-uncompute step -/

/-! The program's per-bit measured uncompute is `measStep q s body` (`QParam/GateLang`), with its
lowering `measStep_toBaseCom` (`Shor/Program/GateLangLower.lean`): X-basis measure `q` into record
`s`, then on outcome `1` apply the correction and reset.  `powerProductRelease`'s inner body is this
at `q := pp + S + 2^i` and `body := CZ (pp+S) (addr+i)`.  With the alias `measure q q ⨾ cif q …` the
correction is lost (`measStep_at_the_alias_never_corrects`). -/

/-! **The step is not `measBitUncompute` up to `c_equiv`.**

`measBitUncompute dim q P` is `H q ⨾ meas q (P ⨾ X q) cskip`: one `Com.meas` and no record.
`measStep q s body` lowers to

    H q ⨾ meas q (X s) cskip ⨾ meas s (P ⨾ X q) cskip

which also sets wire `s` when the outcome is 1. Since `c_equiv` is equality of density operators on
the whole register, the two are not equivalent: the release is `measBitUncompute` together with a
recorded outcome. The exact statement is `measStep_toBaseCom`. -/

/-- **The lowering at the alias `s := q`.**  At `off = 0` the record write `X q` of the first `meas`
resets `q`, so the second `meas` reads 0 and the correction `P` is not applied. The theorem states
the lowered term; this consequence is read off it and is not proved here. -/
theorem measStep_at_the_alias_never_corrects
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q : GExpr) (body : Circ) (P : BaseCom dim)
    (hb : body.toBaseCom aenv dim env off = some P) :
    (measStep q q body).toBaseCom aenv dim env off
      = some (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
          (Com.useq (Com.meas (off + q.eval env aenv)
                      (Com.embedU (BaseUCom.X (q.eval env aenv))) Com.cskip)
            (Com.meas (q.eval env aenv)
              (Com.useq P (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip))) :=
  measStep_toBaseCom aenv dim env off q q body P hb

/-! ## §3. The QROM release is Gidney's AND-uncompute

§2 needs the correction to lower to a single `Com.embedU`. The reader
(`GidneyPrograms.unaryQROMSegCoh`) writes it as `H addr ⨾ CX ctrl addr ⨾ H addr`, which lowers to a
`useq` of three `embedU`s — so §2 does not apply as stated.  §3a generalises it to a correction that
is merely `c_equiv` to an `embedU`, and §3b performs that collapse. -/

/-- The CZ correction as the reader writes it: the definition of `CZ` in
`FormalRV/Core/QuantumGate.lean`, spelled in `Circ`. -/
def czBody (a b : GExpr) : Circ :=
  Circ.seq (Circ.H b) (Circ.seq (Circ.CX a b) (Circ.H b))

/-- **The collapse.**  `H b ⨾ CX a b ⨾ H b` lowers to three `embedU`s and is equivalent to the
single `embedU (BaseUCom.CZ a b)` — two uses of `c_equiv_useq_embedU_embedU`, no matrix work.

The spelling `Circ.CZ` lowers to a five-gate controlled `Rz` instead;
`QParamSpec/Basis/CZBasis.lean` treats that term on basis states. -/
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

/-! ## §4. The anchor: the release is `measStep ∘ czBody`

§3 proves things about `measStep anc (czBody ctrl addr)`, which says something about the program
only if the gadget's release is that term.  `⨾` is `infixr:25` (`GateLang.lean`), so
`H ⨾ CX ⨾ H ⨾ X` is `seq H (seq CX (seq H X))` — fully right-nested — while `measStep q body`
builds `cif q (seq body (X q))` with `body = seq H (seq CX H)`, left-nested at the top.  These are
two different `Circ`s, and `toBaseCom`'s `.seq` arm maps `.seq` to `Com.useq` verbatim, so they
lower to two different `BaseCom`s.  The gadget carries explicit parentheses, and §4 pins them by
`rfl`. -/

/-- **The body of `unaryQROMSegCoh`, with its release as `measStep ∘ czBody`.**  It holds by `rfl`
against `gidneyGadgets`, so §3 is about the library gadget. A change to the gadget's association or
release makes this theorem fail. -/
theorem qromSegCohBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSegCoh").map (·.body))
      = some (Circ.ite (GPred.nonzero (.var "d"))
          (Circ.seq
            (Circ.CCX (.var "ctrl") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))
              (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
            (Circ.seq
              (Circ.call "unaryQROMSegCoh"
                [ .sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase",
                .var "posBase" , .var "posStride", .var "segLen", .var "segStride"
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
                    , .var "tOff"
                    -- subtree 2 starts where subtree 1 ended: `cb + 2^(d-1) - 1`
                    , .sub (.add (.var "cb") (.pow (.lit 2) (.sub (.var "d") (.lit 1)))) (.lit 1)
                    ] MapExpr.idM)
                  (Circ.seq
                    (Circ.CX (.var "ctrl") (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
                    -- The release, as `measStep` of `czBody`
                    (measStep (.add (.var "ancBase") (.sub (.var "d") (.lit 1)))
                      (.sub (.add (.var "cb") (.pow (.lit 2) (.var "d"))) (.lit 2))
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

/-- The right-nested spelling is not `measStep`.

Negative control: without the parentheses in the gadget the term is a different `Circ`. -/
theorem right_nested_release_is_not_measStep :
    (Circ.seq (Circ.H (.lit 2))
      (Circ.seq (Circ.measure (.lit 2) (.lit 2))
        (Circ.cif (.lit 2)
          (Circ.seq (Circ.H (.lit 1))
            (Circ.seq (Circ.CX (.lit 0) (.lit 1))
              (Circ.seq (Circ.H (.lit 1)) (Circ.X (.lit 2))))))))
      ≠ measStep (.lit 2) (.lit 2) (czBody (.lit 0) (.lit 1)) := by
  intro h
  exact absurd h (by decide)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.qromSegCohBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.right_nested_release_is_not_measStep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.czBody_c_equiv_embedU_CZ
/-! ## §5. The unlookup `ge2021Unlookup`

The gadget deviates from GE2021 in its ancilla count: its power-product phaseup allocates about
`2√(2^w)` fresh wires, where the paper reuses the measured output register. The deviation is
recorded on the gadget in `GidneyPrograms/GadgetLibrary.lean`. The theorems below are about the
gadget as written.

The body is seven factors, right-nested (`⨾` is `infixr:25`):

    measureAll ⨾ pp_low ⨾ pp_high ⨾ fixupAll ⨾ rel_low ⨾ rel_high ⨾ resetAll

§5a names them and pins the shape by `rfl`; §5b characterises the two pure-`Circ` stages — the
X-basis measurement sweep and the outcome-conditioned reset — which are the ones that carry the
measurement semantics.  The three `call` factors need `Circ.instantiate` first and are separate. -/

/-- The word position of output bit `i`, as the unlookup spells it. -/
def unlkPos (posBaseE posStrideE segLenE segStrideE : GExpr) : GExpr :=
  .add (.add posBaseE (.mul segStrideE (.div (.var "i") segLenE)))
    (.mul posStrideE (.mod (.var "i") segLenE))

/-- Stage 1: X-basis measure every output wire, outcome left on the wire. -/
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

/-- The `Tbar` row base the fixup reads at outcome bit `i`: `tOff·(W·2^⌊w/2⌋) + i·2^⌊w/2⌋`.

The `tOff` term makes the fixup a function of the table slice the read used. `ge2021Unlookup_shape`
checks the expression against the gadget's body. -/
def unlkRowBase (WE wE tOffE : GExpr) : GExpr :=
  .add (.mul tOffE (.mul WE (.pow (.lit 2) (.div wE (.lit 2)))))
       (.mul (.var "i") (.pow (.lit 2) (.div wE (.lit 2))))

/-- **The body of `ge2021Unlookup`, by `rfl`.**  Its first factor is `unlkMeasureAll` and its last
is `unlkResetAll`, the two stages that §5b lowers. The nesting is to the right, because `⨾` is
`infixr:25`. -/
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
                       .add (.var "addrBase") (.div (.var "w") (.lit 2)), .var "ppHigh"]
                       MapExpr.idM)
                    (unlkResetAll (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                      (.var "segStride")))))))) := rfl

/-- **A `call` factor does not lower.**  `toBaseCom`'s `.call` arm is `none` (`GateLangLower.lean`),
shown here for the first `powerProduct` call. The middle five factors all contain calls, so the
whole gadget needs `Circ.instantiate` first. -/
theorem unlk_middle_needs_expansion :
    ((Circ.call "powerProduct"
      [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM).toBaseCom [] 8 []
      0).isNone = true := rfl

/-! ### §5b. The two pure stages, on the density rail

Both are `forRange`s containing `measure` / `cif`, so they do not lower through `toGate?` at all —
the `Gate` route is unavailable and `CircBaseComBridge.toBaseCom_forRange_foldl` is what reaches
them. -/

/-- **Stage 1 lowers: the X-basis measurement sweep.**

Each iteration is `embedU (H p) ⨾ measure p` — a Hadamard, then a two-projector branch on the same
wire, with the outcome left on it for the later `cif` to read. -/
theorem unlkMeasureAll_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    (unlkMeasureAll WE posBaseE posStrideE segLenE segStrideE).toBaseCom aenv dim env off
      = some ((List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun a k => Com.useq a
            (Com.useq
              (Com.embedU (BaseUCom.H (off +
                (unlkPos posBaseE posStrideE segLenE segStrideE).eval
                  (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))
              -- the record write: `measure p p` records into slot `p`, and the record index is
              --   Not shifted by `off` (`GateLangLower.lean`), so the `X` names the bare `p`.
              (Com.meas (off +
                (unlkPos posBaseE posStrideE segLenE segStrideE).eval
                  (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)
                (Com.embedU (BaseUCom.X
                  ((unlkPos posBaseE posStrideE segLenE segStrideE).eval
                    (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))
                Com.cskip)))
          Com.cskip) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
    "i" (.lit 0) WE _ _ (fun _ => rfl)

/-- **Stage 7 lowers: the outcome-conditioned reset.**

Each iteration is `Com.meas p (embedU (X p)) cskip` — the wire is measured again and flipped exactly
on outcome `1`, which is what returns it to `|0⟩`.

`BaseCom` has no classical memory, so `cif` measures the record again. `c_equiv_measure_meas` (§1)
relates this to a single measurement. -/
theorem unlkResetAll_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    (unlkResetAll WE posBaseE posStrideE segLenE segStrideE).toBaseCom aenv dim env off
      = some ((List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun a k => Com.useq a
            -- the guard is a record slot and is unshifted; the `X` acts on the qubit and is.
            (Com.meas
              ((unlkPos posBaseE posStrideE segLenE segStrideE).eval
                (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)
              (Com.embedU (BaseUCom.X (off +
                (unlkPos posBaseE posStrideE segLenE segStrideE).eval
                  (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))
              Com.cskip))
          Com.cskip) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
    "i" (.lit 0) WE _ _ (fun _ => rfl)

/-- **`measBitUncompute`, unfolded.**  The statement is the definition of `measBitUncompute`, by
`rfl`, and does not mention the unlookup. It is stated here for comparison: per wire, stage 1
contributes `H p ; meas p` and stage 7 contributes `meas p (X p) skip`, so the unlookup is the
deferred form of `measBitUncompute`, with all measurements first, the corrections in the middle and
all resets last.

That the two forms agree is not proved here. The sweep-level tools for it are
`FoldAlgebra.three_sweeps_fuse` and, for the layout, `PosDistinct.unlkPos_inj`. The proof also needs
the corrections of `maskedPhaseFlips` to act off the output register. -/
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
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep_at_the_alias_never_corrects

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease
