/-
  **THE `shor` PROGRAM ROW OF `FormalRV/Audit/Vanilla/50_Shor.prog` — REDUCED TO ONE GOAL.**

  ⚠⚠⚠ **THIS FILE DOES NOT CLOSE THE `shor` ROW, AND IS NAMED SO THAT THE LEDGER AGREES.**
  `shor_row_given_all_bands` concludes `specTriple shShorReq …` but ASSUMES `hzero` on all three
  bands — including band 2, `[m+bits, m+4*bits+3)`, which is exactly the open `ShorWorkClean`.
  It was called `shor_correct` in the scratch draft.  `scripts/survey_basis_rows.py` keys a row on
  the stem `<block>_correct` and checks only that the STATEMENT applies `specTriple` to the block's
  `Req` — it never inspects hypotheses — so shipping that name would have reported `shor` as
  PROVED while band 2 was assumed.  That is the false-green class `c8f7ddb1` had to remove once
  already.  **Do not restore the `_correct` stem until `ShorWorkClean` is discharged.**

  ## WHAT IS ACTUALLY PROVED HERE (all `#print axioms`-clean, no sorry/axiom/native_decide)
  * `prog_def shProgC` — the `shor` PROGRAM block, bound.  The lane had `prog_env shGadgets` but no
    `prog_def`, because `shor` is a `program` block and `GadgetEnv.find shGadgets "shor" = none`.
  * `shProgC_eq` — the parse pinned to a written term by `rfl` (depends on NO axioms).
  * `sh_obligation` — the row's obligation, in the shape the proof consumes.
  * bands 1 and 3 of the `ensures`'s three.
  * `kf_of_straightLine` — a REUSABLE rule, not a `shor` lemma: it promotes any
    (`straightLine` + `toGate?` + `Gate.WellTyped W`) triple to `KF` at every wire `≥ off + W`.
  * `shorLoopClean` — ★ **GOAL 1, DISCHARGED**, at `G = F + 20`.
  * `shor_row_one_goal` — the row from exactly ONE remaining hypothesis, `ShorWorkClean`.

  ## ⚠ GOAL 2 (`ShorWorkClean`) IS UNCOMPUTED, NOT MERELY UNPROVED
  `cAddModN`'s flag ends holding `cmpGE(u,N) ⊕ d·cmpGE(u,cst) ⊕ d`, which cancels ONLY when the
  accumulator is `< N`.  So a per-wire `∀ρ` claim is FALSE there.  Closing it needs the
  modular-exponentiation `< N` invariant carried across the whole `nparH` superposition;
  `modMulMCP_channel` is `pureOf → pureOf` only and nothing composes it over a superposition.

  ✅ §11 — this block's `requires` WAS unsatisfiable as parsed (`∀ r < N` distributed over a
  `requires` asserting `0 < r`). REPAIRED in `50_Shor.prog` by making `BasicSetting` the ANTECEDENT
  of an implication, which is what the block meant. `sh_pre_is_satisfiable` +
  `sh_antecedent_is_met_at_r_eq_2` are the anti-vacuity witnesses.
-/
import FormalRV.Audit.Vanilla.Proof
import FormalRV.Examples.Grover.Readout
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness
open FormalRV.QParamSpec.BasisTransport

namespace FormalRV.QParamSpec.CorpusShorRow

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt zeroAt_pureOf)
open FormalRV.Examples.Grover.Ancilla
open FormalRV.Examples.MeasAdder.Ancilla (CZc cz_seq_right)
open Matrix

/-! # §1 THE PARSE — the program half of `50_Shor.prog`, bound

⚠ `FormalRV/Audit/Vanilla/Proof.lean` has `prog_env shGadgets` at :72 but NO `prog_def`,
and `GadgetEnv.find shGadgets "shor" = none` — `shor` is a `program` block, not a gadget.  This is
the missing line. -/

prog_def shProgC from "FormalRV/Audit/Vanilla/50_Shor.prog"

/-- the CONTROLLED-MODMULT LOOP, named — it is the one statement this file does not discharge. -/
def shModLoop : Circ :=
  Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m")
    (Circ.ctrl (GExpr.var "j")
      (Circ.embed (GExpr.var "m")
        (Circ.call "modMulMCP"
          [GExpr.var "bits", GExpr.var "N",
            ((GExpr.var "a").pow ((GExpr.lit 2).pow
              (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N"),
            ((GExpr.var "ainv").pow ((GExpr.lit 2).pow
              (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N")]
          (MapExpr.gen (GExpr.var "#i")))))

def shProgTerm : Circ :=
  Circ.call "nparH" [GExpr.var "m", GExpr.lit 0] (MapExpr.gen (GExpr.var "#i"))
    ⨾ shModLoop
    ⨾ Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] (MapExpr.gen (GExpr.var "#i"))
    ⨾ Circ.call "measurePhase"
        [GExpr.var "m", GExpr.lit 0, GExpr.var "rec", (GExpr.var "rec").add (GExpr.var "m")]
        (MapExpr.gen (GExpr.var "#i"))

/-- ★★★ **THE BODY PIN.**  ⚠ Note the FOURTH argument of the `measurePhase` call: the `.prog` text
writes `measurePhase(m, 0, rec, 0)` and the PARSE produces `cb = rec + m` — the reader adds the
program's own `q:` width to a record base.  That is what makes `measurePhase`'s own
`requires rec + n ≤ cb` satisfiable (and TIGHT) at the program's call site; at the WRITTEN `0` it
would read `rec + m ≤ 0` and the gadget row could not be composed at all. -/
theorem shProgC_eq : shProgC = shProgTerm := rfl

/-- the program's parameter environment: `params m, bits, N, a, ainv, rec`. -/
def shorEnv (m bits N a ainv rec : Nat) : VarEnv :=
  [("m", m), ("bits", bits), ("N", N), ("a", a), ("ainv", ainv), ("rec", rec)]

/-! # §2 THE TWO WRITERS, verbatim from the parse

⚠ The `ensures` was repaired in `3d286303`: its third factor used to run to `dim` and therefore
SWALLOWED the record band `[rec+m, rec+2m)`, asserting the measured phase bits are `|0⟩`.  It is
capped at the program's own `q:` width `rec + m` now — `dim` occurs ZERO times in it, while the
`assumes` deliberately still names `dim` (records start clean). -/

def shAssW : Writer :=
  Writer.tensor
    (Writer.tensor
      (Writer.ketConst false (Band.range Space.q (SExpr.lit 0) (SExpr.var "m")))
      (Writer.ketE (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])
        (Band.range Space.q (SExpr.var "m") ((SExpr.var "m").add (SExpr.var "bits")))))
    (Writer.ketConst false
      (Band.range Space.q ((SExpr.var "m").add (SExpr.var "bits")) (SExpr.var "dim")))

def shEnsW : Writer :=
  Writer.tensor
    (Writer.tensor
      (Writer.ketConst false (Band.range Space.q (SExpr.lit 0) (SExpr.var "m")))
      (Writer.ketConst false
        (Band.range Space.q ((SExpr.var "m").add (SExpr.var "bits"))
          (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3)))))
    (Writer.ketConst false
      (Band.range Space.q
        (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        ((SExpr.var "rec").add (SExpr.var "m"))))

theorem sh_assumes : shShorReq.assumes = some { ket := .w shAssW } := rfl
theorem sh_ensures : shShorReq.ensures = some { ket := .w shEnsW } := rfl
theorem sh_binders : shShorReq.binders = [("r", some (SExpr.var "N"))] := rfl
theorem sh_qWidth : shShorReq.qWidth = some ((SExpr.var "rec").add (SExpr.var "m")) := rfl
theorem sh_ensures_is_a_writer :
    shShorReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some true := rfl
theorem sh_assumes_isBasis : isBasisWriter shAssW = true := rfl

/-! # §3 ★★★★★ THE OBLIGATION, REDUCED — a top-level `rfl` (an inline `show` measurably fails). -/

theorem sh_obligation (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    specTriple shShorReq de F c dim C
      = ∀ j : Nat, j < toN (SExpr.evalF de F c (SExpr.var "N")) →
          satisfiesWriter de F (c.withVar "r" ((j : Nat) : ℂ)) dim shEnsW
            (c_eval C
              (Ket.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim (.w shAssW)
                * (Ket.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim (.w shAssW))ᴴ)) := rfl

/-! # §4 THE THREE BANDS, AS ONE-SIDED SUPPORT -/

/-- folding `setAt _ false` over wires that are ALREADY `false` changes nothing.
    ⚠ the companion of `Meaning.foldl_setAt_false`, which needs the WHOLE assignment false. -/
theorem foldl_setAt_false_off : ∀ (ws : List Nat) (f : BasisFn), (∀ w ∈ ws, f w = false) →
    ws.foldl (fun g w => setAt g w false) f = f
  | [],     _, _  => rfl
  | w :: t, f, hf => by
      have hset : setAt f w false = f := by
        funext k
        show (if k == w then false else f k) = f k
        by_cases h : k = w
        · rw [h]; simp [hf w (by simp)]
        · simp [h]
      show t.foldl (fun g w => setAt g w false) (setAt f w false) = f
      rw [hset]
      exact foldl_setAt_false_off t f (fun x hx => hf x (by simp [hx]))

/-- a `ketConst false` band ONE-SIDEDLY SUPPORTS a state that is zero at each of its wires. -/
theorem band_support_of_zeroAt (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (band : Band) (σ : DensityMat dim)
    (h : ∀ q ∈ band.wires de F c, ZeroAt dim q σ) :
    Writer.proj de F c dim (.ketConst false band) * σ = σ := by
  rw [writer_ketConst_is_padBand]
  refine padBand_support dim _ _ σ (fun p hp => ?_)
  have hmap : (band.wires de F c).zipIdx.map Prod.fst = band.wires de F c := by simp
  exact h p.1 (by rw [← hmap]; exact List.mem_map_of_mem hp)

/-- …and `⊗` is `*`, so the WHOLE three-band `ensures` writer supports. -/
theorem shEnsW_support (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (σ : DensityMat dim)
    (h1 : ∀ q ∈ Band.wires de F c (Band.range Space.q (SExpr.lit 0) (SExpr.var "m")),
      ZeroAt dim q σ)
    (h2 : ∀ q ∈ Band.wires de F c (Band.range Space.q ((SExpr.var "m").add (SExpr.var "bits"))
        (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))),
      ZeroAt dim q σ)
    (h3 : ∀ q ∈ Band.wires de F c (Band.range Space.q
        (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        ((SExpr.var "rec").add (SExpr.var "m"))), ZeroAt dim q σ) :
    Writer.proj de F c dim shEnsW * σ = σ := by
  show (Writer.proj de F c dim _ * Writer.proj de F c dim _) * σ = σ
  rw [Matrix.mul_assoc, band_support_of_zeroAt de F c dim _ σ h3]
  show (Writer.proj de F c dim _ * Writer.proj de F c dim _) * σ = σ
  rw [Matrix.mul_assoc, band_support_of_zeroAt de F c dim _ σ h2,
      band_support_of_zeroAt de F c dim _ σ h1]

/-! # §5 THE INPUT STATE — ⚠ **NOT** the all-zero one

Grover's row feeds `pureOf dim (fun _ => false)`; `shor` cannot.  Its `assumes` puts
`|rev(bits, 1)⟩` on the data band `q[m, m+bits)`, so the prepared state is the basis state
`Ex1.bandAssign m bits (rev(bits,1))` — one wire set, not none. -/

theorem shAssW_basis (de : DefEnv) (F : Nat) (cx : Ctx) (dim m bits R : Nat)
    (hm : SExpr.evalF de F cx (SExpr.var "m") = (m : ℂ))
    (hmb : SExpr.evalF de F cx ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : SExpr.evalF de F cx (SExpr.var "dim") = (dim : ℂ))
    (hR : toN (SExpr.evalF de F cx (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R) :
    Ket.toVec de F cx dim (.w shAssW)
      = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign m bits R) := by
  rw [toVec_of_isBasis de F cx dim shAssW rfl]
  congr 1
  show FormalRV.QParamSpec.QParamSpec.Meaning.basisOf de F cx
      (Writer.ketConst false (Band.range Space.q ((SExpr.var "m").add (SExpr.var "bits"))
        (SExpr.var "dim")))
      (FormalRV.QParamSpec.QParamSpec.Meaning.basisOf de F cx
        (Writer.ketE (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])
          (Band.range Space.q (SExpr.var "m") ((SExpr.var "m").add (SExpr.var "bits"))))
        (FormalRV.QParamSpec.QParamSpec.Meaning.basisOf de F cx
          (Writer.ketConst false (Band.range Space.q (SExpr.lit 0) (SExpr.var "m")))
          (fun _ => false))) = _
  have hA : FormalRV.QParamSpec.QParamSpec.Meaning.basisOf de F cx
      (Writer.ketConst false (Band.range Space.q (SExpr.lit 0) (SExpr.var "m")))
      (fun _ => false) = (fun _ => false) :=
    funext (fun i => foldl_setAt_false _ _ (fun _ => rfl) i)
  rw [hA]
  have hB : FormalRV.QParamSpec.QParamSpec.Meaning.basisOf de F cx
      (Writer.ketE (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])
        (Band.range Space.q (SExpr.var "m") ((SExpr.var "m").add (SExpr.var "bits"))))
      (fun _ => false) = FormalRV.QParam.Ex1.bandAssign m bits R := by
    show writeBits (Band.wires de F cx (Band.range Space.q (SExpr.var "m")
        ((SExpr.var "m").add (SExpr.var "bits")))) _ _ = _
    rw [wires_range_q de F cx _ _ m (m + bits) hm hmb, hR,
        show m + bits - m = bits from by omega]
    exact writeBits_range_base m bits R
  rw [hB]
  show (Band.wires de F cx (Band.range Space.q ((SExpr.var "m").add (SExpr.var "bits"))
      (SExpr.var "dim"))).foldl (fun g w => setAt g w false) _ = _
  rw [wires_range_q de F cx _ _ (m + bits) dim hmb hd]
  refine foldl_setAt_false_off _ _ (fun w hw => ?_)
  simp only [strideWires, List.mem_map, List.mem_range] at hw
  obtain ⟨j, _, rfl⟩ := hw
  simp only [FormalRV.QParam.Ex1.bandAssign]
  rw [if_neg (by omega)]

/-! # §6 ★★★★★★ **THE ROW, REDUCED TO ITS PER-WIRE RELEASE FAMILY** -/

theorem shor_row_given_all_bands (de : DefEnv) (F : Nat) (c : Ctx) (dim m bits rec R : Nat)
    (C : BaseCom dim)
    (hm : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "m") = (m : ℂ))
    (hmb : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z)
      ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "dim") = (dim : ℂ))
    (hw : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z)
      (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        = ((m + 4 * bits + 3 : Nat) : ℂ))
    (hrm : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z)
      ((SExpr.var "rec").add (SExpr.var "m")) = ((rec + m : Nat) : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF de F (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (hzero : ∀ q : Nat,
      (q < m ∨ (m + bits ≤ q ∧ q < m + 4 * bits + 3)
        ∨ (m + 4 * bits + 3 ≤ q ∧ q < rec + m)) →
      ZeroAt dim q (c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (FormalRV.QParam.Ex1.bandAssign m bits R)))) :
    specTriple shShorReq de F c dim C := by
  rw [sh_obligation]
  intro j _hj
  set cx : Ctx := c.withVar "r" ((j : Nat) : ℂ) with hcx
  rw [shAssW_basis de F cx dim m bits R (hm _) (hmb _) (hd _) (hR _)]
  refine satisfiesWriter_of_support de F cx dim shEnsW _ ?_ ?_
  · exact c_eval_conjTranspose C _ (outer_conjTranspose _)
  refine shEnsW_support de F cx dim _ ?_ ?_ ?_
  · intro q hq
    rw [wires_range_q de F cx _ _ 0 m (by exact valN_lit _ _ _ _) (hm _)] at hq
    simp only [strideWires, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    exact hzero (0 + 1 * i) (Or.inl (by omega))
  · intro q hq
    rw [wires_range_q de F cx _ _ (m + bits) (m + 4 * bits + 3) (hmb _) (hw _)] at hq
    simp only [strideWires, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    exact hzero (m + bits + 1 * i) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · intro q hq
    rw [wires_range_q de F cx _ _ (m + 4 * bits + 3) (rec + m) (hw _) (hrm _)] at hq
    simp only [strideWires, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    exact hzero (m + 4 * bits + 3 + 1 * i) (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-! # §7 THE RELEASE CALCULUS OVER `shGadgets` — the four blocks, at the CALL

Nothing below mentions a `dim` or a setting; each is `∀`-parametric in the argument expressions,
exactly as Grover's §2–§6 are. -/

theorem nparH_defines :
    ∃ d : GadgetDef, GadgetEnv.find shGadgets "nparH" = some d
      ∧ d.params = ["n", "base"]
      ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.H ((GExpr.var "base").add (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem swapW_defines :
    ∃ d : GadgetDef, GadgetEnv.find shGadgets "swapW" = some d
      ∧ d.params = ["a", "b"]
      ∧ d.body = (Circ.CX (.var "a") (.var "b") ⨾ Circ.CX (.var "b") (.var "a")
          ⨾ Circ.CX (.var "a") (.var "b")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qftInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find shGadgets "qftInv" = some d
      ∧ d.params = ["n", "base"]
      ∧ d.body = Circ.seq
          (Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.seq
              (Circ.forRange "s" (.lit 0) (.var "i")
                (Circ.ctrl (.add (.var "base") (.var "s"))
                  (Circ.Rz (.add (.var "base") (.var "i")) (.sub (.var "i") (.var "s")))))
              (Circ.H (.add (.var "base") (.var "i")))))
          (Circ.forRange "i" (.lit 0) (.div (.var "n") (.lit 2))
            (Circ.call "swapW"
              [.add (.var "base") (.var "i"),
               .sub (.sub (.add (.var "base") (.var "n")) (.lit 1)) (.var "i")]
              (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem measurePhase_defines :
    ∃ d : GadgetDef, GadgetEnv.find shGadgets "measurePhase" = some d
      ∧ d.params = ["n", "base", "rec", "cb"]
      ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto ((GExpr.var "base").add (.var "i")) ((GExpr.var "cb").add (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem kz_nparH_call {dim q : Nat} (env envL : VarEnv) (fu : Nat) (nE bE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ bE.eval env [] + w) :
    KZ dim q [] envL 0
      (elabAt shGadgets [] (fu + 3) env
        (Circ.call "nparH" [nE, bE] (MapExpr.gen (GExpr.var "#i")))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := nparH_defines
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 2 + 1) env _)
  rw [FormalRV.QParam.elab_call_idM shGadgets [] (fu + 2) env hfind [nE, bE] idm_isId,
      hparams, hbody]
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
      (Circ.H ((GExpr.lit (bE.eval env [])).add (.var "i")))))
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  have hi' : i < nE.eval env [] := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi
  rw [FormalRV.QParam.elab_H]
  refine kz_H [] envL 0 _ ?_
  have hh := h i hi'
  show q ≠ 0 + (bE.eval env [] + (0 + i))
  omega

theorem kz_swapW_call {dim q : Nat} (env envL : VarEnv) (fu : Nat) (aE bE : GExpr)
    (ha : q ≠ aE.eval env []) (hb : q ≠ bE.eval env []) :
    KZ dim q [] envL 0
      (elabAt shGadgets [] (fu + 4) env
        (Circ.call "swapW" [aE, bE] (MapExpr.gen (GExpr.var "#i")))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := swapW_defines
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 3 + 1) env _)
  rw [FormalRV.QParam.elab_call_idM shGadgets [] (fu + 3) env hfind [aE, bE] idm_isId,
      hparams, hbody]
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 2 + 1) env
    (Circ.CX (.lit (aE.eval env [])) (.lit (bE.eval env []))
      ⨾ Circ.CX (.lit (bE.eval env [])) (.lit (aE.eval env []))
      ⨾ Circ.CX (.lit (aE.eval env [])) (.lit (bE.eval env []))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX,
      FormalRV.QParam.elab_CX, FormalRV.QParam.elab_CX]
  have ha' : q ≠ 0 + (GExpr.lit (aE.eval env [])).eval env [] := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using ha
  have hb' : q ≠ 0 + (GExpr.lit (bE.eval env [])).eval env [] := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hb
  exact kz_seq (kz_CX [] envL 0 _ _ ha' hb')
    (kz_seq (kz_CX [] envL 0 _ _ hb' ha') (kz_CX [] envL 0 _ _ ha' hb'))

theorem kz_qftInv_call {dim q : Nat} (env envL : VarEnv) (fu : Nat) (nE bE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ bE.eval env [] + w) :
    KZ dim q [] envL 0
      (elabAt shGadgets [] (fu + 8) env
        (Circ.call "qftInv" [nE, bE] (MapExpr.gen (GExpr.var "#i")))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qftInv_defines
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 7 + 1) env _)
  rw [FormalRV.QParam.elab_call_idM shGadgets [] (fu + 7) env hfind [nE, bE] idm_isId,
      hparams, hbody]
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 6 + 1) env
    (Circ.seq
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.seq
          (Circ.forRange "s" (.lit 0) (.var "i")
            (Circ.ctrl (.add (.lit (bE.eval env [])) (.var "s"))
              (Circ.Rz (.add (.lit (bE.eval env [])) (.var "i")) (.sub (.var "i") (.var "s")))))
          (Circ.H (.add (.lit (bE.eval env [])) (.var "i")))))
      (Circ.forRange "i" (.lit 0) (.div (.lit (nE.eval env [])) (.lit 2))
        (Circ.call "swapW"
          [.add (.lit (bE.eval env [])) (.var "i"),
           .sub (.sub (.add (.lit (bE.eval env [])) (.lit (nE.eval env []))) (.lit 1))
             (.var "i")]
          (MapExpr.gen (.var "#i"))))))
  rw [FormalRV.QParam.elab_seq]
  refine kz_seq ?_ ?_
  · rw [FormalRV.QParam.elab_forRange]
    refine kz_unrollAsc _ (fun i hi => ?_)
    have hi' : i < nE.eval env [] := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi
    rw [FormalRV.QParam.elab_seq]
    refine kz_seq ?_ ?_
    · rw [FormalRV.QParam.elab_forRange]
      refine kz_unrollAsc _ (fun s hs => ?_)
      have hs' : s < i := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hs
      rw [FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
      refine kz_ctrl_Rz [] envL 0 _ _ _ ?_ ?_
      · have hh := h s (by omega)
        show q ≠ 0 + (GExpr.add (.lit (bE.eval env [])) (.var "s")).eval
          (("s", _) :: ("i", _) :: env) []
        simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ bE.eval env [] + (0 + s))
      · have hh := h i hi'
        show q ≠ 0 + (GExpr.add (.lit (bE.eval env [])) (.var "i")).eval
          (("s", _) :: ("i", _) :: env) []
        simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ bE.eval env [] + (0 + i))
    · rw [FormalRV.QParam.elab_H]
      refine kz_H [] envL 0 _ ?_
      have hh := h i hi'
      show q ≠ 0 + (GExpr.add (.lit (bE.eval env [])) (.var "i")).eval (("i", _) :: env) []
      simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ bE.eval env [] + (0 + i))
  · rw [FormalRV.QParam.elab_forRange]
    refine kz_unrollAsc _ (fun i hi => ?_)
    have hi' : i < nE.eval env [] / 2 := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi
    refine kz_swapW_call _ envL fu _ _ ?_ ?_
    · have hh := h (0 + i) (by omega)
      simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hh
    · have hh := h (nE.eval env [] - 1 - (0 + i)) (by omega)
      have heq : bE.eval env [] + (nE.eval env [] - 1 - (0 + i))
          = bE.eval env [] + nE.eval env [] - 1 - (0 + i) := by omega
      rw [heq] at hh
      simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hh

/-- the readout PRESERVES every wire off its data band and off its record band. -/
theorem kz_measurePhase_call {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (nE bE recE cbE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ bE.eval env [] + w)
    (hc : ∀ w : Nat, w < nE.eval env [] → q ≠ cbE.eval env [] + w) :
    KZ dim q [] envL 0
      (elabAt shGadgets [] (fu + 7) env
        (Circ.call "measurePhase" [nE, bE, recE, cbE] (MapExpr.gen (GExpr.var "#i")))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := measurePhase_defines
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 6 + 1) env _)
  rw [FormalRV.QParam.elab_call_idM shGadgets [] (fu + 6) env hfind [nE, bE, recE, cbE]
        idm_isId, hparams, hbody]
  show KZ dim q [] envL 0 (elabAt shGadgets [] (fu + 5 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
      (Circ.mzInto ((GExpr.lit (bE.eval env [])).add (.var "i"))
        ((GExpr.lit (cbE.eval env [])).add (.var "i")))))
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  have hi' : i < nE.eval env [] := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi
  have hb := h i hi'
  have hcc := hc i hi'
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
  refine kz_seq (kz_measure [] envL 0 _ _ ?_ ?_) (kz_cif ?_ (kz_X [] envL 0 _ ?_))
  · show q ≠ 0 + (GExpr.add (.lit (bE.eval env [])) (.var "i")).eval (("i", _) :: env) []
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ bE.eval env [] + (0 + i))
  · show q ≠ (GExpr.add (.lit (cbE.eval env [])) (.var "i")).eval (("i", _) :: env) []
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ cbE.eval env [] + (0 + i))
  · show q ≠ (GExpr.add (.lit (cbE.eval env [])) (.var "i")).eval (("i", _) :: env) []
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ cbE.eval env [] + (0 + i))
  · show q ≠ 0 + (GExpr.add (.lit (bE.eval env [])) (.var "i")).eval (("i", _) :: env) []
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ bE.eval env [] + (0 + i))

/-- …and the readout RELEASES wire `base + i` from the clean slot `cb + i`. -/
theorem ez_measurePhase_call {dim : Nat} (env envL : VarEnv) (fu : Nat)
    (nE bE recE cbE : GExpr)
    (hband : ∀ a b : Nat, a < nE.eval env [] → b < nE.eval env [] →
      0 + (bE.eval env [] + a) ≠ cbE.eval env [] + b)
    (i : Nat) (hi : i < nE.eval env []) :
    EZ dim (0 + (bE.eval env [] + i)) (cbE.eval env [] + i) [] envL 0
      (elabAt shGadgets [] (fu + 6) env
        (Circ.call "measurePhase" [nE, bE, recE, cbE] (MapExpr.gen (GExpr.var "#i")))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := measurePhase_defines
  show EZ dim _ _ [] envL 0 (elabAt shGadgets [] (fu + 5 + 1) env _)
  rw [FormalRV.QParam.elab_call_idM shGadgets [] (fu + 5) env hfind [nE, bE, recE, cbE]
        idm_isId, hparams, hbody]
  show EZ dim _ _ [] envL 0
    (elabAt shGadgets [] (fu + 5) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.mzInto ((GExpr.lit (bE.eval env [])).add (.var "i"))
          ((GExpr.lit (cbE.eval env [])).add (.var "i")))))
  exact FormalRV.Examples.Grover.Readout.ez_recordBandAt (genv := shGadgets) (dim := dim)
    [] env envL fu 0 (.lit (nE.eval env []))
    ((GExpr.lit (bE.eval env [])).add (.var "i"))
    ((GExpr.lit (cbE.eval env [])).add (.var "i"))
    (bE.eval env []) (cbE.eval env [])
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    (fun a b ha hb => hband a b (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using ha) (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hb))
    i (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi)

/-! # §8 ★★★★★ BANDS 1 AND 3 OF THE `ensures`, PROVED (modulo the loop)

The ONE thing not discharged here is `hloop`: the controlled-modmult loop keeps a wire at or above
`m + 4·bits + 3` clean.  It is true for a SYNTACTIC reason — `@shift(m): modMulMCP(bits, …)`
occupies exactly `[m, m + 4·bits + 3)` and the control is `j < m`.

✅ **`hloop` IS PROVED IN §12g.**  ⚠ The reason this section originally gave for leaving it open —
"the tree has no `toBaseCom`-at-nonzero-offset transport for `modMulMCP`; every `_lower_G` lemma is
pinned at offset `0`" — is NOT why it was hard, and is left here only so the wrong diagnosis is on
the record next to its refutation.  No transport is needed: `FreshC` is syntactic and `toBaseCom`
threads `off` itself. -/

/-- BAND 3 `q[m + 4·bits + 3, rec + m)` — NEVER TOUCHED, and the record slots with it. -/
theorem kz_shProgC {dim q : Nat} (m bits N aa ainv rec G : Nat)
    (hqm : m ≤ q) (hqrec : ∀ w : Nat, w < m → q ≠ rec + m + w)
    (hloop : KZ dim q [] (shorEnv m bits N aa ainv rec) 0
      (elabAt shGadgets [] (G + 10) (shorEnv m bits N aa ainv rec) shModLoop)) :
    KZ dim q [] (shorEnv m bits N aa ainv rec) 0
      (elabAt shGadgets [] (G + 12) (shorEnv m bits N aa ainv rec) shProgC) := by
  rw [shProgC_eq, shProgTerm]
  show KZ dim q [] _ 0 (elabAt shGadgets [] (G + 11 + 1) _ _)
  rw [FormalRV.QParam.elab_seq]
  refine kz_seq (kz_nparH_call _ _ (G + 8) _ _ (fun w hw => ?_)) ?_
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ 0 + w)
  show KZ dim q [] _ 0 (elabAt shGadgets [] (G + 10 + 1) _ _)
  rw [FormalRV.QParam.elab_seq]
  refine kz_seq hloop ?_
  show KZ dim q [] _ 0 (elabAt shGadgets [] (G + 9 + 1) _ _)
  rw [FormalRV.QParam.elab_seq]
  refine kz_seq (kz_qftInv_call _ _ (G + 1) _ _ (fun w hw => ?_))
    (kz_measurePhase_call _ _ (G + 2) _ _ _ _ (fun w hw => ?_) (fun w hw => ?_))
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ 0 + w)
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ 0 + w)
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    have hne := hqrec w hwm
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hne

/-- BAND 1 `q[0, m)` — RELEASED BY THE READOUT: wire `i` from the record slot `rec + m + i`. -/
theorem cz_shProgC {dim : Nat} (m bits N aa ainv rec G i : Nat) (hi : i < m)
    (hloop : KZ dim (rec + m + i) [] (shorEnv m bits N aa ainv rec) 0
      (elabAt shGadgets [] (G + 10) (shorEnv m bits N aa ainv rec) shModLoop)) :
    CZc dim (0 + (0 + i)) ((rec + m) + i) [] (shorEnv m bits N aa ainv rec)
      (elabAt shGadgets [] (G + 12) (shorEnv m bits N aa ainv rec) shProgC) := by
  rw [shProgC_eq, shProgTerm]
  show CZc dim _ _ [] _ (elabAt shGadgets [] (G + 11 + 1) _ _)
  rw [FormalRV.QParam.elab_seq]
  refine cz_seq_right (kz_nparH_call _ _ (G + 8) _ _ (fun w hw => ?_)) ?_
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : rec + m + i ≠ 0 + w)
  show CZc dim _ _ [] _ (elabAt shGadgets [] (G + 10 + 1) _ _)
  rw [FormalRV.QParam.elab_seq]
  refine cz_seq_right hloop ?_
  show CZc dim _ _ [] _ (elabAt shGadgets [] (G + 9 + 1) _ _)
  rw [FormalRV.QParam.elab_seq]
  refine cz_seq_right (kz_qftInv_call _ _ (G + 1) _ _ (fun w hw => ?_)) ?_
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : rec + m + i ≠ 0 + w)
  have hEZ := ez_measurePhase_call (dim := dim) (shorEnv m bits N aa ainv rec)
    (shorEnv m bits N aa ainv rec) (G + 3)
    (GExpr.var "m") (GExpr.lit 0) (GExpr.var "rec")
    ((GExpr.var "rec").add (GExpr.var "m"))
    (fun a b ha hb => by
      have ha' : a < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using ha
      have e0 : (GExpr.lit 0).eval (shorEnv m bits N aa ainv rec) [] = 0 := rfl
      have e1 : ((GExpr.var "rec").add (GExpr.var "m")).eval (shorEnv m bits N aa ainv rec) []
          = rec + m := rfl
      show 0 + ((GExpr.lit 0).eval (shorEnv m bits N aa ainv rec) [] + a)
        ≠ ((GExpr.var "rec").add (GExpr.var "m")).eval (shorEnv m bits N aa ainv rec) [] + b
      rw [e0, e1]
      omega)
    i (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hi)
  show EZ dim (0 + (0 + i)) ((rec + m) + i) [] _ 0 _
  simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hEZ

/-! # §9 ★★★★★★ **THE ROW, REDUCED TO EXACTLY TWO GOALS** -/

/-- **GOAL 1 — ✅ DISCHARGED IN §12g (`shorLoopClean`), at `G = F + 20`.**  The modmult loop
    preserves cleanliness at every wire at or above `m+4·bits+3`.  A FRESHNESS fact: nothing in the
    loop touches those wires.  ⚠ The sentence that used to end this docstring — "it needs a
    `KF`/`FreshC` walk through `modMulMCP` at offset `m`, which the tree cannot yet spell" — was
    HALF right: the walk was indeed the missing thing, but the tree spells it in ONE induction
    (`kf_of_straightLine`), because an `off` is a number in a side condition, not a transport. -/
def ShorLoopClean (dim m bits N aa ainv rec G : Nat) : Prop :=
  ∀ q : Nat, m + 4 * bits + 3 ≤ q →
    KZ dim q [] (shorEnv m bits N aa ainv rec) 0
      (elabAt shGadgets [] (G + 10) (shorEnv m bits N aa ainv rec) shModLoop)

/-- **GOAL 2** — the modmult work register `q[m+bits, m+4·bits+3)` comes back to `|0⟩`.
    ⚠ NOT a freshness fact: `cAddModN`'s flag returns to `|0⟩` only when its accumulator is `< N`,
    so this needs the modular-exponentiation invariant carried over the WHOLE `nparH`
    superposition — the genuinely open half of the row. -/
def ShorWorkClean (dim m bits R : Nat) (C : BaseCom dim) : Prop :=
  ∀ q : Nat, m + bits ≤ q → q < m + 4 * bits + 3 →
    ZeroAt dim q (c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (FormalRV.QParam.Ex1.bandAssign m bits R)))

theorem shor_row_reduced (de : DefEnv) (F : Nat) (c : Ctx)
    (dim m bits N aa ainv rec R G : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hm : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "m") = (m : ℂ))
    (hmb : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z)
      ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "dim") = (dim : ℂ))
    (hw : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z)
      (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        = ((m + 4 * bits + 3 : Nat) : ℂ))
    (hrm : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z)
      ((SExpr.var "rec").add (SExpr.var "m")) = ((rec + m : Nat) : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF de F (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (hC : (elabAt shGadgets [] (G + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C)
    (hloop : ShorLoopClean dim m bits N aa ainv rec G)
    (hband2 : ShorWorkClean dim m bits R C) :
    specTriple shShorReq de F c dim C := by
  refine shor_row_given_all_bands de F c dim m bits rec R C hm hmb hd hw hrm hR (fun q hq => ?_)
  rcases hq with h1 | h2 | h3
  · have hsl : ZeroAt dim (rec + m + q)
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (FormalRV.QParam.Ex1.bandAssign m bits R)) := by
      refine zeroAt_pureOf dim (rec + m + q) _ (by omega) ?_
      simp only [FormalRV.QParam.Ex1.bandAssign]
      rw [if_neg (by omega)]
    have hres := cz_shProgC (dim := dim) m bits N aa ainv rec G q h1
      (hloop (rec + m + q) (by omega)) C hC _ hsl
    simpa using hres
  · exact hband2 q h2.1 h2.2
  · have hin : ZeroAt dim q (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (FormalRV.QParam.Ex1.bandAssign m bits R)) := by
      refine zeroAt_pureOf dim q _ (by omega) ?_
      simp only [FormalRV.QParam.Ex1.bandAssign]
      rw [if_neg (by omega)]
    exact kz_shProgC (dim := dim) (q := q) m bits N aa ainv rec G (by omega)
      (fun w hw => by omega) (hloop q h3.1) C hC _ hin

/-! # §10 ⚠⚠ ANTI-VACUITY — THE LOWERING EXISTS AT THE SMALLEST `requires`-LEGAL SETTING

`m = 4, bits = 3, N = 3, a = 2, ainv = 2, rec = 19, dim = 27` is FORCED by the block's own
`requires`: `N² < 2^m ≤ 2N²` gives `9 < 16 ≤ 18`, `2N ≤ 2^bits` gives `6 ≤ 8`, `0 < a < N` with
`a % N ≠ 1` gives `a = 2`, `(a·ainv) % N = 1` gives `ainv = 2`, `Order(2, 2, 3)` holds,
`m + 4·bits + 3 = 19` forces `rec ≥ 19`, and `rec + 2m ≤ dim` forces `dim ≥ 27`.
A row met by REFUSAL would fail here. -/

theorem sh_lowers_at_the_smallest_legal_setting :
    ∃ C : BaseCom 27,
      (elabAt shGadgets [] (28 + 12) (shorEnv 4 3 3 2 2 19) shProgC).toBaseCom
        [] 27 (shorEnv 4 3 3 2 2 19) 0 = some C
      ∧ 0 < FormalRV.QParamSpec.comOps C :=
  ⟨_, rfl, by decide⟩

/-! # §11 ✅ **A VACUITY DEFECT, FOUND AND REPAIRED — `shor`'s `requires` USED TO BE UNSATISFIABLE**

⚠⚠⚠ **THE DEFECT.**  The block opens `∀ r < N .` and its `requires` USED TO READ
`0 < m ∧ BasicSetting(a, r, N, m, bits) ∧ …`.  `BasicSetting` expands through `Order(a, r, N)`
whose first conjunct is `0 < r`, and `SpecBlock.pre` applies the binder prefix to the WHOLE
`requires` — so `pre` read *"for EVERY `r < N`: `0 < r` and …"*, which is FALSE at `r = 0`, at
every `N > 0`, and `N > 0` is forced by the same line (`0 < a ∧ a < N`).
⇒ `specSat shShorReq …`, whose shape is `∀ dim e, b.pre … → …`, was **VACUOUSLY TRUE**, and no
proof of it said anything about the program.  A theorem `sh_pre_is_unsatisfiable` used to stand
here and PROVED that.

✅ **THE REPAIR (owner decision, 2026-08-25): fix the `.prog` text, not the language.**  The order
condition is a HYPOTHESIS about `r`, not an assertion true of every `r`, so it is now the
ANTECEDENT of an implication:

    requires   BasicSetting(a, r, N, m, bits)
               →  0 < m  ∧  CircuitSizing(N, bits)  ∧  …

which is also what the block MEANT: *"if `r` is the order of `a` mod `N`, then …"* — Shor's theorem.
The language already had `→` (`Parser.lean:902` parses it to `SProp'.imp`, `QParamExpr.lean:496`
gives it implication semantics) and `Order` itself already used it, so this needed no language
change and no new syntax.  ⚠ Binder-scope was NOT changed: 60 of the design corpus's 75 blocks open
with a binder and a `requires`-scoping change would silently reinterpret every one of them.

★ **AND THE REPAIR IS WHY THE WITNESS BELOW IS CHEAP.**  The consequent mentions `m`, `bits`, `N`,
`a`, `ainv`, `rec`, `dim` — and **no `r`**.  So `pre` (a `∀ r < N` of an implication) follows from
the consequent alone, at every `r`, whether or not the antecedent holds.  The old shape could not
be discharged this way at any `r`, which is exactly what made it unsatisfiable.

★ `shor` is the ONLY block in `50_Shor.prog` whose `requires` constrained its own binder variable;
every other block's binder (`u`, `v`, `x`, `f`, `d`) is unmentioned by its `requires`.
★ The `define`s are MACRO-EXPANDED by the reader, not stored: `shDefs.find? "Order"` and
`shDefs.find? "BasicSetting"` are both `none`, and the parsed `requires` carries
`SProp'.imp (SProp'.and …) …` with `SProp'.cmp .lt (.lit 0) (.var "r")` inline in the antecedent. -/

/-- The witness setting: `N = 3`, `a = ainv = 2` (`2·2 = 4 ≡ 1 mod 3`), `m = 4` (`9 < 16 ≤ 18`),
    `bits = 3` (`3 < 8` and `6 ≤ 8`), `rec = 19` (`4 + 12 + 3`), `dim = 27` (`19 + 4 + 4`).
    ⚠ This is the SAME setting `sh_lowers_at_the_smallest_legal_setting` lowers the program at, so
    the precondition and the lowering are witnessed at ONE point, not at two convenient ones. -/
abbrev shPreWitCtx : Ctx :=
  { vars := [("m", ((4:Nat):ℂ)), ("bits", ((3:Nat):ℂ)), ("N", ((3:Nat):ℂ)),
             ("a", ((2:Nat):ℂ)), ("ainv", ((2:Nat):ℂ)), ("rec", ((19:Nat):ℂ)),
             ("dim", ((27:Nat):ℂ))] }

/-- ★★★★★★ **THE REPAIRED `requires` IS SATISFIABLE — the anti-vacuity witness the old shape could
    not have.**  ⚠ This is the theorem that must exist for `specSat shShorReq` to mean anything:
    an unsatisfiable hypothesis passes every gate.  Note it holds for EVERY `de` and `F`, because
    the consequent contains no `define` call — only the antecedent did. -/
theorem sh_pre_is_satisfiable (de : DefEnv) (F : Nat) :
    shShorReq.pre de F shPreWitCtx := by
  intro j _hj _hant
  refine ⟨holds_lt _ _ _ _ _ 0 4 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
          ⟨holds_le _ _ _ _ _ 1 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
           holds_le _ _ _ _ _ 6 8
             (valN_mul _ _ _ _ _ 2 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
             (valN_pow _ _ _ _ _ 2 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (by omega)⟩,
          holds_eq _ _ _ _ _ 1 1
            (valN_mod _ _ _ _ _ 4 3
              (valN_mul _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
              (valN_var _ _ _ _ _ rfl) (by omega))
            (valN_lit _ _ _ _) rfl,
          holds_le _ _ _ _ _ 19 19
            (valN_add _ _ _ _ _ 16 3
              (valN_add _ _ _ _ _ 4 12 (valN_var _ _ _ _ _ rfl)
                (valN_mul _ _ _ _ _ 4 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))
              (valN_lit _ _ _ _))
            (valN_var _ _ _ _ _ rfl) (by omega),
          holds_le _ _ _ _ _ 27 27
            (valN_add _ _ _ _ _ 23 4
              (valN_add _ _ _ _ _ 19 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
              (valN_var _ _ _ _ _ rfl))
            (valN_var _ _ _ _ _ rfl) (by omega),
          holds_ne _ _ _ _ _ 2 1
            (valN_mod _ _ _ _ _ 2 3 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega))
            (valN_lit _ _ _ _) (by omega)⟩

/-- ⚠⚠ **AND THE ANTECEDENT IS NOT VACUOUS EITHER — `r = 2` REALLY IS THE ORDER OF `2` MOD `3`.**
    Without this, `sh_pre_is_satisfiable` could be true only because `BasicSetting` is unmeetable,
    which would move the vacuity rather than remove it.  `2^2 = 4 ≡ 1 (mod 3)` and `2^1 = 2 ≢ 1`. -/
theorem sh_antecedent_is_met_at_r_eq_2 :
    0 < 2 ∧ (2:Nat) ^ 2 % 3 = 1 ∧ ∀ s < 2, 0 < s → (2:Nat) ^ s % 3 ≠ 1 := by
  refine ⟨by omega, by norm_num, ?_⟩
  intro s hs hs0
  interval_cases s <;> norm_num

/-! # §12 ★★★★★★ **GOAL 1, DISCHARGED — THE `ShorLoopClean` FRESHNESS CALCULUS**

⚠⚠ **§8's DIAGNOSIS WAS WRONG.**  It said the loop row was blocked because "the tree has no
`toBaseCom`-at-nonzero-offset transport for `modMulMCP`; every `_lower_G`/`_lower_gate` lemma is
pinned at offset `0`".  Nothing below transports a lowering.  `FreshC` (`GroverAncilla` §2.3) is a
SYNTACTIC predicate on the lowered term, and `Circ.toBaseCom` threads `off` itself — so an offset
is not an obstacle, it is a NUMBER in a side condition.  What was actually missing was ONE rule.

★★★★★ **THE ONE RULE IS `kf_of_straightLine` (§12c)** — the cheaper of the two routes.  Instead of
~21 hand-written `kf_<gadget>_call` lemmas (one per gadget under `modMulMCP`), a single induction
over `CircBaseComGateFragment.straightLine` promotes the ALREADY-PROVED `Gate`-level facts

  * `encodeAdapter_straightLine` + `encodeAdapter_toGate` + `encode_to_mult_adapter_wellTyped_tight`
  * `modMulInPlace_straightLine` + `modMulInPlace_toGate` + `modmult_inplace_candidate_wellTyped_tight`

to `KF`.  The reading is the physical one: *a straight-line block is fresh at every wire at or above
`off + W`, for any width `W` its `Gate` is well-typed in.*  `Gate.WellTyped W g` already says "every
wire of `g` is `< W`"; all of §12a–c is carrying that through `Circ`'s three loop forms.

⚠ The loop cells are quantified over `k ∈ ks`, NOT over all `k`: `cellG k` is unconstrained off the
range, so the unrestricted form is UNPROVABLE, not merely inconvenient.

★ **NO `dim` HYPOTHESIS ANYWHERE IN §12** — freshness needs no `q < dim`, no `0 < dim` and no
well-typedness of the ambient register.  The only arithmetic hypothesis is `1 ≤ bits`, which is
`modMulMCP`'s own `requires`. -/

section FreshnessCalculus

open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge

/-! ## §12a  `Gate.WellTyped` DECOMPOSES OVER THE LOOP FOLDS -/

theorem wellTyped_foldl_seq (W : Nat) (cell : Nat → Gate) :
    ∀ (ks : List Nat) (g0 : Gate),
      Gate.WellTyped W (ks.foldl (fun a k => Gate.seq a (cell k)) g0) →
      Gate.WellTyped W g0 ∧ ∀ k ∈ ks, Gate.WellTyped W (cell k) := by
  intro ks
  induction ks with
  | nil => intro g0 h; exact ⟨h, fun k hk => absurd hk (by simp)⟩
  | cons k ks ih =>
      intro g0 h
      rw [List.foldl_cons] at h
      obtain ⟨h0, hks⟩ := ih _ h
      exact ⟨h0.1, fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact h0.2
        · exact hks j hj'⟩

theorem wellTyped_foldr_seq (W : Nat) (cell : Nat → Gate) :
    ∀ (ks : List Nat) (g0 : Gate),
      Gate.WellTyped W (ks.foldr (fun k a => Gate.seq (cell k) a) g0) →
      Gate.WellTyped W g0 ∧ ∀ k ∈ ks, Gate.WellTyped W (cell k) := by
  intro ks
  induction ks with
  | nil => intro g0 h; exact ⟨h, fun k hk => absurd hk (by simp)⟩
  | cons k ks ih =>
      intro g0 h
      rw [List.foldr_cons] at h
      obtain ⟨h0, hks⟩ := ih _ h.2
      exact ⟨h0, fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact h.1
        · exact hks j hj'⟩

/-! ## §12b  `FreshC` COMPOSES OVER THE TWO `Com.useq` FOLDS -/

theorem freshC_foldl_useq {dim q : Nat} (cell : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (c0 : BaseCom dim), FreshC dim q c0 →
      (∀ k ∈ ks, FreshC dim q (cell k)) →
      FreshC dim q (ks.foldl (fun a k => Com.useq a (cell k)) c0) := by
  intro ks
  induction ks with
  | nil => intro c0 h _; exact h
  | cons k ks ih =>
      intro c0 h hc
      exact ih _ ⟨h, hc k (by simp)⟩ (fun j hj => hc j (by simp [hj]))

theorem freshC_foldr_useq {dim q : Nat} (cell : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (c0 : BaseCom dim), FreshC dim q c0 →
      (∀ k ∈ ks, FreshC dim q (cell k)) →
      FreshC dim q (ks.foldr (fun k a => Com.useq (cell k) a) c0) := by
  intro ks
  induction ks with
  | nil => intro c0 h _; exact h
  | cons k ks ih =>
      intro c0 h hc
      exact ⟨hc k (by simp), ih _ h (fun j hj => hc j (by simp [hj]))⟩

/-! ## §12c ★★★★★★ **THE ONE GENERIC RULE**

`straightLine c` + `c.toGate? env aenv = some g` + `Gate.WellTyped W g` + `off + W ≤ q`
⇒ `KF dim q aenv env off c`.

The four leaves are the `kf_*` rules of `GroverAncilla` §2.3 plus `BaseUCom.fresh_CCX_mp` (the
Toffoli lowers through `Gate.toUCom` to the fifteen-gate Clifford+T decomposition, and freshness of
that is exactly SQIR's `fresh_CCX`).  The three loop arms are §12a ∘ §12b through the
match-eliminated folds `toGate_forRange*` / `toBaseCom_forRange*`. -/

theorem kf_of_straightLine {dim q W : Nat} (aenv : ArrEnv) :
    ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g → Gate.WellTyped W g → off + W ≤ q →
      KF dim q aenv env off c := by
  intro c
  induction c with
  | skip => intro _ env off _ _ _ _; exact kf_skip aenv env off
  | X e =>
      intro _ env off g hg hwt hle
      have hge : g = Gate.X (e.eval env aenv) := (Option.some.inj hg).symm
      subst hge
      exact kf_X aenv env off e (by have : e.eval env aenv < W := hwt; omega)
  | CX a b =>
      intro _ env off g hg hwt hle
      have hge : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := (Option.some.inj hg).symm
      subst hge
      obtain ⟨h1, h2, _⟩ := hwt
      exact kf_CX aenv env off a b (by omega) (by omega)
  | CCX a b c =>
      intro _ env off g hg hwt hle
      have hge : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) :=
        (Option.some.inj hg).symm
      subst hge
      obtain ⟨h1, h2, h3, _⟩ := hwt
      intro C hC
      have hC' : (Com.embedU (Gate.toUCom dim
          (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv)
            (off + c.eval env aenv))) : BaseCom dim) = C := Option.some.inj hC
      cases hC'
      show BaseUCom.is_fresh q (BaseUCom.CCX (off + a.eval env aenv) (off + b.eval env aenv)
        (off + c.eval env aenv))
      exact BaseUCom.fresh_CCX_mp q _ _ _ (by omega) (by omega) (by omega)
  | seq a b iha ihb =>
      intro hfrag env off g hg hwt hle
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      obtain ⟨ga, gb, hga, hgb, rfl⟩ := toGate_seq_split env aenv a b g hg
      exact kf_seq (iha hf.1 env off ga hga hwt.1 hle) (ihb hf.2 env off gb hgb hwt.2 hle)
  | ite p a b iha ihb =>
      intro hfrag env off g hg hwt hle
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      have hgi : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv)
          = some g := hg
      intro C hC
      have hlow : (Circ.ite p a b).toBaseCom aenv dim env off
          = (if p.eval env aenv then a.toBaseCom aenv dim env off
             else b.toBaseCom aenv dim env off) := rfl
      rw [hlow] at hC
      by_cases hp : p.eval env aenv
      · rw [if_pos hp] at hC hgi; exact iha hf.1 env off g hgi hwt hle C hC
      · rw [if_neg hp] at hC hgi; exact ihb hf.2 env off g hgi hwt hle C hC
  | forRange v lo hi b ih =>
      intro hfrag env off g hg hwt hle
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      set cellG : Nat → Gate :=
        fun k => (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k) with hcellG
      have hbodyG : ∀ k, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv = some (cellG k) :=
        fun k => (Option.some_get (hsG k)).symm
      rw [toGate_forRange_foldl env aenv v lo hi b cellG hbodyG] at hg
      have hgfold := (Option.some.inj hg).symm
      subst hgfold
      obtain ⟨_, hwtc⟩ := wellTyped_foldl_seq W cellG _ _ hwt
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := fun k => straightLine_lowers dim aenv b hfb _ off (cellG k) (hbodyG k)
      set cellC : Nat → BaseCom dim :=
        fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k)
        with hcellC
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some (cellC k) := fun k => (Option.some_get (hsC k)).symm
      intro C hC
      rw [toBaseCom_forRange_foldl dim aenv env off v lo hi b cellC hbodyC] at hC
      cases Option.some.inj hC
      exact freshC_foldl_useq cellC _ Com.cskip trivial
        (fun k hk => ih hfb _ off (cellG k) (hbodyG k) (hwtc k hk) hle _ (hbodyC k))
  | forRangeH v lo hi b ih =>
      intro hfrag env off g hg hwt hle
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      set cellG : Nat → Gate :=
        fun k => (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k) with hcellG
      have hbodyG : ∀ k, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv = some (cellG k) :=
        fun k => (Option.some_get (hsG k)).symm
      rw [toGate_forRangeH_foldr env aenv v lo hi b cellG hbodyG] at hg
      have hgfold := (Option.some.inj hg).symm
      subst hgfold
      obtain ⟨_, hwtc⟩ := wellTyped_foldr_seq W cellG _ _ hwt
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := fun k => straightLine_lowers dim aenv b hfb _ off (cellG k) (hbodyG k)
      set cellC : Nat → BaseCom dim :=
        fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k)
        with hcellC
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some (cellC k) := fun k => (Option.some_get (hsC k)).symm
      intro C hC
      rw [toBaseCom_forRangeH_foldr dim aenv env off v lo hi b cellC hbodyC] at hC
      cases Option.some.inj hC
      exact freshC_foldr_useq cellC _ Com.cskip trivial
        (fun k hk => ih hfb _ off (cellG k) (hbodyG k) (hwtc k hk) hle _ (hbodyC k))
  | forRangeDown v hi b ih =>
      intro hfrag env off g hg hwt hle
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, k) :: env)
        rw [hgk]; rfl
      set cellG : Nat → Gate :=
        fun k => (b.toGate? ((v, k) :: env) aenv).get (hsG k) with hcellG
      have hbodyG : ∀ k, b.toGate? ((v, k) :: env) aenv = some (cellG k) :=
        fun k => (Option.some_get (hsG k)).symm
      rw [toGate_forRangeDown_foldl env aenv v hi b cellG hbodyG] at hg
      have hgfold := (Option.some.inj hg).symm
      subst hgfold
      obtain ⟨_, hwtc⟩ := wellTyped_foldl_seq W cellG _ _ hwt
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome
          = true := fun k => straightLine_lowers dim aenv b hfb _ off (cellG k) (hbodyG k)
      set cellC : Nat → BaseCom dim :=
        fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).get (hsC k) with hcellC
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off
          = some (cellC k) := fun k => (Option.some_get (hsC k)).symm
      intro C hC
      rw [toBaseCom_forRangeDown_foldl dim aenv env off v hi b cellC hbodyC] at hC
      cases Option.some.inj hC
      exact freshC_foldl_useq cellC _ Com.cskip trivial
        (fun k hk => ih hfb _ off (cellG k) (hbodyG k) (hwtc k hk) hle _ (hbodyC k))
  | H _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | embed _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])

/-! ## §12d  THE GENERAL `.ctrl` ARM, PACKAGED

`FormalRV.Examples.Grover.Ancilla.kf_ctrl_general` is stated POINTWISE (body command in, compiled command out), because
`Circ.toBaseCom` special-cases `.ctrl _ (.Rz _ _)` BEFORE its general arm, so a `KF`-to-`KF` form
cannot be written for an arbitrary body without splitting on that match.  At an `.embed` body — the
only shape the `shor` loop uses — the constructor heads differ, the general arm applies
definitionally, and the packaged rule is six lines.

★ This is where `@ shift(m)` is consumed: `kf_embed` turns the placement into `off + m`, the ONLY
place `m` enters the body's side condition. -/

theorem kf_ctrl_embed {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat}
    {e o : GExpr} {b : Circ}
    (hq : q ≠ off + e.eval envL aenv)
    (hb : KF dim q aenv envL (off + o.eval envL aenv) b) :
    KF dim q aenv envL off (Circ.ctrl e (Circ.embed o b)) := by
  intro C hC
  have hC' : (match (Circ.embed o b).toBaseCom aenv dim envL off with
              | some bc => Com.control? (off + e.eval envL aenv) bc
              | none    => none) = some C := hC
  cases hbc : (Circ.embed o b).toBaseCom aenv dim envL off with
  | none => rw [hbc] at hC'; exact absurd hC' (by simp)
  | some bc =>
      rw [hbc] at hC'
      exact kf_ctrl_general hq (FormalRV.QParamSpec.BasisAncillaFreshness.kf_embed hb) bc hbc C hC'

/-! ## §12e  `modMulMCP` IS FRESH ABOVE ITS OWN DECLARED WIDTH `4·bits+3`

Three statements: two `encodeAdapter`s at the block's base and one `modMulInPlace` under
`@ shift(bits)`.  `straightLine` EXCLUDES `.embed`, so the middle one cannot go to §12c whole —
`kf_embed` peels the shift first, and then each of the three IS straight-line.

⚠ The widths are the corpus's own and they are TIGHT, not slack: the adapter reaches wire
`4·bits+2`, and `modMulInPlace` reaches `3·bits+2` at ITS base, i.e. `bits + (3·bits+3) = 4·bits+3`
from the block's base.  That is exactly the `q: 4*bits + 3` the `.prog` block declares. -/

theorem mcp_split (bits N a ainv F : Nat) (env : VarEnv) :
    elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv] MapExpr.idM)
      = Circ.seq
          (elabAt shGadgets [] (F + 14 + 11) env
            (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM))
          (Circ.seq
            (Circ.embed (GExpr.lit bits)
              (elabAt shGadgets [] (F + 24) env
                (Circ.call "modMulInPlace"
                  [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv] MapExpr.idM)))
            (elabAt shGadgets [] (F + 13 + 11) env
              (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM))) := rfl

theorem kf_modMulMCP_call {dim q : Nat} (env envL : VarEnv) (F bits N a ainv off : Nat)
    (hb1 : 1 ≤ bits) (hq : off + (4 * bits + 3) ≤ q) :
    KF dim q [] envL off
      (elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv] MapExpr.idM)) := by
  rw [mcp_split bits N a ainv F env]
  refine kf_seq ?_ (kf_seq (FormalRV.QParamSpec.BasisAncillaFreshness.kf_embed ?_) ?_)
  · exact kf_of_straightLine [] _ (encodeAdapter_straightLine bits (F + 14) env) envL off
      (encode_to_mult_adapter bits) (encodeAdapter_toGate bits (F + 14) env envL)
      (encode_to_mult_adapter_wellTyped_tight bits (4 * bits + 3) hb1 (le_refl _)) hq
  · show KF dim q [] envL (off + bits) _
    exact kf_of_straightLine [] _ (modMulInPlace_straightLine bits N a ainv F env) envL
      (off + bits) (modmult_inplace_candidate bits N a ainv)
      (modMulInPlace_toGate bits N a ainv F env envL)
      (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3 * bits + 3) hb1 (le_refl _))
      (by omega)
  · exact kf_of_straightLine [] _ (encodeAdapter_straightLine bits (F + 13) env) envL off
      (encode_to_mult_adapter bits) (encodeAdapter_toGate bits (F + 13) env envL)
      (encode_to_mult_adapter_wellTyped_tight bits (4 * bits + 3) hb1 (le_refl _)) hq

/-! ## §12f  THE CALL SITE — the program writes `@ id()` and SYMBOLIC arguments

`MapExpr.idM` IS `MapExpr.gen (GExpr.var "#i")` (`GateLang.lean:328`, `idxVar = "#i"`), and `elabAt`
literalises a call's arguments in the CALLER's environment before substituting.  So the program's
`modMulMCP(bits, N, a^(2^(m-1-j)) % N, …) @ id()` and the `lit`-argument form of §12e elaborate to
the SAME term — one `rfl`.  Only `bits` then has to be named, because it is the only argument the
width bound mentions. -/

theorem mcp_call_lits (env : VarEnv) (F : Nat) (e1 e2 e3 e4 : GExpr) :
    elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP" [e1, e2, e3, e4] (MapExpr.gen (GExpr.var "#i")))
      = elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP"
          [GExpr.lit (e1.eval env []), GExpr.lit (e2.eval env []),
           GExpr.lit (e3.eval env []), GExpr.lit (e4.eval env [])] MapExpr.idM) := rfl

theorem kf_modMulMCP_gen {dim q : Nat} (env envL : VarEnv) (F : Nat) (e1 e2 e3 e4 : GExpr)
    (bits off : Nat) (hbits : e1.eval env [] = bits) (hb1 : 1 ≤ bits)
    (hq : off + (4 * bits + 3) ≤ q) :
    KF dim q [] envL off
      (elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP" [e1, e2, e3, e4] (MapExpr.gen (GExpr.var "#i")))) := by
  rw [mcp_call_lits env F e1 e2 e3 e4, hbits]
  exact kf_modMulMCP_call env envL F bits _ _ _ off hb1 hq

/-! ## §12g ★★★★★★ **GOAL 1 — `ShorLoopClean`, PROVED**

The fuel is `F + 20` and that is FORCED, not chosen: `elabAt` spends one unit at the `forRange`, one
at the `ctrl` and one at the `embed`, so the `modMulMCP` call sits at `(F+20+10) - 3 = F+27`, which
is the fuel every `Gate`-arrow lemma in `Audit/Vanilla/Proof.lean` is stated at.

⚠ The two side conditions are the whole content, and both are about `m` alone:
  * the CONTROL is wire `j < m`, and `q ≥ m + 4·bits + 3 > m > j`;
  * the BODY sits at offset `0 + m` and is fresh above `m + (4·bits+3)`.
`N`, `a`, `ainv`, `rec`, `dim` and the STATE do not enter — which is what "freshness only" means. -/

theorem shorLoopClean (dim m bits N aa ainv rec F : Nat) (hb1 : 1 ≤ bits) :
    ShorLoopClean dim m bits N aa ainv rec (F + 20) := by
  intro q hq
  show KZ dim q [] _ 0 (elabAt shGadgets [] (F + 29 + 1) _ shModLoop)
  show KZ dim q [] _ 0 (elabAt shGadgets [] (F + 29 + 1) _
    (Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") _))
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  have hi' : i < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hi
  refine kz_of_kf ?_
  show KF dim q [] _ 0 (elabAt shGadgets [] (F + 28 + 1) _ _)
  rw [FormalRV.QParam.elab_ctrl]
  show KF dim q [] _ 0 (Circ.ctrl _ (elabAt shGadgets [] (F + 27 + 1) _ _))
  rw [FormalRV.QParam.elab_embed]
  refine kf_ctrl_embed ?_ ?_
  · show q ≠ 0 + (0 + i)
    omega
  · show KF dim q [] (shorEnv m bits N aa ainv rec) (0 + m) _
    exact kf_modMulMCP_gen _ _ F _ _ _ _ bits (0 + m) rfl hb1 (by omega)

/-! ## §12h ★★★★★★ **THE ROW, NOW FROM EXACTLY ONE HYPOTHESIS**

`ShorWorkClean` (GOAL 2) is all that is left, and it is NOT a freshness fact — see its docstring in
§9: `cAddModN`'s flag returns to `|0⟩` only under the modular-exponentiation `< N` invariant, so no
per-wire `∀ρ` claim can carry it. -/

theorem shor_row_one_goal (de : DefEnv) (Fs : Nat) (c : Ctx)
    (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "m") = (m : ℂ))
    (hmb : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "dim") = (dim : ℂ))
    (hw : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        = ((m + 4 * bits + 3 : Nat) : ℂ))
    (hrm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "rec").add (SExpr.var "m")) = ((rec + m : Nat) : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF de Fs (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C)
    (hband2 : ShorWorkClean dim m bits R C) :
    specTriple shShorReq de Fs c dim C :=
  shor_row_reduced de Fs c dim m bits N aa ainv rec R (F + 20) C hbits hrec hdim
    hm hmb hd hw hrm hR hC (shorLoopClean dim m bits N aa ainv rec F hbits) hband2

/-! ## §12i ⚠⚠ ANTI-VACUITY FOR THE NEW COLUMN

`KZ`/`KF` both read `∀ C, lowering = some C → …`, so a term that REFUSES to lower satisfies them
VACUOUSLY — and `Circ.toBaseCom` refuses a `.ctrl` whose body does not lower, or whose control wire
sits inside its own body's footprint.  So the column needs a witness that the loop really lowers,
at a setting the block's own `requires` admits.  `28 = 8 + 20` is the fuel §10 already uses. -/

theorem sh_loopClean_at_the_smallest_legal_setting :
    ShorLoopClean 27 4 3 3 2 2 19 28 := shorLoopClean 27 4 3 3 2 2 19 8 (by omega)

theorem sh_loop_lowers_at_the_smallest_legal_setting :
    ∃ C : BaseCom 27,
      (elabAt shGadgets [] (28 + 10) (shorEnv 4 3 3 2 2 19) shModLoop).toBaseCom
        [] 27 (shorEnv 4 3 3 2 2 19) 0 = some C
      ∧ 0 < FormalRV.QParamSpec.comOps C :=
  ⟨_, rfl, by decide⟩

/-- …and `shor_row_one_goal`'s OWN `hC` shape (fuel `F + 20 + 12`, not §10's `28 + 12`) is
    inhabited at the same setting, with `F = 8`.  ⚠ Without this the row's fuel arithmetic could be
    off by a unit and every hypothesis would still typecheck. -/
theorem sh_rowC_at_the_smallest_legal_setting :
    ∃ C : BaseCom 27,
      (elabAt shGadgets [] (8 + 20 + 12) (shorEnv 4 3 3 2 2 19) shProgC).toBaseCom
        [] 27 (shorEnv 4 3 3 2 2 19) 0 = some C
      ∧ 0 < FormalRV.QParamSpec.comOps C :=
  ⟨_, rfl, by decide⟩

end FreshnessCalculus

/-! # §13 ⚠⚠⚠ **GOAL 2 (`ShorWorkClean`), SCOPED — AND IT IS NOT `shor`-LOCAL**

NOT ATTEMPTED here, deliberately.  What follows is the survey, with every claim checked against the
tree rather than recalled.

## §13a  WHY NO PER-WIRE `∀ρ` RULE CAN DO IT (the §9 docstring, confirmed)

`KZ dim q … c` reads `∀ ρ, ZeroAt q ρ → ZeroAt q (c_eval C ρ)`.  At `q` in the work band that
statement is **FALSE**, not merely unproved: take `ρ = pureOf dim f` with `f` clean at `q` but with
the data band holding some `x ≥ N`; `cAddModN`'s flag then ends at `1`.  So §12's whole calculus is
inapplicable by construction, and the obligation has to be carried at the SPECIFIC input state —
which is why `ShorWorkClean` (§9) is stated on `c_eval C (pureOf dim (bandAssign m bits R))` and not
as a `KZ`.

## §13b  WHAT IS ALREADY THERE, AND EXACTLY HOW FAR IT REACHES

  * `modmult_MCP_gate_apply_encode` (`Arithmetic/…/CleanBundleAndAdapter.lean:438`) —
    `applyNat (modmult_MCP_gate bits N a ainv) (encodeDataZeroAnc bits anc x)
       = encodeDataZeroAnc bits anc ((a*x) % N)`, hypotheses `1 ≤ bits`, `0 < N`, `N ≤ 2^bits`,
    `2N ≤ 2^bits`, `ainv ≤ N`, **`x < N`**, `(a·ainv) % N = 1`.  ★ THE `< N` GUARD IS ALREADY IN THE
    STATEMENT — the invariant is not missing mathematics, it is a hypothesis that must be THREADED.
  * `mcpEnc_off bits anc x q (hq : bits ≤ q) (h0 : 0 < anc)` (`Audit/Vanilla/Proof.lean:7786`) —
    the encoding is `false` at every wire at or above `bits`.  ⇒ once a cell's OUTPUT is known to be
    `encodeDataZeroAnc`, "the work band is `|0⟩`" is one rewrite.  `mcpEnc_at` is its data-band twin
    (`= Nat.testBit x (bits-1-q)`, i.e. the corpus's `rev`).
  * `modMulMCP_channel` (`Proof.lean:7697`) — the CHANNEL, `c_eval Cm (pureOf dim f)
    = pureOf dim (applyNat (modmult_MCP_gate …) f)` … **at offset `0`, uncontrolled, and only on a
    `pureOf`**.
  * `modMulMCP_correct` (`Proof.lean:7943`) — the gadget ROW, already a `specTriple` over the binder
    `∀ u < N`.  So the per-branch statement WITH its `< N` guard is a theorem; it is the plumbing
    around it that is missing.

## §13c  THE FOUR GAPS, IN DEPENDENCY ORDER

**(G2-1) `Com.control?` HAS NO SEMANTICS.**  This is the load-bearing one and it is a REPO-WIDE
open obligation, already named twice: `Core/ControlCompile.lean:246-249` ("no theorem anywhere says
the term `Com.control? c C` MEANS the controlled channel of `C`.  Do not cite this compile as
adequate"), and `QParamSpec/FormalRV.Examples.Shor.R.lean:828` lists it as open item 3.  `GateLangLower.lean:162-177`
records that the two files this used to cite (`FormalRV/QParam/CtrlRewire.lean`,
`FormalRV.QParam.ExD.ctrl_rewire_regression`) HAVE NEVER EXISTED.
★ The LEAF half is done: `SQIRPort.control_compile_adequate` (`QPE/ControlCompileAdequacy.lean:73`)
gives `uc_eval (control q u) = pad_u q proj0 + pad_u q proj1 * uc_eval u` under `q < dim`,
`q ∉ u.support`, `UCom.WellTyped dim u`.  The missing step is the `useq` LIFT — that
`(P₀+P₁A)(P₀+P₁B) = P₀+P₁(AB)` when the control wire is outside both footprints, which needs
`P₀P₁ = 0`, `Pᵢ² = Pᵢ` and that `A`, `B` commute with `Pᵢ`.  `Com.control?_useq` /
`Com.control?_useq_inv` (`ControlCompile.lean:305`, `:313`) already give the SYNTACTIC half, and
`Com.leafWires` (`:254`) is the footprint the hypothesis should be phrased on.
⇒ **Until (G2-1) lands, NOTHING can be said about a single loop cell's channel**, and Goal 2 is
unreachable regardless of the arithmetic.

**(G2-2) THE OUTER `@ shift(m)` HAS NO `c_eval` TRANSPORT.**  `embed_c_eval_pureOf`
(`Semantics/Gate/CircTwoRailBridge.lean:644`) is exactly the right shape but demands
`straightLine b`, and `modMulMCP`'s elaboration is NOT straight-line — `straightLine` rejects
`.embed` through its `| _ => false` catch-all (`CircBaseComGateFragment.lean:178`), and the block
contains its own `@ shift(bits)`.
⚠ THIS is where the prior agent's "no `toBaseCom`-at-nonzero-offset transport" was a REAL gap — for
the CHANNEL.  It was never a gap for freshness (§12).  Cheapest repair: generalise
`straightLine_c_eval_pureOf` (`CircTwoRailBridge.lean:88`) from `straightLine` to a fragment CLOSED
UNDER `.embed`, exactly as §12c did for `KF` via `kf_embed` — the `Gate` side already commutes
(`toGate?_embed`, `Proof.lean:7623`, applies `gateShift` at its own `.embed` arm), so this is
plumbing, not mathematics.

**(G2-3) `pureOf`-STRENGTH DOES NOT REACH THE `nparH` SUPERPOSITION.**  After `nparH(m,0)` the state
is not a `pureOf`; every `_channel` lemma above is basis-state strength.  The vehicle exists —
`comUnitary` + `c_eval_of_comUnitary` + `zeroAt_conj` (`GroverAncilla` §1) — but the ready-made rule
`zeroAt_of_basisAct_id` (`FormalRV.Examples.Grover.Ancilla.lean:130`) requires `BasisAct dim (uc_eval u) φ id`, i.e. the
unitary must FIX every basis label.  The modmult PERMUTES labels, so a new lemma is needed:
`ZeroAt` is preserved by a basis PERMUTATION `π` provided `π f q = false` for every `f` in the
support of `ρ`.  ⚠ And "every `f` in the support" is not implied by `ZeroAt q ρ` — which is the
formal content of §13a.  ⇒ the invariant must be a PROJECTOR strictly stronger than `ZeroAt`:
"work band `|0⟩` **and** data band `< N`".  The band-projector calculus for the first conjunct exists
(`padBand_support`, used by §4's `band_support_of_zeroAt`); the `< N` conjunct is a projector onto a
SUBSET of a band's basis states and has no existing constructor.

**(G2-4) THE LOOP INDUCTION, once (G2-1)–(G2-3) exist.**  Induction on the `unrollAsc` bound with
`unrollAsc_succ` (TAIL peel).  Invariant, per branch `j` of the control register: *the data band
holds `a^(j mod 2^k) mod N`, which is `< N`, and the work band is `|0⟩`.*  Base: `R = rev(bits,1)`
gives `x = 1`, and `1 < N` follows from the block's own `requires` (`0 < a`, `a < N`,
`a % N ≠ 1` ⇒ `2 ≤ a < N`).  Step: cell `k` is either
the identity (control bit 0) or `x ↦ (a^(2^(m-1-k))·x) % N` (control bit 1) by
`modmult_MCP_gate_apply_encode`, and `Nat.mod_lt` re-establishes `< N` in both cases.
★ `ez_unrollAsc_release` (`FormalRV.Examples.Grover.Ancilla.lean:258`) is NOT the rule for this: it is the
one-establishes/others-preserve shape, and here EVERY cell must maintain the same invariant.  The
right rule is a plain `unrollAsc` induction carrying a state predicate — which the tree does not
have as a meta-rule yet, and which would be reusable (`Grover`'s iterate row wants it too).

## §13d  ONE-LINE VERDICT

Goal 2 is **not** blocked on Shor's mathematics — that is `modmult_MCP_gate_apply_encode` and it is
proved, `< N` guard included.  It is blocked on **(G2-1)**, a named repo-wide semantic hole in the
control compiler, and then on two pieces of channel plumbing.  Anyone picking it up should start at
`Core/ControlCompile.lean` §4 and `QPE/ControlCompileAdequacy.lean` §1, not at `Audit/Vanilla/`. -/

#print axioms shProgC_eq
#print axioms sh_obligation
#print axioms foldl_setAt_false_off
#print axioms band_support_of_zeroAt
#print axioms shEnsW_support
#print axioms shAssW_basis
#print axioms shor_row_given_all_bands
#print axioms kz_nparH_call
#print axioms kz_swapW_call
#print axioms kz_qftInv_call
#print axioms kz_measurePhase_call
#print axioms ez_measurePhase_call
#print axioms kz_shProgC
#print axioms cz_shProgC
#print axioms shor_row_reduced
#print axioms sh_lowers_at_the_smallest_legal_setting
#print axioms sh_pre_is_satisfiable
#print axioms sh_antecedent_is_met_at_r_eq_2
#print axioms wellTyped_foldl_seq
#print axioms wellTyped_foldr_seq
#print axioms freshC_foldl_useq
#print axioms freshC_foldr_useq
#print axioms kf_of_straightLine
#print axioms kf_ctrl_embed
#print axioms mcp_split
#print axioms kf_modMulMCP_call
#print axioms mcp_call_lits
#print axioms kf_modMulMCP_gen
#print axioms shorLoopClean
#print axioms shor_row_one_goal
#print axioms sh_loopClean_at_the_smallest_legal_setting
#print axioms sh_loop_lowers_at_the_smallest_legal_setting
#print axioms sh_rowC_at_the_smallest_legal_setting

end FormalRV.QParamSpec.CorpusShorRow
