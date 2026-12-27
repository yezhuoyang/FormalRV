import FormalRV.Audit.Textbook.Semantic.Composition.Proof.GateArrow

/-!
# The rows on the phase register: `nparH`, `measurePhase` and `qftInv`

The Σ row `shNparH_correct` at this file's block; the measure-and-release row `measurePhase_correct`,
with its parse pins and lowering, through `Examples.Grover.Readout.ez_recordBandAt`; and the
inverse-QFT row: the parsed body `qftInvBody`, its lowering `qftInv_lower` to the ladder of
`QParamSpec/Basis/Readout/IQFTLadder`, and `shQftInv_correct`.
-/

open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §N `nparH` — the Σ row, at this file's block

`Shor.prog` and `primer.prog` both declare `nparH`, and they are different parses — this one
binds `v`, the primer's binds `x` — over different `DefEnv`s.  `CorpusPrimer.nparH_correct`
therefore says nothing about this block, and this section proves it separately.

The driver is parametric in the binder name and lives in `BasisRail` §14d so this row is an
instantiation and not a second copy of the proof. -/

theorem shNparH_binders : shNparHReq.binders = [] := rfl

theorem shNparH_assumes : shNparHReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

theorem shNparH_ensures : shNparHReq.ensures
    = some { ket := (Ket.sum "v" ((SExpr.lit 2).pow (SExpr.var "n"))
        (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          (.w (.ketE (.var "v")
            (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))))))) } := rfl

/-- **`nparH`'s body is `Ex1.hLayer`** here too — the same term the primer's is. -/
theorem shNparH_body :
    (shGadgets.find? (fun d => d.name == "nparH")).map GadgetDef.body
      = some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

theorem shNparH_lower (dim base n f : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (f + 2) [("base", base), ("n", n)]
          (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
        [("base", base), ("n", n)] 0
      = some (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  FormalRV.QParam.Ex1.hLayer_lowers shGadgets [] f dim [("base", base), ("n", n)]
    "base" "n" "i" (by decide) base n rfl rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **`Shor`'s `nparH` meets its spec.**  Rail §14d's driver, at this block. -/
theorem shNparH_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim base n : Nat)
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "v" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "v" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "v" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple shNparHReq de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  BasisRail.specTriple_of_hband shNparHReq de F c dim "v" (.var "base") (.var "n") base n
    shNparH_binders shNparH_assumes shNparH_ensures hfit hB hH hbnd hS

/-- **The anti-vacuity witness**, at `base = 0`, `n = 1`, `dim = 1`. -/
theorem shNparH_row_is_satisfiable (de : DefEnv) (F : Nat) :
    specTriple shNparHReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) := by
  refine shNparH_correct de F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine evalF_add_nat _ _ _ _ _ 0 1 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 1 (evalF_lit_any _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar]
  · intro z
    set cc : Ctx :=
      ({ vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } : Ctx).withVar "v" z with hcc
    have hp : SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ 1 : Nat) : ℂ) := by
      refine valN_pow _ _ _ _ _ 2 1 (evalF_lit_any _ _ _ _) ?_
      refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    rw [show SExpr.evalF de F cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          = SExpr.evalF de F cc (SExpr.lit 1)
            / SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
        from by conv_lhs => rw [SExpr.evalF]]
    rw [evalF_lit_any,
        show SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
            = ((Real.sqrt (SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n"))).re : ℝ) : ℂ)
          from by conv_lhs => rw [SExpr.evalF],
        hp]
    norm_num

/-! ## §17 `measurePhase` — the phase register is measured and released

The gadget is `for 0 ≤ i < n: measure base+i ↦ c[cb+i]; when c[cb+i]: X(base+i)` — a measure-and-
fix-up band.  Its `ensures` is the bare writer `|0⟩_q[base, base+n)`, so
`Assertion.asWriter ensures = some _` and the row takes `specTriple`'s band-stabilisation arm, not
the `dim`-wire density equality.  (`#eval`'d, not read off the gadget body: a block that measures
can still be reachable — what decides it is the shape of the `ensures`.)

The route, all borrowed:
  * `FormalRV.Examples.Grover.Readout.ez_recordBandAt` releases wire `base + i` from a clean slot `cb + i`;
  * the input is clean at every `cb + i` because the `assumes` band is `q[base, base+n)` and
    `Ex1.bandAssign` is `false` off its own band;
  * `Meaning.satisfiesWriter_ketConst_of_support` turns the per-wire facts into the writer;
  * `Meaning.outer_conjTranspose` discharges Hermiticity of the input.
-/

section MeasurePhase

open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.Examples.Grover.Readout (ez_recordBandAt)
open Matrix

/-! ### §17a The parse pins -/

/-- the parsed body of `measurePhase`, verbatim — pinned by `mp_is_the_parse`. -/
def mpLoop : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n")
    (Circ.mzInto ((GExpr.var "base").add (.var "i")) ((GExpr.var "cb").add (.var "i")))

/-- **The body pin — `mpLoop` is what the file parses to**, not a hand-built lookalike.
    This is the guard that makes every theorem below about `Shor.prog`; a `.prog` edit that
    changed the loop would break here rather than silently proving the old circuit. -/
theorem mp_is_the_parse :
    (GadgetEnv.find shGadgets "measurePhase").map (·.body) = some mpLoop := rfl

theorem mp_params :
    (GadgetEnv.find shGadgets "measurePhase").map (·.params)
      = some ["n", "base", "rec", "cb"] := rfl

theorem mp_binders : shMeasurePhaseReq.binders
    = [("x", some ((SExpr.lit 2).pow (SExpr.var "n")))] := rfl

theorem mp_assumes : shMeasurePhaseReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

theorem mp_ensures : shMeasurePhaseReq.ensures
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

/-- **The obligation, unfolded — and this `rfl` is the shape of the row.**

`show` cannot do this inline: the goal is `underBinders … [] c (fun c => match …)` and the
unifier will not simultaneously reduce the `underBinders` arm, unfold the `qparmspec_def`
constant and iota-reduce the two nested matches — measured, it fails with "not definitionally
equal" even when every subterm is written out in full.  Stating it as a top-level `rfl` hands the
work to the kernel, which does it without complaint, and leaves a readable statement of exactly
what `measurePhase`'s row demands. -/
theorem mp_obligation (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    specTriple shMeasurePhaseReq de F c dim C
      = ∀ j : Nat, j < toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) →
          satisfiesWriter de F (c.withVar "x" ((j : Nat) : ℂ)) dim
            (Writer.ketConst false
              (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))))
            (c_eval C
              (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x")
                    (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))))
                * (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x")
                    (.range .q (.var "base")
                      ((SExpr.var "base").add (SExpr.var "n"))))))ᴴ)) := rfl

/-! ### §17b The row -/

/-- **`Shor`'s `measurePhase` meets its spec** — every measured wire of the phase
register returns to `|0⟩`, at every input value `x` the `assumes` can carry. -/
theorem measurePhase_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim n base rec cb g : Nat)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "x" (j : ℂ)) (SExpr.var "x")) = j)
    -- The `requires` conjuncts, verbatim.  `hbr` is `base + n ≤ rec`, `hrc` is `rec + n ≤ cb`
    -- (the 32aff9d7 repair) and `hcd` is `cb + n ≤ dim`.  `hrc` is load-bearing and is the
    -- Only source of the band separation: `ez_recordBandAt`'s `hband` needs
    -- `base + a ≠ cb + b` for all `a, b < n`, i.e. `base + n ≤ cb`, and that is exactly
    -- `hbr` followed by `hrc`.  A proof that did not spend `hrc` would be proving a
    -- Different block — the one whose spec was false before the repair.
    (hbr : base + n ≤ rec) (hrc : rec + n ≤ cb) (hcd : cb + n ≤ dim)
    (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (g + 5)
              [("n", n), ("base", base), ("rec", rec), ("cb", cb)] mpLoop).toBaseCom
            [] dim [("n", n), ("base", base), ("rec", rec), ("cb", cb)] 0 = some C) :
    specTriple shMeasurePhaseReq de F c dim C := by
  rw [mp_obligation]
  intro j _hj
  set cx : Ctx := c.withVar "x" ((j : Nat) : ℂ) with hcx
  set BND : Band := .range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")) with hBND
  set gA : Nat → Bool := FormalRV.QParam.Ex1.bandAssign base n j with hgA
  have hwires : Band.wires de F cx BND = strideWires base 1 n := by
    rw [hBND, wires_range_q de F cx _ _ base (base + n) (hB _) (hH _)]
    congr 1
    omega
  -- `hX` is stated at `c.withVar …`; `set` cannot fold it under its own binder, so refold once.
  have hXc : toN (SExpr.evalF de F cx (SExpr.var "x")) = j := by rw [hcx]; exact hX j
  -- the parsed `assumes` is the basis state `bandAssign base n j`
  have hvec : Ket.toVec de F cx dim (.w (.ketE (.var "x") BND)) = f_to_vec dim gA := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, hwires, hgA, hXc]
    exact writeBits_range_base base n j
  -- every record slot `cb + i` is clean on the input: it lies off the `assumes` band.
  have hzin : ∀ i : Nat, i < n →
      ZeroAt dim (cb + i) (f_to_vec dim gA * (f_to_vec dim gA)ᴴ) := by
    intro i hi
    have hg : gA (cb + i) = false := by
      rw [hgA]
      simp only [FormalRV.QParam.Ex1.bandAssign]
      rw [ite_eq_right (by omega : ¬(base ≤ cb + i ∧ cb + i < base + n))]
    have hv : BaseUCom.proj (cb + i) dim false * f_to_vec dim gA = f_to_vec dim gA := by
      rw [proj_false_on_f_to_vec dim (cb + i) (by omega) _, hg]
      simp
    show BaseUCom.proj (cb + i) dim false * _ = _
    rw [← Matrix.mul_assoc, hv]
  rw [hvec]
  refine satisfiesWriter_ketConst_of_support de F cx dim BND false C _
    (outer_conjTranspose _) (fun q hq => ?_)
  rw [hwires] at hq
  simp only [strideWires, List.mem_map, List.mem_range] at hq
  obtain ⟨i, hi, hqi⟩ := hq
  have hq0 : q = 0 + (base + i) := by omega
  subst hq0
  exact ez_recordBandAt (genv := shGadgets) (dim := dim) []
    [("n", n), ("base", base), ("rec", rec), ("cb", cb)]
    [("n", n), ("base", base), ("rec", rec), ("cb", cb)] g 0
    (.var "n") ((GExpr.var "base").add (.var "i")) ((GExpr.var "cb").add (.var "i")) base cb
    (fun x => by simp [nexpr_eval])
    (fun x => by simp [nexpr_eval])
    (fun a b ha _hb => by
      have : a < n := by simpa [nexpr_eval] using! ha
      omega)
    i (by simpa [nexpr_eval] using! hi) C hC _ (hzin i hi)

/-! ### §17c The lowering, supplied -/

/-- the lowering at `n = 2, base = 1, rec = 3, cb = 5, dim = 8` — computed by `rfl`, not assumed.
    Note the asymmetry, which is `toBaseCom`'s: the qubit index carries `off` (here `0`), the
    record index does not.  That is why `base` had to live in the `GExpr` and not in `off`. -/
theorem mp_lower_2 :
    (elabAt shGadgets [] (0 + 5) [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] mpLoop).toBaseCom
        [] 8 [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] 0
      = some
        (Com.useq
          (Com.useq Com.cskip
            (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 5)) Com.cskip)
                      (Com.meas 5 (Com.embedU (BaseUCom.X 1)) Com.cskip)))
          (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X 6)) Com.cskip)
                    (Com.meas 6 (Com.embedU (BaseUCom.X 2)) Com.cskip))) := rfl

/-- **The anti-vacuity witness**, at `n = 2, base = 1, rec = 3, cb = 5, dim = 8` — and the
lowering is supplied by `mp_lower_2`, not assumed, so this is a claim about the circuit the file
really parses to.

**Why each coordinate is non-degenerate**, since a witness at a degenerate point proves nothing:
  * `n = 2`, not `1`.  At `n = 1` both preserver premises of `ez_unrollAsc_release`
    (`∀ j, i < j < m` and `∀ j < i`) are vacuously true, so a single-trip witness never exercises
    a preserver cell at all.  At `n = 2` trip 0 must survive trip 1 and trip 1 must not disturb
    trip 0's slot — both quantifiers have an inhabitant.
  * `base = 1`, not `0`.  The base is the whole reason `ez_recordBandAt` exists; at `base = 0` the
    based form collapses to the old `ez_recordBand` and the generalisation is untested.
  * `rec = 3` and `cb = 5` make both separations tight — `base + n = 3 = rec` and
    `rec + n = 5 = cb` — so neither conjunct has slack to hide behind.
  * `dim = 8 > cb + n = 7`, so the projector is not at the last wire. -/
theorem measurePhase_row_is_satisfiable (de : DefEnv) (F : Nat) :
    ∃ C : BaseCom 8,
      (elabAt shGadgets [] (0 + 5) [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] mpLoop).toBaseCom
          [] 8 [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] 0 = some C
      ∧ specTriple shMeasurePhaseReq de F
          { vars := [("base", ((1 : Nat) : ℂ)), ("n", ((2 : Nat) : ℂ))] } 8 C := by
  refine ⟨_, mp_lower_2,
    measurePhase_correct de F _ 8 2 1 3 5 0 ?_ ?_ ?_ (by omega) (by omega) (by omega) _
      mp_lower_2⟩
  · intro z
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine evalF_add_nat _ _ _ _ _ 1 2 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro j
    refine valN_toN ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]

#print axioms measurePhase_correct
#print axioms measurePhase_row_is_satisfiable

end MeasurePhase

/-! # §Q  `qftInv` — the corpus circuit meets its own `ensures`, directly.

The ladder calculus (`ascCom`, `stageCom`, `qftInvCom`, their matrices and `qftInvMat_acts_over`) is
in `QParamSpec/Basis/Readout/IQFTLadder`, namespace `FormalRV.QParamSpec.QftInv`. This section binds
it to `Shor.prog`: the parsed body `qftInvBody`, its lowering `qftInv_lower` (§Q.1) and the row
`shQftInv_correct` (§Q.9). The relabel congruence to `ExH.iqftLadder` is never used.

These `open`s are placed here so the sections above are unaffected. -/

open Matrix FormalRV.Arithmetic

namespace QftInv

open FormalRV.QParamSpec.QftInv

/-! ## §Q.1 The parsed body and its lowering -/

/-- The parsed body, written out — `#eval`'d off `shGadgets`, not guessed. -/
def qftInvBody : Circ :=
  Circ.seq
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
        (MapExpr.gen (.var "#i"))))

theorem shQftInv_body :
    (shGadgets.find? (fun d => d.name == "qftInv")).map GadgetDef.body = some qftInvBody := rfl

theorem shQftInv_params :
    (shGadgets.find? (fun d => d.name == "qftInv")).map GadgetDef.params = some ["n", "base"] := rfl

theorem stage_lower (dim base n k F : Nat) (venv : VarEnv) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (F + 6) (("i", k) :: [("n", n), ("base", base)])
          (Circ.seq
            (Circ.forRange "s" (.lit 0) (.var "i")
              (Circ.ctrl (.add (.var "base") (.var "s"))
                (Circ.Rz (.add (.var "base") (.var "i")) (.sub (.var "i") (.var "s")))))
            (Circ.H (.add (.var "base") (.var "i")))))
        venv 0
      = some (stageCom dim base k) := by
  show Circ.toBaseCom [] dim
      (Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun j => Circ.ctrl (.lit (base + (0 + j)))
            (Circ.Rz (.lit (base + k)) (.lit (k - (0 + j))))) k)
        (Circ.H (.lit (base + k)))) venv 0 = _
  simp only [Nat.zero_add]
  show (match Circ.toBaseCom [] dim _ venv 0, Circ.toBaseCom [] dim _ venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [rung_lower dim base k venv k]
  show (match (some (Com.embedU (BaseUCom.H (0 + (base + k)))) : Option (BaseCom dim)) with
        | some y => some (Com.useq (ascCom (rungCell dim base k) k) y) | _ => none) = _
  simp only [Nat.zero_add, stageCom]

theorem swapcell_lower (dim base n k F : Nat) (venv : VarEnv) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (F + 6) (("i", k) :: [("n", n), ("base", base)])
          (Circ.call "swapW"
            [.add (.var "base") (.var "i"),
             .sub (.sub (.add (.var "base") (.var "n")) (.lit 1)) (.var "i")]
            (MapExpr.gen (.var "#i"))))
        venv 0
      = some (swp dim (base + k) (base + n - 1 - k)) := by
  show some (Com.useq (Com.embedU (BaseUCom.CNOT (0 + (base + k)) (0 + (base + n - 1 - k))))
             (Com.useq (Com.embedU (BaseUCom.CNOT (0 + (base + n - 1 - k)) (0 + (base + k))))
               (Com.embedU (BaseUCom.CNOT (0 + (base + k)) (0 + (base + n - 1 - k)))))) = _
  simp only [Nat.zero_add, swp]

theorem qftInv_lower (dim base n F : Nat) (venv : VarEnv) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (F + 8) [("n", n), ("base", base)] qftInvBody)
        venv 0
      = some (qftInvCom dim base n) := by
  show (match Circ.toBaseCom [] dim
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt shGadgets [] (F + 6)
                (("i", 0 + k) :: [("n", n), ("base", base)])
                (Circ.seq
                  (Circ.forRange "s" (.lit 0) (.var "i")
                    (Circ.ctrl (.add (.var "base") (.var "s"))
                      (Circ.Rz (.add (.var "base") (.var "i")) (.sub (.var "i") (.var "s")))))
                  (Circ.H (.add (.var "base") (.var "i"))))) n) venv 0,
          Circ.toBaseCom [] dim
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt shGadgets [] (F + 6)
                (("i", 0 + k) :: [("n", n), ("base", base)])
                (Circ.call "swapW"
                  [.add (.var "base") (.var "i"),
                   .sub (.sub (.add (.var "base") (.var "n")) (.lit 1)) (.var "i")]
                  (MapExpr.gen (.var "#i")))) (n / 2)) venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [toBaseCom_unrollAsc [] dim venv 0 _ (stageCom dim base)
        (fun k => by simpa using! stage_lower dim base n (0 + k) F venv) n,
      toBaseCom_unrollAsc [] dim venv 0 _ (fun k => swp dim (base + k) (base + n - 1 - k))
        (fun k => by simpa using! swapcell_lower dim base n (0 + k) F venv) (n / 2)]
  rfl

/-! ## §Q.9 The parse, and the row -/

theorem shQftInv_binders :
    shQftInvReq.binders = [("x", some ((SExpr.lit 2).pow (SExpr.var "n")))] := rfl

/-- the band both assertions name. -/
def qBand : Band := .range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))

/-- the parsed `ensures` coefficient `ω(-(x·y), 2ⁿ) / √(2ⁿ)`. -/
def qCoeff : SExpr :=
  (SExpr.omega (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
      ((SExpr.lit 2).pow (SExpr.var "n"))).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt

theorem shQftInv_assumes : shQftInvReq.assumes
    = some { ket := .w (.ketE (.app "rev" [.var "n", .var "x"]) qBand) } := rfl

theorem shQftInv_ensures : shQftInvReq.ensures
    = some { ket := Ket.sum "y" ((SExpr.lit 2).pow (SExpr.var "n"))
                      (.smul qCoeff
                        (.w (.ketE (.app "rev" [.var "n", .var "y"]) qBand))) } := rfl

/-- the parsed coefficient is `2^{-n/2}·e^{-2πi·y·x/2ⁿ}` — the `ω` arm read off the interpreter,
    not assumed. -/
theorem qftInv_coeff (F : Nat) (c : Ctx) (n j k : Nat)
    (hpow : SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ n : Nat) : ℂ))
    (hx : SExpr.evalF shDefs F c (SExpr.var "x") = (j : ℂ))
    (hy : SExpr.evalF shDefs F c (SExpr.var "y") = (k : ℂ)) :
    SExpr.evalF shDefs F c qCoeff = (Real.sqrt 2 / 2 : ℂ) ^ n * ph (k * j) n := by
  have hcast : ((2 ^ n : Nat) : ℂ) = (2 : ℂ) ^ n := by push_cast; ring
  have hre : (((2 ^ n : Nat) : ℂ)).re = (2 : ℝ) ^ n := by
    rw [Complex.natCast_re]
    push_cast
    ring
  have hne : ((2 ^ n : Nat) : ℂ) ≠ 0 := by
    rw [hcast]; exact pow_ne_zero _ two_ne_zero
  have hneg : SExpr.evalF shDefs F c (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
      = -((j : ℂ) * (k : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    congr 1
    conv_lhs => rw [SExpr.evalF]
    rw [hx, hy]
  have hom : SExpr.evalF shDefs F c
        (SExpr.omega (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
          ((SExpr.lit 2).pow (SExpr.var "n")))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((j : ℂ) * (k : ℂ)))
          / ((2 ^ n : Nat) : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    simp only [hneg, hpow]
    rw [ite_eq_right hne]
  have hsq : SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
      = ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hpow, hre]
  have hdiv : SExpr.evalF shDefs F c qCoeff
      = SExpr.evalF shDefs F c
          (SExpr.omega (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
            ((SExpr.lit 2).pow (SExpr.var "n")))
        / SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n")).sqrt := by
    conv_lhs => rw [qCoeff, SExpr.evalF]
  rw [hdiv, hom, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow, ph]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (-((j : ℂ) * (k : ℂ))) / ((2 ^ n : Nat) : ℂ)
        = -(2 * (Real.pi : ℂ) * Complex.I) * ((k * j : Nat) : ℂ) / ((2 : ℂ) ^ n) from by
      push_cast
      ring]
  ring

theorem shQftInv_correct (F : Nat) (c : Ctx) (dim base n : Nat)
    (hbn : base + n ≤ dim)
    (hbnd : toN (SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hB : ∀ z : ℂ, SExpr.evalF shDefs F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF shDefs F (c.withVar "x" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hB2 : ∀ z w : ℂ, SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w)
            (SExpr.var "base") = (base : ℂ))
    (hH2 : ∀ z w : ℂ, SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd2 : ∀ z : ℂ, toN (SExpr.evalF shDefs F (c.withVar "x" z)
            ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hpow2 : ∀ z w : ℂ, SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w)
            ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ n : Nat) : ℂ))
    (hrevPre : ∀ j : Nat, toN (SExpr.evalF shDefs F (c.withVar "x" (j : ℂ))
            (SExpr.app "rev" [.var "n", .var "x"])) = revN n j)
    (hrevPost : ∀ j k : Nat, toN (SExpr.evalF shDefs F
            ((c.withVar "x" (j : ℂ)).withVar "y" (k : ℂ))
            (SExpr.app "rev" [.var "n", .var "y"])) = revN n k) :
    specTriple shQftInvReq shDefs F c dim (qftInvCom dim base n) := by
  have hxv : ∀ (z w : ℂ),
      SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w) (SExpr.var "x") = z := by
    intro z w
    simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
  have hyv : ∀ (z w : ℂ),
      SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w) (SExpr.var "y") = w := by
    intro z w
    simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
  refine specTriple_of_conjugation shQftInvReq shDefs F c dim _ (qftInvMat dim base n)
    (c_eval_qftInvCom dim base n) _ _ shQftInv_assumes shQftInv_ensures rfl ?_
  rw [shQftInv_binders]
  intro j hj
  rw [hbnd] at hj
  -- the `assumes` state
  have hpre : Ket.toVec shDefs F (c.withVar "x" (j : ℂ)) dim
        (.w (.ketE (.app "rev" [.var "n", .var "x"]) qBand))
      = bket dim base n (revN n j) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl, bket]
    congr 1
    simp only [basisOf, qBand,
      wires_range2 shDefs F _ (SExpr.var "base") ((SExpr.var "base").add (SExpr.var "n"))
        base n (hB _) (hH _), hrevPre j]
    exact writeBits_range_base base n (revN n j)
  -- the `ensures` state
  have hbr : ∀ k : Nat,
      Ket.toVec shDefs F ((c.withVar "x" (j : ℂ)).withVar "y" ((k : Nat) : ℂ)) dim
          (.smul qCoeff (.w (.ketE (.app "rev" [.var "n", .var "y"]) qBand)))
        = ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (k * j) n) • bket dim base n (revN n k) := by
    intro k
    rw [toVec_smul, qftInv_coeff F _ n j k (hpow2 _ _) (hxv _ _) (hyv _ _),
        toVec_of_isBasis _ _ _ _ _ rfl, bket]
    congr 2
    simp only [basisOf, qBand,
      wires_range2 shDefs F _ (SExpr.var "base") ((SExpr.var "base").add (SExpr.var "n"))
        base n (hB2 _ _) (hH2 _ _), hrevPost j k]
    exact writeBits_range_base base n (revN n k)
  have hpost : Ket.toVec shDefs F (c.withVar "x" (j : ℂ)) dim
        (Ket.sum "y" ((SExpr.lit 2).pow (SExpr.var "n"))
          (.smul qCoeff (.w (.ketE (.app "rev" [.var "n", .var "y"]) qBand))))
      = ∑ y ∈ Finset.range (2 ^ n),
          ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (y * j) n) • bket dim base n (revN n y) := by
    rw [toVec_sum, hbnd2]
    simp [hbr, finset_range_sum_eq_list, map_flatMap_singleton]
  show qftInvMat dim base n * Ket.toVec shDefs F (c.withVar "x" (j : ℂ)) dim _ = _
  rw [hpre, hpost, qftInvMat_acts dim base n hbn j hj]

/-- **The anti-vacuity witness.**  Every hypothesis of `shQftInv_correct` is an evaluation
    fact about the parse, and an unsatisfiable one would make the row prove nothing while going
    green.  They are inhabited: at `n = 2`, `base = 0`, `dim = 2` — a width that really runs the
    ladder and the reversing swap layer (`n / 2 = 1`, so the swap is not a zero-trip loop). -/
theorem shQftInv_row_is_satisfiable (F : Nat) :
    specTriple shQftInvReq shDefs (F + 4)
      { vars := [("n", ((2 : Nat) : ℂ)), ("base", ((0 : Nat) : ℂ))] } 2
      (qftInvCom 2 0 2) := by
  refine shQftInv_correct (F + 4) _ 2 0 2 (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.lookupVar]
  · intro z
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine evalF_add_nat _ _ _ _ _ 0 2 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro z w
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z w
    refine evalF_add_nat _ _ _ _ _ 0 2 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro z
    refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z w
    refine valN_pow _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro j
    refine valN_toN ?_
    exact sh_rev_value F _ (SExpr.var "n") (SExpr.var "x") 2 j
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro j k
    refine valN_toN ?_
    exact sh_rev_value F _ (SExpr.var "n") (SExpr.var "y") 2 k
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])

/-- Anti-vacuity, second half: the circuit the row is about is the one the `.prog` lowers to,
    and it is not `cskip` — at `n = 2` it carries a rung, two Hadamards and a swap. -/
theorem qftInvCom_is_not_skip : qftInvCom 2 0 2 ≠ Com.cskip := by
  intro h
  exact absurd h (by simp [qftInvCom, ascCom, stageCom, swp])

end QftInv

end FormalRV.QParamSpec.CorpusShor
