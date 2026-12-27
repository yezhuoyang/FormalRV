import FormalRV.Examples.Grover.Proof.MczRows

/-!
# Grover corpus rows: the oracle `grvMark`

This part proves the `groverOracle` row: `mcz` conjugated by an X-mask, whose `ensures` moves the
marked word to `s`, `grvMark(s, α)(x) = α(x) - 2·δ(x,s)·α(s)`. `maskCell`, `maskCom` and `maskFold`
are the mask and its pointwise action, with `maskFold_involutive`; `groverOracle_correct_of_kernel`
proves the row once at a symbolic `n`, and `groverOracle_correct` and `groverOracle_correct_n2`
instantiate it at both arms of `mcz`. `groverOracle_row_holds_at_a_real_loop_cell` and the `n = 2`
witness rows are the anti-vacuity checks.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.Examples.Grover

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Arithmetic

/-!
# THE `groverOracle` ROW OF `Grover.prog`, BOTH ARMS

```
gadget groverOracle[q: anc + n - 2](n, s, anc):
  for 0 ≤ i < n:
    if (s >> i) % 2 = 0:
      X(i)
  mcz(n, anc) @ id()
  for 0 ≤ i < n:
    if (s >> i) % 2 = 0:
      X(i)
```

`groverOracle` is `mcz` CONJUGATED BY AN X-MASK, and its `ensures` is `mcz`'s with the marked word
moved from `2ⁿ-1` to `s`: `grvMark(s, α)(x) = α(x) − 2·δ(x,s)·α(s)`.  Its `assumes` writer is
`mcz`'s VERBATIM (`mczW` / `mczKet` are reused unchanged), so everything new here is the mask.

**THE ROW IS PROVED ONCE, AT A SYMBOLIC `n`.**  `groverOracle_correct_of_kernel` takes the
sandwiched kernel as a PARAMETER — a `BaseCom`, its conjugating matrix, and one hypothesis saying
the matrix is the sign "every one of the `n` input wires is set" — and both arms of `mcz`'s own
compile-time `if n - 2 ≠ 0` are then instantiations of it (§O9).  Nothing about the mask, the Σ or
`grvMark` is proved twice.

**THE SIGN IS CARRIED ON BITS, NOT ON A NUMBER.**  `mczMat_on_input_band` (§M10b) is stated at
the literal word `writeBits (strideWires 0 1 n) x 0`; the MASKED state is not that term, and
manufacturing the masked NUMBER `x ⊕ ((2ⁿ-1) ⊕ s)` would drag `Nat.xor` bounds in for nothing.
`acFold_conj` (§O4) restates the AND-chain's top ancilla as the CONJUNCTION of the low wires — a
statement about `BasisFn`s — and `mczMat_sign_bits` takes the marker as a `Bool` PARAMETER with an
`↔` characterisation, so the oracle simply supplies `decide (x = s)`.

`oracleMat_act` (§O7) is `Grover.L1.BasisAct.conj_perm`'s content on the corpus rail's own
`ConjBy`/`PermAct` pair (`BasisAct.conj_perm` in `FormalRV/Examples/Grover/Iterate.lean` is stated over `Square dim`/`BasisAct`, a
different column that the rail does not import).  The mask cancels because `maskFold_involutive`,
which is proved POINTWISE — the cells commute, and a fold-level involution argument would have had
to say so.

**THE `.prog`'s `if (s >> i) % 2 = 0:` PARSES WITH THE BRANCHES SWAPPED.**  `Parser.lean:1029`
returns `(GPred.testBit s i, NEGATED)` and `Parser.lean:1222` turns the polarity bit into
`Circ.ite p b a`, so the parse is `ite (testBit s i) skip (X i)` — `skip` in the THEN arm.  Reading
the source text instead of the parse would have produced the mask with the polarity flipped, and
`maskCell_lower_G` REFUSES that (checked as a negative control).

Both `_lower` pins are at `off = 0`, like every other row in this lane: they compose
`mcz_lower_G`, which is itself stated only at `0`.  Generalising the offset is a `mcz`/`andChain`
change, not a `groverOracle` one.
-/

qparmspec_def grOracleReq from "FormalRV/Examples/Grover/Grover.prog" for "groverOracle"

theorem grOracleReq_present :
    (grOracleReq.assumes.isSome && grOracleReq.ensures.isSome) = true := rfl

/-! ## §O1 the pins — the `assumes` is `mcz`'s writer verbatim -/

theorem oracle_binders : grOracleReq.binders = [("α", none)] := rfl

theorem oracle_assumes : grOracleReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem oracle_ensures : grOracleReq.ensures
    = some { ket := mczKet (SExpr.appFun "grvMark"
        [SExpr.var "s", SExpr.var "α"] (SExpr.var "x")) } := rfl

/-! ## §O2 The X-mask cell -/

def xA (q : Nat) (f : BasisFn) : BasisFn := update f q (!f q)

noncomputable abbrev xCom (dim q : Nat) : BaseCom dim := Com.embedU (BaseUCom.X q)

/-- the mask CELL: an `X` exactly where `s`'s bit is ZERO.  `Com.cskip` sits in the `testBit`
    arm because that is where the PARSE puts it — see the header. -/
noncomputable def maskCell (dim s k : Nat) : BaseCom dim :=
  if Nat.testBit s k then Com.cskip else xCom dim k

noncomputable def maskCellMat (dim s k : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  if Nat.testBit s k then 1 else uc_eval (BaseUCom.X k : BaseUCom dim)

def maskAct (s k : Nat) (f : BasisFn) : BasisFn := if Nat.testBit s k then f else xA k f

noncomputable abbrev maskCom (dim s n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (maskCell dim s k)) Com.cskip

noncomputable def maskMat (dim s n : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  (List.range n).foldl (fun m k => maskCellMat dim s k * m) 1

def maskFold (s n : Nat) (f : BasisFn) : BasisFn :=
  (List.range n).foldl (fun g k => maskAct s k g) f

theorem maskCom_conj (dim s n : Nat) : ConjBy (maskCom dim s n) (maskMat dim s n) :=
  conjBy_foldl _ _
    (fun k => by
      unfold maskCell maskCellMat
      by_cases hb : Nat.testBit s k
      · rw [ite_eq_left hb, ite_eq_left hb]; exact conjBy_cskip
      · rw [ite_eq_right hb, ite_eq_right hb]; exact conjBy_embedU _)
    (List.range n) _ _ conjBy_cskip

/-- the `X` companion of §M3's `permAct_ccx`.  RAIL MATERIAL, like the rest of §M2–§M3. -/
theorem permAct_x {dim : Nat} (q : Nat) (hq : q < dim) :
    PermAct (uc_eval (BaseUCom.X q : BaseUCom dim)) (xA q) := by
  intro g
  have h := gate_x_acts_on_basis dim q hq g
  rw [Gate.toUCom_X] at h
  rw [h]
  rfl

theorem maskMat_perm (dim s n : Nat) (hn : n ≤ dim) :
    PermAct (maskMat dim s n) (maskFold s n) := by
  have h := permAct_foldl (dim := dim) (maskCellMat dim s) (maskAct s) (List.range n)
    (fun k hk => by
      have hk' := List.mem_range.mp hk
      unfold maskCellMat maskAct
      by_cases hb : Nat.testBit s k
      · rw [ite_eq_left hb]
        intro g
        rw [Matrix.one_mul]
        simp only [ite_eq_left hb]
      · rw [ite_eq_right hb]
        intro g
        rw [permAct_x k (by omega) g]
        simp only [ite_eq_right hb]) 1 id permAct_one
  intro g
  exact h g

/-! ## §O3 the mask, pointwise — and therefore self-inverse -/

theorem xA_at (q : Nat) (f : BasisFn) : xA q f q = !f q := by
  unfold xA; rw [update_eq]

theorem xA_off (q : Nat) (f : BasisFn) (w : Nat) (h : w ≠ q) : xA q f w = f w := by
  unfold xA; rw [update_neq _ _ _ _ h]

theorem maskFold_succ (s m : Nat) (g : BasisFn) :
    maskFold s (m+1) g = maskAct s m (maskFold s m g) := by
  unfold maskFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem maskAct_off (s k : Nat) (g : BasisFn) (w : Nat) (h : w ≠ k) :
    maskAct s k g w = g w := by
  unfold maskAct
  by_cases hb : Nat.testBit s k
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb, xA_off _ _ _ h]

theorem maskFold_off (s : Nat) (g : BasisFn) (w : Nat) :
    ∀ n, w ∉ List.range n → maskFold s n g w = g w := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ p ih =>
      intro hw
      have hw' : w ≠ p := by
        intro h; exact hw (List.mem_range.mpr (by omega))
      rw [maskFold_succ, maskAct_off _ _ _ _ hw']
      exact ih (fun hm => hw (List.mem_range.mpr (by have := List.mem_range.mp hm; omega)))

theorem maskFold_ge (s : Nat) (g : BasisFn) (n w : Nat) (hw : n ≤ w) :
    maskFold s n g w = g w :=
  maskFold_off s g w n (fun hm => absurd (List.mem_range.mp hm) (by omega))

/-- the X-mask, READ OFF: inside the band a wire is flipped exactly where `s` is ZERO. -/
theorem maskFold_at (s : Nat) (g : BasisFn) :
    ∀ n i, i < n → maskFold s n g i = xor (g i) (!Nat.testBit s i) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ p ih =>
      intro i hi
      rw [maskFold_succ]
      by_cases hip : i = p
      · subst hip
        unfold maskAct
        by_cases hb : Nat.testBit s i
        · rw [ite_eq_left hb, maskFold_ge s g i i (le_refl _), hb]
          cases g i <;> rfl
        · rw [ite_eq_right hb, xA_at, maskFold_ge s g i i (le_refl _)]
          simp only [Bool.not_eq_true] at hb
          rw [hb]
          cases g i <;> rfl
      · rw [maskAct_off _ _ _ _ hip]
        exact ih i (by omega)

/-- the hypothesis `conj_perm` consumes — proved POINTWISE, because the cells commute. -/
theorem maskFold_involutive (s n : Nat) (g : BasisFn) :
    maskFold s n (maskFold s n g) = g := by
  funext w
  by_cases hw : w < n
  · rw [maskFold_at s _ n w hw, maskFold_at s g n w hw, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
  · rw [maskFold_ge s _ n w (by omega), maskFold_ge s g n w (by omega)]

/-! ## §O4 The lowering -/

theorem xLit_lower_G (genv : GadgetEnv) (dim q F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt genv [] (F+1) env (Circ.X (GExpr.lit q))).toBaseCom [] dim venv 0
      = some (xCom dim q) := by
  show some (Com.embedU (FormalRV.Arithmetic.Gate.toUCom dim (Gate.X (0+q)))) = _
  simp only [Nat.zero_add]
  rw [Gate.toUCom_X]

/-- **THE COMPILE-TIME `if` INSIDE A LOOP BODY.**  `elab_ite` resolves the predicate at
    elaboration time against the loop's own binding of `i`, so the cell is a `BaseCom`-level `if`
    on `Nat.testBit s k` and nothing conditional survives into the circuit. -/
theorem maskCell_lower_G (dim s k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+2) (("i", k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
          (Circ.X (GExpr.var "i")))).toBaseCom [] dim venv 0
      = some (maskCell dim s k) := by
  show (if Nat.testBit s k then
          FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", k) :: env) Circ.skip
        else FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", k) :: env)
          (Circ.X (GExpr.var "i"))).toBaseCom [] dim venv 0 = some (maskCell dim s k)
  unfold maskCell
  cases hb : Nat.testBit s k
  · show (FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", k) :: env)
            (Circ.X (GExpr.var "i"))).toBaseCom [] dim venv 0 = some (xCom dim k)
    exact xLit_lower_G grGadgets dim k F (("i", k) :: env) venv
  · rfl

theorem maskLoop_lower_G (dim s n F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollAsc
      (fun k => FormalRV.QParam.elabAt grGadgets [] (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
          (Circ.X (GExpr.var "i")))) n).toBaseCom [] dim venv 0
      = some (maskCom dim s n) :=
  toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => by
      rw [show (0:Nat) + k = k from Nat.zero_add k]
      exact maskCell_lower_G dim s k F env venv) n

noncomputable abbrev mczFullCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq (mczChainCom dim m0 anc)
    (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))

theorem groverOracle_lower_G (dim m0 s anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverOracle" [GExpr.lit (m0+3), GExpr.lit s, GExpr.lit anc]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (maskCom dim s (m0+3))
          (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3)))) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                (Circ.X (GExpr.var "i"))))
            (m0+3))
          (Circ.seq
            (FormalRV.QParam.elabAt grGadgets [] (F+9) env
              (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM))
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                  (Circ.X (GExpr.var "i"))))
              (m0+3)))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (maskLoop_lower_G dim s (m0+3) (F+7) env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G dim m0 anc (F+1) env venv)
    (maskLoop_lower_G dim s (m0+3) (F+6) env venv)

theorem groverOracle_lower_G_n2 (dim s anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverOracle" [GExpr.lit 2, GExpr.lit s, GExpr.lit anc]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (maskCom dim s 2) (Com.useq (czCom dim 0 1) (maskCom dim s 2))) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                (Circ.X (GExpr.var "i"))))
            2)
          (Circ.seq
            (FormalRV.QParam.elabAt grGadgets [] (F+9) env
              (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM))
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                  (Circ.X (GExpr.var "i"))))
              2))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (maskLoop_lower_G dim s 2 (F+7) env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G_n2 dim anc (F+1) env venv)
    (maskLoop_lower_G dim s 2 (F+6) env venv)

/-! ## §O5 The sign kernel, on bits -/

/-- the AND chain's TOP ancilla is the CONJUNCTION of the low wires — stated on BITS, so
    no `Nat` has to be manufactured for the X-MASKED word.  (`acFold_at` gives the same fact
    against a NUMBER `x`; the masked state has no such number to hand.) -/
theorem acFold_conj (m0 anc : Nat) (hanc : m0+3 ≤ anc) (g : BasisFn)
    (hy : ∀ p, p ≤ m0 → g (anc+p) = false) :
    ∀ m, m ≤ m0 →
      (acFold anc m (ccxA 0 1 anc g) (anc+m) = true ↔ ∀ i, i ≤ m+1 → g i = true) := by
  intro m
  induction m with
  | zero =>
      intro _
      have h0 : g anc = false := hy 0 (by omega)
      show (ccxA 0 1 anc g anc = true) ↔ _
      rw [ccxA_at, h0, Bool.false_xor, Bool.and_eq_true]
      constructor
      · rintro ⟨ha, hbb⟩ i hi
        interval_cases i
        · exact ha
        · exact hbb
      · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  | succ p ih =>
      intro hp
      have hprev := ih (by omega)
      rw [acFold_succ]
      show (ccxA (p+2) (anc+p) (anc+p+1) (acFold anc p (ccxA 0 1 anc g)) (anc+p+1) = true) ↔ _
      rw [ccxA_at]
      have h1 : acFold anc p (ccxA 0 1 anc g) (anc+p+1) = false := by
        rw [acFold_off anc _ _ p (fun k hk => by omega), ccxA_off _ _ _ _ _ (by omega)]
        exact hy (p+1) (by omega)
      have h2 : acFold anc p (ccxA 0 1 anc g) (p+2) = g (p+2) := by
        rw [acFold_off anc _ _ p (fun k hk => by omega), ccxA_off _ _ _ _ _ (by omega)]
      rw [h1, h2, Bool.false_xor, Bool.and_eq_true, hprev]
      constructor
      · rintro ⟨ha, hbb⟩ i hi
        by_cases hip : i ≤ p+1
        · exact hbb i hip
        · rw [show i = p+2 from by omega]; exact ha
      · intro h
        exact ⟨h (p+2) (by omega), fun i hi => h i (by omega)⟩

/-- **THE `mcz` KERNEL, ON BITS.**  On a clean-ancilla assignment the whole AND-chain /
    `CZ` / uncompute sandwich is the SIGN `-1` exactly when every one of the `n` input wires is
    set.  The marker is a `Bool` PARAMETER plus its `↔` characterisation, so a caller may supply
    any decision procedure it likes — the oracle supplies `decide (x = s)`, and no `Decidable`
    instance for a `∀ i < n` has to be conjured inside an `if`. -/
theorem mczMat_sign_bits (dim m0 anc : Nat) (hanc : m0+3 ≤ anc) (hdim : anc+(m0+3) ≤ dim)
    (g : BasisFn) (hy : ∀ p, p < m0+1 → g (anc+p) = false) (b : Bool)
    (hb : b = true ↔ ∀ i, i < m0+3 → g i = true) :
    mczMat dim m0 anc * f_to_vec dim g = (if b then (-1:ℂ) else 1) • f_to_vec dim g := by
  rw [mcz_mat_act dim m0 anc hanc (by omega) g]
  have htop := acFold_conj m0 anc hanc g (fun p hp => hy p (by omega)) m0 (le_refl _)
  have hbot : acFold anc m0 (ccxA 0 1 anc g) (m0+2) = g (m0+2) := by
    rw [acFold_off anc _ _ m0 (fun k hk => by omega), ccxA_off _ _ _ _ _ (by omega)]
  rw [hbot]
  have hiff : (acFold anc m0 (ccxA 0 1 anc g) (anc+m0) = true ∧ g (m0+2) = true) ↔ b = true := by
    rw [htop]
    constructor
    · rintro ⟨h1, h2⟩
      refine hb.mpr (fun i hi => ?_)
      by_cases hip : i ≤ m0+1
      · exact h1 i hip
      · rw [show i = m0+2 from by omega]; exact h2
    · intro h
      exact ⟨fun i hi => (hb.mp h) i (by omega), (hb.mp h) (m0+2) (by omega)⟩
  by_cases hbv : b = true
  · rw [ite_eq_left (hiff.mpr hbv), ite_eq_left hbv]
  · rw [ite_eq_right (fun hc => hbv (hiff.mp hc)), ite_eq_right hbv]

/-- the `n = 2` arm's kernel: the bare `CZ(0,1)`, in the SAME shape. -/
theorem czMat_sign_bits (dim : Nat) (h0 : 0 < dim) (h1 : 1 < dim)
    (g : BasisFn) (b : Bool) (hb : b = true ↔ ∀ i, i < 2 → g i = true) :
    uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
        : BaseUCom dim) * f_to_vec dim g
      = (if b then (-1:ℂ) else 1) • f_to_vec dim g := by
  rw [czU_act 0 1 h0 h1 (by omega) g]
  have hiff : (g 0 = true ∧ g 1 = true) ↔ b = true := by
    constructor
    · rintro ⟨ha, hbb⟩
      refine hb.mpr (fun i hi => ?_)
      interval_cases i
      · exact ha
      · exact hbb
    · intro h; exact ⟨(hb.mp h) 0 (by omega), (hb.mp h) 1 (by omega)⟩
  by_cases hbv : b = true
  · rw [ite_eq_left (hiff.mpr hbv), ite_eq_left hbv]
  · rw [ite_eq_right (fun hc => hbv (hiff.mp hc)), ite_eq_right hbv]

/-! ## §O6 `grvMark`, as a value -/

set_option maxHeartbeats 1000000 in
theorem gr_grvMark_value (F : Nat) (c : Ctx) (sv j : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
  rw [gr_grvMark_unfold (F+1) c (SExpr.var "s") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs (F+1) c "x" j hx, valN_var grDefs (F+1) c "s" sv hs]
  set av : ℂ := SExpr.evalF grDefs (F+1) c (SExpr.var "α") with hav
  set c2 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("s", ((sv:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2s : c2.lookupVar "s" = ((sv:Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hD : SExpr.evalF grDefs (F+1) c2 (SExpr.app "grvDelta" [SExpr.var "x", SExpr.var "s"])
      = ((if j = sv then 1 else 0 : Nat) : ℂ) := by
    rw [gr_grvDelta_unfold F c2 (SExpr.var "x") (SExpr.var "s"),
        valN_var grDefs F c2 "x" j hc2x, valN_var grDefs F c2 "s" sv hc2s]
    refine valN_iteCmp_eq grDefs F _ _ _ _ _ j sv (if j = sv then 1 else 0)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
    · intro h; rw [ite_eq_left h]; exact evalF_lit_any _ _ _ _
    · intro h; rw [ite_eq_right h]; exact evalF_lit_any _ _ _ _
  rw [evalF_sub_any, evalF_mul_any, evalF_mul_any, gr_evalF_amp, gr_evalF_amp, hD,
      valN_var grDefs (F+1) c2 "x" j hc2x, valN_var grDefs (F+1) c2 "s" sv hc2s,
      evalF_lit_any, toN_natCast, toN_natCast, hc2a]
  norm_num

/-- ANTI-VACUITY on the SPEC side: at the marked word the parsed `ensures` amplitude really is
    the NEGATION of the `assumes` amplitude, so `grvMark` is not the identity. -/
theorem grvMark_flips_the_marked_amplitude (F : Nat) (c : Ctx) (sv : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((sv : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = -(c.lookupAmp "α" sv) := by
  rw [gr_grvMark_value F c sv sv hs hx, ite_eq_left rfl]
  push_cast
  ring

/-- the one `Nat` fact the mask needs: two words below `2ⁿ` that agree on every low bit are equal.
    (`allLowBits_eq` is the `2ⁿ-1` special case; the oracle's marked word is `s`.) -/
theorem eq_of_lowBits (n x y : Nat) (hx : x < 2^n) (hy : y < 2^n)
    (h : ∀ i, i < n → Nat.testBit x i = Nat.testBit y i) : x = y := by
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  by_cases hi : i < n
  · exact h i hi
  · have hle : (2:Nat)^n ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hle)]

/-! ## §O7 the conjugated sign, and one branch of the Σ -/

/-- `X-mask ⨾ K ⨾ X-mask` is the kernel's sign RE-INDEXED, and the mask cancels because it
    is its own inverse.  This is `Grover.L1.BasisAct.conj_perm`'s content on the corpus rail's own
    `PermAct`/`ConjBy` pair. -/
theorem oracleMat_act (dim s n : Nat) (hn : n ≤ dim)
    (MK : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (g : BasisFn) (b : Bool)
    (hsg : MK * f_to_vec dim (maskFold s n g)
        = (if b then (-1:ℂ) else 1) • f_to_vec dim (maskFold s n g)) :
    ((maskMat dim s n * MK) * maskMat dim s n) * f_to_vec dim g
      = (if b then (-1:ℂ) else 1) • f_to_vec dim g := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, maskMat_perm dim s n hn g, hsg, Matrix.mul_smul,
      maskMat_perm dim s n hn (maskFold s n g), maskFold_involutive]

set_option maxHeartbeats 4000000 in
theorem oracle_branch (F : Nat) (dim n s anc j : Nat) (cx : Ctx)
    (MK : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hsign : ∀ (h : BasisFn) (b : Bool), (∀ p, p < n-2 → h (anc+p) = false) →
        (b = true ↔ ∀ i, i < n → h i = true) →
        MK * f_to_vec dim h = (if b then (-1:ℂ) else 1) • f_to_vec dim h)
    (hcxn : cx.lookupVar "n" = ((n : Nat) : ℂ))
    (hcxs : cx.lookupVar "s" = ((s : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (h2n : 2 ≤ n) (hanc : n ≤ anc) (hdim : anc + n ≤ dim)
    (hjlt : j < 2^n) (hslt : s < 2^n) :
    ((maskMat dim s n * MK) * maskMat dim s n) * Ket.toVec grDefs (F+2) cx dim
        (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
      = Ket.toVec grDefs (F+2) cx dim
        (Ket.smul (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
          (Ket.w mczW)) := by
  have hwX : Band.wires grDefs (F+2) cx acXBand = strideWires 0 1 n :=
    wires_range2 grDefs _ cx _ _ 0 n (evalF_lit_any _ _ _ _)
      (by rw [show 0 + n = n from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs (F+2) cx acYBand = strideWires anc 1 (n-2) :=
    wires_range2 grDefs _ cx _ _ anc (n-2) (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + (n-2) = anc + n - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+n) 2
            (evalF_add_nat _ _ _ _ _ anc n (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (evalF_lit_any _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs (F+2) cx acYBand,
      basisOf grDefs (F+2) cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w
        = false := by
    intro w hw
    rw [hwY] at hw
    have hw' : w ∈ (List.range (n-2)).map (fun p => anc + 1*p) := hw
    have hge : anc ≤ w := by
      rcases List.mem_map.mp hw' with ⟨p, _, hp⟩
      omega
    show writeBits (Band.wires grDefs (F+2) cx acXBand)
        (toN (SExpr.evalF grDefs (F+2) cx (SExpr.var "x"))) (fun _ => false) w = false
    rw [hwX, writeBits_stride_off 0 1 _ n _ w (fun p hp => by omega)]
  have hbase : basisOf grDefs (F+2) cx mczW (fun _ => false)
      = writeBits (strideWires 0 1 n) j (fun _ => false) := by
    rw [basisOf_tensor_ketConst_of_agrees grDefs (F+2) cx
        (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
    show writeBits (Band.wires grDefs (F+2) cx acXBand)
        (toN (SExpr.evalF grDefs (F+2) cx (SExpr.var "x"))) (fun _ => false) = _
    rw [hwX, valN_toN (valN_var grDefs (F+2) cx "x" j hcxx)]
  have hrx : ∀ i, i < n →
      writeBits (strideWires 0 1 n) j (fun _ => false) i = Nat.testBit j i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 j (by omega) n _ i hi
  have hy : ∀ p, p < n-2 →
      maskFold s n (writeBits (strideWires 0 1 n) j (fun _ => false)) (anc+p) = false := by
    intro p hp
    rw [maskFold_ge s _ n (anc+p) (by omega),
        writeBits_stride_off 0 1 j n _ (anc+p) (fun q hq => by omega)]
  have hbit : ∀ i, i < n →
      maskFold s n (writeBits (strideWires 0 1 n) j (fun _ => false)) i
        = xor (Nat.testBit j i) (!Nat.testBit s i) := by
    intro i hi
    rw [maskFold_at s _ n i hi, hrx i hi]
  have hmark : (decide (j = s) = true)
      ↔ ∀ i, i < n → maskFold s n (writeBits (strideWires 0 1 n) j (fun _ => false)) i = true := by
    constructor
    · intro h i hi
      have hjs : j = s := of_decide_eq_true h
      rw [hbit i hi, hjs]
      cases Nat.testBit s i <;> rfl
    · intro h
      refine decide_eq_true (eq_of_lowBits n j s hjlt hslt (fun i hi => ?_))
      have hi2 := h i hi
      rw [hbit i hi] at hi2
      revert hi2
      cases Nat.testBit j i <;> cases Nat.testBit s i <;> simp
  rw [toVec_smul, toVec_smul, toVec_of_isBasis grDefs (F+2) cx dim mczW rfl, hbase,
      Matrix.mul_smul,
      oracleMat_act dim s n (by omega) MK (writeBits (strideWires 0 1 n) j (fun _ => false))
        (decide (j = s)) (hsign _ (decide (j = s)) hy hmark),
      smul_smul]
  congr 1
  rw [gr_evalF_amp, valN_var grDefs (F+2) cx "x" j hcxx, toN_natCast,
      gr_grvMark_value F cx s j hcxs hcxx]
  by_cases hje : j = s
  · rw [decide_eq_true hje, ite_eq_left rfl, ite_eq_left hje, hje]
    push_cast
    ring
  · rw [decide_eq_false hje, ite_eq_right (by simp), ite_eq_right hje]
    push_cast
    ring

/-! ## §O8 The row, once, at a symbolic `n` -/

set_option maxHeartbeats 4000000 in
/-- **THE `groverOracle` ROW, KERNEL-PARAMETRIC.**  Everything that is about the ORACLE —
    the X-mask, the Σ, `grvMark` — is here, at a symbolic `n`; everything that is about the
    MULTI-CONTROLLED `Z` is in the `hsign` hypothesis.  Both arms of `mcz`'s compile-time
    `if n - 2 ≠ 0` are instantiations (§O9). -/
theorem groverOracle_correct_of_kernel (F : Nat) (c : Ctx) (dim n s anc : Nat)
    (K : BaseCom dim) (MK : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hK : ConjBy K MK)
    (hsign : ∀ (h : BasisFn) (b : Bool), (∀ p, p < n-2 → h (anc+p) = false) →
        (b = true ↔ ∀ i, i < n → h i = true) →
        MK * f_to_vec dim h = (if b then (-1:ℂ) else 1) • f_to_vec dim h)
    (hnc : c.lookupVar "n" = ((n : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (h2n : 2 ≤ n) (hslt : s < 2^n) (hanc : n ≤ anc) (hdim : anc + n ≤ dim) :
    specTriple grOracleReq grDefs (F+2) c dim
      (Com.useq (maskCom dim s n) (Com.useq K (maskCom dim s n))) := by
  refine specTriple_of_conjugation grOracleReq grDefs (F+2) c dim _
    ((maskMat dim s n * MK) * maskMat dim s n)
    (conjBy_useq (maskCom_conj dim s n) (conjBy_useq hK (maskCom_conj dim s n)))
    _ _ oracle_assumes oracle_ensures rfl ?_
  rw [oracle_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+2) ({ c with amps := ("α", α) :: c.amps } : Ctx)
      (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))) = 2^n :=
    valN_toN (valN_pow grDefs (F+2) _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show ((maskMat dim s n * MK) * maskMat dim s n) * Ket.toVec grDefs (F+2) _ dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  exact oracle_branch F dim n s anc j _ MK hsign
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hsc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hac)
    (by simp [Ctx.withVar, Ctx.lookupVar])
    h2n hanc hdim (List.mem_range.mp hj) hslt

/-! ## §O9 The two arms, and the row from the corpus's own lowering -/

theorem groverOracle_correct (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grOracleReq grDefs (F+2) c dim
      (Com.useq (maskCom dim s (m0+3))
        (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3)))) :=
  groverOracle_correct_of_kernel F c dim (m0+3) s anc _ (mczMat dim m0 anc)
    (mcz_conj dim m0 anc)
    (fun h b hy hb => mczMat_sign_bits dim m0 anc hanc hdim h (fun p hp => hy p (by omega)) b hb)
    hnc hsc hac (by omega) hslt hanc hdim

theorem groverOracle_correct_n2 (F : Nat) (c : Ctx) (dim s anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^2) (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) :
    specTriple grOracleReq grDefs (F+2) c dim
      (Com.useq (maskCom dim s 2) (Com.useq (czCom dim 0 1) (maskCom dim s 2))) :=
  groverOracle_correct_of_kernel F c dim 2 s anc _
    (uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom dim))
    (conjBy_embedU _)
    (fun h b _ hb => czMat_sign_bits dim (by omega) (by omega) h b hb)
    hnc hsc hac (by omega) hslt hanc hdim

theorem groverOracle_meets_its_spec (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverOracle" [GExpr.lit (m0+3), GExpr.lit s, GExpr.lit anc]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple grOracleReq grDefs (F+2) c dim Cm := by
  rw [groverOracle_lower_G] at hC
  cases hC
  exact groverOracle_correct F c dim m0 s anc hnc hsc hac hslt hanc hdim

theorem groverOracle_meets_its_spec_n2 (F : Nat) (c : Ctx) (dim s anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^2) (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverOracle" [GExpr.lit 2, GExpr.lit s, GExpr.lit anc]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple grOracleReq grDefs (F+2) c dim Cm := by
  rw [groverOracle_lower_G_n2] at hC
  cases hC
  exact groverOracle_correct_n2 F c dim s anc hnc hsc hac hslt hanc hdim

/-! ## §O10 Anti-vacuity -/

/-- THE CIRCUIT SIDE: the oracle really is `-1` at the SEARCHED word `s` — so `oracleMat` is
    not the identity, the mask is not cancelling the sign, and the row is not a fixed-point
    claim. -/
theorem groverOracle_flips_the_marked_word (dim m0 s anc : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    ((maskMat dim s (m0+3) * mczMat dim m0 anc) * maskMat dim s (m0+3))
        * f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false))
      = (-1 : ℂ) • f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) := by
  have hrx : ∀ i, i < m0+3 →
      writeBits (strideWires 0 1 (m0+3)) s (fun _ => false) i = Nat.testBit s i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 s (by omega) (m0+3) _ i hi
  have hy : ∀ p, p < m0+1 →
      maskFold s (m0+3) (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) (anc+p)
        = false := by
    intro p hp
    rw [maskFold_ge s _ (m0+3) (anc+p) (by omega),
        writeBits_stride_off 0 1 s (m0+3) _ (anc+p) (fun q hq => by omega)]
  have hall : ∀ i, i < m0+3 →
      maskFold s (m0+3) (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) i = true := by
    intro i hi
    rw [maskFold_at s _ (m0+3) i hi, hrx i hi]
    cases Nat.testBit s i <;> rfl
  have h := oracleMat_act dim s (m0+3) (by omega) (mczMat dim m0 anc)
      (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) true
      (mczMat_sign_bits dim m0 anc hanc hdim _ hy true ⟨fun _ => hall, fun _ => rfl⟩)
  simpa using! h

/-- **THE PARAMETER POINT, AND WHY IT IS REAL.**  `n = 4`, i.e. `m0 = 1`, so the AND-chain's
    `List.range m0` really has a cell (at `n = 3` it is the EMPTY fold and no chain cell would be
    exercised).  `s = 5 = 0b0101`, so the X-mask's compile-time `if` takes BOTH arms — `X` on wires
    1 and 3, nothing on wires 0 and 2 — and a mask that was constantly-`skip` or constantly-`X`
    would not be tested.  `anc = 4`, `dim = 8`. -/
abbrev grOracleWitCtx : Ctx :=
  { vars := [("n", ((4:Nat):ℂ)), ("s", ((5:Nat):ℂ)), ("anc", ((4:Nat):ℂ)),
             ("dim", ((8:Nat):ℂ))] }

theorem grOracleWit_mask_takes_both_arms :
    maskCell 8 5 0 = (Com.cskip : BaseCom 8) ∧ maskCell 8 5 1 = xCom 8 1 ∧
    maskCell 8 5 2 = (Com.cskip : BaseCom 8) ∧ maskCell 8 5 3 = xCom 8 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- THE LOAD-BEARING ANTI-VACUITY WITNESS: the lowering is PRODUCED here, not assumed, and the
    `Ctx` is CONSTRUCTED rather than hypothesised. -/
theorem groverOracle_row_holds_at_a_real_loop_cell :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt grGadgets [] 12 []
          (Circ.call "groverOracle" [GExpr.lit 4, GExpr.lit 5, GExpr.lit 4]
            MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple grOracleReq grDefs (0+2) grOracleWitCtx 8 C :=
  ⟨_, groverOracle_lower_G 8 1 5 4 0 [] [],
    groverOracle_meets_its_spec 0 grOracleWitCtx 8 1 5 4 rfl rfl rfl (by norm_num)
      (by omega) (by omega) 0 [] [] _ (groverOracle_lower_G 8 1 5 4 0 [] [])⟩

/-- …and the block's OWN precondition column — `∀α` binder and the `s < 2ⁿ` conjunct included —
    holds at that point. -/
theorem groverOracle_pre_holds_at_the_witness :
    grOracleReq.pre grDefs (0+2) grOracleWitCtx := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((4:Nat):ℂ)), ("s", ((5:Nat):ℂ)), ("anc", ((4:Nat):ℂ)),
                 ("dim", ((8:Nat):ℂ))], amps := ("α", g) :: [] } grOracleReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 4 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_lt _ _ _ _ _ 5 (2^4) (valN_var _ _ _ _ _ rfl)
           (valN_pow _ _ _ _ _ 2 4 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl)) (by norm_num),
         holds_le _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 8 8
           (evalF_add_nat _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-- the `n = 2` arm, at `s = 1`: the mask again takes both arms (`X` on wire 1 only). -/
abbrev grOracleWitCtx2 : Ctx :=
  { vars := [("n", ((2:Nat):ℂ)), ("s", ((1:Nat):ℂ)), ("anc", ((2:Nat):ℂ)),
             ("dim", ((4:Nat):ℂ))] }

theorem grOracleWit2_mask_takes_both_arms :
    maskCell 4 1 0 = (Com.cskip : BaseCom 4) ∧ maskCell 4 1 1 = xCom 4 1 :=
  ⟨rfl, rfl⟩

theorem groverOracle_n2_row_holds_with_the_lowering :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt grGadgets [] 12 []
          (Circ.call "groverOracle" [GExpr.lit 2, GExpr.lit 1, GExpr.lit 2]
            MapExpr.idM)).toBaseCom [] 4 [] 0 = some C
      ∧ specTriple grOracleReq grDefs (0+2) grOracleWitCtx2 4 C :=
  ⟨_, groverOracle_lower_G_n2 4 1 2 0 [] [],
    groverOracle_meets_its_spec_n2 0 grOracleWitCtx2 4 1 2 rfl rfl rfl (by norm_num)
      (by omega) (by omega) 0 [] [] _ (groverOracle_lower_G_n2 4 1 2 0 [] [])⟩

theorem groverOracle_n2_pre_holds_at_the_witness :
    grOracleReq.pre grDefs (0+2) grOracleWitCtx2 := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((2:Nat):ℂ)), ("s", ((1:Nat):ℂ)), ("anc", ((2:Nat):ℂ)),
                 ("dim", ((4:Nat):ℂ))], amps := ("α", g) :: [] } grOracleReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_lt _ _ _ _ _ 1 (2^2) (valN_var _ _ _ _ _ rfl)
           (valN_pow _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl)) (by norm_num),
         holds_le _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4
           (evalF_add_nat _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

#print axioms groverOracle_lower_G
#print axioms groverOracle_lower_G_n2
#print axioms groverOracle_correct_of_kernel
#print axioms groverOracle_correct
#print axioms groverOracle_correct_n2
#print axioms groverOracle_meets_its_spec
#print axioms groverOracle_meets_its_spec_n2
#print axioms groverOracle_flips_the_marked_word
#print axioms grvMark_flips_the_marked_amplitude
#print axioms groverOracle_row_holds_at_a_real_loop_cell
#print axioms groverOracle_pre_holds_at_the_witness
#print axioms groverOracle_n2_row_holds_with_the_lowering
#print axioms groverOracle_n2_pre_holds_at_the_witness

end FormalRV.Examples.Grover
