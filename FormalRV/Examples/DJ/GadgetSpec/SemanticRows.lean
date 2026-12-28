import FormalRV.Examples.DJ.GadgetSpec.KickbackAndReadOff

/-!
# Deutsch–Jozsa spec: the semantic, ancilla and moves rows

This part proves `dj_S_holds` at abstract width, secret and record base, without writing a `2ⁿ`-term
sum: `prodAsc` is the left-fold operator product, `hband_sandwich` turns the H-sandwiched
`Z`-product into the `X`-product, `oracle_eq_zprod` collapses the oracle on the `|−⟩` eigenspace,
`xprod_minusAt` and `recBand_minusAt` write the secret onto the input and record bands, and
`djProg_lower_eq` with `dj_channel` gives the lowering and channel of the whole program. From that
channel `dj_A_holds` and `dj_N_moves_holds` follow, and `djObligations_of_R_depth` bundles every
field but the depth line.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open FormalRV.QParamSpec.Basis (minusAt minusAt_update_self cnot_minusAt z_minusAt x_minusAt)
open Matrix

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)

/-! ### §12.6 `S_holds` — the semantic obligation, at abstract width and abstract secret

The statement is ∀-parametric in `dim`, in `n`, in the secret `a` and in the record base — not a
measurement at one size.

The argument, in five moves, none of which writes a `2ⁿ`-term sum:

  1. `dj_front_vector` — the two `H` bands commute past `X n` / `H n` (disjoint wires), so the
     target is prepared in `|−⟩` first (`xh_prepares_minus`);
  2. `minusProj_minusAt` lets the `|−⟩` projector be inserted into the operator chain, and
     `pad_comm_minusProj` slides it past the input band;
  3. `oracle_eq_zprod` — on that eigenspace the whole oracle is the `Z`-product (§12.5's
     `cnot_minusProj`, lifted over the width by induction);
  4. `hband_sandwich` — `(∏H)(∏Z^{aᵢ})(∏H) = ∏X^{aᵢ}`, purely by disjoint-pad commutation, and
     `xprod_minusAt` then writes the secret onto the input band;
  5. `recBand_minusAt` moves it to the records and `probAllRecordsZero_minusAt` reads it off.

`W5` (`a < 2ⁿ`) is consumed exactly once, at the last step, by `djF_exists_set_bit`: it is what
turns "no bit of `a` below `n` is set" into "`a = 0`".  Without it the read-off is still correct;
it is the spec's right-hand side that becomes wrong, which is what §12.4's `dj_N_refuted_holds`
witnesses at `n = 1, a = 2`.
-/

/-! ## §1. The left-fold operator product -/

/-- `prodAsc M n = M (n−1) · … · M 0` — the ascending product, in which `M 0` acts first.
    This is the shape `Circ.instantiate`'s `unrollAsc` lowers to. -/
noncomputable def prodAsc {dim : Nat} (M : Nat → Square dim) : Nat → Square dim
  | 0 => 1
  | k + 1 => M k * prodAsc M k

@[simp] theorem prodAsc_zero {dim : Nat} (M : Nat → Square dim) : prodAsc M 0 = 1 := rfl

theorem prodAsc_succ {dim : Nat} (M : Nat → Square dim) (k : Nat) :
    prodAsc M (k + 1) = M k * prodAsc M k := rfl

/-- A matrix commuting with every factor commutes with the product. -/
theorem prodAsc_comm {dim : Nat} (M : Nat → Square dim) (A : Square dim) :
    ∀ n, (∀ k, k < n → M k * A = A * M k) → prodAsc M n * A = A * prodAsc M n := by
  intro n
  induction n with
  | zero => intro _; rw [prodAsc_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
      intro h
      rw [prodAsc_succ, Matrix.mul_assoc, ih (fun j hj => h j (by omega)),
        ← Matrix.mul_assoc, h k (by omega), Matrix.mul_assoc]

/-! ## §2. The three per-wire families, and the sandwich identity -/

noncomputable def hMat (dim : Nat) : Nat → Square dim :=
  fun k => uc_eval (BaseUCom.H k : BaseUCom dim)
noncomputable def zMat (dim a : Nat) : Nat → Square dim :=
  fun k => if a.testBit k then uc_eval (BaseUCom.Z k : BaseUCom dim) else 1
noncomputable def xMat (dim a : Nat) : Nat → Square dim :=
  fun k => if a.testBit k then uc_eval (BaseUCom.X k : BaseUCom dim) else 1

theorem hMat_comm (dim j k : Nat) (h : j ≠ k) : hMat dim j * hMat dim k = hMat dim k * hMat dim j :=
  pad_u_disjoint_comm' dim j k _ _ h

theorem hMat_comm_zMat (dim a j k : Nat) (h : j ≠ k) :
    hMat dim j * zMat dim a k = zMat dim a k * hMat dim j := by
  unfold hMat zMat
  by_cases hb : a.testBit k
  · rw [ite_eq_left hb]; exact pad_u_disjoint_comm' dim j k _ _ h
  · rw [ite_eq_right hb, Matrix.mul_one, Matrix.one_mul]

theorem zMat_comm_hMat (dim a j k : Nat) (h : j ≠ k) :
    zMat dim a j * hMat dim k = hMat dim k * zMat dim a j :=
  (hMat_comm_zMat dim a k j (Ne.symm h)).symm

/-- **One wire: `H · Z^{aᵢ} · H = X^{aᵢ}`.**  Both arms already exist in `Core/PadAction`. -/
theorem hzh_one (dim a k : Nat) (hk : k < dim) :
    hMat dim k * zMat dim a k * hMat dim k = xMat dim a k := by
  unfold hMat zMat xMat
  by_cases hb : a.testBit k
  · rw [ite_eq_left hb, ite_eq_left hb, Matrix.mul_assoc]
    exact H_Z_H_eq_X
  · rw [ite_eq_right hb, ite_eq_right hb, Matrix.mul_one]
    exact H_H_eq_one dim k hk

/-- **The band sandwich, at an abstract width.**  `(∏H) · (∏Z^{aᵢ}) · (∏H) = ∏X^{aᵢ}`.

    This is where "the state is a product throughout" becomes a theorem rather than a picture:
    the argument is entirely a commutation of disjoint single-wire pads, and no `2ⁿ`-term sum is
    ever written down. -/
theorem hband_sandwich (dim a : Nat) : ∀ n, n ≤ dim →
    prodAsc (hMat dim) n * prodAsc (zMat dim a) n * prodAsc (hMat dim) n
      = prodAsc (xMat dim a) n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      have hkd : k < dim := by omega
      have cHb : prodAsc (hMat dim) k * hMat dim k = hMat dim k * prodAsc (hMat dim) k :=
        prodAsc_comm _ _ k (fun j hj => hMat_comm dim j k (by omega))
      have cHz : prodAsc (hMat dim) k * zMat dim a k = zMat dim a k * prodAsc (hMat dim) k :=
        prodAsc_comm _ _ k (fun j hj => hMat_comm_zMat dim a j k (by omega))
      have cZh : prodAsc (zMat dim a) k * hMat dim k = hMat dim k * prodAsc (zMat dim a) k :=
        prodAsc_comm _ _ k (fun j hj => zMat_comm_hMat dim a j k (by omega))
      rw [prodAsc_succ, prodAsc_succ, prodAsc_succ]
      calc (hMat dim k * prodAsc (hMat dim) k) * (zMat dim a k * prodAsc (zMat dim a) k)
              * (hMat dim k * prodAsc (hMat dim) k)
          = hMat dim k * ((prodAsc (hMat dim) k * zMat dim a k) * prodAsc (zMat dim a) k)
              * (hMat dim k * prodAsc (hMat dim) k) := by
            simp only [Matrix.mul_assoc]
        _ = hMat dim k * zMat dim a k
              * ((prodAsc (hMat dim) k * (prodAsc (zMat dim a) k * hMat dim k))
                  * prodAsc (hMat dim) k) := by
            rw [cHz]; simp only [Matrix.mul_assoc]
        _ = hMat dim k * zMat dim a k
              * (((prodAsc (hMat dim) k * hMat dim k) * prodAsc (zMat dim a) k)
                  * prodAsc (hMat dim) k) := by
            rw [cZh]; simp only [Matrix.mul_assoc]
        _ = (hMat dim k * zMat dim a k * hMat dim k)
              * (prodAsc (hMat dim) k * prodAsc (zMat dim a) k * prodAsc (hMat dim) k) := by
            rw [cHb]; simp only [Matrix.mul_assoc]
        _ = xMat dim a k * prodAsc (xMat dim a) k := by
            rw [hzh_one dim a k hkd, ih (by omega)]

/-! ## §3. The oracle collapses to the `Z`-product on the `|−⟩` eigenspace -/

/-- The oracle's own per-wire family: a `CNOT` into the target `c` exactly where bit `k` of the
    secret is set. -/
noncomputable def oMat (dim a c : Nat) : Nat → Square dim :=
  fun k => if a.testBit k then uc_eval (BaseUCom.CNOT k c : BaseUCom dim) else 1

/-- **The oracle *is* the `Z`-product, on the `|−⟩` eigenspace.**  ∀ width — the induction
    never leaves the operator level, which is the whole point. -/
theorem oracle_eq_zprod (dim a c : Nat) (hc : c < dim) : ∀ n, (∀ k, k < n → k < dim ∧ k ≠ c) →
    prodAsc (oMat dim a c) n * minusProj c dim = prodAsc (zMat dim a) n * minusProj c dim := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro hne
      obtain ⟨hkd, hkc⟩ := hne k (by omega)
      have hAP : prodAsc (zMat dim a) k * minusProj c dim
          = minusProj c dim * prodAsc (zMat dim a) k := by
        refine prodAsc_comm _ _ k (fun j hj => ?_)
        unfold zMat
        by_cases hb : a.testBit j
        · rw [ite_eq_left hb]; exact pad_comm_minusProj dim j c (hne j (by omega)).2 _
        · rw [ite_eq_right hb, Matrix.one_mul, Matrix.mul_one]
      have hstep : oMat dim a c k * minusProj c dim = zMat dim a k * minusProj c dim := by
        unfold oMat zMat
        by_cases hb : a.testBit k
        · rw [ite_eq_left hb, ite_eq_left hb]
          exact cnot_minusProj dim k c hkd hc hkc
        · rw [ite_eq_right hb, ite_eq_right hb]
      calc prodAsc (oMat dim a c) (k + 1) * minusProj c dim
          = oMat dim a c k * (prodAsc (oMat dim a c) k * minusProj c dim) := by
            rw [prodAsc_succ, Matrix.mul_assoc]
        _ = oMat dim a c k * (prodAsc (zMat dim a) k * minusProj c dim) := by
            rw [ih (fun j hj => hne j (by omega))]
        _ = (oMat dim a c k * minusProj c dim) * prodAsc (zMat dim a) k := by
            rw [hAP, Matrix.mul_assoc]
        _ = (zMat dim a k * minusProj c dim) * prodAsc (zMat dim a) k := by rw [hstep]
        _ = zMat dim a k * (prodAsc (zMat dim a) k * minusProj c dim) := by
            rw [Matrix.mul_assoc, ← hAP]
        _ = prodAsc (zMat dim a) (k + 1) * minusProj c dim := by
            rw [prodAsc_succ, Matrix.mul_assoc]

/-! ## §4. The `X`-product writes the secret onto the input band -/

/-- The band assignment after `∏ X^{aᵢ}`: bits `< n` are XOR-ed with the secret. -/
def bandAssign (a : Nat) (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  fun j => if j < n then xor (f j) (a.testBit j) else f j

theorem bandAssign_zero (a : Nat) (f : Nat → Bool) : bandAssign a f 0 = f := by
  funext j; simp [bandAssign]

/-- `∏_{k<n} X^{aₖ}` on a `|−⟩`-carrying state writes the secret's low `n` bits. -/
theorem xprod_minusAt (dim a c : Nat) : ∀ n, (∀ k, k < n → k < dim ∧ k ≠ c) →
    ∀ f : Nat → Bool,
      prodAsc (xMat dim a) n * minusAt dim c f = minusAt dim c (bandAssign a f n) := by
  intro n
  induction n with
  | zero => intro _ f; rw [prodAsc_zero, Matrix.one_mul, bandAssign_zero]
  | succ k ih =>
      intro hk f
      obtain ⟨hkd, hkc⟩ := hk k (by omega)
      rw [prodAsc_succ, Matrix.mul_assoc, ih (fun j hj => hk j (by omega)) f]
      unfold xMat
      by_cases hb : a.testBit k
      · rw [ite_eq_left hb, x_minusAt dim k c hkd hkc]
        congr 1
        funext j
        by_cases hj : j = k
        · subst hj
          rw [update_eq]
          simp [bandAssign, hb]
        · rw [update_neq _ k j _ hj]
          simp only [bandAssign]
          by_cases hjk : j < k
          · rw [ite_eq_left hjk, ite_eq_left (by omega)]
          · rw [ite_eq_right hjk, ite_eq_right (by omega)]
      · rw [ite_eq_right hb, Matrix.one_mul]
        congr 1
        funext j
        simp only [bandAssign]
        by_cases hjk : j < k
        · rw [ite_eq_left hjk, ite_eq_left (by omega)]
        · rw [ite_eq_right hjk]
          by_cases hj : j = k
          · subst hj; rw [ite_eq_left (by omega)]; simp [hb]
          · rw [ite_eq_right (by omega)]

/-! ## §5. The joint readout band -/

/-- The assignment after the first `n` cells of the readout band. -/
def recBandAssign (f : Nat → Bool) (rec : Nat) : Nat → (Nat → Bool)
  | 0 => f
  | k + 1 => recStep (recBandAssign f rec k) k (rec + k)

/-- Outside the touched set — the input band `[0,n)` and the record band `{rec+i : i<n}` — the
    assignment is unchanged. -/
theorem recBandAssign_unchanged (f : Nat → Bool) (rec : Nat) : ∀ n, n ≤ rec → ∀ j,
    ¬ j < n → (∀ i, i < n → j ≠ rec + i) → recBandAssign f rec n j = f j := by
  intro n
  induction n with
  | zero => intro _ j _ _; rfl
  | succ k ih =>
      intro hk j hj hji
      show recStep (recBandAssign f rec k) k (rec + k) j = f j
      show update (update (recBandAssign f rec k) (rec + k) _) k false j = f j
      rw [update_neq _ k j false (by omega), update_neq _ (rec + k) j _ (hji k (by omega))]
      exact ih (by omega) j (by omega) (fun i hi => hji i (by omega))

/-- The input band is reset — this is `A1`. -/
theorem recBandAssign_input (f : Nat → Bool) (rec : Nat) : ∀ n, n ≤ rec → ∀ j, j < n →
    recBandAssign f rec n j = false := by
  intro n
  induction n with
  | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro hk j hj
      show update (update (recBandAssign f rec k) (rec + k) _) k false j = false
      by_cases hjk : j = k
      · subst hjk; rw [update_eq]
      · rw [update_neq _ k j false hjk, update_neq _ (rec + k) j _ (by omega)]
        exact ih (by omega) j (by omega)

/-- The record band picks up the input band — this is what `S` reads. -/
theorem recBandAssign_rec (f : Nat → Bool) (rec : Nat) : ∀ n, n ≤ rec → ∀ i, i < n →
    recBandAssign f rec n (rec + i) = xor (f (rec + i)) (f i) := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro hk i hi
      show update (update (recBandAssign f rec k) (rec + k)
          (xor (recBandAssign f rec k (rec + k)) (recBandAssign f rec k k))) k false (rec + i)
            = xor (f (rec + i)) (f i)
      rw [update_neq _ k (rec + i) false (by omega)]
      by_cases hik : i = k
      · subst hik
        rw [update_eq,
          recBandAssign_unchanged f rec i (by omega) (rec + i) (by omega) (fun j hj => by omega),
          recBandAssign_unchanged f rec i (by omega) i (by omega) (fun j hj => by omega)]
      · rw [update_neq _ (rec + k) (rec + i) _ (by omega)]
        exact ih (by omega) i (by omega)

/-- **The joint readout band, at an abstract width.**  ∀ `dim`, ∀ band base, ∀ width. -/
theorem recBand_minusAt (dim c rec : Nat) : ∀ n, n ≤ rec →
    (∀ i, i < n → i < dim ∧ rec + i < dim ∧ i ≠ rec + i ∧ i ≠ c ∧ rec + i ≠ c) →
    ∀ f : Nat → Bool, (∀ i, i < n → f (rec + i) = false) →
      c_eval ((List.range n).foldl
      (fun acc k => Com.useq acc
      (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim k (rec + k))) Com.cskip)
          (minusAt dim c f * (minusAt dim c f)ᴴ)
        = minusAt dim c (recBandAssign f rec n)
            * (minusAt dim c (recBandAssign f rec n))ᴴ := by
  intro n
  induction n with
  | zero => intro _ _ f _; rfl
  | succ k ih =>
      intro hkr0 hw f hclear
      obtain ⟨hkd, hrkd, hkr, hkc, hrkc⟩ := hw k (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BaseCom.c_eval_useq,
        ih (by omega) (fun i hi => hw i (by omega)) f (fun i hi => hclear i (by omega))]
      show c_eval (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim k (rec + k)) _ = _
      -- The |0> contract, discharged cell by cell.  Slot `rec + k` is still clear when cell `k`
      -- runs: the earlier cells wrote slots `rec + j` for `j < k` and cleared qubits `j < k`, and
      -- `rec + k` is neither.  `recBandAssign_unchanged` is exactly that statement, and it already
      -- existed — the record migration is what made it load-bearing.
      have hslot : recBandAssign f rec k (rec + k) = false := by
        rw [recBandAssign_unchanged f rec k (by omega) (rec + k) (by omega)
              (fun i hi => by omega)]
        exact hclear k (by omega)
      rw [FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC,
        recCell_minusAt dim k (rec + k) c hkd hrkd hkr hkc hrkc _ hslot]
      rfl

/-! ## §6. The syntactic bridge: what the elaborated program lowers to -/

-- `lower_unrollAsc_eq` (the equational companion of `lower_unrollAsc`) lives in
-- `QParamSpec/LoweringDomain.lean`.

/-- A fold of conjugations is conjugation by the ascending product. -/
theorem c_eval_foldl_conj {dim : Nat} (cell : Nat → BaseCom dim) (mat : Nat → Square dim)
    (h : ∀ (k : Nat) (ρ : DensityMat dim), c_eval (cell k) ρ = mat k * ρ * (mat k)ᴴ) :
    ∀ (n : Nat) (ρ : DensityMat dim),
      c_eval ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) ρ
        = prodAsc mat n * ρ * (prodAsc mat n)ᴴ := by
  intro n
  induction n with
  | zero => intro ρ; show ρ = _; simp [prodAsc]
  | succ k ih =>
      intro ρ
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BaseCom.c_eval_useq, ih, h k, prodAsc_succ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-! ### The three elaborated bands, lowered equationally -/

/-- The `H` band, over an **arbitrary** gadget environment.

`djGenv` was never a real dependency of this proof — an `H` band contains no calls, so nothing
here can look a gadget up.  It was hardcoded only because this file had one environment.
`FormalRV/Examples/DJ/DJ.prog` parses to a different `GadgetEnv`, and without this generalisation
the corpus row would have had to copy the proof (`one-canonical-proof-path-no-second-rail`). -/
theorem hBand_lower_gen {dim : Nat} (genv : GadgetEnv) (env : VarEnv) (g : Nat) (nE : GExpr)
    (off : Nat) :
    (elabAt genv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (off + (0 + k))))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc_eq (fun k => by rw [FormalRV.QParam.elab_H]; rfl) _

/-- The `H` band `forRange i ∈ [0,n) (H i)`, at this file's environment. -/
theorem hBand_lower_eq {dim : Nat} (env : VarEnv) (g : Nat) (nE : GExpr) (off : Nat) :
    (elabAt djGenv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (off + (0 + k))))) Com.cskip) :=
  hBand_lower_gen djGenv env g nE off

/-- The DJ oracle `forRange i ∈ [0,n) (ite (testBit a i) (CX i n) skip)`. -/
theorem djOracle_lower_eq {dim : Nat} (env : VarEnv) (f : Nat) (nE aE : GExpr) (off : Nat) :
    (elabAt djGenv [] (f + 4) env
        (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc
            (if (aE.eval env []).testBit (0 + k)
             then Com.embedU (BaseUCom.CNOT (off + (0 + k)) (off + nE.eval env []))
             else Com.cskip)) Com.cskip) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines
  show ((elabAt djGenv [] (f + 1 + 1 + 1 + 1) env
      (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_call_idM djGenv [] (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt djGenv [] (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (aE.eval env [])) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env []))) Circ.skip))).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc_eq (fun k => by
    rw [FormalRV.QParam.elab_ite]
    by_cases hb : (aE.eval env []).testBit (0 + k)
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = true from by
        show Nat.testBit (aE.eval env []) (0 + k) = true
        exact hb]
      rw [ite_eq_left rfl, ite_eq_left hb, FormalRV.QParam.elab_CX]
      rfl
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = false from by
        show Nat.testBit (aE.eval env []) (0 + k) = false
        simpa using hb]
      rw [ite_eq_right (by simp), ite_eq_right hb, FormalRV.QParam.elab_skip]
      rfl) _

/-- The readout band, over an **arbitrary** gadget environment and an arbitrary record-base
expression.

`FormalRV/Examples/DJ/DJ.prog` needs both generalisations.  Its header is
`program dj[q: n + 1, c: n]` where this file's is `program[q: rec + n, c: n]`, and the parser bakes
the record base into the parsed term — so the corpus program measures into `(n + 1) + i` where this
one measures into `(rec + n) + i`.  See `CorpusDJ` §2: the two bodies are character-identical and
the two parses are still not the same term.

`hrb` is what the original's closing `rfl` was silently using: the base expression must not
mention the loop binder.  At `rec + n` and at `n + 1` alike it holds, but it is a real side
condition — a base that mentioned `i` would make the record index move with the cell. -/
theorem recordBand_lower_gen {dim : Nat} (genv : GadgetEnv) (env : VarEnv) (g : Nat) (rb : GExpr)
    (hrb : ∀ m : Nat, rb.eval (("i", m) :: env) [] = rb.eval env []) :
    (elabAt genv [] (g + 5) env
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (rb.add (.var "i"))))).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc
          (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim k (rb.eval env [] + k)))
          Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  rw [lower_unrollAsc_eq (cell := fun k =>
        FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim (0 + (0 + k))
          (rb.eval env [] + (0 + k))) (fun k => by
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    have hb : (rb.add (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval env [] + k) :: env) []
        = rb.eval env [] + ((GExpr.lit 0).eval env [] + k) := by
      show rb.eval (("i", (GExpr.lit 0).eval env [] + k) :: env) []
            + (GExpr.var "i").eval (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = _
      rw [hrb]
      rfl
    rw [hb]
    rfl) _]
  simp only [Nat.zero_add]
  rfl

/-- The joint readout band `forRange i ∈ [0,n) (mzInto i (rec+i))`, at offset `0`.
    Stated at DJ's own binder names: the record base `GExpr` must not mention the loop binder,
    and `"rec" ≠ "i"`, `"n" ≠ "i"` are what make that hold by `rfl` here.
    The base expression is `rec + n` (`djRecBase`), not `rec`. -/
theorem recordBand_lower_eq {dim : Nat} (env : VarEnv) (g : Nat) :
    (elabAt djGenv [] (g + 5) env
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i")
            (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc
          (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim k (djRecBase env + k)))
          Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  rw [lower_unrollAsc_eq (cell := fun k =>
        -- the qubit index carries the offset, the record index does not — that asymmetry is the
        -- lowering's, and writing `0 + …` on the record here would simply not be the emitted term.
        FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim (0 + (0 + k))
          (djRecBase env + (0 + k))) (fun k => by
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl) _]
  simp only [Nat.zero_add]
  rfl

/-! ### Normalised forms at DJ's own offset `0` -/

theorem hBand_lower_eq0 {dim : Nat} (env : VarEnv) (g : Nat) :
    (elabAt djGenv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip) := by
  rw [hBand_lower_eq env g (.var "n") 0]
  simp only [Nat.zero_add]
  rfl

theorem djOracle_lower_eq0 {dim : Nat} (env : VarEnv) (f : Nat) :
    (elabAt djGenv [] (f + 4) env
        (Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM)).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc
            (if (djA env).testBit k
             then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip) := by
  rw [djOracle_lower_eq env f (.var "n") (.var "a") 0]
  simp only [Nat.zero_add]
  rfl

/-! ## §7. The whole program: lowering, channel, and the Born read-off -/

/-- The six components of the lowered Deutsch–Jozsa program, at an abstract `dim` and `env`. -/
theorem djProg_lower_eq {dim : Nat} (env : VarEnv) :
    (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0
      = some (Com.useq
          ((List.range (djN env)).foldl
            (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
          (Com.useq (Com.embedU (BaseUCom.X (djN env)))
            (Com.useq (Com.embedU (BaseUCom.H (djN env)))
              (Com.useq
                ((List.range (djN env)).foldl
                  (fun acc k => Com.useq acc
                    (if (djA env).testBit k
                     then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip)
                (Com.useq
                  ((List.range (djN env)).foldl
                    (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
                  ((List.range (djN env)).foldl
                    (fun acc k => Com.useq acc
                    (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim k
                    (djRecBase env + k))) Com.cskip)))))) := by
  show ((elabAt djGenv [] 64 env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
        ⨾ Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom
    [] dim env 0) = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hX : (elabAt djGenv [] 62 env (Circ.X (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.X (djN env))) := by
    rw [FormalRV.QParam.elab_X]
    show some (Com.embedU (BaseUCom.X (0 + (GExpr.var "n").eval env []))) = _
    simp only [Nat.zero_add]
    rfl
  have hH : (elabAt djGenv [] 61 env (Circ.H (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.H (djN env))) := by
    rw [FormalRV.QParam.elab_H]
    show some (Com.embedU (BaseUCom.H (0 + (GExpr.var "n").eval env []))) = _
    simp only [Nat.zero_add]
    rfl
  exact FormalRV.QParamSpec.lower_seq_eq [] (hBand_lower_eq0 env 61)
    (FormalRV.QParamSpec.lower_seq_eq [] hX
      (FormalRV.QParamSpec.lower_seq_eq [] hH
        (FormalRV.QParamSpec.lower_seq_eq [] (djOracle_lower_eq0 env 56)
          (FormalRV.QParamSpec.lower_seq_eq [] (hBand_lower_eq0 env 57)
            (recordBand_lower_eq env 54)))))

/-- `X n` then `H n` on the all-zero state prepares `|−⟩` on the target. -/
theorem xh_prepares_minus (dim n : Nat) (hn : n < dim) (f : Nat → Bool) (hf : f n = false) :
    uc_eval (BaseUCom.H n : BaseUCom dim) * (uc_eval (BaseUCom.X n : BaseUCom dim)
        * f_to_vec dim f) = minusAt dim n f := by
  rw [f_to_vec_X_uc_eval dim n hn, hf, f_to_vec_H_uc_eval dim n hn, update_eq, update_idem,
    update_idem]
  simp only [Bool.not_false, ite_true]
  rfl

/-- **The front.**  Every `H`, the `X`, and the whole oracle, on `|0…0⟩`, at abstract `n`
    and abstract secret `a` — and the result is a `|−⟩` on the target with the secret written on
    the input band.

    No `2ⁿ`-term sum is written anywhere: the oracle is collapsed to the `Z`-product by
    `oracle_eq_zprod` at the operator level, and the two `H` bands then meet it as
    `H · Z^{aᵢ} · H = X^{aᵢ}` per wire. -/
theorem dj_front_vector (dim n a : Nat) (hn : n < dim) :
    prodAsc (hMat dim) n *
      (prodAsc (oMat dim a n) n *
        (uc_eval (BaseUCom.H n : BaseUCom dim) *
          (uc_eval (BaseUCom.X n : BaseUCom dim) *
            (prodAsc (hMat dim) n * f_to_vec dim (fun _ => false)))))
      = minusAt dim n (bandAssign a (fun _ => false) n) := by
  have hBX : prodAsc (hMat dim) n * uc_eval (BaseUCom.X n : BaseUCom dim)
      = uc_eval (BaseUCom.X n : BaseUCom dim) * prodAsc (hMat dim) n :=
    prodAsc_comm _ _ n (fun j hj => pad_u_disjoint_comm' dim j n _ _ (by omega))
  have hBH : prodAsc (hMat dim) n * uc_eval (BaseUCom.H n : BaseUCom dim)
      = uc_eval (BaseUCom.H n : BaseUCom dim) * prodAsc (hMat dim) n :=
    prodAsc_comm _ _ n (fun j hj => pad_u_disjoint_comm' dim j n _ _ (by omega))
  have hBP : prodAsc (hMat dim) n * minusProj n dim
      = minusProj n dim * prodAsc (hMat dim) n :=
    prodAsc_comm _ _ n (fun j hj => pad_comm_minusProj dim j n (by omega) _)
  -- move the first band out past `X n` and `H n` (disjoint wires)
  rw [← Matrix.mul_assoc (uc_eval (BaseUCom.X n : BaseUCom dim)), ← hBX, Matrix.mul_assoc,
    ← Matrix.mul_assoc (uc_eval (BaseUCom.H n : BaseUCom dim)), ← hBH, Matrix.mul_assoc,
    xh_prepares_minus dim n hn _ rfl]
  -- insert the `|−⟩` projector, collapse the oracle, then apply the sandwich
  have hins : prodAsc (hMat dim) n * minusAt dim n (fun _ => false)
      = minusProj n dim * (prodAsc (hMat dim) n * minusAt dim n (fun _ => false)) := by
    conv_lhs => rw [← minusProj_minusAt dim n hn (fun _ => false)]
    rw [← Matrix.mul_assoc, hBP, Matrix.mul_assoc]
  rw [show prodAsc (oMat dim a n) n
        * (prodAsc (hMat dim) n * minusAt dim n (fun _ => false))
      = prodAsc (zMat dim a) n * (prodAsc (hMat dim) n * minusAt dim n (fun _ => false)) from by
    conv_lhs => rw [hins]
    conv_rhs => rw [hins]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      oracle_eq_zprod dim a n hn n (fun k hk => ⟨by omega, by omega⟩)]
    simp only [Matrix.mul_assoc]]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hband_sandwich dim a n (by omega),
    xprod_minusAt dim a n n (fun k hk => ⟨by omega, by omega⟩)]

/-! ## §8. `S_holds` -/

/-- The final basis assignment: the secret's low `n` bits, moved onto the record band.
    The band base is `djRecBase env`; `recBandAssign` still takes it as a parameter. -/
def djFinal (env : VarEnv) : Nat → Bool :=
  recBandAssign (bandAssign (djA env) (fun _ => false) (djN env)) (djRecBase env) (djN env)

/-- **The whole channel, over the lowered form and an arbitrary record base.**

`dj_channel` below reads as though it depends on `djGenv`/`djProg`, but the dependency is one
rewrite: `djProg_lower_eq` turns `hC` into the explicit six-component `Com`, and every step after
that is about that `Com` alone.  Stated here over the lowered form directly, so a program that
lowers to the same shape at a different record base gets the same theorem —
`FormalRV/Examples/DJ/DJ.prog` is exactly that program, with base `n + 1` where this file has
`rec + n` (`CorpusDJ` §2).

The hypotheses are the numeric content of `dj_W`, nothing more: the band is non-empty, the target
wire fits, the record band sits strictly above the data band, and it fits.  `djN env < rb` must be
strict — at `rb = djN env` the first record slot is the `|−⟩` wire and `recBand_minusAt`'s
`rec + i ≠ c` fails at `i = 0`. -/
theorem dj_channel_lowered (dim : Nat) (env : VarEnv) (rb : Nat)
    (hn : 0 < djN env) (hnd : djN env + 1 ≤ dim)
    (hlt : djN env < rb) (hfit : rb + djN env ≤ dim) :
    c_eval (Com.useq
        ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
        (Com.useq (Com.embedU (BaseUCom.X (djN env)))
          (Com.useq (Com.embedU (BaseUCom.H (djN env)))
            (Com.useq
              ((List.range (djN env)).foldl
                (fun acc k => Com.useq acc
                  (if (djA env).testBit k
                   then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip)
              (Com.useq
                ((List.range (djN env)).foldl
                  (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
                ((List.range (djN env)).foldl
                  (fun acc k => Com.useq acc
                  (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim k (rb + k)))
                  Com.cskip))))))
      (pureOf dim (fun _ => false))
      = minusAt dim (djN env)
          (recBandAssign (bandAssign (djA env) (fun _ => false) (djN env)) rb (djN env))
        * (minusAt dim (djN env)
            (recBandAssign (bandAssign (djA env) (fun _ => false) (djN env)) rb (djN env)))ᴴ := by
  have hnlt : djN env < dim := by omega
  have hHB : ∀ ρ : DensityMat dim,
      c_eval ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip) ρ
        = prodAsc (hMat dim) (djN env) * ρ * (prodAsc (hMat dim) (djN env))ᴴ :=
    c_eval_foldl_conj _ (hMat dim) (fun _ _ => rfl) (djN env)
  have hOR : ∀ ρ : DensityMat dim,
      c_eval ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc
            (if (djA env).testBit k
             then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip) ρ
        = prodAsc (oMat dim (djA env) (djN env)) (djN env) * ρ
            * (prodAsc (oMat dim (djA env) (djN env)) (djN env))ᴴ := by
    refine c_eval_foldl_conj _ (oMat dim (djA env) (djN env)) (fun k ρ => ?_) (djN env)
    unfold oMat
    by_cases hb : (djA env).testBit k
    · rw [ite_eq_left hb, ite_eq_left hb]; rfl
    · rw [ite_eq_right hb, ite_eq_right hb]; show ρ = _; simp
  simp only [BaseCom.c_eval_useq, BaseCom.c_eval_embedU]
  -- every rewrite is given its arguments explicitly: the chain is nested five deep and `rw`
  -- otherwise fires outside-in, on the wrong band.
  set v0 := f_to_vec dim (fun _ => false) with hv0
  set B := prodAsc (hMat dim) (djN env) with hB
  set O := prodAsc (oMat dim (djA env) (djN env)) (djN env) with hO
  set Xn := uc_eval (BaseUCom.X (djN env) : BaseUCom dim) with hXn
  set Hn := uc_eval (BaseUCom.H (djN env) : BaseUCom dim) with hHn
  rw [show pureOf dim (fun _ => false) = v0 * v0ᴴ from rfl,
    hHB (v0 * v0ᴴ), conj_outer_product B v0,
    conj_outer_product Xn (B * v0),
    conj_outer_product Hn (Xn * (B * v0)),
    hOR ((Hn * (Xn * (B * v0))) * (Hn * (Xn * (B * v0)))ᴴ),
    conj_outer_product O (Hn * (Xn * (B * v0))),
    hHB ((O * (Hn * (Xn * (B * v0)))) * (O * (Hn * (Xn * (B * v0))))ᴴ),
    conj_outer_product B (O * (Hn * (Xn * (B * v0)))),
    dj_front_vector dim (djN env) (djA env) hnlt]
  -- The record band is clear when the readout starts, and it has to be said.  The state
  -- reaching the band is `minusAt dim n (bandAssign a (fun _ => false) n)`, and `bandAssign` only
  -- touches wires `< n`; with `n < rb` every slot `rb + i` is still `false`.
  exact recBand_minusAt dim (djN env) rb (djN env) (by omega)
    (fun i hi => ⟨by omega, by omega, by omega, by omega, by omega⟩) _
    (fun i hi => by simp [bandAssign]; omega)

/-- **The whole channel, at abstract `dim`, `n`, `a`, `rec`** — this file's program, as the
    lowered-form theorem at its own record base.  `djFinal` is
    `recBandAssign (bandAssign …) (djRecBase env) (djN env)` by definition, so nothing adapts. -/
theorem dj_channel (dim : Nat) (env : VarEnv) (hw : dj_W dim env) (C : BaseCom dim)
    (hC : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C) :
    c_eval C (pureOf dim (fun _ => false))
      = minusAt dim (djN env) (djFinal env) * (minusAt dim (djN env) (djFinal env))ᴴ := by
  obtain ⟨hn, hnd, hrd, hnr, _ha⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  rw [djProg_lower_eq (dim := dim) env] at hC
  have hCe := Option.some_inj.mp hC
  subst hCe
  exact dj_channel_lowered dim env (djRecBase env) hn hnd (by omega) (by omega)

/-- The record band reads the secret's bits. -/
theorem djFinal_rec (dim : Nat) (env : VarEnv) (hw : dj_W dim env) (i : Nat) (hi : i < djN env) :
    djFinal env (djRecBase env + i) = (djA env).testBit i := by
  obtain ⟨hn, hnd, hrd, hnr, _⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  rw [djFinal, recBandAssign_rec _ _ (djN env) (by omega) i hi]
  have h1 : bandAssign (djA env) (fun _ => false) (djN env) (djRecBase env + i) = false := by
    simp only [bandAssign]
    rw [ite_eq_right (by omega)]
  have h2 : bandAssign (djA env) (fun _ => false) (djN env) i = (djA env).testBit i := by
    simp only [bandAssign]
    rw [ite_eq_left hi]
    simp
  rw [h1, h2, Bool.false_xor]

/-- **Discharged — `DJObligations.S_holds`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted
    point: the record band reads all-zero with probability `1` when the secret is `0`, and with
    probability `0` otherwise. -/
theorem dj_S_holds (dim : Nat) (env : VarEnv) (hw : dj_W dim env) (C : BaseCom dim)
    (hC : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C) :
    dj_S dim env C := by
  have hw' := hw
  obtain ⟨hn, hnd, hrd, hnr, ha⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  show probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env) (djN env) = _
  rw [dj_channel dim env hw' C hC,
    probAllRecordsZero_minusAt dim (djRecBase env) (djN env) (djN env) (by omega)
      (fun i hi => by omega) (fun i hi => by omega)]
  have hcond : ((List.range (djN env)).all (fun i => ! djFinal env (djRecBase env + i)) = true)
      ↔ djA env = 0 := by
    constructor
    · intro hall
      by_contra h0
      obtain ⟨j, hj, hbj⟩ := djF_exists_set_bit (djA env) (djN env) h0 ha
      have := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
      rw [djFinal_rec dim env hw' j hj, hbj] at this
      exact Bool.noConfusion this
    · intro h0
      refine List.all_eq_true.mpr (fun j hj => ?_)
      rw [djFinal_rec dim env hw' j (List.mem_range.mp hj), h0]
      simp
  by_cases h0 : djA env = 0
  · rw [ite_eq_left (hcond.mpr h0), ite_eq_left h0]
  · rw [ite_eq_right (fun hc => h0 (hcond.mp hc)), ite_eq_right h0]

#verify_clean FormalRV.Examples.DJ.Spec.prodAsc_comm
#verify_clean FormalRV.Examples.DJ.Spec.hMat_comm
#verify_clean FormalRV.Examples.DJ.Spec.hMat_comm_zMat
#verify_clean FormalRV.Examples.DJ.Spec.zMat_comm_hMat
#verify_clean FormalRV.Examples.DJ.Spec.hzh_one
#verify_clean FormalRV.Examples.DJ.Spec.hband_sandwich
#verify_clean FormalRV.Examples.DJ.Spec.oracle_eq_zprod
#verify_clean FormalRV.Examples.DJ.Spec.bandAssign_zero
#verify_clean FormalRV.Examples.DJ.Spec.xprod_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.recBandAssign_unchanged
#verify_clean FormalRV.Examples.DJ.Spec.recBandAssign_input
#verify_clean FormalRV.Examples.DJ.Spec.recBandAssign_rec
#verify_clean FormalRV.Examples.DJ.Spec.recBand_minusAt
#verify_clean FormalRV.QParamSpec.lower_unrollAsc_eq
#verify_clean FormalRV.Examples.DJ.Spec.c_eval_foldl_conj
#verify_clean FormalRV.Examples.DJ.Spec.hBand_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.recordBand_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.hBand_lower_eq0
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_lower_eq0
#verify_clean FormalRV.Examples.DJ.Spec.djProg_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.xh_prepares_minus
#verify_clean FormalRV.Examples.DJ.Spec.dj_front_vector
#verify_clean FormalRV.Examples.DJ.Spec.dj_channel
#verify_clean FormalRV.Examples.DJ.Spec.djFinal_rec
#verify_clean FormalRV.Examples.DJ.Spec.dj_S_holds


/-! ### §12.7 `A_holds`, `N_moves_holds`, and the bundle — eight of nine

Both fall out of `§12.6`'s channel: `A` is three projector facts about
`minusAt dim n (djFinal env)`, and `N_moves` is `S_holds` instantiated at the two demo environments
plus the `CB ≠ CC` conjunct (which `S` does not imply, and which is what makes `N` a guard rather
than a corollary).
-/

/-- A `Z`-basis projector on the `|−⟩` wire keeps half the amplitude — it is not the identity. -/
theorem proj_minusAt_own (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    BaseUCom.proj c dim false * minusAt dim c f
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f c false) := by
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    proj_false_on_f_to_vec dim c hc, update_eq]
  simp

/-- …and the surviving weight is exactly `1/2`, not `1`. -/
theorem trace_half (dim : Nat) (g : Nat → Bool) :
    Matrix.trace (((Real.sqrt 2 / 2 : ℂ) • f_to_vec dim g)
        * ((Real.sqrt 2 / 2 : ℂ) • f_to_vec dim g)ᴴ) = 1 / 2 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    show Matrix.trace (f_to_vec dim g * (f_to_vec dim g)ᴴ) = 1 from
      FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf dim g,
    FormalRV.Shor.MeasuredANDUncompute.star_sqrt2_half, mul_one, sqrt2_div2_sq]

/-- **Discharged — `DJObligations.A_holds`.**  All three clauses, ∀ `dim`, ∀ `env`. -/
theorem dj_A_holds (dim : Nat) (env : VarEnv) (hw : dj_W dim env) : dj_A dim env := by
  have hw' := hw
  obtain ⟨hn, hnd, hrd, hnr, _ha⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  have hnlt : djN env < dim := by omega
  intro C hC
  rw [dj_channel dim env hw' C hC]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · -- A1: every input wire is back in |0⟩
    rw [conj_outer_product (BaseUCom.proj i dim false) (minusAt dim (djN env) (djFinal env)),
      proj_minusAt dim i (djN env) (by omega) (by omega) false (djFinal env),
      ite_eq_left (by
        show djFinal env i = false
        exact recBandAssign_input _ _ (djN env) (by omega) i hi)]
  · -- A2: the target is in |−⟩
    rw [conj_outer_product (minusProj (djN env) dim) (minusAt dim (djN env) (djFinal env)),
      minusProj_minusAt dim (djN env) hnlt]
  · -- A3: …and it is not in |0⟩
    intro heq
    rw [conj_outer_product (BaseUCom.proj (djN env) dim false)
        (minusAt dim (djN env) (djFinal env)),
      proj_minusAt_own dim (djN env) hnlt (djFinal env)] at heq
    have h2 := trace_half dim (update (djFinal env) (djN env) false)
    rw [heq, trace_minusAt dim (djN env) hnlt (djFinal env)] at h2
    norm_num at h2

/-- **Discharged — `DJObligations.N_moves_holds`.** -/
theorem dj_N_moves_holds : dj_N_moves := by
  refine ⟨_, _, djProg_lower_eq (dim := 10) djEnvBalanced,
    djProg_lower_eq (dim := 10) djEnvConstant, ?_, ?_, ?_⟩
  · have hS := dj_S_holds 10 djEnvBalanced dj_W_is_satisfiable.1 _
      (djProg_lower_eq (dim := 10) djEnvBalanced)
    rw [dj_S, show djRecBase djEnvBalanced = 7 from rfl, show djN djEnvBalanced = 3 from rfl,
      show djA djEnvBalanced = 1 from rfl] at hS
    simpa using! hS
  · have hS := dj_S_holds 10 djEnvConstant dj_W_is_satisfiable.2 _
      (djProg_lower_eq (dim := 10) djEnvConstant)
    rw [dj_S, show djRecBase djEnvConstant = 7 from rfl, show djN djEnvConstant = 3 from rfl,
      show djA djEnvConstant = 0 from rfl] at hS
    simpa using! hS
  · -- the two demos are different lowered programs: the balanced one carries one more
    -- operation, namely the single oracle `CNOT` that `a = 1` emits and `a = 0` does not
    intro h
    have hc : (21 : Nat) = 20 := congrArg (comOps (dim := 10)) h
    omega

/-- **The bundle, modulo one field.**  Eight of the nine `DJObligations` are now theorems;
    `R_depth_holds` is the only hypothesis left, and it is the ASAP-scheduler line — a resource
    obligation on the independent path, with no semantic content.

    ⇒ `djSpec (djObligations_of_R_depth h)` is a `GadgetSpec` for Deutsch–Jozsa under exactly that
    one assumption, so every §8 payoff theorem (`djSpec_S_on_the_circuit`, `djSpec_R_at_every_env`,
    `dj_decides_constancy`) now says something about the circuit and not only about a hypothesis. -/
theorem djObligations_of_R_depth (h : dj_R_depth) : DJObligations where
  lowers          := dj_lowers_holds
  loopsLive       := dj_loopsLive_holds
  loopsLiveSource := dj_loopsLiveSource_holds
  S_holds         := dj_S_holds
  A_holds         := dj_A_holds
  R_holds         := dj_R_holds
  R_depth_holds   := h
  N_moves_holds   := dj_N_moves_holds
  N_refuted       := dj_N_refuted_holds

/-- **The payoff, now about the circuit.**  Under `dj_R_depth` alone: at every `W`-admitted
    parameter point the elaboration of `FormalRV.QParamSpec.Programs.dj` lowers, does at least one
    operation, and its record band reads all-zero with probability `1` iff `f_a` is constant — with
    one oracle query.  ∀ `dim`, ∀ `n`, ∀ `a`, ∀ `rec`. -/
theorem dj_decides_constancy_of_R_depth (h : dj_R_depth) (dim : Nat) (env : VarEnv)
    (hw : dj_W dim env) :
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < comOps C
        ∧ (probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env)
              (djN env) = 1
            ↔ ∀ x, djF (djN env) (djA env) x = false) := by
  obtain ⟨C, hC, hops⟩ := dj_lowers_holds dim env hw
  exact ⟨C, hC, hops, dj_decides_constancy (djObligations_of_R_depth h) dim env hw C hC⟩

#verify_clean FormalRV.Examples.DJ.Spec.proj_minusAt_own
#verify_clean FormalRV.Examples.DJ.Spec.trace_half
#verify_clean FormalRV.Examples.DJ.Spec.dj_A_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_N_moves_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_decides_constancy_of_R_depth

end FormalRV.Examples.DJ.Spec
