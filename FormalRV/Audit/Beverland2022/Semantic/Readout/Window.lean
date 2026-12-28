import FormalRV.Audit.Beverland2022.Semantic.Readout.Preservation
import FormalRV.Audit.Beverland2022.Semantic.Readout.RecycledCell

/-!
# The complete parsed Beverland readout window

The actual inner loop has an exact finite outcome-word channel on arbitrary coherent
spectator pairs. Its coefficients compose the verified feedback/Hadamard cells, including
windows crossing the boundary between exponent registers. Its explicit output labels retain
previous records and all inactive wires, write each new outcome, and reset the active wires.
A linear-family corollary allows different prior classical histories on different branches.

The source connection includes the final partial window. Initial history and fresh records
are explicit state conditions; this module does not yet compose the surrounding arithmetic
and reload operations or establish the whole factoring distribution and error bound.
-/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisAsc FormalRV.QParamSpec.BasisAdaptiveReadout
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open FormalRV.QParamSpec.Hoare
open GEFullStatePilot GEWordContract GERunway
open scoped BigOperators

/-- The entire inner readout loop, projected from the parsed recycled source. -/
def bvReadoutWindow : Option Circ := do
  let d ← bvGadgets.find? (fun d => d.name == "bvRecycled")
  match d.body with
  | .seq _ (.seq _ (.seq _ (.forRange _ _ _ (.seq _ (.seq _ readout))))) =>
      some readout
  | _ => none

theorem beverland_readout_window_present :
    bvReadoutWindow = some (.forRange "i" (.lit 0)
      (.ifLt (.lit 5) (.sub (.add (.var "nA") (.var "ehL"))
        (.mul (.var "m") (.lit 5))) (.lit 5)
        (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.lit 5))))
      (bvReadoutCell.getD .skip)) := rfl

/-- The exact lowered sequence of feedback, measurement, and reset cells. -/
noncomputable def bvWindowCom (dim eb R j nA n : Nat) : BaseCom dim :=
  ascCom dim (fun k ↦ Com.useq (bvFeedbackCom dim (eb + k) R (j + k) ((j + k) % nA))
    (Com.useq (Com.embedU (BaseUCom.H (eb + k)))
      (Com.useq (writeCell dim (eb + k) (R + j + k))
        (writeCell dim (R + j + k) (eb + k))))) n

theorem beverland_readout_window_lower (dim : Nat) (aenv : ArrEnv)
    (env : VarEnv) (off : Nat) :
    let eb := off + (GExpr.var "expWire").eval env aenv
    let R := (GExpr.add (.var "cb") (.var "readBase")).eval env aenv
    let j := (GExpr.mul (.var "m") (.lit 5)).eval env aenv
    let nA := (GExpr.var "nA").eval env aenv
    let ell := (GExpr.var "ehL").eval env aenv
    bvReadoutWindow.bind (fun body ↦ body.toBaseCom aenv dim env off) =
      some (bvWindowCom dim eb R j nA (min 5 (nA + ell - j))) := by
  dsimp only
  rw [beverland_readout_window_present]
  dsimp only [Option.bind_some]
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_fixed
    dim aenv env off _ _ _ _
    (bvWindowCom dim (off + (GExpr.var "expWire").eval env aenv)
      ((GExpr.add (.var "cb") (.var "readBase")).eval env aenv)
      ((GExpr.mul (.var "m") (.lit 5)).eval env aenv)
      ((GExpr.var "nA").eval env aenv)) _ rfl (fun _ ↦ rfl)]
  · congr 2
    simp only [nexpr_eval, Nat.sub_zero]
    exact (min_def_lt _ _).symm
  · intro k
    have h := beverland_readout_cell_lower dim aenv (("i", 0 + k) :: env) off
    rw [beverland_readout_cell_present] at h
    simpa only [beverland_readout_cell_present, Option.getD_some, Option.bind_some,
      nexpr_eval, Nat.zero_add, Nat.add_assoc] using! h

/-- Explicit outcome labels use the shared band-write operation: the active recycled
wires are cleared and the corresponding absolute records receive the outcome word. -/
def bvWindowLabel (eb R j n p : Nat) (f : Nat → Bool) : Nat → Bool :=
  writeBits (strideWires eb 1 n) 0 (writeBits (strideWires (R + j) 1 n) p f)

theorem beverland_window_label_bit (eb R j n p : Nat) (f : Nat → Bool) (q : Nat) :
    bvWindowLabel eb R j n p f q =
      if eb ≤ q ∧ q < eb + n then false
      else if R + j ≤ q ∧ q < R + j + n then p.testBit (q - (R + j)) else f q := by
  unfold bvWindowLabel
  by_cases hq : eb ≤ q ∧ q < eb + n
  · rw [ite_eq_left hq]
    have h := writeBits_stride_at eb 1 0 (by omega) n
      (writeBits (strideWires (R + j) 1 n) p f) (q - eb) (by omega)
    simpa only [Nat.one_mul, Nat.add_sub_of_le hq.1, Nat.zero_testBit] using! h
  · rw [ite_eq_right hq, writeBits_stride_off eb 1 0 n _ q (by
      intro i hi; simp only [Nat.one_mul]; omega)]
    by_cases hr : R + j ≤ q ∧ q < R + j + n
    · rw [ite_eq_left hr]
      have h := writeBits_stride_at (R + j) 1 p (by omega) n f
        (q - (R + j)) (by omega)
      simpa only [Nat.one_mul, Nat.add_sub_of_le hr.1] using! h
    · rw [ite_eq_right hr, writeBits_stride_off (R + j) 1 p n f q (by
        intro i hi; simp only [Nat.one_mul]; omega)]

theorem beverland_window_label_zero (eb R j p : Nat) (f : Nat → Bool) :
    bvWindowLabel eb R j 0 p f = f := rfl

/-- Appending one recorded outcome agrees with the actual two writes in the cell. -/
theorem beverland_window_label_succ (eb R j n p : Nat) (hp : p < 2 ^ n)
    (hsep : eb + n + 1 ≤ R) (f : Nat → Bool) (b : Bool) :
    update (update (bvWindowLabel eb R j n p f) (R + j + n) b) (eb + n) false =
      bvWindowLabel eb R j (n + 1) (2 ^ n * (if b then 1 else 0) + p) f := by
  funext q
  simp only [beverland_window_label_bit, update, Nat.testBit_two_pow_mul_add _ hp]
  by_cases hq : q = eb + n
  · subst q
    simp only [ite_true]
    rw [ite_eq_left (by omega)]
  · rw [ite_eq_right hq]
    by_cases hr : q = R + j + n
    · subst q
      simp only [ite_true]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hd : R + j + n - (R + j) = n := by omega
      simp only [hd, lt_self_iff_false, ite_false, Nat.sub_self]
      cases b <;> rfl
    · rw [ite_eq_right hr]
      by_cases hlow : eb ≤ q ∧ q < eb + n
      · have hlow' : eb ≤ q ∧ q < eb + (n + 1) := by omega
        rw [ite_eq_left hlow, ite_eq_left hlow']
      · have hlow' : ¬ (eb ≤ q ∧ q < eb + (n + 1)) := by omega
        rw [ite_eq_right hlow, ite_eq_right hlow']
        by_cases hrec : R + j ≤ q ∧ q < R + j + n
        · have hrec' : R + j ≤ q ∧ q < R + j + (n + 1) := by omega
          rw [ite_eq_left hrec, ite_eq_left hrec', ite_eq_left (by omega)]
        · have hrec' : ¬ (R + j ≤ q ∧ q < R + j + (n + 1)) := by omega
          rw [ite_eq_right hrec, ite_eq_right hrec']

/-- All earlier history, including earlier windows, is retained in the global outcome
word. A register crossing is handled later by selecting its source-defined suffix. -/
theorem beverland_window_label_history (eb R j n p h : Nat) (hh : h < 2 ^ j)
    (hsep : eb + n ≤ R) (f : Nat → Bool)
    (hf : ∀ t < j, f (R + t) = h.testBit t) :
    ∀ t < j + n,
      bvWindowLabel eb R j n p f (R + t) = (2 ^ j * p + h).testBit t := by
  intro t ht
  rw [beverland_window_label_bit, ite_eq_right (by omega), Nat.testBit_two_pow_mul_add _ hh]
  by_cases hj : t < j
  · rw [ite_eq_right (by omega), ite_eq_left hj, hf t hj]
  · rw [ite_eq_left (by omega), ite_eq_right hj]
    congr 1
    omega

/-- Pair coefficients for the recorded outcome word. Each factor is the already
verified adaptive stage coefficient; the source modulus selects the current register. -/
noncomputable def bvWindowWeight (eb j nA h : Nat) (f g : Nat → Bool) : Nat → Nat → ℂ
  | 0, _ => 1
  | k + 1, p =>
      let r := p % 2 ^ k
      let u := (j + k) % nA
      let phase := bvFeedbackPhase u ((2 ^ j * r + h) >>> (j + k - u))
      bvWindowWeight eb j nA h f g k r *
        (stage phase (p.testBit k) (f (eb + k)) *
          star (stage phase (p.testBit k) (g (eb + k))) / 2)

theorem beverland_window_weight_succ (eb j nA h n p : Nat) (hp : p < 2 ^ n)
    (f g : Nat → Bool) (b : Bool) :
    bvWindowWeight eb j nA h f g (n + 1) (2 ^ n * (if b then 1 else 0) + p) =
      bvWindowWeight eb j nA h f g n p *
        (stage (bvFeedbackPhase ((j + n) % nA)
          ((2 ^ j * p + h) >>> (j + n - (j + n) % nA))) b (f (eb + n)) *
          star (stage (bvFeedbackPhase ((j + n) % nA)
            ((2 ^ j * p + h) >>> (j + n - (j + n) % nA))) b (g (eb + n))) / 2) := by
  have hmod : (2 ^ n * (if b then 1 else 0) + p) % 2 ^ n = p := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]
  have hbit : (2 ^ n * (if b then 1 else 0) + p).testBit n = b := by
    rw [Nat.testBit_two_pow_mul_add _ hp]
    cases b <;> simp
  simp only [bvWindowWeight, hmod, hbit]

/-- The generic cell contract is instantiated at the actual source's window index. -/
theorem beverland_window_cell_channel (dim eb R m nA k h : Nat)
    (hq : eb + k < dim) (hr : R + m * 5 + k < dim)
    (hqr : eb + k ≠ R + m * 5 + k) (f g : Nat → Bool)
    (hfr : f (R + m * 5 + k) = false) (hgr : g (R + m * 5 + k) = false)
    (hf : ∀ t < (m * 5 + k) % nA,
      f (R + (m * 5 + k - (m * 5 + k) % nA) + t) = h.testBit t)
    (hg : ∀ t < (m * 5 + k) % nA,
      g (R + (m * 5 + k - (m * 5 + k) % nA) + t) = h.testBit t) :
    c_eval (Com.useq (bvFeedbackCom dim (eb + k) R (m * 5 + k) ((m * 5 + k) % nA))
      (Com.useq (Com.embedU (BaseUCom.H (eb + k)))
        (Com.useq (writeCell dim (eb + k) (R + m * 5 + k))
          (writeCell dim (R + m * 5 + k) (eb + k))))) (outerOf dim f g) =
      (stage (bvFeedbackPhase ((m * 5 + k) % nA) h) false (f (eb + k)) *
        star (stage (bvFeedbackPhase ((m * 5 + k) % nA) h) false (g (eb + k))) / 2) •
        outerOf dim (update (update f (R + m * 5 + k) false) (eb + k) false)
          (update (update g (R + m * 5 + k) false) (eb + k) false) +
      (stage (bvFeedbackPhase ((m * 5 + k) % nA) h) true (f (eb + k)) *
        star (stage (bvFeedbackPhase ((m * 5 + k) % nA) h) true (g (eb + k))) / 2) •
        outerOf dim (update (update f (R + m * 5 + k) true) (eb + k) false)
          (update (update g (R + m * 5 + k) true) (eb + k) false) := by
  let env : VarEnv := [("expWire", eb), ("i", k), ("cb", R), ("readBase", 0),
    ("m", m), ("nA", nA)]
  let aenv : ArrEnv := []
  obtain ⟨C, hC, hc⟩ := beverland_readout_cell_branch dim aenv env 0
    (eb + k) R (m * 5 + k) ((m * 5 + k) % nA) h
    (by simp [env, nexpr_eval]) (by simp [env, nexpr_eval])
    (by simp [env, nexpr_eval]) (by simp [env, nexpr_eval])
    hq (by omega) (by omega) f g (by simpa [Nat.add_assoc] using! hfr)
    (by simpa [Nat.add_assoc] using! hgr) hf hg
  have hl := beverland_readout_cell_lower dim aenv env 0
  have he := Option.some.inj (hC.symm.trans hl)
  subst C
  simpa [env, nexpr_eval, Nat.add_assoc] using! hc

/-- The actual complete readout loop has one branch for each recorded outcome word.
The formula retains arbitrary coherent spectator pairs and every previous record,
and clears exactly the active recycled wires. The source modulus handles a window
that crosses from the first exponent register to the second. -/
theorem beverland_window_channel (dim eb R m nA h : Nat)
    (hsep : eb + 5 ≤ R) (hq : eb + 5 ≤ dim) (hh : h < 2 ^ (m * 5))
    (f g : Nat → Bool)
    (hf : ∀ t < m * 5, f (R + t) = h.testBit t)
    (hg : ∀ t < m * 5, g (R + t) = h.testBit t) :
    ∀ n ≤ 5, R + m * 5 + n ≤ dim →
      (∀ k < n, f (R + m * 5 + k) = false) →
      (∀ k < n, g (R + m * 5 + k) = false) →
      c_eval (bvWindowCom dim eb R (m * 5) nA n) (outerOf dim f g) =
        ∑ p ∈ Finset.range (2 ^ n), bvWindowWeight eb (m * 5) nA h f g n p •
          outerOf dim (bvWindowLabel eb R (m * 5) n p f)
            (bvWindowLabel eb R (m * 5) n p g) := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _
      simp [bvWindowCom, ascCom, bvWindowWeight, beverland_window_label_zero]
  | succ n ih =>
      intro hn hfit hfr hgr
      have hn5 : n < 5 := by omega
      rw [bvWindowCom, ascCom_succ, c_eval_useq]
      change c_eval _ (c_eval (bvWindowCom dim eb R (m * 5) nA n) _) = _
      rw [ih (by omega) (by omega) (fun k hk ↦ hfr k (by omega))
        (fun k hk ↦ hgr k (by omega)), c_eval_finset_sum, sum_range_pow_succ_high]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.mem_range.mp hp
      let hist := (2 ^ (m * 5) * p + h) >>>
        (m * 5 + n - (m * 5 + n) % nA)
      have hhist (v : Nat → Bool)
          (hv : ∀ t < m * 5, v (R + t) = h.testBit t) :
          ∀ t < (m * 5 + n) % nA,
            bvWindowLabel eb R (m * 5) n p v
              (R + (m * 5 + n - (m * 5 + n) % nA) + t) = hist.testBit t := by
        intro t ht
        have hmod := Nat.mod_le (m * 5 + n) nA
        dsimp only [hist]
        rw [Nat.testBit_shiftRight]
        have hb := beverland_window_label_history eb R (m * 5) n p h hh
          (by omega) v hv (m * 5 + n - (m * 5 + n) % nA + t) (by omega)
        simpa only [Nat.add_assoc] using! hb
      have hnext (v : Nat → Bool) :
          bvWindowLabel eb R (m * 5) n p v (eb + n) = v (eb + n) := by
        rw [beverland_window_label_bit, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hfresh (v : Nat → Bool) :
          bvWindowLabel eb R (m * 5) n p v (R + m * 5 + n) =
            v (R + m * 5 + n) := by
        rw [beverland_window_label_bit, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [c_eval_smul, beverland_window_cell_channel dim eb R m nA n hist
        (lt_of_lt_of_le (by omega : eb + n < eb + 5) hq) (by omega) (by omega) _ _
        ((hfresh f).trans (hfr n (by omega)))
        ((hfresh g).trans (hgr n (by omega))) (hhist f hf) (hhist g hg),
        smul_add, smul_smul, smul_smul]
      have hlabel (v : Nat → Bool) (b : Bool) :=
        beverland_window_label_succ eb R (m * 5) n p hp' (by omega) v b
      have hw (b : Bool) := beverland_window_weight_succ eb (m * 5) nA h n p hp' f g b
      simp only [hnext]
      rw [hlabel f false, hlabel g false, hlabel f true, hlabel g true,
        ← hw false, ← hw true]
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.mul_zero, Nat.zero_add,
        Nat.mul_one]

/-- Linearity permits a different prior history on each classical branch, as well as
arbitrary coherent-pair expansions within those branches. -/
theorem beverland_window_family_channel (dim eb R m nA n : Nat)
    (hsep : eb + 5 ≤ R) (hq : eb + 5 ≤ dim) (hn : n ≤ 5)
    (hfit : R + m * 5 + n ≤ dim)
    {ι : Type} (S : Finset ι) (β : ι → ℂ) (h : ι → Nat)
    (f g : ι → Nat → Bool)
    (hh : ∀ a ∈ S, h a < 2 ^ (m * 5))
    (hf : ∀ a ∈ S, ∀ t < m * 5, f a (R + t) = (h a).testBit t)
    (hg : ∀ a ∈ S, ∀ t < m * 5, g a (R + t) = (h a).testBit t)
    (hfr : ∀ a ∈ S, ∀ k < n, f a (R + m * 5 + k) = false)
    (hgr : ∀ a ∈ S, ∀ k < n, g a (R + m * 5 + k) = false) :
    c_eval (bvWindowCom dim eb R (m * 5) nA n)
      (∑ a ∈ S, β a • outerOf dim (f a) (g a)) =
        ∑ a ∈ S, β a • ∑ p ∈ Finset.range (2 ^ n),
          bvWindowWeight eb (m * 5) nA (h a) (f a) (g a) n p •
            outerOf dim (bvWindowLabel eb R (m * 5) n p (f a))
              (bvWindowLabel eb R (m * 5) n p (g a)) := by
  rw [c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [c_eval_smul, beverland_window_channel dim eb R m nA (h a) hsep hq (hh a ha)
    (f a) (g a) (hf a ha) (hg a ha) n hn hfit (hfr a ha) (hgr a ha)]

/-- The channel formula is bound to the full authored inner loop, including the final
partial window. No independently supplied implementation or channel premise is used. -/
theorem beverland_readout_window_channel (dim : Nat) (aenv : ArrEnv)
    (env : VarEnv) (off eb R m nA ell h : Nat)
    (heb : eb = off + (GExpr.var "expWire").eval env aenv)
    (hR : R = (GExpr.add (.var "cb") (.var "readBase")).eval env aenv)
    (hm : m = (GExpr.var "m").eval env aenv)
    (hnA : nA = (GExpr.var "nA").eval env aenv)
    (hell : ell = (GExpr.var "ehL").eval env aenv)
    (hsep : eb + 5 ≤ R) (hq : eb + 5 ≤ dim) (hh : h < 2 ^ (m * 5))
    (hfit : R + m * 5 + min 5 (nA + ell - m * 5) ≤ dim)
    (f g : Nat → Bool)
    (hf : ∀ t < m * 5, f (R + t) = h.testBit t)
    (hg : ∀ t < m * 5, g (R + t) = h.testBit t)
    (hfr : ∀ k < min 5 (nA + ell - m * 5), f (R + m * 5 + k) = false)
    (hgr : ∀ k < min 5 (nA + ell - m * 5), g (R + m * 5 + k) = false) :
    let n := min 5 (nA + ell - m * 5)
    ∃ C : BaseCom dim,
      bvReadoutWindow.bind (fun body ↦ body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (outerOf dim f g) =
        ∑ p ∈ Finset.range (2 ^ n), bvWindowWeight eb (m * 5) nA h f g n p •
          outerOf dim (bvWindowLabel eb R (m * 5) n p f)
            (bvWindowLabel eb R (m * 5) n p g) := by
  refine ⟨_, ?_, beverland_window_channel dim eb R m nA h hsep hq hh f g hf hg
    _ (Nat.min_le_left _ _) hfit hfr hgr⟩
  simpa only [heb, hR, hm, hnA, hell, nexpr_eval] using!
    beverland_readout_window_lower dim aenv env off

/-- Every active wire is reset. An inactive wire is zero only under its input-state
condition; in a full five-bit window that condition has no instances. -/
theorem beverland_window_ready_for_reload (eb R j n p : Nat) (_hn : n ≤ 5)
    (hsep : eb + 5 ≤ R) (f : Nat → Bool)
    (hinactive : ∀ k, n ≤ k → k < 5 → f (eb + k) = false) :
    ∀ k < 5, bvWindowLabel eb R j n p f (eb + k) = false := by
  intro k hk
  rw [beverland_window_label_bit]
  by_cases hkn : k < n
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hinactive k (by omega) hk

/-- All outcome labels of the complete readout window retain the next multiplication's
workspace admission. Only the actual measured/reset writes are used in this induction. -/
theorem beverland_window_preserves_next_admission
    {dim W bits g L pb wb ob az eb nW wM ctrl cb : Nat}
    (layout : RMGeom dim W bits g L pb wb ob az eb 0 nW 5 wM ctrl cb)
    (R j : Nat) (hsep : eb + 5 ≤ R)
    (hR : cb + 2 * nW * laM (5 + wM) W ≤ R) (f : Nat → Bool)
    (hadm : mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb
      (2 * nW * laM (5 + wM) W) (bitWord f dim) = bitWord f dim) :
    ∀ n ≤ 5, ∀ p < 2 ^ n,
      mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS 5 wM) ctrl cb
        (2 * nW * laM (5 + wM) W) (bitWord (bvWindowLabel eb R j n p f) dim) =
          bitWord (bvWindowLabel eb R j n p f) dim := by
  intro n
  induction n with
  | zero =>
      intro _ p _
      simpa only [beverland_window_label_zero] using! hadm
  | succ n ih =>
      intro hn p hp
      have hs : ∃ r < 2 ^ n, ∃ b : Bool, p = 2 ^ n * (if b then 1 else 0) + r := by
        by_cases hp' : p < 2 ^ n
        · exact ⟨p, hp', false, by simp⟩
        · refine ⟨p - 2 ^ n, ?_, true, ?_⟩
          · rw [pow_succ] at hp
            omega
          · simp only [ite_true, Nat.mul_one]
            omega
      obtain ⟨r, hr, b, rfl⟩ := hs
      rw [← beverland_window_label_succ eb R j n r hr (by omega) f b]
      exact beverland_readout_preserves_next_admission layout n (R + j + n)
        (by omega) (by omega) _ b (ih (by omega) r hr)

/-- The complete readout touches neither arithmetic scratch between the live exponent
band and readout records nor any other wire in that gap. This is syntactic locality. -/
theorem beverland_window_avoids (dim eb R j nA n w : Nat)
    (hq : eb + n ≤ w) (hr : w < R) :
    ComAvoids w (bvWindowCom dim eb R j nA n) := by
  unfold bvWindowCom
  rw [ascCom_eq_foldl]
  apply ComAvoids.foldl_range
  intro k hk
  apply ComAvoids.useq
  · unfold bvFeedbackCom
    rw [ascCom_eq_foldl]
    apply ComAvoids.foldl_range
    intro d hd
    have hu := Nat.mod_le (j + k) nA
    apply ComAvoids.meas _ (by omega)
    · apply ComAvoids.embedU
      change w ≠ eb + k
      omega
    · exact .cskip
  · apply ComAvoids.useq
    · exact .embedU _ ((BaseUCom.fresh_H _ _).mp (by omega))
    · exact .useq (ComAvoids.writeCell _ _ _ (by omega) (by omega))
        (ComAvoids.writeCell _ _ _ (by omega) (by omega))

/-- Forgetting only arithmetic scratch commutes with the entire actual readout. Past
and newly written readout records are retained, and no state premise is required. -/
theorem beverland_window_forget_arithmetic (dim eb R j nA n : Nat) (rs : List Nat)
    (hrs : ∀ w ∈ rs, eb + n ≤ w ∧ w < R) (ρ : DensityMat dim) :
    forgetRest dim rs (c_eval (bvWindowCom dim eb R j nA n) ρ) =
      c_eval (bvWindowCom dim eb R j nA n) (forgetRest dim rs ρ) := by
  exact (c_eval_forgetRest_comm rs
    (fun w hw ↦ beverland_window_avoids dim eb R j nA n w (hrs w hw).1 (hrs w hw).2) ρ).symm

#verify_clean beverland_readout_window_present
#verify_clean beverland_readout_window_lower
#verify_clean beverland_window_label_bit
#verify_clean beverland_window_label_succ
#verify_clean beverland_window_label_history
#verify_clean beverland_window_weight_succ
#verify_clean beverland_window_cell_channel
#verify_clean beverland_window_channel
#verify_clean beverland_window_family_channel
#verify_clean beverland_readout_window_channel
#verify_clean beverland_window_ready_for_reload
#verify_clean beverland_window_preserves_next_admission
#verify_clean beverland_window_avoids
#verify_clean beverland_window_forget_arithmetic

end FormalRV.Audit.Beverland2022.Semantic
