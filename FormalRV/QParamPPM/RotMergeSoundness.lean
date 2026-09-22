import FormalRV.Descent.CoherentPPM
import FormalRV.Verifier.ProofGate

/-!
# Correctness of the actual rotation merger from local algebra

The induction below follows `RotMerge.findPartner` and `RotMerge.mergeRotsAux` themselves.
Its premises are individual same-axis, cancellation, and exchange laws, never correctness of
an already merged list. `Good` restricts those laws to the axes of the input run.

The quantum instance uses the existing `RotSym.eval`, `RotN.denote`, and `RotN.denoteSeq`.
Soundness of the symbolic commutation test at the chosen parameter point remains explicit.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.RotMergeSoundness

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM.PauliAlgebra
open FormalRV.QParamPPM.RotMerge

variable {M : Type*} [Monoid M]

/-- The usual product in execution order: the last operation multiplies on the left. -/
def run (E : RotSym → M) (rs : List RotSym) : M := (rs.reverse.map E).prod

@[simp] theorem run_nil (E : RotSym → M) : run E [] = 1 := rfl

@[simp] theorem run_cons (E : RotSym → M) (r : RotSym) (rs : List RotSym) :
    run E (r :: rs) = run E rs * E r := by
  simp [run]

/-- The axes on which the caller's local semantic laws hold. -/
def GoodRun (Good : List PFactorS → Prop) (rs : List RotSym) : Prop :=
  ∀ r ∈ rs, Good r.axis

/-- Only local rewrite laws are required to certify the actual merger. -/
structure LocalLaws (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (E : RotSym → M) : Prop where
  same : ∀ d r, Good r.axis → mergeableAt d r = true →
    E r * E r = E ⟨r.neg, .lit (d - 1), r.axis⟩
  opposite : ∀ r, Good r.axis → E { r with neg := !r.neg } * E r = 1
  exchange : ∀ r s, Good r.axis → Good s.axis →
    commutesDExact distinct r.axis s.axis = true → E r * E s = E s * E r

theorem findPartner_good (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (r : RotSym) : ∀ rs n rest,
      findPartner distinct r rs = some (n, rest) → GoodRun Good rs → GoodRun Good rest := by
  intro rs
  induction rs with
  | nil => intro n rest h; simp [findPartner] at h
  | cons s tail ih =>
      intro n rest h hg
      have hs : Good s.axis := hg s (.head _)
      have ht : GoodRun Good tail := fun x hx ↦ hg x (.tail _ hx)
      simp only [findPartner] at h
      split at h
      · cases h; exact ht
      · split at h
        · cases hp : findPartner distinct r tail with
          | none => simp [hp] at h
          | some p =>
              rcases p with ⟨n', rest'⟩
              simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hs
              · exact ih _ _ hp ht x hx
        · simp at h

/-- Search moves its found partner across only exchanges justified by the local contract. -/
theorem findPartner_run (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (E : RotSym → M) (laws : LocalLaws distinct Good E) (r : RotSym)
    (hr : Good r.axis) : ∀ rs n rest,
      findPartner distinct r rs = some (n, rest) → GoodRun Good rs →
      run E rs = run E rest * E { r with neg := n } := by
  intro rs
  induction rs with
  | nil => intro n rest h; simp [findPartner] at h
  | cons s tail ih =>
      intro n rest h hg
      have hs : Good s.axis := hg s (.head _)
      have ht : GoodRun Good tail := fun x hx ↦ hg x (.tail _ hx)
      simp only [findPartner] at h
      split at h
      next heq =>
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        cases h
        rw [run_cons]
        have hrot : s = { r with neg := s.neg } := by
          cases s; cases r; simp_all
        rw [hrot]
      next hne =>
        split at h
        next hc =>
          cases hp : findPartner distinct r tail with
          | none => simp [hp] at h
          | some p =>
              rcases p with ⟨n', rest'⟩
              simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rw [run_cons, ih _ _ hp ht, run_cons, mul_assoc, mul_assoc]
              rw [laws.exchange s { r with neg := n' } hs hr hc]
        · simp at h

theorem mergeRotsAux_good (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (d : Nat) : ∀ fuel rs, GoodRun Good rs → GoodRun Good (mergeRotsAux distinct d fuel rs) := by
  intro fuel
  induction fuel with
  | zero => intro rs hg; exact hg
  | succ fuel ih =>
      intro rs hg
      cases rs with
      | nil => exact hg
      | cons r tail =>
          have hr : Good r.axis := hg r (.head _)
          have ht : GoodRun Good tail := fun x hx ↦ hg x (.tail _ hx)
          simp only [mergeRotsAux]
          split
          · cases hp : findPartner distinct r tail with
            | none =>
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hr
                · exact ih _ ht x hx
            | some p =>
                rcases p with ⟨n, rest⟩
                simp only
                have hg' := ih rest (findPartner_good distinct Good r tail n rest hp ht)
                split
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact hr
                  · exact hg' x hx
                · exact hg'
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hr
            · exact ih _ ht x hx

/-- Every fuel value is sound; insufficient fuel merely leaves a suffix unchanged. -/
theorem mergeRotsAux_run (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (E : RotSym → M) (laws : LocalLaws distinct Good E) (d : Nat) :
    ∀ fuel rs, GoodRun Good rs → run E (mergeRotsAux distinct d fuel rs) = run E rs := by
  intro fuel
  induction fuel with
  | zero => intro rs hg; rfl
  | succ fuel ih =>
      intro rs hg
      cases rs with
      | nil => rfl
      | cons r tail =>
          have hr : Good r.axis := hg r (.head _)
          have ht : GoodRun Good tail := fun x hx ↦ hg x (.tail _ hx)
          simp only [mergeRotsAux]
          split
          next hm =>
            cases hp : findPartner distinct r tail with
            | none => simp only [run_cons, ih _ ht]
            | some p =>
                rcases p with ⟨n, rest⟩
                simp only
                have hrest := findPartner_good distinct Good r tail n rest hp ht
                have hrun := findPartner_run distinct Good E laws r hr tail n rest hp ht
                split
                next hn =>
                  have hn' : n = r.neg := by simpa using hn
                  subst n
                  simp only [run_cons, ih _ hrest]
                  rw [hrun, mul_assoc]
                  simpa using congrArg (fun x ↦ run E rest * x) (laws.same d r hr hm).symm
                next hn =>
                  have hn' : n = !r.neg := by cases n <;> cases hrn : r.neg <;> simp_all
                  rw [ih _ hrest, run_cons, hrun, mul_assoc, hn', laws.opposite r hr, mul_one]
          · simp only [run_cons, ih _ ht]

theorem mergeRotsAtDepth_run (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (E : RotSym → M) (laws : LocalLaws distinct Good E) (d : Nat) (rs : List RotSym)
    (hg : GoodRun Good rs) : run E (mergeRotsAtDepth distinct d rs) = run E rs :=
  mergeRotsAux_run distinct Good E laws d rs.length rs hg

/-- The compiler's exact two-pass merger preserves the product of the input rotations. -/
theorem mergeCliffords_run (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (E : RotSym → M) (laws : LocalLaws distinct Good E) (rs : List RotSym)
    (hg : GoodRun Good rs) : run E (mergeCliffords distinct rs) = run E rs := by
  unfold mergeCliffords
  exact (mergeRotsAtDepth_run distinct Good E laws 1 _
    (mergeRotsAux_good distinct Good 2 rs.length rs hg)).trans
      (mergeRotsAtDepth_run distinct Good E laws 2 rs hg)

#verify_clean mergeCliffords_run

open FormalRV.PauliRotation
open FormalRV.Descent.AngleDepth

/-- This algebraic product is exactly the existing depth-parametric rotation semantics. -/
theorem run_denoteSeq (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (rs : List RotSym) :
    run (fun r ↦ FormalRV.Descent.RotN.denote dim (r.eval env aenv off)) rs =
      FormalRV.Descent.RotN.denoteSeq dim (rs.map (RotSym.eval env aenv off)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [run_cons, List.map_cons, FormalRV.Descent.RotN.denoteSeq, ih]

/-- The exponent guard justifies interpreting its closed arithmetic in the current environment. -/
theorem mergeableAt_eval (d : Nat) (r : RotSym) (h : mergeableAt d r = true)
    (env : VarEnv) (aenv : ArrEnv) : r.exp.eval env aenv = d ∧ 1 ≤ d := by
  simp only [mergeableAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨(closedE_eval r.exp h.1.1 env aenv).trans h.1.2, h.2⟩

/-- Equal signed angles add to the actual merged exponent; natural subtraction is justified. -/
theorem merged_theta (d : Nat) (r : RotSym) (h : mergeableAt d r = true)
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    (r.eval env aenv off).theta + (r.eval env aenv off).theta =
      ((⟨r.neg, .lit (d - 1), r.axis⟩ : RotSym).eval env aenv off).theta := by
  obtain ⟨he, hd⟩ := mergeableAt_eval d r h env aenv
  simp only [RotSym.eval, RotN.theta, RAngleN.val, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, he]
  cases d with
  | zero => omega
  | succ d =>
      simp only [Nat.add_sub_cancel, pow_succ]
      split <;> field_simp <;> ring

/-- The same-sign local law, using the existing involutive Pauli matrix merge theorem. -/
theorem quantum_same (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off d : Nat)
    (r : RotSym) (h : mergeableAt d r = true) :
    FormalRV.Descent.RotN.denote dim (r.eval env aenv off) *
        FormalRV.Descent.RotN.denote dim (r.eval env aenv off) =
      FormalRV.Descent.RotN.denote dim
        ((⟨r.neg, .lit (d - 1), r.axis⟩ : RotSym).eval env aenv off) := by
  rw [FormalRV.Descent.RotN.denote_mul_same_axis dim _ _ rfl, merged_theta d r h env aenv off]
  rfl

/-- The opposite-sign local law, using the existing inverse rotation theorem. -/
theorem quantum_opposite (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (r : RotSym) :
    FormalRV.Descent.RotN.denote dim (({ r with neg := !r.neg }).eval env aenv off) *
        FormalRV.Descent.RotN.denote dim (r.eval env aenv off) = 1 := by
  have hm := FormalRV.Descent.RotN.denote_mul_same_axis dim
    (RotSym.eval env aenv off { r with neg := !r.neg }) (r.eval env aenv off) rfl
  rw [hm]
  have hneg : (RotSym.eval env aenv off { r with neg := !r.neg }).theta =
      -(r.eval env aenv off).theta := by
    cases hn : r.neg <;> simp [RotSym.eval, RotN.theta, hn]
  rw [hneg, neg_add_cancel, rotOf_zero]

/-- The remaining local obligation: every exchange admitted by the symbolic checker must
commute as a matrix at this parameter point. Operand distinctness and width belong here. -/
def AxesCommute (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) : Prop :=
  ∀ r s : RotSym, Good r.axis → Good s.axis →
    commutesDExact distinct r.axis s.axis = true →
      axisMat dim (r.eval env aenv off).axis * axisMat dim (s.eval env aenv off).axis =
        axisMat dim (s.eval env aenv off).axis * axisMat dim (r.eval env aenv off).axis

/-- Assemble quantum local laws. Only sound interpretation of exchange decisions is supplied. -/
theorem quantumLaws (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (hc : AxesCommute distinct Good dim env aenv off) :
    LocalLaws distinct Good (fun r ↦ FormalRV.Descent.RotN.denote dim (r.eval env aenv off)) where
  same d r _ h := quantum_same dim env aenv off d r h
  opposite r _ := quantum_opposite dim env aenv off r
  exchange r s hr hs h := FormalRV.Descent.RotN.denote_comm dim _ _ (hc r s hr hs h)

/-- Exact quantum correctness of the existing merger, in the existing rotation sequence
semantics. No matrix equality for an already merged list is assumed. -/
theorem mergeCliffords_denoteSeq (distinct : DistinctWires) (Good : List PFactorS → Prop)
    (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (rs : List RotSym)
    (hg : GoodRun Good rs) (hc : AxesCommute distinct Good dim env aenv off) :
    FormalRV.Descent.RotN.denoteSeq dim
        ((mergeCliffords distinct rs).map (RotSym.eval env aenv off)) =
      FormalRV.Descent.RotN.denoteSeq dim (rs.map (RotSym.eval env aenv off)) := by
  rw [← run_denoteSeq, ← run_denoteSeq]
  exact mergeCliffords_run distinct Good _ (quantumLaws distinct Good dim env aenv off hc) rs hg

/-- A nonempty useful interpretation of the exchange contract: a single symbolic axis
commutes with itself at every parameter point, without a distinctness assumption. -/
theorem axesCommute_sameAxis (distinct : DistinctWires) (P : List PFactorS → Prop)
    (axis : List PFactorS) (hP : ∀ a, P a → a = axis)
    (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    AxesCommute distinct P dim env aenv off := by
  intro r s hr hs _
  simp only [RotSym.eval, hP r.axis hr, hP s.axis hs]

/-- Actual quantum correctness for an arbitrary stream on one symbolic axis, with all local
algebraic obligations discharged. The stream can contain either sign and any exponent. -/
theorem mergeCliffords_sameAxis (distinct : DistinctWires) (axis : List PFactorS)
    (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (rs : List RotSym)
    (haxis : ∀ r ∈ rs, r.axis = axis) :
    FormalRV.Descent.RotN.denoteSeq dim
        ((mergeCliffords distinct rs).map (RotSym.eval env aenv off)) =
      FormalRV.Descent.RotN.denoteSeq dim (rs.map (RotSym.eval env aenv off)) :=
  mergeCliffords_denoteSeq distinct (fun a ↦ a = axis) dim env aenv off rs haxis
    (axesCommute_sameAxis distinct _ axis (fun _ h ↦ h) dim env aenv off)

#verify_clean quantum_same
#verify_clean quantum_opposite
#verify_clean mergeCliffords_denoteSeq
#verify_clean mergeCliffords_sameAxis

end FormalRV.QParamPPM.RotMergeSoundness
