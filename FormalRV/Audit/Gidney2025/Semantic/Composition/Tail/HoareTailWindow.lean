import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.CxCascade
import FormalRV.QParamSpec.Basis.BasisAct
import FormalRV.QParamSpec.QParam.QParamCtxCongr
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.TailAfterPrimes

/-!
# Exponent-window copy of the tail

This module shows that the tail copies the same clipped exponent window as `gLoop1`. `parsed_copy`
and `parsed_uncopy` read the copy and uncopy calls (`cxCascade`) from the parsed window body,
`geometry` derives their layout from the actual tail `requires`, including its padded workspace, and
`copy_pre_of_tail` proves every clause of the parsed coherent cascade contract at the call. The
source guard admits both calls, and `copy_family` and `parsed_copy_channel` transport all
off-diagonal terms through the existing cascade action, which proves their zero extension. The
regressions `partial_window_regression` and `padding_bit_regression` pin concrete admitted windows
on which the clipped width reads nothing outside the three-bit exponent and copies no padding bit
into the phase address.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareTailWindow

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open SemanticProof (gDefs gGadgets)
open ResourceProof (tailCopyWidth)

qparmspec_def tailReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "tailAfterPrimes"

def windowBody : Circ :=
  match GadgetEnv.find gGadgets "tailAfterPrimes" with
  | some d => match d.body with
    | .seq _ (.seq _ (.forRange _ _ _ b)) => b
    | _ => .skip
  | none => .skip

def copyCall : Circ := match windowBody with
  | .seq a _ => a
  | _ => .skip

def uncopyCall : Circ := match windowBody with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ a))))) => a
  | _ => .skip

theorem parsed_copy : copyCall = .call "cxCascade"
    [tailCopyWidth, .lit 1, .add (.var "expBase") (.mul (.var "j") (.var "w1")),
      .lit 1, .var "addrBase"] .idM := rfl

theorem parsed_uncopy : uncopyCall = copyCall := rfl

/-- These are consequences of the actual tail requires, including its padded workspace. -/
theorem geometry (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs F c tailReq.requires) :
    v "W1" * v "w1" < v "m" + v "w1" ∧
      v "expBase" + v "m" ≤ v "addrBase" ∧
      v "addrBase" + v "w1" < v "dim" := by
  have hh : SProp'.holds gDefs F c
      (.and (.cmp .lt (.mul (.var "W1") (.var "w1")) (.add (.var "m") (.var "w1")))
        (.and (.cmp .le (.add (.var "expBase") (.var "m")) (.var "dlogBase"))
          (.and (.cmp .le (.add (.var "dlogBase") (.mul (.lit 3) (.var "D")))
            (.var "addrBase"))
            (.and (.cmp .le (.add (.var "addrBase") (.var "w1")) (.var "ppBase"))
              (.cmp .le (.add (.var "ppBase") (.pow (.lit 2) (.var "w1")))
                (.var "dim")))))) := by
    unfold tailReq at hr
    simp only [SProp'.holds] at hr ⊢
    tauto
  have va (n : String) := valN_var gDefs F c n (v n) (hv n)
  have h0 := lt_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (va _) (va _))
    (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) hh.1
  have h1 := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) (va _) hh.2.1
  have h2 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (va _))) (va _) hh.2.2.1
  have h3 := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) (va _) hh.2.2.2.1
  have h4 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
    (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (va _))) (va _) hh.2.2.2.2
  have hp := Nat.two_pow_pos (v "w1")
  omega

/-- Every copied control belongs to the exponent band, even in the final short window. -/
theorem copied_control_bounds (W w m eb ab dim j : Nat)
    (hW : W * w < m + w) (hj : j < W) (hsep : eb + m ≤ ab) (hfit : ab + w < dim) :
    j * w + min w (m - j * w) ≤ m ∧
      (∀ k < min w (m - j * w), eb + j * w + k < eb + m) ∧
      (∀ k < min w (m - j * w), ab + k < dim) ∧
      (∀ k l, k < min w (m - j * w) → l < min w (m - j * w) →
        eb + j * w + k ≠ ab + l) := by
  have hstep : (j + 1) * w ≤ W * w := Nat.mul_le_mul_right w hj
  have hjm : j * w ≤ m := by
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  have hn := Nat.min_le_right w (m - j * w)
  have hnw := Nat.min_le_left w (m - j * w)
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- The basis action has no hidden read from the padding beyond the exponent. -/
theorem copied_address (W w m eb ab dim j : Nat)
    (hW : W * w < m + w) (hj : j < W) (hsep : eb + m ≤ ab) (hfit : ab + w < dim)
    (f : BasisFn) (hz : ∀ k < w, f (ab + k) = false) :
    ∀ k < w,
      cascActS (eb + j * w) 1 ab 1 (min w (m - j * w)) f (ab + k) =
        if k < min w (m - j * w) then f (eb + j * w + k) else false := by
  obtain ⟨_, _, _, hdisj⟩ := copied_control_bounds W w m eb ab dim j hW hj hsep hfit
  intro k hk
  by_cases hkn : k < min w (m - j * w)
  · rw [ite_eq_left hkn]
    have ha := cascActS_at (eb + j * w) 1 ab 1 f (min w (m - j * w)) k hkn
      (by simpa using hdisj) (by intros; simp_all)
    simpa [hz k hk] using ha
  · rw [ite_eq_right hkn, cascActS_off]
    · exact hz k hk
    · intro i hi
      simp only [Nat.one_mul]
      omega

def copyCtx (c : Ctx) (dim n cb tb : Nat) : Ctx :=
  { c with vars :=
    [("dim", (dim : ℂ)), ("n", (n : ℂ)), ("cBase", (cb : ℂ)), ("tBase", (tb : ℂ)),
      ("cStride", ((1 : Nat) : ℂ)), ("tStride", ((1 : Nat) : ℂ))] ++ c.vars }

/-- The caller proves every clause of the parsed coherent cascade contract. -/
theorem copy_pre_of_tail (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs F c tailReq.requires) (j : Nat) (hj : j < v "W1") :
    SemanticProof.gCxCascReq.pre gDefs F
      (copyCtx c (v "dim") (min (v "w1") (v "m" - j * v "w1"))
        (v "expBase" + j * v "w1") (v "addrBase")) := by
  obtain ⟨hW, hsep, hfit⟩ := geometry F c v hv hr
  obtain ⟨_, hc, ht, hd⟩ := copied_control_bounds _ _ _ _ _ _ j hW hj hsep hfit
  have he : ∀ k < min (v "w1") (v "m" - j * v "w1"),
      v "expBase" + j * v "w1" + k < v "dim" := by
    intro k hk
    have hh := hc k hk
    omega
  unfold SpecBlock.pre
  rw [SemanticProof.cc_binders]
  intro α
  have hOne : toI (1 : ℂ) = 1 := by
    simpa only [Nat.cast_one] using toI_natCast 1
  change SProp'.holds gDefs F _
    (.and (.cmp .lt (.lit 0) (.var "cStride"))
      (.and (.cmp .lt (.lit 0) (.var "tStride"))
        (.and (.allLt "i" (.var "n")
          (.and (.cmp .lt (.add (.var "cBase") (.mul (.var "cStride") (.var "i")))
            (.var "dim"))
            (.cmp .lt (.add (.var "tBase") (.mul (.var "tStride") (.var "i")))
              (.var "dim"))))
          (.allLt "i" (.var "n") (.allLt "j" (.var "n")
            (.cmp .ne (.add (.var "cBase") (.mul (.var "cStride") (.var "i")))
              (.add (.var "tBase") (.mul (.var "tStride") (.var "j")))))))))
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_mul_any, copyCtx, Ctx.withVar, Ctx.lookupVar, List.cons_append, List.nil_append,
    List.find?_cons,
    String.reduceBEq,
    Option.map_some, Option.getD_some, Nat.cast_one, one_mul,
    ← Nat.cast_add, toI_natCast, toN_natCast, hOne]
  exact ⟨by omega, by omega,
    fun i hi ↦ ⟨by exact_mod_cast he i hi, by exact_mod_cast ht i hi⟩,
    fun i hi k hk ↦ by exact_mod_cast hd i k hi hk⟩

/-- QParam's min syntax lowers to its existing conditional expression. -/
theorem copy_width_value (j : Nat) (env : VarEnv) :
    tailCopyWidth.eval (("j", j) :: env) [] = min ((GExpr.var "w1").eval env [])
      ((GExpr.var "m").eval env [] - j * (GExpr.var "w1").eval env []) := by
  change (if (GExpr.var "w1").eval env [] <
      (GExpr.var "m").eval env [] - j * (GExpr.var "w1").eval env []
    then (GExpr.var "w1").eval env []
    else (GExpr.var "m").eval env [] - j * (GExpr.var "w1").eval env []) = _
  split <;> omega

/-- Instantiate the source copy call; its command is the maintained cascade implementation. -/
theorem parsed_copy_lower (fuel dim j : Nat) (env : VarEnv) :
    (FormalRV.QParam.elabAt gGadgets [] (fuel + 3) (("j", j) :: env) copyCall).toBaseCom
      [] dim env 0 = some (gateCom dim (ascGate
        (cascGateS ((GExpr.var "expBase").eval env [] + j * (GExpr.var "w1").eval env [])
          1 ((GExpr.var "addrBase").eval env []) 1)
        (min ((GExpr.var "w1").eval env [])
          ((GExpr.var "m").eval env [] - j * (GExpr.var "w1").eval env [])))) := by
  rw [parsed_copy]
  have h := SemanticProof.cxCascade_lower dim
      (min ((GExpr.var "w1").eval env [])
        ((GExpr.var "m").eval env [] - j * (GExpr.var "w1").eval env [])) 1
      ((GExpr.var "expBase").eval env [] + j * (GExpr.var "w1").eval env []) 1
      ((GExpr.var "addrBase").eval env []) fuel (("j", j) :: env) env
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "cxCascade" = some d := ⟨_, rfl⟩
  rw [show fuel + 3 = (fuel + 2) + 1 by omega,
    FormalRV.QParam.elab_call_idM gGadgets [] (fuel + 2) (("j", j) :: env) hd _ rfl] at h ⊢
  simp only [List.map_cons, List.map_nil]
  rw [copy_width_value]
  exact h

/-- The corrected copy transports all off-diagonal terms, not just basis probabilities. -/
theorem copy_family {ι : Type} (W w m eb ab dim j : Nat)
    (hW : W * w < m + w) (hj : j < W) (hsep : eb + m ≤ ab) (hfit : ab + w < dim)
    (S : Finset ι) (α : ι → ℂ) (f : ι → BasisFn) :
    c_eval (gateCom dim (ascGate (cascGateS (eb + j * w) 1 ab 1)
      (min w (m - j * w)))) (superOf dim S α f) =
        superOf dim S α (fun x ↦ cascActS (eb + j * w) 1 ab 1 (min w (m - j * w)) (f x)) := by
  obtain ⟨_, hc, ht, hd⟩ := copied_control_bounds W w m eb ab dim j hW hj hsep hfit
  have hwt := cascGateS_ascGate_wellTyped dim (eb + j * w) 1 ab 1 (min w (m - j * w))
    (by omega) (by intro i hi; have h := hc i hi; simpa using (show eb + j * w + i < dim by omega))
    (by simpa using ht) (by intro i hi; simpa using hd i i hi hi)
  have ha : BasisAct dim
      (uc_eval (FormalRV.Arithmetic.Gate.toUCom dim
        (ascGate (cascGateS (eb + j * w) 1 ab 1) (min w (m - j * w)))))
      (fun _ ↦ 1) (cascActS (eb + j * w) 1 ab 1 (min w (m - j * w))) := by
    intro g
    simpa only [one_smul, cascActS] using
      FormalRV.Arithmetic.uc_eval_toUCom_acts_on_basis dim _ hwt g
  rw [c_eval_gateCom_conj _ hwt]
  simpa only [one_mul] using superOf_transport ha S α f

def callEnv (v : String → Nat) : VarEnv :=
  [("w1", v "w1"), ("m", v "m"), ("expBase", v "expBase"), ("addrBase", v "addrBase")]

/-- Source-bound channel and callee admission at every executed tail-window call. -/
theorem parsed_copy_channel {ι : Type} (F fuel : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs F c tailReq.requires) (j : Nat) (hj : j < v "W1")
    (S : Finset ι) (α : ι → ℂ) (f : ι → BasisFn) :
    ∃ C : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt gGadgets [] (fuel + 3) (("j", j) :: callEnv v) copyCall).toBaseCom
        [] (v "dim") (callEnv v) 0 = some C ∧
      SemanticProof.gCxCascReq.pre gDefs F
        (copyCtx c (v "dim") (min (v "w1") (v "m" - j * v "w1"))
          (v "expBase" + j * v "w1") (v "addrBase")) ∧
      c_eval C (superOf (v "dim") S α f) = superOf (v "dim") S α
        (fun x ↦ cascActS (v "expBase" + j * v "w1") 1 (v "addrBase") 1
          (min (v "w1") (v "m" - j * v "w1")) (f x)) := by
  obtain ⟨hW, hsep, hfit⟩ := geometry F c v hv hr
  exact ⟨_, parsed_copy_lower fuel (v "dim") j (callEnv v),
    copy_pre_of_tail F c v hv hr j hj, copy_family _ _ _ _ _ _ j hW hj hsep hfit S α f⟩

/-- With `m = 3` and `w1 = 2`, the full window width `w1` in window `j = 1` would read wire
`1*2 + 1 = 3`, outside the three-bit exponent. The width `min w1 (m − j·w1)` excludes it. -/
theorem partial_window_regression :
    2 * 2 < 3 + 2 ∧ 1 < 2 ∧ 1 * 2 + 1 = 3 ∧
      1 < 2 ∧ ¬ 1 < min 2 (3 - 1 * 2) := by decide

/-- The same three-bit exponent with a set padding bit at wire `3`. The full width `2` copies the
padding bit into the address; the width `min 2 (3 − 1·2)` leaves zero. -/
theorem padding_bit_regression :
    cascActS 2 1 16 1 2 (fun q ↦ q == 3) 17 = true ∧
      cascActS 2 1 16 1 (min 2 (3 - 1 * 2)) (fun q ↦ q == 3) 17 = false := by decide

#verify_clean geometry
#verify_clean copied_control_bounds
#verify_clean copied_address
#verify_clean copy_pre_of_tail
#verify_clean parsed_copy_lower
#verify_clean copy_family
#verify_clean parsed_copy_channel
#verify_clean partial_window_regression
#verify_clean padding_bit_regression

end FormalRV.Audit.Gidney2025.HoareTailWindow
