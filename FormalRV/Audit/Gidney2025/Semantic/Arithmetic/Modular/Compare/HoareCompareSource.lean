import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareSweep
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Gradient
import FormalRV.QParamSpec.Hoare.LoweringEnv

/-!
# Coherent comparator proof bound to the parsed call

This module binds the coherent comparator proof to the parsed `.prog` call. It reuses the adder cells at the
comparator's child fuel and environment (`forward_lower`, `release_cell_lower`, `release_loop_lower`),
identifies the source's sequence nesting `sourceCommand` with the proof's command (`source_command_agrees`),
lowers the parsed body at any caller offset, environment and sufficient fuel (`lower`, `call_lower`,
`parsed_lower`; quantum operands move by `off`, records stay absolute), and proves `parsed_family`: the
parsed call implements the coherent family theorem at every admitted width.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareCompareSource

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Arithmetic
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Examples.MeasAdder FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open ResourceProof (gGadgets gDefs gCmpReq compareReleaseCirc)
open HoareForwardSource HoareCompareSweep

def env (n cb : Nat) : VarEnv := [("n", n), ("cb", cb)]

theorem forward_command_at (dim off j : Nat) : gateCom dim (forwardAt off j) =
    Com.useq ((List.range (j + 1)).foldl
      (fun acc k ↦ Com.useq acc (fpCell dim off k)) Com.cskip) (glCell dim off (j + 1)) := by
  rw [forwardAt, gateCom]
  have hp : gateCom dim (propAt off (j + 1)) =
      (List.range (j + 1)).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k)) Com.cskip := by
    rw [propAt, gateCom_ascGate_eq_foldl]
    congr 1
    funext acc k
    cases k <;> simp [propCellGate, firstGate, interiorGate, gateShift, gateCom, fpCell]
  rw [hp]
  simp [lastGate, gateShift, gateCom, glCell]

/-- Reuse the maintained adder cells at the comparator's actual child fuel and environment. -/
theorem forward_lower (G dim off j : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 14) eenv
      (.call "gidneyForward" [.lit (j + 2)] .idM)).toBaseCom aenv dim lenv off =
      some (gateCom dim (forwardAt off j)) := by
  rw [forward_command_at]
  change (Circ.seq
    (unrollAsc (fun k ↦ elabAt gGadgets aenv (G + 10) (("i", 0 + k) :: eenv)
      (.ite (.nonzero (.var "i"))
        (.call "gidneyInterior" [.var "i"] .idM) (.call "gidneyFirst" [] .idM))) (j + 1))
    (elabAt gGadgets aenv (G + 12) eenv
      (.call "gidneyLast" [.lit (j + 1)] .idM))).toBaseCom aenv dim lenv off = _
  apply toBaseCom_seq_some
  · apply FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc
    intro k
    rw [Nat.zero_add]
    cases k <;> rfl
  · rfl

theorem release_cell_lower (G dim off n cb k : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 10) (("k", k) :: eenv)
      (compareReleaseCirc (.lit n) (.lit cb) (.var "k"))).toBaseCom aenv dim lenv off =
      some (compareCell dim off n cb k) := by
  simp only [compareReleaseCirc, elab_seq, elab_ite, elab_H, elab_measure, elab_cif,
    elab_X, elab_ctrl, elab_Rz, elab_CX, elab_skip, GPred.eval, nexpr_eval]
  by_cases hk : k = 0 <;> by_cases hn : n - 1 - k = 0 <;>
    simp_all [Circ.toBaseCom, nexpr_eval, compareCell, PPRelease.relCell,
      BaseUCom.controlled_Rz]

theorem release_loop_lower (G dim off n cb : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 11) eenv (.forRange "k" (.lit 0) (.lit n)
      (compareReleaseCirc (.lit n) (.lit cb) (.var "k")))).toBaseCom aenv dim lenv off =
      some (blockProd (compareCell dim off n cb) (List.range n)) := by
  rw [elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  apply FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc
  intro k
  exact release_cell_lower G dim off n cb k eenv lenv aenv

/-- The source's sequence nesting, before using semantic associativity. -/
noncomputable def sourceCommand (dim off n cb : Nat) : BaseCom dim :=
  .useq (gateCom dim (forwardAt off (n - 2)))
    (.useq (.embedU (BaseUCom.CNOT (off + (3 * (n - 1) + 2)) (off + (3 * n + 2))))
      (.useq (.embedU (BaseUCom.Rz (-Real.pi) (off + (3 * n + 2))))
        (.useq (.embedU (BaseUCom.CNOT (off + (3 * (n - 1) + 2)) (off + (3 * n + 2))))
          (blockProd (compareCell dim off n cb) (List.range n)))))

theorem source_command_agrees (dim off n cb : Nat) :
    c_equiv (sourceCommand dim off n cb) (compareCommand dim off n cb) := by
  rw [compareCommand, release_as_source_loop]
  funext ρ
  rfl

/-- The actual parsed body at any caller offset, environment and sufficient fuel.
Quantum operands move by `off`; measurement records remain absolute. -/
theorem lower (G dim off j cb : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 16) eenv
      (.call "gidneyCompare" [.lit (j + 2), .lit cb] .idM)).toBaseCom
        aenv dim lenv off = some (sourceCommand dim off (j + 2) cb) := by
  have hf := forward_lower G dim off j eenv lenv aenv
  have hr := release_loop_lower G dim off (j + 2) cb eenv lenv aenv
  let carry := 3 * (j + 1) + 2
  let flag := 3 * (j + 2) + 2
  have hx : (Circ.CX (.lit carry) (.lit flag)).toBaseCom aenv dim lenv off =
      some (Com.embedU (BaseUCom.CNOT (off + carry) (off + flag))) := by
    simp [Circ.toBaseCom, nexpr_eval]
  have hz : (Circ.Rz (.lit flag) (.lit 0)).toBaseCom aenv dim lenv off =
      some (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) (off + flag))) := by
    simp [Circ.toBaseCom, nexpr_eval]
  obtain ⟨d, hfind, hparams, hbody⟩ := ResourceProof.gidneyCompare_defines
  rw [elab_call_idM gGadgets aenv (G + 15) eenv hfind _ rfl, hparams, hbody]
  simp only [Circ.substE, compareReleaseCirc, FormalRV.Symbolic.NExpr.subst, GPred.subst, nexpr_eval,
    List.zip, List.map, BEq.beq]
  simp only [elab_seq, elab_CX, elab_Rz, nexpr_eval]
  simp only [sourceCommand, Nat.add_sub_cancel, pow_zero, div_one] at hf hr hx hz ⊢
  apply toBaseCom_seq_some
  · exact hf
  · apply toBaseCom_seq_some
    · exact hx
    · apply toBaseCom_seq_some
      · exact hz
      · apply toBaseCom_seq_some
        · exact hx
        · exact hr

theorem call_lower (G dim off n cb : Nat) (hn : 2 ≤ n)
    (eenv lenv : VarEnv) (aenv : ArrEnv) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval eenv aenv) = [n, cb]) :
    (elabAt gGadgets aenv (G + 16) eenv (.call gCmpReq.unit args .idM)).toBaseCom
      aenv dim lenv off = some (sourceCommand dim off n cb) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval eenv aenv)) = [.lit n, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using!
      congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd, _, _⟩ := ResourceProof.gidneyCompare_defines
  have ha : elabAt gGadgets aenv (G + 16) eenv (.call gCmpReq.unit args .idM) =
      elabAt gGadgets aenv (G + 16) eenv (.call "gidneyCompare" [.lit n, .lit cb] .idM) := by
    change elabAt _ _ _ _ (.call "gidneyCompare" args .idM) = _
    rw [elab_call_idM gGadgets aenv (G + 15) eenv hd args rfl,
      elab_call_idM gGadgets aenv (G + 15) eenv hd [.lit n, .lit cb] rfl, hlit]
    rfl
  rw [ha]
  simpa only [Nat.sub_add_cancel hn] using! lower G dim off (n - 2) cb eenv lenv aenv

theorem parsed_lower (dim j cb : Nat) :
    (elabAt gGadgets [] 16 (env (j + 2) cb)
      (.call "gidneyCompare" [.var "n", .var "cb"] .idM)).toBaseCom
        [] dim (env (j + 2) cb) 0 = some (sourceCommand dim 0 (j + 2) cb) :=
  call_lower 0 dim 0 (j + 2) cb (by omega) (env (j + 2) cb) (env (j + 2) cb) [] _ rfl

/-- The exact parsed call implements the coherent family theorem at every admitted width. -/
theorem parsed_family {ι : Type} (dim n cb : Nat) (hn : 2 ≤ n)
    (hcb : 3 * n + 3 ≤ cb) (hd : cb + n ≤ dim)
    (S : Finset ι) (α : ι → ℂ) (a b : ι → Nat) (F : ι → Nat → Bool)
    (hF : ∀ x ∈ S, a x < 2 ^ n ∧ b x < 2 ^ n ∧
      (∀ i < n, F x (3 * i) = (a x).testBit i ∧
        F x (3 * i + 1) = (b x).testBit i ∧ F x (3 * i + 2) = false) ∧
      (∀ k < n, F x (cb + k) = false) ∧ F x (3 * n + 2) = false) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyCompare" = some d ∧
      gCmpReq.unit = d.name ∧ ∃ C : BaseCom dim,
      (elabAt gGadgets [] 16 (env n cb)
        (.call d.name [.var "n", .var "cb"] .idM)).toBaseCom [] dim (env n cb) 0 = some C ∧
      c_eval C (superOf dim S α F) =
        (1 / 2 : ℂ) ^ n • mix dim ((List.range n).map (fun k ↦ cb + k))
          (superOf dim S (fun x ↦ α x * comparisonPhase n (a x) (b x)) F) := by
  refine ⟨_, rfl, rfl, sourceCommand dim 0 n cb, ?_, ?_⟩
  · have h := parsed_lower dim (n - 2) cb
    simpa only [Nat.sub_add_cancel hn] using! h
  · rw [source_command_agrees dim 0 n cb]
    simpa only [records_as_source_band] using! compare_family dim 0 n cb hn
      (by simpa only [Nat.zero_add] using! hcb) hd S α a b F
        (by simpa only [Nat.zero_add] using! hF)

#verify_clean call_lower
#verify_clean parsed_lower
#verify_clean parsed_family

end FormalRV.Audit.Gidney2025.HoareCompareSource
