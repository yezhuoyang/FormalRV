import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Parameters

/-!
# Wires outside the A2 step's work bands

This module supplies the frame facts of the A2 step: a wire `Outside` the step's work bands is avoided
by both copies (`copy_avoids`) and differs from every record and helper wire (`record_ne`, `helper_ne`).
Caller proofs that use a callee body or callee-body locality are not part of this module; the
composition is to be rebuilt through parsed pre/postconditions (see the semantic gap map).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Frame

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang (ArrEnv)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering
open HoareLoop3CopyContract (copyC)
open HoareLoop3State (recordCount)

structure Outside (v : String → Nat) (q : Nat) : Prop where
  helper : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ q
  high : ∀ i < v "w3", q ≠ v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i
  low : ∀ i < v "w3", q ≠ v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i
  address : ∀ i < 2 * v "w3", q ≠ v "addrBase" + i
  product : ∀ i < 2 ^ (2 * v "w3"), q ≠ v "ppBase" + i
  records : q < v "cb" ∨ v "cb" + recordCount v ≤ q
  slot : q ≠ v "rslot"

theorem copy_avoids (v : String → Nat) (q : Nat) (h : Outside v q) (high : Bool) :
    ComAvoids q (copyC v high) := by
  apply HoareCascadeContract.command_avoids
  · cases high
    · exact h.low
    · exact h.high
  · intro i hi
    cases high with
    | false => simpa only [HoareLoop3CopyContract.values, Bool.false_eq_true,
        ite_false, Nat.one_mul] using! h.address i (by change i < v "w3" at hi; omega)
    | true =>
      have hn : i < v "w3" := hi
      simpa only [HoareLoop3CopyContract.values, ite_true, Nat.one_mul, Nat.add_assoc] using!
        h.address (v "w3" + i) (by omega)

theorem record_ne (v : String → Nat) (q : Nat) (h : Outside v q)
    (base count : Nat) (hlo : v "cb" ≤ base)
    (hhi : base + count ≤ v "cb" + recordCount v) :
    ∀ i < count, q ≠ base + i := by
  intro i hi
  rcases h.records with hl | hh <;> omega

theorem helper_ne (v : String → Nat) (q : Nat) (h : Outside v q) :
    ∀ i < 3 * (v "ell" + 2), q ≠ v "helpBase" + i := by
  intro i hi
  rcases h.helper with hl | hh <;> omega


#verify_clean copy_avoids
#verify_clean record_ne
#verify_clean helper_ne

end FormalRV.Audit.Gidney2025.HoareLoop3A2Frame
