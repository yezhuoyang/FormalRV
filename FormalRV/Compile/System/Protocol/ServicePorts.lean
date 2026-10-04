import FormalRV.Compile.System.Protocol.SystemSites
import FormalRV.QParamSpecSys.Execution.Protocol
import FormalRV.QParamSpecSys.Machine.DecoderInputTime

/-! Shared counted-port semantics for native `Service_ports`. Sizes are derived from the
same payload as emitted addresses. These constructor theorems are parametric; they do not
certify the OCaml normalizer, arbitrary source wiring, or unknown symbolic range ordering. -/
namespace FormalRV.Compile.ServicePorts

open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys

inductive Unit where
  | bits | qubits

def Space : Unit → Type
  | .bits => CReg
  | .qubits => Reg

structure Port (unit : Unit) where
  reg : Space unit
  base : IdxExpr
  count : IdxExpr

abbrev Payload (unit : Unit) := List (Port unit)

def widthFrom (ports : Payload unit) (initial : IdxExpr) : IdxExpr :=
  ports.foldl (fun n p ↦ .add n p.count) initial

def width (ports : Payload unit) : IdxExpr := widthFrom ports (.lit 0)

def keys (env : String → Nat) (ports : Payload unit) : List (Space unit × Nat) :=
  ports.flatMap fun p ↦ (List.range (p.count.eval env)).map fun i ↦
    (p.reg, p.base.eval env + i)

theorem widthFrom_correct (env : String → Nat) (ports : Payload unit) (initial : IdxExpr) :
    (widthFrom ports initial).eval env = initial.eval env + (keys env ports).length := by
  induction ports generalizing initial with
  | nil => simp [widthFrom, keys]
  | cons p rest ih =>
    simpa [widthFrom, keys, nexpr_eval, Nat.add_assoc] using
      ih (.add initial p.count)

theorem width_correct (env : String → Nat) (ports : Payload unit) :
    (width ports).eval env = (keys env ports).length := by
  simpa [width, nexpr_eval] using widthFrom_correct env ports (.lit 0)

theorem append_width (env : String → Nat) (a b : Payload unit) :
    (width (a ++ b)).eval env = (width a).eval env + (width b).eval env := by
  simp [width_correct, keys]

def exact (env : String → Nat) (expected : IdxExpr) (ports : Payload unit) : Bool :=
  (width ports).eval env == expected.eval env

/-- The same admission rule works for bits and qubits without identifying their units. -/
theorem exact_sound (env : String → Nat) (expected : IdxExpr) (ports : Payload unit)
    (accepted : exact env expected ports = true) :
    (keys env ports).length = expected.eval env := by
  simpa [exact, width_correct] using accepted

def emitRecord (p : Port .bits) : RecordBand :=
  ⟨.add p.base (.sub (.lit 1) p.count), .sub (.add p.base p.count) (.lit 1), p.reg⟩

theorem record_keys (env : String → Nat) (ports : Payload .bits) :
    Protocol.recordKeys env (ports.map emitRecord) = keys env ports := by
  induction ports with
  | nil => rfl
  | cons p rest ih =>
    have head : Protocol.bandKeys env (emitRecord p) = keys env [p] := by
      simpa [Protocol.bandKeys, emitRecord, RecordBand.lenOf, nexpr_eval, keys] using
        RangeEncoding.keys p.reg (p.base.eval env) (p.count.eval env)
    simpa [Protocol.recordKeys, keys] using congrArg₂ List.append head ih

theorem qubit_keys (env : String → Nat) (ports : Payload .qubits) :
    Lifetimes.keysOf env 1 (ports.map (fun p ↦ SystemSites.encode p.reg p.base p.count)) =
      keys env ports := by
  induction ports with
  | nil => rfl
  | cons p rest ih =>
    change siteKeysAt env 1 (SystemSites.encode p.reg p.base p.count) ++
      Lifetimes.keysOf env 1 (rest.map (fun p ↦ SystemSites.encode p.reg p.base p.count)) =
        ((List.range (p.count.eval env)).map (fun i ↦ (p.reg, p.base.eval env + i))) ++
          keys env rest
    rw [SystemSites.encode_keys]
    exact congrArg (List.append _) ih

/-- Transfer charging covers all emitted records, including concatenated flag payloads. -/
theorem decoder_transfer_covers (env : String → Nat) (ports : Payload .bits)
    (bandwidth : Nat) (positive : 0 < bandwidth) :
    (Protocol.recordKeys env (ports.map emitRecord)).length * 1000 ≤
      bandwidth * DecoderInputTime.transfer ((width ports).eval env) bandwidth := by
  rw [record_keys, width_correct]
  exact DecoderInputTime.covered _ _ positive

/-- Subtraction cannot justify discarding a range until endpoint order is established. -/
theorem empty_iff_equal (lo hi : Nat) (ordered : lo ≤ hi) : hi - lo = 0 ↔ hi = lo := by
  omega

#verify_clean width_correct
#verify_clean append_width
#verify_clean exact_sound
#verify_clean record_keys
#verify_clean qubit_keys
#verify_clean decoder_transfer_covers
#verify_clean empty_iff_equal

end FormalRV.Compile.ServicePorts
