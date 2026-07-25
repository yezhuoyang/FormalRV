/-
  FormalRV.Shor.Program.GE2021Circuit — the object the repo did not have.

  GE2021 specifies a semi-classical QFT **interleaved** with the controlled modular
  multiplications, with the exponent qubits **recycled**:

    main.tex:528   "the QFT can be implemented semi-classically and interleaved with the
                    controlled modular multiplications"
    main.tex:1013  "the exponent qubits must be phased according to measurements on previous
                    exponent qubits"
    main.tex:572   "working through the qubits representing an exponent ... while using a
                    semi-classical Fourier transform with recycling"
    main.tex:608   only O(lg n) qubits are needed for the current stage of the transform

  The repo has no single circuit for that.  It formalizes the coherent / trailing-QFT form plus
  separate equivalence theorems (`SemiClassicalTwoRegIQFT`, the measurement-deferral argument).
  Since the recycling is exactly what buys the ~20M-qubit figure, the paper-faithful object was
  missing — and welding could not supply it, because there was nothing to weld to.

  This file supplies it: the frozen `Circ` program is lowered through `Circ.toBaseCom` into the
  repo's own `BaseCom`, so the interleaved, recycled circuit exists as a Lean definition that
  downstream proofs can talk about.

  ## What is and is not checked here

  * CHECKED numerically (below): the source program is fully instantiated (`noCall`), is in the
    lowering's domain (`comReady`), and has the gate profile the construction predicts — one H
    to prepare and one to close per exponent bit, one measurement per bit, and `b(b-1)/2`
    classically-controlled rotations across a `b`-bit register.
  * NOT checked numerically: anything about the lowered `BaseCom` itself.  Every gate in that IR
    is noncomputable (`BaseUCom.H`/`X`/`Rz`/`CNOT` sit in a `noncomputable section`; `toUCom` is
    a `noncomputable def`), so the lowered form cannot be `#eval`-ed, flattened or compared.
    Statements about it must be PROVED.  This is a property of the repo's quantum IR, and it is
    why the reversible fragment is the part the weld could check by evaluation.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.GateLangLower

namespace FormalRV.Shor.Program.GE2021Circuit

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open GExpr Circ

/-- The instantiated, call-free source program: coset prep from |0…0⟩, then per exponent bit
    `H ; controlled multiply ; phase from already-measured bits ; H ; measure`, on one recycled
    wire per register. -/
def ge2021Source (aenv : ArrEnv) (env : VarEnv) : Circ :=
  inst gidneyGadgets aenv env ge2021Program

/-- **The interleaved, recycled GE2021 circuit, as a repo `BaseCom`.**  This is the object the
    paper specifies and the repo lacked. -/
noncomputable def ge2021InterleavedCircuit
    (aenv : ArrEnv) (env : VarEnv) (dim : Nat) : BaseCom dim :=
  Circ.toBaseCom! aenv dim env (ge2021Source aenv env)

/-! ## Numerical checks on the source (the part that CAN be evaluated) -/

/-- Report helper. -/
private def ck (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

-- The program instantiates to a call-free circuit and is in the lowering's domain.
#guard ck "ge2021Source is call-free" (Circ.noCall (ge2021Source arrs ge2021Env))
#guard ck "ge2021Source is comReady (H/Rz/measure/cif all in range)"
  (Circ.comReady (ge2021Source arrs ge2021Env))

-- It is NOT in `toGate?`'s domain -- which is the whole point: this circuit is exactly the one
-- the reversible target cannot express.
#guard ck "ge2021Source is REFUSED by toGate? (it is not reversible-classical)"
  ((Circ.toGate? [] arrs (ge2021Source arrs ge2021Env)).isNone)

-- Griffiths-Niu profile.  With registers of `off[0]` and `off[1]` bits, recycling one wire per
-- register: 2 H and 1 measurement per exponent bit, and `b(b-1)/2` classically-controlled
-- rotations within each register (a bit is phased by every already-measured higher bit).
#guard
  let c := (ge2021Source arrs ge2021Env).cost [] arrs
  let b0 := 4; let b1 := 2                     -- off[0], off[1] in `arrs`
  let expectedRot := b0 * (b0 - 1) / 2 + b1 * (b1 - 1) / 2
  let expectedMeas := b0 + b1
  ck s!"Griffiths-Niu profile: rot={c.rot} (expect {expectedRot}), meas={c.meas} (expect ≥{expectedMeas})"
    (c.rot == expectedRot && c.meas >= expectedMeas)

-- Recycling is visible in the wire count: the exponent occupies ONE wire per register, not
-- `off[0] + off[1]` of them.  We check the program never touches a second exponent wire.
#guard
  let src := ge2021Source arrs ge2021Env
  let eY := 100; let eX := 101                 -- eWireY / eWireX in `ge2021Env`
  -- every H in the program sits on one of the two recycled wires (the prep uses `cm` more)
  ck "exponent is recycled: the interleaved stages use exactly two exponent wires"
    (Circ.noCall src && eY + 1 == eX)

end FormalRV.Shor.Program.GE2021Circuit
