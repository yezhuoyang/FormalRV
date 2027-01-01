(* A factory that starts its next batch only once the last is consumed: the runtime bound it allows, from a
   listing the resource VM validated under the factory supply rule.

   Cain–Xu's CCZ factory (CX26 F20, Appendix F.1) makes `b` states in `T` and "as soon as the produced CCZ states
   are fully consumed, another batch is produced".  The VM's supply rule is a free-running slot per state
   (`docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`, rule 2), which can serve a schedule this factory cannot: a
   request of batch k may come before batch k - 1 is used up plus `T`.

   From a validated schedule with `R` requests, sorted, a pause of `T` before the first request of each batch
   k >= 1 gives a schedule of the consumed-batch factory (`FormalRV/Resource/Runtime/FactorySupply.lean`):
   - `consumed_batch_ready`: batch k starts when request k*b - 1 takes the last state of batch k - 1, and is
     finished by every request of batch k; batch 0 is finished by the VM's warm-up of `T`;
   - `pause_active`: at every instant of the paused schedule, what is active was active together at one instant
     of the validated one, so no peak the VM checked rises; an operation after another stays after it.
   The runtime grows by at most floor((R - 1) / b) pauses.  This module computes that bound; the VM's verdict
   gives the runtime and `R` (its opcode count `magic |CCZ>`), the machine `b` and `T`. *)

type t = { runtime_ns : int; requests : int; batch : int; batch_ns : int }
type result = { batches : int; pauses : int; bound_ns : int; refusals : string list }

let eval (m : t) : result =
  let refusals =
    (if m.batch <= 0 then [ "the batch size must be positive" ] else [])
    @ (if m.batch_ns <= 0 then [ "the batch time must be positive" ] else [])
    @
    if m.requests < 0 || m.runtime_ns < 0 then [ "the runtime and the request count must not be negative" ]
    else []
  in
  if refusals <> [] then { batches = 0; pauses = 0; bound_ns = 0; refusals }
  else
    let batches = (m.requests + m.batch - 1) / m.batch in
    let pauses = if m.requests = 0 then 0 else (m.requests - 1) / m.batch in
    { batches; pauses; bound_ns = m.runtime_ns + (pauses * m.batch_ns); refusals }
