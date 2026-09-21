(* Shared resource assumptions, independent of the lowering implementation. *)
type services = { gates:int; factories:int; decoders:int; classical:int;
                  routing:int; ancilla:int }
type contract = { name:string; code:Code.block; minimum_rounds:int;
  ancillas_per_round:int; records_per_round:int; minimum_round_ns:int;
  services:services }

let valid p =
  let s=p.services in
  p.name<>"" && p.minimum_rounds>0 && p.ancillas_per_round>0 && p.minimum_round_ns>0 &&
  Code.check_count p.code>0 && p.records_per_round>=Code.check_count p.code &&
  (Code.check_wf p.code).wf_ok &&
  List.for_all (fun n -> n>=0) [s.gates;s.factories;s.decoders;s.classical;s.routing;s.ancilla]
