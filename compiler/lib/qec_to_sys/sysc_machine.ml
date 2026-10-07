(* The machine as an input of the staged compiler (design section 2).

   Every latency and capacity is authored; nothing here has a default.  The
   service model is the resource VM's (ftq_vm/ocaml/resource_vm.ml, `demand`),
   so a schedule admitted here is admitted by the same arithmetic there.  One
   capacity is stricter than the VM: `routes`, when declared, bounds the number
   of route operations in flight.  Two optional fields are carried but not
   scheduled on: `classical_memory` is an admission capacity that only the
   resource VM checks (owner decision 2026-10-02), so a schedule admitted here
   can still be refused there on classical memory; `decoder_window_rounds` only
   sizes the printed `buffer_bits` of `spec maintenance`.  Every other authored
   field is used by the schedule. *)

type t =
  { gate1q_ns : int
  ; gate2q_ns : int
  ; measure_ns : int
  ; reset_ns : int
  ; route_ns : int
  ; decoder_ns : int
  ; magic_ns : int
  ; frame_ns : int
  ; qubits : int
  ; max_parallel_gates : int
  ; decoders : int
  ; factories : int
  ; classical_bw : int           (* bits/us *)
  ; routing_bw : int             (* qubits/us *)
  ; ancilla_bw : int             (* qubits/us *)
  ; decoder_bw : int option      (* bits/us, one decoding job's input rate *)
  ; routes : int option          (* route operations in flight *)
  ; classical_memory : int option       (* bits of live classical state; an admission capacity *)
  ; decoder_window_rounds : int option  (* rounds of syndrome history per maintained block *)
  ; kvs : (string * int) list    (* the authored declaration, for the output block *)
  ; factory : Factory_decl.t option
  ; factory_ccz : Factory_decl.t option
  ; factory_autoccz : Factory_decl.t option }

let refuse = Sysc_ir.refuse

let of_text (text : string) : t =
  let kvs = Machine_decl.required_of_text text in
  let get k = match List.assoc_opt k kvs with
    | Some v -> v
    | None -> refuse "machine: `%s` is required by the staged compiler" (Machine_decl.output_name k) in
  let pos k = let v = get k in
    if v <= 0 then refuse "machine: `%s` must be positive" (Machine_decl.output_name k); v in
  let frame_ns = match List.assoc_opt "pauli_frame_update" kvs with
    | Some v when v > 0 -> v
    | Some _ -> refuse "machine: `pauli_frame_update_ns` must be positive"
    | None -> refuse "machine: `pauli_frame_update_ns` is required by the staged compiler" in
  (match List.assoc_opt "bandwidth" kvs, List.assoc_opt "classical_data_bandwidth" kvs with
   | Some a, Some b when a <> b -> refuse "machine: `bandwidth` %d differs from `classical_data_bandwidth` %d" a b
   | _ -> ());
  { gate1q_ns = pos "gate1q"; gate2q_ns = pos "gate2q"; measure_ns = pos "measure"
  ; reset_ns = pos "request_ancilla"; route_ns = pos "transit"; decoder_ns = pos "react"
  ; magic_ns = pos "request_magic"; frame_ns
  ; qubits = get "qubits"; max_parallel_gates = pos "max_parallel_gates"
  ; decoders = pos "decoders"; factories = get "factories"
  ; classical_bw = pos "classical_data_bandwidth"; routing_bw = pos "qubit_routing_bandwidth"
  ; ancilla_bw = pos "ancilla_bandwidth"
  ; decoder_bw = List.assoc_opt "decoder_bandwidth" kvs
  ; routes = List.assoc_opt "routes" kvs
  ; classical_memory = List.assoc_opt "classical_memory" kvs
  ; decoder_window_rounds = List.assoc_opt "decoder_window_rounds" kvs
  ; kvs
  ; factory = Factory_decl.of_text text
  ; factory_ccz = Factory_decl.of_text_named "factory_ccz" text
  ; factory_autoccz = Factory_decl.of_text_named "factory_autoccz" text }

(* ---- the service model ---- *)

(* The six VM services, then the stricter route count. *)
let n_services = 7
let service_names =
  [| "max_parallel_gates"; "factories"; "decoders"; "classical_data_bandwidth";
     "qubit_routing_bandwidth"; "ancilla_bandwidth"; "routes" |]

let capacity (m : t) : int array =
  [| m.max_parallel_gates; m.factories; m.decoders; m.classical_bw; m.routing_bw; m.ancilla_bw;
     (match m.routes with Some r -> r | None -> max_int) |]

(* ceil(1000 * count / duration): a transfer rate in units per microsecond. *)
let rate (count : int) (duration : int) : int =
  if duration <= 0 then refuse "a service with traffic needs a positive duration";
  let n = Gexpr.checked_mul 1000 count in
  n / duration + (if n mod duration = 0 then 0 else 1)

let factory_for (m : t) (kind : int) : Factory_decl.t =
  match kind, m.factory_ccz, m.factory with
  | 1, Some f, _ -> f
  | 2, _, _ -> (match m.factory_autoccz with
      | Some f -> f
      | None -> refuse "an AutoCCZ request needs `spec factory_autoccz` in the machine file")
  | _, _, Some f -> f
  | _ -> refuse "request_magic requires an explicit `spec factory` contract in the machine file"

let factory_field (f : Factory_decl.t) (k : string) : int =
  match List.assoc_opt k (Factory_decl.fields f) with Some v -> v | None -> 0

(* Option `factory-holds` (off by default): a `request_magic` of a kind holds for that kind's
   factory contract latency, not for the machine-wide `magic_state_latency_ns` (which then only
   serves a contract that declares no latency).  A machine whose factories differ in latency
   (CainXu: |CCZ> a 240 ms batch, |T> 1 us) is otherwise either refused or overcharged.  The
   resource VM must charge the same per request: listings compiled with it check only under a VM
   that times a request by its chosen factory's latency. *)
let factory_holds = ref false
let magic_hold (m : t) (kind : int) : int =
  if not !factory_holds then m.magic_ns
  else match factory_field (factory_for m kind) "latency" with
    | l when l > 0 -> l
    | _ -> m.magic_ns

(* The facts of one timed operation: its duration, its per-service demand while
   it runs, and its change to the live qubit count at its start. *)
type demand = { dur : int; services : int array; live_delta : int }

let zero_services () = Array.make n_services 0
