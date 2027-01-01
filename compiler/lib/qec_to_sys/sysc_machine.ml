(* The machine as an input of the staged compiler (design section 2).

   Every latency and capacity is authored; nothing here has a default.  The
   service model is the resource VM's (ftq_vm/ocaml/resource_vm.ml, `demand`),
   so a schedule admitted here is admitted by the same arithmetic there.  One
   capacity is stricter than the VM: `routes`, when declared, bounds the number
   of route operations in flight.  Two optional fields are carried but not
   scheduled on: `classical_memory` is an admission capacity that only the
   resource VM checks, so a schedule admitted here
   can still be refused there on classical memory; `decoder_window_rounds` only
   sizes the printed `buffer_bits` of `spec maintenance`.  Every other authored
   field is used by the schedule. *)

type t = {
  gate1q_ns : int;
  gate2q_ns : int;
  measure_ns : int;
  reset_ns : int;
  route_ns : int;
  decoder_ns : int;
  magic_ns : int;
  frame_ns : int;
  qubits : int;
  max_parallel_gates : int;
  decoders : int;
  factories : int;
  classical_bw : int; (* bits/us *)
  routing_bw : int; (* qubits/us *)
  ancilla_bw : int; (* qubits/us *)
  decoder_bw : int option (* bits/us, one decoding job's input rate *);
  routes : int option (* route operations in flight *);
  classical_memory : int option (* bits of live classical state; an admission capacity *);
  decoder_window_rounds : int option (* rounds of syndrome history per maintained block *);
  decoder_model : Decoder_latency.t option (* `decoder_latency_model`: the latency as F(input bits) *);
  idle_period :
    int option (* ns: `idle_period` of the file's `spec inputs.maintenance`, the storage cadence *);
  check_bases : int option;
      (* `check_bases` of the file's `spec inputs.maintenance`: 1, one ancilla set that measures X and Z checks in alternate rounds (CainXu2026 F22) *)
  kvs : (string * int) list (* the authored declaration, for the output block *);
  factory : Factory_decl.t option;
  factory_ccz : Factory_decl.t option;
  factory_autoccz : Factory_decl.t option;
  factory_y : Factory_decl.t option;
  premises : Premise_decl.t list (* `spec premise.NAME` blocks (docs/design/PREMISE_LAYER.md) *);
}

let refuse = Sysc_ir.refuse

(* `idle_period: P ns` of the machine file's `spec inputs.maintenance` block (the VM's idle cadence: an idle block
   runs a round every P ns).  A model input the paper states; no other field of the block is read here. *)
let inputs_maintenance_field (field : string) (text : string) : string option =
  let lines =
    List.map String.trim (String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' text)))
  in
  let rec block = function
    | "spec inputs.maintenance:" :: body :: _ -> Some body
    | _ :: rest -> block rest
    | [] -> None
  in
  match block lines with
  | None -> None
  | Some body ->
      List.find_map
        (fun f ->
          let f = String.trim f in
          let f =
            if String.length f > 0 && f.[0] = '{' then String.trim (String.sub f 1 (String.length f - 1))
            else f
          in
          let f = String.trim (List.hd (String.split_on_char '}' f)) in
          let f =
            if String.starts_with ~prefix:"resource" f then String.trim (String.sub f 8 (String.length f - 8))
            else f
          in
          let f =
            if String.length f > 0 && f.[0] = '{' then String.trim (String.sub f 1 (String.length f - 1))
            else f
          in
          match String.index_opt f ':' with
          | Some i when String.trim (String.sub f 0 i) = field ->
              Some (String.trim (String.sub f (i + 1) (String.length f - i - 1)))
          | _ -> None)
        (String.split_on_char ',' body)

(* `check_bases: B total` of the machine file's `spec inputs.maintenance` block: 1 is the one-basis model (one ancilla
   set measures a CSS code's X checks and its Z checks in alternate rounds, a full syndrome two rounds; CainXu2026
   F22); 2, or no field, both bases each round. *)
let check_bases_of_text (text : string) : int option =
  match inputs_maintenance_field "check_bases" text with
  | None -> None
  | Some v -> (
      match String.split_on_char ' ' v with
      | [ n; "total" ] -> (
          match int_of_string_opt n with
          | Some ((1 | 2) as b) -> Some b
          | _ ->
              refuse
                "machine: spec inputs.maintenance: check_bases is 1 (alternate rounds) or 2 (both each round)"
          )
      | _ -> refuse "machine: spec inputs.maintenance: check_bases must read `check_bases: N total`")

let idle_period_of_text (text : string) : int option =
  let lines =
    List.map String.trim (String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' text)))
  in
  let rec block = function
    | "spec inputs.maintenance:" :: body :: _ -> Some body
    | _ :: rest -> block rest
    | [] -> None
  in
  match block lines with
  | None -> None
  | Some body ->
      let fields = String.split_on_char ',' body in
      List.find_map
        (fun f ->
          let f = String.trim f in
          let f =
            if String.length f > 0 && f.[0] = '{' then String.trim (String.sub f 1 (String.length f - 1))
            else f
          in
          let f = String.trim (List.hd (String.split_on_char '}' f)) in
          let f =
            if String.starts_with ~prefix:"resource" f then String.trim (String.sub f 8 (String.length f - 8))
            else f
          in
          let f =
            if String.length f > 0 && f.[0] = '{' then String.trim (String.sub f 1 (String.length f - 1))
            else f
          in
          match String.index_opt f ':' with
          | Some i when String.trim (String.sub f 0 i) = "idle_period" -> (
              let v = String.trim (String.sub f (i + 1) (String.length f - i - 1)) in
              match String.split_on_char ' ' v with
              | [ n; "ns" ] -> (
                  match int_of_string_opt n with
                  | Some p when p > 0 -> Some p
                  | _ ->
                      refuse "machine: spec inputs.maintenance: idle_period must be a positive number of ns")
              | _ -> refuse "machine: spec inputs.maintenance: idle_period must read `idle_period: N ns`")
          | _ -> None)
        fields

let of_text (text : string) : t =
  let kvs = Machine_decl.required_of_text text in
  let get k =
    match List.assoc_opt k kvs with
    | Some v -> v
    | None -> refuse "machine: `%s` is required by the staged compiler" (Machine_decl.output_name k)
  in
  let pos k =
    let v = get k in
    if v <= 0 then refuse "machine: `%s` must be positive" (Machine_decl.output_name k);
    v
  in
  let frame_ns =
    match List.assoc_opt "pauli_frame_update" kvs with
    | Some v when v > 0 -> v
    | Some _ -> refuse "machine: `pauli_frame_update_ns` must be positive"
    | None -> refuse "machine: `pauli_frame_update_ns` is required by the staged compiler"
  in
  (match (List.assoc_opt "bandwidth" kvs, List.assoc_opt "classical_data_bandwidth" kvs) with
  | Some a, Some b when a <> b ->
      refuse "machine: `bandwidth` %d differs from `classical_data_bandwidth` %d" a b
  | _ -> ());
  {
    gate1q_ns = pos "gate1q";
    gate2q_ns = pos "gate2q";
    measure_ns = pos "measure";
    reset_ns = pos "request_ancilla";
    route_ns = pos "transit";
    decoder_ns = pos "react";
    magic_ns = pos "request_magic";
    frame_ns;
    qubits = get "qubits";
    max_parallel_gates = pos "max_parallel_gates";
    decoders = pos "decoders";
    factories = get "factories";
    classical_bw = pos "classical_data_bandwidth";
    routing_bw = pos "qubit_routing_bandwidth";
    ancilla_bw = pos "ancilla_bandwidth";
    decoder_bw = List.assoc_opt "decoder_bandwidth" kvs;
    routes = List.assoc_opt "routes" kvs;
    classical_memory = List.assoc_opt "classical_memory" kvs;
    decoder_window_rounds = List.assoc_opt "decoder_window_rounds" kvs;
    decoder_model =
      (match Machine_decl.latency_model_of_text text with
      | None -> None
      | Some f -> ( try Some (Decoder_latency.parse f) with Decoder_latency.Bad msg -> refuse "%s" msg));
    idle_period = idle_period_of_text text;
    check_bases = check_bases_of_text text;
    kvs;
    factory = Factory_decl.of_text text;
    factory_ccz = Factory_decl.of_text_named "factory_ccz" text;
    factory_autoccz = Factory_decl.of_text_named "factory_autoccz" text;
    factory_y = Factory_decl.of_text_named "factory_y" text;
    premises = Premise_decl.of_text text;
  }

(* The premise `name` of the machine file, for `premise=NAME`. *)
let premise (m : t) (name : string) : Premise_decl.t =
  match List.find_opt (fun (p : Premise_decl.t) -> p.Premise_decl.name = name) m.premises with
  | Some p -> p
  | None -> refuse "`premise=%s` names no `spec premise.%s` of the machine file" name name

(* The service model *)

(* The six VM services, then the stricter route count. *)
let n_services = 7

let service_names =
  [|
    "max_parallel_gates";
    "factories";
    "decoders";
    "classical_data_bandwidth";
    "qubit_routing_bandwidth";
    "ancilla_bandwidth";
    "routes";
  |]

let capacity (m : t) : int array =
  [|
    m.max_parallel_gates;
    m.factories;
    m.decoders;
    m.classical_bw;
    m.routing_bw;
    m.ancilla_bw;
    (match m.routes with Some r -> r | None -> max_int);
  |]

(* ceil(1000 * count / duration): a transfer rate in units per microsecond. *)
let rate (count : int) (duration : int) : int =
  if duration <= 0 then refuse "a service with traffic needs a positive duration";
  let n = Gexpr.checked_mul 1000 count in
  (n / duration) + if n mod duration = 0 then 0 else 1

(* The decoder's latency for a job of [bits] input bits (`decoder_latency_model`, F(bits);
   without it the constant `decoder_latency_ns`), after its input has arrived. *)
let decode_latency (m : t) (bits : int) : int =
  match m.decoder_model with
  | None -> m.decoder_ns
  | Some f -> ( try Decoder_latency.eval f bits with Decoder_latency.Bad msg -> refuse "%s" msg)

(* The same for a width that may be symbolic: F with `n` the width.  A `log2` term is taken at
   its argument's literal value, else at its literal upper bound (F is nondecreasing, so the
   bound charges at least the latency of every width); one with neither is refused. *)
let decode_latency_idx (m : t) (bits : Gexpr.idx) : Gexpr.idx =
  match m.decoder_model with
  | None -> Gexpr.Lit m.decoder_ns
  | Some f ->
      let open Gexpr in
      let rec go = function
        | Lit c -> Lit c
        | Var _ -> bits
        | Add (a, b) -> Add (go a, go b)
        | Mul (a, b) -> Mul (go a, go b)
        | Div (a, b) -> Div (go a, go b)
        | Pow (a, b) -> Pow (go a, go b)
        | Arr (_, a) -> (
            let a = fold (go a) in
            match fold a with
            | Lit x -> Lit (Decoder_latency.ceil_log2 x)
            | _ -> (
                match Sysc_ir.upper (Sysc_ir.bound_all_presence a) with
                | Some u -> Lit (Decoder_latency.ceil_log2 u)
                | None ->
                    refuse "decoder_latency_model: log2 of the symbolic width %s, which has no literal bound"
                      (pp a)))
        | e -> refuse "decoder_latency_model: unsupported term %s" (pp e)
      in
      fold (go f.Decoder_latency.expr)

(* A streamed decode (`stream-decodes`; the VM's stage SD, docs/design/STREAMED_DECODE.md) of [bits]
   bits over [rounds] rounds that wrote them within [window] ns: its duration after its last round
   and the decoders it holds over [start - window, start + duration], as the VM computes them.  With
   `decoder_latency_model` the stream is decoded in jobs of `decoder_window_rounds` rounds (every
   round without it): the last job's latency F(its bits) follows the last round, and at least
   ceil(F / the jobs' arrival interval) decoders run so the jobs keep pace.  With
   `decoder_bandwidth`, enough decoders to take the bits within the window, and any remainder of
   the input after the window added. *)
let streamed_decode (m : t) ~(rounds : int) ~(bits : int) ~(window : int) : int * int =
  let mul = Gexpr.checked_mul in
  let latency, jobs =
    match m.decoder_model with
    | None -> (m.decoder_ns, 1)
    | Some _ ->
        let r = max 1 rounds in
        let w = match m.decoder_window_rounds with Some w when w > 0 -> min w r | _ -> r in
        let lat = decode_latency m ((mul bits w + r - 1) / r) in
        let arrival = max 1 (mul window w / r) in
        (lat, max 1 ((lat + arrival - 1) / arrival))
  in
  match m.decoder_bw with
  | Some bw ->
      let per_window = mul window bw in
      let k = max jobs ((mul bits 1000 + per_window - 1) / per_window) in
      let per = (mul bits 1000 + mul k bw - 1) / mul k bw in
      (latency + max 0 (per - window), k)
  | None -> (latency, jobs)

(* The contract serving a request of [kind]: |CCZ> by `spec factory_ccz` and |Y+> by
   `spec factory_y` when declared, otherwise by `spec factory` (the |T> contract: one block out);
   |AutoCCZ> only by `spec factory_autoccz`. *)
let factory_for (m : t) (kind : int) : Factory_decl.t =
  match (kind, m.factory_ccz, m.factory) with
  | 1, Some f, _ -> f
  | 3, _, _ when m.factory_y <> None -> Option.get m.factory_y
  | 2, _, _ -> (
      match m.factory_autoccz with
      | Some f -> f
      | None -> refuse "an AutoCCZ request needs `spec factory_autoccz` in the machine file")
  | _, _, Some f -> f
  | _ ->
      refuse
        "the program takes magic states, and the machine has no factory for them: declare `spec factory` in \
         the machine file"

let factory_field (f : Factory_decl.t) (k : string) : int =
  match List.assoc_opt k (Factory_decl.fields f) with Some v -> v | None -> 0

(* Option `factory-holds` (off by default): a `request_magic` of a kind holds for that kind's
   factory contract latency, not for the machine-wide `magic_state_latency_ns` (which then only
   serves a contract that declares no latency).  A machine whose factories differ in latency
   (CainXu: |CCZ> a 240 ms batch, |T> 1 us) is otherwise either refused or overcharged.  The
   resource VM must charge the same per request: listings compiled with it check only under a VM
   that times a request by its chosen factory's latency. *)
let factory_holds = ref false

(* Option `factory-supply`: a contract that declares `output_period` and `delivery` keeps its factories
   running for the whole program, each keeping one finished state until a request takes it (the VM's
   rule 2): a request holds its output for `delivery` and one factory slot for `output_period`, and
   the factories' load (Machine_text.supply_load) is carried for the whole run. *)
let factory_supply = ref false
let supply_declared (f : Factory_decl.t) = List.mem_assoc "output_period" (Factory_decl.fields f)

let slot_ns (m : t) (kind : int) : int option =
  if not !factory_supply then None
  else
    let f = factory_for m kind in
    if supply_declared f then Some (factory_field f "output_period") else None

let magic_hold (m : t) (kind : int) : int =
  if slot_ns m kind <> None then factory_field (factory_for m kind) "delivery"
  else if not !factory_holds then m.magic_ns
  else match factory_field (factory_for m kind) "latency" with l when l > 0 -> l | _ -> m.magic_ns

(* The facts of one timed operation: its duration, its per-service demand while
   it runs, and its change to the live qubit count at its start. *)
type demand = { dur : int; services : int array; live_delta : int }

let zero_services () = Array.make n_services 0
