(* service_check factory|tables|batch --machine M MODEL: the classical evaluators of a machine's services
   (Factory_yield, Table_delivery, Factory_batch) on a model file; prints a JSON verdict, exits 1 on a refusal.

   A model is `key=value` lines; a line `phase NAME key=value ...` or `family NAME key=value ...` adds
   an entry.  A factory model's `kind` names the machine's contract (`factory`, `factory_ccz`,
   `factory_autoccz`, `factory_y`), which gives the factories, the latency and the output qubits
   unless the model states them. *)
open Formalrv_compile

let words line = String.split_on_char ' ' line |> List.filter (fun w -> w <> "")

let kv w =
  match String.index_opt w '=' with
  | Some i -> (String.sub w 0 i, String.sub w (i + 1) (String.length w - i - 1))
  | None -> failwith ("service_check: expected key=value, got `" ^ w ^ "`")

(* the top-level keys and the named entries of a model *)
let parse text =
  let lines = String.split_on_char '\n' text |> List.map String.trim |> List.filter (fun l -> l <> "") in
  List.fold_right
    (fun line (top, entries) ->
      match words line with
      | tag :: name :: rest when tag = "phase" || tag = "family" -> (top, (name, List.map kv rest) :: entries)
      | [ w ] -> (kv w :: top, entries)
      | _ -> failwith ("service_check: cannot read `" ^ line ^ "`"))
    lines ([], [])

let int_of k v =
  match int_of_string_opt v with
  | Some n -> n
  | None -> failwith ("service_check: `" ^ k ^ "` is not an integer: " ^ v)

let need kvs k =
  match List.assoc_opt k kvs with
  | Some v -> int_of k v
  | None -> failwith ("service_check: `" ^ k ^ "` is required")

let opt kvs k = Option.map (int_of k) (List.assoc_opt k kvs)
let or_else o d = match o with Some v -> v | None -> d
let str_list xs = String.concat ", " (List.map (Printf.sprintf "%S") xs)

let factory_model (machine : Sysc_machine.t) top entries : Factory_yield.t =
  let kind = or_else (List.assoc_opt "kind" top) "factory" in
  let contract =
    match kind with
    | "factory" -> machine.Sysc_machine.factory
    | "factory_ccz" -> machine.Sysc_machine.factory_ccz
    | "factory_autoccz" -> machine.Sysc_machine.factory_autoccz
    | "factory_y" -> machine.Sysc_machine.factory_y
    | k -> failwith ("service_check: unknown factory kind `" ^ k ^ "`")
  in
  let field k = match contract with Some f -> Sysc_machine.factory_field f k | None -> 0 in
  let latency_ns = or_else (opt top "latency_ns") (field "latency") in
  {
    Factory_yield.factories = or_else (opt top "factories") machine.Sysc_machine.factories;
    latency_ns;
    reject_ns = or_else (opt top "reject_ns") latency_ns;
    reject_ppm = need top "reject_ppm";
    buffer = or_else (opt top "buffer") 0;
    output_qubits = or_else (opt top "output_qubits") (field "output_qubits");
    spare_qubits = opt top "spare_qubits";
    stall_ppm = need top "stall_ppm";
    phases =
      List.map
        (fun (name, kvs) ->
          {
            Factory_yield.name;
            states = need kvs "states";
            window_ns = need kvs "window_ns";
            repeats = or_else (opt kvs "repeats") 1;
          })
        entries;
  }

(* `requests=N`: the reserve that carries a run the VM checked under the supply rule, with its N
   requests, through the factory's rejections (`Factory_yield.reserve`) *)
let reserve_json m top =
  match opt top "requests" with
  | None -> ("", [])
  | Some requests -> (
      match Factory_yield.reserve m ~requests with
      | None -> (", \"reserve\": null", [ "no reserve keeps the stall within the target" ])
      | Some v ->
          ( Printf.sprintf
              ", \"reserve\": {\"requests\": %d, \"per_slot\": %d, \"k\": %d, \"extra_ns\": %d, \
               \"extra_qubits\": %d, \"stall_bound\": %.3g, \"exact\": %b}"
              requests v.Factory_yield.per_slot v.Factory_yield.k v.Factory_yield.extra_ns
              v.Factory_yield.extra_qubits v.Factory_yield.stall_bound v.Factory_yield.exact,
            [] ))

let run_factory machine top entries =
  let m = factory_model machine top entries in
  let r0 = Factory_yield.eval m in
  let reserve, refused = reserve_json m top in
  let r = { r0 with Factory_yield.refusals = r0.Factory_yield.refusals @ refused } in
  Printf.printf
    "{\"model\": \"factory_yield\", \"status\": %S, \"per_state_ns\": %.3f, \"states_per_s\": %.3f, \
     \"buffer_qubits\": %d, \"phases\": [%s], \"refusals\": [%s]%s}\n"
    (if r.Factory_yield.refusals = [] then "ADMITTED" else "REFUSED")
    r.Factory_yield.per_state_ns r.Factory_yield.states_per_s r.Factory_yield.buffer_qubits
    (String.concat ", "
       (List.map
          (fun (p : Factory_yield.phase_result) ->
            Printf.sprintf
              "{\"name\": %S, \"attempts\": %d, \"needed\": %d, \"mean_ok\": %b, \"stall_bound\": %.3g}"
              p.phase.name p.attempts p.needed p.mean_ok p.stall_bound)
          r.Factory_yield.results))
    (str_list r.Factory_yield.refusals) reserve;
  r.Factory_yield.refusals = []

let table_model (machine : Sysc_machine.t) top entries : Table_delivery.t =
  {
    Table_delivery.memory_bits =
      (match opt top "memory_bits" with Some b -> Some b | None -> machine.Sysc_machine.classical_memory);
    bandwidth_bits_per_us = or_else (opt top "bandwidth_bits_per_us") machine.Sysc_machine.classical_bw;
    run_ns = need top "run_ns";
    generator_bits_per_us = opt top "generator_bits_per_us";
    families =
      List.map
        (fun (name, kvs) ->
          {
            Table_delivery.name;
            tables = need kvs "tables";
            entries = need kvs "entries";
            word_bits = need kvs "word_bits";
            reads = need kvs "reads";
            entry_ns = need kvs "entry_ns";
            concurrent = or_else (opt kvs "concurrent") 1;
            stored = or_else (opt kvs "stored") 0 <> 0;
          })
        entries;
  }

let run_tables machine top entries =
  let r = Table_delivery.eval (table_model machine top entries) in
  Printf.printf
    "{\"model\": \"table_delivery\", \"status\": %S, \"held_bits\": %d, \"delivered_bits\": %d, \
     \"peak_bits_per_us\": %d, \"generated_bits_per_us\": %d, \"precompute_ns\": %d, \"refusals\": [%s]}\n"
    (if r.Table_delivery.refusals = [] then "ADMITTED" else "REFUSED")
    r.Table_delivery.held_bits r.Table_delivery.delivered_bits r.Table_delivery.peak_bits_per_us
    r.Table_delivery.generated_bits_per_us r.Table_delivery.precompute_ns (str_list r.Table_delivery.refusals);
  r.Table_delivery.refusals = []

(* `batch`: the consumed-batch bound (Factory_batch) of a validated listing; `runtime_ns` and `requests` are the VM
   verdict's, the batch size is the machine's `factories` and the batch time the contract's `latency`, unless stated.
   The contract must declare the supply (`output_period`, `delivery`), which the bound's argument reads. *)
let run_batch (machine : Sysc_machine.t) top =
  let kind = or_else (List.assoc_opt "kind" top) "factory_ccz" in
  let contract =
    match kind with
    | "factory" -> machine.Sysc_machine.factory
    | "factory_ccz" -> machine.Sysc_machine.factory_ccz
    | "factory_autoccz" -> machine.Sysc_machine.factory_autoccz
    | "factory_y" -> machine.Sysc_machine.factory_y
    | k -> failwith ("service_check: unknown factory kind `" ^ k ^ "`")
  in
  let supply = match contract with Some f -> Sysc_machine.supply_declared f | None -> false in
  let field k = match contract with Some f -> Sysc_machine.factory_field f k | None -> 0 in
  let r =
    Factory_batch.eval
      {
        Factory_batch.runtime_ns = need top "runtime_ns";
        requests = need top "requests";
        batch = or_else (opt top "batch") machine.Sysc_machine.factories;
        batch_ns = or_else (opt top "batch_ns") (field "latency");
      }
  in
  let refusals =
    r.Factory_batch.refusals
    @ if supply then [] else [ "the contract `" ^ kind ^ "` declares no supply (output_period, delivery)" ]
  in
  Printf.printf
    "{\"model\": \"consumed_batch\", \"status\": %S, \"batches\": %d, \"pauses\": %d, \"bound_ns\": %d, \
     \"refusals\": [%s]}\n"
    (if refusals = [] then "ADMITTED" else "REFUSED")
    r.Factory_batch.batches r.Factory_batch.pauses r.Factory_batch.bound_ns (str_list refusals);
  refusals = []

let () = Refusal.report_uncaught "service_check"

let () =
  let usage () = failwith "usage: service_check factory|tables|batch --machine M MODEL" in
  match Array.to_list Sys.argv with
  | [ _; which; "--machine"; machine; model ] ->
      let machine = Sysc_machine.of_text (Artifact_io.read_file machine) in
      let top, entries = parse (Artifact_io.read_file model) in
      let ok =
        match which with
        | "factory" -> run_factory machine top entries
        | "tables" -> run_tables machine top entries
        | "batch" -> run_batch machine top
        | _ -> usage ()
      in
      exit (if ok then 0 else 1)
  | _ -> usage ()
