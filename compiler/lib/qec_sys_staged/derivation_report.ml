(* `--report FILE`: the inputs, the listing and every value that `derive-contracts` derived, or the record that a refused
   machine point keeps (docs/design/PROGRAM_STAGE_FOLDERS.md, "Machine points"). *)

open Compile_output

let quoted = Json_text.quoted
let record = Json_text.Spaced.record
let list = Json_text.Spaced.list
let numbers fields = record (List.map (fun (k, v) -> (k, string_of_int v)) fields)
let md5 text = Digest.to_hex (Digest.string text)
let file_md5 path = quoted (md5 (Artifact_io.read_file path))

let write (path : string) (text : string) =
  Out_channel.with_open_bin path (fun out -> output_string out (text ^ "\n"))

(* The status, the refusal and the md5 of the machine and of the point; no listing is written. *)
let write_refusal (options : System_options.t) (message : string) =
  let md5_if_read path = try file_md5 path with _ -> "null" in
  let text =
    record
      [
        ("status", quoted "REFUSED");
        ("message", quoted message);
        ("machine_md5", md5_if_read options.machine);
        ("point_md5", Json_text.option md5_if_read options.point);
      ]
  in
  Option.iter (fun path -> try write path text with Sys_error _ -> ()) options.report

let root_figure (service, demand, capacity, exact, basis) =
  ( service,
    record
      [
        ("program_plus_maintenance", string_of_int demand);
        ("capacity", string_of_int capacity);
        ("exact", string_of_bool exact);
        ("made_of", quoted basis);
      ] )

let text (options : System_options.t) ~(machine : string) ~(listing : string) (c : contract_summary) : string
    =
  let one_line block = String.concat " " (List.map String.trim (String.split_on_char '\n' block)) in
  let gadget (name, fields) = "  " ^ quoted name ^ ": " ^ numbers fields in
  record
    [
      ("options", list (List.map quoted options.passes));
      ("maintenance", quoted (System_options.maintenance_name options.maintenance));
      ("qec_md5", file_md5 options.source);
      ("machine_md5", quoted (md5 machine));
      ("point_md5", Json_text.option file_md5 options.point);
      ("budgets_md5", Json_text.option file_md5 options.budgets);
      ("budgets_checked", string_of_int c.c_budgets);
      ("listing_md5", quoted (md5 listing));
      ("program", numbers c.c_program);
      ("unreached", list (List.map quoted c.c_unreached));
      ( "capacity_fallback",
        list
          (List.map
             (fun (u, service, what) ->
               record [ ("unit", quoted u); ("service", quoted service); ("operation", quoted what) ])
             c.c_fallback) );
      ("qubits_at_machine", list (List.map (fun (u, _) -> quoted u) c.c_at_machine));
      ("qubits_at_machine_why", record (List.map (fun (u, why) -> (u, quoted why)) c.c_at_machine));
      ("qubits_rule", quoted c.c_qubits_rule);
      ("qubits_per_instance", numbers (List.map (fun (u, _, w) -> (u, w)) c.c_per_instance));
      ("required_machine_inputs", list (List.map (fun b -> quoted (one_line b)) c.c_required_inputs));
      ("round_room", Json_text.option string_of_int c.c_round_room);
      ("root_precheck", record (List.map root_figure c.c_root));
      ("contracts", "{\n" ^ String.concat ",\n" (List.map gadget c.c_gadgets) ^ "\n}");
    ]
