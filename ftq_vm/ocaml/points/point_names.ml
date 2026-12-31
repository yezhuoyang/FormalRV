(* The files of a point folder, and what a stored verdict must say. *)

open Verdict_json

let report_name = "compile.report.json"
let verdict_name = "vm.json"
let inputs_ref = "inputs.ref.json"
let machine_ref = "machine.ref.json"
let listing_ref = "listing.ref.json"
let validated = "RESOURCE_VALIDATED"
let refused = "REFUSED"
let marker = "SWAPPING"
let machine_suffix = Program_source.machine_suffix
let stage_extensions = Program_source.suffixes

(* The block `"provenance"` the VM writes into its own JSON (always under --require-specs, also in
   a refusal).  Every field is required; the values a point needs are given here, the three md5s
   are recomputed.  --exact-footprints is recorded in provenance but not required: at paper size it
   runs over 7.5 h and 18 GB without a verdict (GE2021); a gadget's qubits contract is
   then checked against the VM's region bound, which is never below the per-instance footprint. *)
let provenance_values =
  [
    ("mode", Str "default");
    ("require_specs", Bool true);
    ("bounds_only", Bool false);
    ("loc_count_only", Bool false);
  ]

(* Which VM ran: the sha1 the binary carries of each source file it was built from, against the
   tree's file. *)
let vm_sources =
  [ ("vm_source_sha1", "ftq_vm/ocaml/resource_vm.ml"); ("vm_symsum_sha1", "ftq_vm/ocaml/symsum.ml") ]

let services =
  [
    "gates";
    "factories";
    "decoders";
    "classical_data_bandwidth";
    "qubit_routing_bandwidth";
    "ancilla_bandwidth";
  ]

let gadget_spec = [ "qubits"; "runtime"; "service_window" ] @ services (* the generated block *)
let program_spec = [ "qubits"; "runtime" ]

(* VM figure -> the machine field that bounds it (`service_reservations` uses the machine's names) *)
let reservations =
  [
    "max_parallel_gates";
    "factories";
    "decoders";
    "classical_data_bandwidth";
    "qubit_routing_bandwidth";
    "ancilla_bandwidth";
  ]

let scripts = [ ".py"; ".pyw"; ".bat"; ".cmd"; ".ps1"; ".sh" ]
let md5 (data : string) : string = Digest.to_hex (Digest.string data)
let sha1 = Sha1.hex
