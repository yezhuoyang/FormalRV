(* A contract's runtime above the native integer range (System_contracts.beyond_native).

   The reader takes a runtime written as a plain number of ns that does not fit a native
   integer; the contract's text, which is what the listing prints, keeps the authored digits;
   for the compiler's own comparisons the limit is the largest native integer.  A limit that
   fits is read as before.  Nothing else may leave the native range: a qubit count, a service,
   a lower bound or another unit is refused as it was. *)
open Formalrv_compile

let services =
  "gates: 7 total, factories: 1 total, decoders: 3 total, classical_data_bandwidth: 5 bits/us, " ^
  "qubit_routing_bandwidth: 6 qubits/us, ancilla_bandwidth: 4 qubits/us"

let spec ?(qubits = "12 total") ?(extra = "") runtime =
  "spec g:\n  resource { qubits: " ^ qubits ^ ", runtime: " ^ runtime ^ ", " ^ services ^ extra ^ " }\n"

let check label ok = if not ok then (Printf.printf "FAIL contract runtime: %s\n" label; exit 1)

let has fragment text =
  let n = String.length fragment in
  let rec find i = i + n <= String.length text && (String.sub text i n = fragment || find (i + 1)) in
  find 0

let refused label text =
  match System_contracts.parse text with
  | _ -> check (label ^ " is refused") false
  | exception Machine_decl.Bad _ -> ()

let one text = match System_contracts.parse text with
  | [ d ] -> d
  | l -> Printf.printf "FAIL contract runtime: %d declarations\n" (List.length l); exit 1

let () =
  let big = "50000000000000000000" in
  check "the test's number does not fit a native integer" (int_of_string_opt big = None);
  (* above the native range: read, kept digit for digit, the largest native integer inside *)
  let d = one (spec (big ^ " ns")) in
  check "a runtime of 5e19 ns is read" (d.System_contracts.name = "g");
  check "its text keeps the authored digits" (has ("runtime: " ^ big ^ " ns") d.System_contracts.text);
  check "for the compiler's comparisons it is the largest native integer"
    (List.assoc_opt "runtime" d.System_contracts.fields = Some max_int);
  check "the other fields are read as before"
    (List.assoc_opt "qubits" d.System_contracts.fields = Some 12
     && List.assoc_opt "decoders" d.System_contracts.fields = Some 3);
  (* a limit that fits: the value it always had *)
  let d = one (spec "4000000000000000000 ns") in
  check "a runtime of 4e18 ns is 4e18"
    (List.assoc_opt "runtime" d.System_contracts.fields = Some 4000000000000000000);
  check "and its text is the authored text" (has "runtime: 4000000000000000000 ns" d.System_contracts.text);
  (* nothing else leaves the native range *)
  refused "a qubit count of 5e19" (spec ~qubits:(big ^ " total") "1000 ns");
  refused "a service of 5e19"
    ("spec g:\n  resource { qubits: 12 total, runtime: 1000 ns, gates: " ^ big ^ " total, factories: 1 total, " ^
     "decoders: 3 total, classical_data_bandwidth: 5 bits/us, qubit_routing_bandwidth: 6 qubits/us, " ^
     "ancilla_bandwidth: 4 qubits/us }\n");
  refused "a lower bound of 5e19 ns" (spec ~extra:(", qubits_min: 0 total, runtime_min: " ^ big ^ " ns") (big ^ " ns"));
  refused "a runtime of 5e19 in another unit" (spec (big ^ " us"));
  refused "a runtime of 5e19 with an expression" (spec (big ^ " + 1 ns"));
  (* the program's contract has the same reading *)
  let p = one ("spec program:\n  resource { qubits: 12 total, runtime: " ^ big ^ " ns }\n") in
  check "the program's runtime of 5e19 ns is read and printed as written"
    (has ("runtime: " ^ big ^ " ns") p.System_contracts.text
     && List.assoc_opt "runtime" p.System_contracts.fields = Some max_int);
  (* the field is below the authored limit: it is not handed out as a callee's time *)
  (match System_contracts.constant_envelopes [ spec (big ^ " ns") ] with
   | _ -> check "a runtime above the native range has no envelope" false
   | exception Machine_decl.Bad _ -> ());
  check "a runtime that fits has its envelope"
    (System_contracts.constant_envelopes [ spec "1000 ns" ] = [ ("g", (12, 1000)) ]);
  print_endline
    "contract runtime: a limit of 5e19 ns is read, printed digit for digit and held as the largest native integer; 4e18 ns is 4e18; a qubit count, a service, a lower bound, another unit or an expression beyond the native range is refused"
