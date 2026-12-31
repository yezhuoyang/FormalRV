open Formalrv_compile
open Test_support

let specs =
  "spec flip:\n\
  \  resource { qubits: 7 total, runtime: 50 ns, gates: 0 total, factories: 0 total, decoders: 0 total, \
   classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us \
   }\n\
   spec program:\n\
  \  resource { qubits: 14 total, runtime: 50 ns }\n"

let refuse f =
  match f () with _ -> failwith "invalid system contract was accepted" | exception Machine_decl.Bad _ -> ()

let () =
  let contract name =
    "spec " ^ name
    ^ ":\n\
      \ resource { qubits: 7 total, runtime: 50 ns, gates: 1 total, factories: 0 total, decoders: 0 total, \
       classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 \
       qubits/us }"
  in
  let declarations = System_contracts.parse (contract "forward" ^ "\n" ^ contract "!rev!forward") in
  assert (List.map (fun d -> d.System_contracts.name) declarations = [ "forward"; "!rev!forward" ]);
  List.iter
    (fun name -> refuse (fun () -> System_contracts.parse (contract name)))
    [ "!rev!"; "!rev!!rev!forward"; "!bad!forward"; "!rev!factory" ]

let () =
  let clause =
    "  resource_interface { borrows: data[q:q+6]; private: none; returns: none; private_qubits: 0 total; \
     reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }"
  in
  let text declaration = declaration.System_contracts.text in
  let flip = text (List.hd (System_contracts.parse specs)) in
  let authored = System_contracts.parse (flip ^ "\n" ^ clause) in
  assert (String.ends_with ~suffix:clause (text (List.hd authored)));
  refuse (fun () -> System_contracts.parse (flip ^ "\n" ^ clause ^ "\n" ^ clause));
  refuse (fun () -> System_contracts.parse (flip ^ "\n  resource_interface { borrows: none; private: none }"));
  refuse (fun () -> System_contracts.parse "spec program:\n resource { qubits: 8, runtime: 50 ns }");
  refuse (fun () -> System_contracts.parse "spec program:\n resource { qubits: 8 ns, runtime: 50 ns }");
  refuse (fun () -> System_contracts.parse (specs ^ specs));
  refuse (fun () ->
      System_contracts.parse "spec flip:\n resource { qubits: 7 total, runtime: 50 ns, gates: 0 total }");
  print_endline "system contracts: names, interfaces and malformed declarations checked"

(* The listing prints the contract of every gadget and of the program as authored; a missing one is refused. *)
let () =
  let program =
    Qppm_parse.parse_file
      "code steane d=3\ngadget flip(q):\n  frame X q[q]\nprogram[q: 2, c: 0]:\n  flip(0)\n  flip(1)\n"
  in
  let qec = (Rules1.compile Code.steane program).file in
  let machine = Sysc_machine.of_text (Sys_statevector.machine_text (Sys_statevector.factories 7)) in
  let listing spec_text =
    Sys_render.render (Sysc.compile ~maintain:false ~machine ~spec_text qec).Compile_output.file
  in
  let whole = listing specs in
  let blocks = System_contracts.parse specs in
  List.iter
    (fun d ->
      assert (contains whole d.System_contracts.text);
      let rest = List.filter (fun x -> x <> d) blocks |> List.map (fun x -> x.System_contracts.text) in
      match listing (String.concat "\n" rest) with
      | _ -> failwith ("compiled without the contract of " ^ d.name)
      | exception Sysc_ir.Refused why ->
          assert (contains why ("missing system resource contract for `" ^ d.name ^ "`")))
    blocks;
  print_endline "system contracts: every gadget's contract is required and printed"
