open Formalrv_compile

let source ?(distance=1) ?(reg="c") ?(producer="write") ?(prefix="") ?(rewrite="") ?(nested=false) () =
  Printf.sprintf
    "code surface d=%d\ngadget write():\n  measure Z data[1] -> %s[1]\ngadget other():\n  measure Z data[1] -> %s[1]\ngadget owner():\n  measure Z data[0] -> c[0]\n%s  when c[0]:\n%s    %s()\n%s  when %s[1]:\n    frame X data[2]\nprogram[q: 3, c: 3]:\n  owner()\n"
    distance reg reg prefix (if nested then "    when c[0]:\n  " else "") producer rewrite reg

let compile ?(distance=1) ?(contracts=[]) text =
  Rules1.compile ~zero_on_skip:contracts (Code.rotated_surface distance) (Qppm_parse.parse_file text)
let refused label run =
  match run () with
  | _ -> failwith ("zero-on-skip accepted: " ^ label)
  | exception Rules1.Refuse1 _ -> ()

let rec frames guards = function
  | Qec_ast.Stmt (CondFrame(reads,_)) -> [guards,reads]
  | Seq(a,b) -> frames guards a @ frames guards b
  | Guard(reads,p) -> frames (guards @ [reads]) p
  | ForRange(_,_,_,p) -> frames guards p
  | _ -> []

let owner file = (List.find (fun (g:Qec_ast.gadget) -> g.gname="owner") file.Qec_ast.gadgets).gbody

let check_positive ?(rewrite="") () =
  let result=compile ~contracts:["owner","write"] (source ~rewrite ()) in
  assert (result.refusals=[] && result.unresolved=[] && Qec_ast.drops_lost result.drops=0);
  let body=owner result.file in
  let rec producer_guard = function
    | Qec_ast.Guard([selector],Call("write",_)) -> Some selector
    | Seq(a,b) -> (match producer_guard a with None -> producer_guard b | found -> found)
    | _ -> None in
  let flag=Option.get (producer_guard body) in
  (match frames [] body with
   | [ [[saved]], [outcome] ] ->
       assert (saved=flag && saved<>outcome);
       (* Exhaustive source/target branch comparison. The target interpreter
          fails on a read of the absent producer record, so this also checks
          short-circuit control around a genuinely unwritten SSA outcome. *)
       List.iter(fun enabled -> List.iter(fun measured ->
         let read selector = if selector=flag then enabled
           else if selector=outcome && enabled then measured
           else failwith "read of an absent outcome" in
         let target=List.for_all (fun guards -> List.for_all read guards) [[saved]] &&
           List.for_all read [outcome] in
         let source_record=if enabled then measured else false in
         assert (target=source_record)) [false;true]) [false;true]
   | _ -> failwith "consumer must retain the producing flag as an outer guard");
  let printed=Qec_print.render result.file in
  assert(Qec_print.render(Qec_text_input.parse printed)=printed)

let export directory =
  let machine="machine { qubits: 1000 total, factories: 1 total, max_parallel_gates: 8 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: 500 ns, route_latency_ns: 500 ns, decoder_latency_ns: 1000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n" in
  let spec="spec program:\n  resource { qubits_min: 0 total, qubits: 1000 total, runtime_min: 0 ns, runtime: 1000000000 ns }\n" ^
    String.concat "\n" (List.map(fun name->"spec " ^ name ^ ":\n  resource { qubits: 1000 total, runtime: 1000000000 ns, gates: 8 total, factories: 1 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }\n") ["write";"other";"owner";"surfaceRound";"surfaceRoundLogicalAncilla"]) in
  List.iter(fun(name,rewrite)->
    let ppm=source ~distance:3 ~rewrite () in
    let qec=(compile ~distance:3 ~contracts:["owner","write"] ppm).file in
    List.iter(fun(ext,text)->Artifact_io.write_file(Filename.concat directory (name ^ ext)) text)
      [".qppm",ppm;".qec",Qec_print.render qec;".machine",machine;".sysspec",spec])
    ["zero_on_skip","";"zero_on_skip_rewritten_flag","  measure Z data[0] -> c[0]\n"]

let () =
  refused "default optional record" (fun () -> compile (source ()));
  refused "wrong producer" (fun () -> compile ~contracts:["owner","other"] (source ()));
  refused "wrong owner" (fun () -> compile ~contracts:["other","write"] (source ()));
  refused "unknown owner" (fun () -> compile ~contracts:["missing","write"] (source ()));
  refused "M namespace" (fun () -> compile ~contracts:["owner","write"] (source ~reg:"m" ()));
  refused "nested optional guard" (fun () -> compile ~contracts:["owner","write"] (source ~nested:true ()));
  refused "optional record escapes callee" (fun () -> compile ~contracts:["owner","write"]
    (source () ^ "  when c[1]:\n    frame X data[2]\n"));
  refused "loop-bound optional record" (fun () -> compile ~contracts:["owner","write"]
    "code surface d=1\ngadget write():\n  measure Z data[1] -> c[1]\ngadget owner():\n  measure Z data[0] -> c[0]\n  for 0 <= i < 2:\n    when c[0]:\n      write()\n    when c[1]:\n      frame X data[2]\nprogram[q: 3, c: 3]:\n  owner()\n");
  check_positive ();
  check_positive ~rewrite:"  measure Z data[0] -> c[0]\n" ();
  if Array.length Sys.argv=2 then export Sys.argv.(1);
  print_endline "zero-on-skip: 8 refusal controls, 8 lazy branch comparisons, immutable flag and text round trips passed"
