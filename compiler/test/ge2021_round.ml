(* One local extraction implementation from the actual GE2021 distance-27 code.
   Its proof is intended to be reused by all paper calls, independently of trip counts. *)
open Formalrv_compile
open Gexpr
open Qec_ast

let () =
  if Array.length Sys.argv<>4 then failwith "ge2021_round <paper.qec> <machine> <output-directory>";
  let paper=Qec_text_input.parse(Artifact_io.read_file Sys.argv.(1)) in
  let code=match paper.codes with [c] when c=Code.of_name "surface" 27 -> c
    | _ -> failwith "expected the actual distance-27 paper code" in
  let band={lo=Lit 0;hi=Lit(Code.check_count code)} in
  let parent={lfam="LogicData";patch=Lit 0;logical=Lit 0;lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let site={eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;edst=band;
    eanc=Some band;eparents=Some[parent]; ephase = None; erange = None} in
  let source={paper with params=[];witness=[];fsurgery = []; merged_decls=[];gadgets=[];
    prog_formals=[FFam(code.name,Lit 1,"LogicData")];prog_q=Some(Lit 1);
    prog_c=Some(Lit 0);prog_anc=Some band.hi;
    ftotals={t_bits=band.hi;t_anc=band.hi;t_qubits=Lit 1};
    body=seq_all [Stmt(Extract(Lit 1,Some site));Stmt(Decode(Lit 1,Some(CSyn,band)))]} in
  let machine=Artifact_io.read_file Sys.argv.(2) in
  let profile name=Printf.sprintf
    ("spec %s:\n  resource { qubits: 1457 total, runtime: 400000 ns, gates: 12 total, " ^^
     "factories: 0 total, decoders: 0 total, classical_data_bandwidth: 12 bits/us, " ^^
     "qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 18 qubits/us }\n") name in
  let specs=profile "surfaceRound" ^ profile "surfaceRoundLogicalAncilla" ^
    "spec program:\n  resource { qubits_min: 729 total, qubits: 1457 total, runtime_min: 351000 ns, runtime: 400000 ns }\n" in
  let base=Filename.concat Sys.argv.(3) "round" in
  List.iter(fun(suffix,text)->Artifact_io.write_file(base^suffix)text)
    [".qec",Qec_print.render source;".machine",machine;".sysspec",specs];
  print_endline "GE2021 local round: original distance-27 code, one extraction call, 728 records, fixed machine"
