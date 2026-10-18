open Formalrv_compile
open Gexpr
open Qec_ast

let code : Code.block={name="YY";n=2;k=1;d=1;
  stabs=[Code.oper_of_word "YY"];log_x=[Code.oper_of_word "XX"];
  log_z=[Code.oper_of_word "XZ"]; phases = []; tgates = []}
let band={lo=Lit 0;hi=Lit 1}
let site={eblk={fam="LogicalAncilla";blk=Lit 0;log=Lit 0};eblocks=1;
  edst=band;eanc=Some band;eparents=None; ephase = None; erange = None}
let input={params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
  prog_formals=[FFam(code.Code.name,Lit 0,"LogicData");
    FFam(code.Code.name,Lit 1,"LogicalAncilla")];prog_q=Some(Lit 0);
  prog_c=Some(Lit 1);prog_anc=Some(Lit 1);
  ftotals={t_bits=Lit 1;t_anc=Lit 1;t_qubits=Lit 0};
  body=seq_all [Stmt(Alloc(ALogical,band));Stmt(Extract(Lit 1,Some site));
    Stmt(Decode(Lit 1,Some(CSyn,band)))]}
let machine reset decode bandwidth=Printf.sprintf
  "machine { qubits: 3 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 4 bits/us, qubit_routing_bandwidth: 6 qubits/us, ancilla_bandwidth: %d qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: %d ns, route_latency_ns: 500 ns, decoder_latency_ns: %d ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n"
  bandwidth reset decode
let contracts reset decode = String.concat "\n" (List.map (fun name -> Printf.sprintf
  "spec %s:\n  resource { qubits: 3 total, runtime: %d ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 6 qubits/us, ancilla_bandwidth: 1 qubits/us }"
  name (reset+1500)) ["surfaceRound";"surfaceRoundLogicalAncilla"]) ^
  Printf.sprintf "\nspec program:\n  resource { qubits: 3 total, runtime: %d ns }\n"
    (2*reset+1500+decode)
let compile reset decode bandwidth input=
  let fields=Machine_decl.required_of_text (machine reset decode bandwidth) in
  Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text (contracts reset decode)) code input

let check label ok=if not ok then failwith ("extraction targets: " ^ label)
let has text needle =
  let n=String.length needle in
  let rec go i=i+n<=String.length text &&
    (String.sub text i n=needle || go(i+1)) in go 0

(* Lay out this exported data at delimiter boundaries, respecting Lean indentation. *)
let wrap_data text =
  let buffer=Buffer.create(String.length text) in
  Buffer.add_string buffer "  ";
  let column=ref 2 and depth=ref 0 and quoted=ref false and escaped=ref false in
  let newline extra =
    let indent=2 * !depth + 4 + extra in
    Buffer.add_char buffer '\n';Buffer.add_string buffer (String.make indent ' ');
    column:=indent in
  let add ch=Buffer.add_char buffer ch;incr column in
  String.iter (fun ch ->
    if not !quoted then (match ch with
      | '(' | '[' | '{' -> add ch;incr depth;newline 0
      | ')' | ']' | '}' -> decr depth;newline 0;add ch
      | ',' -> add ch;newline 0
      | ' ' when !column>=78 -> newline 2
      | _ -> add ch)
    else add ch;
    if !escaped then escaped:=false
    else if !quoted && ch='\\' then escaped:=true
    else if ch='"' then quoted:=not !quoted) text;
  Buffer.contents buffer

let () =
  let open Qec_extraction_targets in
  let parent={lfam="LogicData";patch=Lit 7;logical=Lit 0;
    lkind=Qppm_ast.X;bound_depth=0; lsel = None} in
  let resolve=resolve ~data_family:"LogicData" ~last_name:(Some "Seam")
    ~last_parents:(Some [parent]) in
  check "direct ancilla ignores unrelated seam"
    (resolve (Some site)=Ok(Direct(site.eblk,1)));
  let data={site with eblk={site.eblk with fam="LogicData";blk=Var "base"};eblocks=3} in
  check "symbolic direct data ignores unrelated seam"
    (resolve (Some data)=Ok(Direct(data.eblk,3)));
  let direct=Direct(data.eblk,3) in
  check "consecutive symbolic addresses retain family"
    (List.map (fun f -> f.lfam,f.patch) (targets direct)=
     List.init 3 (fun i -> "LogicData",Add(Var "base",Lit i)));
  check "slots align with targets"
    (List.map (fun (f,_,_) -> f) (fst(slots direct))=targets direct);
  check "zero blocks rejected" (Result.is_error(resolve (Some {site with eblocks=0})));
  let named={site with eblk={site.eblk with fam="Seam"}} in
  check "matching seam" (resolve (Some named)=Ok(Parents[parent]));
  check "wrong seam rejected"
    (Result.is_error(resolve(Some {named with eblk={named.eblk with fam="Other"}})));
  check "explicit parents authoritative"
    (resolve(Some {site with eparents=Some[parent]})=Ok(Parents[parent]));
  check "unbound seam rejected"
    (Result.is_error(Qec_extraction_targets.resolve ~data_family:"LogicData"
      ~last_name:None ~last_parents:None (Some named)));
  let ctx=Rules2.ctx2_of code in
  Rules2.bind_allocation ctx ALogical {lo=Lit 10;hi=Lit 11} (Lit 40);
  Rules2.bind_allocation ctx ALogical {lo=Lit 11;hi=Lit 12} (Lit 80);
  let multi={site with eblk={site.eblk with blk=Lit 10};eblocks=2;
    eanc=Some {lo=Lit 0;hi=Lit 2};edst={lo=Lit 0;hi=Lit 2}} in
  let lowered=Rules2.lower ctx (Stmt(Extract(Lit 1,Some multi))) in
  let rec calls = function
    | Sys_ast.Call(name,args,_) -> [name,List.map fold args]
    | Sys_ast.Seq(a,b) -> calls a @ calls b
    | Sys_ast.ForRange(_,_,_,_,b) | Sys_ast.Guard(_,b) -> calls b
    | _ -> [] in
  check "nonconsecutive physical allocations resolved independently"
    (List.map (fun (name,args) -> name,List.hd args) (calls lowered)=
      ["surfaceRoundLogicalAncilla",Lit 40;"surfaceRoundLogicalAncilla",Lit 80]);
  let missing=Rules2.ctx2_of code in
  check "unallocated encoded target refused"
    (match Rules2.lower missing (Stmt(Extract(Lit 1,Some site))) with
     | _ -> false | exception Rules2.Refuse2 _ -> true);
  let guarded=Rules2.ctx2_of code in
  guarded.last_name <- Some "Seam";
  guarded.last_tgt <- Some [parent];
  ignore(Rules2.lower guarded (Guard([],Skip)));
  check "guard join discards metadata without a live seam"
    (guarded.last_name=None && guarded.last_tgt=None);
  List.iter (fun (reset,decode,bandwidth) ->
    let compiled=compile reset decode bandwidth input in
    let output=Sys_ast.render compiled in
    let fields=Machine_decl.required_of_text (machine reset decode bandwidth) in
    let nodes=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles compiled)
      (Rules2.hold_of (Rules2.machine_of_kvs fields)) None compiled.gadgets [] [] 0 compiled.body in
    let actual=List.concat_map (fun (node:Resource_schedule.node) -> calls node.body) nodes in
    check "encoded target call, including retained one-trip loops"
      (actual=["surfaceRoundLogicalAncilla",[Lit 0;Lit 2;Lit 0]]);
    check "no spurious data extraction" (not(has output "call surfaceRound("));
    check "explicit parent release" (has output "release_ancilla  count=2  ancilla[0:1]");
    if Array.length Sys.argv=2 then begin
      let base=Filename.concat Sys.argv.(1) ("ancilla" ^ string_of_int reset) in
      List.iter (fun (ext,text) -> Artifact_io.write_file (base^ext) text)
        [".qec",Qec_print.render input;".machine",machine reset decode bandwidth;
         ".sysspec",contracts reset decode;".sysprog",output]
    end) [1000,2000,2;2000,4000,1];
  if Array.length Sys.argv=2 then
    Artifact_io.write_file (Filename.concat Sys.argv.(1) "Source.lean")
      ("import FormalRV.QParamQEC.Syntax\n\nnamespace FormalRV.Examples.ExtractionTargets\n" ^
       "-- Exact compiler input data, including extraction metadata absent from surface syntax.\n" ^
       "def source : FormalRV.QParamQEC.Syntax.File :=\n" ^
       wrap_data (Lean_export.serialize_target input) ^
       "\nend FormalRV.Examples.ExtractionTargets\n");
  print_endline "Extraction targets: resolver controls and two compiled machine profiles passed"
