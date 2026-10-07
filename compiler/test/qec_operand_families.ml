open Formalrv_compile
open Qec_ast
open Gexpr

let check label ok = if not ok then failwith ("QEC operand families: " ^ label)
let code=Code.five_qubit
let family name=FFam(code.Code.name,Lit 1,name)
let factor name={lfam=name;patch=Lit 0;logical=Lit 0;lkind=Qppm_ast.Z;bound_depth=0; lsel = None}
let totals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 1}
let source name={params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
  prog_formals=[family "LogicData"];prog_q=Some(Lit 1);prog_c=Some(Lit 0);
  prog_anc=Some(Lit 0);ftotals=totals;body=Stmt(Frame[factor name])}
let machine latency=Printf.sprintf
  "machine { qubits: 5 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 9 bits/us, qubit_routing_bandwidth: 7 qubits/us, ancilla_bandwidth: 3 qubits/us, gate1q_ns: 45 ns, gate2q_ns: 105 ns, measure_ns: 650 ns, reset_ns: 450 ns, route_latency_ns: 1700 ns, decoder_latency_ns: 11000 ns, magic_state_latency_ns: 140000 ns, pauli_frame_update_ns: %d ns }\n" latency
let spec latency=Printf.sprintf "spec program:\n  resource { qubits: 5 total, runtime: %d ns }\n" latency
let compile latency source =
  let fields=Machine_decl.required_of_text (machine latency) in
  Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text (spec latency)) code source

let () =
  let bad=source "LogicDat" in
  let refuse label input = match compile 70 input with
    | _ -> check (label ^ " silently became data") false
    | exception Rules2.Refuse2 message ->
        check (label ^ " wrong rejection")
          (try ignore(Str.search_forward (Str.regexp_string "unknown operand family") message 0);
               true with Not_found -> false) in
  refuse "unknown operand" bad;
  refuse "hidden loop operand" {bad with body=ForRange("i",Lit 0,Lit 0,bad.body)};
  refuse "hidden guard operand" {bad with body=Guard([],bad.body)};
  let unused={grequires=[]; gmagic_in = [];gname="unused";gformals=[];gtotals=totals;gbody=bad.body} in
  refuse "unused gadget operand" {(source "LogicData") with gadgets=[unused]};
  let band={lo=Lit 0;hi=Lit 1} and f=factor "Typo" in
  let extraction={eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;
    eanc=Some band;edst=band;eparents=Some[f]; ephase = None; erange = None} in
  let payloads=[MergeOp([f],None);Frame[f];CondFrame([],[f]);CondMerge([],[f],[]);
    CondMerge([],[],[f]);MergeBatch ([[f]], None);Extract(Lit 1,Some extraction);
    Split(Some{sblk="seam";yields=[f]});MeasLogical(f,band);
    PpmRot{rneg=false;rcommuting=true;raxis=[f];rexp=Lit 1;rmagic=Lit 1;
      ranc=band;rbits=band;rrounds=Lit 1}] in
  List.iter (fun stmt -> check "all factor payloads inspected"
    (Result.is_error(Qec_operand_families.validate {bad with body=Stmt stmt}))) payloads;
  let alias={(source "Payload") with prog_formals=[family "Payload"]} in
  ignore(compile 70 alias);
  refuse "explicit alias replaces implicit name" {alias with body=(source "LogicData").body};
  check "two data declarations refused" (Result.is_error(Qec_operand_families.validate
    {alias with prog_formals=[family "Payload";family "Other"]}));
  check "inherited declared alias in gadget" (Qec_operand_families.validate
    {alias with gadgets=[{unused with gbody=alias.body}]} = Ok ());
  check "encoded ancilla role retained" (Qec_operand_families.validate
    (source "LogicalAncilla") = Ok ());
  let large=List.fold_left (fun p _ -> Seq(p,alias.body)) Skip (List.init 100000 Fun.id) in
  check "100000 statement operands" (Qec_operand_families.validate {alias with body=large}=Ok ());
  List.iter (fun latency ->
    let input=source "LogicData" in
    let output=compile latency input in
    if Array.length Sys.argv=2 then begin
      let base=Filename.concat Sys.argv.(1) ("frame" ^ string_of_int latency) in
      List.iter (fun (ext,text) -> Artifact_io.write_file (base ^ ext) text)
        [".qec",Qec_print.render input;".machine",machine latency;".sysspec",spec latency;
         ".sysprog",Sys_ast.render output]
    end) [70;190];
  Printf.printf "QEC operand families: %d payloads, hidden bodies, aliases, roles, 100000 statements and 2 compiled profiles passed\n"
    (List.length payloads)
