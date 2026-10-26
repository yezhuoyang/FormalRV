open Formalrv_compile
open Gexpr

(* Independently calculated schedules for direct signed/non-CSS extraction.
   Each mixed row uses reset + H + route + weight*controlled + measure,
   and a negative row adds one Z on the check ancilla. *)
let fields reset decode = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 12 total, factories: 1 total, max_parallel_gates: 2 total, " ^^
   "decoders: 2 total, classical_data_bandwidth: 20 bits/us, " ^^
   "qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 90 ns, gate2q_ns: 130 ns, measure_ns: 700 ns, reset_ns: %d ns, " ^^
   "route_latency_ns: 600 ns, decoder_latency_ns: %d ns, " ^^
   "magic_state_latency_ns: 4700 ns, pauli_frame_update_ns: 80 ns }") reset decode)

let source (code : Code.block) rounds : Qec_ast.qec_file =
  let width = Lit (rounds * Code.check_count code) in
  let band : Qec_ast.band = {lo=Lit 0;hi=width} in
  let parent : Qec_ast.lfactor = {lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let site : Qec_ast.extract_site =
    {eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;edst=band;
     eanc=Some band;eparents=Some [parent]; ephase = None; erange = None} in
  {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[Qec_ast.FFam(code.name,Lit 1,"LogicData")];
   prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some width;
   ftotals={t_bits=width;t_anc=width;t_qubits=Lit 1};
   body=Qec_ast.seq_all [Qec_ast.Stmt(Qec_ast.Extract(Lit rounds,Some site));
     Qec_ast.Stmt(Qec_ast.Decode(Lit rounds,Some(Qec_ast.CSyn,band)))]}

let yy : Code.block = {name="YY";n=2;k=1;d=1;
  stabs=[Code.oper_of_word "YY"];log_x=[Code.oper_of_word "XX"];
  log_z=[Code.oper_of_word "XZ"]; phases = []; tgates = []}

let negative (code : Code.block) = {code with Code.name=code.name ^ "Negative";
  stabs=List.mapi (fun i row -> if i=0 then {row with Code.negative=true} else row) code.stabs}

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

(* Preserve the canonical row exporter and break only between complete rows.
   Lean's structure-field indentation makes arbitrary token wrapping unsound. *)
let render_code (code : Code.block) =
  let rows name values =
    "    " ^ name ^ " := [\n      " ^
    String.concat ",\n      " (List.map
      (fun row -> Lean_export.render (Lean_export.code_oper row)) values) ^ "]" in
  Printf.sprintf "{ name := %s, n := %d, k := %d, d := %d\n%s\n%s\n%s }"
    (Lean_export.render (Lean_export.string code.name)) code.n code.k code.d
    (rows "stabs" code.stabs) (rows "logX" code.log_x) (rows "logZ" code.log_z)

let () =
  if Array.length Sys.argv <> 2 then failwith "usage: signed_extraction <output-directory>";
  List.iter (fun (name,code,rounds,reset,decode,round_time,bandwidth) ->
    assert ((Code.check_wf code).Code.wf_ok);
    let fs=List.map (fun (key,value) ->
      key,(if key="classical_data_bandwidth" then bandwidth else value)) (fields reset decode) in
    let machine=Rules2.machine_of_kvs fs in
    let records=rounds*Code.check_count code in
    let transfer=if records*1000 <= bandwidth*decode then 0
      else (records*1000+bandwidth-1)/bandwidth in
    let total=rounds*round_time+decode+transfer in
    let specifications=String.concat "\n" (List.map (fun name -> Printf.sprintf
      ("spec %s:\n  resource { qubits: %d total, runtime: %d ns, gates: 1 total, " ^^
       "factories: 0 total, decoders: 0 total, classical_data_bandwidth: 2 bits/us, " ^^
       "qubit_routing_bandwidth: 9 qubits/us, ancilla_bandwidth: 2 qubits/us }")
      name (code.Code.n+1) round_time)
      [Rules2.extraction_gadget_name;Rules2.lanc_extraction_gadget_name]) ^
      Printf.sprintf "\nspec program:\n  resource { qubits: %d total, runtime: %d ns }"
        (code.n+1) total in
    let input=source code rounds in
    let output=Rules2.compile ~m:machine ~mkvs:fs ~sline:(Some specifications) code input in
    let rec decoders = function
      | Sys_ast.Case(_,arms) -> List.concat_map (fun (_,b) -> decoders b) arms
      | Sys_ast.Op op -> (match op.kind with
          | DecodeSyndrome _ | DecodeSyndromeInput _ -> [op] | _ -> [])
      | Seq(a,b) -> decoders a @ decoders b
      | ForRange(_,_,_,_,body) | Guard(_,body) | GuardNot(_,body) -> decoders body
      | Skip | Call _ -> [] in
    (match decoders output.body with
     | [op] ->
         let expected=if transfer=0 then Sys_ast.DecodeSyndrome(Lit rounds)
           else Sys_ast.DecodeSyndromeInput(Lit rounds,Lit transfer) in
         if op.kind<>expected ||
            idx_eval (fun _ -> assert false) (Service_ports.width (Service_ports.records op.reads))
              <> records then failwith (name ^ ": decoder payload/transfer disagreement")
     | _ -> failwith (name ^ ": missing or duplicate coupled decoder"));
    let bits=Ssa_check.check_bits output [] in
    let anc=Ssa_check.check_ancillas output [] in
    let req=Ssa_check.check_requests output [] in
    if not(bits.b_ok && anc.a_ok && req.r_ok) then
      failwith (String.concat "; " (bits.b_notes @ anc.a_notes @ req.r_notes));
    let base=Filename.concat Sys.argv.(1) name in
    write (base ^ ".qec") (Qec_print.render input);
    write (base ^ ".sysprog") (Sys_ast.render output);
    write (base ^ "Source.lean")
      ("import FormalRV.QParamQEC.Syntax\nnamespace FormalRV.Examples.SignedExtraction." ^ name ^
       "\ndef code : FormalRV.QParamQEC.Syntax.CodeBlock :=\n  " ^
       render_code code ^
       "\nend FormalRV.Examples.SignedExtraction." ^
       name ^ "\n");
    Printf.printf "%s: hand upper %d ns, peak %d, all SSA checks passed\n" name total (code.n+1))
    ["five",Code.five_qubit,1,800,1500,10840,20;
     "five_negative",negative Code.five_qubit,2,800,1500,10930,20;
     "yy",yy,1,800,1500,2450,20;
     "yy_negative",negative yy,3,1100,2200,2840,20;
     "five_transfer",negative Code.five_qubit,2,800,1500,10930,2]
