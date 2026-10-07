open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("QEC call projection: " ^ name)

let machine bandwidth = Printf.sprintf
  "machine { qubits: 9 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 3 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: %d qubits/us, gate1q_ns: 30 ns, gate2q_ns: 75 ns, measure_ns: 600 ns, reset_ns: 500 ns, route_latency_ns: 1100 ns, decoder_latency_ns: 13000 ns, magic_state_latency_ns: 125000 ns, pauli_frame_update_ns: 30 ns }\n"
  bandwidth

let spec =
  "spec reserve:\n  resource { qubits: 2 total, runtime: 500 ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 4 qubits/us }\nspec program:\n  resource { qubits: 9 total, runtime: 1000 ns }\n"

let family = Qec_ast.FFam(Code.five_qubit.Code.name,Lit 1,"LogicData")
let source formals actuals : Qec_ast.qec_file =
  let gadget : Qec_ast.gadget =
    {grequires=[]; gmagic_in = [];gname="reserve";gformals=formals;
     gbody=Qec_ast.Stmt(Qec_ast.Alloc(Qec_ast.APhys,{lo=Lit 0;hi=Var "n"}));
     gtotals={t_bits=Lit 0;t_anc=Var "n";t_qubits=Lit 0}} in
  {params=[];witness=[];codes=[Code.five_qubit];fsurgery = []; merged_decls=[];gadgets=[gadget];
   prog_formals=[family];prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some(Lit 3);
   ftotals={t_bits=Lit 0;t_anc=Lit 3;t_qubits=Lit 1};
   body=Qec_ast.seq_all (List.map (fun n -> Qec_ast.Call("reserve",actuals n)) [1;2])}

let compile ?(contracts=spec) bandwidth input =
  let fields = Machine_decl.required_of_text (machine bandwidth) in
  Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text contracts) Code.five_qubit input

let rec calls = function
  | Sys_ast.Call(name,args,time) -> [name,args,time]
  | Sys_ast.Seq(a,b) -> calls a @ calls b
  | Sys_ast.ForRange(_,_,_,_,body) | Sys_ast.Guard(_,body) -> calls body
  | _ -> []

let () =
  let layouts = ref 0 in
  for prefix=0 to 3 do for middle=0 to 3 do for suffix=0 to 3 do
    let families label count = List.init count (fun i ->
      Qec_ast.FFam(Code.five_qubit.Code.name,Lit 1,label ^ string_of_int i)) in
    let fs = families "A" prefix @ [Qec_ast.FIdx "n"] @
      families "B" middle @ [Qec_ast.FIdx "rv_synbase"] @ families "C" suffix in
    let args = List.map (function Qec_ast.FIdx "n" -> Lit 2
      | Qec_ast.FIdx _ -> Lit 77 | Qec_ast.FFam(_,_,name) -> Var name) fs in
    check "full signature projection" (Qec_call_arguments.project fs args =
      Ok ["n",Lit 2;"rv_synbase",Lit 77]);
    check "syndrome scalar position" (Qec_call_arguments.scalar_position fs "rv_synbase"=Some 1);
    incr layouts
  done done done;
  List.iter (fun (label,fs,args) -> check label
    (Result.is_error (Qec_call_arguments.project fs args)))
    ["missing actual",[family;Qec_ast.FIdx "n"],[Var "LogicData"];
     "extra actual",[family],[Var "LogicData";Lit 1];
     "numeric family actual",[family],[Lit 0]];
  let first = source [family;Qec_ast.FIdx "n"] (fun n -> [Var "LogicData";Lit n]) in
  let last = source [Qec_ast.FIdx "n";family] (fun n -> [Lit n;Var "LogicData"]) in
  List.iter (fun (label,input) ->
    let refused = try ignore (compile 8 input); false with Rules2.Refuse2 _ -> true in
    check label refused)
    ["source call missing actual",source [family;Qec_ast.FIdx "n"] (fun _ -> [Var "LogicData"]);
     "source call extra actual",source [family;Qec_ast.FIdx "n"]
       (fun n -> [Var "LogicData";Lit n;Lit 0]);
     "source call nonidentifier family",source [family;Qec_ast.FIdx "n"] (fun n -> [Lit 0;Lit n]);
     "source duplicate formal roles",source
       [Qec_ast.FFam(Code.five_qubit.Code.name,Lit 1,"n");Qec_ast.FIdx "n"]
       (fun n -> [Var "LogicData";Lit n])];
  List.iter (fun bandwidth ->
    let output = compile bandwidth first in
    let canonical = compile bandwidth last in
    check "family position preserves output" (output=canonical);
    check "fresh frames and resource-sensitive schedule"
      (calls output.Sys_ast.body =
        ["reserve",[Lit 1;Lit 0],Lit 0;
         "reserve",[Lit 2;Lit 1],Lit (if bandwidth=8 then 0 else 500)]);
    if Array.length Sys.argv=2 then begin
      let name = if bandwidth=8 then "parallel" else "serial" in
      let base = Filename.concat Sys.argv.(1) name in
      List.iter (fun (ext,text) -> Artifact_io.write_file (base ^ ext) text)
        [".qec",Qec_print.render first;".sysprog",Sys_ast.render output;
         ".machine",machine bandwidth;".sysspec",spec]
    end) [8;4];
  let synSource = source [family;Qec_ast.FIdx "n";Qec_ast.FIdx "rv_synbase"]
    (fun n -> [Var "LogicData";Lit n;Lit 99]) in
  let synSource = {synSource with gadgets=List.map (fun (g : Qec_ast.gadget) ->
    {g with gtotals={g.gtotals with t_bits=Lit 3}}) synSource.gadgets} in
  let synOutput = compile 8 synSource in
  (* The declared three-bit authored record window is reserved before private
     syndrome frames. Argument projection must still replace the correct scalar
     position, preserve physical bases, and ignore the obsolete supplied 99. *)
  check "syndrome base replaces the emitted scalar position"
    (calls synOutput.body = ["reserve",[Lit 1;Lit 3;Lit 0],Lit 0;
                             "reserve",[Lit 2;Lit 6;Lit 1],Lit 0]);
  let inner = List.hd first.gadgets in
  let outer = {inner with Qec_ast.gname="outer";
    gbody=Qec_ast.Call("reserve",[Var "LogicData";Var "n"])} in
  let nested = {first with gadgets=[inner;outer];body=Qec_ast.seq_all
    [Qec_ast.Call("outer",[Var "LogicData";Lit 1]);
     Qec_ast.Call("outer",[Var "LogicData";Lit 2])]} in
  let outer_spec = "spec outer:\n  resource { qubits: 2 total, runtime: 500 ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 4 qubits/us }\n" in
  let nestedSpec = outer_spec ^ spec in
  let nestedOutput = compile ~contracts:nestedSpec 8 nested in
  check "nested call frames" (calls nestedOutput.body =
    ["outer",[Lit 1;Lit 0],Lit 0;"outer",[Lit 2;Lit 1],Lit 0]);
  if Array.length Sys.argv=2 then begin
    let base = Filename.concat Sys.argv.(1) "nested" in
    List.iter (fun (ext,text) -> Artifact_io.write_file (base ^ ext) text)
      [".qec",Qec_print.render nested;".sysprog",Sys_ast.render nestedOutput;
       ".machine",machine 8;".sysspec",nestedSpec]
  end;
  Printf.printf "QEC call projection: %d layouts, arity/type rejection, source syndrome replacement, fresh nested frames and both schedules passed\n" !layouts
