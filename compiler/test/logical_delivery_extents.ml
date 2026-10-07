open Formalrv_compile
open Gexpr
open Qec_ast
let code=Code.rotated_surface 1
let failures=ref []
let check name ok=if not ok then failures:=name :: !failures
let b lo hi={lo=Lit lo;hi=Lit hi}
let factory species = Factory_decl.of_fields ["latency",Rules2.default_machine.magic_state_latency_ns;
    "output_qubits",code.n*(if species=MCczState then 3 else 1);"workspace_qubits",2;
    "gates",0;"decoders",0;"classical_data_bandwidth",0;"qubit_routing_bandwidth",0]
let rejected allocated species count destination =
  let c=Rules2.ctx2_of ~factory:(factory species) code in
  ignore(Rules2.lower c (seq_all [Stmt(Alloc(ALogical,b 0 allocated));
    Stmt(Alloc(ALogical,b 10 20))]));
  match Rules2.lower c (Stmt(Magic(species,Lit count,Some destination))) with
  | _ -> false | exception Rules2.Refuse2 _ -> true
let wrap_fixture text =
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


let export directory template =
  let code=Code.steane in
  let input species =
    let count=2*(if species=MCczState then 3 else 1) in
    {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
      prog_formals=[FFam(code.name,Lit 0,"LogicData");
        FFam(code.name,Lit count,"LogicalAncilla")];
      prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
      body=seq_all[Stmt(Alloc(ALogical,b 0 count));Stmt(Magic(species,Lit 2,Some(b 0 count)))];
      ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit count}} in
  Artifact_io.write_file (Filename.concat directory "Source.lean")
    ("import FormalRV.QParamQEC.Syntax\n\nnamespace FormalRV.Examples.DeliveryPorts\n" ^
     "def tSource : FormalRV.QParamQEC.Syntax.File :=\n" ^
     wrap_fixture (Lean_export.serialize_target(input MTState)) ^
     "\ndef cczSource : FormalRV.QParamQEC.Syntax.File :=\n" ^
     wrap_fixture (Lean_export.serialize_target(input MCczState)) ^
     "\nend FormalRV.Examples.DeliveryPorts\n");
  let original=Machine_decl.required_of_text(Artifact_io.read_file template) in
  List.iter (fun (name,species,reset,latency,bandwidth,factories,peak,runtime) ->
    let output=code.n*(if species=MCczState then 3 else 1) in
    let overrides=["qubits",peak;"request_ancilla",reset;"request_magic",latency;
      "ancilla_bandwidth",bandwidth;"factories",factories] in
    let fields=List.map(fun (key,value)->key,
      Option.value(List.assoc_opt key overrides) ~default:value) original in
    let specification=Printf.sprintf
      "spec factory:\n  resource { output_qubits: %d total, workspace_qubits: 2 total, latency: %d ns, gates: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\nspec program:\n  resource { qubits: %d total, runtime: %d ns }\n"
      output latency peak runtime in
    let factory=Factory_decl.of_text specification |> Option.get in
    let m=Rules2.machine_of_kvs fields in
    let target=Rules2.compile ~m ~mkvs:fields ~factory
      ~contracts:(System_contracts.of_text(Printf.sprintf
        "spec program:\n  resource { qubits: %d total, runtime: %d ns }\n" peak runtime))
      code (input species) in
    Artifact_io.write_file(Filename.concat directory(name^".qec")) (Qec_print.render(input species));
    Artifact_io.write_file(Filename.concat directory(name^".sysprog")) (Sys_ast.render target))
    ["t_serial",MTState,1000,500,14,1,16,2000;
     "t_parallel",MTState,1000,500,14,2,18,1500;
     "t_slow_prepare",MTState,2000,500,7,1,16,3000;
     "t_slow_factory",MTState,1000,1000,14,1,16,3000;
     "ccz_serial",MCczState,1000,500,42,1,44,2000]

let () =
  if Array.length Sys.argv=4 && Sys.argv.(1)="--export" then
    export Sys.argv.(2) Sys.argv.(3);
  check "T delivery cannot exceed its allocation" (rejected 1 MTState 2 (b 0 2));
  check "CCZ delivery cannot borrow neighboring encoded blocks" (rejected 1 MCczState 1 (b 0 3));
  check "T destination must name every requested state" (rejected 2 MTState 2 (b 0 1));
  check "T destination cannot claim an undelivered state" (rejected 2 MTState 1 (b 0 2));
  check "CCZ has three encoded outputs" (rejected 3 MCczState 1 (b 0 1));
  check "two CCZ states have six encoded outputs" (rejected 6 MCczState 2 (b 0 3));
  check "two T states fit" (not(rejected 2 MTState 2 (b 0 2)));
  check "two CCZ states fit" (not(rejected 6 MCczState 2 (b 0 6)));
  let c=Rules2.ctx2_of code in
  ignore(Rules2.lower c (seq_all[Stmt(Alloc(ALogical,b 0 0));Stmt(Alloc(APhys,b 10 11))]));
  check "empty logical allocation cannot authorize encoded Y preparation"
    (match Rules2.lower c (Stmt(PrepState(PSYPlus,PFresh (b 0 1)))) with
      | _ -> false | exception Rules2.Refuse2 _ -> true);
  let c=Rules2.ctx2_of code in
  ignore(Rules2.lower c (Stmt(Alloc(ALogical,b 0 0))));
  check "empty allocation cannot authorize a logical operand"
    (match Rules2.logical_patch c (Lit 0) with
      | _ -> false | exception Rules2.Refuse2 _ -> true);
  let c=Rules2.ctx2_of ~factory:(factory MCczState) code in
  let extent=Mul(Var "n",Lit 3) in
  let symbolic={lo=Var "base";hi=Add(Var "base",extent)} in
  ignore(Rules2.lower c (Stmt(Alloc(ALogical,symbolic))));
  check "symbolic CCZ batch retains its exact source extent"
    (match Rules2.lower c (Stmt(Magic(MCczState,Var "n",Some symbolic))) with
      | _ -> true | exception Rules2.Refuse2 _ -> false);
  let c=Rules2.ctx2_of ~factory:(factory MTState) code in
  ignore(Rules2.lower c (Stmt(Alloc(ALogical,b 0 6))));
  check "interior logical suffix carries remaining allocation capacity"
    (match Rules2.lower c (Stmt(Magic(MTState,Lit 2,Some(b 1 3)))) with
      | _ -> true | exception Rules2.Refuse2 _ -> false);
  let c=Rules2.ctx2_of ~factory:(factory MCczState) code in
  ignore(Rules2.lower c (Stmt(Alloc(ALogical,b 0 6))));
  check "interior suffix cannot overrun original allocation"
    (match Rules2.lower c (Stmt(Magic(MCczState,Lit 2,Some(b 1 7)))) with
      | _ -> false | exception Rules2.Refuse2 _ -> true);
  if !failures<>[] then failwith(String.concat "\n" (List.rev !failures));
  print_endline "logical delivery extent controls passed"
