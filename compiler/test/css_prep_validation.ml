open Formalrv_compile

let checks=ref 0
let require name condition =
  incr checks;
  if not condition then failwith ("CSS encoder validation: " ^ name)
let accepts code gates = Css_prep.verify_y_plus code gates = Ok ()
let rejects name code gates =
  require name (match Css_prep.verify_y_plus code gates with Error _ -> true | Ok () -> false)

let proof_exports directory =
  List.iter (fun (name,code) ->
    let buf=Buffer.create 4096 in
    let line s=Buffer.add_string buf (s ^ "\n") in
    line "import FormalRV.Compile.System.Physical.EncoderCodeContract";
    line ("namespace FormalRV.Examples.EncoderWords." ^ name);
    line "open FormalRV.Compile FormalRV.QParamQEC.Syntax SignedEncoderTableau";
    line "set_option maxRecDepth 100000";
    line "set_option maxHeartbeats 16000000";
    line "def code : CodeBlock := {";
    line (Printf.sprintf "  name := %S, n := %d, k := %d, d := %d" code.Code.name code.n code.k code.d);
    List.iter (fun (field,ops) ->
      line ("  " ^ field ^ " := [");
      List.iteri (fun i op -> line ("    " ^ Lean_export.render(Lean_export.code_oper op) ^
          if i=List.length ops-1 then "" else ",")) ops;
      line "  ]") ["stabs",code.stabs;"logX",code.log_x;"logZ",code.log_z];
    line "}";
    line (Printf.sprintf "def word : List (Instruction %d) := [" (code.n-2));
    let gs=Css_prep.y_plus code in
    List.iteri (fun i g ->
      let c,t,gate=match g with
        | Css_prep.Cnot(c,t) -> c,t,".cnot"
        | Css_prep.H q -> q,(if q=0 then 1 else 0),".control .h"
        | Css_prep.S q -> q,(if q=0 then 1 else 0),".control .s"
        | Css_prep.Sdg q -> q,(if q=0 then 1 else 0),".control .sdg"
        | Css_prep.X q -> q,(if q=0 then 1 else 0),".control .x" in
      line (Printf.sprintf "  ⟨⟨%d, by decide⟩, ⟨%d, by decide⟩, by decide, %s⟩%s"
        c t gate (if i=List.length gs-1 then "" else ","))) gs;
    line "]";
    line "theorem accepted : EncoderCodeContract.check code word = true := by decide +kernel";
    line "#verify_clean accepted";
    line ("end FormalRV.Examples.EncoderWords." ^ name);
    Artifact_io.write_file (Filename.concat directory (name^".lean")) (Buffer.contents buf);
    let array f xs="[" ^ String.concat "," (List.map f xs) ^ "]" in
    let op (o : Code.oper)=Printf.sprintf "{\"negative\":%b,\"sites\":%s}"
      o.negative (array (fun (q,p)->Printf.sprintf "[%d,%S]" q (Code.pauli_pretty p)) o.sites) in
    let gate = function
      | Css_prep.Cnot(c,t) -> Printf.sprintf "[\"CNOT\",%d,%d]" c t
      | Css_prep.H q -> Printf.sprintf "[\"H\",%d]" q
      | Css_prep.S q -> Printf.sprintf "[\"S\",%d]" q
      | Css_prep.Sdg q -> Printf.sprintf "[\"Sdg\",%d]" q
      | Css_prep.X q -> Printf.sprintf "[\"X\",%d]" q in
    Artifact_io.write_file (Filename.concat directory (name^".json"))
      (Printf.sprintf "{\"name\":%S,\"n\":%d,\"k\":%d,\"stabs\":%s,\"log_x\":%s,\"log_z\":%s,\"gates\":%s}\n"
        code.name code.n code.k (array op code.stabs) (array op code.log_x)
        (array op code.log_z) (array gate gs)))
    ["Steane",Code.steane;"Surface3",Code.rotated_surface 3;
     "Surface5",Code.rotated_surface 5;"TwoLogical",Code.two_logical]

let export directory template =
  let open Gexpr in
  let open Qec_ast in
  let code : Code.block = {name="PhasePair";n=2;k=1;d=1;
    stabs=[Code.uniform Code.PZ [0;1]];
    log_x=[Code.uniform Code.PX [0;1]];log_z=[Code.uniform Code.PZ [0]]; phases = []} in
  let band={lo=Lit 0;hi=Lit 1} in
  let source : qec_file = {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
    prog_formals=[FFam(code.name,Lit 0,"LogicData");FFam(code.name,Lit 1,"LogicalAncilla")];
    prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
    body=seq_all[Stmt(Alloc(ALogical,band));Stmt(PrepState(PSYPlus,PFresh band))];
    ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 1}} in
  let original=Machine_decl.required_of_text(Artifact_io.read_file template) in
  List.iter (fun (name,route,decode,bandwidth,runtime) ->
    let overrides=["qubits",3;"qubit_routing_bandwidth",6;"transit",route;"decode_syndrome",decode;"react",decode;
      "ancilla_bandwidth",bandwidth] in
    let fields=List.map(fun (key,value)->key,
      Option.value(List.assoc_opt key overrides) ~default:value) original in
    let target=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
      ~contracts:(System_contracts.of_text (Printf.sprintf
        "spec program:\n  resource { qubits: 3 total, runtime: %d ns }\n" runtime)) code source in
    Artifact_io.write_file (Filename.concat directory (name^".qec")) (Qec_print.render source);
    Artifact_io.write_file (Filename.concat directory (name^".machine"))
      (String.concat "\n" (target.Sys_ast.mblock @ target.Sys_ast.sblock) ^ "\n");
    Artifact_io.write_file (Filename.concat directory (name^".sysprog")) (Sys_ast.render target))
    ["baseline",500,200,14,3100; "slow_route",1000,200,14,4100;
     "slow_decode",500,900,14,3800; "slow_prepare",500,200,2,3200]

let () =
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export-proof" then proof_exports Sys.argv.(2);
  if Array.length Sys.argv=4 && Sys.argv.(1)="--export" then export Sys.argv.(2) Sys.argv.(3);
  List.iter (fun code ->
    let gates=Css_prep.y_plus code in
    require (code.Code.name ^ " synthesized word") (accepts code gates);
    rejects (code.name ^ " missing phase") code
      (List.filter (function Css_prep.S _ -> false | _ -> true) gates);
    rejects (code.name ^ " conjugated phase") code
      (List.map (function Css_prep.S q -> Css_prep.Sdg q | g -> g) gates))
    [Code.rotated_surface 1; Code.rotated_surface 3; Code.rotated_surface 5;
     Code.steane; Code.two_logical;
     {Code.steane with stabs=List.hd Code.steane.stabs :: Code.steane.stabs}];
  let code=Code.steane in
  let gates=Css_prep.y_plus code in
  let rec drop_cnot = function
    | Css_prep.Cnot _ :: rest -> rest
    | g :: rest -> g :: drop_cnot rest
    | [] -> failwith "fixture has no CNOT" in
  rejects "missing entangling gate" code (drop_cnot gates);
  rejects "CNOT outside allocation" code (gates @ [Css_prep.Cnot (0,code.n)]);
  rejects "CNOT aliases operands" code (gates @ [Css_prep.Cnot (0,0)]);
  rejects "single gate outside allocation" code (gates @ [Css_prep.H (-1)]);
  require "inverse phase gates cancel" (accepts code (gates @ [Css_prep.S 0; Css_prep.Sdg 0]));
  let multi=Code.two_logical in
  let flip_spectator=List.map (fun q -> Css_prep.X q)
      (Code.support (List.nth multi.log_x 1)) in
  rejects "spectator logical output changed" multi (Css_prep.y_plus multi @ flip_spectator);
  (* 625 physical qubits: no dense statevector could run this regression. *)
  let large=Code.rotated_surface 25 in
  require "625-qubit encoder" (accepts large (Css_prep.y_plus large));
  Printf.printf "CSS encoder signed validation: %d checks passed\n" !checks
