open Formalrv_compile
open Gexpr
open Qec_ast

let check label yes = if not yes then failwith ("QEC canonical text: " ^ label)
let replace old next text =
  let size=String.length old in
  let rec find i =
    if i+size>String.length text then failwith ("test marker absent: " ^ old)
    else if String.sub text i size=old then String.sub text 0 i ^ next ^
      String.sub text (i+size) (String.length text-i-size)
    else find(i+1) in find 0
let refused text = match Qec_text_input.parse text with
  | exception Qec_text_input.Error _ -> ()
  | _ -> failwith "malformed canonical input accepted"
let source =
  let factor i k : Qppm_ast.pfactor={reg=Qppm_ast.Q;qubit=Lit i;kind=k; sel = None } in
  {Qppm_ast.empty_file with prog_qubits=Some(Lit 3);prog_bits=Some(Lit 1);
    prog_body=Some(Qppm_ast.MeasP
      ([factor 0 Qppm_ast.X;factor 1 Qppm_ast.Y;factor 2 Qppm_ast.Z],
       {creg=Qppm_ast.C;cidx=Lit 0}))}

let paper,export =
  let rec options paper export = function
    | [] -> paper,export
    | "--paper"::path::rest -> options (Some path) export rest
    | "--export"::path::rest -> options paper (Some path) rest
    | _ -> failwith "usage: qec_canonical_text [--paper input.qec] [--export directory]" in
  options None None (List.tl(Array.to_list Sys.argv))

let machine latency =
  let fields=["qubits",10000;"factories",1;"max_parallel_gates",1;"decoders",1;
   "classical_data_bandwidth",1000;"qubit_routing_bandwidth",1000;"ancilla_bandwidth",1000;
   "gate1q",50;"gate2q",100;"measure",1000;"request_ancilla",1000;
   "transit",1000;"decode_syndrome",latency;"request_magic",5000;"pauli_frame_update",50] in
  Machine_decl.required_of_text ("machine { " ^ String.concat ", "
    (List.map (fun (key,value) -> Printf.sprintf "%s: %d %s"
      (Machine_decl.output_name key) value (Machine_decl.unit_for key)) fields) ^ " }")

let contracts code =
  let round name = Printf.sprintf
    "spec %s:\n  resource { qubits: %d total, runtime: 1000000 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us }"
    name (code.Code.n+1) in
  [round "surfaceRound";round "surfaceRoundLogicalAncilla";
   Printf.sprintf "spec program:\n  resource { qubits_min: %d total, qubits: 10000 total, runtime_min: 1000 ns, runtime: 1000000000 ns }"
     (3*code.n)]

let () =
  let seed=Random.State.make [|2715|] in
  let rec term depth = if depth=0 then match Random.State.int seed 3 with
    | 0 -> Lit(Random.State.int seed 8) | 1 -> Var "rv_i" | _ -> Var "n"
    else let t ()=term(depth-1) in match Random.State.int seed 8 with
      | 0 -> Add(t(),t()) | 1 -> Sub(t(),t()) | 2 -> Mul(t(),t())
      | 3 -> Div(t(),t()) | 4 -> Mod(t(),t()) | 5 -> Pow(t(),t())
      | 6 -> Arr("a",t()) | _ -> TableMax("synthBits",t()) in
  for _=1 to 1000 do let e=term 3 in
    check "target index round trip" (Qec_text_input.expr(Gexpr.pp e)=e) done;
  check "power associativity" (Qec_text_input.expr "2^3^2"=Pow(Lit 2,Pow(Lit 3,Lit 2)));
  List.iter (fun text -> match Resource_expr.parse text with
    | exception Machine_decl.Bad _ -> ()
    | _ -> failwith "scalar contract unexpectedly accepted a table") ["a[0]";"tablemax(a, 3)"];
  List.iter (fun code ->
    let qec=(Rules1.compile code source).file in
    let text=Qec_print.render qec in
    let parsed=Qec_text_input.parse text in
    check "base code and product templates" (parsed.codes=qec.codes &&
      parsed.merged_decls=qec.merged_decls);
    check "canonical text round trip" (Qec_print.render parsed=text);
    List.iter (fun latency ->
      let mkvs=machine latency and contracts=contracts code in
      let m=Rules2.machine_of_kvs mkvs in
      let original=Sys_ast.render(Rules2.compile ~m ~mkvs ~contracts code qec) in
      let restored=Sys_ast.render(Rules2.compile ~m ~mkvs ~contracts code parsed) in
      check "R2 output unchanged through text" (original=restored);
      Option.iter (fun folder ->
        let base=Filename.concat folder (Printf.sprintf "%s_%d" code.Code.name latency) in
        let write suffix text = let channel=open_out_bin (base ^ suffix) in
          output_string channel text;close_out channel in
        write ".sysprog" restored; write ".qec" text;
        write ".machine" (String.concat "\n" (Rules2.machine_block mkvs) ^ "\n");
        write ".sysspec" (String.concat "\n" contracts ^ "\n")) export)
      [700;1900])
    [Code.rotated_surface 3;Code.steane;Code.of_name "fivequbit" 3];
  let qec=(Rules1.compile (Code.rotated_surface 3) source).file in
  let text=Qec_print.render qec in
  List.iter refused [
    replace "base=Surface" "base=Unknown" text;
    replace "factors=3" "factors=2" text;
    replace "distance=unclaimed" "distance=27" text;
    replace "check_prepare=|+>" "check_prepare=|0>" text;
    replace " checks ancilla" " checks discarded" text;
    replace "commuting=proved" "commuting=assumed" text;
    replace " = split LogicDataMerged0" " = split Missing" text;
    replace "extract LogicDataMerged0[0][0]" "extract LogicDataMerged0[1][0]" text;
    replace " = split LogicDataMerged0" " = split LogicDataMerged0 trailing" text];
  let scalar=Lit 1 in
  let b={lo=Lit 0;hi=Lit 1} in
  let f={lfam="LogicalAncilla";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let extra={qec with prog_formals=qec.prog_formals @
    (if List.exists (function FFam(_,_,"LogicalAncilla") -> true | _ -> false)
       qec.prog_formals then [] else [FFam("Surface",scalar,"LogicalAncilla")]);
    body=seq_all [Stmt(Alloc(ALogical,b));Stmt(PrepState(PSYPlus,PFresh b));
      Stmt(Magic(MTState,Lit 1,Some b));Stmt(Magic(MCczState,Lit 1,Some b));
      Stmt(PpmRot{rneg=true;rexp=Add(Var "rv_i",Lit 2);raxis=[f];
        rmagic=Arr("synthT",Var "rv_i");rrounds=Lit 3;ranc=b;rbits=b;rcommuting=false})]} in
  (* Parsing preserves all fields. This deliberately overlapping allocation fixture
     is not a claim of resource admission; admission remains R2/VM's responsibility. *)
  check "ancilla, species, signed rotation and table arguments survive"
    ((Qec_text_input.parse(Qec_print.render extra)).body=extra.body);
  print_endline "Canonical text: 1000 index terms, 3 codes x 2 machines, state/rotation fields, 9 refusals passed";
  Option.iter (fun path ->
    let input=Qec_text_input.parse(Artifact_io.read_file path) in
    let text=Qec_print.render input in
    let again=Qec_text_input.parse text in
    check "paper text is stable" (Qec_print.render again=text);
    (match Qec_scalar_scope.validate input with Ok () -> () | Error message ->
      failwith ("paper scalar scope: " ^ message));
    Printf.printf "Paper QEC parsed: %d gadgets, %d parameters, %d product templates, %d bytes\n%!"
      (List.length input.gadgets) (List.length input.params)
      (List.length input.merged_decls) (String.length text)) paper
