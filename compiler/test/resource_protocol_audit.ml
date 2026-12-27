open Formalrv_compile
open Gexpr
open Sys_ast

let check label yes = if not yes then failwith ("resource protocol audit: " ^ label)
let value e = idx_eval (fun name -> failwith ("free index: " ^ name)) e
let rec operations = function
  | Skip -> [] | Op op -> [op] | Seq (a,b) -> operations a @ operations b
  | _ -> failwith "unexpected control in one emitted extraction round"

(* The actual CSS output, with allocation+H represented by its prepared basis.
   Routing has no quantum action in this virtual-qubit fault witness. *)
type gate = Prep of bool * int | CX of int * int | Meas of bool * int
let circuit code =
  let c=Rules2.ctx2_of code in
  let ops=operations (Rules2.surface_round c (Lit 0) (Lit 0) (Lit 0)) in
  let wire site = match site.sreg with
    | RData -> value site.sidx
    | RAnc -> code.Code.n + value site.sidx
    | _ -> failwith "unexpected extraction register" in
  let reversed=List.fold_left (fun acc op -> match op.kind,op.sites,acc with
    | Route,_,_ -> acc
    | RequestAncilla (Lit 1),[s],_ -> Prep(false,wire s)::acc
    | Gate1q "H",[s],Prep(false,q)::rest when wire s=q -> Prep(true,q)::rest
    | Gate2q "CNOT",[c;t],_ -> CX(wire c,wire t)::acc
    | Measure basis,[s],_ -> Meas(basis=BX,wire s)::acc
    | _ -> failwith "unsupported extraction instruction in CSS fault witness") [] ops in
  List.rev reversed

let run ?fault code gates initial =
  let errors=Array.make (code.Code.n+Code.check_count code) false in
  List.iter (fun q -> errors.(q)<-true) initial;
  let bits=ref [] in
  List.iteri (fun i gate ->
    (match fault with Some (at,q) when i=at -> errors.(q)<-not errors.(q) | _ -> ());
    match gate with
    | Prep(_,q) -> errors.(q)<-false
    | CX(c,t) -> errors.(t)<-errors.(t) <> errors.(c)
    | Meas(x,q) -> bits := (not x && errors.(q)) :: !bits; errors.(q)<-false) gates;
  List.rev !bits,List.init code.Code.n Fun.id |> List.filter (fun q -> errors.(q))

let factor : Qec_ast.lfactor =
  {lfam="LogicData";patch=Lit 0;logical=Lit 0;lkind=Qppm_ast.Z;bound_depth=0; lsel = None}

let () =
  let code=Code.steane in
  let gates=circuit code in
  check "hook location follows the second actual check coupling"
    (List.filteri (fun i _ -> i<3) gates=[Prep(true,7);CX(7,3);CX(7,4)]);
  let hook=run ~fault:(3,7) code gates [] in
  let single=run code gates [0] in
  check "one ancilla fault spreads to data 5 and 6" (snd hook=[5;6]);
  check "the single data fault remains at data 0" (snd single=[0]);
  check "the complete first-round syndrome cannot distinguish them" (fst hook=fst single);
  check "each later ideal round repeats exactly the same syndrome"
    (run code gates [5;6]=hook && run code gates [0]=single);
  let logical_z=Code.support (List.hd code.log_z) in
  let flips sites=List.length (List.filter (fun q -> List.mem q logical_z) sites) mod 2 in
  check "identical syndromes hide different logical errors" (flips [5;6]<>flips [0]);
  Printf.printf "Steane: one syndrome-ancilla X fault produces X5 X6; its complete syndrome equals X0, but logical-Z parity differs\n";
  let batch=Qec_ast.Stmt(Qec_ast.MergeBatch ([[factor];[{factor with patch=Lit 1}]], None)) in
  let source=Qppm_parse.parse_file
    "code steane d=3\nprogram[q: 2, c: 1]:\n  measure Z data[0] -> c[0]\n" in
  let canonical=(Rules1.compile code source).file in
  if Array.length Sys.argv=2 && Sys.argv.(1)="--before" then begin
    let c=Rules2.ctx2_of code in
    let emitted=operations (Rules2.lower c batch) in
    check "old batch lowers only to routing"
      (List.length emitted=1 && List.for_all (fun op -> op.kind=Route) emitted);
    print_endline "BEFORE: two requested batch measurements lower to one route and zero measurements"
  end else begin
    (try ignore (Rules2.lower (Rules2.ctx2_of code) batch);
       failwith "legacy batch silently lost its measurements"
     with Rules2.Refuse2 _ -> ());
    (try ignore (Rules2.compile ~m:Rules2.default_machine code {canonical with body=batch});
       failwith "public R2 compiler accepted the descriptor-free batch"
     with Rules2.Refuse2 _ -> ());
    let output=Rules2.compile ~m:Rules2.default_machine code canonical in
    let report=Rules2.check_guards canonical output in
    check "actual extraction report states the fault-tolerance boundary"
      (List.exists (String.starts_with ~prefix:"EXTRACTION FAULT-TOLERANCE BOUNDARY:")
        report.g_notes);
    print_endline "Legacy descriptor-free batch is refused rather than charged as routing"
  end;
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let gate = function
      | Prep(x,q) -> Printf.sprintf ".prep %s %d" (if x then ".x" else ".z") q
      | CX(c,t) -> Printf.sprintf ".cx %d %d" c t
      | Meas(x,q) -> Printf.sprintf ".meas %s %d" (if x then ".x" else ".z") q in
    let contents="import FormalRV.QEC.Circuit.PhysCircuit\n" ^
      "import FormalRV.QParamQEC.Syntax\n\n" ^
      "/-!\n# The Steane code and one extraction round\n\n" ^
      "Data reflected from Code.steane and the actual Rules2.surface_round output.\n" ^
      "-/\n\n" ^
      "namespace FormalRV.CompilerExportTests.ExtractionFaultFixture\n" ^
      "def code : FormalRV.QParamQEC.Syntax.CodeBlock := " ^
      Lean_export.render (Lean_export.code_block code) ^ "\n" ^
      "def round : FormalRV.QEC.Circuit.PhysCircuit :=\n  [" ^
      String.concat ", " (List.map (fun g -> "(" ^ gate g ^ ")") gates) ^ "]\n" ^
      "end FormalRV.CompilerExportTests.ExtractionFaultFixture\n" in
    Artifact_io.write_file Sys.argv.(2) contents
  end
