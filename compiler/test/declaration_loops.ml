open Formalrv_compile
open Gexpr
open Sys_ast

let failures=ref []
let check name ok = if not ok then failures:=name :: !failures
let site e = Op(mk (Gate1q "H") ~sites:[site_at RData e])
let loop v lo hi body = ForRange(v,lo,hi,Lit 100,body)
let eval env = idx_eval (fun key -> match List.assoc_opt key env with
  | Some n -> n | None -> failwith ("unbound declaration variable " ^ key))
let check_bound name env expected body =
  let actual=eval env (totals_of body).t_data in
  check name (expected <= actual)

let export directory machine_path =
  let write name text =
    let channel=open_out_bin (Filename.concat directory name) in
    Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text) in
  let original=Machine_decl.required_of_text (Artifact_io.read_file machine_path) in
  let code=Code.of_name "surface" 1 in
  let source : Qec_ast.qec_file={params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
    prog_formals=[];prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);body=Skip;
    ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 0}} in
  List.iter (fun (name,gate,parallel,expression,width,runtime) ->
    let overrides=["qubits",width;"gate1q",gate;"max_parallel_gates",parallel] in
    let fields=List.map (fun (key,value) -> key,
      Option.value (List.assoc_opt key overrides) ~default:value) original in
    let machine=Rules2.machine_of_kvs fields in
    let contracts=System_contracts.of_text (Printf.sprintf
      "spec program:\n  resource { qubits: %d total, runtime: %d ns }\n" width runtime) in
    let template=Rules2.compile ~m:machine ~mkvs:fields ~contracts code source in
    let body=ForRange("i",Lit 0,Lit 4,Lit gate,site expression) in
    let file={template with body;ftotals=totals_of body;
      mhdr=List.filter (fun s -> not(String.starts_with ~prefix:"# resource scheduler:" s))
        template.mhdr} in
    let output=Resource_schedule.optimize ~hold:(Rules2.hold_of machine) ~mkvs:fields
      ~factory:None ~envelopes:(System_contracts.envelopes contracts) file in
    write (name ^ ".sysprog") (Sys_ast.render output))
    ["decreasing_fast",100,2,Sub(Lit 10,Var "i"),11,200;
     "decreasing_slow",250,1,Sub(Lit 10,Var "i"),11,1000;
     "remainder_fast",100,2,Mod(Var "i",Lit 3),3,200;
     "remainder_slow",250,1,Mod(Var "i",Lit 3),3,1000];
  let i=Var "i" in
  let cases=[Lit 0,Var "n",Add(Sub(Lit 10,i),Lit 1);
    Lit 0,Var "n",Add(Div(Lit 24,Add(i,Lit 1)),Lit 1);
    Lit 0,Var "n",Add(Mod(i,Lit 3),Lit 1);
    Lit 0,Var "n",Add(Arr("addresses",i),Lit 1);
    Add(i,Lit 1),Add(i,Lit 3),Add(Sub(Lit 10,i),Lit 1)] in
  let entries=List.map (fun (lo,hi,expression) ->
    let upper=loop_ceiling "i" lo hi expression in
    let terms=List.map (fun e -> Lean_export.render (Lean_export.idx e)) [lo;hi;expression;upper] in
    "  (" ^ String.concat ",\n   " terms ^ ")") cases in
  write "Bounds.lean" ("import FormalRV.Compile.Lowering.Loops.DeclarationCeiling\n\n" ^
    "namespace FormalRV.Examples.DeclarationLoops\n\n" ^
    "open FormalRV.QEC.Parametric (IdxExpr)\n\n" ^
    "-- Exact loop endpoints, body ceilings and inferred outputs from the OCaml pass.\n" ^
    "def cases : List (IdxExpr × IdxExpr × IdxExpr × IdxExpr) := [\n" ^
    String.concat ",\n" entries ^ "]\n\nend FormalRV.Examples.DeclarationLoops\n")

let () =
  let i=Var "i" in
  check_bound "decreasing addresses need the first trip" [] 11
    (loop "i" (Lit 0) (Lit 4) (site (Sub(Lit 10,i))));
  check_bound "changing denominator needs its lower endpoint" [] 25
    (loop "i" (Lit 0) (Lit 4) (site (Div(Lit 24,Add(i,Lit 1)))));
  check_bound "interior remainder peak exceeds both endpoints" [] 3
    (loop "i" (Lit 0) (Lit 4) (site (Mod(i,Lit 3))));
  check_bound "table entries require a prefix maximum" ["addresses[0]",8;"addresses[1]",1;
    "addresses[2]",9;"addresses[3]",0] 10
    (loop "i" (Lit 0) (Lit 4) (site (Arr("addresses",i))));
  check_bound "nested decreasing addresses retain the enclosing range" [] 11
    (loop "i" (Lit 0) (Lit 4)
      (loop "j" (Lit 0) (Add(i,Lit 1)) (site(Sub(Lit 10,Var "j")))));
  check_bound "shadowed loop endpoint belongs to the outer scope" [] 11
    (loop "i" (Lit 0) (Lit 4)
      (loop "i" (Lit 0) (Add(i,Lit 1)) (site(Sub(Lit 10,i)))));
  check "literal empty loops contribute no declaration"
    ((totals_of (loop "i" (Lit 4) (Lit 2) (site (Lit 999)))).t_data=Lit 0);
  check_bound "fresh temporary cannot capture an existing parameter"
    ["rv_declaration_bound0",100] 104
    (loop "i" (Lit 0) (Lit 4) (site(Add(Var "rv_declaration_bound0",i))));
  check "unsupported nonlinear exponent bounds are explicit refusals"
    (try ignore(totals_of (loop "i" (Lit 0) (Var "n") (site(Pow(i,i)))));false
     with Gexpr.Refused _ -> true);
  let expressions=[i;Sub(Lit 10,i);Div(Lit 24,Add(i,Lit 1));Mod(i,Lit 3);
    Mod(Lit 24,Add(i,Lit 1));Mul(i,Sub(Lit 10,i));Pow(Lit 2,Mod(i,Lit 4));
    Arr("addresses",Mod(i,Lit 4));Add(i,Var "offset")] in
  let probes=ref 0 in
  List.iter (fun expression ->
    let body=Op(mk (RequestMagic 0) ~sites:[site_at RData expression]
      ~work:[site_at RAnc expression]
      ~reads:[{rreg=CRec;rbase=expression;rlen=Lit 1}]
      ~writes:[{rreg=CSyn;rbase=expression;rlen=Lit 1}]) in
    let inferred=totals_of (loop "i" (Var "lo") (Var "hi") body) in
    for lo=0 to 4 do for hi=0 to 8 do for offset=0 to 3 do
      let env=["lo",lo;"hi",hi;"offset",offset;"addresses[0]",8;
        "addresses[1]",1;"addresses[2]",9;"addresses[3]",0] in
      let caps=List.map (eval env) [inferred.t_data;inferred.t_anc;inferred.t_c;inferred.t_syn] in
      for value=lo to hi-1 do
        let endpoint=eval (("i",value)::env) expression+1 in
        check "all four register ceilings cover every actual iteration"
          (List.for_all (fun cap -> endpoint<=cap) caps);
        incr probes
      done
    done done done) expressions;
  check "large loop bounds are inferred without enumerating iterations"
    ((totals_of (loop "i" (Lit 0) (Lit 100000000) (site(Mod(i,Lit 3))))).t_data=Lit 3);
  match List.rev !failures with
  | [] ->
    Printf.printf "declaration loops: ten controls and %d four-register iteration checks passed\n"
      !probes;
    (match Array.to_list Sys.argv with
     | [_;"--export";directory;machine] -> export directory machine
     | [_] -> ()
     | _ -> failwith "declaration_loops [--export directory machine-input]")
  | bad -> failwith (String.concat "; " bad)
