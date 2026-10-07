open Formalrv_compile
open Gexpr
open Qec_ast

let source = Qppm_parse.parse_file
  "code steane d=3\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n"
let code=Code.steane
let target=(Rules1.compile code source).file
let rec change f = function
  | Stmt s -> f s
  | Seq(a,b) -> Seq(change f a,change f b)
  | ForRange(v,l,h,b) -> ForRange(v,l,h,change f b)
  | Guard(g,b) -> Guard(g,change f b)
  | p -> p
let without_parent = change (function Extract _ | Decode(_,Some(CSyn,_)) -> Skip
  | s -> Stmt s) target.body
let without_seam_decode = change (function Decode(_,Some(CRec,_)) -> Skip
  | s -> Stmt s) target.body
let short_seam_decode = change (function Decode(_,Some(CRec,b)) ->
  Stmt(Decode(Lit 1,Some(CRec,b))) | s -> Stmt s) target.body
let without_split = change (function Split _ -> Skip | s -> Stmt s) target.body
let compile body=Rules2.compile ~m:Rules2.default_machine code {target with body}
let cases=["parent extraction and decoder",without_parent;
  "connection-check decoder",without_seam_decode;
  "connection-check decoder rounds",short_seam_decode;"split measurement",without_split]
let () =
  ignore(compile target.body);
  if Array.length Sys.argv=2 && Sys.argv.(1)="--before" then
    List.iter (fun (name,body) -> ignore(compile body);
      Printf.printf "BEFORE: public R2 accepts missing/wrong %s\n%!" name) cases
  else begin
    List.iter (fun (name,body) -> match compile body with
      | _ -> failwith ("accepted missing/wrong " ^ name)
      | exception Rules2.Refuse2 _ -> ()) cases;
    ignore(compile (ForRange("i",Lit 0,Lit 2,target.body)));
    ignore(compile (Guard([],target.body)));
    let interrupted=change (function Extract _ as s -> Guard([],Stmt s)
      | s -> Stmt s) target.body in
    (match compile interrupted with
     | _ -> failwith "accepted surgery spread across a guard boundary"
     | exception Rules2.Refuse2 _ -> ());
    let gadget:Qec_ast.gadget={grequires=[]; gmagic_in = [];gname="broken";gformals=target.prog_formals;
      gbody=without_split;gtotals=target.ftotals} in
    ignore(Rules2.compile ~m:Rules2.default_machine code
      {target with body=Skip;gadgets=[{gadget with gbody=target.body}]});
    (match Rules2.compile ~m:Rules2.default_machine code
      {target with body=Skip;gadgets=[gadget]} with
     | _ -> failwith "accepted incomplete surgery in a gadget"
     | exception Rules2.Refuse2 _ -> ());
    ignore(Rules2.compile ~m:Rules2.default_machine code
      (Qec_text_input.parse (Qec_print.render target)));
    print_endline "surgery completion: missing parent checks, seam decoder, rounds and split refused"
  end
