open Formalrv_compile
open Gexpr
open Qec_ast

let check label ok = if not ok then failwith ("surgery preparation: " ^ label)
let code = Code.steane
let source = Qppm_parse.parse_file
  "code steane d=3\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n"
let canonical = (Rules1.compile code source).file
let rec change f = function
  | Stmt (PrepPlus b) -> f b
  | Seq(a,b) -> Seq(change f a,change f b)
  | ForRange(v,l,h,b) -> ForRange(v,l,h,change f b)
  | Guard(g,b) -> Guard(g,change f b)
  | p -> p
let compile body = Rules2.compile ~m:Rules2.default_machine code {canonical with body}
let missing = change (fun _ -> Skip) canonical.body
let repeated = change (fun b -> Seq(Stmt(PrepPlus b),Stmt(PrepPlus b))) canonical.body
let refused label body = match compile body with
  | _ -> failwith ("surgery preparation accepted " ^ label)
  | exception Rules2.Refuse2 _ -> ()
let () =
  ignore (compile canonical.body);
  if Array.length Sys.argv=2 && Sys.argv.(1)="--before" then begin
    ignore (compile missing); ignore (compile repeated);
    print_endline "BEFORE: R2 accepts missing and repeated canonical helper preparation"
  end else begin
    refused "missing helper preparation" missing;
    refused "repeated helper Hadamard" repeated;
    refused "guard-only preparation" (change (fun b ->
      Guard([SelBits(CRec,{lo=Lit 0;hi=Lit 1},0)],Stmt(PrepPlus b))) canonical.body);
    ignore (compile (ForRange("i",Lit 0,Lit 2,canonical.body)));
    ignore (compile (Guard([SelBits(CRec,{lo=Lit 0;hi=Lit 1},0)],canonical.body)));
    let parsed = Qec_text_input.parse (Qec_print.render canonical) in
    ignore (Rules2.compile ~m:Rules2.default_machine code parsed);
    check "helper instruction actually exists in the positive source" (missing<>canonical.body);
    print_endline "surgery preparation: missing, repeated and guard-only prefixes refused; complete blocks retained"
  end
