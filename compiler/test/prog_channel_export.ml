open Formalrv_compile
open Gexpr
open Prog

(* Read the authored circuit with the production OCaml parser. This test-only
   interchange feeds an independent, bounded quantum-channel interpreter. *)
let str s = Printf.sprintf "%S" s
let list f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let node name args = list Fun.id (str name :: args)
let rec expr = function
  | Lit n -> string_of_int n
  | Var v -> node "var" [str v]
  | Add(a,b) -> binary "add" a b | Sub(a,b) -> binary "sub" a b
  | Mul(a,b) -> binary "mul" a b | Div(a,b) -> binary "div" a b
  | Pow(a,b) -> binary "pow" a b | Mod(a,b) -> binary "mod" a b
  | Arr(n,i) -> node "arr" [str n; expr i]
  | IfLt(a,b,c,d) -> node "iflt" (List.map expr [a;b;c;d])
  | RecBand(a,b,s) -> node "records" (List.map expr [a;b;s])
  | Sum(v,n,b) -> node "sum" [str v;expr n;expr b]
  | TableMax(n,b) -> node "max" [str n;expr b]
and binary n a b = node n [expr a;expr b]
let pred = function
  | PIsZero e -> node "zero" [expr e]
  | PNonzero e -> node "nonzero" [expr e]
  | PTestBit(e,k) -> node "bit" [expr e;expr k]
let map = function
  | MGen e -> node "gen" [expr e]
  | MTable es -> node "table" [list expr es]
let rec circ = function
  | CSkip -> node "skip" []
  | CX_ q -> node "x" [expr q]
  | CCXg(c,q) -> node "cx" [expr c;expr q]
  | CCCX(a,b,q) -> node "ccx" (List.map expr [a;b;q])
  | CH q -> node "h" [expr q]
  | CRz(q,k) -> node "rz" [expr q;expr k]
  | CCtrl(q,b) -> node "ctrl" [expr q;circ b]
  | CSeq(a,b) -> node "seq" [circ a;circ b]
  | CMeasure(q,c) -> node "measure" [expr q;expr c]
  | CCif(c,b) -> node "when" [expr c;circ b]
  | CCifPar(v,n,s,p,b) -> node "when_parity" [str v;expr n;expr s;pred p;circ b]
  | CEmbed(o,b) -> node "embed" [expr o;circ b]
  | CForRange(v,lo,hi,b) ->
      node "for" [str v;expr lo;expr hi;circ b]
  | CForRangeH(v,lo,hi,b) ->
      node "for_headfirst" [str v;expr lo;expr hi;circ b]
  | CForRangeDown(v,n,b) -> node "down" [str v;expr n;circ b]
  | CIte(p,a,b) -> node "if" [pred p;circ a;circ b]
  | CCall(n,args,m) -> node "call" [str n;list expr args;map m]
let () =
  if Array.length Sys.argv <> 3 then failwith "prog_channel_export source.prog output.json";
  let f = Prog.parse_file (Progc.load_prog Sys.argv.(1)) in
  let gadget d = Printf.sprintf "%s:{\"params\":%s,\"body\":%s}"
    (str d.dname) (list str d.dparams) (circ d.dbody) in
  let program p = Printf.sprintf "%s:{\"qubits\":%s,\"records\":%s,\"body\":%s}"
    (str p.pname) (expr p.pqubits) (expr p.precords) (circ p.pbody) in
  let text = "{\"gadgets\":{" ^ String.concat "," (List.map gadget f.fgadgets)
    ^ "},\"programs\":{" ^ String.concat "," (List.map program f.fprograms) ^ "}}\n" in
  Artifact_io.write_file Sys.argv.(2) text
