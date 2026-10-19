(* Independent small .qppm source interpreter shared by the QPPM pass tests (qppm_specialize, split_residues):
   it runs a program and returns its trace of concrete operations. *)
open Formalrv_compile
open Gexpr
open Qppm_ast

let fail label = failwith("oracle: "^label)

(* Independent small source interpreter: source records are overwritten in
   execution order, actuals evaluate simultaneously at call entry, and traces
   record concrete operands and branch-selected actions. *)
let execute file values bits =
  let records=Hashtbl.create 16 and trace=ref [] and measurement=ref 0 in
  let emit s=trace:=s::!trace in
  let rec expr env = function
    | Lit n->n | Var v->List.assoc v env
    | Add(a,b)->expr env a+expr env b | Sub(a,b)->max 0 (expr env a-expr env b)
    | Mul(a,b)->expr env a*expr env b
    | Div(a,b)->let n=expr env a and d=expr env b in if d=0 then 0 else n/d
    | Mod(a,b)->let n=expr env a and d=expr env b in if d=0 then n else n mod d
    | Pow(a,b)->int_of_float(float_of_int(expr env a)**float_of_int(expr env b))
    | Arr(name,i)->List.assoc (name^"["^string_of_int(expr env i)^"]") env
    | IfLt(a,b,c,d)->expr env (if expr env a<expr env b then c else d)
    | Sum(v,hi,b)->let total=ref 0 in for k=0 to expr env hi-1 do total:= !total+expr((v,k)::env)b done;!total
    | RecBand _->fail "oracle runtime argument not used"
    | TableMax _->fail "oracle table maximum not used" in
  let rec walk fuel env offset = function
    | _ when fuel=0->fail "oracle recursion limit"
    | Nop->()
    | App(a,b)->walk fuel env offset a;walk fuel env offset b
    | ForRange(v,lo,hi,b) | ForRangeH(v,lo,hi,b)->
        for k=expr env lo to expr env hi-1 do walk fuel ((v,k)::env) offset b done
    | ForRangeDown(v,hi,b)->for k=expr env hi-1 downto 0 do walk fuel ((v,k)::env) offset b done
    | Ite(p,a,b)->let selected=match p with PIsZero x->expr env x=0 | PNonzero x->expr env x<>0
        | PTestBit(x,k)->expr env x land (1 lsl expr env k)<>0 in walk fuel env offset (if selected then a else b)
    | Cond(s,b)->if Hashtbl.find records (s.creg,expr env s.cidx) then walk fuel env offset b
    | CondNot(s,b)->if not (Hashtbl.find records (s.creg,expr env s.cidx)) then walk fuel env offset b
    | Embed(e,b)->walk fuel env (offset+expr env e) b
    | Call(name,args,map)->let g=Option.get(find_gadget file name) in
        let args=List.map(expr env) args in
        let shift=match map with MapId->0 | MapShift e->expr env e in
        walk (fuel-1) (List.combine g.gparams args @ values) (offset+shift) g.gbody
    | MeasP(fs,s)->
        let operands=List.map(fun f->(if f.reg=Q then offset else 0)+expr env f.qubit) fs in
        emit("measure:"^String.concat "," (List.map string_of_int operands));
        let result=bits land (1 lsl !measurement)<>0 in incr measurement;
        Hashtbl.replace records (s.creg,expr env s.cidx) result
    | FrameP fs->List.iter(fun f->emit(Printf.sprintf "frame:%s:%s:%d" (preg_pretty f.reg)
        (pkind_pretty f.kind) ((if f.reg=Q then offset else 0)+expr env f.qubit))) fs
    | PrepMagic(_,q)->emit("prepare:"^string_of_int(expr env q))
    | _->fail "oracle unsupported leaf" in
  walk 100 values 0 (Option.get file.prog_body);
  List.rev !trace

