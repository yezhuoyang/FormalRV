open Formalrv_compile
open Gexpr
open Qppm_ast

let parse = Qppm_parse.parse_file
let apply names f = fst(Qppm_inline.apply names f)
let fail label = failwith("call expansion: "^label)
let check label value = if not value then fail label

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

let rec frames = function
  | Qec_ast.Stmt(CondFrame([SelBits(CRec,b,_)],_))->[b]
  | Seq(a,b)->frames a @ frames b
  | ForRange(_,_,_,b) | Guard(_,b)->frames b
  | _->[]

let () =
  let source=parse "code surface d=1\ngadget use(r):\n  when c[r]:\n    frame X data[0]\nprogram[q: 1, c: 51]:\n  measure Z data[0] -> c[50]\n  use(50)\n" in
  let old=Rules1.compile (Code.rotated_surface 1) source in
  check "original incoming-record counterexample is unresolved" (old.unresolved<>[]);
  let transformed=apply ["use"] source in
  let compiled=Rules1.compile (Code.rotated_surface 1) transformed in
  check "incoming producer now resolves" (compiled.unresolved=[] && compiled.refusals=[] &&
    Qec_ast.drops_lost compiled.drops=0);
  (match frames compiled.file.body with
   | [band]->check "read actual measurement parity, not source address 50"
       (fold band.lo=Lit 0 && fold band.hi=Lit 2)
   | _->fail "missing correction");
  for bits=0 to 1 do check "both outcomes" (execute source [] bits=execute transformed [] bits) done;
  let text="params n, qecInline0\ncode surface d=1\ngadget use(a,b):\n  for 0 <= n < 2:\n    when c[a]:\n      frame X data[b+n]\ngadget wrap(a,b):\n  use(b,a)\nprogram[q: 20, c: 30]:\n  for 0 <= i < n:\n    measure Z data[0] -> c[i]\n    wrap(i+2,i)\n  @ shift(3):\n    use(0,1)\n" in
  let original=parse text in
  let changed=apply ["use";"wrap"] original in
  for n=1 to 5 do for bits=0 to (1 lsl n)-1 do
    let env=["n",n;"qecInline0",17] in
    check "nested calls, swaps, shadowing, loops and shifts"
      (execute original env bits=execute changed env bits)
  done done;
  check "deterministic fresh names" (changed=apply ["wrap";"use"] original);
  let identity,report=Qppm_inline.apply [] original in
  check "default unchanged" (identity=original && report.expanded_calls=0);
  let sum=Sum("x",Lit 3,Add(Var "a",Var "x")) in
  let source={empty_file with params=["x"];gadgets=[{gname="f";gparams=["a"];
      gbody=FrameP[{qubit=sum;kind=X;reg=Q}]}];
      prog_body=Some(Call("f",[Var "x"],MapId))} in
  let changed=apply ["f"] source in
  for x=0 to 8 do check "bounded sum capture" (execute source ["x",x] 0=execute changed ["x",x] 0) done;
  let refused label action=match action () with _->fail("accepted "^label)
    | exception Qppm_inline.Refused _->() in
  refused "unknown selected gadget" (fun()->apply ["missing"] original);
  refused "bounded expansion" (fun()->Qppm_inline.apply ~max_nodes:2 ["use"] original);
  refused "selected recursion" (fun()->apply ["f"]
    (parse "gadget f(n):\n  f(n)\nprogram[q: 1, c: 1]:\n  f(1)\n"));
  refused "wrong arity" (fun()->apply ["f"]
    (parse "gadget f(n):\n  frame X data[0]\nprogram[q: 1, c: 1]:\n  f()\n"));
  refused "runtime actual evaluation point" (fun()->apply ["f"]
    {source with prog_body=Some(Call("f",[RecBand(Lit 0,Lit 1,Lit 1)],MapId))});
  let alias=parse "params i, j\ngadget use(r):\n  when c[r]:\n    frame X data[0]\nprogram[q: 1, c: i+j+1]:\n  measure Z data[0] -> c[i]\n  measure Z data[0] -> c[j]\n  use(i)\n" in
  (match Rules1.compile (Code.rotated_surface 1) (apply ["use"] alias) with
   | _->fail "expansion erased unresolved newer alias"
   | exception Rules1.Refuse1 _->());
  let specialized_source=parse "params n, x\nwitness n=2, x=3\ngadget work(n):\n  for 0 <= x < n:\n    frame X data[x]\nprogram[q: n+x+5, c: 1]:\n  work(n+1)\n  for 0 <= x < n:\n    frame X data[x]\n" in
  List.iter(fun names->
    let specialized,report=Qppm_inline.apply ~bindings:["n",2] names specialized_source in
    check "specialized global declaration" (specialized.params=["x"] &&
      specialized.witness_decl=Some["x",3] && report.specialized=["n",2]);
    check "specialized headers" (fold(of_gexpr(Option.get specialized.prog_qubits))=Add(Lit 2,Add(Var "x",Lit 5)) ||
      Gexpr.idx_eval(fun _->3)(of_gexpr(Option.get specialized.prog_qubits))=10);
    check "specialization respects formal and loop shadowing"
      (execute specialized_source ["n",2;"x",3] 0=execute specialized ["x",3] 0)
  ) [[];["work"]];
  refused "unknown specialization" (fun()->Qppm_inline.apply ~bindings:["absent",1] [] specialized_source);
  refused "negative specialization" (fun()->Qppm_inline.apply ~bindings:["n",-1] [] specialized_source);
  refused "conflicting witness specialization" (fun()->Qppm_inline.apply ~bindings:["n",1] [] specialized_source);
  refused "duplicate specialization" (fun()->Qppm_inline.apply ~bindings:["n",2;"n",2] [] specialized_source);
  refused "table specialization" (fun()->Qppm_inline.apply ~bindings:["T",2] []
    (parse "params T\nprogram[q: 4, c: 1]:\n  frame X data[T[0]]\n"));
  for n=0 to 5 do
    List.iter(fun different ->
      let text="params n\ngadget leaf(count):\n  for 0 <= k < count:\n    frame X data[k]\ngadget wrapper(count):\n  leaf(count+1)\nprogram[q: n+4, c: 1]:\n  wrapper(n)\n" ^
        (if different then "  wrapper(n+1)\n" else "  wrapper(n)\n") in
      let original=parse text in
      let specialized,report=Qppm_inline.apply ~bindings:["n",n] [] original in
      check "closed-file constant propagation preserves execution"
        (execute original ["n",n] 0=execute specialized [] 0);
      check "all call sites must agree before changing an interface"
        (List.mem_assoc "wrapper" report.specialized_calls = not different);
      check "constants propagate through retained wrappers"
        (List.mem_assoc "leaf" report.specialized_calls = not different)
    ) [false;true]
  done;
  print_endline "call expansion: exact incoming parity, 73 source traces, 14 specialization traces, hygiene, bounded expansion and refusal controls passed"
