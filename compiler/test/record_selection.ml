open Formalrv_compile
open Gexpr

let check label b = if not b then failwith ("record selection: " ^ label)
let code = Code.rotated_surface 1
let parse = Qppm_parse.parse_file
let compile text = Rules1.compile ~select_record_writers:true code (parse text)
let refused label f = match f () with
  | _ -> failwith ("record selection accepted " ^ label)
  | exception Rules1.Refuse1 _ -> ()

let rec value env = function
  | Lit n -> n | Var v -> List.assoc v env
  | Add(a,b) -> value env a + value env b
  | Sub(a,b) -> max 0 (value env a - value env b)
  | Mul(a,b) -> value env a * value env b
  | Div(a,b) -> let b=value env b in if b=0 then 0 else value env a/b
  | Mod(a,b) -> let b=value env b in if b=0 then value env a else value env a mod b
  | Pow(a,b) -> int_of_float (float_of_int(value env a) ** float_of_int(value env b))
  | Arr _ | TableMax _ -> failwith "oracle table not used"
  | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e

(* Independent record oracle. Source writes overwrite a dictionary. Target
   writes assign fresh measurement bands; corrections read their actual parity.
   It checks record transport, not the quantum implementation of measurement. *)
let source_trace file env bits =
  let records=Hashtbl.create 8 and serial=ref 0 and trace=ref [] in
  let eval env e=value env (of_gexpr e) in
  let rec run env = function
    | Qppm_ast.Nop -> ()
    | App(a,b) -> run env a; run env b
    | ForRange(v,lo,hi,b) -> for i=eval env lo to eval env hi-1 do run ((v,i)::env) b done
    | Ite(pred,a,b) -> let test=match pred with
        | PIsZero e -> eval env e=0 | PNonzero e -> eval env e<>0
        | PTestBit(e,k) -> eval env e land (1 lsl eval env k)<>0 in
        run env (if test then a else b)
    | Call(name,args,MapId) ->
        let callee=Option.get(Qppm_ast.find_gadget file name) in
        let actuals=List.map(eval env) args in
        run (List.combine callee.gparams actuals @ env) callee.gbody
    | MeasP(_,s) -> Hashtbl.replace records (s.creg,eval env s.cidx) (bits land (1 lsl !serial)<>0); incr serial
    | Cond(s,b) -> if Hashtbl.find records (s.creg,eval env s.cidx) then run env b
    | FrameP fs -> List.iter (fun (f:Qppm_ast.pfactor) -> trace:=eval env f.qubit::!trace) fs
    | _ -> failwith "source oracle unsupported instruction" in
  run env (Option.get file.Qppm_ast.prog_body); List.rev !trace

let target_trace file env bits =
  let records=Hashtbl.create 16 and serial=ref 0 and trace=ref [] in
  let selector env base = function
    | Qec_ast.SelBits(CRec,b,_) ->
        let parity=ref false in
        for i=base+value env b.lo to base+value env b.hi-1 do parity:= !parity <> Hashtbl.find records i done;
        !parity
    | _ -> failwith "target oracle unsupported selector" in
  let rec run env base = function
    | Qec_ast.Skip -> ()
    | Seq(a,b) -> run env base a;run env base b
    | ForRange(v,lo,hi,b) -> for i=value env lo to value env hi-1 do run ((v,i)::env) base b done
    | Guard(s,b) -> if List.for_all (selector env base) s then run env base b
    | Stmt(MergeOp(_,Some m)) ->
        for i=base+value env m.mout.lo to base+value env m.mout.hi-1 do
          check "fresh target measurement record" (not (Hashtbl.mem records i));
          Hashtbl.add records i (i=base+value env m.mout.hi-1 && bits land (1 lsl !serial)<>0)
        done; incr serial
    | Stmt(CondFrame(s,fs)) -> if List.for_all (selector env base) s then
        List.iter(fun (f:Qec_ast.lfactor)->trace:=value env f.patch::!trace) fs
    | Stmt(Frame fs) -> List.iter(fun (f:Qec_ast.lfactor)->trace:=value env f.patch::!trace) fs
    | Stmt _ -> ()
    | Call(name,args) ->
        let callee=List.find(fun (g:Qec_ast.gadget)->g.gname=name) file.Qec_ast.gadgets in
        let actuals=List.filter_map(fun (formal,actual)->match formal with
          | Qec_ast.FIdx name -> Some(name,value env actual) | FFam _ -> None)
            (List.combine callee.gformals args) in
        run (actuals @ env) (base + List.assoc "rv_recbase" actuals) callee.gbody in
  run env 0 file.Qec_ast.body;List.rev !trace

let trials=ref 0
let compare text values outcomes =
  let source=parse text in
  let result=compile text in
  check "complete lowering" (result.unresolved=[] && result.refusals=[] && Qec_ast.drops_lost result.drops=0);
  List.iter(fun env -> for bits=0 to outcomes-1 do
    check "concrete source/target frame trace" (source_trace source env bits=target_trace result.file env bits);
    incr trials
  done) values

let base = "params i, j, k\ncode surface d=1\nprogram[q: 2, c: i+j+k+4]:\n"
let write index = "  measure Z data[0] -> c[" ^ index ^ "]\n"
let read index = "  when c[" ^ index ^ "]:\n    frame X data[1]\n"
let values = List.concat_map(fun i->List.concat_map(fun j->List.init 4(fun k->["i",i;"j",j;"k",k]))
  [0;1;2;3]) [0;1;2;3]

let () =
  let aliases=base ^ write "i" ^ write "j" ^ write "k" ^ read "i" in
  refused "default ambiguous alias" (fun()->Rules1.compile code (parse aliases));
  compare aliases values 8;
  compare (base ^ write "i" ^ write "i-1" ^ read "i") values 4;
  compare (base ^ write "i" ^ write "i+1" ^ read "i") values 4;
  compare (base ^ write "i" ^ write "j" ^ write "i" ^ read "i") values 8;
  compare (base ^ write "i" ^ "  measure Z data[0] -> m[j]\n" ^ read "i") values 4;
  compare (base ^ write "i" ^ "  for 0 <= trip < 1:\n    measure Z data[0] -> c[j]\n    when c[i]:\n      frame X data[1]\n") values 4;
  compare (base ^ "  for 0 <= trip < 3:\n    measure Z data[0] -> c[i]\n    measure Z data[0] -> c[j]\n    when c[i]:\n      frame X data[1]\n") values 64;
  compare (base ^ write "i" ^
    "  if k = 0:\n    measure Z data[0] -> c[j]\n  else:\n    measure Z data[0] -> c[k]\n" ^ read "i") values 4;
  compare (base ^ write "i" ^
    "  if k = 0:\n    if j = 0:\n      measure Z data[0] -> c[j]\n    else:\n      frame X data[0]\n  else:\n    frame X data[0]\n" ^ read "i") values 4;
  compare (base ^ write "i" ^
    "  for 0 <= trip < j:\n    measure Z data[0] -> c[trip]\n" ^ read "i") values 16;
  compare (base ^ write "i" ^
    "  if k = 0:\n    for 0 <= trip < j:\n      measure Z data[0] -> c[trip]\n  else:\n    frame X data[0]\n" ^ read "i") values 16;
  let wider=List.concat_map(fun i->List.init 5(fun j->["i",i;"j",j;"k",0]))
    (List.init 13 Fun.id) in
  compare (base ^ write "i" ^
    "  for 1 <= trip < j:\n    measure Z data[0] -> c[3*trip+1]\n" ^ read "i") wider 16;
  compare (base ^ write "i" ^
    "  for 1 <= trip < j:\n    measure Z data[0] -> c[3*(trip-1)+1]\n" ^ read "i") wider 16;
  compare (base ^
    "  for 1 <= trip < j:\n    measure Z data[0] -> c[k+trip-1]\n" ^
    "  for 1 <= reader < j:\n    when c[k+reader-1]:\n      frame X data[0]\n      frame X data[1]\n") values 8;
  compare (base ^ write "i" ^
    "  for 0 <= trip < j:\n    if trip = 0:\n      measure Z data[0] -> c[trip]\n    else:\n      frame X data[0]\n" ^ read "i") values 4;
  compare (base ^ write "i" ^
    "  for 0 <= outer < 2:\n    for 0 <= inner < j:\n      measure Z data[0] -> c[outer*2+inner]\n" ^ read "i") values 128;
  compare (base ^ write "i" ^
    "  for 1 <= outer < 3:\n    for 1 <= inner < outer+1:\n      if outer-1 = 0:\n        measure Z data[0] -> c[inner-1]\n      else:\n        frame X data[0]\n" ^ read "i") values 8;
  compare (base ^ write "i" ^
    "  for 0 <= outer < 3:\n    for 1 <= inner < 2^(2-outer):\n      measure Z data[0] -> c[(2^outer-1)*2^(3-outer)-outer+inner-1]\n" ^ read "i") values 32;
  compare (base ^ write "i" ^
    "  for 0 <= outer < 0:\n    for 0 <= inner < j:\n      measure Z data[0] -> c[inner]\n" ^ read "i") values 2;
  compare (base ^ write "i" ^
    "  for 0 <= outer < 2:\n    for 0 <= middle < 2:\n      for 0 <= inner < 2:\n        measure Z data[0] -> c[middle+inner]\n" ^ read "i")
    [["i",0;"j",2;"k",0];["i",2;"j",2;"k",0]] 512;
  let plain=base ^ write "i" ^ read "i" in
  check "unambiguous output unchanged" ((compile plain).file=(Rules1.compile code (parse plain)).file);
  let call="params i, j\ngadget writer(x):\n  measure Z data[0] -> c[x]\nprogram[q: 2, c: i+j+2]:\n" ^ write "i" ^ "  writer(j)\n" ^ read "i" in
  let result=compile call in
  check "retained-call exports selectable" (result.unresolved=[] && result.refusals=[]);
  compare call values 4;
  compare ("params i, j, k\ngadget writer(x,flag):\n  if flag = 0:\n    for 1 <= trip < 3:\n      measure Z data[0] -> c[x+trip-1]\n  else:\n    frame X data[0]\nprogram[q: 2, c: i+j+k+4]:\n" ^
    write "i" ^ "  writer(j,k)\n" ^ read "i") values 8;
  let entry : Rules1.cexport =
    {esrc=Var "trip";esrc_reg=Qppm_ast.C;emaybe_written=false;eopaque=false;
     ezero_guard=None;eproducer=None;eparameter_guard=Sub(Lit 1,Var "trip");
     eunsupported_escape=None;ebnd=Some("trip",Lit 0,Lit 4);eouter_binders=[];
     eband={lo=Var "trip";hi=Add(Var "trip",Lit 2)};edepth=1} in
  let renamed=Rules1.protect_export_binder ["input",Var "trip"] (Lit 0) entry in
  (match renamed.ebnd with Some(name,_,_) -> check "presence guard follows capture-safe binder"
      (name<>"trip" && renamed.eparameter_guard=Sub(Lit 1,Var name))
    | None -> failwith "lost producer binder");
  let nested={entry with esrc=Add(Var "outer",Var "trip");
      eouter_binders=["outer",Lit 0,Lit 2];ebnd=Some("trip",Var "outer",Lit 4)} in
  let renamed=Rules1.protect_export_binder ["a",Var "outer";"b",Var "trip"] (Lit 0) nested in
  (match renamed.eouter_binders,renamed.ebnd with
   | [(outer,_,_)],Some(inner,lo,_) -> check "nested export alpha conversion"
       (outer<>"outer" && inner<>"trip" && lo=Var outer &&
        renamed.esrc=Add(Var outer,Var inner) && renamed.eparameter_guard=Sub(Lit 1,Var inner))
   | _ -> failwith "lost nested producer scope");
  let incoming="params i, j\ngadget reader(x):\n  when c[x]:\n    frame X data[1]\nprogram[q: 2, c: i+j+2]:\n" ^ write "i" ^ write "j" ^ "  reader(i)\n" in
  let expanded,_=Qppm_inline.apply ["reader"] (parse incoming) in
  let result=Rules1.compile ~select_record_writers:true code expanded in
  List.iter(fun env ->for bits=0 to 3 do
    check "selected caller input" (source_trace expanded env bits=target_trace result.file env bits);incr trials
  done) values;
  refused "no fallback writer" (fun()->compile (base ^ write "j" ^ read "i"));
  refused "guarded newer writer" (fun()->compile (base ^ write "i" ^
    "  when c[i]:\n    measure Z data[0] -> c[j]\n" ^ read "i"));
  refused "loop-carried previous value" (fun()->compile (base ^ write "i" ^
    "  for 0 <= trip < 3:\n    measure Z data[0] -> c[j]\n    when c[i]:\n      frame X data[1]\n"));
  refused "overlapping loop export ordering" (fun()->compile (base ^ write "i" ^
    "  for 0 <= trip < j:\n    measure Z data[0] -> c[trip+1]\n    measure Z data[0] -> c[trip]\n" ^ read "i"));
  refused "non-frame body" (fun()->compile (base ^ write "i" ^ write "j" ^
    "  when c[i]:\n    measure Z data[0] -> c[k]\n"));
  refused "exporter unsupported" (fun()->Rules1.compile ~select_record_writers:true
    ~plans:(fun _ _ -> ()) code (parse plain));
  let many = String.concat "" (List.init 33(fun n->write ("j+"^string_of_int n))) in
  refused "bounded candidate expansion" (fun()->compile (base ^ write "i" ^ many ^ read "i"));
  refused "unbounded outer export" (fun()->compile (base ^ write "i" ^
    "  for 0 <= outer < k:\n    for 0 <= inner < j:\n      measure Z data[0] -> c[outer+inner]\n" ^ read "i"));
  refused "too many outer iterations" (fun()->compile (base ^ write "i" ^
    "  for 0 <= outer < 33:\n    for 0 <= inner < j:\n      measure Z data[0] -> c[outer+inner]\n" ^ read "i"));
  refused "nested body-position ordering" (fun()->compile (base ^ write "i" ^
    "  for 0 <= outer < 2:\n    for 0 <= inner < j:\n      measure Z data[0] -> c[outer+inner]\n      measure Z data[0] -> c[outer+inner+1]\n" ^ read "i"));
  refused "empty-leaf metadata expansion budget" (fun()->Rules1.expand_outer_record_exports
    {nested with eouter_binders=["a",Lit 0,Lit 32;"b",Lit 0,Lit 32;"c",Lit 0,Lit 0]});
  Printf.printf "record selection: %d exact source/target traces, default identity, retained calls and refusal controls passed\n" !trials
