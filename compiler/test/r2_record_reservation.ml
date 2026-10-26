(* Authored QEC records and invented split readouts print in the same c register.
   Exercise the public lowering entry points and the actual R1 allocation scheme. *)
open Formalrv_compile
open Gexpr
open Sys_ast

let fail fmt = Printf.ksprintf failwith fmt
let checked = ref 0
let check name condition =
  if not condition then fail "R2 record reservation: %s" name;
  incr checked

let code : Code.block =
  { name="RecordProbe"; n=1; k=1; d=1; stabs=[]
  ; log_x=[Code.uniform Code.PX ([0])]
  ; log_z=[Code.uniform Code.PZ ([0])]; phases = []; tgates = [] }

let factor : Qec_ast.lfactor =
  { lfam="LogicData";patch=Lit 0;logical=Lit 0;lkind=Qppm_ast.Z;bound_depth=0; lsel = None }
let source_factor q : Qppm_ast.pfactor =
  {qubit=q;kind=Qppm_ast.Z;reg=Qppm_ast.Q; sel = None }
let band lo hi : Qec_ast.band = {lo=Lit lo;hi=Lit hi}
let qseq ps = List.fold_right (fun p rest -> Qec_ast.Seq(p,rest)) ps Qec_ast.Skip
let canonical ctx q = fst (Rules1.lower_measp ctx [source_factor q]
  {Qppm_ast.creg=Qppm_ast.C;cidx=Lit 0})

let rec qstatements = function
  | Qec_ast.Stmt s -> [s]
  | Qec_ast.Seq(a,b) -> qstatements a @ qstatements b
  | _ -> []

let eval env e = idx_eval (fun name -> List.assoc name env) e

(* Calls are checked separately through the maintained interprocedural SSA walk.
   These local controls inspect the actual generated loop instances. *)
let rec writes env = function
  | Case(sel,arms) -> (match List.assoc_opt (eval env sel) arms with
      | Some b -> writes env b | None -> [])
  | Skip | Call _ -> []
  | Op op -> List.concat_map (fun b -> List.init (eval env b.rlen)
      (fun i -> b.rreg,eval env b.rbase+i)) op.writes
  | Seq(a,b) -> writes env a @ writes env b
  | Guard(_,body) | GuardNot(_,body) -> writes env body
  | ForRange(v,lo,hi,_,body) ->
      let first=eval env lo and last=eval env hi in
      List.init (max 0 (last-first)) (fun i -> writes ((v,first+i)::env) body)
      |> List.concat

let scratch circuit = writes [] circuit |> List.filter_map (function
  | CScratch,i -> Some i | _ -> None)

let public_distinct name circuit =
  let indices = writes [] circuit |> List.filter_map (function
    | CRec,i | CScratch,i -> Some i | _ -> None) in
  check (name ^ ": nonvacuous split record") (scratch circuit <> []);
  check (name ^ ": authored/scratch c records are distinct")
    (List.length indices = List.length (List.sort_uniq compare indices))

let require_refusal name action =
  match action () with
  | _ -> fail "R2 record reservation: accepted %s" name
  | exception Rules2.Refuse2 message ->
      check (name ^ ": named refusal") (String.length message > 0)

let prepare_explicit_merge ctx =
  let program=canonical (Rules1.ctx_of_code code) (Lit 0) in
  let rec split prefix = function
    | Qec_ast.MergeOp(target,Some resources)::_ -> List.rev prefix,target,resources
    | s::rest -> split (Qec_ast.Stmt s::prefix) rest
    | [] -> fail "canonical fixture contains no explicit merge" in
  let prefix,target,resources=split [] (qstatements program) in
  let prep=Rules2.lower ctx (qseq prefix) in
  let merge=Rules2.merge_circuit ~resources ctx target in
  prep,merge

let check_symbolic_reservation_growth () =
  let ctx=Rules2.ctx2_of code in
  let floor=List.init 8 (fun j -> Pow(Lit 2,Add(Var "n",Lit j)))
    |> List.fold_left (fun a b -> Add(a,b)) (Lit 0) in
  ctx.mr_next <- Var "initial";
  Rules2.reserve_record_ends ctx [floor];
  let first=(Rules2.fresh_bits ctx (Lit 1)).rbase in
  let first_size=Rules2.time_expr_size ctx.mr_next in
  let rest=List.init 199 (fun _ ->
    Rules2.reserve_record_ends ctx [floor;floor];
    (Rules2.fresh_bits ctx (Lit 1)).rbase) in
  check "repeated symbolic reservation and allocation has constant cursor-tree size"
    (Rules2.time_expr_size ctx.mr_next <= first_size+2 && List.length ctx.record_reserved=1);
  let environments=List.concat_map (fun n -> List.map (fun initial ->
    ["n",n;"initial",initial]) [0;5;10000]) [0;1;4] in
  check "one conservative symbolic join dominates both incoming cursor and floor"
    (List.for_all (fun env -> eval env first >= max (eval env floor) (List.assoc "initial" env)) environments);
  check "200 symbolic allocations advance by exactly one without re-adding the floor"
    (List.for_all (fun env -> List.mapi (fun j b -> eval env b=eval env first+j+1) rest
      |> List.for_all Fun.id) environments);
  let previous=ctx.mr_next in
  Rules2.reserve_record_ends ctx [Var "later"];
  let next=(Rules2.fresh_bits ctx (Lit 1)).rbase in
  let next_size=Rules2.time_expr_size ctx.mr_next in
  for _=1 to 100 do
    Rules2.reserve_record_ends ctx [Var "later";floor];
    ignore (Rules2.fresh_bits ctx (Lit 1))
  done;
  check "a newly introduced symbolic floor is applied once and remains compact"
    (Rules2.time_expr_size ctx.mr_next <= next_size+2 && List.length ctx.record_reserved=2);
  check "a later reservation preserves the cursor and clears the new incoming bound"
    (List.for_all (fun env -> List.for_all (fun later ->
      let env=("later",later)::env in
      eval env next >= max (eval env previous) later &&
      eval env ctx.mr_next=eval env next+101) [0;17;100000]) environments);
  let powers=Rules2.ctx2_of code in
  Rules2.reserve_record_ends powers [Pow(Lit 2,Var "v");Pow(Lit 3,Var "v")];
  ignore (Rules2.fresh_bits powers (Lit 1));
  let upper=Gexpr.bound_over ~v:"v" ~lo:(Lit 0) ~hi:(Lit 8) powers.mr_next in
  check "symbolic exponential record floors retain the existing loop bound syntax"
    (match upper with Some bound -> not (Gexpr.mentions "v" bound) &&
       List.for_all (fun v -> eval ["v",v] powers.mr_next <= eval [] bound) (List.init 8 Fun.id)
     | None -> false)

let () =
  check_symbolic_reservation_growth ();
  let source=Rules1.ctx_of_code code in
  let first=canonical source (Lit 0) in
  let future_read=Qec_ast.Stmt(Qec_ast.CondFrame
    ([Qec_ast.SelBits(Qec_ast.CRec,band 2 3,0)],[factor])) in
  let lowered=Rules2.lower (Rules2.ctx2_of code) (qseq [first;future_read]) in
  public_distinct "future incoming record read" lowered;
  check "split does not overwrite future-read preexisting c[2]"
    (List.for_all (fun i -> i <> 2) (scratch lowered));

  let second=canonical source (Lit 0) in
  let lowered=Rules2.lower (Rules2.ctx2_of code) (qseq [first;second]) in
  public_distinct "later explicit measurement output" lowered;
  check "both splits emit their own records" (List.length (scratch lowered)=2);

  let ctx=Rules2.ctx2_of code in
  ignore (Rules2.lower_stmt ctx (Qec_ast.Decode(Lit 1,Some(Qec_ast.CRec,band 20 24))));
  let merge=Rules2.merge_circuit ctx [factor] in
  let cut=Rules2.lower_stmt ctx (Qec_ast.Split None) in
  check "direct lower_stmt decode reserves its incoming c band"
    (List.for_all (fun i -> i >= 24) (scratch (Seq(merge,cut))));

  let ctx=Rules2.ctx2_of code in
  let measured=Rules2.lower_stmt ctx (Qec_ast.MeasLogical(factor,band 50 51)) in
  let merge=Rules2.merge_circuit ctx [factor] in
  let cut=Rules2.lower_stmt ctx (Qec_ast.Split None) in
  public_distinct "direct lower_stmt logical measurement" (seq_all [measured;merge;cut]);
  check "direct logical measurement reserves its output"
    (List.for_all (fun i -> i >= 51) (scratch cut));

  (* Use a code with actual checks: a zero-check code cannot write a syndrome bit. *)
  let ctx=Rules2.ctx2_of Code.steane in
  let extraction : Qec_ast.extract_site =
    {eblk={fam="LogicData";blk=Lit 0;log=Lit 0};edst=band 80 86;
     eblocks=1;eanc=None;eparents=Some [factor]; ephase = None; erange = None} in
  ignore (Rules2.lower_stmt ctx (Qec_ast.Extract(Lit 1,Some extraction)));
  ignore (Rules2.merge_circuit ctx [factor]);
  let cut=Rules2.lower_stmt ctx (Qec_ast.Split None) in
  check "explicit extraction declaration reserves the shared record address space"
    (List.for_all (fun i -> i >= 86) (scratch cut));

  let ctx=Rules2.ctx2_of code in
  ignore (Rules2.lower_stmt ctx (Qec_ast.PpmRot
    {rneg=false;rcommuting=true;raxis=[factor];rexp=Lit 3;rmagic=Lit 1;
     ranc=band 0 1;rbits=band 1000 2000;rrounds=Lit 1}));
  ignore (Rules2.merge_circuit ctx [factor]);
  let cut=Rules2.lower_stmt ctx (Qec_ast.Split None) in
  check "private unplaced rotation records do not reserve shared-register storage"
    (scratch cut=[2]);

  let ctx=Rules2.ctx2_of code in
  let prep,merge=prepare_explicit_merge ctx in
  let cut=Rules2.lower_stmt ctx (Qec_ast.Split None) in
  public_distinct "direct explicit-resource merge" (seq_all [prep;merge;cut]);

  let guarded=Qec_ast.Guard([Qec_ast.SelBits(Qec_ast.CRec,band 2 3,0)],
    canonical (Rules1.ctx_of_code code) (Lit 0)) in
  let lowered=Rules2.lower (Rules2.ctx2_of code) guarded in
  check "incoming guard record is outside its body's scratch"
    (scratch lowered <> [] && List.for_all (fun i -> i <> 2) (scratch lowered));

  let source_loop=Qppm_ast.ForRange("i",Lit 0,Lit 2,
    Qppm_ast.MeasP([source_factor (Var "i")],
      {Qppm_ast.creg=Qppm_ast.C;cidx=Var "i"})) in
  let qec,_,_=Rules1.lower_in (Rules1.ctx_of_code code) [] [] 0 source_loop in
  let lowered=Rules2.lower (Rules2.ctx2_of code) qec in
  public_distinct "locally complete surgery loop" lowered;
  check "each loop trip has a split readout" (List.length (scratch lowered)=2);

  let inherited () =
    let ctx=Rules2.ctx2_of code in
    ignore (Rules2.merge_circuit ctx [factor]);ctx in
  require_refusal "loop rebases an inherited seam selector" (fun () ->
    Rules2.lower (inherited ()) (Qec_ast.ForRange("i",Lit 0,Lit 2,
      Qec_ast.Stmt(Qec_ast.CondFrame([Qec_ast.SelSeam],[factor])))));
  require_refusal "loop rebases an inherited open seam qubit" (fun () ->
    Rules2.lower (inherited ()) (Qec_ast.ForRange("i",Lit 0,Lit 1,
      Qec_ast.Stmt(Qec_ast.Split None))));

  let body=Qppm_ast.App(Qppm_ast.Meas(Var "wire",Lit 0),
    Qppm_ast.Cond({Qppm_ast.creg=Qppm_ast.C;cidx=Lit 0},
      Qppm_ast.FrameP[{Qppm_ast.qubit=Var "wire";kind=Qppm_ast.X;reg=Qppm_ast.Q; sel = None }])) in
  let gadget : Qppm_ast.gadget={gname="readWire";gparams=["wire"];gbody=body} in
  let source={Qppm_ast.empty_file with gadgets=[gadget]
    ;prog_qubits=Some(Lit 2);prog_bits=Some(Lit 1)
    ;prog_body=Some(Qppm_ast.App(Qppm_ast.Meas(Lit 0,Lit 0),
      Qppm_ast.ForRange("i",Lit 0,Lit 2,
        Qppm_ast.Call("readWire",[Var "i"],Qppm_ast.MapId))))} in
  let qec=(Rules1.compile code source).Rules1.file in
  let lowered=Rules2.compile ~m:Rules2.default_machine code qec in
  let report=Ssa_check.check_bits lowered [] in
  check ("calls/loops preserve printed-register SSA: " ^ String.concat "; " report.b_notes)
    (report.b_ok && report.b_writes>0 && report.b_reads>0);
  let single={Qppm_ast.empty_file with prog_qubits=Some(Lit 1);
    prog_bits=Some(Lit 0);prog_body=Some(Qppm_ast.Meas(Lit 0,Lit 0))} in
  let input=(Rules1.compile code single).file in
  let reader : Qec_ast.gadget={grequires=[]; gmagic_in = [];gname="futureRead";
    gformals=[Qec_ast.FFam(code.name,Lit 1,"LogicData")];
    gtotals={t_qubits=Lit 1;t_bits=Lit 3;t_anc=Lit 0};
    gbody=future_read} in
  let input={input with Qec_ast.gadgets=[reader];prog_c=Some(Lit 3);
    body=Qec_ast.Seq(input.body,Qec_ast.Call("futureRead",[Var "LogicData"]))} in
  let output=Rules2.compile ~m:Rules2.default_machine code input in
  check "a future retained call's incoming record is protected from earlier split scratch"
    (scratch output.body <> [] && List.for_all (fun i -> i <> 2) (scratch output.body));
  let formals=[Qec_ast.FIdx "limit";Qec_ast.FFam(code.name,Lit 1,"LogicData");
    Qec_ast.FIdx Qec_ast.rec_base_formal] in
  let parametric={Qec_ast.grequires=[]; gmagic_in = [];gname="parameterRead";gformals=formals;
    gtotals={reader.gtotals with t_bits=Add(Var "limit",Lit 1)};
    gbody=Qec_ast.Stmt(Qec_ast.CondFrame
      ([Qec_ast.SelBits(Qec_ast.CRec,{lo=Var "limit";hi=Add(Var "limit",Lit 1)},0)],
       [factor]))} in
  let protected body threshold =
    let file={input with Qec_ast.gadgets=[parametric];
      body=Qec_ast.Seq((Rules1.compile code single).file.body,body)} in
    let result=Rules2.compile ~m:Rules2.default_machine code file in
    check "instantiated/loop-closed incoming call records precede all split scratch"
      (scratch result.body <> [] && List.for_all (fun i -> i >= threshold) (scratch result.body)) in
  protected (Qec_ast.Call("parameterRead",[Lit 2;Var "LogicData";Lit 100])) 103;
  protected (Qec_ast.ForRange("j",Lit 0,Lit 3,
    Qec_ast.Call("parameterRead",[Add(Var "j",Lit 2);Var "LogicData";Lit 100]))) 105;
  (match Array.to_list Sys.argv with
   | [_] -> ()
   | [_;"--export";dir] ->
       Artifact_io.write_file (Filename.concat dir "Incoming.qec") (Qec_print.render input);
       Artifact_io.write_file (Filename.concat dir "Incoming.sysprog") (Sys_ast.render output);
       Artifact_io.write_file (Filename.concat dir "Generated.lean")
         ("import FormalRV.Compile.NativePlan.QecCallRecords\nimport FormalRV.Compile.Artifact.ArtifactText\n\n" ^
          "namespace FormalRV.Examples.CallRecords\n\n" ^
          "def target : FormalRV.QParamQEC.Syntax.File :=\n  " ^
          Lean_export.serialize_target input ^
          "\n\ndef scratchIndices : List Nat := " ^
          "[" ^ String.concat ", " (List.map string_of_int (scratch output.body)) ^ "]\n\n" ^
          "end FormalRV.Examples.CallRecords\n")
   | _ -> invalid_arg "r2_record_reservation [--export DIRECTORY]");
  Printf.printf "R2 record reservation: %d focused checks passed\n" !checked
