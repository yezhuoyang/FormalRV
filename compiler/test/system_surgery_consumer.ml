(* Actual source measurement and conditional consumer, compiled through R1/R2.
   The inspection walk only instantiates emitted calls and loops; it does not
   generate a replacement circuit or simulate its quantum semantics. *)
open Formalrv_compile
open Gexpr
open Sys_ast

let check name ok = if not ok then failwith ("system surgery consumer: " ^ name)
let code = Code.steane
let machine = { Rules2.default_machine with reset_ns=3; gate1q_ns=5;
  gate2q_ns=7; measure_ns=11; route_latency_ns=13; decoder_latency_ns=17;
  magic_state_latency_ns=19; pauli_frame_ns=Some 23 }
let measured = Qppm_ast.MeasP
  ([{qubit=Lit 0;kind=Qppm_ast.Y;reg=Qppm_ast.Q; sel = None }],{cidx=Lit 0;creg=Qppm_ast.C})
let source = { Qppm_ast.empty_file with prog_qubits=Some (Lit 1);
  prog_bits=Some (Lit 1);code_decl=Some ("steane",3);
  prog_body=Some (Qppm_ast.App (measured,
    Qppm_ast.Cond ({cidx=Lit 0;creg=Qppm_ast.C},
      Qppm_ast.FrameP [{qubit=Lit 0;kind=Qppm_ast.X;reg=Qppm_ast.Q; sel = None }]))) }
let compile source =
  let target=(Rules1.compile code source).Rules1.file in
  target,Rules2.compile ~m:machine code target

let value env e = idx_eval (fun v -> List.assoc v env) e
let materialized (sys : sys_file) =
  let rec walk env shift = function
    | Case(sel,arms) -> (match List.assoc_opt (value env sel) arms with
        | Some b -> walk env shift b | None -> [])
    | Skip -> []
    | Op o ->
        let idx e=Lit (value env e) in
        let site s={s with sidx=idx s.sidx;shi=Option.map idx s.shi} in
        let band b={b with rbase=idx b.rbase;rlen=idx b.rlen} in
        let kind=match o.kind with
          | RequestAncilla n -> RequestAncilla (idx n)
          | ReleaseAncilla n -> ReleaseAncilla (idx n)
          | DecodeSyndrome n -> DecodeSyndrome (idx n)
          | k -> k in
        [{kind;at=Lit (shift+value env o.at);sites=List.map site o.sites;
          work=List.map site o.work;consumes=List.map site o.consumes;
          reads=List.map band o.reads;writes=List.map band o.writes;
          stream=Option.map (map_stream idx) o.stream}]
    | Seq(a,b) -> walk env shift a @ walk env shift b
    | Guard _ | GuardNot _ -> failwith "consumer fixture unexpectedly contains a runtime guard"
    | ForRange(v,lo,hi,period,b) ->
        let lo=value env lo and hi=value env hi and period=value env period in
        List.init (max 0 (hi-lo)) (fun j -> walk ((v,lo+j)::env) (shift+j*period) b)
        |> List.concat
    | Call(name,args,at) ->
        let g=List.find (fun g -> g.gname=name) sys.gadgets in
        let at=value env at and args=List.map (value env) args in
        walk (List.combine g.gformals args) (shift+at) (Sys_ast.gadget_body_for_export g)
  in walk [] 0 sys.body

let rec statements = function
  | Qec_ast.Stmt s -> [s]
  | Qec_ast.Seq(a,b) -> statements a @ statements b
  | _ -> []
let record_keys bands = List.concat_map (fun b ->
  List.init (value [] b.rlen) (fun i -> creg_pretty b.rreg,value [] b.rbase+i)) bands
let at o=value [] o.at
let finish o=at o+Rules2.hold_of machine o.kind
let expected_support=Code.logical_support code Code.PX 0
let consumer_valid pair all_records ops =
  match List.filter (fun o -> o.kind=PauliFrameUpdate) ops with
  | [frame] ->
      List.length frame.reads=1 && record_keys frame.reads=pair &&
      frame.writes=[] && frame.work=[] && frame.consumes=[] &&
      List.map (fun s -> reg_pretty s.sreg,value [] s.sidx,s.shi,s.spauli) frame.sites=
        List.map (fun q -> "data",q,None,Some PaX) expected_support &&
      List.exists (fun o -> o.kind=DecodeSyndrome (Lit code.d) &&
        record_keys o.reads=all_records && finish o<=at frame) ops
  | _ -> false

let verify target sys =
  check "same authoritative code is exported and lowered" (target.Qec_ast.codes=[code]);
  let source_statements=statements target.body in
  let merged=List.find_map (function Qec_ast.MergeOp(_,Some m) -> Some m | _ -> None)
    source_statements |> Option.get in
  let first=value [] merged.mout.lo and last=value [] merged.mout.hi in
  let pair=["c",last-2;"c",last-1] in
  let all_records=List.init (last-first) (fun i -> "c",first+i) in
  check "R1 maps source c0 to the final pair of this merge"
    (match List.rev source_statements with
     | Qec_ast.CondFrame([Qec_ast.SelBits(Qec_ast.CRec,b,0)],[f])::_ ->
         value [] b.lo=last-2 && value [] b.hi=last && f.lfam="LogicData" &&
         f.patch=Lit 0 && f.logical=Lit 0 && f.lkind=Qppm_ast.X
     | _ -> false);
  let ops=materialized sys in
  check "one actual conditional consumer is present" (List.length ops=198);
  check "consumer reads the declared result and waits for its decoder"
    (consumer_valid pair all_records ops);
  let frame=List.find (fun o -> o.kind=PauliFrameUpdate) ops in
  let decoder=List.find (fun o -> o.kind=DecodeSyndrome (Lit code.d) &&
    record_keys o.reads=all_records) ops in
  check "consumer timing uses the authored frame duration"
    (at frame=1385 && finish frame=1408 && finish decoder=1374);
  check "frame introduces no additional declared storage"
    (sys.ftotals={t_data=Lit 7;t_anc=Lit 25;t_c=Lit 19;t_syn=Lit 19});
  let end_time=List.fold_left (fun t o -> max t (finish o)) 0 ops in
  check "the full scheduled program finishes with the consumer" (end_time=1408);
  let _,baseline=compile {source with prog_body=Some measured} in
  let baseline=materialized baseline in
  let rec common n a b=match a,b with x::xs,y::ys when x=y -> common (n+1) xs ys | _ -> n in
  check "all quantum measurement operations precede the changed release/consumer tail"
    (List.length baseline=197 && common 0 baseline ops=195);
  let change f=List.map (fun o -> if o.kind=PauliFrameUpdate then f o else o) ops in
  let bad_reads base len=change (fun o -> {o with reads=[{rreg=CRec;rbase=Lit base;rlen=Lit len}]}) in
  let mutants=
    [ "raw source-slot number",bad_reads 0 1
    ; "split scratch result",bad_reads 18 1
    ; "conjunction instead of pair parity",change (fun o -> {o with reads=
        List.map (fun (_,i) -> {rreg=CRec;rbase=Lit i;rlen=Lit 1}) pair})
    ; "unconditional frame",change (fun o -> {o with reads=[]})
    ; "wrong Pauli axis",change (fun o -> {o with sites=List.map (fun s -> {s with spauli=Some PaZ}) o.sites})
    ; "missing logical support",change (fun o -> {o with sites=List.tl o.sites})
    ; "missing outcome decoder",List.filter (fun o -> o<>decoder) ops
    ; "consumer before decoder completion",change (fun o -> {o with at=Lit (finish decoder-1)}) ] in
  List.iter (fun (name,ops) -> check ("reject " ^ name) (not (consumer_valid pair all_records ops))) mutants;
  let bits=Ssa_check.check_bits sys [] in
  check ("classical SSA: " ^ String.concat "; " bits.b_notes) bits.b_ok;
  let anc=Ssa_check.check_ancillas sys [] in
  check ("physical allocation SSA: " ^ String.concat "; " anc.a_notes) anc.a_ok;
  let schedule=Ssa_check.check_schedule sys in
  check ("retained-call schedule: " ^ String.concat "; " schedule.s_notes) schedule.s_ok

let write path content =
  let out=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out content)
let export target sys sys_path lean_path =
  write sys_path ("# Actual Rules1.compile then Rules2.compile: Steane Y measurement and conditional X frame.\n" ^
    Sys_ast.render sys);
  let namespace="FormalRV.Examples.CompilerExport.SurgeryConsumerSource" in
  let artifact=Lean_export.artifact ~namespace ~source ~target ~qec_text:(Qec_print.render target) in
  let closing="\nend " ^ namespace ^ "\n" in
  check "production exporter namespace ending" (String.ends_with ~suffix:closing artifact);
  let prefix=String.sub artifact 0 (String.length artifact-String.length closing) in
  write lean_path (prefix ^ "\ndef sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=\n  " ^
    Lean_export.render (Lean_export.code_block code) ^ "\n" ^ closing)

let () =
  let target,sys=compile source in
  verify target sys;
  print_endline "system surgery consumer: 198 actual operations, final-pair selector, logical X support, decoder completion, and 8 rejected mutations";
  if Array.length Sys.argv=4 && Sys.argv.(1)="--write-fixture" then
    export target sys Sys.argv.(2) Sys.argv.(3)
