open Formalrv_compile
open Gexpr
open Qec_ast

let failures = ref []
let check name ok = if not ok then failures := name :: !failures
let band lo hi = {lo;hi}
let one lo = band (Lit lo) (Lit (lo+1))
let code=Code.rotated_surface 1
let source body : qec_file={params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
  prog_formals=[FFam(code.name,Lit 0,"LogicData");FFam(code.name,Lit 0,"LogicalAncilla")];
  prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 11);body;
  ftotals={t_bits=Lit 0;t_anc=Lit 11;t_qubits=Lit 0}}
let prep count=seq_all [Stmt(Alloc(APhys,one 0));Stmt(Alloc(APhys,one 10));
  Stmt(PrepPlus(band (Lit 0) (Lit count)))]
let rejected body = match Rules2.compile ~m:Rules2.default_machine code (source body) with
  | _ -> false | exception Rules2.Refuse2 _ -> true
let wrap_fixture text =
  let buffer=Buffer.create(String.length text) in
  Buffer.add_string buffer "  ";
  let column=ref 2 and depth=ref 0 and quoted=ref false and escaped=ref false in
  let newline extra =
    let indent=2 * !depth + 4 + extra in
    Buffer.add_char buffer '\n';Buffer.add_string buffer (String.make indent ' ');
    column:=indent in
  let add ch=Buffer.add_char buffer ch;incr column in
  String.iter (fun ch ->
    if not !quoted then (match ch with
      | '(' | '[' | '{' -> add ch;incr depth;newline 0
      | ')' | ']' | '}' -> decr depth;newline 0;add ch
      | ',' -> add ch;newline 0
      | ' ' when !column>=78 -> newline 2
      | _ -> add ch)
    else add ch;
    if !escaped then escaped:=false
    else if !quoted && ch='\\' then escaped:=true
    else if ch='"' then quoted:=not !quoted) text;
  Buffer.contents buffer


let export directory template bad =
  Artifact_io.write_file (Filename.concat directory "Source.lean")
    ("import FormalRV.QParamQEC.Syntax\n\nnamespace FormalRV.Examples.AllocationExtents\n" ^
     "-- Exact typed QEC inputs exported by the compiler regression.\n" ^
     "def source : FormalRV.QParamQEC.Syntax.File :=\n" ^
     wrap_fixture (Lean_export.serialize_target (source(prep 1))) ^
     "\ndef oversizedSource : FormalRV.QParamQEC.Syntax.File :=\n" ^
     wrap_fixture (Lean_export.serialize_target (source(prep 2))) ^
     "\nend FormalRV.Examples.AllocationExtents\n");
  let original=Machine_decl.required_of_text (Artifact_io.read_file template) in
  List.iter (fun (name,reset,gate,bw,runtime) ->
    let overrides=["qubits",2;"request_ancilla",reset;"gate1q",gate;
      "ancilla_bandwidth",bw;"max_parallel_gates",2] in
    let fields=List.map (fun (key,value) -> key,
      Option.value(List.assoc_opt key overrides) ~default:value) original in
    let m=Rules2.machine_of_kvs fields in
    let contracts=System_contracts.of_text(Printf.sprintf
      "spec program:\n  resource { qubits: 2 total, runtime: %d ns }\n"
      runtime) in
    let input=source(prep (if bad then 2 else 1)) in
    let output=Rules2.compile ~m ~mkvs:fields ~contracts code input in
    let write suffix text=let channel=open_out_bin(Filename.concat directory (name^suffix)) in
      Fun.protect ~finally:(fun()->close_out channel) (fun()->output_string channel text) in
    write ".qec" (Qec_print.render input);
    write ".sysprog" (Sys_ast.render output))
    (if bad then ["oversized_legacy",1000,100,2,2200] else
      ["parallel",1000,100,2,1100;"prepare_limited",1000,100,1,2000;
       "slow_gate",1000,700,2,1700])

let () =
  if Array.length Sys.argv=4 then export Sys.argv.(2) Sys.argv.(3)
    (Sys.argv.(1)="--export-old");
  check "oversized preparation cannot borrow a neighboring allocation" (rejected(prep 2));
  check "ordinary preparation remains accepted" (not(rejected(prep 1)));
  check "legacy region request cannot become an unnamed route"
    (rejected(Stmt(Request(RCells[Lit 0,Lit 1]))));
  check "legacy release cannot disappear" (rejected(Stmt Release));
  check "equal symbolic capacities are admitted"
    (Rules2.allocation_count_fits (Var "n") (Var "n"));
  check "unproved symbolic inequalities are refused"
    (not(Rules2.allocation_count_fits (Var "m") (Var "n")));
  let context=Rules2.ctx2_of code in
  Rules2.bind_physical context (band (Lit 0) (Lit 3)) (Lit 20);
  check "same-base literal prefix stays within its allocation"
    (Rules2.declared_anc_base context (one 0)=Lit 20);
  let refused_lookup ctx b=match Rules2.declared_anc_base ctx b with
    | _ -> false | exception Rules2.Refuse2 _ -> true in
  Rules2.bind_patch context (Rules2.pkey APhys (Lit 0)) (Lit 40);
  check "stale extent cannot authorize a rebound base" (refused_lookup context (one 0));
  let guarded=Rules2.ctx2_of code in
  ignore(Rules2.lower guarded (Guard([SelBits(CRec,one 0,0)],Stmt(Alloc(APhys,one 0)))));
  check "conditional allocation extent cannot escape" (refused_lookup guarded (one 0));
  let parent : lfactor={lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let descriptor : merged_blk={mty="canonical-product";mname="seam";
    manc=one 0;mcheck_anc=band (Lit 10) (Lit 12);mout=band (Lit 0) (Lit 2);
    mcommuting=true;mfan=None} in
  let merge desc =
    let c=Rules2.ctx2_of code in
    ignore(Rules2.lower c (seq_all[Stmt(Alloc(APhys,one 0));
      Stmt(Alloc(APhys,band (Lit 10) (Lit 12)));Stmt(Alloc(APhys,one 20))]));
    match Rules2.lower c (Stmt(MergeOp([parent],Some desc))) with
    | _ -> false | exception Rules2.Refuse2 _ -> true in
  check "canonical descriptor remains accepted" (not(merge descriptor));
  check "short surgery check band cannot use live neighbor"
    (merge {descriptor with mcheck_anc=one 10});
  check "long surgery check band cannot cross capability"
    (merge {descriptor with mcheck_anc=band (Lit 10) (Lit 13)});
  check "short surgery record band cannot silently gain writes"
    (merge {descriptor with mout=one 0});
  check "long surgery record band cannot silently lose writes"
    (merge {descriptor with mout=band (Lit 0) (Lit 3)});
  check "carrier must be the one declared qubit"
    (merge {descriptor with manc=band (Lit 0) (Lit 2)});
  if !failures<>[] then failwith(String.concat "\n" (List.rev !failures));
  print_endline "allocation extent controls passed"
