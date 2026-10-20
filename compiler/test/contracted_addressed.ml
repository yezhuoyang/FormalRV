open Formalrv_compile
open Gexpr
open Sys_ast

let profile : Extraction_contract.contract =
  {name="illustrative-steane-contract";code=Code.steane;minimum_rounds=2;
   ancillas_per_round=8;records_per_round=7;minimum_round_ns=100;
   services={gates=3;factories=1;decoders=2;classical=4;routing=5;ancilla=6}}
let machine = {Rules2.default_machine with gate1q_ns=5;gate2q_ns=7;measure_ns=80;
  reset_ns=20;route_latency_ns=13;decoder_latency_ns=40;magic_state_latency_ns=19;
  pauli_frame_ns=Some 5}
let source_text = "code steane d=3\nprogram[q: 3, c: 1]:\n  measure Z data[0] -> c[0]\n"
let source = Qppm_parse.parse_file source_text
let check name b = if not b then failwith ("contracted addressed: " ^ name)
let refuses name f = match f () with
  | _ -> failwith ("accepted " ^ name)
  | exception Rules2.Refuse2 _ -> ()
let rec nodes = function
  | Case(_,arms) -> List.concat_map (fun (_,b) -> nodes b) arms
  | Op op -> [op]
  | Skip | Call _ -> []
  | Seq(a,b) -> nodes a @ nodes b
  | Guard(_,b) | GuardNot(_,b) | ForRange(_,_,_,_,b) -> nodes b
let write path text =
  let out=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out text)
let () =
  let target=(Rules1.compile Code.steane source).file in
  let output=Rules2.compile ~m:machine ~extraction_contract:profile Code.steane target in
  let jobs=List.filter (fun op -> match op.kind with IdleExtract _ -> true | _ -> false)
    (nodes output.body) in
  check "addressed and idle extraction nodes" (List.length jobs=2);
  let addressed=List.find (fun op -> List.length op.writes=2) jobs in
  check "ordinary syndrome addresses preserved" (match addressed.writes with
    | a::b::[] -> a.rreg=CSyn && fold a.rbase=Lit 0 && fold a.rlen=Lit 18 &&
        fold b.rlen=Lit 3
    | _ -> false);
  check "joint decoding" (List.exists (fun op -> match op.kind with
    | DecodeSyndrome _ -> List.map (fun b -> b.rreg,fold b.rbase,fold b.rlen) op.reads =
        List.map (fun b -> b.rreg,fold b.rbase,fold b.rlen) addressed.writes
    | _ -> false) (nodes output.body));
  let limited=Rules2.compile ~m:machine ~extraction_contract:profile
    ~mkvs:["classical_data_bandwidth",500] Code.steane target in
  check "flags force a charged 42ns input phase (18 bare bits would fit)"
    (List.exists (fun op -> match op.kind with
      | DecodeSyndromeInput(_,n) -> fold n=Lit 42 && List.length op.reads=2
      | _ -> false) (nodes limited.body));
  check "idle decoder pays the same transfer cost"
    (List.exists (fun op -> match op.kind with
      | DecodeSyndromeInput(_,n) -> fold n=Lit 42 && List.length op.reads=1
      | _ -> false) (nodes limited.body));
  let band:Qec_ast.band={lo=Lit 0;hi=Lit 18} in
  let site:Qec_ast.extract_site={eblk={fam="LogicData";blk=Lit 0;log=Lit 0};
    edst=band;eblocks=1;eanc=Some band;eparents=None; ephase = None; erange = None} in
  let extract=Qec_ast.Stmt(Qec_ast.Extract(Lit 3,Some site)) in
  let decode=Qec_ast.Stmt(Qec_ast.Decode(Lit 3,Some(Qec_ast.CSyn,band))) in
  let lower body = Rules2.lower
    (Rules2.ctx2_of ~m:machine ~extraction_contract:profile Code.steane) body in
  ignore(lower (Qec_ast.Seq(extract,decode)));
  let factor patch : Qec_ast.lfactor = {lfam="LogicData";patch=Lit patch;
    logical=Lit 0;lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let parents factors width =
    let band:Qec_ast.band={lo=Lit 0;hi=Lit width} in
    lower (Qec_ast.Seq(Qec_ast.Stmt(Qec_ast.Extract(Lit 3,
      Some {site with eparents=Some factors;edst=band;eanc=Some band})),
      Qec_ast.Stmt(Qec_ast.Decode(Lit 3,Some(Qec_ast.CSyn,band))))) in
  let jobs body=List.filter (fun op -> match op.kind with IdleExtract _ -> true | _ -> false)
    (nodes body) in
  check "repeated parent is extracted once" (List.length (jobs (parents [factor 0;factor 0] 18))=1);
  check "distinct parents are both extracted" (List.length (jobs (parents [factor 0;factor 1] 36))=2);
  refuses "missing decoder" (fun () -> lower extract);
  refuses "wrong decoder rounds" (fun () -> lower (Qec_ast.Seq(extract,
    Qec_ast.Stmt(Qec_ast.Decode(Lit 2,Some(Qec_ast.CSyn,band))))));
  refuses "decoder outside guard" (fun () -> lower (Qec_ast.Seq(
    Qec_ast.Guard([],extract),decode)));
  ignore(lower (Qec_ast.Guard([],Qec_ast.Seq(extract,decode))));
  ignore(lower (Qec_ast.ForRange("i",Lit 0,Lit 2,Qec_ast.Seq(extract,decode))));
  refuses "decoder outside loop" (fun () -> lower (Qec_ast.Seq(
    Qec_ast.ForRange("i",Lit 0,Lit 2,extract),decode)));
  refuses "conflicting implementation contracts" (fun () -> Rules2.compile ~m:machine
    ~extraction_contract:profile ~maintenance_contract:{profile with ancillas_per_round=9}
    Code.steane target);
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let base=Filename.concat Sys.argv.(2) "Addressed" in
    let qec_text=Qec_print.render target ^ "\n" ^
      Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n" in
    write (base ^ ".qppm") source_text;
    write (base ^ ".qec") qec_text;
    write (base ^ ".sysprog") (Sys_ast.render output);
    write (base ^ "Limited.sysprog") (Sys_ast.render limited);
    write (base ^ "Source.lean") (Lean_export.artifact_with_text ~source_text
      ~namespace:"FormalRV.Examples.ContractedExtraction.AddressedSource"
      ~source ~target ~qec_text ())
  end;
  print_endline "addressed extraction: source addresses, flags, coupled decode, transfer and scope checks passed"
