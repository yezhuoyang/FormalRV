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
let check name b = if not b then failwith ("contracted maintenance: " ^ name)
let refuses name f = match f () with
  | _ -> failwith ("accepted " ^ name)
  | exception Rules2.Refuse2 _ -> ()
let rec abstract_nodes = function
  | Case(_,arms) -> List.fold_left (fun n (_,b) -> n+abstract_nodes b) 0 arms
  | Op {kind=IdleExtract _;_} -> 1
  | Op _ | Skip | Call _ -> 0
  | Seq(a,b) -> abstract_nodes a+abstract_nodes b
  | Guard(_,b) | GuardNot(_,b) | ForRange(_,_,_,_,b) -> abstract_nodes b
let write path text =
  let out=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out text)
let () =
  let target=(Rules1.compile Code.steane source).file in
  let output=Rules2.compile ~m:machine ~maintenance_contract:profile Code.steane target in
  check "production lowering uses abstract maintenance" (abstract_nodes output.body=1);
  let ordinary=Rules2.compile ~m:machine Code.steane target in
  check "ordinary lowering stays concrete" (abstract_nodes ordinary.body=0);
  (* A loop over two distinct idle blocks needs separate strides for quantum and record storage. *)
  let context=Rules2.ctx2_of ~m:machine ~maintenance_contract:profile Code.steane in
  context.data_patches <- Lit 3;
  ignore(Rules2.idle_addressed context (Lit 3) [RData,Lit 0]);
  check "reserved ancilla cursor uses 8 per round" (context.pa_next=Lit 72);
  check "reserved record cursor uses 7 per round" (context.mr_next=Lit 63);
  (* Encoded families and individual encoded ports must use the same selected implementation. *)
  let context=Rules2.ctx2_of ~m:machine ~maintenance_contract:profile Code.steane in
  context.pa_next <- Lit 21;
  context.maintained_ranges <- [Lit 0,Lit 3,[]];
  let body=Rules2.idle_addressed context (Lit 3) [] in
  check "encoded range uses the contract" (abstract_nodes body=1);
  check "encoded range reserves quantum stride" (context.pa_next=Lit 93);
  check "encoded range reserves record stride" (context.mr_next=Lit 63);
  let context=Rules2.ctx2_of ~m:machine ~maintenance_contract:profile Code.steane in
  context.pa_next <- Lit 7;
  context.maintained_blocks <- [Lit 0,Lit 1];
  check "encoded block uses the contract"
    (abstract_nodes (Rules2.idle_addressed context (Lit 3) [])=1);
  refuses "short round count" (fun () -> Rules2.maintain_block context RData (Lit 0) (Lit 1));
  refuses "unproved symbolic round count" (fun () ->
    Rules2.maintain_block context RData (Lit 0) (Var "r"));
  refuses "wrong code" (fun () -> Rules2.compile ~m:machine
    ~maintenance_contract:{profile with code=Code.five_qubit} Code.steane target);
  refuses "too short window" (fun () -> Rules2.compile ~m:machine
    ~maintenance_contract:{profile with minimum_round_ns=129} Code.steane target);
  (match Rules2.hold_of {machine with gate2q_ns=max_int} (IdleExtract(Lit 1,Lit 3)) with
   | _ -> failwith "overflowing nominal hold accepted"
   | exception Gexpr.Refused _ -> ());
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let base=Filename.concat Sys.argv.(2) "Maintenance" in
    let qec_text=Qec_print.render target ^ "\n" ^
      Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n" in
    write (base ^ ".qppm") source_text;
    write (base ^ ".qec") qec_text;
    write (base ^ ".sysprog") (Sys_ast.render output);
    write (base ^ "Source.lean") (Lean_export.artifact_with_text ~source_text
      ~namespace:"FormalRV.Examples.ContractedExtraction.MaintenanceSource"
      ~source ~target ~qec_text ())
  end;
  print_endline "production maintenance: distinct quantum/record strides, data/encoded blocks and refusals passed"
