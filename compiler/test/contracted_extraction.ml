open Formalrv_compile
open Gexpr
open Contracted_extraction

(* Illustrative implementation assumptions, NOT an established FT protocol. *)
let contract = {name="illustrative-steane-contract";code=Code.steane;minimum_rounds=2;
  ancillas_per_round=8;records_per_round=7;minimum_round_ns=100;
  services={gates=3;factories=1;decoders=2;classical=4;routing=5;ancilla=6}}
let machine = {Rules2.default_machine with gate1q_ns=5;gate2q_ns=7;measure_ns=80;
  reset_ns=20;route_latency_ns=13;decoder_latency_ns=40;magic_state_latency_ns=19;
  pauli_frame_ns=Some 5}
let source : Qec_ast.qec_file =
  let open Qec_ast in
  let r=Var "r" in
  let aw=Mul(r,Lit 8) and sw=Mul(r,Lit 7) in
  let syn={lo=Lit 0;hi=sw} in
  {params=["r"];witness=["r",2];codes=[Code.steane];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[FFam(Code.steane.name,Lit 1,"LogicData")];prog_q=Some(Lit 1);
   prog_c=Some(Lit 0);prog_anc=Some aw;
   ftotals={t_qubits=Lit 1;t_anc=aw;t_bits=sw};
   body=seq_all [Stmt(Extract(r,Some {
     eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;
     eanc=Some{lo=Lit 0;hi=aw};edst=syn;
     eparents=Some[{lfam="LogicData";patch=Lit 0;logical=Lit 0;
       lkind=Qppm_ast.Z;bound_depth=0; lsel = None}]; ephase = None; erange = None}));Stmt(Decode(r,Some(CSyn,syn)))]}
let refuses label thunk = match thunk () with
  | _ -> failwith ("accepted " ^ label)
  | exception Rules2.Refuse2 _ | exception Gexpr.Refused _ -> ()
let write path text =
  let c=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out c) (fun () -> output_string c text)
let () =
  let compile=compile ~m:machine in
  let output=compile contract source in
  ignore(compile contract (Qec_text_input.parse (Qec_print.render source)));
  List.iter (fun r -> ignore(compile contract {source with witness=["r",r]})) [2;3;7];
  List.iter (fun r -> refuses "too few rounds" (fun () ->
    compile contract {source with witness=["r",r]})) [0;1];
  refuses "missing witness" (fun () -> compile contract {source with witness=[]});
  refuses "duplicate witness" (fun () -> compile contract {source with witness=["r",2;"r",2]});
  refuses "missing decode" (fun () -> compile contract {source with body=Qec_ast.Skip});
  refuses "smaller workspace" (fun () -> compile contract {source with prog_anc=Some(Lit 1)});
  refuses "larger footprint" (fun () -> compile {contract with ancillas_per_round=9} source);
  refuses "missing flag record" (fun () -> compile {contract with records_per_round=8} source);
  refuses "understated latency" (fun () -> compile {contract with minimum_round_ns=129} source);
  refuses "different code" (fun () -> compile {contract with code=Code.five_qubit} source);
  refuses "negative service" (fun () -> compile
    {contract with services={contract.services with gates= -1}} source);
  refuses "overflow in existing idle hold" (fun () ->
    Rules2.idle_hold_idx {machine with gate2q_ns=max_int} (Lit 1));
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let base=Filename.concat Sys.argv.(2) "Direct" in
    write (base ^ ".qec") (Qec_print.render source);
    write (base ^ ".sysprog") (Sys_ast.render output);
    write (base ^ "Source.lean")
      ("import FormalRV.Compile.Extraction.ContractedExtraction\n" ^
       "namespace FormalRV.Examples.ContractedExtraction\n" ^
       "def source : FormalRV.QParamQEC.Syntax.File :=\n" ^
       Lean_export.serialize_target source ^ "\n" ^
       "def profile : FormalRV.Compile.ContractedExtraction.Contract :=\n" ^
       Printf.sprintf
       "  { name := %s, code := %s\n    minimumRounds := %d, ancillasPerRound := %d\n    recordsPerRound := %d, minimumRoundNs := %d\n    services := {%s} }\n"
         (Lean_export.render (Lean_export.string contract.name))
         (Lean_export.render (Lean_export.code_block contract.code)) contract.minimum_rounds
         contract.ancillas_per_round contract.records_per_round contract.minimum_round_ns
         (let s=contract.services in Printf.sprintf
           "gates := %d, factories := %d, decoders := %d, classicalBitsPerUs := %d, routingQubitsPerUs := %d, ancillaQubitsPerUs := %d"
           s.gates s.factories s.decoders s.classical s.routing s.ancilla) ^
       "end FormalRV.Examples.ContractedExtraction\n")
  end;
  print_endline "contracted extraction: parametric source, explicit overhead, negative controls passed"
