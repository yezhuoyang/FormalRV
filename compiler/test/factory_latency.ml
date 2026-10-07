open Formalrv_compile
open Gexpr

let check label ok = if not ok then failwith ("factory latency: " ^ label)
let code = Code.steane
let machine hold = {Rules2.default_machine with magic_state_latency_ns=hold}
let contract latency = Factory_decl.of_text (Printf.sprintf
  "spec factory:\n  resource { output_qubits: 7 total, workspace_qubits: 2 total, latency: %d ns, gates: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }"
  latency) |> Option.get
let source count : Qec_ast.qec_file =
  let open Qec_ast in
  let band = {lo=Lit 0;hi=count} in
  {params=["n"];witness=["n",2];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[FFam(code.name,Lit 0,"LogicData");FFam(code.name,count,"LogicalAncilla")];
   prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
   body=seq_all [Stmt(Alloc(ALogical,band));Stmt(Magic(MTState,count,Some band))];
   ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=count}}
let compile hold factory count = Rules2.compile ~m:(machine hold) ~factory code (source count)
let refuses label action = match action () with
  | _ -> failwith ("factory latency accepted " ^ label)
  | exception Rules2.Refuse2 _ -> ()
  | exception Machine_decl.Bad _ -> ()

let () =
  if Array.length Sys.argv=2 && Sys.argv.(1)="--before" then begin
    let output = compile 100 (contract 500) (Lit 1) in
    check "pre-fix contradictory hold reaches actual file"
      (List.exists (fun line -> String.starts_with ~prefix:"# holds" line &&
        List.mem "request_magic=100" (String.split_on_char ' ' line)) output.Sys_ast.mhdr);
    print_endline "BEFORE: actual Steane T delivery uses a 100 ns hold for a 500 ns factory contract"
  end else begin
    List.iter (fun count ->
      refuses "short hold" (fun () -> compile 100 (contract 500) count);
      ignore (compile 500 (contract 500) count);
      ignore (compile 600 (contract 500) count)) [Lit 1;Lit 2;Var "n"];
    let factory = contract 500 in
    refuses "missing latency" (fun () -> compile 500 (Factory_decl.of_fields []) (Lit 1));
    refuses "duplicate latency" (fun () -> compile 500
      (Factory_decl.of_fields (("latency",500)::Factory_decl.fields factory)) (Lit 1));
    refuses "zero latency" (fun () -> compile 500 (contract 0) (Lit 1));
    let context = Rules2.ctx2_of ~m:(machine 100) ~factory code in
    let band : Qec_ast.band = {lo=Lit 0;hi=Lit 1} in
    ignore (Rules2.lower_stmt context (Qec_ast.Alloc(ALogical,band)));
    let clock, cursor = context.t, context.pa_next in
    refuses "direct lowering" (fun () -> Rules2.lower_stmt context
      (Qec_ast.Magic(MTState,Lit 1,Some band)));
    check "refusal precedes workspace allocation and time advance"
      (context.t=clock && context.pa_next=cursor);
    print_endline "factory latency: actual native delivery rejects short, zero, missing and duplicate contracts"
  end
