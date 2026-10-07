open Formalrv_compile
open Gexpr

let code = Code.steane
let target lo hi src : Qec_ast.qec_file =
  {params=["n"];witness=["n",2];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[];prog_q=Some(Lit 0);prog_c=Some(Lit 8);prog_anc=Some(Lit 0);
   body=Qec_ast.Stmt(Qec_ast.Decode(Lit 1,
     if src then Some(Qec_ast.CRec,{lo;hi}) else None));
   ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 0}}
let cases = ["reversed",Lit 3,Lit 2,true;
  "symbolic_reversed",Add(Var "n",Lit 1),Var "n",true;
  "missing",Lit 0,Lit 0,false]
let compile qec = Rules2.compile ~m:Rules2.default_machine code qec
let () =
  if Array.length Sys.argv=3 && Sys.argv.(1)="--before" then
    List.iter (fun (name,lo,hi,src) ->
      let qec=target lo hi src in
      let sys=compile qec in
      Artifact_io.write_file (Filename.concat Sys.argv.(2)(name^".qec")) (Qec_print.render qec);
      Artifact_io.write_file (Filename.concat Sys.argv.(2)(name^".sysprog")) (Sys_ast.render sys);
      Printf.printf "BEFORE %s accepted: %s\n%!" name (String.concat " " (Sys_ast.prog_lines 0 sys.body))) cases
  else begin
    List.iter (fun (name,lo,hi,src) ->
      match compile (target lo hi src) with
      | _ -> failwith ("service ports accepted " ^ name)
      | exception Rules2.Refuse2 _ -> ()) cases;
    ignore(compile(target (Lit 2) (Lit 2) true));
    List.iter (fun (lo,hi) ->
      List.iter (fun reg ->
        let context=Rules2.ctx2_of code in
        let before=context.t,context.pa_next,context.live in
        (match Rules2.lower_stmt context (Qec_ast.Alloc(reg,{lo;hi})) with
         | _ -> failwith "reversed allocation accepted"
         | exception Rules2.Refuse2 _ -> ());
        assert(before=(context.t,context.pa_next,context.live));
        (match Rules2.bind_allocation context reg {lo;hi} (Lit 19) with
         | _ -> failwith "reversed allocation binding accepted"
         | exception Rules2.Refuse2 _ -> ());
        assert(context.patch_bases=[] && context.allocation_extents=[]))
        [Qec_ast.ALogical;Qec_ast.APhys])
      [Lit 3,Lit 2;Add(Var "n",Lit 1),Var "n"];
    let open Sys_ast in
    let ports=Service_ports.record_range CSyn ~lo:(Var "base")
      ~hi:(Add(Var "base",Var "n")) |> Result.get_ok in
    let flags=Service_ports.records [{rreg=CRec;rbase=Lit 100;rlen=Lit 3}] in
    let ports=Service_ports.append ports flags in
    for n=0 to 20 do
      let env=["base",17;"n",n] in
      let keys=Resource_schedule.records env (Service_ports.record_items ports) in
      assert(List.length keys=idx_eval (fun v->List.assoc v env) (Service_ports.width ports));
      assert(List.length keys=n+3)
    done;
    assert(Result.is_ok(Service_ports.exact ~expected:(Add(Var "n",Lit 3)) ports));
    assert(Result.is_error(Service_ports.exact ~expected:(Var "n") ports));
    let outputs=Service_ports.qubit_block RAncPatch ~base:(Var "base") ~count:(Lit 21) in
    assert(Result.is_ok(Service_ports.exact ~expected:(Lit 21) outputs));
    assert(Result.is_error(Service_ports.exact ~expected:(Lit 7) outputs));
    print_endline "service ports: malformed decode/allocation refused; shared bit/qubit widths and flag composition checked"
  end
