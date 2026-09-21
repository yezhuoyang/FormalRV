open Formalrv_compile
open Gexpr
open Sys_ast

let zero = {t_data=Lit 0;t_anc=Lit 0;t_c=Lit 4;t_syn=Lit 0}
let file body = {mhdr=[];mblock=[];sblock=[];params=[];witness=[];
  gadgets=[];body;ftotals=zero}
let write i = Op (mk (Measure BZ)
  ~writes:[{rreg=CRec;rbase=Lit i;rlen=Lit 1}])
let overflow = Pow (Lit 2, Lit Sys.int_size)
let hidden = file (Seq (write 0, ForRange ("i",Lit 0,overflow,Lit 1,write 0)))
let recursive = {gname="again";gformals=[];gspan=Lit 0;gtotals=zero;
  gbody=Call("again",[],Lit 0)}
let recurse = {(file (Seq(write 0,Call("again",[],Lit 0)))) with gadgets=[recursive]}
let unknown = file (Seq(write 0,Call("missing",[],Lit 0)))
let wrong_arity = {(file (Seq(write 0,Call("again",[Lit 0],Lit 0))))
  with gadgets=[{recursive with gbody=Skip}]}
let globals =
  let leaf = {recursive with gname="leaf";
    gbody=ForRange("i",Lit 0,Var "n",Lit 1,write 0)} in
  let caller = {recursive with gname="caller";gformals=["n"];
    gbody=Call("leaf",[],Lit 0)} in
  {(file (Seq(write 3,Call("caller",[Lit 0],Lit 0))))
    with params=["n"];witness=["n",2];gadgets=[leaf;caller]}
let abort name action =
  match action () with
  | _ -> failwith ("silently accepted " ^ name)
  | exception Failure _ -> ()
let report name f =
  let r = Ssa_check.check_bits f [] in
  Printf.printf "%s: %s\n" name (Ssa_check.bit_report_pretty r);
  r
let () =
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "--reproduce" then begin
    ignore(report "overflow-hidden duplicate" hidden);
    ignore(report "unvisited recursive call" recurse)
  end else begin
    List.iter (fun (name,f) ->
      let r=report name f in
      assert (not r.Ssa_check.b_ok);
      assert (List.exists Ssa_check.is_abort_note r.Ssa_check.b_notes))
      ["overflow-hidden duplicate",hidden;"unvisited recursive call",recurse;
       "unknown callee",unknown;"wrong arity",wrong_arity];
    List.iter (fun f ->
      assert (not (Ssa_check.check_ancillas f []).a_ok);
      assert (not (Ssa_check.check_requests f []).r_ok);
      assert (not (Ssa_check.check_declared f []).d_ok)) [recurse;unknown;wrong_arity];
    assert (not (Ssa_check.check_bits globals ["n",2]).b_ok);
    List.iter (fun expr -> abort "optimized arithmetic" (fun () -> Ssa_check.ev [] expr))
      [Add(Lit max_int,Lit 1); Mul(Lit max_int,Lit 2); overflow;
       Add(Mul(Var "n",Lit max_int),Var "n"); Lit (-1)];
    abort "dynamic power" (fun () -> Ssa_check.ev ["n",Sys.int_size] (Pow(Lit 2,Var "n")));
    abort "dynamic multiplication" (fun () -> Ssa_check.ev ["n",max_int] (Mul(Var "n",Lit 2)));
    abort "negative witness" (fun () -> Ssa_check.ev ["n",-1] (Var "n"));
    assert (Ssa_check.ev [] (Pow(Lit 1,Lit max_int)) = 1);
    assert (Ssa_check.ev [] (Add(Lit (max_int-1),Lit 1)) = max_int);
    let missing = Op (mk (RequestAncilla (Var "missing")) ~sites:[site_at RAnc (Lit 0)]) in
    assert (not (Ssa_check.check_ancillas (file missing) []).a_ok);
    assert (not (Ssa_check.check_requests (file missing) []).r_ok);
    (* Safe-domain agreement with the existing canonical index evaluator. *)
    for n = 0 to 9 do
      List.iter (fun expr ->
        assert (Ssa_check.ev ["n",n] expr = idx_eval (fun _ -> n) expr))
        [Add(Mul(Var "n",Lit 3),Var "n");
         Sub(Add(Var "n",Lit 5),Add(Var "n",Lit 2));
         Div(Add(Var "n",Lit 8),Lit 3); Mod(Var "n",Lit 3); Pow(Var "n",Lit 2)]
    done;
    assert ((Ssa_check.check_bits (file (Seq(write 0,write 1))) []).Ssa_check.b_ok);
    assert (not (Ssa_check.check_bits (file (Seq(write 0,write 0))) []).Ssa_check.b_ok);
    print_endline "SSA integrity controls passed"
  end
