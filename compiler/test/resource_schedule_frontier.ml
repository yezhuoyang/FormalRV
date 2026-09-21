open Formalrv_compile
open Sys_ast
open Gexpr

(* Broad ready sets complement the existing 100000-instruction causal-chain test.
   The independent one-qubit jobs each reserve ceil(1000/400)=3 qubits/us.
   A 20-qubits/us machine therefore admits six together, not eight. *)
let () =
  let hold = function RequestAncilla _ -> 400 | ReleaseAncilla _ -> 0 | _ -> assert false in
  List.iter (fun count ->
    let body = List.init count (fun i ->
      let sites=[site_at RAncPatch (Lit i)] in
      [Op (mk (RequestAncilla(Lit 1)) ~at:(Lit(400*i)) ~sites);
       Op (mk (ReleaseAncilla(Lit 1)) ~at:(Lit(400*(i+1))) ~sites)])
      |> List.concat |> seq_all in
    let nodes=Resource_schedule.collect hold None [] [] [] 0 body in
    List.iter (fun mode ->
      let finish,peak,scheduled=Resource_schedule.search [|0;0;0;0;0;20;count|] 0 nodes mode in
      assert(finish=400*((count+5)/6));
      assert(peak=min count 6);
      let emitted=Resource_schedule.collect hold None [] [] [] 0 scheduled in
      assert(List.length emitted=2*count);
      assert(Resource_schedule.service_peaks emitted=[|0;0;0;0;0;3*(min count 6)|]))
      (if count>100 then [0] else [0;1;2])) [1;5;6;7;65;8192];
  print_endline "Wide scheduler frontier: 8192 independent preparation/return jobs; exact six-job bandwidth limit and all small priorities passed";
  let leaf=Op(mk (Gate1q "H") ~at:(Lit 40) ~sites:[site_at RData (Lit 0)]) in
  let left=List.init 100000 (fun _ -> leaf) |> seq_all in
  let printed=prog_lines 1 left in
  assert(List.length printed=100000);
  assert(List.for_all ((=) "  @40 ns  H  data[0]") printed);
  let nested=Seq(ForRange("i",Lit 0,Lit 2,Lit 40,
      Guard([{rreg=CSyn;rbase=Lit 0;rlen=Lit 1}],Skip)),
    Call("pulse",[Lit 3],Lit 80)) in
  assert(prog_lines 1 nested=["  for 0 <= i < 2 every 40 ns:";
    "    when syndrome[0]:";"      skip";"  @80 ns  call pulse(3)"]);
  print_endline "Linear SysProg rendering: 100000 instructions and exact nested loop/guard/call indentation passed"
