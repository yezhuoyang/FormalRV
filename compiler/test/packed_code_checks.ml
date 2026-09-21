open Formalrv_compile

let () =
  let rng = Random.State.make [|2026;9;19|] in
  let row n =
    {Code.negative=Random.State.bool rng;
     sites=List.filter_map (fun q -> match Random.State.int rng 4 with
       | 0 -> None | 1 -> Some(q,Code.PX) | 2 -> Some(q,Code.PY)
       | _ -> Some(q,Code.PZ)) (List.init n Fun.id)} in
  (* Cross machine-word and byte boundaries; mixed Paulis and negative rows
     exercise both symplectic halves. Compare with both old implementations. *)
  List.iter (fun n -> for _=1 to (if n>200 then 3 else 100) do
    let a=row n and b=row n in
    let packed=Code.commutes_packed (Code.packed_halves n a) (Code.packed_halves n b) in
    assert (packed=Code.commutes_dense n a (Code.halves n b));
    assert (packed=Code.commutes a b)
  done) [1;7;8;9;31;63;64;65;127;128;129;5278];
  List.iter (fun code -> assert ((Code.check_wf code).Code.wf_ok))
    [Code.steane;Code.rotated_surface 3;Code.rotated_surface 27];
  let code=Code.steane in
  let invalid={code with Code.log_z=code.log_x} in
  assert (not (Code.check_wf invalid).Code.wf_ok);
  let open Gexpr in
  let open Sys_ast in
  List.iter (fun code ->
    let g=Rules2.extraction_gadget ~dreg:RData ~name:"round" ~m:Rules2.default_machine code in
    let ops=Rules2.spine_of g.gbody |> Array.of_list in
    let lookup=Option.get (Rules2.private_point_uses ops) in
    Array.iteri (fun i -> function
      | Op {kind=RequestAncilla count;sites=[site];_} ->
          let expected=Rules2.last_use_index ~first:i ~past_last:(Array.length ops)
            (fun j -> Rules2.band_use_test ~private_extraction_frame:true site count ops.(j)) in
          assert (lookup site count=Some expected)
      | _ -> ()) ops) [Code.steane;Code.rotated_surface 3;Code.rotated_surface 7];
  let point offset=site_at RAnc (Add(Var "base",Lit offset)) in
  let gate s=Op(mk (Gate1q "H") ~sites:[s] ~at:(Lit 0)) in
  assert (Rules2.private_point_uses [|gate(point 0);Call("unknown",[],Lit 0)|]=None);
  assert (Rules2.private_point_uses [|gate(point 0);gate(site_at RAnc (Var "other"))|]=None);
  assert (Rules2.private_point_uses [|gate{(point 0) with shi=Some(Lit 9)}|]=None);
  let many=Array.init 100000 (fun i -> gate(point i)) in
  let lookup=Option.get (Rules2.private_point_uses many) in
  for i=0 to 99999 do assert (lookup (point i) (Lit 1)=Some i) done;
  let table=Resource_schedule.ExtractionOps.create 50000 in
  for i=0 to 49999 do
    let op=mk (Gate2q "CNOT") ~at:(Lit 0)
      ~sites:[site_at RAnc (Lit i);site_at RData (Lit (i+100000))] in
    Resource_schedule.ExtractionOps.add table op i
  done;
  (* A short-prefix hash previously put every such physical gate in one bucket,
     making restoration quadratic. Equality still checks the complete opcode. *)
  assert ((Resource_schedule.ExtractionOps.stats table).Hashtbl.max_bucket_length<100);
  for i=0 to 49999 do
    let op=mk (Gate2q "CNOT") ~at:(Lit 0)
      ~sites:[site_at RAnc (Lit i);site_at RData (Lit (i+100000))] in
    assert (Resource_schedule.ExtractionOps.find table op=i)
  done;
  print_endline "Packed symplectic parity agrees with sparse and dense checks; invalid bases rejected."
