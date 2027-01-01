(* Certificates: checked, content-addressed, stored compactly. *)

open Runtime_checks

let () =
  let v = [| 0; 1; 127; 128; -5; 1 lsl 40; max_int / 2 |] in
  check "a stored certificate decodes to its starts" (Runtime_store.decode (Runtime_store.encode v) = v);
  let build mode durations =
    let lp = Unit_forms.create mode in
    let u = unit lp [ ev ~writes:[| 1 |] "m" [| 0 |]; ev ~reads:[| 1 |] "guard" [| 1 |] ] durations in
    (lp, charge u)
  in
  let gen, plan = build `Generate [ 4; 1 ] in
  check "generated: 5" (path gen plan = 5);
  let file = Filename.temp_file "runtime_cases" ".cert" in
  Longest_path.save gen file;
  let chk, plan = build `Check [ 4; 1 ] in
  Longest_path.load chk file;
  check "a stored certificate is checked: 5" (path chk plan = 5 && chk.checked = 1);
  let stale, plan' = build `Check [ 6; 1 ] in
  Longest_path.load stale file;
  refuses "edited durations miss the certificate" (fun () -> path stale plan');
  (* A forged certificate that starts the guard before its record is written. *)
  let forged =
    Hashtbl.fold (fun k _ acc -> (k, Runtime_store.encode [| 0; 0 |]) :: acc) gen.certificates []
  in
  let bad, plan = build `Check [ 4; 1 ] in
  List.iter (fun (k, v) -> Hashtbl.replace bad.certificates k v) forged;
  refuses "a premature consumer is refused" (fun () -> path bad plan);
  Sys.remove file;
  (* Checked beside the generation: the same path, and every certificate the
     checker took is one the generator stored. *)
  let build () =
    let lp = Unit_forms.create `Generate in
    let u = unit lp [ ev ~writes:[| 1 |] "m" [| 0 |]; ev ~reads:[| 1 |] "guard" [| 1 |] ] [ 4; 1 ] in
    let v = unit lp [ ev "g" [| 0 |]; ev "h" [| 1 |] ] [ 3; 2 ] in
    let shared = Layer_walk.Plan_shared (7, seq [ charge u; charge v ]) in
    (lp, seq [ charge u; Layer_walk.Plan_repeat (Z.of_int 1000, charge v); shared; shared ])
  in
  let plain, plan = build () in
  let expected = path plain plan in
  let lp, plan = build () in
  lp.beside <- true;
  let t = path lp plan in
  check
    (Printf.sprintf "checked beside the generation: %d as generated alone (%d)" t expected)
    (t = expected
    &&
    match lp.beside_check with
    | Some (c, Ok (t', _)) ->
        t' = t && c.checked > 0
        && Hashtbl.fold (fun k v ok -> ok && Hashtbl.find_opt lp.certificates k = Some v) c.certificates true
    | _ -> false)

let () = finish "certificate"
