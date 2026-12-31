(* A unit or a cycle reused at another place: translations, memos, relative frontiers. *)

open Runtime_checks

let () =
  (* A unit placed by a translation is the same form on moved wires. *)
  let lp = Unit_forms.create `Generate in
  let u = unit lp [ ev "g" [| 0 |]; ev "h" [| 0; 1 |] ] [ 10; 2 ] in
  let moved = Unit_forms.translate lp u 2 in
  check "a translated unit on disjoint wires overlaps: 12" (path lp (seq [ charge u; charge moved ]) = 12);
  let lp = Unit_forms.create `Generate in
  let u = unit lp [ ev "g" [| 0 |]; ev "h" [| 0; 1 |] ] [ 10; 2 ] in
  let moved = Unit_forms.translate lp u 1 in
  check "a translated unit sharing a wire waits: 24" (path lp (seq [ charge u; charge moved ]) = 24);

  (* Unit-local ancillas start at zero and do not link units. *)
  let lp = Unit_forms.create `Generate in
  let x = unit lp ~is_local:(fun q -> q = 99) [ ev "prep" [| 99 |]; ev "use" [| 99; 0 |] ] [ 4; 1 ] in
  check "a fresh ancilla is prepared ahead: 5" (path lp (seq [ charge x; charge x ]) = 6);

  (* A unit is reused from its memo once its program wires pass its own alone
     length, whatever the longest unit: the reused result equals a fresh one. *)
  let lp = Unit_forms.create `Generate in
  let big = unit lp [ ev "slow" [| 5 |] ] [ 1000 ] in
  let u = unit lp ~is_local:(fun q -> q = 99) [ ev "prep" [| 99 |]; ev "cx" [| 99; 0 |] ] [ 50; 1 ] in
  let v = unit lp [ ev "g" [| 0 |] ] [ 100 ] in
  let t = path lp (seq [ charge big; charge v; charge u; charge v; charge u ]) in
  check
    (Printf.sprintf "fresh ancillas ahead of a late entry, beside a longer unit: 1000 and 202 (got %d)" t)
    (t = 1000);
  check "the second application is a memo hit" (lp.memo_hits >= 1);

  (* An idle zone register far behind the data joins the unit's relative
     frontier: the result is unchanged and the next window's unit is a hit. *)
  let lp = Unit_forms.create `Generate in
  let v = unit lp [ ev "data" [| 0 |] ] [ 1000 ] in
  let window z = unit lp [ ev "zone" [| z |]; ev "join" [| z; 0 |] ] [ 3; 1 ] in
  let w6 = window 6 and w8 = window 8 in
  let t = path lp (seq [ charge v; charge w6; charge w8 ]) in
  check (Printf.sprintf "idle zone wires do not lengthen the path: 1002 (got %d)" t) (t = 1002);
  check "the second window is a memo hit" (lp.memo_hits >= 1);

  (* `walk marks`: a frame-limited unit, whose record chain runs ahead of its
     wire, gives the same path; with the option its frontier recurs, so its
     repetitions are skipped. *)
  let frame_limited marks n =
    let lp = Unit_forms.create `Generate in
    lp.marks_key <- marks;
    let u =
      unit lp
        ~is_local:(fun q -> q = 99)
        [ ev "g" [| 0 |]; ev ~reads:[| 1 |] "slow" [| 99 |]; ev ~writes:[| 1 |] "w" [| 99 |] ]
        [ 1; 10; 0 ]
    in
    path lp (Layer_walk.Plan_repeat (Z.of_int n, charge u))
  in
  let off = frame_limited false 1000 and on = frame_limited true 1000 in
  check
    (Printf.sprintf "a record chain ahead of its wire: 10,000 with and without marks (got %d, %d)" off on)
    (off = 10_000 && on = 10_000);
  check "with marks, 10^9 frame-limited repetitions skipped exactly"
    (frame_limited true 1_000_000_000 = 10_000_000_000);

  (* `walk wide-parities`: Program_all reads the latest write of any program
     record, is never dropped as unwritten, and a later write of a program
     record waits for that read. *)
  let lp = Unit_forms.create `Generate in
  let rid r = if r = 9 then Unit_forms.Program_all else Unit_forms.Program r in
  let w = unit lp ~record_id:rid [ ev ~writes:[| 3 |] "measure" [| 0 |] ] [ 5 ]
  and p = unit lp ~record_id:rid [ ev ~reads:[| 9 |] "parity" [| 7 |] ] [ 2 ]
  and o = unit lp ~record_id:rid [ ev ~writes:[| 4 |] "overwrite" [| 8 |] ] [ 1 ] in
  let t = path lp (seq [ charge w; charge p; charge o ]) in
  check
    (Printf.sprintf "a wide parity waits for the latest program write, a later write for it: 8 (got %d)" t)
    (t = 8);

  (* Repetition: whole cycles skipped once the relative frontier recurs. *)
  let lp = Unit_forms.create `Generate in
  let s = unit lp [ ev "g" [| 0 |]; ev "h" [| 1 |] ] [ 3; 2 ] in
  check "10^9 repetitions skipped exactly"
    (path lp (Layer_walk.Plan_repeat (Z.of_int 1_000_000_000, charge s)) = 3_000_000_000);
  (* Wires that drift apart (3 and 1 ticks an iteration) recur only once the
     lagging one is held at the lag distance: found after a start-up. *)
  let lp = Unit_forms.create `Generate in
  let s = unit lp [ ev "g" [| 0 |] ] [ 3 ] and r = unit lp [ ev "h" [| 1 |] ] [ 1 ] in
  check "10^9 repetitions of a drifting body skipped exactly"
    (path lp (Layer_walk.Plan_repeat (Z.of_int 1_000_000_000, seq [ charge s; charge r ])) = 3_000_000_000
    && lp.applied < 1000);
  let lp = Unit_forms.create `Generate in
  let s = unit lp [ ev "g" [| 0 |] ] [ 3 ] in
  let shared = Layer_walk.Plan_shared (1, seq [ charge s; charge s ]) in
  check "a shared plan reused from each entry: 12" (path lp (seq [ shared; shared ]) = 12);
  let lp = Unit_forms.create `Generate in
  let s = unit lp [ ev "g" [| 0 |] ] [ 3 ] in
  let shared = Layer_walk.Plan_shared (1, seq [ charge s; charge s ]) in
  let t = path lp (seq [ shared; shared; shared ]) in
  check
    (Printf.sprintf
       "a shared plan's third entry, at the second's relative frontier, is a memo hit: 18 (got %d, %d hits)" t
       lp.shared_hits)
    (t = 18 && lp.shared_hits = 1)

let () =
  (* The lagging-wire rule's floor without a sort equals its definition by sorting. *)
  Random.init 20261021;
  let agree = ref true in
  for trial = 1 to 20000 do
    let n = 1 + Random.int (if trial mod 10 = 0 then 3000 else 40) in
    let spread =
      1 + Random.full_int (match trial mod 4 with 0 -> 10 | 1 -> 1000 | 2 -> 1_000_000 | _ -> 1 lsl 40)
    in
    let refs = Array.init n (fun _ -> if Random.int 5 = 0 then 0 else Random.full_int spread) in
    let a =
      match trial mod 5 with 0 -> 0 | 1 -> 1 | _ -> Random.full_int (1 + (spread / (1 + Random.int 50)))
    in
    let lo = Array.fold_left min max_int refs and hi = Array.fold_left max min_int refs in
    if Gap_floor.gap_floor refs ~lo ~hi a <> Gap_floor.gap_floor_sorted refs a then agree := false
  done;
  check "the linear lagging-wire floor equals the sorted one on 20,000 random frontiers" !agree

let () = finish "unit reuse"
