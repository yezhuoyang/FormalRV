(* `distance-loops` (Distance_split.distance_loops): a nest whose inner trips call word walks at the
   distance to the outer index is cut so that the distance is the inner index.

   The nest is textbook Shor's inverse QFT in small: `for i < n: (for s < i: walk(i - s + 2, base
   + s); walk(i - s + 2, base + i)); H(base + i)`, the walk a loop of `tA[e]` trips.  With tA
   non-zero at 1..4 the last distance with a word is 2.  Checked by running both programs: at
   every n the cut nest executes the same operations in the same order; with the far calls kept
   as they are it makes the same calls with the same arguments; the pass counts what it did; and
   it leaves alone a nest it has no reason or no right to cut.

   Also `scaled-presences` (with `presence-split`, Presence_split.split_at_presence): a window loop
   `for m < n: hadamards(min(w, a - m*w)); for i < min(w, a - m*w): H(m*w + i)`, the min written
   as its presences as R1 writes it, is cut at the ceiling (a - 1)/w clipped to [0, n): run before
   and after at a = 1..13, w = 1..4, n = 0..7, the same operations in the same order; cut only with
   the option; the near loop's window is the constant w. *)
open Formalrv_compile
open Gexpr
open Sysc_ir

let check label ok = if not ok then failwith ("distance loops: " ^ label)

let tables : (string * int array) list =
  [
    ("tA", Array.init 16 (fun k -> if k >= 1 && k <= 4 then k + 1 else 0));
    ("tFull", Array.init 16 (fun k -> if (k >= 1 && k <= 4) || k = 15 then k + 1 else 0));
  ]

let walk name table : unit_ =
  {
    uname = name;
    uformals = [ "e"; "w0" ];
    uprogram = false;
    ubody = For ("rv_word", Lit 0, Arr (table, Var "e"), Op (G1 ("H", QD (Var "w0"))));
  }

let units =
  [
    walk "walkA" "tA";
    walk "walkFull" "tFull";
    { uname = "plain"; uformals = [ "e"; "w0" ]; uprogram = false; ubody = Op (G1 ("S", QD (Var "w0"))) };
    {
      uname = "hadamards";
      uformals = [ "e" ];
      uprogram = false;
      ubody = For ("k", Lit 0, Var "e", Op (G1 ("X", QD (Var "k"))));
    };
  ]

let callee name =
  Option.map
    (fun (u : unit_) -> (u.uformals, u.ubody))
    (List.find_opt (fun (u : unit_) -> u.uname = name) units)

let dist = Add (Sub (Var "i", Var "s"), Lit 2)

let nest ?(g = "walkA") ?(hi = Var "i") () : prog =
  For
    ( "i",
      Lit 0,
      Var "n",
      seq_all
        [
          For
            ( "s",
              Lit 0,
              hi,
              seq_all
                [
                  Call (g, [ dist; Add (Var "base", Var "s") ]); Call (g, [ dist; Add (Var "base", Var "i") ]);
                ] );
          Def ("p1", Lit 3, GPhys);
          Op (Req "p1");
          Op (G1 ("H", QD (Add (Var "base", Var "i"))));
          Op (Rel "p1");
        ] )

(* Execution: the calls made, with their evaluated arguments, and the operations run. *)
let value (env : (string * int) list) (e : idx) : int =
  idx_eval
    (fun name ->
      match List.assoc_opt name env with
      | Some v -> v
      | None -> (
          (* a table cell `t[k]` *)
          match String.index_opt name '[' with
          | Some i ->
              let t = String.sub name 0 i
              and k = int_of_string (String.sub name (i + 1) (String.length name - i - 2)) in
              (List.assoc t tables).(k)
          | None -> failwith ("unbound " ^ name)))
    e

let run ?(env = []) (p : prog) (n : int) : string list * string list =
  let calls = ref [] and ops = ref [] in
  let rec go env (p : prog) =
    match p with
    | Skip | Def _ | IDef _ -> ()
    | Seq _ -> List.iter (go env) (items p)
    | For (v, lo, hi, b) ->
        for k = value env lo to value env hi - 1 do
          go ((v, k) :: List.remove_assoc v env) b
        done
    | Call (g, args) -> (
        let vals = List.map (value env) args in
        calls := Printf.sprintf "%s(%s)" g (String.concat "," (List.map string_of_int vals)) :: !calls;
        match callee g with
        | Some (formals, body) -> go (List.combine formals vals) body
        | None -> failwith ("no unit " ^ g))
    | Op (G1 (gate, QD e)) -> ops := Printf.sprintf "%s %d" gate (value env e) :: !ops
    | Op (Req g) -> ops := ("request " ^ group_origin g) :: !ops
    | Op (Rel g) -> ops := ("release " ^ group_origin g) :: !ops
    | _ -> failwith "an operation this test does not run"
  in
  go (env @ [ ("n", n); ("base", 3) ]) p;
  (List.rev !calls, List.rev !ops)

(* The same nest over a window: the inner loop starts at the last multiple of w below i0 and
   ends at i + i0, so neither its lower bound nor its offset is a literal and the cut is a
   truncated subtraction (Cain-Xu's read loop). *)
let window_dist = Add (Sub (Add (Var "i", Var "i0"), Var "s"), Lit 2)

let window_nest : prog =
  For
    ( "i",
      Lit 0,
      Var "q",
      seq_all
        [
          For
            ( "s",
              Mul (Var "w", Div (Var "i0", Var "w")),
              Add (Var "i", Var "i0"),
              seq_all
                [
                  Call ("walkA", [ window_dist; Add (Var "base", Var "s") ]);
                  Call ("walkA", [ window_dist; Add (Var "base", Add (Var "i", Var "i0")) ]);
                ] );
          Op (G1 ("H", QD (Add (Var "base", Add (Var "i", Var "i0")))));
        ] )

let loops (p : prog) : (string * string * string) list =
  List.filter_map
    (function For (v, lo, hi, _) -> Some (v, pp (fold lo), pp (fold hi)) | _ -> None)
    (items p)

let () =
  List.iter (fun (t, a) -> Sys_ast.register_table t a) tables;
  let cut ?(keep_far = false) p =
    Sysc_opt.reset ();
    if keep_far then Unix.putenv "SYSC_DISTANCE_KEEP_FAR" "1";
    let r = Distance_split.distance_loops callee p in
    if keep_far then Unix.putenv "SYSC_DISTANCE_KEEP_FAR" "0";
    r
  in
  let original = nest () in
  let c = cut original in
  check "one nest is cut" (!Distance_split.distance_cuts = 1 && !Distance_split.distance_refused = 0);
  check "the two far calls are written at the walk's first empty index"
    (!Distance_split.distance_empty_calls = 2);
  check "the outer loop is cut at the last distance with a word, 2"
    (loops c = [ ("i", "0", "n - (n - 2)"); ("i", "0", "n - 2") ]);
  let second =
    match items c with [ _; For (_, _, _, b) ] -> b | _ -> failwith "distance loops: two loops expected"
  in
  check "the second loop holds the far loop and a near loop of 2 trips"
    (loops second = [ ("s", "0", "i"); ("s", "0", "2") ]);
  let args_of (p : prog) =
    fold_prog (fun acc -> function Call (_, a :: _) -> pp (fold a) :: acc | _ -> acc) [] p
  in
  (match items second with
  | For (_, _, _, far) :: For (_, _, _, near) :: _ ->
      check "a far call reads the first empty index" (List.sort_uniq compare (args_of far) = [ "5" ]);
      check "a near call reads the distance by the inner index alone"
        (List.sort_uniq compare (args_of near) = [ "4 - s" ])
  | _ -> failwith "distance loops: far and near loops expected");
  let defined = fold_prog (fun acc -> function Def (g, _, _) -> g :: acc | _ -> acc) [] c in
  check "the second copy's group is renamed" (List.sort compare defined = [ "p1"; "p1#dist1" ]);
  let kept = cut ~keep_far:true original in
  check "the control keeps the far calls as they were"
    (!Distance_split.distance_cuts = 1 && !Distance_split.distance_empty_calls = 0);
  for n = 0 to 9 do
    let calls0, ops0 = run original n and calls1, ops1 = run c n and calls2, ops2 = run kept n in
    check (Printf.sprintf "the cut nest runs the same operations in the same order at n = %d" n) (ops0 = ops1);
    check (Printf.sprintf "it makes as many calls at n = %d" n) (List.length calls0 = List.length calls1);
    check
      (Printf.sprintf "with the far calls kept it makes the same calls at n = %d" n)
      (calls0 = calls2 && ops0 = ops2)
  done;
  check "the nest does something at n = 9" (List.length (snd (run original 9)) > 9);
  (* a window: lo and the offset symbolic *)
  let wc = cut window_nest in
  check "a nest over a window is cut"
    (!Distance_split.distance_cuts = 1 && !Distance_split.distance_refused = 0);
  let wkept = cut ~keep_far:true window_nest in
  List.iter
    (fun w ->
      List.iter
        (fun i0 ->
          List.iter
            (fun q ->
              let env = [ ("w", w); ("i0", i0); ("q", q) ] in
              let calls0, ops0 = run ~env window_nest 0
              and calls1, ops1 = run ~env wc 0
              and calls2, ops2 = run ~env wkept 0 in
              check
                (Printf.sprintf "the cut window nest runs the same operations at w = %d, i0 = %d, q = %d" w i0
                   q)
                (ops0 = ops1 && List.length calls0 = List.length calls1);
              check
                (Printf.sprintf "with the far calls kept it makes the same calls at w = %d, i0 = %d, q = %d" w
                   i0 q)
                (calls0 = calls2 && ops0 = ops2))
            [ 0; 1; 2; 3; 5 ])
        [ 0; 1; 4; 5; 6; 9 ])
    [ 1; 3; 5 ];
  (* nothing to cut, or no right to *)
  let same label p =
    let r = cut p in
    check label (r = p && !Distance_split.distance_cuts = 0)
  in
  same "a table whose last entry is not zero has no empty walk" (nest ~g:"walkFull" ());
  same "a unit that is not a word walk gives no distance" (nest ~g:"plain" ());
  same "an inner loop whose bound is not the outer index plus a constant stays"
    (nest ~hi:(Mul (Lit 2, Var "i")) ());
  same "an inner loop that does not read the outer index stays" (nest ~hi:(Var "n") ());
  (* The depth form: a loop whose walks are called at its own index plus a literal, the
     semi-classical inverse QFT over the depths of its rotations, `for 1 <= d < j % m + 1:
     walk(d + 2, base + j - d)` (Jacinto2026's and Zhou2025's readout).  tA is empty from 5 on, so
     the depths from 3 on are empty walks. *)
  let depth ?(g = "walkA") ?(lo = Lit 1) ?(arg = Add (Var "d", Lit 2))
      ?(hi = Add (Mod (Var "j", Var "m"), Lit 1)) () =
    For
      ( "j",
        Lit 0,
        Var "n",
        seq_all
          [
            For ("d", lo, hi, Call (g, [ arg; Add (Var "base", Sub (Var "j", Var "d")) ]));
            Op (G1 ("H", QD (Add (Var "base", Var "j"))));
          ] )
  in
  let inner (p : prog) =
    match p with
    | For (_, _, _, b) ->
        List.filter_map (function For (_, lo, hi, b) -> Some (fold lo, fold hi, b) | _ -> None) (items b)
    | _ -> []
  in
  let d0 = depth () in
  let dc = cut d0 in
  check "one loop is cut at the depth its walks are empty"
    (!Distance_split.depth_cuts = 1 && !Distance_split.depth_refused = 0 && !Distance_split.distance_cuts = 0
    && !Distance_split.distance_empty_calls = 1);
  (match inner dc with
  | [ (Lit 1, (Sub (h, Sub (h', Lit 3)) as m), near); (m', hi, far) ] when h = h' && m' = m ->
      (* the listing's census joins two ranges that meet at min(H, literal), lo <= m <= hi proved
          without a context (Work_census.range_pair) *)
      check "near and far meet at min(hi, 3), in order" (Sysc_prove.geq m (Lit 1) && Sysc_prove.geq hi m);
      check "a near call reads the depth" (List.sort_uniq compare (args_of near) = [ "d + 2" ]);
      check "a far call reads the first empty index" (List.sort_uniq compare (args_of far) = [ "5" ])
  | _ -> failwith "distance loops: a near loop from 1 to min(hi, 3) and a far loop from there expected");
  let dw = depth ~lo:(Var "a") () in
  let dwc = cut dw in
  check "a symbolic lower bound (no literal meeting point) is left"
    (dwc = dw && !Distance_split.depth_cuts = 0 && !Distance_split.depth_refused = 1);
  for n = 0 to 9 do
    for m = 1 to 7 do
      for a = 0 to 4 do
        let env = [ ("m", m); ("a", a) ] in
        let calls0, ops0 = run ~env d0 n and calls1, ops1 = run ~env dc n in
        let callsw0, opsw0 = run ~env dw n and callsw1, opsw1 = run ~env dwc n in
        check
          (Printf.sprintf "the cut depth loop runs the same operations at n = %d, m = %d" n m)
          (ops0 = ops1 && List.length calls0 = List.length calls1);
        check
          (Printf.sprintf "so does the one from a = %d at n = %d, m = %d" a n m)
          (opsw0 = opsw1 && List.length callsw0 = List.length callsw1)
      done
    done
  done;
  check "the depth loop makes far calls at n = 9, m = 7"
    (List.length (fst (run ~env:[ ("m", 7); ("a", 0) ] d0 9)) > 9);
  let same_depth label p =
    let r = cut p in
    check label (r = p && !Distance_split.depth_cuts = 0)
  in
  same_depth "a table whose last entry is not zero has no empty depth" (depth ~g:"walkFull" ());
  same_depth "a walk not called at the index plus a literal stays" (depth ~arg:(Mul (Lit 2, Var "d")) ());
  same_depth "a loop that ends before its first empty depth stays" (depth ~hi:(Lit 3) ());
  (* `scaled-presences`: a window loop's partial last window *)
  let presence x = Sub (Lit 1, Sub (Lit 1, x)) in
  let y = Sub (Sub (Var "a", Mul (Var "m", Var "w")), Var "w") in
  let win =
    Add (Mul (presence y, Var "w"), Mul (presence (Sub (Lit 1, y)), Sub (Var "a", Mul (Var "m", Var "w"))))
  in
  let window =
    For
      ( "m",
        Lit 0,
        Var "n",
        seq_all
          [
            Call ("hadamards", [ win ]);
            For ("i", Lit 0, win, Op (G1 ("H", QD (Add (Mul (Var "m", Var "w"), Var "i")))));
          ] )
  in
  let split ~scaled p =
    Sysc_opt.reset ();
    Presence_split.scaled_presences := scaled;
    Presence_split.split_pre := [ (Var "w", Lit 1); (Var "a", Lit 1) ];
    let f = Linear_bounds.form_of in
    let r =
      Linear_bounds.with_facts
        ~ge:[ Linear_facts.fadd (f (Var "w")) ([], -1); Linear_facts.fadd (f (Var "a")) ([], -1) ]
        (fun () -> Presence_split.presence_split p)
    in
    Presence_split.split_pre := [];
    let cuts = !Presence_split.presence_splits in
    Sysc_opt.reset ();
    (r, cuts)
  in
  let off, off_cuts = split ~scaled:false window in
  check "without scaled-presences the window loop stays" (off = window && off_cuts = 0);
  let on, on_cuts = split ~scaled:true window in
  check "with it the loop is cut once" (on_cuts = 1);
  (match items on with
  | [ For ("m", Lit 0, b, near); For ("m", b', Var "n", _) ] when b = b' ->
      check "the near loop's window is the constant w"
        (List.exists (function Call ("hadamards", [ Var "w" ]) -> true | _ -> false) (items near))
  | _ -> failwith "distance loops: a near loop and a far loop meeting at the clipped ceiling expected");
  (* a plain presence a - (m + 1) in a loop to a (its breakpoint a - 1 in range) is cut as before,
     the same with the option as without it *)
  let plain =
    For
      ( "m",
        Lit 0,
        Var "a",
        For ("i", Lit 0, presence (Sub (Var "a", Add (Var "m", Lit 1))), Op (G1 ("H", QD (Var "m")))) )
  in
  let p_off, c_off = split ~scaled:false plain and p_on, c_on = split ~scaled:true plain in
  check "a plain presence is cut, and the option leaves its cut as it was"
    (c_off = 1 && c_on = 1 && p_on = p_off);
  for a = 1 to 13 do
    for n = 0 to 7 do
      check
        (Printf.sprintf "the plain cut runs the same operations at a = %d, n = %d" a n)
        (run ~env:[ ("a", a) ] plain n = run ~env:[ ("a", a) ] p_off n)
    done
  done;
  for a = 1 to 13 do
    for w = 1 to 4 do
      for n = 0 to 7 do
        let env = [ ("a", a); ("w", w) ] in
        let c0, o0 = run ~env window n and c1, o1 = run ~env on n in
        check
          (Printf.sprintf "the cut window loop runs the same operations at a = %d, w = %d, n = %d" a w n)
          (o0 = o1 && c0 = c1)
      done
    done
  done;
  print_endline
    "ok   distance loops: the nest is cut at the last distance with a word; same operations in the same \
     order at n = 0..9; far calls at the first empty index; a nest over a window; a loop cut at the depth \
     its walks are empty; a window loop cut at its partial last window (scaled-presences); controls"
