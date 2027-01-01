(* `call-ranges` (Range_split.cut_ranges, regime_points, call_ranges): a loop of one call printed as
   consecutive ranges of its index, at literal points clipped by the loop's upper bound.

   1. The ranges are the loop at every value of the upper bound, whatever the points: checked by
      running both, for an upper bound below, between and above the points and below the loop's
      own start.  Controls: a loop whose body is not one call, whose start is not 0, or with
      no point above its start is left alone.

   2. The points found at a parameter point.  (The far loop's calls are of an empty walk on
      a pair of wires: what its items would do with the pair is not read, since the walk runs
      no trip; read anyway, it would differ at every trip and no range would be left.)  The callee is the inverse transform's read gadget
      in small, as `distance-loops` leaves it: of two outer loops one runs, by how far the trip is
      into its window of w wires (the old form on the first d trips of a window, the far and the
      near loop elsewhere); a wire's code block is its index over 8.  The points must be where
      the callee turns from one outer loop to the other, and the first and the last index of
      each stretch in which the form changes at every index (the trips of the old form, the
      trips at which the near loop's wires or the trip's own wire change block).  They are
      compared with that description computed directly, and the cut loop is run against the
      original at the point and at other windows and lengths (points found at one point are
      valid cuts at every other). *)
open Formalrv_compile
open Gexpr
open Sysc_ir

let check label ok = if not ok then failwith ("call ranges: " ^ label)

(* ---- 1. the cut ---- *)

let call = Call ("g", [ Var "p"; Add (Var "base", Var "p") ])
let loop ?(lo = Lit 0) ?(hi = Var "n") ?(body = call) () : prog = For ("p", lo, hi, body)

(* ---- 2. a callee with windows and blocks ---- *)

let d = 2 (* the last distance with a word *)
let block = 8
let tA = Array.init 16 (fun k -> if k >= 1 && k <= d + 2 then k + 1 else 0)
let v = fun x -> Var x
let window = Mul (v "w", Div (v "m", v "w")) (* the window's start, w*(m/w) *)
let into = Sub (v "m", window) (* how far the trip is into it *)
let first_trips = Sub (Lit 1, Sub (Lit 1, Sub (Lit d, into))) (* 1 where into < d, else 0 *)
let wire e = Add (v "base", e)

let units : unit_ list =
  [
    {
      uname = "item";
      uformals = [ "w0" ];
      uprogram = false;
      ubody = Op (G1 ("H", QD (Div (v "w0", Lit block))));
    };
    {
      uname = "walk";
      uformals = [ "e"; "w0" ];
      uprogram = false;
      ubody = For ("rv_word", Lit 0, Arr ("tA", v "e"), Call ("item", [ v "w0" ]));
    }
    (* a word on two wires: what an item does depends on whether they share a block *);
    {
      uname = "item2";
      uformals = [ "w0"; "w1" ];
      uprogram = false;
      ubody =
        (let b0 = Div (v "w0", Lit block) and b1 = Div (v "w1", Lit block) in
         Cases
           ( Sub (Lit 1, Sub (Lit 1, Add (Sub (b0, b1), Sub (b1, b0)))),
             [ (0, Op (G1 ("H", QD b0))); (1, seq (Op (G1 ("H", QD b0))) (Op (G1 ("H", QD b1)))) ] ));
    };
    {
      uname = "walk2";
      uformals = [ "e"; "w0"; "w1" ];
      uprogram = false;
      ubody = For ("rv_word", Lit 0, Arr ("tA", v "e"), Call ("item2", [ v "w0"; v "w1" ]));
    };
    {
      uname = "rd";
      uformals = [ "m"; "w" ];
      uprogram = false;
      ubody =
        seq_all
          [
            For
              ( "i",
                Lit 0,
                first_trips,
                seq_all
                  [
                    For
                      ( "u",
                        window,
                        Add (v "m", v "i"),
                        Call ("walk", [ Add (Sub (Add (v "m", v "i"), v "u"), Lit 2); wire (v "u") ]) );
                    Op (G1 ("S", QD (Div (wire (Add (v "m", v "i")), Lit block))));
                  ] );
            For
              ( "i",
                Lit 0,
                Sub (Lit 1, first_trips),
                seq_all
                  [
                    (* the far loop: empty walks; the pair's blocks are never looked at there *)
                    For
                      ( "u",
                        window,
                        Sub (Add (v "m", v "i"), Lit d),
                        Call ("walk2", [ Lit (d + 3); wire (v "u"); wire (Add (v "m", v "i")) ]) );
                    For
                      ( "u",
                        Lit 0,
                        Lit d,
                        Call
                          ( "walk2",
                            [
                              Sub (Lit (d + 2), v "u");
                              wire (Add (Sub (Add (v "m", v "i"), Lit d), v "u"));
                              wire (Add (v "m", v "i"));
                            ] ) );
                    Op (G1 ("S", QD (Div (wire (Add (v "m", v "i")), Lit block))));
                  ] );
          ];
    };
  ]

let callee name =
  Option.map
    (fun (u : unit_) -> (u.uformals, u.ubody))
    (List.find_opt (fun (u : unit_) -> u.uname = name) units)

let read_loop : prog = For ("p", Lit 0, Var "n", Call ("rd", [ Var "p"; Var "w" ]))

(* ---- execution: the calls made and the operations run, in order ---- *)

let lookup (env : (string * int) list) (x : string) : int =
  match List.assoc_opt x env with
  | Some n -> n
  | None -> (
      match String.index_opt x '[' with
      | Some i -> tA.(int_of_string (String.sub x (i + 1) (String.length x - i - 2)))
      | None -> failwith ("unbound " ^ x))

let run (env : (string * int) list) (p : prog) : string list =
  let out = ref [] in
  let rec go env (p : prog) =
    match p with
    | Skip -> ()
    | Seq _ -> List.iter (go env) (items p)
    | For (x, lo, hi, b) ->
        for k = idx_eval (lookup env) lo to idx_eval (lookup env) hi - 1 do
          go ((x, k) :: List.remove_assoc x env) b
        done
    | Call (g, args) -> (
        let vals = List.map (idx_eval (lookup env)) args in
        out := Printf.sprintf "%s(%s)" g (String.concat "," (List.map string_of_int vals)) :: !out;
        match callee g with
        | Some (formals, body) -> go (List.combine formals vals @ [ ("base", List.assoc "base" env) ]) body
        | None -> ())
    | Op (G1 (gate, QD e)) -> out := Printf.sprintf "%s %d" gate (idx_eval (lookup env) e) :: !out
    | Cases (sel, arms) -> (
        match List.assoc_opt (idx_eval (lookup env) sel) arms with Some a -> go env a | None -> ())
    | _ -> failwith "a statement this test does not run"
  in
  go env p;
  List.rev !out

let bounds (p : prog) : (string * string) list =
  List.filter_map (function For (_, lo, hi, _) -> Some (pp (fold lo), pp (fold hi)) | _ -> None) (items p)

let same_runs label (a : prog) (b : prog) =
  for n = 0 to 20 do
    check
      (Printf.sprintf "%s: the same calls in the same order at n = %d" label n)
      (run [ ("n", n); ("base", 100) ] a = run [ ("n", n); ("base", 100) ] b)
  done

let () =
  Sys_ast.register_table "tA" tA;
  Sysc_opt.reset ();
  (* 1 *)
  let original = loop () in
  let cut =
    match Range_split.cut_ranges [ 7; 3; 12; 7 ] original with
    | Some q -> q
    | None -> failwith "call ranges: the loop is not cut"
  in
  check "one loop is cut, none refused" (!Range_split.range_cuts = 1 && !Range_split.range_refused = 0);
  check "four ranges, at the points in order, each clipped by the upper bound"
    (bounds cut
    = [
        ("0", "n - (n - 3)");
        ("n - (n - 3)", "n - (n - 7)");
        ("n - (n - 7)", "n - (n - 12)");
        ("n - (n - 12)", "n");
      ]);
  same_runs "points 3, 7, 12" original cut;
  check "the loop does something at n = 20" (List.length (run [ ("n", 20); ("base", 100) ] original) = 20);
  let alone label points p = check label (Range_split.cut_ranges points p = None) in
  alone "a loop from 5 is left (the listing check joins ranges of a loop from 0 only)" [ 8 ]
    (loop ~lo:(Lit 5) ());
  alone "no point above the start: no cut" [ 0 ] original;
  alone "a body that is not one call is left" [ 3 ] (loop ~body:(seq call call) ());
  alone "a start that is not a literal is left" [ 3 ] (loop ~lo:(Var "base") ());
  check "nothing was counted for the loops left alone"
    (!Range_split.range_cuts = 1 && !Range_split.range_refused = 0);
  (* a unit: every loop of one call is offered its points; the other statements stay *)
  let before = Op (G1 ("H", QD (Var "base"))) in
  let unit_body = seq_all [ before; original; loop ~hi:(Lit 4) () ] in
  let u =
    Range_split.call_ranges ~callees:[ "g" ] (fun _ _ hi _ -> if hi = Var "n" then [ 3 ] else []) unit_body
  in
  (match items u with
  | [ b; For (_, Lit 0, _, _); For (_, _, _, _); For (_, Lit 0, Lit 4, _) ] ->
      check "the statement before the loop stays" (b = before)
  | _ -> failwith "call ranges: the unit is not the statement, two ranges and the loop given no point");
  same_runs "a unit" unit_body u;
  (* 2: the points at n = 20, w = 10 *)
  let n = 20 and w = 10 in
  let point = [ ("n", n); ("w", w); ("base", 0) ] in
  let found =
    Range_split.regime_points callee (lookup point) "p" 0 (Var "n") (Call ("rd", [ Var "p"; Var "w" ]))
  in
  (* the form of trip p, computed directly: the old form is a form of its own at every trip;
     elsewhere whether the far loop runs, and the blocks of the near loop's wires and of the
     trip's own wire *)
  let form p =
    let into = p mod w in
    if into < d then `Old p else `Near (into > d, List.init (d + 1) (fun j -> (p - d + j) / block))
  in
  (* a cut where the form's kind turns (old to near or back), and at the first and the last
     index of each stretch in which the form changes at every index *)
  let old k = k mod w < d in
  let moves k = k >= 1 && k < n && form k <> form (k - 1) in
  let expected =
    List.filter
      (fun k -> old k <> old (k - 1) || (moves k && not (moves (k - 1))) || (moves k && not (moves (k + 1))))
      (List.init (n - 1) (fun k -> k + 1))
  in
  check
    (Printf.sprintf "the points are where the form changes (found %s, expected %s)"
       (String.concat "," (List.map string_of_int found))
       (String.concat "," (List.map string_of_int expected)))
    (found = expected);
  check
    "there are points of each kind (a window's start, the turn to the near form, a block boundary) and none \
     inside a stretch"
    (List.mem 10 found && List.mem 12 found && List.mem 8 found && List.mem 16 found
    && (not (List.mem 5 found))
    && not (List.mem 17 found));
  check "a loop that calls a unit outside `callees` is left"
    (Range_split.call_ranges ~callees:[ "other" ] (fun _ _ _ _ -> [ 3 ]) read_loop = read_loop);
  let ranged =
    Range_split.call_ranges ~callees:[ "rd" ]
      (fun x lo hi body -> Range_split.regime_points callee (lookup point) x lo hi body)
      read_loop
  in
  check "the read loop is printed as one range more than it has points"
    (List.length (items ranged) = List.length expected + 1);
  (* the same program at the point and away from it *)
  List.iter
    (fun w ->
      for n = 0 to 25 do
        let env = [ ("n", n); ("w", w); ("base", 3) ] in
        check
          (Printf.sprintf "the ranges run the read loop's calls and operations at n = %d, w = %d" n w)
          (run env read_loop = run env ranged)
      done)
    [ 1; 3; 10; 13 ];
  check "the read loop does something" (List.length (run point read_loop) > 60);
  (* nothing reads the index: no points *)
  check "a callee that does not read the index gives no point"
    (Range_split.regime_points callee (lookup point) "p" 0 (Var "n") (Call ("item", [ Var "base" ])) = []);
  print_endline
    "ok   call ranges: clipped literal points give the same calls at every upper bound; the points found at \
     a parameter point are where the callee changes form; controls"
