(* The grid-layers pass (Grid_layers, `--opt grid-layers`).

   For literal and symbolic grid sizes, square and not, in both orientations:
   - the rewritten nest performs exactly the operations of the original, as a multiset of leaves
     with every index evaluated (the pass reorders trips, never adds or drops one);
   - within each parallel (`__par`) loop, the trips touch pairwise different data qubits;
   - a trip guarded by a table bit (`if (T[tOff + a] >> b) % 2 = 1: CZ`, the shape of the
     masked phase-flip grids) is rewritten like any other, with the guard carried to its pair
     (the staged compiler takes the rewritten nest: test/qppm_to_qec/table_guard_release.ml);
   - a trip that is not diagonal on the data register, or reads another trip's record, is left
     unchanged and named. *)

open Formalrv_compile
open Gexpr
open Qppm_ast

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let q e = { qubit = e; kind = Z; reg = Q; sel = None }
let anc k e = { qubit = e; kind = k; reg = Anc; sel = None }
let m e = { creg = M; cidx = e }

(* One trip of a CZ grid as ppmc lowers it (the shape of maskedPhaseParity), rows over a,
   columns over b; `slot` is the trip's own index b + a*B. *)
let trip ~cols ~parity a b =
  let slot = Add (Var b, Mul (Var a, cols)) in
  let at k = Add (Mul (Lit 7, slot), Lit k) and an k = Add (Mul (Lit 3, slot), Lit k) in
  let row = Add (Var "pL", Var a) and col = Add (Var "pH", Var b) in
  let cz =
    seq_all
      [
        PrepMagic (YPlus, an 0);
        MeasP ([ q row; anc Z (an 0) ], m (at 1));
        MeasP ([ anc X (an 0) ], m (at 2));
        Cond (m (at 1), FrameP [ q row ]);
        Cond (m (at 2), FrameP [ q row ]);
        PrepMagic (YPlus, an 1);
        MeasP ([ q row; q col; anc Z (an 1) ], m (at 3));
        MeasP ([ anc X (an 1) ], m (at 4));
        Cond (m (at 3), FrameP [ q col ]);
        FrameP [ q col ];
      ]
  in
  if parity then
    App
      ( ParityC
          ( "i",
            Var "W",
            { creg = C; cidx = Add (Var "cb", Var "i") },
            PTestBit (Arr ("T", Add (Var "i", Var a)), Var b),
            m (at 0) ),
        Cond (m (at 0), cz) )
  else cz

let grid ~rows ~cols ~parity =
  ForRange ("a", Lit 0, rows, ForRange ("b", Lit 0, cols, trip ~cols ~parity "a" "b"))

(* The trip under a table bit: row a reads its table word, column b tests one bit of it. *)
let table_grid ~rows ~cols =
  ForRange
    ( "a",
      Lit 0,
      rows,
      ForRange
        ( "b",
          Lit 0,
          cols,
          Ite (PTestBit (Arr ("T", Add (Var "tOff", Var "a")), Var "b"), trip ~cols ~parity:false "a" "b", Nop)
        ) )

(* ── An interpreter to leaves with evaluated indices. ── *)

let table i = i * 2654435761 land 0xffff

let rec eval env e =
  match e with
  | Arr ("T", x) -> table (eval env x)
  | _ ->
      idx_eval (fun v -> match List.assoc_opt v env with Some x -> x | None -> failwith ("unbound " ^ v)) e

let factor env f =
  Printf.sprintf "%s%s[%d]" (pkind_pretty f.kind)
    (match f.reg with Q -> "q" | Anc -> "anc")
    (eval env f.qubit)

let site env c = Printf.sprintf "%s[%d]" (creg_pretty c.creg) (eval env c.cidx)

let pred env = function
  | PIsZero e -> eval env e = 0
  | PNonzero e -> eval env e <> 0
  | PTestBit (x, k) -> (eval env x lsr eval env k) land 1 = 1

(* Leaves in order; [par] collects, for every parallel loop instance, the data qubits of each trip. *)
let rec run env par acc p =
  match p with
  | Nop -> acc
  | App (x, y) -> run env par (run env par acc x) y
  | ForRange (v, lo, hi, b) ->
      let lo = eval env lo and hi = eval env hi in
      let parallel = String.length v > 5 && String.sub v (String.length v - 5) 5 = "__par" in
      let acc = ref acc and trips = ref [] in
      for x = lo to hi - 1 do
        let before = !acc in
        acc := run ((v, x) :: env) par !acc b;
        if parallel then begin
          let rec take l n = if n = 0 then [] else match l with h :: t -> h :: take t (n - 1) | [] -> [] in
          let fresh = take !acc (List.length !acc - List.length before) in
          trips :=
            List.concat_map
              (fun ev ->
                ev |> String.split_on_char ' '
                |> List.filter (fun w -> String.length w > 2 && String.sub w 1 2 = "q["))
              fresh
            :: !trips
        end
      done;
      if parallel then par := !trips :: !par;
      !acc
  | Ite (pr, x, y) -> run env par acc (if pred env pr then x else y)
  | Cond (c, b) -> run env par (("when " ^ site env c) :: acc) b
  | MeasP (fs, d) -> ("meas " ^ String.concat " " (List.map (factor env) fs) ^ " -> " ^ site env d) :: acc
  | FrameP fs -> ("frame " ^ String.concat " " (List.map (factor env) fs)) :: acc
  | PrepMagic (_, e) -> Printf.sprintf "prep anc[%d]" (eval env e) :: acc
  | ParityC (v, n, src, mask, dst) ->
      let terms =
        List.init (eval env n) (fun x ->
            let env = (v, x) :: env in
            if pred env mask then [ site env src ] else [])
        |> List.concat
      in
      ("parity " ^ site env dst ^ " <- " ^ String.concat "," terms) :: acc
  | _ -> failwith "leaf outside the test's language"

let leaves env p =
  let par = ref [] in
  let l = run env par [] p in
  (List.sort compare l, !par)

let disjoint_trips trips =
  let all = List.concat_map (fun t -> List.sort_uniq compare t) trips in
  List.length all = List.length (List.sort_uniq compare all)

let file body = { empty_file with gadgets = [ { gname = "g"; gparams = []; gbody = body } ] }

let rewrite body =
  let f, r = Grid_layers.apply (file body) in
  ((List.hd f.gadgets).gbody, r)

let () =
  let base = [ ("pL", 0); ("pH", 100); ("W", 5); ("cb", 1000); ("tOff", 3) ] in
  List.iter
    (fun (rows, cols) ->
      List.iter
        (fun parity ->
          let name = Printf.sprintf "%dx%d parity=%b" rows cols parity in
          (* literal sizes *)
          let g = grid ~rows:(Lit rows) ~cols:(Lit cols) ~parity in
          let g', r = rewrite g in
          check (name ^ " rewritten") (r.grids = 1);
          let before, _ = leaves base g and after, par = leaves base g' in
          check (name ^ " same operations") (before = after);
          check (name ^ " parallel trips disjoint") (List.for_all disjoint_trips par);
          check (name ^ " has parallel loops") (par <> []);
          (* symbolic sizes, bound at run time *)
          let s = grid ~rows:(Var "R") ~cols:(Var "S") ~parity in
          let s', r = rewrite s in
          let env = ("R", rows) :: ("S", cols) :: base in
          check (name ^ " symbolic rewritten") (r.grids = 1);
          let before, _ = leaves env s and after, par = leaves env s' in
          check (name ^ " symbolic same operations") (before = after);
          check (name ^ " symbolic parallel trips disjoint") (List.for_all disjoint_trips par))
        [ false; true ])
    [ (1, 1); (1, 4); (4, 1); (2, 4); (4, 4); (4, 8); (8, 4); (3, 5); (5, 3); (4, 32); (32, 32) ];
  (* Table-guarded trips: the same pairs, each under its own table bit. *)
  List.iter
    (fun (rows, cols) ->
      let name = Printf.sprintf "%dx%d table-guarded" rows cols in
      let g = table_grid ~rows:(Lit rows) ~cols:(Lit cols) in
      let g', r = rewrite g in
      check (name ^ " rewritten") (r.grids = 1);
      let before, _ = leaves base g and after, par = leaves base g' in
      check (name ^ " same operations") (before = after);
      check
        (name ^ " some trip runs and some does not")
        (before <> []
        && List.length before
           < List.length (fst (leaves base (grid ~rows:(Lit rows) ~cols:(Lit cols) ~parity:false))));
      check (name ^ " parallel trips disjoint") (List.for_all disjoint_trips par);
      let s = table_grid ~rows:(Var "R") ~cols:(Var "S") in
      let s', r = rewrite s in
      let env = ("R", rows) :: ("S", cols) :: base in
      check (name ^ " symbolic rewritten") (r.grids = 1);
      let before, _ = leaves env s and after, par = leaves env s' in
      check (name ^ " symbolic same operations") (before = after);
      check (name ^ " symbolic parallel trips disjoint") (List.for_all disjoint_trips par))
    [ (2, 2); (4, 4); (2, 4); (4, 2); (3, 5); (8, 8) ];
  (* Refusals: the nest is kept, with a reason. *)
  let not_diagonal =
    ForRange
      ( "a",
        Lit 0,
        Lit 2,
        ForRange
          ("b", Lit 0, Lit 2, FrameP [ { qubit = Add (Var "pL", Var "a"); kind = X; reg = Q; sel = None } ])
      )
  in
  let kept, r = rewrite not_diagonal in
  check "X frame kept" (kept = not_diagonal && r.grids = 0 && r.skipped <> []);
  let shared_record =
    ForRange
      ( "a",
        Lit 0,
        Lit 2,
        ForRange
          ( "b",
            Lit 0,
            Lit 2,
            App
              ( MeasP ([ q (Add (Var "pL", Var "a")) ], m (Add (Var "b", Mul (Var "a", Lit 2)))),
                Cond (m (Lit 0), FrameP [ q (Add (Var "pH", Var "b")) ]) ) ) )
  in
  let kept, r = rewrite shared_record in
  check "another trip's record kept" (kept = shared_record && r.grids = 0);
  let both =
    ForRange ("a", Lit 0, Lit 2, ForRange ("b", Lit 0, Lit 2, FrameP [ q (Add (Var "a", Var "b")) ]))
  in
  let kept, r = rewrite both in
  check "index naming both binders kept" (kept = both && r.grids = 0);
  if !failures = 0 then print_endline "grid layers: all checks passed"
  else (
    Printf.printf "grid layers: %d failures\n" !failures;
    exit 1)
