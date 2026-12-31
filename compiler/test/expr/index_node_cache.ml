open Formalrv_compile
open Gexpr

let check label condition = if not condition then failwith ("index node cache: " ^ label)
let key_equal a b = a == b || match (a, b) with Lit x, Lit y -> x = y | Var x, Var y -> x = y | _ -> false

module Old = Hashtbl.Make (struct
  type t = idx

  let equal = key_equal
  let hash = Hashtbl.hash
end)

let largest_hash_group hash terms =
  let buckets = Hashtbl.create 128 in
  List.iter
    (fun e ->
      let k = hash e in
      Hashtbl.replace buckets k (1 + Option.value ~default:0 (Hashtbl.find_opt buckets k)))
    terms;
  Hashtbl.fold (fun _ size largest -> max size largest) buckets 0

let rec literal_mentions name = function
  | Lit _ -> false
  | Var n -> n = name
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      literal_mentions name a || literal_mentions name b
  | Arr (_, a) | TableMax (_, a) -> literal_mentions name a
  | e -> no_index_image e

let () =
  (* The default bounded hash exhausts its node budget before the last offset.
     The prefix is a shared DAG, so its expanded size is intentionally large. *)
  let rec clock depth =
    if depth = 0 then Var "clock"
    else
      let previous = clock (depth - 1) in
      Add (previous, Mul (previous, Lit 3))
  in
  let shared = clock 8 in
  let rec nest depth e = if depth = 0 then e else Add (shared, nest (depth - 1) e) in
  let terms = List.init 4096 (fun n -> Add (shared, nest 5 (Lit n))) in
  let before = largest_hash_group Hashtbl.hash terms in
  let after = largest_hash_group index_node_hash terms in
  check "fixture no longer exercises the old collision" (before = 4096);
  check "distinct offsets still saturate one bucket" (after <= 4);
  let pairs = List.map (fun term -> (shared, term)) terms in
  let pair_before = largest_hash_group Hashtbl.hash pairs in
  let pair_after = largest_hash_group index_pair_hash pairs in
  check "pair fixture missed old collision" (pair_before = 4096);
  check "pair offsets still saturate one bucket" (pair_after <= 4);
  let pair_cache = IndexPairs.create 128 in
  List.iteri (fun i pair -> IndexPairs.add pair_cache pair i) pairs;
  Gc.full_major ();
  Gc.compact ();
  List.iteri (fun i pair -> check "pair cache changed exact key" (IndexPairs.find pair_cache pair = i)) pairs;
  let original = Old.create 128 and current = IndexNodes.create 128 in
  List.iteri
    (fun i term ->
      Old.add original term i;
      IndexNodes.add current term i)
    terms;
  Gc.full_major ();
  Gc.compact ();
  List.iteri
    (fun i term ->
      check "old/new exact cache value" (Old.find original term = i && IndexNodes.find current term = i);
      let copy = Marshal.from_string (Marshal.to_string term []) 0 in
      check "independently allocated composite was conflated"
        (Old.find_opt original copy = None && IndexNodes.find_opt current copy = None))
    terms;
  let leaf = Var (Bytes.to_string (Bytes.of_string "separate-leaf")) in
  IndexNodes.add current leaf 7000;
  check "equal leaves lost" (IndexNodes.find current (Var "separate-leaf") = 7000);
  let constructors a b =
    [
      Add (a, b);
      Sub (a, b);
      Mul (a, b);
      Div (a, b);
      Mod (a, b);
      Pow (a, b);
      Arr ("table", a);
      TableMax ("table", b);
    ]
  in
  let atoms = [ Lit 0; Lit 3; Var "v"; Var "clock"; Arr ("v", Var "clock") ] in
  let small = atoms @ List.concat_map (fun a -> List.concat_map (constructors a) atoms) atoms in
  List.iter
    (fun a ->
      List.iter
        (fun b -> check "DAG equality differs from exact structural oracle" (equal_shared a b = (a = b)))
        small)
    small;
  List.iter
    (fun term ->
      let copy = Marshal.from_string (Marshal.to_string term []) 0 in
      check "DAG equality lost an independently allocated copy" (equal_shared term copy))
    small;
  let checks = ref 0 in
  List.iter
    (fun name ->
      let shared_test = mention_test name in
      List.iter
        (fun term ->
          let expected = literal_mentions name term in
          check "occurrence answer differs from literal traversal"
            (mentions name term = expected && shared_test term = expected);
          incr checks)
        small)
    [ "v"; "clock"; "absent"; "table" ];
  check "unexpected outer occurrence cache" (!active_mentions = None);
  with_physical_fold_cache (fun () ->
      let owner = Option.get !active_mentions in
      List.iter
        (fun name ->
          List.iter
            (fun term -> check "scoped occurrence answer" (mentions name term = literal_mentions name term))
            small)
        [ "v"; "clock"; "absent"; "table" ];
      check "cache not shared by repeated queries" (Hashtbl.length owner = 4);
      let previous = IndexNodes.length (Hashtbl.find owner "absent") in
      List.iter (fun term -> check "cached absent answer" (not (mentions "absent" term))) small;
      check "repeated queries duplicated nodes" (IndexNodes.length (Hashtbl.find owner "absent") = previous);
      (try
         with_physical_fold_cache (fun () ->
             check "nested scope did not inherit pure answers" (Option.get !active_mentions == owner);
             check "variable key mixed" (mentions "v" (Var "v") && not (mentions "absent" (Var "v")));
             raise Exit)
       with Exit -> ());
      check "exception lost cache owner" (Option.get !active_mentions == owner);
      for i = 0 to 70 do
        let name = "variable" ^ string_of_int i in
        check "turnover answer" (mentions name (Var name) && not (mentions name (Lit i)))
      done;
      check "variable cache budget" (Hashtbl.length owner <= 32));
  check "occurrence cache escaped owner" (!active_mentions = None);
  Printf.printf
    "index node cache: %d exact occurrence controls; %d entries survive GC; largest hash group %d -> %d\n%!"
    !checks (List.length terms) before after;
  Printf.printf "index pairs: %d entries survive GC; largest hash group %d -> %d\n%!" (List.length pairs)
    pair_before pair_after
