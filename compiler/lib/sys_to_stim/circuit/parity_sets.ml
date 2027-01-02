(* Sets of records under parity, as sorted lists: a record counted twice cancels. *)

(* the elements that occur an odd number of times, in order *)
let odd (l : int list) : int list =
  let t = Hashtbl.create 16 in
  List.iter (fun r -> Hashtbl.replace t r (not (Option.value ~default:false (Hashtbl.find_opt t r)))) l;
  List.sort compare (Hashtbl.fold (fun r odd acc -> if odd then r :: acc else acc) t [])

(* the sum of two sets *)
let add (a : int list) (b : int list) : int list =
  let rec merge acc a b =
    match (a, b) with
    | [], rest | rest, [] -> List.rev_append acc rest
    | x :: a', y :: b' ->
        if x = y then merge acc a' b' else if x < y then merge (x :: acc) a' b else merge (y :: acc) a b'
  in
  merge [] a b

let latest (l : int list) : int = List.fold_left max (-1) l
let earliest (l : int list) : int = List.fold_left min max_int l
