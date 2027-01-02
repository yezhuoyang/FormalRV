(* Sparse vectors over the new checks of all slots: (slot, bits) sorted by slot, no all-zero bits. *)

open Surgery_algebra

type t = (int * Bytes.t) list

let first (v : t) =
  match v with [] -> None | (slot, b) :: _ -> Option.map (fun i -> (slot, i)) (first_one b)

let rec xor (a : t) (b : t) : t =
  match (a, b) with
  | [], r | r, [] -> r
  | ((sa, _) as x) :: ra, (sb, _) :: _ when sa < sb -> x :: xor ra b
  | (sa, _) :: _, ((sb, _) as y) :: rb when sb < sa -> y :: xor a rb
  | (slot, x) :: ra, (_, y) :: rb ->
      let sum = Bytes.copy x in
      xor_into sum y;
      if first_one sum <> None then (slot, sum) :: xor ra rb else xor ra rb

(* The first set position at or after (slot, i). *)
let rec next (v : t) (slot, i) =
  match v with
  | [] -> None
  | (s, _) :: rest when s < slot -> next rest (slot, i)
  | (s, b) :: rest -> (
      match first_from b (if s = slot then i else 0) with Some j -> Some (s, j) | None -> next rest (slot, i))

(* A growing basis whose rows lead at distinct positions; [reduce] clears every leading position of a vector in
   one forward scan (the row leading at p changes no position before p). *)
type echelon = { reduce : t -> t; add : t -> unit }

let echelon () : echelon =
  let lead = Hashtbl.create 64 in
  let reduce v =
    let rec go v from =
      match next v from with
      | None -> v
      | Some ((slot, i) as at) ->
          let v = match Hashtbl.find_opt lead at with Some row -> xor v row | None -> v in
          go v (slot, i + 1)
    in
    go v (min_int, 0)
  in
  let add v =
    let v = reduce v in
    Option.iter (fun at -> Hashtbl.replace lead at v) (first v)
  in
  { reduce; add }
