(* The pairs (i, j) of two rows of numbers by how far last.(i) lies beyond first.(j), farthest first. *)

(* Visits the pairs with last.(i) - first.(j) > [above ()], in decreasing order of that difference; a visit may raise
   [above ()], so most pairs need not be reached.  One entry for each i, its farthest j not visited, in a heap: the sorted
   list of every pair would take gigabytes for a loop body of thousands of items. *)
let iter ~(last : int array) ~(first : int array) ~(above : unit -> int) (visit : int -> int -> unit) : unit =
  let sorted n compare =
    let order = Array.init n Fun.id in
    Array.stable_sort compare order;
    order
  in
  let rows = sorted (Array.length last) (fun a b -> compare last.(b) last.(a)) in
  let columns = sorted (Array.length first) (fun a b -> compare first.(a) first.(b)) in
  let next = Array.map (fun _ -> 0) rows in
  let difference r =
    if next.(r) = Array.length columns then min_int else last.(rows.(r)) - first.(columns.(next.(r)))
  in
  let value = Array.mapi (fun r _ -> difference r) rows in
  (* the rows in decreasing order of their last are a heap already *)
  let heap = Array.mapi (fun r _ -> r) rows in
  let rec sink at =
    let larger child best =
      if child < Array.length heap && value.(heap.(child)) > value.(heap.(best)) then child else best
    in
    let best = larger ((2 * at) + 2) (larger ((2 * at) + 1) at) in
    if best <> at then begin
      let r = heap.(at) in
      heap.(at) <- heap.(best);
      heap.(best) <- r;
      sink best
    end
  in
  while heap <> [||] && value.(heap.(0)) > above () do
    let r = heap.(0) in
    visit rows.(r) columns.(next.(r));
    next.(r) <- next.(r) + 1;
    value.(r) <- difference r;
    sink 0
  done
