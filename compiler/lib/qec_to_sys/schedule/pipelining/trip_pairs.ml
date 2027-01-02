(* The items of a placed loop body that meet across two of its trips, and how far apart the trips start because of it. *)

open Gexpr
open Service_demand
open Dependences
open Schedule_profile
open Packed_items
open Loop_windows
open Conflicts

(* A packed call's or loop's release entry (zero duration) only carries its live count; its own entry holds its accesses
   over the whole window. *)
let is_release (x : placed) = x.p_dur = 0 && match x.p_item with SCall _ | SLoop _ -> true | SOp _ -> false

type t = {
  ctx : ctx;
  loop : Two_trips.loop;
  items : placed array;
  ends : int array;
  starts : int array;
      (** when each item starts against an earlier trip: a packed guard at the read of its selector
          (`selector_reads`). Otherwise a guard that conflicts with the earlier trip's guard would follow it
          at the body's length, its read inside the earlier body: trips that overlap by one read, which the
          trip check then has to compare. *)
  members : bool array array;
      (** the accesses of each item to its trip's member block of a family loop: the data accesses that move
          with the index (the only such data a family loop's body touches). Two trips' members are distinct
          blocks. *)
  meeting : Bitmat.t Lazy.t;
      (** the pairs of items not proved apart at every distance: no other pair conflicts at any one *)
  overlapping : bool Lazy.t;
      (** whether the items of one of them overlap in time if the trips start together *)
  needs : (int, int) Hashtbl.t;  (** `need` of the distances examined *)
}

let is_member members i p = p < Array.length members.(i) && members.(i).(p)
let accesses_at ctx loop later x = item_accesses ctx ~shift:(Two_trips.at loop later) x.p_item

let moving_data ctx loop x : bool array =
  let here = Array.of_list (accesses_at ctx loop (Lit 0) x) in
  let next = Array.of_list (accesses_at ctx loop (Lit 1) x) in
  Array.mapi (fun p (a : access) -> a.space = "data" && p < Array.length next && next.(p).sp <> a.sp) here

let meeting_pairs ctx loop items members =
  prof "pipeline all_free" @@ fun () ->
  Two_trips.(compared loop any_later) @@ fun () ->
  let first = prof "pipeline all_free base" (fun () -> Array.map (accesses_at ctx loop (Lit 0)) items) in
  let later =
    prof "pipeline all_free shifted" (fun () -> Array.map (accesses_at ctx loop Two_trips.any_later) items)
  in
  let skip i = is_release items.(i) in
  prof "pipeline all_free matrix" @@ fun () ->
  let member = is_member members in
  conflict_matrix ~member_a:member ~member_b:member ~skip_a:skip ~skip_b:skip first later

let make ctx (loop : Two_trips.loop) (seg : placed list) : t =
  let items = Array.of_list seg in
  let members =
    if Hashtbl.mem Expand_checks.family_binders loop.v then Array.map (moving_data ctx loop) items
    else Array.map (fun _ -> [||]) items
  in
  let read, _ = selector_reads (Array.map (fun x -> if is_release x then None else Some x.p_item) items) in
  let starts =
    Array.mapi (fun j x -> if read.(j) >= 0 then min x.p_t items.(read.(j)).p_t else x.p_t) items
  in
  let ends = Array.map (fun x -> x.p_end) items in
  let meeting = lazy (meeting_pairs ctx loop items members) in
  let overlapping =
    lazy
      (let meets i j start = Bitmat.get (Lazy.force meeting) i j && ends.(i) > start in
       let some_later i _ = Array.exists Fun.id (Array.mapi (meets i) starts) in
       Array.exists Fun.id (Array.mapi some_later items))
  in
  { ctx; loop; items; ends; starts; members; meeting; overlapping; needs = Hashtbl.create 8 }

(* No two trips conflict, at any distance. *)
let all_apart t : bool = not (Bitmat.any (Lazy.force t.meeting))

(* Item i of a trip and item j of the trip [d] after it, whose accesses are [a] and [b]: how long before the second trip
   the first must start, if that is more than [above], else [above].  A packed call's access (and, with `guard-windows`,
   a packed guard's) is used only within its port window. *)
let pair_needs t ~(above : int) (i, a) (j, b) : int =
  let x = t.items.(i) and y = t.items.(j) in
  let window x =
    match x.p_item with SCall pk -> Hashtbl.find_opt windows pk.pname | SLoop lp -> lp.lwin | SOp _ -> None
  in
  let most = t.ends.(i) - t.starts.(j) in
  let member = is_member t.members in
  match (window x, window y) with
  | None, None ->
      if conflict ~member_a:(member i) ~member_b:(member j) (Lazy.force a) (Lazy.force b) then most else above
  | x_window, y_window ->
      (* the windows' own bounds first (cheap), the overlap prover only for accesses that raise the need, and no more
         once it is the most this pair can give: a fan helper has thousands of accesses *)
      let close p =
        match x_window with Some w when p < Array.length w -> x.p_t + snd w.(p) | _ -> t.ends.(i)
      in
      (* a window that opens with its item opens where the item does: a guard at its read *)
      let opens q =
        match y_window with
        | Some w when q < Array.length w && fst w.(q) > 0 -> y.p_t + fst w.(q)
        | _ -> t.starts.(j)
      in
      let need = ref above in
      let exception Most in
      let compare_accesses p (a : access) q (b : access) =
        let gap = close p - opens q in
        if
          a.space = b.space && (a.write || b.write) && gap > !need
          && (not (member i p && member j q))
          && Address_separation.may_overlap a.sp b.sp
        then begin
          need := gap;
          if gap >= most then raise Most
        end
      in
      (try List.iteri (fun p x -> List.iteri (compare_accesses p x) (Lazy.force b)) (Lazy.force a)
       with Most -> ());
      !need

let conflict_need t (d : int) : int =
  prof "pipeline need" @@ fun () ->
  Two_trips.compared t.loop (Lit d) @@ fun () ->
  (* read only for the items of a pair that may meet *)
  let accesses later = Array.map (fun x -> lazy (accesses_at t.ctx t.loop (Lit later) x)) t.items in
  let first = accesses 0 and second = accesses d in
  let meeting = Lazy.force t.meeting and need = ref 0 in
  Ranked_pairs.iter ~last:t.ends ~first:t.starts
    ~above:(fun () -> !need)
    (fun i j ->
      if Bitmat.get meeting i j then need := pair_needs t ~above:!need (i, first.(i)) (j, second.(j)));
  !need

(* How long before the trip [d] after it a trip must start, so that no item of the two conflicts while both run (0: they
   may start together) *)
let need t (d : int) : int =
  match Hashtbl.find_opt t.needs d with
  | Some need -> need
  | None ->
      let need = if Lazy.force t.overlapping then conflict_need t d else 0 in
      Hashtbl.replace t.needs d need;
      need

(* The distances examined and the pairs that may meet, for a profile *)
let examined t : int * int =
  (Hashtbl.length t.needs, if Lazy.is_val t.meeting then Bitmat.count (Lazy.force t.meeting) else -1)
