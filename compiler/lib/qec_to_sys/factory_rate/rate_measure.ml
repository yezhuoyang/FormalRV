(* What a piece of a listing asks of the factories, and how pieces combine. *)

type t = {
  states : float;  (** states it requests *)
  factory_ns : float;  (** the factory time they cost *)
  rate : float;  (** factories that must run at once to keep up with it *)
  span : float;  (** ns *)
  behind : float;  (** states that production falls behind by *)
}

let zero = { states = 0.; factory_ns = 0.; rate = 0.; span = 0.; behind = 0. }
let request ~(latency : float) : t = { zero with states = 1.; factory_ns = latency }

(* The most of each. *)
let heaviest (a : t) (b : t) : t =
  {
    states = max a.states b.states;
    factory_ns = max a.factory_ns b.factory_ns;
    rate = max a.rate b.rate;
    span = max a.span b.span;
    behind = max a.behind b.behind;
  }

(* Pieces at their starts: the rate is the most that overlap. *)
let together (pieces : (float * t) list) : t =
  let sum f = List.fold_left (fun total (_, m) -> total +. f m) 0. pieces in
  let changes =
    List.concat_map
      (fun (start, m) -> if m.rate > 0. then [ (start, m.rate); (start +. m.span, -.m.rate) ] else [])
      pieces
  in
  (* at one time the pieces that start come before those that end *)
  let in_order = List.sort (fun (a, x) (b, y) -> compare (a, y) (b, x)) changes in
  let most, _ =
    List.fold_left
      (fun (most, now) (_, change) ->
        let now = now +. change in
        (max most now, now))
      (0., 0.) in_order
  in
  {
    states = sum (fun m -> m.states);
    factory_ns = sum (fun m -> m.factory_ns);
    rate = most;
    span = List.fold_left (fun last (start, m) -> max last (start +. m.span)) 0. pieces;
    behind = sum (fun m -> m.behind);
  }

(* [trips] trips like [trip], one every [pitch] ns, or one after another when [serial]. *)
let repeated ~(trips : float) ~(pitch : float) ~(serial : bool) (trip : t) : t =
  let span = ((trips -. 1.) *. pitch) +. trip.span in
  let pitch = if serial then max pitch trip.span else pitch in
  let sustained =
    if pitch > 0. then trip.factory_ns /. pitch
    else if trip.span > 0. then trips *. trip.factory_ns /. trip.span
    else 0.
  in
  let overlapping = if pitch > 0. then ceil (trip.span /. pitch) else trips in
  {
    states = trips *. trip.states;
    factory_ns = trips *. trip.factory_ns;
    rate = max sustained (trip.rate *. overlapping);
    span;
    behind = trips *. trip.behind;
  }
