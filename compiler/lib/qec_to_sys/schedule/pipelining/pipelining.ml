(* The pitch at which the trips of a loop overlap. *)

open Gexpr
open Service_demand
open Span_bounds
open Loop_windows
open Conflicts

(* What the pipeliner found: the pitch, whether no two trips conflict at any distance, and what the machine lets run at
   once *)
type piped = { pitch : int; free : bool; flight : Flight_limits.t }

(* The most items of a loop's body the pipeliner takes.  It compares the items of two trips pair by pair, so its work
   grows with the square of this number; a body above it keeps one trip after another.  Optimization `wide-loops` (off
   unless named) raises it from 256 to 1,024: the AND of Gidney2025's power product is 496 items (a magic state, three
   merges with their rounds and decodes, the corrections), and its trips, which wait 150 us each for a state of their own,
   otherwise run one after another. *)
let wide_loops = ref false
let pipeline_items () = if !wide_loops then 1024 else 256

(* The least pitch, from [pitch] on, at which no two trips that overlap conflict *)
let rec without_conflict pairs ~(span : int) (pitch : int) : int =
  let distances = List.init (max 0 (Integers.ceil_div span pitch - 1)) succ in
  let wider =
    List.fold_left (fun p d -> max p (Integers.ceil_div (Trip_pairs.need pairs d) d)) pitch distances
  in
  if wider = pitch then pitch else without_conflict pairs ~span wider

(* The pitch the search starts from.  At most 64 distances between conflicting trips are examined (4,096 in a tiny body).
   When no two trips conflict, at most 512 trips are superposed, or 8,192 / n in a body of a few items: the superposition
   is checked copy by copy. *)
let least_pitch pairs ~(free : bool) ~(items : int) (span : int) : int =
  if free then max 1 (Integers.ceil_div span (max 512 (8192 / items)))
  else
    let distances = if items <= 4 then 4096 else 64 in
    max (max 1 (Integers.ceil_div span distances)) (Trip_pairs.need pairs 1)

(* The least pitch from [pitch] on that [fits]: coarse steps, then a bisection between the last pitch that did not fit and
   the first that did (more overlap only adds load).  None once the trips are [serial]. *)
let least_fitting ~fits ~serial ~settle ~(step : int) (pitch : int) : int option =
  let rec bisect low high =
    if high - low <= 1 then high
    else
      let middle = settle ((low + high) / 2) in
      if middle >= high then high else if fits middle then bisect low middle else bisect middle high
  in
  let rec search last pitch =
    if serial pitch then None
    else if fits pitch then Some (match last with Some low -> bisect low pitch | None -> pitch)
    else search (Some pitch) (settle (pitch + step))
  in
  search None pitch

(* SYSC_PROFILE: a loop whose pitch search took over 10 s *)
let report_slow (v : string) (items : int) (span : int) pairs (search : unit -> int) : int =
  let start = Unix.gettimeofday () in
  let pitch = search () in
  let seconds = Unix.gettimeofday () -. start in
  if seconds > 10.0 && Sys.getenv_opt "SYSC_PROFILE" = Some "1" then begin
    let distances, meeting = Trip_pairs.examined pairs in
    Printf.eprintf
      "[sysc]     pipeline %s: %d items, span %d, pitch %d, %d distances examined, %d suspect pairs, %.1f s\n\
       %!"
      v items span pitch distances meeting seconds
  end;
  pitch

(* The pitch of the loop `for v in lo..hi` whose body was placed as [seg], [span] ns long; None: one trip after
   another. *)
let pipeline ctx ~(budget : int option) (v : string) (lo : idx) (hi : idx) (seg : placed list) (span : int) :
    piped option =
  let items = List.length seg in
  let holds_ancillas = List.fold_left (fun a x -> a + x.p_dl) 0 seg <> 0 in
  if items = 0 || items > pipeline_items () || span <= 1 || holds_ancillas then None
  else begin
    let pairs = Trip_pairs.make ctx { v; lo; hi } seg in
    let free =
      !Service_load.frames_only_loop || Expand_checks.trips_independent v || Trip_pairs.all_apart pairs
    in
    (* `adaptive-pitch`: trips that conflict at no distance overlap at most ceil(width/P) at any instant, each within its
       peak, which `Flight_limits.widen` keeps within every service and the budget: no copies, so no least pitch *)
    let closed_form = !adaptive_pitch && free in
    let settle pitch = if free then pitch else without_conflict pairs ~span pitch in
    let first =
      report_slow v items span pairs @@ fun () ->
      if closed_form then 1 else settle (least_pitch pairs ~free ~items span)
    in
    let flight = Flight_limits.make ctx ~budget ~count:(lit (count_bound lo hi)) seg span in
    let pitch = Flight_limits.widen flight first and serial = Flight_limits.serial flight in
    let found =
      if closed_form then if serial pitch then None else Some pitch
      else least_fitting ~fits:(Flight_limits.fit flight) ~serial ~settle ~step:(max 1 (span / 64)) pitch
    in
    Option.map (fun pitch -> { pitch; free; flight }) found
  end

let reset () = wide_loops := false
