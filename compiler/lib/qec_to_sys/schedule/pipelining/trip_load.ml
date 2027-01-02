(* What the trips of a placed loop body take of the machine, one alone and those that overlap. *)

module M = Sysc_machine
open Service_load
open Packed_items
open Conflicts

(* A load: its start, its length, the services it takes and the change of live ancillas at its start *)
type load = int * int * int array * int

(* An item's loads: its decoders from its window's start, which may lie before the item (`item_lead`) *)
let item_loads (it : item) (t : int) (dur : int) (d : int array) (dl : int) : load list =
  let lead = if d.(2) > 0 then item_lead it else 0 in
  if lead = 0 then [ (t, dur, d, dl) ]
  else
    let decoders, rest = decoder_part d in
    [ (t - lead, dur + lead, decoders, 0); (t, dur, rest, dl) ]

(* No more trips than the loop has (its literal [count]), as the VM counts them *)
let within_count (count : int option) (trips : int) : int =
  match count with Some c when c >= 1 -> min c trips | _ -> trips

(* The trips started [p] apart that run at once, a trip as wide as from its earliest decode window *)
let in_flight ?count (seg : placed list) ~(span : int) (p : int) : int =
  within_count count (Integers.ceil_div (span + seg_lead seg) p)

(* The loads of one trip, the maintenance of each patch it holds with them (`reserve-maintenance`) *)
let trip_loads (seg : placed list) (span : int) : load list =
  let patches =
    match !patch_maintenance with
    | None -> []
    | Some (block, load) ->
        let held, _, _ =
          Patch_holds.request_holds ~block ~load span (List.map (fun x -> (x.p_item, x.p_t)) seg)
        in
        held
  in
  List.concat_map (fun x -> item_loads x.p_item x.p_t x.p_dur x.p_d x.p_dl) seg @ patches

(* The loads of the trips at 0, [p], 2 [p], ... up to the first that no longer meets the trip at 0.  One trip alone is
   `trip_loads`, not two trips a span apart: those overlap through their decode windows, and superposed they would make
   one cell decode's peak ten decoders (Gidney2025's `gLoop1`: its 289 cell decodes 2,197 ns apart instead of 22). *)
let superposed ?count (seg : placed list) (p : int) (span : int) : load list =
  let trips = within_count count (in_flight seg ~span p + 1) in
  let one = trip_loads seg span in
  List.concat (List.init trips (fun k -> List.map (fun (t, dur, d, dl) -> (t + (k * p), dur, d, dl)) one))

let highest changes : int = snd (levels changes)

(* The peak of every service *)
let service_peaks (loads : load list) : int array =
  Array.init M.n_services (fun i ->
      highest
        (List.concat_map
           (fun (t, dur, d, _) -> if dur > 0 && d.(i) > 0 then [ (t, d.(i)); (t + dur, -d.(i)) ] else [])
           loads))

let ancilla_changes (loads : load list) : (int * int) list =
  List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) loads

(* The most ancillas live at once *)
let live_peak (loads : load list) : int = highest (ancilla_changes loads)

(* Do the loads fit every service and the budget of private ancillas? *)
let fit (cap : int array) ~(budget : int option) (loads : load list) : bool =
  Array.for_all2 ( <= ) (service_peaks loads) cap
  && match budget with None -> true | Some b -> ancilla_changes loads = [] || live_peak loads <= b

(* The most trips whose peaks together are within every service (max_int: no service bounds them) *)
let most_within (cap : int array) (peaks : int array) : int =
  let most = ref max_int in
  Array.iteri (fun i peak -> if peak > 0 && cap.(i) < max_int then most := min !most (cap.(i) / peak)) peaks;
  !most

(* `derive-contracts`: one trip's peaks with every call and packed loop at its printed peaks.  The maintenance of the
   patches a trip holds is not in them: a printed contract adds the load of the most patch blocks the unit holds, once
   (Sysc, C1 `services`). *)
let printed_peaks (seg : placed list) : int array =
  let printed x = if x.p_dur = 0 then x.p_d else item_printed x.p_item x.p_d in
  service_peaks (List.concat_map (fun x -> item_loads x.p_item x.p_t x.p_dur (printed x) x.p_dl) seg)

(* The most patch qubits one trip holds at once *)
let patch_peak (seg : placed list) : int option =
  Option.map fst (patch_sweep (List.map (fun x -> (x.p_item, x.p_t, x.p_dur)) seg))
