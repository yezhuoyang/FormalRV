(* The prices of a layer: one duration for each primitive the layer names. *)

open Layer_messages

(* [index] gives the service number of a primitive, by which its events are marked; number 0 takes no time. *)
type t = { contract : Event_services.contract; index : string -> int }

let make (services : Runtime_spec.services) names =
  let declared name = List.exists (fun (s : Runtime_spec.service) -> s.sname = name) services.services in
  List.iter
    (fun (s : Runtime_spec.service) ->
      if not (List.mem s.sname names) then fail ("this layer prices no service " ^ s.sname))
    services.services;
  let service name =
    if declared name then Runtime_spec.event_service services name
    else fail ("services " ^ services.label ^ " declare no " ^ name)
  in
  let priced = Array.of_list (Event_services.ideal :: List.map service names) in
  let contract = { Event_services.tick_ns = services.tick_ns; services = priced } in
  Event_services.validate contract;
  let index name =
    let rec from i = if priced.(i).name = name then i else from (i + 1) in
    from 1
  in
  { contract; index }

let name prices service = prices.contract.services.(service).name
let ticks prices name = prices.contract.services.(prices.index name).ticks

let durations prices (events : Prog_events.event array) =
  Array.map (fun (e : Prog_events.event) -> prices.contract.services.(e.service).ticks) events
