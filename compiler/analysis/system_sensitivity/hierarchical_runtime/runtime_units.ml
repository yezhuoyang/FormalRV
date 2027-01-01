(* The units of a stage and their durations under a contract. *)

open Formalrv_compile

let fail s = invalid_arg ("layer runtime: " ^ s)

(* The layer's contract: one duration per named primitive. *)
let pure_contract (s : Runtime_spec.services) names =
  List.iter
    (fun (x : Runtime_spec.service) ->
      if not (List.mem x.sname names) then fail ("this layer prices no service " ^ x.sname))
    s.services;
  let services =
    Array.of_list
      (Event_services.ideal
      :: List.map
           (fun n ->
             if List.exists (fun (x : Runtime_spec.service) -> x.sname = n) s.services then
               Runtime_spec.event_service s n
             else fail ("services " ^ s.label ^ " declare no " ^ n))
           names)
  in
  let contract = { Event_services.tick_ns = s.tick_ns; services } in
  Event_services.validate contract;
  let index n =
    let rec go i = if services.(i).name = n then i else go (i + 1) in
    go 1
  in
  (contract, index)

(* FORMALRV_HRS_TRACE=1: one line per extracted unit (label, events, cpu). *)
let trace = Sys.getenv_opt "FORMALRV_HRS_TRACE" = Some "1"
let traced label n = if trace then Printf.eprintf "unit %s: %d events at %.1f cpu-s\n%!" label n (Sys.time ())
let id_charge iid = [ { Walk_costs.tag = Unit_keys.id_tag; count = Gexpr.Lit iid } ]

let durations (contract : Event_services.contract) (events : Prog_events.event array) =
  Array.map (fun (e : Prog_events.event) -> contract.services.(e.service).ticks) events

(* Plans can fail on a unit too large for one event list: decompose and retry.
   A run too large walks one more loop level of its owner ([split] holds the
   depth), up to [max_split]. *)
let rec with_decomposition ?seen ?(decompose = []) ?(split = []) ~max_split attempt =
  Option.iter (fun s -> s := (decompose, split)) seen;
  match attempt ~decompose ~split with
  | r -> (r, List.rev decompose)
  | exception (Prog_plan.Unit_too_large n | Qppm_plan.Unit_too_large n) when String.contains n '#' ->
      let owner = String.sub n 0 (String.index n '#') in
      let depth = 1 + Option.value ~default:0 (List.assoc_opt owner split) in
      if depth > max_split then fail ("a loop-free run is too large in " ^ owner);
      Printf.eprintf "run %s is larger than one unit; %d loop level(s) of %s are walked\n%!" n depth owner;
      with_decomposition ?seen ~decompose
        ~split:((owner, depth) :: List.remove_assoc owner split)
        ~max_split attempt
  | exception (Prog_plan.Unit_too_large n | Qppm_plan.Unit_too_large n | Qec_plan.Unit_too_large n)
    when not (List.mem n decompose) ->
      Printf.eprintf "unit %s is larger than one unit; its loops and calls become units\n%!" n;
      with_decomposition ?seen ~decompose:(n :: decompose) ~split ~max_split attempt

(* A decomposition plans again from the start: the units of whole gadgets
   extracted before stay valid (the same gadget and arguments have the same
   events); the runs of statements are numbered anew, so they are dropped. *)
(* A registered unit's key: the unit and its argument slots, with a hash of all of it in front.
   The polymorphic hash reads only the first few values, and the slots of one segment's calls
   agree there (the program's parameters come first, the loop's values later), so under it every
   call of a loop falls in one bucket and each lookup compares it with every earlier call: Pinnacle's
   QEC planning is then quadratic in its 10^5 segment calls. The hash in front changes neither the
   keys nor their equality. *)
let unit_key k = (Hashtbl.hash_param 256 1024 k, k)

let keep_gadget_units (registered : (int * ('k * 'a), int) Hashtbl.t) ~(is_run : 'k -> bool) =
  Hashtbl.filter_map_inplace (fun (_, (k, _)) v -> if is_run k then None else Some v) registered
