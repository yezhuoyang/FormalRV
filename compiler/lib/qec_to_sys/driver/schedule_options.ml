(* The scheduler's options, set before P6 and before a round helper is compiled alone. *)

open Compile_options
open Compile_job
open Sysc_ir

let set ({ opts; machine; maintain; derive; _ } : t) =
  (* pack-calls: the profile the VM reserves for each authored contract *)
  Footprints.pack_calls := List.mem "pack-calls" opts;
  Loop_windows.pipeline_loops := List.mem "pipeline-loops" opts;
  Loop_windows.pack_loops := List.mem "pack-loops" opts;
  Loop_clocks.trip_clocks := List.mem "trip-clocks" opts;
  Loop_clocks.set_bits := List.mem "set-bits" opts;
  Footprints.merge_maintenance := List.mem "merge-maintenance" opts;
  if !Loop_clocks.set_bits then
    List.iter (fun (t, a) -> Hashtbl.replace Loop_clocks.point_tables t a) !Parameter_point.point_tables;
  Loop_clocks.dyadic_clocks := List.mem "dyadic-clocks" opts;
  Span_bounds.min_arms := List.mem "min-arms" opts;
  Pipelining.reuse_instances := List.mem "reuse-instances" opts;
  Service_demand.derive_decoders := List.mem "derive-decoders" opts || (derive && maintain);
  (* `derive-contracts`: the contract declares the round's routing, and it is charged *)
  Service_demand.maintenance_routing := derive;
  Footprints.actual_services := List.mem "actual-services" opts || derive;
  Service_load.recursion_share := List.mem "recursion-share" opts;
  Service_load.late_items := List.mem "late-items" opts;
  Service_load.late_holders := List.mem "late-holders" opts;
  Address_separation.magic_in_apart := List.mem "magic-in-apart" opts;
  Service_load.late_requests := List.mem "late-requests" opts;
  Service_load.frame_layers := List.mem "frame-layers" opts;
  Service_load.prompt_releases := List.mem "prompt-releases" opts;
  Packed_items.memory_tails := List.mem "memory-tails" opts;
  Service_load.late_prep := List.mem "late-prep" opts;
  Service_demand.software_frames := List.mem "software-frames" opts;
  Service_load.patch_loads := List.mem "patch-loads" opts;
  Pipelining.wide_loops := List.mem "wide-loops" opts;
  Loop_windows.guard_windows := List.mem "guard-windows" opts;
  Loop_windows.guard_cuts := List.mem "guard-cuts" opts;
  Loop_windows.case_windows := List.mem "case-windows" opts;
  Loop_windows.call_windows := List.mem "call-windows" opts;
  Footprints.spacelike_trips := List.mem "spacelike-trips" opts;
  Loop_clocks.exact_clocks := List.mem "exact-clocks" opts;
  Span_bounds.bit_slots := List.mem "bit-slots" opts;
  Dependences.parity_hulls := List.mem "parity-hulls" opts;
  Loop_clocks.level_clocks := List.mem "level-clocks" opts;
  Operation_keys.monus_keys := List.mem "monus-keys" opts;
  Footprints.yield_decodes := List.mem "yield-decodes" opts;
  Loop_windows.adaptive_cap := least adaptive_cap_of opts;
  Loop_windows.adaptive_pitch := List.mem "adaptive-pitch" opts || !Loop_windows.adaptive_cap < max_int;
  Loop_windows.enclosing_loops := [];
  Loop_windows.trips_cap := least trips_cap_of opts;
  Loop_windows.independent_trips := List.mem "independent-trips" opts || !Loop_windows.trips_cap < max_int;
  Sysc_ir.closed_spans := List.mem "closed-spans" opts;
  Declared_spans.point_ends := List.mem "point-ends" opts;
  Footprints.coarse_footprints := List.mem "coarse-footprints" opts;
  Footprints.split_hulls := List.mem "split-hulls" opts;
  Footprints.printed_reservations := List.mem "printed-reservations" opts && derive;
  Footprints.bounded_peaks := List.mem "bounded-peaks" opts;
  Footprints.fp_limit_ref :=
    List.fold_left
      (fun acc o -> match cap_of "footprint-limit" o with Some k -> max acc k | None -> acc)
      4096 opts;
  Service_load.unit_share :=
    List.fold_left
      (fun acc o ->
        match String.split_on_char '=' o with
        | [ "unit-share"; k ] -> ( try max acc (int_of_string k) with _ -> acc)
        | _ -> acc)
      1 opts;
  Loop_windows.trip_conditions := [];
  Footprints.fp_guards := !Loop_windows.independent_trips;
  Derived_contract.derive_contracts := derive;
  Service_load.decoder_bw_bound := machine.Sysc_machine.decoder_bw

(* `derive-decoders` (given, or implied by `derive-contracts` under background maintenance)
   prints `decode_batch_rounds` in every maintenance contract, and only the machine's
   `decoder_window_rounds` bounds that batch: the VM refuses the field on a machine without it
   (MAINTENANCE_DECODE).  Refused here, before any pass runs, instead of compiling a listing
   that cannot be validated. *)
let check_decoder_window ({ opts; machine; maintain; derive; _ } : t) =
  if
    maintain
    && (derive || List.mem "derive-decoders" opts)
    && machine.Sysc_machine.decoder_window_rounds = None
  then
    refuse
      "%s needs the machine field `decoder_window_rounds` (the rounds of syndrome a decoder may buffer): it \
       prints `decode_batch_rounds` in the maintenance contracts, which only that field bounds, and the VM \
       refuses such a listing on a machine without it (MAINTENANCE_DECODE)"
      (if List.mem "derive-decoders" opts then "`derive-decoders`"
       else "`derive-contracts` under background maintenance")
