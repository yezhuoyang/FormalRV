(* What a walk reports beside its costs: how much it did, and what a reader must know of the numbers. *)

open Walk_costs

type t = { stats : statistics; mutable notes : Names.t }

let note (t : t) (text : string) : unit = t.notes <- Names.add text t.notes

let always =
  [
    "Runtime guards reserve every guarded body, including mutually exclusive guards: an all-taken upper \
     envelope, not an observed path.";
    "Ordinary sequence/loop composition is serial; __par loops use maximum span and summed work under \
     unlimited parallel services.";
    "Cost interpretation does not validate requires, quantum semantics, placement, fault tolerance, or \
     finite machine admission.";
    "Work quantities are separate from span and need not sum to span in parallel regions or unresolved \
     branches.";
  ]

let create ~(unknown_tables : bool) : t =
  let stats =
    {
      calls_computed = 0;
      cache_hits = 0;
      loops_collapsed = 0;
      trips_visited = 0;
      parallel_loops = 0;
      unknown_branches = 0;
      charges_computed = 0;
      charge_cache_hits = 0;
    }
  in
  let t = { stats; notes = Names.of_list always } in
  if unknown_tables then
    note t
      "Unavailable-table predicates use branch envelopes; encoded zero-or-one mask loops use the shared \
       interval evaluator's unconditional upper bound, not an invented table value.";
  t
