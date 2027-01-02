(* The checks of the listing's text on some units only; `program` selects the program unit, which L1's rule for the
   callers of a fan checks too.

     SYSC_REPLAY_L1=a,b       L1: the helpers' gates
     SYSC_REPLAY_L2=a,b       L2: the work that the .qec demands
     SYSC_REPLAY_L2_EACH=1    with it: one unit at a time, each named before it runs (a unit that does not end shows as
                              the last)
     SYSC_REPLAY_L2_BUDGET=s  with that: each unit within s processor seconds (`Sysc_prove.deadline`); a unit over it is
                              reported not checked, with no verdict
     SYSC_REPLAY_L2B=a,b      L2b: the round blocks.  SYSC_L2B_ALL=1 prints every call that is not proved,
                              SYSC_L2B_TRACE=1 the operation it is not proved apart from
     SYSC_REPLAY_L3=a,b       L3: the record discipline *)

open Formalrv_compile
open Replayed_listing

(* [check] on the units that [switch] names, and whether it names any. *)
let on_units (l : t) ~(switch : string) (name : string) (check : string list -> string list) : bool =
  let run text =
    let only = units_named l text and all = all_units l in
    let lines, seconds =
      timed (fun () ->
          try Gexpr.with_physical_fold_cache (fun () -> check only)
          with Listing_walk.Refusal m -> [ "REFUSED: " ^ m ])
    in
    List.iter (fun line -> Printf.printf "%s: %s\n" name line) lines;
    (* an empty selection must not read as a pass *)
    let found = List.filter (fun u -> List.mem u all) only in
    if found = [] then begin
      Printf.printf "%s: NO UNIT SELECTED (none of %s is in the listing)\n%!" name (String.concat "," only);
      exit 2
    end;
    Printf.printf "%s (partial: %d units of %d: %s): %.1f s\n%!" name (List.length found) (List.length all)
      (if List.length found > 8 then "..." else String.concat "," found)
      seconds
  in
  let text = Sys.getenv_opt switch in
  Option.iter run text;
  text <> None

let helpers (l : t) : bool =
  on_units l ~switch:"SYSC_REPLAY_L1" "L1" (fun only ->
      let i = l.checked in
      let r =
        Helper_check.templates ~only ~local_rounds:i.llocal_rounds ~machine:i.lmachine ~code:i.lcode l.file
      in
      [
        Printf.sprintf "%d round-helper checks, %d representative alternatives" r.round_checks r.alternatives;
      ])

let demand_of (l : t) (only : string list) : string list =
  let i = l.checked in
  let d = Work_demand.demand ~only ~code:i.lcode ~data_family:i.lfamily ~extent:i.lextent i.lqec l.file in
  let not_proved (unit_name, kind, has, wants) =
    Printf.sprintf "NOT PROVED: `%s` %s: the listing has %s, the .qec demands %s" unit_name kind has wants
  in
  Printf.sprintf
    "%d units; %d entries equal the demand, %d exceed it (%d at the parameter point only), %d not proved, %d \
     units without a demand"
    d.units d.exact (List.length d.more) d.at_point (List.length d.unproved) (List.length d.unchecked)
  :: List.map not_proved d.unproved

let demand_of_each (l : t) (only : string list) : string list =
  let budget = Option.map float_of_string (Sys.getenv_opt "SYSC_REPLAY_L2_BUDGET") in
  let check name =
    Printf.printf "L2 unit %s: started\n%!" name;
    Sysc_prove.deadline := Option.map (fun b -> Sys.time () +. b) budget;
    let lines, seconds =
      timed (fun () ->
          try demand_of l [ name ]
          with Sysc_prove.Deadline ->
            [ Printf.sprintf "NOT CHECKED: over the budget of %.0f processor seconds" (Option.get budget) ])
    in
    Sysc_prove.deadline := None;
    Printf.printf "L2 unit %s: %.1f s\n%!" name seconds;
    List.map (fun line -> name ^ ": " ^ line) lines
  in
  let all = all_units l in
  List.concat_map check (List.filter (fun name -> List.mem name all) only)

let demand (l : t) : bool =
  on_units l ~switch:"SYSC_REPLAY_L2" "L2"
    (if switch_on "SYSC_REPLAY_L2_EACH" then demand_of_each l else demand_of l)

let round_blocks (l : t) : bool =
  on_units l ~switch:"SYSC_REPLAY_L2B" "L2b" (fun only ->
      let i = l.checked in
      let b = Round_blocks.round_blocks ~only ~machine:i.lmachine ~code:i.lcode i.lqec l.file in
      Printf.sprintf
        "%d data calls inside a family's extent, %d aligned only, %d logical-ancilla calls on a held block, \
         %d calls of routed helpers, %d helpers with a call not proved"
        b.rb_data_extent b.rb_data_aligned b.rb_held b.rb_routed (List.length b.rb_unproved)
      :: List.map (fun (helper, m) -> Printf.sprintf "NOT PROVED: `%s`: %s" helper m) b.rb_unproved)

(* the units left open: their unmatched writes and decode reads (sizes, then text) *)
let print_open_unit (m : string) : unit =
  Printf.eprintf "[l3 open] %d chars: %s\n%!" (String.length m)
    (if String.length m > 600 then String.sub m 0 600 ^ " ..." else m)

let records (l : t) : bool =
  on_units l ~switch:"SYSC_REPLAY_L3" "L3" (fun only ->
      let r = Record_discipline.records ~only ~machine:l.checked.lmachine l.file in
      List.iter print_open_unit r.open_units;
      let titled title = List.map (fun line -> title ^ line) in
      Printf.sprintf
        "%d decode bands tiled; order: %d proved, %d open; %d not tiled, %d not decoded, %d open units, %d \
         unmatched units"
        r.tiled r.order_proved (List.length r.order_open) (List.length r.untiled) (List.length r.undecoded)
        (List.length r.open_units) (List.length r.unmatched_units)
      :: List.concat
           [
             titled "order open: " r.order_open;
             titled "NOT TILED: " r.untiled;
             titled "NOT DECODED: " r.undecoded;
           ])
