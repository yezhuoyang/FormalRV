(* P6 schedule, the contract that a unit's schedule derives (`derive-contracts`). *)

open Gexpr
open Sysc_ir
module M = Sysc_machine
open Dependences
open Service_load

(* Derived contracts (optimization `derive-contracts`)

   Off by default; with it off nothing below is written or read.  With it on, a second set of
   tables is filled while a unit is scheduled, and no scheduling decision reads them:

   * `unit_printed`: the unit's peaks as `unit_peaks` takes them, but with every callee charged
     the peaks printed in its own contract (`printed_services`, filled callees first) instead of
     the profile the scheduler reserves for it (`contract_services`), and with an operation of
     symbolic demand charged its demand at the upper end of its width over the unit's instance
     box (`box_env`, Sysc_box) instead of the machine's capacity.  The reserved profile is at
     least the printed one for every callee, so the schedule placed under the former is valid
     under the latter;
   * `unit_fallback`: the services that keep the capacity (no literal bound of a width);
   * `busy_log`: the intervals of the unit's own top-level items that hold a service, and
     `first_block`, the start of its first statement that is not a single operation: the
     declared service window. *)
let derive_contracts = ref false

(* The units whose `case` is printed at every arm (`Sysc.compile` names them: a ladder that
   `cat-rotations-outside` keeps as written).  A printed contract bounds the instances the program
   calls, so an arm no instance selects is charged nothing (`printed_unless`).  The VM bounds a
   `case` whose selector is a parameter of its walk by all its arms, and a helper reached at the
   rows of a few rotations can have no heavy row among them. *)
let every_arm : string list ref = ref []
let printed_services : (string, int array) Hashtbl.t = Hashtbl.create 16
let unit_printed : int array = Array.make M.n_services 0
let unit_fallback : (int * string) list ref = ref []
let printed_fallbacks : (string, (int * string) list) Hashtbl.t = Hashtbl.create 16

(* the unit's instance box and the parameter point (set by the driver before each unit) *)
let box_env : Sysc_box.env ref = ref []
let busy_flag = ref false
let busy_log : (idx * idx) list ref = ref []
let first_block : int option ref = ref None

(* per unit: lo (a literal) and the ends of its busy items, for the driver to bound *)
let printed_windows : (string, int * idx list) Hashtbl.t = Hashtbl.create 16

let has_service (d : int array) : bool =
  let r = ref false in
  for i = 0 to 5 do
    if d.(i) > 0 then r := true
  done;
  !r

(* the largest printed decoders raised since the last segment was placed (F82, `holds`) *)
let stmt_decoders = ref 0

let raise_printed (d : int array) =
  if !derive_contracts then begin
    stmt_decoders := max !stmt_decoders d.(2);
    Array.iteri (fun i x -> unit_printed.(i) <- max unit_printed.(i) x) d;
    if has_service d then busy_flag := true
  end

(* [n] decoders held at once by several statements (F82) *)
let raise_decoders (n : int) : unit =
  let services = M.zero_services () in
  services.(2) <- n;
  raise_printed services;
  raise_unit_peaks services

let printed_mark (services : int list) (what : string) =
  if !derive_contracts then begin
    List.iter
      (fun i -> if not (List.mem (i, what) !unit_fallback) then unit_fallback := (i, what) :: !unit_fallback)
      services;
    busy_flag := true
  end

(* a callee's printed peaks; the reserved profile when it has none *)
let printed_of (name : string) (reserved : int array) : int array =
  match Hashtbl.find_opt printed_services name with Some d -> d | None -> reserved

let reset_segment () =
  Hashtbl.reset deps;
  Array.iteri (fun i _ -> profile.(i) <- IM.empty) profile;
  live_profile := IM.empty

(* C6: capacity of a placed segment (design 4.6, contract rule 3)

   Independent of the placement above: from the placed operations alone
   (start, duration, demand), the load of every service at every operation's
   start is recomputed by a sorted sweep and compared with the machine.
   `Capacity.capOK_sound` (Lean) proves that the load at the start times bounds
   the load at every instant.  The live-ancilla count is checked the same way at
   every request.  A violation is a scheduler defect: the compile is refused. *)
let c6_checked = ref 0

(* The order `compare` gives two pairs of integers, without the generic comparison (a segment's
   sweeps and `compress` sort millions of pairs in the CainXu2026 fan ladders). *)
let compare_ints ((a, b) : int * int) ((c, d) : int * int) : int =
  if a <> c then Int.compare a c else Int.compare b d

let c6_segment (cap : int array) ~(budget : (int * int) option) (ops : (int * int * int array * int) list) :
    unit =
  let sorted_prefix xs =
    let a = Array.of_list (List.sort compare_ints xs) in
    let n = Array.length a in
    let pre = Array.make (n + 1) 0 in
    Array.iteri (fun i (_, d) -> pre.(i + 1) <- pre.(i) + d) a;
    (* sum of the demands at keys <= tau *)
    fun tau ->
      let lo = ref 0 and hi = ref n in
      while !lo < !hi do
        let mid = (!lo + !hi) / 2 in
        if fst a.(mid) <= tau then lo := mid + 1 else hi := mid
      done;
      pre.(!lo)
  in
  for i = 0 to M.n_services - 1 do
    let act = List.filter (fun (_, dur, d, _) -> dur > 0 && d.(i) > 0) ops in
    if act <> [] then begin
      let started = sorted_prefix (List.rev_map (fun (t, _, d, _) -> (t, d.(i))) act) in
      let ended = sorted_prefix (List.rev_map (fun (t, dur, d, _) -> (t + dur, d.(i))) act) in
      List.iter
        (fun (t, _, _, _) ->
          let load = started t - ended t in
          if load > cap.(i) then begin
            let msg =
              Printf.sprintf "%s load %d at t=%d exceeds the machine's %d" M.service_names.(i) load t cap.(i)
            in
            last_over := Some (i, load - cap.(i), msg);
            refuse "%s" msg
          end)
        act
    end
  done;
  (match budget with
  | None -> ()
  | Some (b, l0) ->
      let deltas = List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) ops in
      let live = sorted_prefix deltas in
      List.iter
        (fun (t, dl) ->
          if dl > 0 && l0 + live t > b then
            refuse "%d live ancillas at t=%d exceed the %d that the machine and the contract leave"
              (l0 + live t)
              t b)
        deltas);
  incr c6_checked

let reset () =
  every_arm := [];
  derive_contracts := false;
  Hashtbl.reset printed_services;
  Array.fill unit_printed 0 (Array.length unit_printed) 0;
  unit_fallback := [];
  stmt_decoders := 0;
  Hashtbl.reset printed_fallbacks;
  box_env := [];
  busy_flag := false;
  busy_log := [];
  first_block := None;
  Hashtbl.reset printed_windows;
  c6_checked := 0
