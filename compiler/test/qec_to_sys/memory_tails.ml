(* `memory-tails` (staged option; the VM's mode `--memory-tails`, docs/design/VM_PEAK_STAIRCASE.md
   section 9): the arithmetic the pipeliner uses to bound the trips in flight.

   Under the VM's mode a trip in flight is charged what its body still holds at its age: the tail
   of its level.  The scheduler reads a trip's tail from the changes of its live ancillas
   (`Packed_items.tail_of_events`), sums it over the trips in flight at a period
   (`tail_sum`), and counts a call by its callee's tail instead of a box (`call_events`).
   Checked here, on the bodies of the VM's own cases (`ftq_vm/ocaml/test/cases/tail_of_a_trip.cases`),
   so that the two sides are seen to agree on them:
   - a cell that holds 110 qubits for 3,000 ns and 10 until 10,000 ns: its tail, and the sums the
     VM's cases state for trips 4,000, 3,000 and 12,000 ns apart (130, 140, 110); 2,000 ns apart
     the sum is over five trips in flight (the VM's case has four trips only);
   - a body that rises late is charged its later peak from its start (260);
   - a rise and a release at one instant: the rise is taken first, and the level after the
     instant holds from the next nanosecond;
   - a call with a tail is its decreasing curve, from the call's own bound down; without the
     option, or for a callee without a tail, it is the box;
   - more than eight steps are cut to eight that are nowhere below the uncut tail. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL memory tails: %s\n" label;
    exit 1)

let show steps = String.concat " " (List.map (fun (t, u) -> Printf.sprintf "%d:%d" t u) steps)

let () =
  let module T = Packed_items in
  (* the cell of the VM's cases *)
  let cell = T.tail_of_events [ (0, 100); (0, 10); (3000, -100); (10000, -10) ] in
  check
    ("the cell's tail is 110, 10 from 3,000 ns, 0 from 10,000 ns (" ^ show cell ^ ")")
    (cell = [ (0, 110); (3000, 10); (10000, 0) ]);
  check "the level at a time is that of the last step at or before it"
    (T.tail_at cell 0 = 110
    && T.tail_at cell 2999 = 110
    && T.tail_at cell 3000 = 10
    && T.tail_at cell 9999 = 10
    && T.tail_at cell 10000 = 0);
  check "trips 4,000 ns apart: 110 + 10 + 10 = 130" (T.tail_sum cell 10000 4000 = 130);
  check "trips 3,000 ns apart: a release at the instant the next trip starts counts as released, 140"
    (T.tail_sum cell 10000 3000 = 140);
  check "trips 2,000 ns apart, five in flight: 110 + 110 + 10 + 10 + 10 = 250"
    (T.tail_sum cell 10000 2000 = 250);
  check "trips that do not overlap: one peak"
    (T.tail_sum cell 10000 12000 = 110 && T.tail_sum cell 10000 10000 = 110);
  check "a period of 0 has no bound" (T.tail_sum cell 10000 0 = max_int);
  (* a body that rises late *)
  let late = T.tail_of_events [ (0, 20); (5000, 100); (8000, -100); (10000, -20) ] in
  check
    ("a tail never increases: 120 until 8,000 ns (" ^ show late ^ ")")
    (late = [ (0, 120); (8000, 20); (10000, 0) ]);
  check "trips 4,000 ns apart: 120 + 120 + 20 = 260" (T.tail_sum late 10000 4000 = 260);
  (* a rise and a release at one instant *)
  let mixed = T.tail_of_events [ (0, 50); (1000, -50); (1000, 30); (2000, -30) ] in
  check
    ("the rise of an instant is taken before its release, and the new level holds from the next nanosecond ("
   ^ show mixed ^ ")")
    (mixed = [ (0, 80); (1001, 30); (2000, 0) ]);
  (* an instant that only releases drops at that instant *)
  let two = T.tail_of_events [ (0, 64); (3500, -8); (4500, -25); (4500, -9); (7500, -22) ] in
  check
    ("two releases of one instant are one drop (" ^ show two ^ ")")
    (two = [ (0, 64); (3500, 56); (4500, 22); (7500, 0) ]);
  (* a call *)
  let sorted l = List.sort compare l in
  Hashtbl.replace T.live_tails "cell" cell;
  T.memory_tails := false;
  check "without the option a call is a box"
    (sorted (T.call_events "cell" 500 10000 110) = [ (500, 110); (10500, -110) ]);
  T.memory_tails := true;
  check "with it, the callee's tail from the call's start"
    (sorted (T.call_events "cell" 500 10000 110) = [ (500, 110); (3500, -100); (10500, -10) ]);
  check "from the call's own bound down, when that is below the callee's peak"
    (sorted (T.call_events "cell" 500 10000 60) = [ (500, 60); (3500, -50); (10500, -10) ]);
  check "a callee without a tail is a box"
    (sorted (T.call_events "other" 500 10000 40) = [ (500, 40); (10500, -40) ]);
  check "a call that opens nothing changes nothing" (T.call_events "cell" 500 10000 0 = []);
  T.memory_tails := false;
  Hashtbl.reset T.live_tails;
  (* the cut *)
  let stairs = List.init 20 (fun i -> (i * 1000, 2000 - (100 * i) - if i mod 3 = 0 then 7 else 0)) in
  let cut = T.tail_cut stairs in
  check
    (Printf.sprintf "twenty steps are cut to at most eight (%d), the first kept" (List.length cut))
    (List.length cut <= 8 && List.hd cut = List.hd stairs);
  check "the cut tail is nowhere below the uncut one"
    (List.for_all
       (fun (t, _) ->
         T.tail_at cut t >= T.tail_at stairs t && T.tail_at cut (t + 999) >= T.tail_at stairs (t + 999))
       stairs);
  check "eight steps or fewer are left as they are" (T.tail_cut cell = cell);
  print_endline
    "memory tails: a trip's tail from its live changes; its sum over the trips in flight is the VM's figure \
     on the VM's own cases (130, 140, 260); a call is its callee's curve; a cut tail is nowhere below the \
     uncut one"
