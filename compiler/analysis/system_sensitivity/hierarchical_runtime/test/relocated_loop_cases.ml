(* Loops of calls on cells that move with the trips: planned once, at the first trip, when nothing else names their
   cells, and trip by trip otherwise.  Nested loops, and gadgets that call themselves. *)

open Runtime_checks
open Small_stages

(* a loop on its own cells is walked once for its trips, and trip by trip when a later statement reads a cell of its
   second trip by its index *)
let one_loop () =
  same "a loop on cells that move with its trips" 501 [ runtime (looped 4 []); runtime (unrolled 4 []) ];
  let tail = reader "10" in
  same "a cell of a trip read after the loop" (runtime (unrolled 4 tail)) [ runtime (looped 4 tail) ];
  check "four calls on four cells: one form, four placements" (forms_and_placements (unrolled 4 []) = (1, 4));
  check "a loop on its own cells: one form, the placement of its first trip"
    (forms_and_placements (looped 4 []) = (1, 1));
  (* the plan made first, on the first trip's placement, leaves its instance behind *)
  check "a loop whose cell is read after it: one form, a placement a trip"
    (let forms, placements = forms_and_placements (looped 4 tail) in
     forms = 1 && placements >= 4)

let t = gadget "t" [ "cb" ] trip
let cell_of i j = (i * 10) + (j * 3) + 7

(* two loops, each trip of the two on its own cell: `head` before the inner loop of every outer trip *)
let nest ?(gadgets = t) ?(head = []) ?(cell = "i*10 + j*3 + 7") tail =
  stage ~gadgets (times 3 (head @ [ "for 0 <= j < 2:"; "  " ^ call ~args:[ cell ] "t" ]) @ tail)

let written ?(gadgets = t) ?(head = fun _ -> []) ?(cell = cell_of) tail =
  stage ~gadgets
    (List.concat (List.init 3 (fun i -> head i @ List.init 2 (fun j -> call_at "t" (cell i j)))) @ tail)

(* The nest against the six calls written out and against one run of their statements
   (each copy on bands of its own); then with a statement after the nest that reads the
   cell of an inner trip, which makes the loops loops as any other. *)
let nested_loops () =
  let one_run tail =
    stage
      (List.concat
         (List.init 6 (fun k ->
              let cb = cell_of (k / 2) (k mod 2) and at = 100 * k in
              [
                Printf.sprintf "measure X[Aux[0][0]] -> c[%d,%d)" at (at + 3);
                Printf.sprintf "decode rounds=1 c[%d,%d)" at (at + 3);
                Printf.sprintf "source c[%d] <- c[%d,%d)" cb at (at + 3);
                Printf.sprintf "frame on source c[%d] X[Data[0][0]]" cb;
                Printf.sprintf "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[%d,%d)" at (at + 5);
                Printf.sprintf "decode rounds=1 syndrome[%d,%d)" at (at + 5);
              ]))
      @ tail)
  in
  same "a loop inside a loop, each trip on its own cell"
    (runtime (one_run []))
    [ runtime (nest []); runtime (written []) ];
  check "a nest on its own cells: one form, one placement" (forms_and_placements (nest []) = (1, 1));
  check "the six calls written out: one form, six placements" (forms_and_placements (written []) = (1, 6));
  let tail = reader (string_of_int (cell_of 1 1)) in
  same "a cell of an inner trip read after the nest"
    (runtime (one_run tail))
    [ runtime (nest tail); runtime (written tail) ];
  check "a nest whose cell is read after it: one form, a placement a trip"
    (let forms, placements = forms_and_placements (nest tail) in
     forms = 1 && placements >= 6);
  (* An outer loop whose trips differ in their work is walked trip by trip; the loop
     inside is one loop at every outer trip, on cells that move with both loops. *)
  let gadgets =
    t
    @ gadget "v" [ "p" ]
        [
          "for 0 <= g < p:";
          "  extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";
          "  decode rounds=1 syndrome[0,5)";
        ]
  in
  let varying = nest ~gadgets ~head:[ call ~args:[ "i" ] "v" ]
  and varying_written = written ~gadgets ~head:(fun i -> [ call_at "v" i ]) in
  same "a loop inside a loop whose trips differ" (runtime (varying_written [])) [ runtime (varying []) ];
  check "a nest whose outer trips differ: one form, one placement" (forms_and_placements (varying []) = (1, 1));
  same "a cell of an inner trip read after a nest whose outer trips differ"
    (runtime (varying_written tail))
    [ runtime (varying tail) ];
  (* An inner loop on cells that do not move with the outer loop: the same cells at every
     outer trip, so the inner loop is not relocated, and the nest is the calls written out. *)
  same "an inner loop on the same cells at every outer trip"
    (runtime (written ~cell:(fun _ j -> cell_of_trip j) []))
    [ runtime (nest ~cell:"j*3 + 7" []) ]

(* A gadget that calls itself, its calls shared plans (`walk shared-calls`): a band it
   measures and decodes before the call and frames a block under after it is refused
   when the gadget is walked through its calls (Frame_checks.check_frames); with the
   frame before the call, it is accepted. Without shared calls the gadget has one
   frame for the stage and nothing is started afresh. *)
let recursive_gadgets () =
  let recursive lines =
    gadget "w" [ "d" ] ("for 0 <= g < 1 - (1 - d):" :: List.map (fun l -> "  " ^ l) lines)
  in
  let self = call ~args:[ "d - 1" ] "w" in
  let readout = [ "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)" ]
  and framed = "frame on c[0,3) X[Data[0][0]]" in
  let across = recursive (readout @ [ self; framed ]) and one_side = recursive (readout @ [ framed; self ]) in
  let walked ?(shared_calls = true) ?(decompose = [ "w" ]) gadgets =
    runtime ~decompose ~shared_calls (stage ~gadgets [ call_at "w" 2 ])
  in
  (match walked across with
  | n -> check (Printf.sprintf "a band on both sides of the gadget's call of itself: walked to %d" n) false
  | exception Invalid_argument m ->
      List.iter
        (fun part ->
          check
            (Printf.sprintf
               "a band on both sides of the gadget's call of itself: the refusal says `%s` (it says: %s)" part
               m)
            (try
               ignore (Str.search_forward (Str.regexp_string part) m 0);
               true
             with Not_found -> false))
        [
          "w is walked through its calls and calls itself between two uses of a record of its frame";
          "c[0,3)";
          "written by w#";
          "read by w#";
          "Keep w as one unit";
        ]);
  same "a band on both sides of the call, the gadget a unit or its calls not shared"
    (walked ~decompose:[] across)
    [ walked ~shared_calls:false across ];
  same "a band on one side of the gadget's call of itself" (walked ~decompose:[] one_side) [ walked one_side ]

let () =
  one_loop ();
  nested_loops ();
  recursive_gadgets ();
  finish "relocated loop"
