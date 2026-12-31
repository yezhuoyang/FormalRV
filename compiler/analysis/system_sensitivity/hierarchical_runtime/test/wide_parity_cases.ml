(* A record parity over source cells read at once (`walk wide-parities`).

   The wide read takes every source cell, so it only adds dependences: a stage never ends below the time it has when
   the parity reads its cells one by one, whether a loop is walked or written out, a gadget is a unit or walked, and the
   marks of the records are part of a unit's key or not. *)

open Runtime_checks
open Small_stages

(* a parity of the first [cells] cells that a loop of `t` stores, and 300 rounds under its outcome *)
let parity ?(cells = 4) at =
  [
    Printf.sprintf "parity c[%d,%d) <- ⊕ k < %d . (source c[k*3 + 7] ∧ 1)" at (at + 1) cells;
    Printf.sprintf "when c[%d,%d):" at (at + 1);
    "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
    "  decode rounds=300 syndrome[200,500)";
  ]

(* [looped] against the same calls written out; [exact]: the parity reads every cell that is stored, so the wide read
   costs nothing *)
let agrees ?timed ?decompose ?shared_calls ?(exact = false) name ~written looped =
  let time ?marks wide_parity file = runtime ?timed ?decompose ?shared_calls ?marks ~wide_parity file in
  let one_by_one = time false written and wide = time true written in
  same (name ^ ", the cells read one by one") one_by_one [ time false looped ];
  same (name ^ ", the cells read at once") wide [ time true looped ];
  if exact then same (name ^ ", at once as one by one") one_by_one [ wide ];
  List.iter
    (fun (how, got) ->
      check (Printf.sprintf "%s, %s: %d below the exact %d" name how got one_by_one) (got >= one_by_one))
    [
      ("the cells read at once", wide);
      ("with the marks in the key", time ~marks:true false looped);
      ("at once, with the marks in the key", time ~marks:true true looped);
      ("written out at once, with the marks in the key", time ~marks:true true written);
    ]

let stage_agrees ?timed ?decompose ?shared_calls ?exact name file =
  agrees ?timed ?decompose ?shared_calls ?exact name ~written:file file

(* loops of `t` with a parity before, inside or after them; [n] trips *)
let loop_agrees ?body ?head ?exact name n tail =
  agrees ?exact
    (Printf.sprintf "%s, %d trips" name n)
    ~written:(unrolled ?body ?head n tail) (looped ?body ?head n tail)

(* a cell stored late, that a parity reads *)
let late =
  [
    "extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
    "decode rounds=300 syndrome[200,500)";
    "measure X[Data[1][0]] -> c[40,43)";
    "decode rounds=1 c[40,43)";
    "source c[2] <- c[40,43)";
  ]

(* a trip bound by its block, not by its records: the loop's recurrence then skips cycles *)
let wire_bound =
  [
    "extract Data[0][0] rounds=500 using ancilla[0,5) -> syndrome[0,5)";
    "measure X[Data[0][0]] -> c[0,3)";
    "decode rounds=1 c[0,3)";
    "source c[cb] <- c[0,3)";
  ]

let around_loops () =
  let tail = parity 60 in
  let after = runtime ~wide_parity:true (unrolled 4 tail) in
  check
    (Printf.sprintf
       "a wide parity waits for the loop's last store: the rounds under its outcome end last (%d)" after)
    (after > runtime ~wide_parity:true (unrolled 4 []));
  loop_agrees ~exact:true "a parity after a loop" 4 tail;
  check "a loop read by a wide parity after it: one form, the placement of its first trip"
    (forms_and_placements ~wide_parity:true (looped 4 tail) = (1, 1));
  check "a loop with a wide parity in every trip: one form, the placement of its first trip"
    (forms_and_placements ~wide_parity:true (looped ~body:(trip @ tail) 4 []) = (1, 1));
  let over trips test = List.iter test trips in
  over [ 8; 16; 24; 40; 100; 200; 600; 1000 ] (fun n -> loop_agrees "a parity after a loop" n (parity 200));
  over [ 4; 40; 200 ] (fun n ->
      loop_agrees ~exact:true "a parity over every cell after a loop" n (parity ~cells:n 200));
  over [ 4; 16; 40 ] (fun n -> loop_agrees ~exact:true ~body:(trip @ tail) "a parity in every trip" n []);
  (* each trip's store waits for the read of a parity before the loop (write after read) *)
  let first = "parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)" in
  over [ 4; 24 ] (fun n -> loop_agrees ~head:(late @ [ first ]) "a parity before a loop" n []);
  let guarded = late @ [ "when source c[2]:"; "  " ^ first ] in
  stage_agrees ~exact:true "a parity under a cell stored late" (stage guarded);
  over [ 1; 4; 24 ] (fun n -> loop_agrees ~exact:true ~head:guarded "a guarded parity before a loop" n []);
  over [ 1; 4; 12; 40 ] (fun n ->
      loop_agrees ~body:wire_bound "a parity of four cells after a loop bound by its block" n (parity 200));
  over [ 4; 12; 40 ] (fun n ->
      loop_agrees ~exact:true ~body:wire_bound "a parity over every cell after a loop bound by its block" n
        (parity ~cells:n 200));
  (* every trip stores the same cell *)
  over [ 4; 24; 40; 100; 200; 600; 1000 ] (fun n ->
      let gadgets = gadget "t" [ "cb" ] trip in
      agrees
        (Printf.sprintf "a parity after %d trips on one cell" n)
        ~written:(stage ~gadgets (copies n (call_at "t" 5) @ parity 200))
        (stage ~gadgets (times n [ call_at "t" 5 ] @ parity 200)))

(* the trip inside a gadget that is walked through its calls *)
let through_calls () =
  let gadgets = gadget "t" [ "cb" ] wire_bound @ gadget "mid" [ "b" ] [ call ~args:[ "b" ] "t" ] in
  let tail = parity 200 in
  List.iter
    (fun n ->
      let on_cells tail = stage ~gadgets (List.init n (fun i -> call_at "mid" (cell_of_trip i)) @ tail)
      and as_loop tail = stage ~gadgets (times n [ call ~args:[ moving ] "mid" ] @ tail)
      and on_one_cell = stage ~gadgets (copies n (call_at "mid" 7) @ tail) in
      let name = Printf.sprintf "%d trips through a walked gadget" n in
      agrees ~timed:[ "t" ] name ~written:(on_cells tail) (as_loop tail);
      agrees ~timed:[ "t" ] ~exact:true
        (name ^ ", a parity over every cell")
        ~written:(on_cells (parity ~cells:n 200))
        (as_loop (parity ~cells:n 200));
      stage_agrees ~timed:[ "t" ] (name ^ ", on one cell") on_one_cell;
      let wide = runtime ~timed:[ "t" ] ~wide_parity:true in
      same (name ^ ", on one cell as on many") (wide (on_cells tail)) [ wide on_one_cell ])
    [ 1; 4; 12; 40 ]

(* `w` holds block 1 for 500 rounds, `p` is a parity and 300 rounds of that block, `s` stores a cell after 2000 rounds
   of another block, `mid` is walked and calls `p` *)
let blocks =
  gadget "w" [] [ "extract Data[1][0] rounds=500 using ancilla[5,6) -> syndrome[200,700)" ]
  @ gadget "p" [] (parity 60)
  @ gadget "s" [ "cb" ] ("extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)" :: store "cb")
  @ gadget "mid" [] [ call "p" ]

let w = call "w"
and p = call "p"
and mid = call "mid"

let s = call_at "s"

(* A unit applied again after a store: the later of the marks of the records keys a unit and a shared call, so the
   parity after the store is not taken from before it. *)
let applied_again () =
  let on = stage ~gadgets:blocks in
  stage_agrees ~exact:true "a parity unit before and after a store" (on [ w; p; s 7; p ]);
  stage_agrees ~exact:true "a parity unit after a store" (on [ w; s 7; p ]);
  stage_agrees ~exact:true ~timed:[ "p"; "s"; "w" ] "a call of a parity before and after a store"
    (on [ w; mid; mid; s 7; mid ]);
  List.iter
    (fun n ->
      agrees
        (Printf.sprintf "%d trips of a store and a parity" n)
        ~written:(on (w :: List.concat (List.init n (fun i -> [ s (cell_of_trip i); p ]))))
        (on (w :: times n [ call ~args:[ moving ] "s"; p ])))
    [ 1; 4; 12 ];
  (* a loop whose body is the parity alone, after a store on a chain of its own *)
  List.iter
    (fun n ->
      agrees ~exact:true
        (Printf.sprintf "a store, then %d parities" n)
        ~written:(on (s 7 :: copies n p))
        (on (s 7 :: times n [ p ]));
      agrees ~exact:true
        (Printf.sprintf "%d parities, a store, %d parities" n n)
        ~written:(on ((w :: copies n p) @ [ s 7 ] @ copies n p))
        (on ((w :: times n [ p ]) @ [ s 7 ] @ times n [ p ])))
    [ 3; 20 ]

(* parities over many cells: after a nest of loops, and under a guard in every trip *)
let nested_and_guarded () =
  let every_cell =
    [
      "parity c[60,61) <- ⊕ k < 40 . (source c[k] ∧ 1)";
      "when c[60,61):";
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
      "  decode rounds=300 syndrome[200,500)";
    ]
  in
  let on = stage ~gadgets:(gadget "t" [ "cb" ] trip) in
  agrees ~exact:true "a parity after a nest"
    ~written:
      (on
         (List.concat (List.init 3 (fun i -> List.init 4 (fun j -> call_at "t" ((i * 13) + (j * 3) + 1))))
         @ every_cell))
    (on (times 3 [ "for 0 <= j < 4:"; "  " ^ call ~args:[ "i*13 + j*3 + 1" ] "t" ] @ every_cell));
  let body =
    match parity 60 with
    | first :: rest -> store "cb" @ ("when source c[cb]:" :: ("  " ^ first) :: rest)
    | [] -> []
  in
  loop_agrees ~exact:true ~body "a guarded parity in every trip" 4 []

(* The key of a shared call (`walk shared-calls`): its visits start past the longest unit, so its memo is consulted, each
   long after the last parity read, so the access mark is below the floor; the store comes after the block is free, on
   a chain of its own. *)
let shared_calls () =
  let gadgets =
    blocks
    @ gadget "u" [] [ "extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)" ]
    @ gadget "quick" [ "cb" ] (store "cb")
  in
  let on parts = stage ~gadgets (List.concat parts) in
  let us n = copies n (call "u") and ws n = copies n w and store_at cell = [ call_at "quick" cell ] in
  let timed = [ "p"; "quick"; "u"; "w" ] and shared = runtime ~decompose:[ "mid" ] ~shared_calls:true in
  let visits n = [ ws n; [ mid ]; ws n; [ mid ]; ws n ] in
  let late_store = on ((us 5 :: visits 6) @ [ store_at 7; [ mid ] ]) in
  let last = shared ~timed late_store in
  check
    (Printf.sprintf "the last visit of a shared call waits for the late store (%d)" last)
    (last > shared ~timed (on [ us 5; store_at 7; ws 18 ]));
  same "a shared call visited before and after a store" last
    [
      shared ~timed ~wide_parity:true late_store;
      runtime ~timed late_store;
      runtime ~timed ~wide_parity:true late_store;
    ];
  let both name file =
    stage_agrees ~exact:true ~timed ~decompose:[ "mid" ] ~shared_calls:true (name ^ ", a shared call") file;
    stage_agrees ~exact:true ~timed (name ^ ", through the memo of units") file
  in
  both "the block free before the store"
    (on ((store_at 7 :: visits 12) @ [ [ mid ]; us 3; store_at 10; [ mid ] ]));
  both "the store binds the last visit"
    (on ((store_at 7 :: us 10 :: visits 12) @ [ [ mid ]; store_at 10; [ mid ] ]));
  both "no late store" (on ((store_at 7 :: us 10 :: visits 12) @ [ [ mid; mid ] ]))

let () =
  around_loops ();
  through_calls ();
  applied_again ();
  nested_and_guarded ();
  shared_calls ();
  finish "wide parity"
