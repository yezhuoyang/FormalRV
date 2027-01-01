(* Entry merges whose members are selected by host-input source cells (`mask=input`), read at once (`walk wide-inputs`):
   the wide read takes every source cell, so a stage never ends below the time it has when the entry reads its own
   cells. *)

open Runtime_checks
open Small_stages

(* [stage] with the template of such a merge *)
let entry_stage ?gadgets body =
  stage
    ~templates:
      [
        "  merged1 = canonical_product base=CatLDPC11 factors=1 requires=commuting_factors(P) \
         blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
         ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
         check_prepare=|+> check_read=X split=Z";
      ]
    ?gadgets body

(* an entry merge whose members are selected by the cells c[cb], c[cb+1] (table T unavailable: both members taken), on
   logical ancilla [a] *)
let lookup ?(d = 0) a cb =
  [
    Printf.sprintf "alloc LogicalAncilla@CatLDPC11[%d,%d)" a (a + 1);
    Printf.sprintf "prepare |+> -> LogicalAncilla@CatLDPC11[%d,%d)" a (a + 1);
    Printf.sprintf
      "merged1 M%d = merge X[LogicalAncilla@CatLDPC11[%d][0]] * PROD j from 0 to 2 if T[j]%%2 . \
       X[Data[%d][j]] mask=input source c[%s] with ancilla[0,1) checks ancilla[1,3) -> c[%d,%d) \
       commuting=proved"
      a a d cb
      (20 + (4 * a))
      (24 + (4 * a));
    Printf.sprintf "extract M%d[0][0] over Data[%d,%d) rounds=2 using ancilla[3,5) -> syndrome[%d,%d)" a d
      (d + 1) (8 * a)
      ((8 * a) + 4);
    Printf.sprintf "decode rounds=2 syndrome[%d,%d)" (8 * a) ((8 * a) + 4);
    Printf.sprintf "decode rounds=2 c[%d,%d)" (20 + (4 * a)) (24 + (4 * a));
    Printf.sprintf "X[LogicalAncilla@CatLDPC11[%d][0]] = split M%d" a a;
  ]

let slow_store cell =
  [
    "extract Aux[0][0] rounds=2000 using ancilla[5,6) -> syndrome[40,2040)";
    "measure X[Aux[0][0]] -> c[0,3)";
    "decode rounds=1 c[0,3)";
    Printf.sprintf "source c[%s] <- c[0,3)" cell;
  ]

(* the time with each entry reading its own cells, and with every cell *)
let times_of ?timed name file =
  let time wide_inputs = runtime ?timed ~unknown_tables:[ "T" ] ~wide_inputs file in
  let own = time false and wide = time true in
  check (Printf.sprintf "%s: the wide read ends at %d, below the exact %d" name wide own) (wide >= own);
  (own, wide)

let stores_before () =
  (* a store of one of the cells the entry reads, before it: the same in both *)
  let n, w =
    times_of "a store of a selection cell before the entry" (entry_stage (slow_store "51" @ lookup 0 "50"))
  in
  check (Printf.sprintf "the entry waits for the store of its cell (%d = %d)" n w) (n = w && n > 2000);
  (* a store of another cell: only the wide read waits for it *)
  let n, w =
    times_of "a store of another cell before the entry" (entry_stage (slow_store "60" @ lookup 0 "50"))
  in
  check (Printf.sprintf "the wide entry waits for any store (%d < %d)" n w) (n < w)

let one_unit () =
  (* a store after the entry in one unit: ordered after the entry, not refused *)
  let g = gadget "u" [] (lookup 0 "50" @ slow_store "51") in
  ignore
    (times_of ~timed:[ "u" ] "a store of a selection cell after the entry, in one unit"
       (entry_stage ~gadgets:g [ call "u" ]));
  (* a quick store of a selection cell after a late entry, in one unit, read by a later
     statement: the store waits for the entry, so the reader follows both *)
  let late =
    [
      "extract Data[0][0] rounds=300 using ancilla[5,6) -> syndrome[100,700)";
      "decode rounds=300 syndrome[100,700)";
    ]
  in
  let quick cell =
    [
      "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)"; Printf.sprintf "source c[%s] <- c[0,3)" cell;
    ]
  in
  let reads1 cell =
    [
      Printf.sprintf "when source c[%s]:" cell;
      "  extract Data[1][0] rounds=500 using ancilla[0,5) -> syndrome[100,600)";
    ]
  in
  let g3 = gadget "u" [] (late @ lookup 0 "50" @ quick "51") in
  let n, w =
    times_of ~timed:[ "u" ] "a quick store after a late entry, in one unit, read later"
      (entry_stage ~gadgets:g3 (call "u" :: reads1 "51"))
  in
  check (Printf.sprintf "the in-unit store waits for the entry (%d, %d > 800)" n w) (n > 800 && w >= n);
  let g4 = gadget "u" [] (late @ lookup 0 "50" @ lookup 1 "52" @ quick "53") in
  ignore
    (times_of ~timed:[ "u" ] "two late entries then a quick store, read later"
       (entry_stage ~gadgets:g4 (call "u" :: reads1 "53")));
  (* a late entry that reads the stored cell, then a quick entry on another block, then the
     store: the store must wait for the first entry too (the wide events chain) *)
  let g5 = gadget "u" [] (late @ lookup 0 "53" @ lookup ~d:1 1 "50" @ quick "53") in
  let n, w =
    times_of ~timed:[ "u" ] "a late entry, a quick entry, then a store of the first one's cell"
      (entry_stage ~gadgets:g5 (call "u" :: reads1 "53"))
  in
  check (Printf.sprintf "the store waits for the earlier entry (%d, %d > 800)" n w) (n > 800 && w >= n);
  let g2 = gadget "u" [] (lookup 0 "50" @ lookup 1 "52" @ slow_store "53") in
  ignore
    (times_of ~timed:[ "u" ] "two entries then a store, in one unit" (entry_stage ~gadgets:g2 [ call "u" ]))

(* a loop whose trips read their own input band and store a cell that lies in a later trip's band *)
let overlapping_bands () =
  let on calls = entry_stage ~gadgets:(gadget "t" [ "ib"; "cb" ] (lookup 0 "ib" @ slow_store "cb")) calls in
  let looped = on (times 4 [ call ~args:[ "i*2 + 50"; "i + 52" ] "t" ])
  and written =
    on (List.init 4 (fun i -> call ~args:[ string_of_int ((i * 2) + 50); string_of_int (i + 52) ] "t"))
  in
  let own, _ = times_of "overlapping bands in a loop" looped in
  let own', _ = times_of "overlapping bands written out" written in
  let unit, _ = times_of ~timed:[ "t" ] "overlapping bands, the trip a unit" looped in
  check
    (Printf.sprintf "overlapping bands: one time in every cut (%d, %d, %d)" own own' unit)
    (own = own' && own = unit)

let () =
  stores_before ();
  one_unit ();
  overlapping_bands ();
  finish "wide input"
