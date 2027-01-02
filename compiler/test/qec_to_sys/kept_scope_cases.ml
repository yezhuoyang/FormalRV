(* The schedule only chooses times (`Kept_schedule.k6`), on scopes written out by hand: the listings that hold
   the allocated program's operations in one of the forms the scheduler gives them, and for each form a listing
   that does not. *)
open Formalrv_compile
open Gexpr
open Sysc_ir
module S = Sys_ast

let failures = ref 0

(* the refusal, None when the listing keeps the program *)
let refusal (allocated : prog list) (listing : S.prog list) : string option =
  Operation_durations.charged := Some (fun _ -> Lit 0);
  Call_footprints.reset ();
  Order_report.reset ();
  match
    Kept_schedule.k6 ~recursive:(fun name -> name = "rec") "cases" (seq_all allocated) (S.seq_all listing)
  with
  | () -> None
  | exception Canonical_keys.Changed why -> Some why

let kept label allocated listing =
  match refusal allocated listing with
  | None -> ()
  | Some why ->
      incr failures;
      Printf.printf "FAIL %s: refused with %s\n" label why

let refused label why allocated listing =
  match refusal allocated listing with
  | Some found when Test_support.contains found why -> ()
  | found ->
      incr failures;
      Printf.printf "FAIL %s: expected a refusal with `%s`, found %s\n" label why
        (Option.value ~default:"none" found)

(* operations on both sides, at time 0: this check reads no time *)
let h e = Op (G1 ("H", QD e))
let h_listed e = S.Op (S.mk ~sites:[ S.site_at S.RData e ] (S.Gate1q "H"))
let request base count = Op (ReqA (base, count, false))
let request_listed base count = S.Op (S.mk ~sites:[ S.site_block S.RAnc base count ] (S.RequestAncilla count))
let band = BA (Rec, Lit 3, Lit 1)
let band_listed = { S.rreg = S.CRec; rbase = Lit 3; rlen = Lit 1 }
let loop hi body = S.ForRange ("i", Lit 0, hi, Lit 10, body)
let present = Sub (Lit 1, Sub (Lit 1, Var "x"))
let absent = Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, Var "x")))

let operation_cases () =
  let q = Lit 0 and q' = Lit 1 in
  kept "the same operations, in another order" [ h q; h q' ] [ h_listed q'; h_listed q ];
  refused "an operation that the listing does not have" "`g1:H:data:1` 1 time(s), the listing 0"
    [ h q; h q' ]
    [ h_listed q ];
  refused "an operation once too often" "`g1:H:data:0` 1 time(s), the listing 2"
    [ h q ]
    [ h_listed q; h_listed q ];
  refused "an operation that the program does not have" "the listing has `g1:H:data:1` (1)"
    [ h q ]
    [ h_listed q; h_listed q' ];
  let nested = Sub (Sub (Var "n", Var "m"), Lit 1) and flat = Sub (Var "n", Add (Var "m", Lit 1)) in
  kept "one address in two spellings of a truncated subtraction" [ h nested ] [ h_listed flat ];
  refused "another address" "the listing has" [ h nested ] [ h_listed (Sub (Var "n", Add (Var "m", Lit 2))) ];
  kept "a recursive unit is passed its span too"
    [ Call ("rec", [ Var "n" ]) ]
    [ S.Call ("rec", [ Var "n"; Lit 50 ], Lit 0) ];
  refused "any other unit is not" "call:g"
    [ Call ("g", [ Var "n" ]) ]
    [ S.Call ("g", [ Var "n"; Lit 50 ], Lit 0) ]

let control_cases () =
  let q = Lit 0 in
  kept "a loop of the same range" [ For ("i", Lit 0, Lit 3, h q) ] [ loop (Lit 3) (h_listed q) ];
  refused "a loop of another range" "a loop over `i` where the allocated program has none"
    [ For ("i", Lit 0, Lit 3, h q) ]
    [ loop (Lit 4) (h_listed q) ];
  refused "a loop that the listing does not have" "1 loops, guards or dispatches"
    [ h q; For ("i", Lit 0, Lit 3, h q) ]
    [ h_listed q ];
  kept "a guard on the same records" [ Guard ([ band ], h q) ] [ S.Guard ([ band_listed ], h_listed q) ];
  refused "a guard on other records" "the listing has a guard"
    [ Guard ([ band ], h q) ]
    [ S.Guard ([ { band_listed with S.rbase = Lit 4 } ], h_listed q) ];
  refused "a guard that is negated" "the listing has a negated guard"
    [ Guard ([ band ], h q) ]
    [ S.GuardNot ([ band_listed ], h_listed q) ];
  let arms = [ (0, h q); (1, h (Lit 1)) ] in
  kept "a dispatch with the same arms"
    [ Cases (Var "n", arms) ]
    [ S.Case (Var "n", [ (0, h_listed q); (1, h_listed (Lit 1)) ]) ];
  refused "a dispatch without one of them" "the listing has a dispatch"
    [ Cases (Var "n", arms) ]
    [ S.Case (Var "n", [ (0, h_listed q) ]) ]

(* the forms that only the scheduler writes *)
let scheduler_cases () =
  let q = Lit 0 and q' = Lit 1 in
  let count = Var "n" and base = Lit 8 in
  let batches = Ancilla_prepare.make ~count ~base ~at:(Lit 0) ~limit:4 ~latency_ns:10 ~binder:"v" in
  kept "a request as one operation" [ request base count ] [ request_listed base count ];
  kept "a request in batches of four" [ request base count ] [ batches ];
  refused "a request that is not there" "the request of n ancillas at 8" [ request base count ] [];
  refused "a batched request too many" "a batched request the allocated program does not have"
    [ request base count ]
    [ request_listed base count; batches ];
  refused "a request too many" "the allocated program does not"
    [ request base count ]
    [ request_listed base count; request_listed (Lit 9) count ];
  kept "an operation of symbolic width under a loop of at most one trip" [ h q ] [ loop present (h_listed q) ];
  refused "and plainly besides" "both plainly and under a presence loop"
    [ h q ]
    [ loop present (h_listed q); h_listed q ];
  let empty = For ("i", Lit 0, present, Skip) and guarded = Guard ([ band ], h q) in
  let guard_listed = S.Guard ([ band_listed ], h_listed q) in
  kept "an empty presence in another place" [ guarded; empty ] [ loop present S.Skip; guard_listed ];
  let pair = [ For ("p", Lit 0, present, h q); For ("r", Lit 0, absent, h q') ] in
  let dispatch selector first second = [ S.Case (selector, [ (1, h_listed first); (0, h_listed second) ]) ] in
  kept "two exclusive presences as one dispatch" pair (dispatch present q q');
  refused "its arms exchanged" "g1:H" pair (dispatch present q' q);
  refused "a dispatch on the other presence" "does not select on the presence its loops had" pair
    (dispatch absent q q');
  refused "a dispatch of two loops that are not exclusive" "two loops that are not exclusive presences"
    [ For ("p", Lit 0, present, h q); For ("r", Lit 0, present, h q') ]
    (dispatch present q q')

let () =
  operation_cases ();
  control_cases ();
  scheduler_cases ();
  Operation_durations.reset ();
  if !failures > 0 then exit 1;
  print_endline "ok   the listing keeps the operations: each form the scheduler writes, and a control of each"
