(* C6 trips (`Trip_order.c6_trips`) on listings written out by hand, one per way two
   trips can meet.

   The check reads a finished listing.  For a loop whose trips overlap in time it must either show
   that no two operations of two trips meet on a cell out of order, or list the loop (`trip_unverified`,
   left to the VM) or refuse it (`trip_open`).  Saying nothing is a claim that the loop is fine.
   Checked:
   - a loop whose body is one call to a callee the check has no footprint of, its trips 100 ns
     apart: the loop is counted as not compared and listed (it was passed over in silence: with no
     item read, the failure was never asked);
   - two operations of a trip on `data[B + n*(K - 1 - v) + 6]` and `data[B + n*(K - 1 - v)]`, the
     second still running when the next trip's first starts: the blocks stride down by n, the two
     cells coincide at n = 6, and the loop is listed (a stride that is a symbol was taken as
     nonnegative, and the pair as apart);
   - the same two operations with the blocks striding up by n (`data[B + n*v + 6]`, `data[B + n*v]`):
     they never meet, and the loop is not listed. *)
open Formalrv_compile
module S = Sys_ast
open Gexpr

let check label ok =
  if not ok then (
    Printf.printf "FAIL trip check cases: %s\n" label;
    exit 1)

let machine = Sysc_machine.of_text Pipeline_fixture.machine_text
let dur = Scope_order.durations_of machine

(* the check on one hand-written body; the units it may call are [gadgets] *)
let trips ?(gadgets = []) (body : S.prog) : Trip_order.c6_trips_report =
  Scope_order.c6_gadgets := gadgets;
  Hashtbl.reset Scope_order.c6_footprints;
  let rep = { Trip_order.trip_pairs = 0; trip_not_compared = 0; trip_open = []; trip_unverified = [] } in
  Gexpr.with_physical_fold_cache (fun () -> Trip_order.c6_trips ~dur rep "cases" body);
  rep

let has (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let h ~(at : int) (address : idx) : S.prog =
  S.Op
    (S.mk ~at:(Lit at)
       ~sites:[ { S.sreg = S.RData; sidx = address; shi = None; spauli = None } ]
       (S.Gate1q "H"))

let () =
  (* a loop of one call to a callee without a footprint *)
  let call = S.ForRange ("v", Lit 0, Lit 4, Lit 100, S.Call ("unknown", [ Var "v" ], Lit 0)) in
  let r = trips call in
  check "a loop of one call without a footprint is counted as not compared"
    (r.Trip_order.trip_not_compared = 1);
  check "and it is listed, with its reason"
    (r.Trip_order.trip_open = []
    && match r.Trip_order.trip_unverified with [ m ] -> has m "a callee without a footprint" | _ -> false);
  (* two operations a trip, 25 ns each: at 0 on block + 6, at 25 on block; trips 30 ns apart, so
     the first operation of trip v + 1 (30 to 55) runs while the second of trip v does (25 to 50) *)
  let body block = S.Seq (h ~at:0 (Add (block, Lit 6)), h ~at:25 block) in
  let loop block = S.ForRange ("v", Lit 0, Var "K", Lit 30, body block) in
  let down = Add (Var "B", Mul (Var "n", Sub (Sub (Var "K", Lit 1), Var "v")))
  and up = Add (Var "B", Mul (Var "n", Var "v")) in
  let r = trips (loop down) in
  check
    (Printf.sprintf "blocks that stride down by n: the loop is listed (%d listed, %d refused)"
       (List.length r.Trip_order.trip_unverified)
       (List.length r.Trip_order.trip_open))
    (r.Trip_order.trip_unverified <> [] || r.Trip_order.trip_open <> []);
  let r = trips (loop up) in
  check
    (Printf.sprintf "blocks that stride up by n never meet: nothing is listed (%s)"
       (String.concat " | " (r.Trip_order.trip_unverified @ r.Trip_order.trip_open)))
    (r.Trip_order.trip_unverified = [] && r.Trip_order.trip_open = []);
  (* a declared-step loop is taken as serial on the span check's proof of its fit, and the proofs are
     counted by binder and step, not attached to a loop.  Two loops of one unit with the same binder
     and step (a peeled trip and the loop it came from): one proof vouches for neither, two for
     both.  The body's two operations end at 50 ns and the step is v + 30, so nothing but the
     span check's proof says the trips run one after another. *)
  let step = Add (Var "v", Lit 30) in
  let clocked block = S.ForRange ("v", Lit 0, Lit 4, step, body block) in
  let pair = S.Seq (clocked (Var "B"), clocked (Add (Var "B", Lit 100))) in
  let with_proofs k (p : S.prog) =
    Hashtbl.reset Trip_order.serial_fits;
    if k > 0 then Hashtbl.replace Trip_order.serial_fits ("cases", "v", pp (fold step)) k;
    Fun.protect ~finally:(fun () -> Hashtbl.reset Trip_order.serial_fits) (fun () -> trips p)
  in
  let listed (r : Trip_order.c6_trips_report) = List.length r.Trip_order.trip_unverified in
  check "a declared-step loop with no proof of its fit is listed"
    (listed (with_proofs 0 (clocked (Var "B"))) = 1);
  check "with its proof it is not" (listed (with_proofs 1 (clocked (Var "B"))) = 0);
  check "two loops of one binder and step and ONE proof: both are listed" (listed (with_proofs 1 pair) = 2);
  check "with two proofs neither is" (listed (with_proofs 2 pair) = 0);
  print_endline
    "trip check cases: a loop the check cannot read at all is listed, not passed over; blocks that stride \
     down by a symbol are not taken as apart; blocks that stride up by it are; a declared-step loop is \
     serial by the span check's proof only when every loop of its binder and step has one"
