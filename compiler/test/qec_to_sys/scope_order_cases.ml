(* The order of dependent operations (`Scope_order.c6_order`) on scopes written out by hand: an allocated
   program, and a listing of it with a time for each operation. One case per way two operations can depend on
   each other, each in order and too early. *)
open Formalrv_compile
open Gexpr
open Sysc_ir
module S = Sys_ast

let failures = ref 0

(* the order check's answer: pairs in order, pairs not compared, violations *)
let answer ?(gadgets = []) (allocated : prog list) (listing : S.prog list) : int * int * string list =
  Call_footprints.read_listing gadgets;
  Operation_durations.charged :=
    Some
      (fun (o : S.op) ->
        match o.S.kind with S.Measure _ -> Lit 100 | S.DecodeSyndrome _ -> Lit 60 | _ -> Lit 25);
  Order_report.reset ();
  Scope_order.c6_order "cases" (seq_all allocated) (S.seq_all listing);
  let r = Order_report.current in
  (r.ordered, r.not_compared, r.violations)

let show (ordered, not_compared, violations) =
  Printf.sprintf "%d in order, %d not compared, [%s]" ordered not_compared (String.concat "; " violations)

let expect label want got =
  if want <> got then (
    incr failures;
    Printf.printf "FAIL %s: expected %s, found %s\n" label (show want) (show got))

let too_early what on at ends =
  Printf.sprintf "cases: `%s` starts before an earlier operation on %s ends (at %s, end %s)" what on at ends

(* operations on both sides *)
let data i = QD (Lit i)
let on_data i = S.site_at S.RData (Lit i)
let c first length = { S.rreg = S.CRec; rbase = Lit first; rlen = Lit length }
let h i = Op (G1 ("H", data i))
let h_at at i = S.Op (S.mk ~at ~sites:[ on_data i ] (S.Gate1q "H"))
let measure i bit = Op (Meas (S.BZ, data i, BA (Rec, Lit bit, Lit 1)))
let measure_at at i bit = S.Op (S.mk ~at ~sites:[ on_data i ] ~writes:[ c bit 1 ] (S.Measure S.BZ))
let decode first length = Op (Decode (Lit 1, [ BA (Rec, Lit first, Lit length) ], None))
let decode_at at first length = S.Op (S.mk ~at ~reads:[ c first length ] (S.DecodeSyndrome (Lit 1)))

let plain_cases () =
  expect "two gates on one qubit, one after the other" (1, 0, [])
    (answer [ h 0; h 0 ] [ h_at (Lit 0) 0; h_at (Lit 25) 0 ]);
  expect "the second one a nanosecond early"
    (0, 0, [ too_early "g1:H:data:0" "data:[0]" "24" "25" ])
    (answer [ h 0; h 0 ] [ h_at (Lit 0) 0; h_at (Lit 24) 0 ]);
  expect "two gates on two qubits at one time" (0, 0, [])
    (answer [ h 0; h 1 ] [ h_at (Lit 0) 0; h_at (Lit 0) 1 ]);
  expect "symbolic times of one form, a literal apart" (1, 0, [])
    (answer [ h 0; h 0 ] [ h_at (Var "t") 0; h_at (Add (Var "t", Lit 25)) 0 ]);
  expect "times that nothing orders" (0, 1, []) (answer [ h 0; h 0 ] [ h_at (Var "t") 0; h_at (Var "u") 0 ])

let record_cases () =
  expect "a decode after the measurement it reads" (1, 0, [])
    (answer [ measure 0 5; decode 4 3 ] [ measure_at (Lit 0) 0 5; decode_at (Lit 100) 4 3 ]);
  expect "a decode before the measurement ends"
    (0, 0, [ too_early "decode:1:c[4+3]" "c:[5]" "99" "100" ])
    (answer [ measure 0 5; decode 4 3 ] [ measure_at (Lit 0) 0 5; decode_at (Lit 99) 4 3 ]);
  expect "a decode of other records" (0, 0, [])
    (answer [ measure 0 5; decode 6 3 ] [ measure_at (Lit 0) 0 5; decode_at (Lit 0) 6 3 ]);
  expect "two decodes of one record: a decode holds what it reads"
    (0, 0, [ too_early "decode:1:c[0+1]" "c:[0]" "10" "60" ])
    (answer [ decode 0 1; decode 0 1 ] [ decode_at (Lit 0) 0 1; decode_at (Lit 10) 0 1 ])

(* a loop is one item of its scope, from its first start to its last end *)
let loop_cases () =
  let loop = For ("i", Lit 0, Lit 3, h 0) in
  let loop_at at = S.ForRange ("i", Lit 0, Lit 3, Lit 50, h_at at 0) in
  expect "a gate after a loop's last trip" (1, 0, [])
    (answer [ loop; h 0 ] [ loop_at (Lit 0); h_at (Lit 125) 0 ]);
  expect "a gate before the last trip ends"
    (0, 0, [ too_early "g1:H:data:0" "data:[0]" "100" "125" ])
    (answer [ loop; h 0 ] [ loop_at (Lit 0); h_at (Lit 100) 0 ]);
  expect "a loop that starts too early"
    (0, 0, [ too_early "an operation of a loop or guard" "data:[0]" "10" "25" ])
    (answer [ h 0; loop ] [ h_at (Lit 0) 0; loop_at (Lit 10) ]);
  expect "a loop that the listing does not have" (0, 1, []) (answer [ h 0; loop ] [ h_at (Lit 0) 0 ])

(* a call's cells are known as a hull over its whole interval: too early is not a violation *)
let call_cases () =
  let gadget body =
    {
      S.gname = "g";
      gformals = [ "a" ];
      gspan = Lit 200;
      gbody = body;
      gtotals = { S.t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 };
    }
  in
  let on_formal e = S.Op (S.mk ~sites:[ S.site_at S.RData e ] (S.Gate1q "H")) in
  let over_formal = gadget (S.ForRange ("i", Lit 0, Lit 4, Lit 25, on_formal (Add (Var "a", Var "i")))) in
  let guarded = Guard ([ BA (Rec, Lit 9, Lit 1) ], Call ("g", [ Lit 10 ]))
  and guarded_at at = S.Guard ([ c 9 1 ], S.Call ("g", [ Lit 10 ], Lit at)) in
  let after_gate at = answer ~gadgets:[ over_formal ] [ h 13; guarded ] [ h_at (Lit 0) 13; guarded_at at ] in
  expect "a call on a qubit of its footprint, in order" (1, 0, []) (after_gate 25);
  expect "a call that starts too early is not compared" (0, 1, []) (after_gate 0);
  expect "a call past its footprint" (0, 0, [])
    (answer ~gadgets:[ over_formal ] [ h 14; guarded ] [ h_at (Lit 0) 14; guarded_at 0 ]);
  expect "a callee with no footprint" (0, 1, [])
    (answer
       ~gadgets:[ gadget (on_formal (Mul (Var "a", Var "a"))) ]
       [ h 14; guarded ]
       [ h_at (Lit 0) 14; guarded_at 0 ])

(* a callee's addresses are read under the callee's own facts: its frame `a` at or above `b` *)
let fact_cases () =
  let gadget address =
    {
      S.gname = "g";
      gformals = [ "a"; "b" ];
      gspan = Lit 200;
      gbody = S.Op (S.mk ~sites:[ S.site_at S.RData address ] (S.Gate1q "H"));
      gtotals = { S.t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 };
    }
  in
  let footprint ~facts address =
    Hashtbl.reset Scope_facts.frame_facts;
    if facts then Hashtbl.replace Scope_facts.frame_facts "g" [ ("a", "b", Lit 4) ];
    let gadget = gadget address in
    Call_footprints.read_listing [ gadget ];
    Fun.protect ~finally:(fun () -> Hashtbl.reset Scope_facts.frame_facts) @@ fun () ->
    Option.map
      (List.map (fun (c : Call_footprints.cells) -> (c.space, c.formal, c.first, c.past)))
      (Call_footprints.of_gadget gadget)
  in
  let expect label want got =
    if want <> got then (
      incr failures;
      Printf.printf "FAIL %s\n" label)
  in
  let through_b = Add (Sub (Var "a", Var "b"), Var "b") in
  expect "(a - b) + b is a where a >= b + 4" (Some [ ("data", "a", 0, 1) ]) (footprint ~facts:true through_b);
  expect "and no formal plus a number where nothing orders them" None (footprint ~facts:false through_b);
  expect "a - 2 lies below the formal: no footprint" None (footprint ~facts:true (Sub (Var "a", Lit 2)))

(* two loops over exclusive presences are one dispatch of the listing, each arm a scope *)
let presence_cases () =
  let present = Sub (Lit 1, Sub (Lit 1, Var "x")) in
  let absent = Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, Var "x"))) in
  let pair = [ For ("p", Lit 0, present, seq (h 0) (h 0)); For ("q", Lit 0, absent, h 1) ] in
  let dispatch second =
    [ S.Case (present, [ (1, S.Seq (h_at (Lit 0) 0, h_at (Lit second) 0)); (0, h_at (Lit 0) 1) ]) ]
  in
  expect "a merged pair of presences, in order" (1, 0, []) (answer pair (dispatch 25));
  expect "an operation of an arm that starts too early"
    (0, 0, [ too_early "g1:H:data:0" "data:[0]" "20" "25" ])
    (answer pair (dispatch 20))

let () =
  plain_cases ();
  record_cases ();
  loop_cases ();
  call_cases ();
  fact_cases ();
  presence_cases ();
  Operation_durations.reset ();
  (match Scope_order.c6_order "cases" Skip S.Skip with
  | () ->
      incr failures;
      print_endline "FAIL a check without the operations' durations runs"
  | exception Failure _ -> ());
  if !failures > 0 then exit 1;
  print_endline "ok   the order of dependent operations: gates, records, loops, calls and presences"
