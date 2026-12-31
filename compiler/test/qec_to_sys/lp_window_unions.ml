(* Options that put more products in a window, on whole stages (see lp_windows.ml): the windows of two loops on one block
   as one (`joint-windows`), the products of a fix-up under the outcome that selects it (`masked-fixups`), and the ancillas
   of a unit's trips on the labels of shared port blocks (`shared-ports`). *)

open Formalrv_compile
open Lp_window_stages

let layered = [ "route-rounds"; "layered-rounds"; "layered-windows" ]

(* two loops of one unit on wires of one block *)
let joint_windows () =
  let lower second options = lower_with ~source:two_loops b36 s36 ~trips:second (windows @ options) in
  let serial, off = lower 5 [] and _, on = lower 5 [ Optional_passes.joint_windows ] in
  let line_with text subs =
    List.exists (fun l -> List.for_all (has l) subs) (String.split_on_char '\n' text)
  in
  (match (off, on) with
  | Ok (off, off_log), Ok (on, log) ->
      check "joint-windows, off: a window for each product group of each loop, each a family over its trips"
        (List.mem "surgery-windows: 4 windows of 4 shapes" off_log && not (has off " & "));
      check "joint-windows: the windows of the two loops on the block are two windows"
        (List.mem "surgery-windows: 2 windows of 2 shapes" log);
      check
        "joint-windows: a window lists the Z products of the first loop and the X products of the second, \
         each with its port"
        (line_with on
           [
             " = surgery Z[LogicData[0][0]] Z[LogicalAncilla[";
             "& Z[LogicData[0][2]] Z[LogicalAncilla[";
             "& X[LogicData[0][30]] Z[LogicalAncilla[";
             "& X[LogicData[0][33]] Z[LogicalAncilla[";
           ]);
      check "joint-windows: the other lists the X products of the first loop and the Z products of the second"
        (line_with on
           [ " = surgery X[LogicData[0][20]] Z[LogicalAncilla["; "& Z[LogicData[0][8]] Z[LogicalAncilla[" ]);
      admitted "joint-windows: the stage is admitted" on;
      same_trace "joint-windows" serial on;
      refused_trace "joint-windows: a joint window on another label of the second loop" serial on
        (replace "& X[LogicData[0][33]] Z[LogicalAncilla[" "& X[LogicData[0][34]] Z[LogicalAncilla[" on);
      refused_trace "joint-windows: a joint window with another letter on a wire of the first loop" serial on
        (replace "& Z[LogicData[0][2]] Z[LogicalAncilla[" "& X[LogicData[0][2]] Z[LogicalAncilla[" on);
      check "joint-windows: the staged compiler lowers the joint windows into round units"
        (in_round_units (staged "joint-windows: the stage" 468 on))
  | Error m, _ | _, Error m -> check ("joint-windows: the windows are built: " ^ m) false);
  (* the second loop's Z products on q[2 .. 6): wire 2 is the first loop's too *)
  match lower 2 [ Optional_passes.joint_windows ] with
  | _, Ok (out, _) ->
      check "joint-windows: two loops that share a wire are not written side by side" (not (has out " & "))
  | _, Error m -> check ("joint-windows, a shared wire: " ^ m) false

(* a copy of a gadget that keeps a formal: the second loop's Z products are on q[b + j], which the comparison with the
   serial stage cannot read; the first loop, on literal wires, gets no window either *)
let operand_of_a_formal () =
  match lower_with ~source:(two_loops ~formal:true) b36 s36 ~trips:10 windows with
  | _, Ok (out, _) ->
      check "a unit with an operand that names a formal has no window"
        (has out " Z[LogicData[(rv_database + b + j)/36]"
        && has out " Z[LogicData[(rv_database + k)/36]"
        && not (has out " = surgery "))
  | _, Error m -> check ("a unit with an operand that names a formal: " ^ m) false

(* (`fuse-cx` for the serial stage too: [lower_with] lowers it before it sets its options) *)
let lower_fused ~source ~trips options =
  switched Optional_passes.fuse_cx (fun () -> lower_with ~source b36 s36 ~trips (windows @ options))

(* a fix-up under the outcome that selects it *)
let masked_fixups () =
  let lower more = lower_fused ~source:fixed_up ~trips:4 (Optional_passes.trip_bodies :: more) in
  let serial, off = lower [] and _, on = lower [ Optional_passes.masked_fixups ] in
  (* the first selector `^c[..)` of the text, and the text without it, or without any of them *)
  let selector text =
    let rec go i =
      if i + 3 > String.length text then None
      else if String.sub text i 3 = "^c[" then Some (String.sub text i (String.index_from text i ')' - i + 1))
      else go (i + 1)
    in
    go 0
  in
  match (off, on) with
  | Ok (off, off_log), Ok (on, log) ->
      check "masked-fixups, off: the teleport's products are a window, the fix-up stays under its guard"
        (List.mem "surgery-windows: 1 windows of 1 shapes" off_log
        && count off "^c[" = 0
        && has off "    when c[");
      check "masked-fixups: the fix-up's two products with the data are windows too"
        (List.mem "surgery-windows: 3 windows of 3 shapes" log);
      check "masked-fixups: each factor of the two products is under the teleport's outcome as a selector"
        (has on " . Z[LogicData[0][k + 4]]^c["
        && has on " X[LogicData[0][k + 8]]^c["
        && count on " = surgery " = 3
        && match selector on with Some sel -> count on sel = 8 | None -> false);
      admitted "masked-fixups: the stage is admitted" on;
      same_trace "masked-fixups" serial on;
      (match selector on with
      | Some sel ->
          check
            "masked-fixups: a product with one factor under the selector and one under none is refused by \
             the certificate"
            (match admit (replace sel "" on) with Error _ -> true | Ok () -> false);
          refused_trace "masked-fixups: the two products measured whatever the outcome" serial on
            (replace_all sel "" on)
      | None -> check "masked-fixups: a selector in the stage" false);
      let report = staged ~opts:layered "masked-fixups: the stage" 468 on in
      check
        "masked-fixups: the staged compiler lowers the windows into round units, the preparations of the \
         selected rows under their records"
        (in_round_units report)
  | Error m, _ | _, Error m -> check ("masked-fixups: the windows are built: " ^ m) false

(* `shared-ports` and `trip-outcomes`: 14 trips, the CX's target wire q[28 + k] passes into the second block at trip 8 *)
let shared_ports () =
  let lower more =
    lower_fused ~source:fixed_up ~trips:14
      ([ Optional_passes.trip_bodies; Optional_passes.masked_fixups ] @ more)
  in
  let serial, own = lower []
  and _, shared = lower [ Optional_passes.shared_ports ]
  and _, both = lower [ Optional_passes.shared_ports; Optional_passes.trip_outcomes ] in
  match (own, shared, both) with
  | Ok (own, own_log), Ok (shared, log), Ok (both, _) ->
      check
        "shared-ports, off: the ancilla of each trip's fix-up is a block of its own, 14 port blocks a window"
        (List.mem "surgery-windows: 4 windows of 4 shapes" own_log
        && has own ", ALL k from 0 to 14 . LogicalAncilla[");
      check
        "shared-ports: the ancillas of the trips 0 .. 7 are labels of one block and those of 8 .. 13 of a \
         second: six windows"
        (List.mem "surgery-windows: 6 windows of 6 shapes" log);
      check "shared-ports: the control's window has the two blocks as ports, a product on each label"
        (List.exists
           (fun l ->
             has l " = surgery Z[LogicData[0][14]]^c["
             && has l "Z[LogicalAncilla[" && has l "][7]]^c[" && has l "][5]]^c["
             && has l " on LogicData[0], LogicalAncilla[")
           (String.split_on_char '\n' shared));
      check
        "shared-ports: the target's products are a window of each of its two blocks, each with one port block"
        (has shared " = surgery X[LogicData[0][28]]^c[" && has shared " = surgery X[LogicData[1][0]]^c[");
      check "shared-ports: the readouts of a block's labels are one window on it"
        (has shared " = surgery ALL k_l from 0 to 8 . Z[LogicalAncilla["
        && has shared " = surgery ALL k_l from 0 to 6 . Z[LogicalAncilla[");
      check
        "shared-ports: the two blocks are prepared in a loop, no ancilla block is prepared in the loop over \
         the trips"
        (has shared "_s" && not (has shared "for 0 <= k < 14:\n    prepare |+> -> LogicalAncilla"));
      admitted "shared-ports: the stage is admitted" shared;
      same_trace "shared-ports" serial shared;
      refused_trace "shared-ports: a product on another label of the shared block" serial shared
        (replace "][7]]^c[" "][9]]^c[" shared);
      check "trip-outcomes, off: a loop that reads the outcomes of the target's two windows is cut at trip 8"
        (has shared "for 8 <= k < 14:");
      check "trip-outcomes: no loop of the unit is cut"
        ((not (has both "for 8 <= k < 14:")) && has both "for 0 <= k < 14:");
      admitted "trip-outcomes: the stage is admitted" both;
      same_trace "trip-outcomes" serial both;
      check "shared-ports: the staged compiler lowers the windows on shared port blocks into round units"
        (in_round_units (staged ~opts:layered "shared-ports: the stage" 468 both))
  | Error m, _, _ | _, Error m, _ | _, _, Error m -> check ("shared-ports: the windows are built: " ^ m) false

(* a product on a wire that every trip measures is a window a trip *)
let window_a_trip () =
  let lower more =
    lower_with ~source:one_wire b36 s36 ~trips:3
      (windows @ [ Optional_passes.commuting_groups; Optional_passes.trip_bodies ] @ more)
  in
  let serial, off = lower [] and _, on = lower [ Optional_passes.masked_fixups ] in
  let in_loop text sub =
    List.exists
      (fun l -> String.length l > 4 && String.sub l 0 4 = "    " && has l sub)
      (String.split_on_char '\n' text)
  in
  match (off, on) with
  | Ok (off, _), Ok (on, log) ->
      check "a window a trip, off: the products on the shared wire are merges, one trip after another"
        (in_loop off " = merge Z[LogicData["
        && (not (in_loop off " = surgery "))
        && not (has off " = surgery Z[LogicData[0][0]]"));
      check
        "a window a trip: the product on the shared wire is one window in a loop over the trips, its port \
         the trip's"
        (in_loop on " = surgery Z[LogicData[0][0]] Z[LogicalAncilla["
        && has on " on LogicData[0], LogicalAncilla["
        && List.exists (fun l -> has l "a window a trip, trips 0 .. 2") log);
      check "a window a trip: the products on the trips' own wires are one window still"
        (has on " = surgery ALL k from 0 to 3 . X[LogicData[0][k + 4]] Z[LogicalAncilla[");
      admitted "a window a trip: the stage is admitted" on;
      same_trace "a window a trip" serial on;
      refused_trace "a window a trip on another label" serial on
        (replace " = surgery Z[LogicData[0][0]] Z[LogicalAncilla["
           " = surgery Z[LogicData[0][1]] Z[LogicalAncilla[" on);
      check "a window a trip: the staged compiler lowers the loop of windows"
        (in_round_units (staged ~opts:layered "a window a trip: the stage" 468 on))
  | Error m, _ | _, Error m -> check ("a window a trip: the windows are built: " ^ m) false

(* a fix-up under a source cell *)
let fixup_under_a_cell () =
  let lower more =
    lower_fused ~source:released ~trips:4
      ([ Optional_passes.commuting_groups; Optional_passes.trip_bodies; Optional_passes.source_stores ] @ more)
  in
  let serial, off = lower [] and _, on = lower [ Optional_passes.masked_fixups ] in
  match (off, on) with
  | Ok (off, _), Ok (on, _) ->
      check "a fix-up under a source cell, off: it stays under its guard"
        (has off "    when source c[k]:" && count off "^source c[" = 0);
      check
        "a fix-up under a source cell: its two products with the data are windows, each factor under the cell"
        (has on " . Z[LogicData[0][k + 4]]^source c[k] "
        && has on " X[LogicData[0][k + 8]]^source c[k]"
        && count on "^source c[k]" = 8);
      admitted "a fix-up under a source cell: the stage is admitted" on;
      same_trace "a fix-up under a source cell" serial on;
      check
        "a fix-up under a source cell: a product with one factor under the cell and one under none is \
         refused by the certificate"
        (match admit (replace "^source c[k]" "" on) with Error _ -> true | Ok () -> false);
      refused_trace "a fix-up under a source cell: the two products measured whatever the cell" serial on
        (replace_all "^source c[k]" "" on);
      (* under the cell the next trip stores *)
      refused_trace "a fix-up under a source cell: the two products under another trip's cell" serial on
        (replace_all "^source c[k]" "^source c[k + 1]" on);
      check
        "a fix-up under a source cell: the staged compiler lowers the windows, the preparations of the \
         selected rows under the cells"
        (in_round_units
           (staged ~also:"toyRead" ~opts:layered "a fix-up under a source cell: the stage" 468 on))
  | Error m, _ | _, Error m -> check ("a fix-up under a source cell: the windows are built: " ^ m) false

let () =
  set_layers 1;
  joint_windows ();
  operand_of_a_formal ();
  masked_fixups ();
  shared_ports ();
  window_a_trip ();
  fixup_under_a_cell ();
  finish "lp_window_unions"
