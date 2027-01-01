(* The window pass under `lp-windows` (Surgery_windows_pass with Lp_surgery): a loop of CCZ-style teleports is lowered to
   windows over a data block and its port blocks, admitted (operand families, scalar scope, the surgery certificate with
   its statement checks) and compiled by the staged compiler.  On a code with residual pairs a window is refused while a
   wire of the file may sit on a residual label; laid out on the canonical labels (`--wires-per-block`,
   Lowering_context.wires_per_block) it is built, and names the residual rows it also measures among its products.  With
   `window-runs` the windows of a run of blocks that repeat are one loop over the run, and a loop that reads their outcomes
   is not cut.  Every windowed stage is compared with its serial stage (Qec_window_trace): the same logical operations on
   every qubit and outcome; a window on other labels, on another block or over another block's trips, and a reader of
   another bit, are refused. *)

open Formalrv_compile
open Lp_window_stages

let no_residual_pair () =
  let serial, r = lower_with b36 s36 ~trips:4 windows in
  match r with
  | Error m -> check ("LP36: the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "LP36: two windows, one for each letter" (List.mem "surgery-windows: 2 windows of 2 shapes" log);
      check "LP36: a window's products are a family over the trips, each with its port"
        (has out " = surgery ALL k from 0 to 4 . Z[LogicData[0][k]] Z[LogicalAncilla[k*3 + "
        && has out " = surgery ALL k from 0 to 4 . X[LogicData[0][k + 4]] Z[LogicalAncilla[k*3 + ");
      check "LP36: a thickened window's system declares flux rows on its bridge qubits"
        (has out "  flux[" && has out " bridge[");
      admitted "LP36: the windowed stage is admitted" out;
      same_trace "LP36" serial out;
      refused_trace "LP36: a window on other labels" serial out
        (replace ". Z[LogicData[0][k]] Z[LogicalAncilla[" ". Z[LogicData[0][3 - k]] Z[LogicalAncilla[" out);
      refused_trace "LP36: a window on another block" serial out
        (replace ". Z[LogicData[0][k]] Z[LogicalAncilla[" ". Z[LogicData[1][k]] Z[LogicalAncilla[" out);
      refused_trace "LP36: a frame on another bit than its product's" serial out
        (replace "frame on c[k + " "frame on c[k + 1 + " out);
      ignore (staged "LP36: the serial stage" 468 serial);
      check "LP36: the staged compiler lowers the windows into round units"
        (in_round_units (staged "LP36: the windowed stage" 468 out))

(* no statement of the stage names a label past the first [kc] of a block *)
let idle text kc =
  Window_shapes.residual_idle (Qec_text_input.parse text) ~families:[ "LogicData"; "LogicalAncilla" ] ~kc

(* on a layout of 26 wires a block, a wire may sit on a residual label *)
let residual_labels () =
  let wide, refused = lower_with bt st ~trips:3 windows in
  check "toy: on a layout of 26 wires a block a window that also measures residual rows is refused"
    (match refused with
    | Error m ->
        has m "names the label (rv_database + k)%26 of a LogicData block" && has m "--wires-per-block 20"
    | Ok _ -> false);
  check "toy: the residual labels are not idle in that stage"
    (match idle wide 20 with Error _ -> true | Ok () -> false);
  check "toy: a layout of more wires than the block's labels is refused"
    (match with_wires_per_block 27 (fun () -> lower_with bt st ~trips:3 []) with
    | exception Failure m -> has m "--wires-per-block 27"
    | _ -> false)

(* laid out on the 20 canonical labels *)
let residual_rows () =
  let serial, r = lower_with bt st ~trips:3 windows in
  check "toy: laid out on the 20 canonical labels, a wire's label is a remainder by 20"
    (has serial "Z[LogicData[(rv_database + k)/20][(rv_database + k)%20]]");
  check "toy: the residual labels are idle in that stage, and not when 19 labels are canonical"
    (idle serial 20 = Ok () && match idle serial 19 with Error _ -> true | Ok () -> false);
  match r with
  | Error m -> check ("toy: on that layout the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "toy: two windows" (List.mem "surgery-windows: 2 windows of 2 shapes" log);
      check "toy: a window lists its trips' products one by one"
        (has out " = surgery Z[LogicData[0][0]] Z[LogicalAncilla["
        && has out "][0]] & Z[LogicData[0][1]] Z[LogicalAncilla["
        && not (has out " = surgery ALL "));
      check
        "toy: then the residual rows of the data block's two columns, and of its two rows in the X window, \
         each a product of its own"
        (has out "][0]] & Z[LogicData[0][20]] & Z[LogicData[0][21]] & Z[LogicalAncilla["
        && has out "][0]] & X[LogicData[0][22]] & X[LogicData[0][23]] & Z[LogicalAncilla[");
      check "toy: then the residual row of each port block's column"
        (has out "][20]] & Z[LogicalAncilla[" && has out "][20]] on LogicData[0], LogicalAncilla[");
      admitted "toy: the windowed stage is admitted" out;
      same_trace "toy (the residual rows left out)" serial out;
      refused_trace "toy: a residual row measured on a wire's label" serial out
        (replace "& Z[LogicData[0][20]] &" "& Z[LogicData[0][19]] &" out);
      ignore (staged "toy: the serial stage" 100 serial);
      check "toy: the staged compiler lowers the windows into round units"
        (in_round_units (staged "toy: the windowed stage" 100 out))

(* single-body measurements: one window on the data block alone, its two residual rows after the trips *)
let single_body () =
  let serial, r = lower_with ~source:readout bt st ~trips:3 windows in
  match r with
  | Error m -> check ("toy, single-body: the window is built: " ^ m) false
  | Ok (out, log) ->
      check "toy, single-body: one window" (List.mem "surgery-windows: 1 windows of 1 shapes" log);
      check
        "toy, single-body: the window lists its three products and the residual rows of their two columns, \
         on the data block alone"
        (has out
           " = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] & Z[LogicData[0][2]] & Z[LogicData[0][20]] & \
            Z[LogicData[0][21]] on LogicData[0] with ");
      admitted "toy, single-body: the windowed stage is admitted" out;
      same_trace "toy, single-body" serial out;
      ignore (staged "toy, single-body: the serial stage" 100 serial);
      check "toy, single-body: the staged compiler lowers the window into a round unit"
        (in_round_units (staged "toy, single-body: the windowed stage" 100 out))

(* 13 teleports are 26 wires: on the layout of 20 a block they fill two blocks, and the X products fall in both *)
let two_blocks () =
  let serial, r = lower_with bt st ~trips:13 windows in
  match r with
  | Error m -> check ("toy, two blocks: the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "toy, two blocks: a window for the Z products and one in each block for the X products"
        (List.mem "surgery-windows: 3 windows of 3 shapes" log);
      check "toy, two blocks: the second block's window is on labels 0 to 5 of block 1"
        (has out "X[LogicData[1][0]] Z[LogicalAncilla[" && has out "X[LogicData[1][5]] Z[LogicalAncilla[");
      admitted "toy, two blocks: the windowed stage is admitted" out;
      same_trace "toy, two blocks" serial out

(* a block of fewer wires than canonical labels: a trip is in the block of its wire, never in an earlier one *)
let blocks_of_trips () =
  check "four wires a block of 36 labels: the trips of a block are those of its four wires"
    (Surgery_windows.block_runs { Surgery_windows.k = 4; ell = 6; nfree = 6 } ~c:0 ~a:1 ~lo:0 ~hi:12
     = [ (0, 0, 3); (1, 4, 7); (2, 8, 11) ]
    && Surgery_windows.block_runs { Surgery_windows.k = 4; ell = 6; nfree = 6 } ~c:2 ~a:3 ~lo:1 ~hi:5
       = [ (1, 1, 1); (2, 2, 3); (3, 4, 4) ])

(* runs of blocks: 12 teleports on LP36 laid out four wires a block are three blocks for each letter *)
let runs () =
  let serial, block_by_block = lower_with b36 s36 ~trips:12 windows in
  (match block_by_block with
  | Error m -> check ("runs: block by block, the windows are built: " ^ m) false
  | Ok (out, log) ->
      same_trace "runs: block by block" serial out;
      (* a block's window over the trips of the block before it: every product listed is measured (the
          certificate's question), on wires of other trips *)
      refused_trace "runs: block by block, a window over another block's trips" serial out
        (replace " = surgery ALL k from 4 to 8 . Z[LogicData[1][k - 4]] Z[LogicalAncilla[k*3 + "
           " = surgery ALL k from 0 to 4 . Z[LogicData[1][k]] Z[LogicalAncilla[k*3 + " out);
      check "runs: block by block, six windows of two shapes, and each loop that reads them cut in three"
        (List.mem "surgery-windows: 6 windows of 2 shapes" log
        && count out " = surgery " = 6
        && has out " = surgery ALL k from 4 to 8 . Z[LogicData[1][k - 4]] Z[LogicalAncilla[k*3 + "
        && has out "  for 4 <= k < 8:"));
  let _, r = lower_with b36 s36 ~trips:12 (Optional_passes.window_runs :: windows) in
  match r with
  | Error m -> check ("runs: the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "runs: the six windows are two statements, each in a loop over its three blocks"
        (List.mem "surgery-windows: 6 windows of 2 shapes, written as 2 statements" log
        && count out " = surgery " = 2
        && count out "  for 0 <= rv_run_k < 3:" >= 2);
      check
        "runs: a window binds the block of its trip of the run, the labels are the same literals in every \
         trip, the ports and bands move with the trip"
        (has out
           " = surgery ALL k from 0 to 4 . Z[LogicData[rv_run_k][k]] Z[LogicalAncilla[k*3 + rv_run_k*12 + "
        && has out
             " = surgery ALL k from 0 to 4 . X[LogicData[rv_run_k + 3][k]] Z[LogicalAncilla[k*3 + \
              rv_run_k*12 + "
        && has out " on LogicData[rv_run_k + 3], ALL k from 0 to 4 . LogicalAncilla[k*3 + rv_run_k*12 + "
        && has out ") -> c[rv_run_k*4 + ");
      check "runs: no loop that reads the outcomes is cut"
        ((not (has out "  for 4 <= k < 8:")) && not (has out "  for 0 <= k < 4:"));
      admitted "runs: the windowed stage is admitted" out;
      same_trace "runs" serial out;
      refused_trace "runs: a run on the blocks one further" serial out
        (replace ". Z[LogicData[rv_run_k][k]] Z[LogicalAncilla["
           ". Z[LogicData[rv_run_k + 1][k]] Z[LogicalAncilla[" out);
      (* two slots of a statement in a loop must be a literal apart: blocks that print differently are not enough *)
      let apart =
        replace ", ALL k from 0 to 4 . LogicalAncilla[k*3 + rv_run_k*12 + "
          ", ALL k from 0 to 4 . LogicalAncilla[k*rv_run_k + " out
      in
      check "runs: port blocks that are not a literal apart are refused"
        (apart <> out && match admit apart with Error m -> has m "are not a literal apart" | Ok () -> false);
      check "runs: the staged compiler lowers the looped windows into round units"
        (in_round_units (staged "runs: the windowed stage" 468 out))

(* a stride that does not divide the wires of a block: the labels come back every four trips, three blocks on *)
let runs_of_a_stride () =
  let serial, r = lower_with ~source:strided b36 s36 ~trips:12 (Optional_passes.window_runs :: windows) in
  match r with
  | Error m -> check ("runs, stride 3: the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "runs, stride 3: nine windows, the three of a period in one loop over the three periods"
        (List.mem "surgery-windows: 9 windows of 3 shapes, written as 3 statements" log
        && count out "  for 0 <= rv_run_k < 3:" = 1);
      check
        "runs, stride 3: the blocks of a period are three apart from one trip of the run to the next, the \
         labels literal"
        (has out
           " = surgery ALL k from 0 to 2 . Z[LogicData[3*rv_run_k][3*k]] Z[LogicalAncilla[k*3 + rv_run_k*12 \
            + "
        && has out " = surgery ALL k from 0 to 1 . Z[LogicData[rv_run_k*3 + 1][k*3 + 2]] Z[LogicalAncilla["
        && has out " = surgery ALL k from 0 to 1 . Z[LogicData[rv_run_k*3 + 2][k*3 + 1]] Z[LogicalAncilla[");
      admitted "runs, stride 3: the windowed stage is admitted" out;
      same_trace "runs, stride 3" serial out

(* a loop from 1: the frames on the windows' outcomes read the windows' bits, not the merges' old bands (R1 writes
   those `(k - 1)*P + c`, which is not `P k + (c - P)` at k = 0) *)
let loop_from_one () =
  List.iter
    (fun (label, options) ->
      let serial, r = lower_with ~source:from_one b36 s36 ~trips:12 options in
      match r with
      | Error m -> check (label ^ ": the windows are built: " ^ m) false
      | Ok (out, _) ->
          let moved = "frame on c[(k - 1)*80 + 38,(k - 1)*80 + 40) Z[LogicData[(rv_database + k + 14)/4]" in
          check
            (label ^ ": the serial stage's frame reads the merge's outcome in the trip's band")
            (has serial moved);
          check
            (label ^ ": the windowed stage's frame reads the window's bit of its trip")
            ((not (has out moved)) && has out "frame on c[k - 1 + ");
          (* the frame left on the merge's old band, which nothing writes once the merge is in a window *)
          refused_trace
            (label ^ ": a frame left on the moved merge's band")
            serial out
            (replace "frame on c[k - 1 + "
               "frame on c[(k - 1)*80 + 38,(k - 1)*80 + 40) Z[LogicData[(rv_database + k + \
                14)/4][(rv_database + k + 14)%4]]\n\
               \    frame on c[k - 1 + "
               out);
          same_trace label serial out)
    [ ("a loop from 1", windows); ("a loop from 1, runs", Optional_passes.window_runs :: windows) ]

(* a record parity beside the windows: the stage comparison reads it as an operation of its own *)
let beside_a_parity () =
  match lower_with ~source:with_parity b36 s36 ~trips:8 windows with
  | serial, Ok (out, _) ->
      check "a parity beside windows: the stage has both" (has out "surgery" && has out "parity c[");
      same_trace "a parity beside windows" serial out;
      refused_trace "a parity beside windows: another mask" serial out (replace "T[i]" "T[i + 1]" out)
  | _, Error m -> check ("a parity beside windows: the windows are built: " ^ m) false

let () =
  set_layers 2;
  no_residual_pair ();
  residual_labels ();
  with_wires_per_block 20 (fun () ->
      residual_rows ();
      single_body ();
      two_blocks ());
  blocks_of_trips ();
  set_layers 1;
  with_wires_per_block 4 (fun () ->
      runs ();
      runs_of_a_stride ();
      loop_from_one ();
      beside_a_parity ());
  finish "lp_windows"
