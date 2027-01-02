(* P2 expand, a body: its statements in order, its loops and its guards. *)

open Sysc_ir
open Expand_env
open Expand_ladders
open Expand_states
open Expand_stmt

(* The runs of statements that are lowered together, tried in this order. *)
let runs : Statement_run.t list =
  [
    Joined_runs.residue_cases;
    Premised_measurements.joint_measurement;
    Premised_measurements.surgery_measurement;
    Premised_rounds.gate_and_rounds;
    Premised_corrections.guarded_corrections;
    Premised_rounds.preparation;
    Joined_runs.preparation_before_merge;
    Joined_runs.readout_before_reset;
    Joined_runs.graph_split;
    Joined_runs.batch_rounds;
    Joined_runs.merge_rounds;
    Joined_runs.readout_choice;
  ]

(* One statement while frames are held: those that a held frame passes, or that handle it themselves (merges,
   readouts), leave it held; before any other the held frames are written. A physical surgery ancilla's
   preparation touches no block; a logical preparation writes those on ports first (it may bring one of their
   blocks online). *)
let expand_under_held (e : env) (s : Qec_ast.stmt) : prog =
  match s with
  | Alloc _ | PrepPlus _ | Extract _ | Split _ | Decode _ | Frame _ | CondFrame _ | ParityRec _ | MergeOp _
  | MeasLogical _ ->
      expand_stmt e s
  | PrepState _ ->
      let pre = release_held e ~keep:(fun h -> not (List.exists Expand_operands.is_port h.htgt)) in
      seq pre (expand_stmt e s)
  | _ ->
      let pre = release_held e in
      seq pre (expand_stmt e s)

let rec expand_prog (e : env) : Qec_ast.prog -> prog = function
  | Skip -> Skip
  | Stmt (Extract _ as s) -> expand_stmt e s
  | Stmt s ->
      let pre = flush_pending e in
      seq pre (if e.held <> [] then expand_under_held e s else expand_stmt e s)
  | Seq _ as p -> expand_list e [] (Qec_ast.items p)
  | ForRange (v, lo, hi, body) ->
      let pre = settled e in
      let saved = scope e in
      let outer = e.loops in
      e.loops <- (v, lo, hi) :: outer;
      let b = Fun.protect ~finally:(fun () -> e.loops <- outer) (fun () -> expand_prog e body) in
      let b = settled_after e b in
      back_to e saved;
      seq pre (For (v, lo, hi, b))
  | Guard (sels, body)
    when List.exists (function Qec_ast.SelNot _ -> true | _ -> false) sels && Qec_ast.frames_only body ->
      expand_prog e (positive_frame_guards sels body)
  | Guard (sels, body) -> expand_guard e sels body
  | Call (name, args) ->
      let pre = settled e in
      seq pre (Expand_call.expand e name args)

(* A list of statements, flattened so that a run is seen whole; [done_] is what came before, the last first. *)
and expand_list e done_ (items : Qec_ast.prog list) : prog =
  match List.find_map (fun (run : Statement_run.t) -> run expand_prog e items) runs with
  | Some (parts, rest) -> expand_list e (List.rev_append parts done_) rest
  | None -> (
      match items with
      | x :: rest -> expand_list e (expand_prog e x :: done_) rest
      | [] -> seq_all (List.rev done_))

(* A guard after the classical read of its own bands. Negated selectors become a negated guard inside the guard
   of the positive ones. *)
and expand_guard e sels body =
  let pre = settled e in
  let negated, positive =
    List.partition_map
      (function
        | Qec_ast.SelNot (Qec_ast.SelNot _) -> refuse "a doubly negated selector"
        | Qec_ast.SelNot s -> Either.Left s
        | s -> Either.Right s)
      sels
  in
  let positive = if negated = [] then sel_bands e positive else List.map (sel_band e) positive
  and negated = List.map (sel_band e) negated in
  let saved = scope e in
  let b = settled_after e (expand_prog e body) in
  back_to e saved;
  let after_read bands guarded = seq (Op (Frame (bands, []))) guarded in
  let b = if negated = [] then b else after_read negated (GuardNot (negated, b)) in
  seq pre (if positive = [] && negated <> [] then b else after_read positive (Guard (positive, b)))
