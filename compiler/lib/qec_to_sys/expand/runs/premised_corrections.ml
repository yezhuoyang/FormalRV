(* The surgery corrections after a CCZ injection (Jacinto2026) as one premise, `premise=expected_fixup`: on the
   data blocks that their merges name, at the paper's expected cost of the group. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_ladders
open Expand_operands
open Expand_premise

(* A guard on records whose body corrects by surgery: it merges. *)
let correction : Qec_ast.prog -> (Qec_ast.csel list * Qec_ast.prog) option = function
  | Guard (sels, body)
    when sels <> []
         && List.for_all (function Qec_ast.SelNot _ -> false | _ -> true) sels
         && first_merge_name body <> None ->
      Some (sels, body)
  | _ -> None

(* The run of corrections at the head of the list, and what follows it. *)
let rec corrections (items : Qec_ast.prog list) =
  match items with
  | [] -> ([], [])
  | x :: rest -> (
      match correction x with
      | None -> ([], items)
      | Some c ->
          let run, after = corrections rest in
          (c :: run, after))

let rec merge_factors : Qec_ast.prog -> Qec_ast.lfactor list = function
  | Stmt (MergeOp (target, Some _)) -> target
  | Seq (a, b) -> merge_factors a @ merge_factors b
  | ForRange (_, _, _, b) | Guard (_, b) -> merge_factors b
  | _ -> []

(* The records that a body writes: the outcomes of its merges and its logical readouts. *)
let rec written : Qec_ast.prog -> band list = function
  | Stmt (MergeOp (_, Some m)) -> [ qband m.mout ]
  | Stmt (MeasLogical (_, b)) -> [ qband b ]
  | Seq (a, b) -> written a @ written b
  | ForRange (_, _, _, b) | Guard (_, b) -> written b
  | _ -> []

(* One factor for each data block that the bodies merge. *)
let data_blocks bodies : Qec_ast.lfactor list =
  let on_data (f : Qec_ast.lfactor) = (not (is_port f)) && f.lfam <> "LogicalAncilla" in
  List.filter on_data (List.concat_map merge_factors bodies)
  |> List.map (fun (f : Qec_ast.lfactor) -> ((f.lfam, pp (fold f.patch)), f))
  |> List.sort_uniq compare
  |> List.fold_left (fun kept (at, f) -> if List.mem_assoc at kept then kept else (at, f) :: kept) []
  |> List.rev_map snd

(* The premise waits for every record that the guards read, as the guards did, and writes the records of the
   bodies at its end. *)
let guarded_corrections : Statement_run.t =
 fun _ e items ->
  match if premise_on "expected_fixup" then corrections items else ([], items) with
  | ([] | [ _ ]), _ -> None
  | run, rest ->
      let premise =
        match List.length run with
        | 3 -> "expected_fixup"
        | 2 -> "expected_fixup2"
        | n ->
            refuse
              "%s: expected_fixup: a run of %d guarded surgery corrections; the premise prices a group of \
               three (a Toffoli's) or two (a node's AND)"
              e.unit_name n
      in
      ignore (Sysc_machine.premise e.machine premise);
      let pre = flush_pending e in
      let reads = List.concat_map (fun (sels, _) -> sel_bands e sels) run in
      let bodies = List.map snd run in
      let blocks = data_blocks bodies in
      if blocks = [] then refuse "%s: expected_fixup: the guarded corrections merge no data block" e.unit_name;
      List.iter
        (fun body ->
          Option.iter
            (fun name -> Hashtbl.replace premised (e.unit_name, "fixup:" ^ name) ())
            (first_merge_name body))
        bodies;
      premise_noted premise;
      let op = Op (Premise (premise, premise_blocks e blocks, List.concat_map written bodies)) in
      Some ([ pre; Op (Frame (reads, [])); op ], rest)
