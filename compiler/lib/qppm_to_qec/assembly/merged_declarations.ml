(* The merged-code declarations of a `.qec` file: those its bodies use, never a fixed list. A `merged3` that no merge
   produces is a code block declared for nothing. *)

open Qec_ast

(* The numbers of factors of the products merged in [bodies], and the numbers of products of the batches. *)
let used (bodies : prog list) : int list * int list =
  let add n sizes = if List.mem n sizes then sizes else n :: sizes in
  let scan (widths, batches) = function
    | Stmt (MergeBatch (products, Some _)) -> (widths, add (List.length products) batches)
    | Stmt (MergeOp (factors, _) | CondMerge (_, factors, _)) when factors <> [] ->
        (add (List.length factors) widths, batches)
    | _ -> (widths, batches)
  in
  List.fold_left (fold_prog scan) ([], []) bodies

(** The declarations, sorted: name, operand code and number of operands, which are those of the merge site.
    Under a layout the operand code is a family's, so the names are the family-neutral ones. *)
let of_bodies ~(layout : bool) (code : Code.block) (bodies : prog list) : (string * string * int) list =
  let widths, batches = used bodies in
  let merged k =
    if layout then (Qec_families.merged_name k, Qec_families.operand_base, k)
    else (Code.merged_type_name code k, code.Code.name, k)
  and batch t = (Printf.sprintf "batch%d" t, code.Code.name, t) in
  List.sort compare (List.map merged widths @ List.map batch batches)
