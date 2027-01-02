(* P2 expand: what the statements after a block's preparation do with the block. *)

open Expand_env
open Expand_operands

(** Whether the next statement is the layer that lays the fresh block at [b] over logical rows (`transversal
    CX F[b] X[..]`, docs/design/COVER_ACCESS_PROPOSAL.md). The layer commutes with the block's checks, so the
    block's preparation before it is its physical layer alone and the extraction after the layer is its
    rounds. *)
let covers (b : Qec_ast.band) : Qec_ast.prog list -> bool =
  let at_block (cover : Qec_ast.lfactor) =
    Qec_ast.is_lanc cover.Qec_ast.lfam && lit_eq cover.Qec_ast.patch b.Qec_ast.lo
  in
  function
  | Stmt (Transversal { tblocks; _ }) :: _ -> (
      match Qec_ast.transversal_form tblocks with TCover { cover; _ } -> at_block cover | TBlocks _ -> false)
  | Stmt (TransversalFan { ucover; _ }) :: _ -> at_block ucover
  | _ -> false

(** `merge-prep`: whether the next surgery after these statements merges the block at [b]; only the helpers of
    that merge may lie between. *)
let rec merges (b : Qec_ast.band) : Qec_ast.prog list -> bool =
  let at_block (f : Qec_ast.lfactor) = is_port f && lit_eq f.Qec_ast.patch b.Qec_ast.lo in
  function
  | Stmt (Alloc _ | PrepPlus _) :: rest -> merges b rest
  | Stmt (MergeOp (tgt, Some _)) :: _ -> List.exists at_block tgt
  | Stmt (MergeBatch (ts, Some _)) :: _ -> List.exists at_block (List.concat ts)
  | _ -> false
