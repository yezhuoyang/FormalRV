(* Where the frame pass stands in a body, with the options and the report of the pass. *)

open Gexpr
open Qppm_ast
open Frame_quarters
open Frame_choices

type pass = {
  rotation_calls : rotation_calls option;
  call_transport : call_transport option;
  import : ast -> quarter list option;  (** the frame that a call leaves, in the caller's terms *)
  entry : ast -> quarter list -> (ast * quarter list) option;
      (** the call of a copy made for an incoming frame, and the frame it then leaves *)
  unroll : int;
  families : bool;
  frame_loops : bool;
  mutable report : report;
}

type t = {
  pass : pass;
  distinct : Ppmc.dwires;
  bounds : (gexpr * gexpr) list;
  outside : ast list;  (** what the enclosing regions run beside this one *)
  in_loop : bool;
}

(** Reads a body after a frame (newest quarter first). [leave] says what becomes of the frame at the end. *)
type region = leave:(quarter list -> ast) -> t -> quarter list -> ast -> ast

let in_trip scope variable lo hi =
  {
    scope with
    distinct = unshadowed scope.distinct variable;
    bounds = loop_bounds scope.bounds variable lo hi;
    in_loop = true;
  }

let in_arm scope predicate holds = { scope with bounds = branch_bounds scope.bounds predicate holds }

(** [p] read through [frame]. *)
let through { pass = { rotation_calls; call_transport; _ }; distinct; bounds; _ } frame p =
  fixed ?rotation_calls ?call_transport ~distinct ~bounds frame p

let is_identity scope frame = identity ~distinct:scope.distinct ~bounds:scope.bounds frame

(** Counts one occurrence of [name] among the report's boundaries. *)
let boundary { pass; _ } name =
  let boundaries = pass.report.boundaries in
  let seen = Option.value ~default:0 (List.assoc_opt name boundaries) in
  pass.report <- { pass.report with boundaries = (name, seen + 1) :: List.remove_assoc name boundaries }

(** The body and the frame it leaves. *)
let traced (region : region) scope frame body =
  let left = ref [] in
  let leave frame =
    left := frame;
    Nop
  in
  let out = region ~leave scope frame body in
  (out, !left)
