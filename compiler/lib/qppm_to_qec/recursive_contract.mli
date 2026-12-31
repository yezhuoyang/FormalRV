(** Checked structural recursion, separate from mutable code emission. *)
exception Refused of string

(* Carries the analyzed gadget's formal/actual association. It cannot be forged
    or paired with another gadget at the solver boundary. *)
type t

val rank : t -> string
val name : t -> string
val formals : t -> string list

type resources = {
  syndrome : Gexpr.idx;
  physical : Gexpr.idx;
  logical : Gexpr.idx;
  records : Gexpr.idx;
  source : Gexpr.idx;
}

val child_count : Qppm_ast.gadget -> int
val analyze : Qppm_ast.gadget -> t option
val solve : t -> resources -> resources

type report = {
  name : string;
  formals : string list;
  rank : string;
  children : int;
  actuals : Gexpr.idx list list;
  local : resources;
  solved : resources;
}

val solve_report : t -> resources -> report

(** The actual QEC body must preserve the positive-rank protection that licenses zero-sized recursive
    reservations. Parameter loops may establish positivity; runtime guards cannot. *)
val emitted_guarded : t -> Qec_ast.prog -> bool
