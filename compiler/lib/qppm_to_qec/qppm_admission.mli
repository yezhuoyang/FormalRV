(** Ordered source passes. Constructors are hidden: analysis cannot be attached to an unrelated source or
    supplied as an unchecked table. Loops/calls remain parametric. *)
exception Refused of string

type named
type scoped
type analyzed
type selected

(** Unique program parameters, gadget names and gadget formals; no reserved names. *)
val check_names : Qppm_ast.qppm_file -> named

(* Reject implicit scalar capture, separate mutable gadget formals from globals,
    normalize loop binders, and check resulting scope before resource analysis. *)
val normalize : named -> scoped

(* Derive conservative write effects from this exact normalized source. *)
val analyze : scoped -> analyzed
val prepare : Qppm_ast.qppm_file -> analyzed
val source : analyzed -> Qppm_ast.qppm_file
val effects : analyzed -> Qppm_effects.table
val declared : analyzed -> string list

(** Bind the complete signed code to this source's selection before sizing. A headerless API source keeps the
    caller's explicit code. *)
val select : Code.block -> analyzed -> selected

val selected_source : selected -> analyzed
val selected_code : selected -> Code.block

(** Compatibility check; this alone does not produce an admitted pass result. *)
val check_reserved_names : Qppm_ast.qppm_file -> unit
