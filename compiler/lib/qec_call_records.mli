(** A retained call's authored record window, instantiated in the caller.
    The declaration must separately bound the callee's authored records. *)
type t
val instantiate : Qec_ast.gadget -> Gexpr.idx list -> (t, string) result
val endpoint : t -> Gexpr.idx
