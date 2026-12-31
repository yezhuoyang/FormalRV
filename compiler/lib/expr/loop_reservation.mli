(** One admitted loop extent owns the actual trip count and its storage reservation. A generated-looking name
    is only a hint: one unconditional slot requires a structural proof that the natural trip count is at most
    one. *)
type t

(* Sound 0/1 bound for every natural scalar/table environment. Shared by loop
    storage admission and exact guarded-clock simplification. *)
val at_most_one : Gexpr.idx -> bool
val admit : guard_candidate:bool -> lo:Gexpr.idx -> hi:Gexpr.idx -> t
val actual : t -> Gexpr.idx
val reserved : t -> Gexpr.idx
val singleton : t -> bool
