(* One admitted data-register declaration, shared by maintenance and totals. *)
type t

val admit : Qec_ast.qec_file -> (t, string) result
val family : t -> string
val blocks : t -> Gexpr.idx option
