(** A checked interface followed by its four-space resource summary. Emitted declarations, actual arguments
    and cursor updates use the same signature. *)
exception Refused of string

type signature

val signature : parameters:string list -> data_family:string -> logical_family:string -> signature

(* The same signature with or without the optional source-frame base `rv_srcbase`. *)
val with_source : signature -> bool -> signature

type t

(** Resource widths must be independent of all five hidden placement bases. Violations raise [Refused] before
    a summary can be instantiated. *)
val create : signature -> Resource_frame.t -> t

val formals : t -> string list

(* The source formals alone, in order: what a call's actual arguments bind. *)
val parameters : t -> string list
val widths : t -> Resource_frame.t
val declaration : code:string -> data_blocks:Gexpr.idx -> logical_blocks:Gexpr.idx -> t -> Qec_ast.formal list

(** Successful instantiation binds exactly the source parameters simultaneously. Generated bases and families
    cannot be supplied as user arguments. *)
type invocation

val has_source : t -> bool

(* [source_base]: the caller's own source base (`rv_srcbase`, or 0 in the program); the callee's argument
    is that plus the caller's source cursor. *)
val instantiate :
  ?source_base:Gexpr.idx ->
  actuals:Gexpr.idx list ->
  data_base:Gexpr.idx ->
  start:Resource_frame.t ->
  data_family:string ->
  logical_family:string ->
  self_rank:string option ->
  t ->
  invocation

val bindings : invocation -> (string * Gexpr.idx) list
val arguments : invocation -> Gexpr.idx list
val finish : invocation -> Resource_frame.t
