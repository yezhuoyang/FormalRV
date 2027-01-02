(** Pure placement shared by retained ascending/descending loops and calls. The coordinates count syndrome
    bits, physical qubits, logical blocks, and outcome bits respectively; they must never be combined into one
    namespace. *)
type t = Recursive_contract.resources

val zero : t

type loop = { body : Qec_ast.prog; at : t; finish : t }

(** Advance each coordinate by its corresponding requirement, without substitution or protocol selection.
    Shared by local placement, loops and retained calls. *)
val advance : start:t -> t -> t

(** Shift the body at start + trip*pitch and advance to start + trips*pitch. The caller proves the pitch
    bounds a body and supplies the execution-order trip counter, including for descending source loops. *)
val loop :
  ?has_source:(string -> bool) ->
  start:t ->
  pitch:t ->
  trip:Gexpr.idx ->
  trips:Gexpr.idx ->
  depth:int ->
  Qec_ast.prog ->
  loop

(** Instantiate all widths simultaneously in the caller. Only a self stub uses the positive-rank reservation
    mask; ordinary calls reserve their full frame. *)
val call : start:t -> bindings:(string * Gexpr.idx) list -> self_rank:string option -> t -> t
