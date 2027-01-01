(** A closed scalar contract schema. All fields are mandatory, unique and nonnegative. Parsing, named access
    and printing use the same schema and canonical quantities. *)
type dimension = Count | Time | Bits_per_us | Qubits_per_us | Bits | Ppq

type schema
type t

val schema : (string * dimension) list -> schema
val of_bindings : schema -> (string * int) list -> t
val parse : schema -> string -> t
val bindings : t -> (string * int) list
val get : t -> string -> int
val render : t -> string
