(** Factory contracts cannot carry a second, independently editable declaration or
    workspace cache. All projections and printed quantities come from one value. *)
type t
val of_fields : (string * int) list -> t
val of_text : string -> t option
val of_text_named : string -> string -> t option
val fields : t -> (string * int) list
val workspace_qubits : t -> int
(** The preset probability that a delivered state is faulty, in parts per 10^15, when declared. *)
val error_rate : t -> int option
val declaration : t -> string
val declaration_named : string -> t -> string
val check_latency : hold_ns:int -> t -> (unit, string) result
val check_request : output_qubits:int -> hold_ns:int -> t -> (unit, string) result
val admit_request : ports:Service_ports.qubits Service_ports.t -> hold_ns:int -> t ->
  (Service_ports.qubits Service_ports.t, string) result
