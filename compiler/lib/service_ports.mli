(** One immutable payload owns both its addresses and its resource width. The unit
    markers prevent passing a qubit payload to a record consumer (or conversely).
    Constructors and concatenation are the only ways to create a payload. *)
type bits
type qubits
type 'unit t

val records : Sys_ast.rec_band list -> bits t
val record_items : bits t -> Sys_ast.rec_band list
val qubit_block : Sys_ast.reg -> base:Gexpr.idx -> count:Gexpr.idx -> qubits t
val qubit_items : qubits t -> Sys_ast.site list
val width : 'unit t -> Gexpr.idx
val append : 'unit t -> 'unit t -> 'unit t
val exact : expected:Gexpr.idx -> 'unit t -> (unit, string) result

(** Detect reversed endpoints before natural subtraction loses that information.
    Unknown symbolic order remains a certificate obligation, never a sampled fact. *)
val half_open_width : lo:Gexpr.idx -> hi:Gexpr.idx -> (Gexpr.idx, string) result
val record_range : Sys_ast.creg -> lo:Gexpr.idx -> hi:Gexpr.idx ->
  (bits t, string) result
