exception Invalid of string

(** Move one logical data wire into another and reset the source to logical zero.
    Discards the destination's previous state, including its correlations.
    Spectator logicals are preserved in the ideal channel. Both operands must
    already be encoded. Uses three consecutive fresh source record slots and
    only existing MeasP, Cond, and FrameP constructors. No automatic remapping,
    physical code initialization, distance or fault-tolerance claim is made. *)
val move_and_reset :
  qubits:int -> source:int -> destination:int -> record_base:int -> Qppm_ast.ast

(** Create the Z-correlated isometry |b>_S -> |b,b>_SD while discarding the
    destination's old state and correlations. Both wires are already encoded;
    spectators and source reference entanglement are preserved by the ideal
    isometry. Uses two fresh records. This composes existing PPM operations,
    not the QEC split statement or a physical geometric streaming protocol. *)
val split_z :
  qubits:int -> source:int -> destination:int -> record_base:int -> Qppm_ast.ast

(** Erase the destination branch by measuring X, correcting Z on the source,
    and resetting the destination to encoded |+>. Uses one fresh record.
    On the ZZ=+1 correlated subspace, this reverses split_z, including any
    intervening operation that preserves that subspace (e.g. a Z phase on the
    destination). It is not an inverse on arbitrary two-wire states. The data
    storage remains allocated. No physical fault-tolerance guarantee is made. *)
val erase_z_branch :
  qubits:int -> source:int -> destination:int -> record_base:int -> Qppm_ast.ast
