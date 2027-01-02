(* What a lowering of a `.qppm` file gives: the `.qec` file, and what it leaves open. *)

type result = {
  file : Qec_ast.qec_file;
  recursion_contracts : Recursive_contract.report list;
  recursion_layouts : (Recursive_contract.report * Recursive_contract.resources) list;
  drops : Qec_ast.drops;
  refusals : (string * string) list;  (** gadget name, reason *)
  pitched : string list;  (** loops laid out at a bound, not their width *)
  bounds : Gadget_table.bound_obligation list;
  unresolved : string list;  (** guards whose producer is in another unit *)
}

(** What a lowering records beside its output, before it starts; also between two attempts of one compile. *)
let forget_last_attempt () =
  Operand_lowering.unprepared_total := 0;
  Hashtbl.reset Gadget_table.failed;
  Hashtbl.reset Gadget_table.pitched;
  Gadget_table.bound_obligations := [];
  Hashtbl.reset Record_exports.unresolved_slots
