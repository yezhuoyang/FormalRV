(* The gadgets that no call reaches once their calls go to copies (`prepare_qec --closed-program`). *)

open Qppm_ast
module Names = Qppm_call_scope.Names

(* what the calls of the program reach, and those of the gadgets [more] *)
let reached ?(more = Names.empty) (file : qppm_file) : Names.t =
  let by_name = Hashtbl.create 256 in
  List.iter (fun g -> Hashtbl.replace by_name g.gname g) file.gadgets;
  let callees body = Option.fold ~none:Names.empty ~some:Qppm_call_scope.callees body in
  Qppm_call_scope.reachable
    (Names.union (callees file.prog_body) more)
    ~callees:(fun name -> callees (Option.map (fun g -> g.gbody) (Hashtbl.find_opt by_name name)))

(** [after] without the gadgets that the copies replaced, and their names: a gadget that the program's calls
    reached in [before], or a copy made since, that no call reaches now. A gadget that no call reached in
    [before] stays: the items of the rotation synthesis are called by the rotations, not by a call statement.
    What such a gadget calls stays with it (a pass before the copies may leave a gadget without a caller, as
    `interleave-carry` leaves the four sweeps of a carry tree it wrote as two: its level gadgets would be
    removed under it). *)
let drop ~(before : qppm_file) (after : qppm_file) : qppm_file * string list =
  let names file = Names.of_list (List.map (fun g -> g.gname) file.gadgets) in
  let uncalled = Names.diff (names before) (reached before) in
  let kept = Names.union uncalled (reached ~more:uncalled after) in
  let gadgets, dropped = List.partition (fun g -> Names.mem g.gname kept) after.gadgets in
  ({ after with gadgets }, List.map (fun g -> g.gname) dropped)
