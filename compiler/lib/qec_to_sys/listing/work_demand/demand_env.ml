(* L2: the unit whose .qec work is counted, and the names of the census entries of its blocks (Work_census). *)

open Gexpr
open Listing_walk
open Work_census

type t = {
  unit : string; (* the unit's name *)
  code : Code.block;
  family : string; (* the data family *)
  count : idx option; (* the blocks of the unit's data register *)
  synth : bool; (* the file has synthesized rotations *)
  families : (string * Code.block * idx) list option;
      (* a multi-code file: the unit's data families (its typed formals), each with its
         declared code and its blocks; None: a single-code file *)
  span : string -> int option; (* the scheduled span (ns) of a round helper of the listing *)
  mutable cadence : int; (* idle entries whose listing count follows the schedule *)
  mutable seam : (Qec_ast.ltarget * string * Qec_ast.fan option) option; (* the open merge *)
}

let is_multi (e : t) : bool = e.families <> None

(* The code of a factor's block: the file's one code; in a multi-code file its family's, and
   the encoded-ancilla code [e.code] for a LogicalAncilla block. *)
let code_of (e : t) (f : Qec_ast.lfactor) : Code.block =
  match (e.families, Qec_ast.lanc_code f.lfam) with
  (* a `LogicalAncilla@CODE` block is one of the declared code CODE *)
  | _, Some name -> (
      match Expand_env.find_code name with
      | Some c -> c
      | None when name = e.code.Code.name -> e.code
      | None -> refusal "the family `%s` names a code the file does not declare" f.lfam)
  | Some fs, None when not (Expand_operands.is_port f) -> (
      match List.find_opt (fun (n, _, _) -> n = f.lfam) fs with
      | Some (_, c, _) -> c
      | None -> refusal "the factor family `%s` is not a declared family of its unit" f.lfam)
  | _ -> e.code

(* the code's name in an entry or a helper's name, which carry it in a multi-code file *)
let tag (e : t) (c : Code.block) : string option = if is_multi e then Some c.Code.name else None

(* the entry of the rounds on the block of factor [f] *)
let rounds_entry (e : t) ?phase (f : Qec_ast.lfactor) : string =
  round_key ~port:(Expand_operands.is_port f) ~code:(tag e (code_of e f)) ~phase

(* The entry of rounds the compiler adds (a re-encoding, idle maintenance): in a multi-code
   file apart from the extractions' own rounds (the listing side: a round into an invented band). *)
let added_entry (e : t) ~port ?phase (c : Code.block) : string =
  let key = round_key ~port ~code:(tag e c) ~phase in
  if is_multi e then key ^ "+" else key

let phase_checks (c : Code.block) (phase : string option) : int =
  try List.length (Code.phase_checks c phase) with Failure m -> refusal "%s" m

(* `d` rounds of every check of the block's own code, and their decode *)
let reencode (e : t) ~port (c : Code.block) : census =
  let r = Lit (Code.rounds c) and per = Lit (Code.check_count c) in
  [ (added_entry e ~port c, r); ("decoded:syndrome+", fold (Mul (r, per))) ]

(* whether a premise (docs/design/PREMISE_LAYER.md) replaced the operation of this name in the unit *)
let premised (e : t) (operation : string) : bool = Hashtbl.mem Expand_premise.premised (e.unit, operation)
