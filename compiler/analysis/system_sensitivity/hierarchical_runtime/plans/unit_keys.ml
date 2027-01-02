(* What the plans of every layer share: the names of units, the charge that
   names a unit instance, and the variables that key a unit's memo. *)
open Formalrv_compile

(* A unit: the call of a gadget, or a run of statements with its number. *)
type unit_key = Unit_gadget of string | Unit_segment of int

let is_run = function Unit_segment _ -> true | Unit_gadget _ -> false

(* A unit with too many events for one event list: a gadget, or a run named `owner#number`. *)
exception Unit_too_large of string

(* The program's own statements, as the owner of runs. *)
let program_name = "program"

(* The label of a run: its owner and its number. *)
let run_label owner number = Printf.sprintf "%s#%d" owner number
let is_run_label label = String.contains label '#'

(* The gadget a label belongs to: the owner of a run, or the gadget itself. *)
let unit_of_label label =
  match String.index_opt label '#' with Some i -> String.sub label 0 i | None -> label

(* The gadget in whose frame the unit runs, when that is not its own. *)
let owner unit label = if is_run unit then Some (unit_of_label label) else None

(* A run that only moves its data: the positions of its data from the lowest
   one, and the value of every other expression. *)
type relocation_key = int list * Event_index.slot list

(* The base of every name that decides no event and no wire: a source cell's
   place and a record-only offset. It is above the constants that data
   addresses subtract (the hot register's 1,280) and small enough that products
   of record offsets stay in range. A record offset that still truncates can
   only merge record identities within one unit, which adds dependencies and
   never removes one (Lean: FormalRV.Resource.Runtime.valid_of_rename). *)
let record_base = 1 lsl 16

(* The charge tag whose count is the instance id of a registered unit. *)
let id_tag = "runtime_unit_id"

(* The charge tag whose count is the instance that holds a guard's records:
   what a plan puts under a guard waits for them (Longest_path). *)
let guard_tag = "runtime_guard_records"

(* The variables of a source cell's index [e] that the index does not read as
   a plain sum: both sides of a product of two expressions with variables, and
   everything under a power, a quotient, a remainder, a table index, a
   comparison or a bounded sum. A cell moves with a placement only through
   sums, differences and products by a number (Event_index.Moved), so these
   are keyed by their values, like the variables that decide events. *)
let rec rigid_vars (e : Gexpr.idx) : string list =
  let vars = Sysc_ir.expr_vars in
  match e with
  | Gexpr.Lit _ | Var _ -> []
  | Add (a, b) | Sub (a, b) -> rigid_vars a @ rigid_vars b
  | Mul (a, b) -> if vars a <> [] && vars b <> [] then vars a @ vars b else rigid_vars a @ rigid_vars b
  | Pow (a, b) | Div (a, b) | Mod (a, b) | Sum (_, a, b) -> vars a @ vars b
  | Arr (_, a) | TableMax (_, a) -> vars a
  | IfLt (a, b, c, d) -> vars a @ vars b @ rigid_vars c @ rigid_vars d
  | RecBand (a, b, c) -> vars a @ vars b @ vars c

(* The direct subexpressions of [e], the bound and the body of a sum among them. *)
let parts (e : Gexpr.idx) : Gexpr.idx list =
  match e with
  | IfLt (a, b, c, d) -> [ a; b; c; d ]
  | Sum (_, a, b) -> [ a; b ]
  | RecBand (a, b, c) -> [ a; b; c ]
  | e -> Gexpr.children e

let rec idx_mentions_tables tables (e : Gexpr.idx) =
  match e with
  | Arr (n, a) | TableMax (n, a) -> List.mem n tables || idx_mentions_tables tables a
  | e -> List.exists (idx_mentions_tables tables) (parts e)

(* The variables of [e] outside reads of unavailable tables. The extractor
   bounds such a read by the table's range and never evaluates its index, so
   a variable that occurs only there cannot change a unit's events. *)
let key_vars tables (e : Gexpr.idx) =
  let rec strip (e : Gexpr.idx) : Gexpr.idx =
    match e with
    | (Gexpr.Arr (n, _) | TableMax (n, _)) when List.mem n tables -> Lit 0
    | Sum (v, a, b) -> Sum (v, strip a, strip b)
    | _ -> Gexpr.map_children strip e
  in
  Sysc_ir.expr_vars (if idx_mentions_tables tables e then strip e else e)
