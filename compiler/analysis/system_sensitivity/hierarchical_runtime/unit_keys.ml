(* What the plans of every layer share: the charge that names a unit
   instance, and the variables that key a unit's memo. *)
open Formalrv_compile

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

let rec idx_mentions_tables tables (e : Gexpr.idx) =
  match e with
  | Gexpr.Arr (n, a) -> List.mem n tables || idx_mentions_tables tables a
  | TableMax (n, a) -> List.mem n tables || idx_mentions_tables tables a
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      idx_mentions_tables tables a || idx_mentions_tables tables b
  | IfLt (a, b, c, d) -> List.exists (idx_mentions_tables tables) [ a; b; c; d ]
  | Sum (_, a, b) -> idx_mentions_tables tables a || idx_mentions_tables tables b
  | RecBand (a, b, c) -> List.exists (idx_mentions_tables tables) [ a; b; c ]
  | Lit _ | Var _ -> false

(* The variables of [e] outside reads of unavailable tables. The extractor
   bounds such a read by the table's range and never evaluates its index, so
   a variable that occurs only there cannot change a unit's events. *)
let key_vars tables (e : Gexpr.idx) =
  let rec strip (e : Gexpr.idx) : Gexpr.idx =
    match e with
    | (Gexpr.Arr (n, _) | TableMax (n, _)) when List.mem n tables -> Lit 0
    | Arr (n, a) -> Arr (n, strip a)
    | TableMax (n, a) -> TableMax (n, strip a)
    | Add (a, b) -> Add (strip a, strip b)
    | Sub (a, b) -> Sub (strip a, strip b)
    | Mul (a, b) -> Mul (strip a, strip b)
    | Pow (a, b) -> Pow (strip a, strip b)
    | Div (a, b) -> Div (strip a, strip b)
    | Mod (a, b) -> Mod (strip a, strip b)
    | IfLt (a, b, c, d) -> IfLt (strip a, strip b, strip c, strip d)
    | Sum (v, a, b) -> Sum (v, strip a, strip b)
    | RecBand (a, b, c) -> RecBand (strip a, strip b, strip c)
    | Lit _ | Var _ -> e
  in
  Sysc_ir.expr_vars (if idx_mentions_tables tables e then strip e else e)
