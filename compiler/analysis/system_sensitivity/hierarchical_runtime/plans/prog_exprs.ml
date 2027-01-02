(* The index expressions of a .prog body, by what they decide for its units. *)
open Formalrv_compile
open Prog

(* The programs directly inside a statement. *)
let subprograms = function
  | CSeq (a, b) | CIte (_, a, b) -> [ a; b ]
  | CCtrl (_, b)
  | CCif (_, b)
  | CCifPar (_, _, _, _, b)
  | CEmbed (_, b)
  | CForRange (_, _, _, b)
  | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      [ b ]
  | CSkip | CX_ _ | CH _ | CCXg _ | CCCX _ | CRz _ | CMeasure _ | CCall _ -> []

(* [own] of each statement, a statement before the ones inside it. *)
let rec gather own p = own p @ List.concat_map (gather own) (subprograms p)
let of_predicate = function Gexpr.PIsZero e | PNonzero e -> [ e ] | PTestBit (a, b) -> [ a; b ]
let of_placement = function MGen e -> [ e ] | MTable l -> l

let exprs =
  gather (function
    | CSkip | CSeq _ -> []
    | CX_ q | CH q -> [ q ]
    | CCXg (a, b) -> [ a; b ]
    | CCCX (a, b, c) -> [ a; b; c ]
    | CRz (q, k) -> [ q; k ]
    | CCtrl (e, _) | CCif (e, _) | CEmbed (e, _) | CForRangeDown (_, e, _) -> [ e ]
    | CMeasure (q, d) -> [ q; d ]
    | CCifPar (_, n, s, m, _) -> n :: s :: of_predicate m
    | CForRange (_, lo, hi, _) | CForRangeH (_, lo, hi, _) -> [ lo; hi ]
    | CIte (c, _, _) -> of_predicate c
    | CCall (_, args, m) -> args @ of_placement m)

let binders =
  gather (function
    | CCifPar (v, _, _, _, _) | CForRange (v, _, _, _) | CForRangeH (v, _, _, _) | CForRangeDown (v, _, _) ->
        [ v ]
    | _ -> [])

(* Everything but record sites decides events or wires. *)
let data_exprs =
  gather (function
    | CSkip | CSeq _ | CCif _ -> []
    | CX_ q | CH q | CMeasure (q, _) -> [ q ]
    | CCXg (a, b) -> [ a; b ]
    | CCCX (a, b, c) -> [ a; b; c ]
    | CRz (q, k) -> [ q; k ]
    | CCtrl (e, _) | CEmbed (e, _) | CForRangeDown (_, e, _) -> [ e ]
    | CCifPar (_, n, _, m, _) -> n :: of_predicate m
    | CForRange (_, lo, hi, _) | CForRangeH (_, lo, hi, _) -> [ lo; hi ]
    | CIte (c, _, _) -> of_predicate c
    | CCall (_, _, m) -> of_placement m)

(* The indices of the records a body names. *)
let cell_exprs =
  gather (function CMeasure (_, s) | CCif (s, _) | CCifPar (_, _, s, _, _) -> [ s ] | _ -> [])

(* The record base of a gadget's own `c[k]` is no variable. *)
let roles ~unknown_tables p : Formal_roles.roles =
  let cells = cell_exprs p in
  {
    deciding = List.concat_map (Unit_keys.key_vars unknown_tables) (data_exprs p);
    cells = List.filter (( <> ) rec_base_var) (List.concat_map Sysc_ir.expr_vars cells);
    stiff = List.concat_map Unit_keys.rigid_vars cells;
  }

let body ~unknown_tables p : Unit_variables.body =
  { exprs = exprs p; binders = binders p; roles = roles ~unknown_tables p }

let rec calls ?(scope = []) p : Formal_roles.call list =
  match p with
  | CCall (raw, arguments, _) -> [ { callee = callee_of raw; arguments; scope } ]
  | CForRange (v, _, _, b) | CForRangeH (v, _, _, b) | CForRangeDown (v, _, b) -> calls ~scope:(v :: scope) b
  | _ -> List.concat_map (calls ~scope) (subprograms p)

let rec has_loop = function
  | CForRange _ | CForRangeH _ | CForRangeDown _ -> true
  | p -> List.exists has_loop (subprograms p)

let statements p =
  let rec go before = function CSeq (a, b) -> go (go before a) b | CSkip -> before | p -> p :: before in
  List.rev (go [] p)
