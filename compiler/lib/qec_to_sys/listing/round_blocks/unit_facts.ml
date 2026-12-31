(* The facts `a >= b` the round-block check (L2b) reads around a call: of the loops and the dispatch arms, and of the
   unit's carried precondition. *)

open Gexpr
open Block_env

type facts = (idx * idx) list              (* each a >= b *)

let loop_facts v lo hi : facts = [ (Var v, lo); (hi, Add (Var v, Lit 1)) ]

let arm_facts sel k : facts =
  [ (sel, Lit k); (Lit k, sel) ]
  @ (match fold sel, k with
     | Sub (Lit 1, Sub (Lit 1, x)), 1 -> [ (x, Lit 1) ]
     | Sub (Lit 1, Sub (Lit 1, x)), 0 -> [ (Lit 0, x) ]
     | _ -> [])

let expressions (facts : facts) : idx list = List.concat_map (fun (a, b) -> [ a; b ]) facts

let comparison (a : Requires.atom) : facts =
  let x = a.Requires.lhs and y = a.Requires.rhs in
  match a.Requires.rel with
  | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
  | Requires.Le -> [ (y, x) ]
  | Requires.Eq -> [ (y, x); (x, y) ]
  | Requires.Ne -> []

let conjuncts (env : t) (name : string) : Requires.clause list =
  match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) env.q.Qec_ast.gadgets with
  | Some g -> g.Qec_ast.grequires
  | None -> []

(* `site-blocks`: L2b also reads a formal every call of its gadget passes one literal (G25 F30) *)
let site_blocks = ref false

(* a unit's carried precondition: its unconditional comparisons *)
let requires_of (env : t) (name : string) : facts =
  (if not !site_blocks then [] else
   List.concat_map (fun (x, v) -> [ (Var x, v); (v, Var x) ])
     (Option.value ~default:[] (Hashtbl.find_opt (Lazy.force env.site_literals) name)))
  @ List.concat_map (function
      | { Requires.qvars = []; premise = []; disj = [ a ] } -> comparison a
      | _ -> []) (conjuncts env name)

(* A unit's quantified conjuncts with no premise and one comparison, `∀ v_1 < h_1 . ... . x REL y`, which
   `Loop_instances` reads at the loops around a call.  Only sums, products, differences, quotients, remainders and powers
   of names and literals: a conjunct that reads a bounded sum is not instantiated (the substitution does not rename a
   sum's binder, so a term named like it would be captured), nor one with a table read. *)
let quantified_of (env : t) (name : string) : Requires.clause list =
  let rec plain = function
    | Lit _ | Var _ -> true
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> plain a && plain b
    | _ -> false in
  List.filter (fun (cl : Requires.clause) ->
    cl.Requires.qvars <> [] && cl.Requires.premise = []
    && (match cl.Requires.disj with
        | [ a ] -> plain a.Requires.lhs && plain a.Requires.rhs
        | _ -> false)
    && List.for_all (fun (_, bound) -> plain bound) cl.Requires.qvars) (conjuncts env name)

let reset () =
  site_blocks := false
