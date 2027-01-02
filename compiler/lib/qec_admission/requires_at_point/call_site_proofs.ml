(* A clause proved at every call site of its gadget.

   A gadget with more distinct calls than the limit cannot be decided by enumeration.  Each of its calls is made at one
   of its call sites in the text, inside a run of the calling unit and inside the trips of the loops around the site.
   So a clause holds at every call when, at every site, it follows from the calling unit's own `requires` (which hold
   in every run of that unit, if they hold at all: `Requires_at_point.established`) and from `lo <= v < hi` for each
   loop around the site, for every value of the names involved.

   The provers are the staged compiler's (linear forms over the naturals with truncated subtraction, and polynomials);
   they prove or fail to prove, and what they do not prove stays not decided.  The clause's own quantified names are
   given fresh names, each with its range; its premises are assumed; one alternative has to be proved. *)

open Gexpr
open Call_sites

(* the clause at a site's arguments *)
type goal = {
  quantified : (idx * idx) list; (* a fresh name below its bound *)
  premise : Requires.atom list;
  alternatives : Requires.atom list;
}

let fresh = ref 0

let goal_at (site : site) (c : Requires.clause) : goal =
  let fresh_name (v, _) =
    incr fresh;
    (v, Var (Printf.sprintf "rq_all%d" !fresh))
  in
  let renamed = List.map fresh_name c.qvars in
  let here e = fold (subst_idx site.args (subst_idx renamed e)) in
  let atom (a : Requires.atom) = { a with lhs = here a.lhs; rhs = here a.rhs } in
  {
    quantified = List.map (fun (v, bound) -> (List.assoc v renamed, here bound)) c.qvars;
    premise = List.map atom c.premise;
    alternatives = List.map atom c.disj;
  }

let below (x, bound) = (bound, Add (x, Lit 1))
let range (l : loop) = [ (Var l.var, l.lo); below (Var l.var, l.hi) ]

(* The scalar inputs that the caller's preconditions or the goal name, at their values: the proof is of this instance
   (a precondition written with `ppBase` meets an argument written 1631). *)
let inputs_named (point : Point_values.t) (requires : Requires.t) (goal : goal) : (idx * idx) list =
  let in_atoms = List.concat_map Clause_at_point.atom_vars in
  let named =
    in_atoms (goal.premise @ goal.alternatives)
    @ List.concat_map (fun (c : Requires.clause) -> in_atoms (c.premise @ c.disj)) requires
  in
  List.concat_map
    (fun v ->
      match Hashtbl.find_opt point.inputs v with
      | Some (Scalar k) when Z.fits_int k -> [ (Var v, Lit (Z.to_int k)); (Lit (Z.to_int k), Var v) ]
      | _ -> [])
    (List.sort_uniq compare named)

(* The terms at which the calling unit's quantified preconditions are read: the indices in scope and their neighbours,
   the site's arguments, and 0 (`for all t < n: B + 3*t + 1 <= top` gives the callee's bound at t = v + 1 under a loop
   over v < n - 1). *)
let terms_in_scope (site : site) (goal : goal) : idx list =
  let around x = [ x; fold (Add (x, Lit 1)); fold (Sub (x, Lit 1)) ] in
  List.sort_uniq compare
    ((Lit 0 :: List.concat_map (fun l -> around (Var l.var)) site.loops)
    @ List.concat_map (fun (x, _) -> around x) goal.quantified
    @ List.concat_map (fun (_, a) -> around (fold a)) site.args)

let difference (x, y) = Linear_facts.fsub (Exact_forms.exact (fold x)) (Exact_forms.exact (fold y))

(* [k] with `x >= y` for each pair, each read under the facts before it (a bound `hi - 1` is exact once `hi >= 1` is
   known) *)
let knowing ?(ne = []) pairs k = Linear_bounds.with_facts ~ge:(List.map difference pairs) ~ne k

let proved_at (point : Point_values.t) (requires : Requires.t) (c : Requires.clause) (site : site) : bool =
  let goal = goal_at site c in
  let ranges = List.concat_map range site.loops and quantified = List.map below goal.quantified in
  let premise = List.concat_map Linear_bounds.ge_pairs_of_atom goal.premise in
  let inputs = inputs_named point requires goal in
  let pairs = inputs @ Linear_bounds.ge_pairs requires @ ranges @ quantified @ premise in
  let at_least a b =
    (match Exact_forms.lit_diff a b with Some k -> k >= 0 | None -> false)
    || Either_prover.at_least pairs a b
  in
  let greater a b = at_least a (fold (Add (b, Lit 1))) in
  let proved ({ lhs = x; rhs = y; rel } : Requires.atom) =
    match rel with
    | Le -> at_least y x
    | Lt -> greater y x
    | Eq -> at_least y x && at_least x y
    | Ne -> Conditional_facts.known_distinct x y || greater y x || greater x y
  in
  Linear_bounds.without_facts @@ fun () ->
  Linear_bounds.under_requires (Some requires) @@ fun () ->
  knowing inputs @@ fun () ->
  knowing ranges @@ fun () ->
  knowing quantified @@ fun () ->
  let distinct =
    List.filter_map
      (fun (a : Requires.atom) -> if a.rel = Ne then Some (difference (a.lhs, a.rhs)) else None)
      goal.premise
  in
  knowing premise ~ne:distinct @@ fun () ->
  Conditional_facts.with_quantified (Conditional_facts.quantified_of requires) @@ fun () ->
  let ge, ne = Conditional_facts.instances (terms_in_scope site goal) in
  Linear_bounds.with_facts ~ge ~ne @@ fun () -> List.exists proved goal.alternatives

(* The units that call [gadget], when the clause is proved at each of its call sites: the proof rests on their
   preconditions. *)
let callers (sites : Call_sites.t) (gadget : string) (c : Requires.clause) : string list option =
  let requires_of unit_name =
    match Qec_ast.find_gadget sites.file unit_name with Some g -> g.grequires | None -> []
  in
  let proved site = try proved_at sites.point (requires_of site.caller) c site with _ -> false in
  match of_gadget sites gadget with
  | [] -> None
  | all when List.for_all proved all -> Some (List.sort_uniq compare (List.map (fun s -> s.caller) all))
  | _ -> None
