(* What a check knows at a statement: comparisons `a >= b` that hold there, as expressions (so that a
   change of variable can be applied to them) and read into the prover's context. *)

open Gexpr

type t = { ctx : Sysc_prove.ctx; source : (idx * idx) list }

let of_list (facts : (idx * idx) list) : t =
  { ctx = Sysc_prove.assume (Sysc_prove.empty ()) facts; source = facts }

let assume (known : t) (facts : (idx * idx) list) : t =
  { ctx = Sysc_prove.assume known.ctx facts; source = facts @ known.source }

(* every fact rewritten *)
let subst (sub : idx -> idx) (known : t) : t = of_list (List.map (fun (a, b) -> (sub a, sub b)) known.source)

(* The unconditional comparisons of a unit's precondition. *)
let of_requires (requires : Requires.t) : t =
  of_list
    (List.concat_map
       (fun (clause : Requires.clause) ->
         match clause with
         | { Requires.qvars = []; premise = []; disj = [ { Requires.lhs; rel; rhs } ] } -> (
             match rel with
             | Requires.Lt -> [ (rhs, Add (lhs, Lit 1)) ]
             | Requires.Le -> [ (rhs, lhs) ]
             | Requires.Eq -> [ (rhs, lhs); (lhs, rhs) ]
             | Requires.Ne -> [])
         | _ -> [])
       requires)

(* Inside a loop, `lo <= v <= hi - 1`.  A bound too large to multiply out (the presence of a word digit:
   300 KB) gives no fact: the range is then weaker, never wrong. *)
let inside (known : t) (v : string) (lo : idx) (hi : idx) : t =
  let when_small bound fact = if Presence_bounds.small_presence bound then [ fact ] else [] in
  assume known (when_small lo (Var v, lo) @ when_small hi (hi, Add (Var v, Lit 1)))

(* At one parameter point *)

(* A unit's environment at the point as a substitution of the names with one value (a formal first,
   then a program parameter of that name) and the bounds of the names with a range, as facts. *)
let point_subst (env : Sysc_box.env) : (idx -> idx) * (idx * idx) list =
  let env = List.fold_left (fun acc (x, i) -> if List.mem_assoc x acc then acc else (x, i) :: acc) [] env in
  let one = List.filter_map (fun (x, (lo, hi)) -> if hi = Some lo then Some (x, Lit lo) else None) env in
  let ranged =
    List.concat_map
      (fun (x, (lo, hi)) ->
        if hi = Some lo then []
        else (Var x, Lit lo) :: (match hi with Some h -> [ (Lit h, Var x) ] | None -> []))
      env
  in
  ((fun x -> if one = [] then x else fold (subst_idx one x)), ranged)

(* The facts at the point, and the substitution that takes the goal there. *)
let at_point (known : t) (env : Sysc_box.env) : (idx -> idx) * t =
  let sub, ranged = point_subst env in
  (sub, of_list (List.map (fun (a, b) -> (sub a, sub b)) known.source @ ranged))

(* `point-checks` (off unless named): each unit's environment at the parameter point, its formals over the
   instances called there (Sysc_box), then the program's parameters.  The checks of the allocation (C5)
   and of the spans (C6) decide there what their symbolic proofs leave open; what is so proved holds at
   the point, not at every parameter value.  Set for each compile. *)
let point_env : (string -> Sysc_box.env option) ref = ref (fun _ -> None)
let reset () = point_env := fun _ -> None
