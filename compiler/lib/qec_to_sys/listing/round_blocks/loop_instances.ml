(* The facts of a unit's quantified conjuncts at the loops around a point, and the cases of those loops' bounds, for the
   round-block check (L2b). *)

open Gexpr
open Block_env
open Unit_facts
open Call_scopes

(* The unit's quantified conjuncts at the loops around a point.  Each variable v of a conjunct
   `∀ v < h . ...` takes a term proved below the bound (term + 1 <= h, under the scopes' own
   facts and the unconditional conjuncts): a binder of an enclosing loop, the first trip 0, or
   the last trip h - 1 (a peeled or unrolled trip has no binder in scope).  The conjunct's
   comparison at those terms is then a fact there, as `requires_of` gives the unquantified
   ones.  The conjunct speaks of the unit's formals and its own variables only, so a term is
   put for a variable and nothing else is renamed.  Every assignment is a prover call per
   variable: a conjunct with more than 64 assignments (terms to the power of its variables)
   is not instantiated. *)
let instantiate ~(case : facts) ({ env; requires; quantified; _ } : t) (frames : frame list) : facts =
  let binders = List.filter_map (function Loop (_, v, _, _, _) -> Some (Var v) | _ -> None) frames in
  let ctx = Block_goals.context env.goals (facts_of frames @ requires @ case) in
  let few (cl : Requires.clause) =
    let terms = List.length binders + 2 in
    List.fold_left (fun acc _ -> if acc > 64 then acc else acc * terms) 1 cl.Requires.qvars <= 64
  in
  let instances (cl : Requires.clause) =
    let rec assign terms = function
      | [] -> (
          let at e = fold (subst_idx terms e) in
          match cl.Requires.disj with
          | [ a ] -> comparison { a with Requires.lhs = at a.Requires.lhs; rhs = at a.Requires.rhs }
          | _ -> [])
      | (v, bound) :: rest ->
          let h = fold (subst_idx terms bound) in
          List.concat_map
            (fun w ->
              if Block_goals.geq env.goals ctx h (Add (w, Lit 1)) then assign ((v, w) :: terms) rest else [])
            (binders @ [ Lit 0; fold (Sub (h, Lit 1)) ])
    in
    assign [] cl.Requires.qvars
  in
  List.concat_map (fun cl -> if few cl then instances cl else []) quantified

let at_loops ?(case : facts = []) (u : t) (frames : frame list) : facts =
  if u.quantified = [] then [] (* under the facts of a case (`cases_prove`) the instances are found afresh *)
  else if case <> [] then instantiate ~case u frames
  else
    let key =
      String.concat ","
        (List.map
           (function
             | Loop (i, _, _, _, _) -> "l" ^ string_of_int i
             | Guard i -> "g" ^ string_of_int i
             | Arm (i, _, k) -> Printf.sprintf "a%d:%d" i k)
           frames)
    in
    match Hashtbl.find_opt u.instances key with
    | Some r -> r
    | None ->
        let r = instantiate ~case u frames in
        Hashtbl.replace u.instances key r;
        r

(* The cases of the truncated subtractions in the bounds of the loops around a point.  A loop
   bound `min(K, E)` is printed with presences (`1 - (1 - (a - b))`); as a fact it bounds
   nothing until a - b is decided.  For the subtractions a - b of those bounds, inner ones
   first and at most three ([goal] is not tried with more), [goal] is proved in both cases of
   each, a >= b + 1 and b >= a (every natural valuation is in one), under the case's facts,
   which decide the subtraction where the bounds read it (`Block_goals.context` reads the facts under one
   another, so a case of `(a - b) - c` is read under the case of `a - b`).  A presence
   `1 - e` is not a case of its own: it is 0 or 1 once e is decided. *)
let cases_prove (frames : frame list) (goal : facts -> bool) : bool =
  let subs = ref [] in
  let rec walk = function
    | Sub (a, b) ->
        walk a;
        walk b;
        if a <> Lit 1 && not (List.mem (a, b) !subs) then subs := (a, b) :: !subs
    | Add (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
        walk a;
        walk b
    | _ -> ()
  in
  List.iter
    (function
      | Loop (_, _, lo, hi, _) ->
          walk (fold lo);
          walk (fold hi)
      | _ -> ())
    frames;
  let subs = List.rev !subs in
  subs <> []
  && List.length subs <= 3
  &&
  let rec go case = function
    | [] -> goal case
    | (a, b) :: rest -> go ((a, Add (b, Lit 1)) :: case) rest && go ((b, a) :: case) rest
  in
  go [] subs
