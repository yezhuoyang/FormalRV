(* `point-checks` in L2: an entry the symbolic proof leaves open is decided at the parameter point,
   the listing's lower end against the demand's upper end under each of the unit's environments
   there (`Work_demand.holds_at_point`), and the symbolic attempt is cut after a number of case
   splits (`Sysc_prove.with_split_fuel`).  Pinnacle's pnLoop1 at the point: a census of calls under
   bit-count presences of the loop index, read against a table.  Controls: a demand larger at one
   instance, a hull that does not decide, a name without a value, a goal that needs splits. *)
open Formalrv_compile
open Gexpr

let check label ok =
  if not ok then (
    Printf.printf "FAIL l2 at point: %s\n" label;
    exit 1)

(* [popcount(v + 1) >= 2] for v < 7: the bits of v + 1 at 1, 2 and 4 *)
let bits v = List.map (fun k -> Mod (Div (Add (Var v, Lit 1), Lit k), Lit 2)) [ 1; 2; 4 ]

let two_or_more v =
  Sub (Lit 1, Sub (Lit 1, Sub (List.fold_left (fun a b -> Add (a, b)) (Lit 0) (bits v), Lit 1)))

(* listing: 48 per such v, times the table bit of row t + v; demand: the same, written per bit *)
let listing =
  Mul (Var "W", Sum ("v", Lit 7, Mul (two_or_more "v", Mul (Arr ("T", Add (Var "t", Var "v")), Lit 48))))

let demand =
  Mul (Var "W", Sum ("u", Lit 7, Mul (Arr ("T", Add (Var "t", Var "u")), Mul (two_or_more "u", Lit 48))))

let () =
  Hashtbl.replace Sys_ast.listing_tables "T" [| 1; 0; 1; 1; 0; 1; 1; 1; 0; 1 |];
  let at t w = [ ("t", Sysc_box.point t); ("W", Sysc_box.point w) ] in
  let ok envs a b =
    let r, _, _ = Work_demand.holds_at_point envs a b in
    r
  in
  check "the census meets its demand at each instance of the point"
    (ok [ at 0 3; at 2 3; at 3 1 ] listing demand);
  (match Work_demand.holds_at_point [ at 0 3 ] listing demand with
  | true, ih, iw -> check "the census equals its demand there" (ih = iw && ih = Sysc_box.point (3 * 48 * 3))
  | _ -> check "the census meets its demand at one instance" false);
  check "control: a demand larger at one instance is not met"
    (not (ok [ at 0 3; at 2 3 ] listing (Add (demand, Mul (Sub (Var "t", Lit 1), Lit 1)))));
  check "control: a hull over the table rows does not decide an equality"
    (not (ok [ [ ("t", (0, Some 3)); ("W", Sysc_box.point 3) ] ] listing demand));
  check "control: a name without a value decides nothing"
    (not (ok [ [ ("t", Sysc_box.point 0) ] ] listing demand));
  check "control: no environment decides nothing" (not (ok [] listing demand));
  (* a goal the prover closes only by splitting on a truncated subtraction: a - b + b >= a *)
  let a = Var "a" and b = Var "b" in
  let goal = (Add (Sub (a, b), b), a) in
  check "the goal is proved with its splits" (Sysc_prove.geq (fst goal) (snd goal));
  check "control: no fuel, no split: the goal is not proved"
    (not (Sysc_prove.with_split_fuel 0 (fun () -> Sysc_prove.geq (fst goal) (snd goal))));
  check "the fuel is restored after the cut" (!Sysc_prove.split_fuel = None);
  (* a demand of 0 is met by any listing; equal only where the listing folds to 0 *)
  check "a census against a demand of 0 is more" (Demand_terms.zero_demand listing (Lit 0) = Some `More);
  check "a listing that folds to 0 equals a demand of 0"
    (Demand_terms.zero_demand (Mul (Lit 0, Var "W")) (Mul (Var "W", Lit 0)) = Some `Equal);
  check "control: a demand that is not 0 is left to the proof" (Demand_terms.zero_demand listing demand = None);
  (* `census-forms`: pnLoop1's listing form of a presence p = 1 - (1 - y) under a sum,
     1 - ((p - 1) + (1 - (1 - (1 - y)))), is p; the shallow rules do not enter the sum *)
  let y = Sub (Var "pop", Lit 1) in
  let p = Sub (Lit 1, Sub (Lit 1, y)) in
  let listed = Sub (Lit 1, Add (Sub (p, Lit 1), Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))))) in
  let under body = Mul (Var "W", Sum ("v", Lit 127, Mul (body, Lit 183))) in
  check "the listing's form of a presence is the presence" (fold (Sysc_prove.simp_presence listed) = fold p);
  check "under a sum: the deep rules reach it"
    (fold (Sysc_prove.simp_presence_deep (under listed)) = fold (under p));
  check "control: the shallow rules do not enter a sum"
    (fold (Sysc_prove.simp_presence (under listed)) <> fold (under p));
  check "control: a presence of a non-presence is kept"
    (fold (Sysc_prove.simp_presence_deep (under p)) = fold (under p));
  (* and its literals split over a sum's body, 121 + (33 + (29 + x)), are the demand's 183 + x *)
  let x = Mod (Var "pop", Lit 14) in
  let body lits = Mul (p, List.fold_right (fun k a -> Add (Lit k, a)) lits x) in
  check "census form: the listing's body is the demand's"
    (Demand_terms.census_form
       (under (Mul (listed, List.fold_right (fun k a -> Add (Lit k, a)) [ 121; 33; 29 ] x)))
    = Demand_terms.census_form (under (body [ 183 ])));
  check "control: other literals stay apart"
    (Demand_terms.census_form (under (body [ 121; 33; 28 ]))
    <> Demand_terms.census_form (under (body [ 183 ])));
  (* the summands both share cancel, W1*(a + b + S) against W1*a + W1*(b) + W1*S *)
  let s = under (body [ 183 ]) and a = Mul (Var "D", Lit 183) and b = Mul (Sub (Var "D", Lit 2), Lit 427) in
  let l = Mul (Var "W1", Add (Add (a, b), s))
  and d = Add (Add (Mul (Var "W1", a), Mul (Var "W1", b)), Mul (Var "W1", s)) in
  check "the shared summands cancel to nothing" (Demand_terms.cancel_common l d = (Lit 0, Lit 0));
  (match Demand_terms.cancel_common (Add (l, Var "e")) d with
  | Var "e", Lit 0 -> ()
  | _ -> check "a summand of one side only stays" false);
  check "control: a summand of another factor does not cancel"
    (Demand_terms.cancel_common l (Add (Add (Mul (Var "W1", a), Mul (Var "W1", b)), Mul (Var "W2", s)))
    <> (Lit 0, Lit 0));
  (* a replay's budget per unit: a passed deadline stops the normal form; none set, nothing stops *)
  let big =
    List.fold_left
      (fun a i -> Add (a, Mul (Var ("x" ^ string_of_int i), Lit (i + 1))))
      (Lit 0) (List.init 5000 Fun.id)
  in
  Sysc_prove.deadline := Some (Sys.time () -. 1.0);
  check "a passed deadline stops the normal form"
    (match Sysc_prove.geq big (Lit 0) with _ -> false | exception Sysc_prove.Deadline -> true);
  Sysc_prove.deadline := None;
  check "control: without a deadline the goal is proved" (Sysc_prove.geq (Add (big, Var "y")) (Lit 0));
  print_endline
    "l2 at point: a census is decided at each instance of the point; a larger demand, a hull, an unknown \
     name or no fuel decides nothing"
