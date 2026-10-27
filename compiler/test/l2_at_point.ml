(* `point-checks` in L2: an entry the symbolic proof leaves open is decided at the parameter point,
   the listing's lower end against the demand's upper end under each of the unit's environments
   there (`Sysc_listing.holds_at_point`), and the symbolic attempt is cut after a number of case
   splits (`Sysc_prove.with_split_fuel`).  Pinnacle's pnLoop1 at the point: a census of calls under
   bit-count presences of the loop index, read against a table.  Controls: a demand larger at one
   instance, a hull that does not decide, a name without a value, a goal that needs splits. *)
open Formalrv_compile
open Gexpr

let check label ok = if not ok then (Printf.printf "FAIL l2 at point: %s\n" label; exit 1)

(* [popcount(v + 1) >= 2] for v < 7: the bits of v + 1 at 1, 2 and 4 *)
let bits v = List.map (fun k -> Mod (Div (Add (Var v, Lit 1), Lit k), Lit 2)) [ 1; 2; 4 ]
let two_or_more v =
  Sub (Lit 1, Sub (Lit 1, Sub (List.fold_left (fun a b -> Add (a, b)) (Lit 0) (bits v), Lit 1)))
(* listing: 48 per such v, times the table bit of row t + v; demand: the same, written per bit *)
let listing = Mul (Var "W", Sum ("v", Lit 7, Mul (two_or_more "v", Mul (Arr ("T", Add (Var "t", Var "v")), Lit 48))))
let demand = Mul (Var "W", Sum ("u", Lit 7, Mul (Arr ("T", Add (Var "t", Var "u")), Mul (two_or_more "u", Lit 48))))

let () =
  Hashtbl.replace Sys_ast.listing_tables "T" [| 1; 0; 1; 1; 0; 1; 1; 1; 0; 1 |];
  let at t w = [ ("t", Sysc_box.point t); ("W", Sysc_box.point w) ] in
  let ok envs a b = let (r, _, _) = Sysc_listing.holds_at_point envs a b in r in
  check "the census meets its demand at each instance of the point" (ok [ at 0 3; at 2 3; at 3 1 ] listing demand);
  (match Sysc_listing.holds_at_point [ at 0 3 ] listing demand with
   | (true, ih, iw) -> check "the census equals its demand there" (ih = iw && ih = Sysc_box.point (3 * 48 * 3))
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
  print_endline "l2 at point: a census is decided at each instance of the point; a larger demand, a hull, an unknown name or no fuel decides nothing"
