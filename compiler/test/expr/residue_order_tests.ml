(* Residue_order against all values: what it shows of two block indices holds at every value of their names that
   has the known remainder, and a remainder it excludes has none. *)
open Formalrv_compile
open Gexpr

let random = Random.State.make [| 20270102 |]
let below n = Random.State.int random n
let top = 9
let value (i, j) = idx_eval (function "i" -> i | "j" -> j | v -> failwith v)
let points = List.concat_map (fun i -> List.init top (fun j -> (i, j))) (List.init top Fun.id)

(* a·i + b·j + c, and at times less a number, where the subtraction can stop at 0 *)
let wire () =
  let sum = Add (Add (Mul (Lit (below 4), Var "i"), Mul (Lit (below 3), Var "j")), Lit (below 6)) in
  if below 4 = 0 then Sub (sum, Lit (1 + below 4)) else sum

let index x n =
  match below 4 with
  | 0 -> Div (x, Lit n)
  | 1 -> Add (Div (x, Lit n), Lit (1 + below 3))
  | 2 -> Sub (Div (x, Lit n), Lit (1 + below 3))
  | _ -> Lit (below 5)

let () =
  let shown = ref 0 and missed = ref 0 and excluded = ref 0 in
  for _ = 1 to 20_000 do
    let n = 1 + below 5 in
    let x = wire () and y = wire () in
    let r = below n and s = below n in
    let a = index x n and b = index (if below 2 = 0 then x else y) n in
    let least = below 3 in
    let hyps = [ (Lit least, Var "i"); (Add (Var "i", Lit 1), Lit top); (Add (Var "j", Lit 1), Lit top) ] in
    let le p q = Nat_inequality.le ~hyps ~monus:true p q in
    let here =
      List.filter (fun ((i, _) as p) -> i >= least && value p x mod n = r && value p y mod n = s) points
    in
    let holds = List.for_all (fun p -> value p a < value p b) here in
    if Residue_order.below ~le [ (x, n, r); (y, n, s) ] a b then (
      incr shown;
      if not holds then failwith (Printf.sprintf "%s < %s does not hold" (pp a) (pp b)))
    else if holds && here <> [] then incr missed;
    if not (Residue_order.possible x n r) then (
      incr excluded;
      if List.exists (fun p -> value p x mod n = r) points then
        failwith (Printf.sprintf "%s mod %d can be %d" (pp x) n r))
  done;
  Printf.printf
    "residue order: %d shown, %d that hold at the points tried not shown, %d remainders excluded\n" !shown
    !missed !excluded;
  (* the square step's wires 2·i + 2, four a block: block 0 is another one where the remainder is 0, and may be the
     same one where it is 2; an odd remainder has no trip *)
  let x = Add (Mul (Var "i", Lit 2), Lit 2) in
  let le p q = Nat_inequality.le p q in
  let apart r = Residue_order.below ~le [ (x, 4, r) ] (Lit 0) (Div (x, Lit 4)) in
  assert (apart 0 && not (apart 2));
  assert (List.map (Residue_order.possible x 4) [ 0; 1; 2; 3 ] = [ true; false; true; false ]);
  assert (!shown > 1_000 && !excluded > 100)
