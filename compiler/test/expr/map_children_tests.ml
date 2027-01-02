(* `map_children`: every constructor keeps its shape, its subexpressions are mapped, and a bounded sum is left
   to the caller. *)
open Formalrv_compile
open Gexpr

let x, y, z, w = (Var "x", Var "y", Var "z", Var "w")
let mark e = Arr ("seen", e)

let cases =
  [
    (Lit 3, Lit 3);
    (x, x);
    (Add (x, y), Add (mark x, mark y));
    (Sub (x, y), Sub (mark x, mark y));
    (Mul (x, y), Mul (mark x, mark y));
    (Pow (x, y), Pow (mark x, mark y));
    (Div (x, y), Div (mark x, mark y));
    (Mod (x, y), Mod (mark x, mark y));
    (Arr ("T", x), Arr ("T", mark x));
    (TableMax ("T", x), TableMax ("T", mark x));
    (IfLt (x, y, z, w), IfLt (mark x, mark y, mark z, mark w));
    (RecBand (x, y, z), RecBand (mark x, mark y, mark z));
    (Sum ("k", x, Var "k"), Sum ("k", x, Var "k"));
  ]

let () =
  List.iteri
    (fun i (e, expected) ->
      if map_children mark e <> expected then failwith (Printf.sprintf "map_children: case %d is wrong" i);
      if map_children Fun.id e <> e then
        failwith (Printf.sprintf "map_children: case %d changes under the identity" i))
    cases;
  Printf.printf "map_children: %d cases\n" (List.length cases)
