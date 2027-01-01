(* `table-slots` (Unit_rewrites.table_presences): a loop of at most one trip on a table bit `T[r]/2^i % 2`,
   or on its complement, gets its bound in R1's presence form `1 - (1 - b)`.

   Checked: both arms of a table bit's if/else are rewritten and counted; the new bound has the old
   value for every table entry and bit index tried, so the loop runs the same trips; P5's `reserve`
   (Sysc_alloc) bounds the new form by 1 and keeps the old one, so the guarded gate's slot no
   longer depends on the table.  Controls: a bit of a parameter, a loop not starting at 0 and a
   table read that is not a bit test are left as they are. *)
open Formalrv_compile
open Gexpr
open Sysc_ir

let check label ok = if not ok then failwith ("table slots: " ^ label)
let table = [| 5; 10; 20; 40; 80; 37; 74; 19 |]

let rec value env e =
  match e with
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> value env a + value env b
  | Sub (a, b) -> max 0 (value env a - value env b)
  | Mul (a, b) -> value env a * value env b
  | Div (a, b) -> value env a / value env b
  | Mod (a, b) -> value env a mod value env b
  | Pow (a, b) -> int_of_float (float_of_int (value env a) ** float_of_int (value env b))
  | Arr ("KC", i) -> table.(value env i)
  | _ -> failwith "unexpected expression"

let bound_of = function For (_, _, hi, _) -> hi | _ -> failwith "not a loop"

let () =
  let bit = Mod (Div (Arr ("KC", Var "r"), Pow (Lit 2, Var "i")), Lit 2) in
  let arms = [ For ("g", Lit 0, bit, Op (Rel "a")); For ("e", Lit 0, Sub (Lit 1, bit), Skip) ] in
  Unit_rewrites.table_slots := 0;
  let out = items (Unit_rewrites.table_presences (seq_all arms)) in
  check "both arms rewritten" (!Unit_rewrites.table_slots = 2 && List.length out = 2);
  List.iter2
    (fun before after ->
      let b = bound_of before and a = bound_of after in
      check "presence form" (a = Sub (Lit 1, Sub (Lit 1, b)));
      for r = 0 to Array.length table - 1 do
        for i = 0 to 7 do
          let env = [ ("r", r); ("i", i) ] in
          check (Printf.sprintf "same trips at r=%d i=%d" r i) (value env a = value env b)
        done
      done;
      check "P5 reserves the new form at its bound" (fold (Sysc_alloc.reserve (Mul (a, Lit 7))) = Lit 7);
      check "P5 kept the old form exact" (fold (Sysc_alloc.reserve (Mul (b, Lit 7))) <> Lit 7))
    arms out;
  check "bodies kept"
    (match out with [ For (_, _, _, Op (Rel "a")); For (_, _, _, Skip) ] -> true | _ -> false);
  (* controls *)
  let untouched p =
    Unit_rewrites.table_slots := 0;
    Unit_rewrites.table_presences p = p && !Unit_rewrites.table_slots = 0
  in
  check "a parameter's bit is left"
    (untouched (For ("g", Lit 0, Mod (Div (Var "kc", Pow (Lit 2, Var "i")), Lit 2), Skip)));
  check "a loop not from 0 is left" (untouched (For ("g", Lit 1, Add (Lit 1, bit), Skip)));
  check "a table read that is no bit test is left" (untouched (For ("g", Lit 0, Arr ("KC", Var "r"), Skip)));
  print_endline "table_slots: all checks pass"
