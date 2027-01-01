(* `point-checks` in C6 spans: an end read at the parameter point whose remainders by a literal all lie
   where a larger value never makes it smaller is at most its value with each remainder at k - 1
   (`Trip_order.remainders_at_most`).  Beverland2022's word walk at the point: a trip ends at
   i*(S(i) + 40), i = (10*u1 + q27) % 2048, S nondecreasing in i.  Controls: a remainder under the
   subtracted side of a truncated subtraction, a remainder by a symbolic divisor, an end without one. *)
open Formalrv_compile
open Gexpr

let check label ok =
  if not ok then (
    Printf.printf "FAIL c6 at point: %s\n" label;
    exit 1)

let x = Add (Mul (Lit 10, Var "u"), Var "q")
let r = Mod (x, Lit 8)

let walk =
  Mul (r, Add (Sum ("w", TableMax ("len", Add (r, Lit 2)), TableMax ("step", Add (Var "w", r))), Lit 40))

let () =
  (match Trip_order.remainders_at_most walk with
  | Some top ->
      check "the word walk is at most its value at the largest remainder"
        (fold top
        = fold
            (Mul
               ( Lit 7,
                 Add (Sum ("w", TableMax ("len", Lit 9), TableMax ("step", Add (Var "w", Lit 7))), Lit 40) ))
        )
  | None -> check "the word walk is bounded at its largest remainder" false);
  check "control: a remainder on the subtracted side gives no bound"
    (Trip_order.remainders_at_most (Sub (Lit 100, r)) = None);
  check "control: a remainder by a symbolic divisor gives no bound"
    (Trip_order.remainders_at_most (Mul (Mod (x, Var "n"), Lit 3)) = None);
  check "control: an end without a remainder gives no bound"
    (Trip_order.remainders_at_most (Add (x, Lit 1)) = None);
  check "control: a table entry is not monotone in its index"
    (Trip_order.remainders_at_most (Arr ("len", r)) = None);
  print_endline
    "c6 at point: an end nondecreasing in its remainders is bounded at their largest values; no bound \
     otherwise"
