(* `parity-hulls` (Dependences.affine_hull; off unless named): the band a record-parity family `⊕ v < n` reads
   when its base is `c + a v`.

   Checked on the hull itself: for bases of that form it is [c, c + a (n - 1) + len), every member's band lies in
   it at 200 draws of the other variable, and it does not read the binder; a base that reads the binder twice,
   under another operation or with a negative coefficient, a length that reads it, and a count that is no
   literal have no hull (the family is then read as its whole signature, as without the option). *)
open Formalrv_compile
open Gexpr
open Sysc_ir

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n%!" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n%!" what)

let rec eval env (e : idx) : int =
  match e with
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> eval env a + eval env b
  | Sub (a, b) -> max 0 (eval env a - eval env b)
  | Mul (a, b) -> eval env a * eval env b
  | _ -> failwith "eval"

let rec reads v (e : idx) : bool =
  match e with
  | Var x -> x = v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> reads v a || reads v b
  | _ -> true

let hull base len n = Dependences.affine_hull "v" n (BA (Syn, base, len))

let () =
  let st = Random.State.make [| 20261114 |] in
  List.iter
    (fun (what, base, len, n, a) ->
      match hull base len (Lit n) with
      | Some (BA (Syn, lo, width)) ->
          let ok = ref ((not (reads "v" lo)) && not (reads "v" width)) in
          for _ = 1 to 200 do
            let q = Random.State.int st 100000 and v = Random.State.int st n in
            let l = eval [ ("q", q) ] lo and w = eval [ ("q", q) ] width in
            let b = eval [ ("q", q); ("v", v) ] base and bl = eval [ ("q", q) ] len in
            if not (l <= b && b + bl <= l + w) then ok := false;
            if w <> (a * (n - 1)) + bl then ok := false
          done;
          check (what ^ ": every member's band is in the hull, of the least width") !ok
      | _ -> check (what ^ ": a hull") false)
    [
      ("a run of syndrome bits, `v + q + 100`", Add (Var "v", Add (Var "q", Lit 100)), Lit 1, 65, 1);
      ( "every third bit, `3 v + q + 7`, two bits a member",
        Add (Mul (Lit 3, Var "v"), Add (Var "q", Lit 7)),
        Lit 2,
        5,
        3 );
      ("the binder last, `q + 12 + v 2`", Add (Var "q", Add (Lit 12, Mul (Var "v", Lit 2))), Lit 1, 40, 2);
    ];
  let none what base len n = check (what ^ ": no hull") (hull base len n = None) in
  none "the binder in two terms" (Add (Var "v", Add (Var "q", Mul (Lit 2, Var "v")))) (Lit 1) (Lit 8);
  none "the binder under a truncated subtraction" (Add (Var "q", Sub (Var "v", Lit 1))) (Lit 1) (Lit 8);
  none "a negative coefficient" (Add (Var "q", Mul (Lit (-1), Var "v"))) (Lit 1) (Lit 8);
  none "a length that reads the binder" (Add (Var "q", Var "v")) (Var "v") (Lit 8);
  none "a count that is no literal" (Add (Var "q", Var "v")) (Lit 1) (Var "n");
  if !fails > 0 then (
    Printf.printf "%d FAILED\n" !fails;
    exit 1)
  else print_endline "parity-hulls: all passed"
