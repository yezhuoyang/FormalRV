(* `Sysc_prove.order_facts` (F64): facts about quotients by non-literal divisors and prefix
   maxima, read through `quotient_abstract` like the goal.  Each true goal below is proved with
   them (and not without them); each false neighbour stays unproved. *)
open Formalrv_compile
open Gexpr

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let c0 = Sysc_prove.empty ()

(* the facts a >= b, each read in the context of the ones before it *)
let read c l =
  List.fold_left
    (fun c (a, b) -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c a) (Sysc_prove.poly c b)))
    c l

(* small >= ... : big >= small under the facts, with the order facts and the strong facts *)
let proves ?(tables = true) (facts : (idx * idx) list) (big : idx) (small : idx) : bool =
  let abs = Sysc_prove.quotient_abstract () in
  let base = read c0 (List.map (fun (a, b) -> (abs a, abs b)) facts) in
  let qf = Sysc_prove.order_facts ~tables ~ctx:base ~abs [ big; small ] in
  let c = read base qf in
  let big = abs big and small = abs small in
  Sysc_prove.geq ~ctx:c big small
  ||
  (Sysc_prove.strong := true;
   Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> Sysc_prove.geq ~ctx:c big small))

let without (facts : (idx * idx) list) (big : idx) (small : idx) : bool =
  let c = read c0 facts in
  Sysc_prove.geq ~ctx:c big small
  ||
  (Sysc_prove.strong := true;
   Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> Sysc_prove.geq ~ctx:c big small))

let n = Var "n"
and s = Var "s"
and p = Var "p"
and na = Var "nA"
and ne = Var "nE"

let q = Div (n, Pow (Lit 2, s))

let () =
  (* qclaGRounds: n/2^s <= n/2 for s >= 1 *)
  let s1 = [ (s, Lit 1) ] in
  check "n/2^s <= n/2 for s >= 1" (proves s1 (Div (n, Lit 2)) q);
  check "  (not without the order facts)" (not (without s1 (Div (n, Lit 2)) q));
  check "n/2^s <= n/2 is not proved for s >= 0 (false at s = 0)" (not (proves [] (Div (n, Lit 2)) q));
  check "n/2^s <= n/4 is not proved for s >= 1 (false at s = 1)" (not (proves s1 (Div (n, Lit 4)) q));
  (* qclaPRoundsInv: n/2^k - 1 <= n - 1 *)
  check "n/2^s - 1 <= n - 1" (proves [] (Sub (n, Lit 1)) (Sub (q, Lit 1)));
  check "n/2^s <= n - 1 is not proved (false at s = 0)" (not (proves [] (Sub (n, Lit 1)) q));
  (* qclaCRounds: (n/2^k + 1)/2 <= (n + 1)/2 *)
  check "(n/2^s + 1)/2 <= (n + 1)/2" (proves [] (Div (Add (n, Lit 1), Lit 2)) (Div (Add (q, Lit 1), Lit 2)));
  check "(n/2^s + 1)/2 <= n/2 is not proved (false at n = 1, s = 0)"
    (not (proves [] (Div (n, Lit 2)) (Div (Add (q, Lit 1), Lit 2))));
  (* d*(x/d) <= x *)
  check "nA*(p/nA) <= p" (proves [] p (Mul (na, Div (p, na))));
  check "nA*(p/nA) + 1 <= p is not proved (false at p = 0)"
    (not (proves [] p (Add (Mul (na, Div (p, na)), Lit 1))));
  (* cxIQFT: (p mod nA)*tablemax(t, p mod nA + 3) <= (nE - 1)*tablemax(t, nE + 2) for p <= nE - 1 *)
  let r = Sub (p, Mul (na, Div (p, na))) in
  let tm b = TableMax ("t", b) in
  let loop = [ (p, Lit 0); (ne, Add (p, Lit 1)) ] in
  let big = Mul (Sub (ne, Lit 1), tm (Add (Sub (ne, Lit 1), Lit 3)))
  and small = Mul (r, tm (Add (r, Lit 3))) in
  check "(p mod nA)*tablemax(t, p mod nA + 3) <= (nE - 1)*tablemax(t, nE + 2)" (proves loop big small);
  check "  (not without the prefix maxima's facts)" (not (proves ~tables:false loop big small));
  check "  (and not for p <= nE, false at p = nE, nA > nE)"
    (not (proves [ (p, Lit 0); (Add (ne, Lit 1), Add (p, Lit 1)) ] big small));
  if !fails > 0 then exit 1
