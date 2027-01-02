(* Sysc_keep (C6): times of one form at many literals are decided by one proof.

   Two times with the same terms (`exact_of`) differ by a literal at every valuation.  So
   - the order check asks the prover for a pair of forms only below the least difference of
     literals it has proved (`after_by_forms`).  Controls: a closer pair is asked; a pair out of
     order is asked, not proved and not kept; the same forms swapped, and other forms, are other
     pairs;
   - the span check proves a unit's largest end of a form once and has every end of that form,
     in any scope under the same arms (`c6_spans`).  Controls: an end past the span is left open
     while the ends within it are proved as before; an arm's proof does not stand for another
     arm's ends. *)
open Formalrv_compile
open Gexpr
module S = Sys_ast
module K = Declared_spans

let check label ok = if not ok then failwith ("c6 forms: " ^ label)

let () =
  (* the order check's pairs *)
  let n = Var "n" in
  let start c = Add (Mul (Lit 40, n), Lit c) and finish c = Add (Mul (Lit 30, n), Lit c) in
  let proved = Hashtbl.create 8 and asked = ref 0 in
  let prove a b =
    incr asked;
    Sysc_prove.geq a b
  in
  let after a b = Scope_cells.after_by_forms proved prove a b in
  check "40n + 100 is no earlier than 30n + 50, by the prover" (after (start 100) (finish 50) && !asked = 1);
  check "a pair of those forms further apart is not asked"
    (after (start 200) (finish 50)
    && after (start 100) (finish 40)
    && after (start 100) (finish 50)
    && !asked = 1);
  check "a closer pair is asked" (after (start 60) (finish 50) && !asked = 2);
  check "and stands for the pairs between" (after (start 70) (finish 55) && !asked = 2);
  check "a pair out of order is asked and not proved" ((not (after (start 10) (finish 50))) && !asked = 3);
  check "and is not kept" ((not (after (start 10) (finish 50))) && !asked = 4);
  check "nor does it undo what was proved" (after (start 60) (finish 50) && !asked = 4);
  check "the forms swapped are another pair" ((not (after (finish 100) (start 0))) && !asked = 5);
  check "other forms are another pair" (after (Mul (Lit 50, n)) (finish 0) && !asked = 6);
  check "a pair one nanosecond closer than the least proved is asked"
    (after (start 59) (finish 50) && !asked = 7);
  (* the span check *)
  let zero = { S.t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 } in
  let op at = S.Op (S.mk ~at ~sites:[ S.site_at S.RAnc (Lit 0) ] (S.Gate1q "H")) in
  let spans (g : S.gadget) =
    let r = { Presence_bounds.span_proved = 0; span_not_compared = 0; span_open = [] } in
    K.c6_spans ~dur:(fun _ -> Lit 10) r [ g ];
    ( r.Presence_bounds.span_proved,
      r.Presence_bounds.span_not_compared,
      List.length r.Presence_bounds.span_open )
  in
  let unit_ span body =
    { S.gname = "g"; gformals = [ "n"; "d" ]; gspan = span; gbody = S.seq_all body; gtotals = zero }
  in
  let span = Add (Mul (Lit 100, n), Lit 1000) in
  let at c = op (Add (Mul (Lit 40, n), Lit c)) in
  check "three ends of one form within the span: all proved"
    (spans (unit_ span [ at 0; at 100; at 500 ]) = (3, 0, 0));
  check "an end past the span is left open, the others proved as before"
    (spans (unit_ span [ at 0; at 5000; at 100; at 500 ]) = (3, 0, 1));
  check "ends of two forms: each form by its own largest"
    (spans (unit_ span [ at 0; op (Lit 20); at 500; op (Lit 900) ]) = (4, 0, 0));
  (* under the arm d >= 1 the span 100*d holds an end at 60; under d = 0 it holds none *)
  let presence = Sub (Lit 1, Sub (Lit 1, Var "d")) in
  let arms = S.Case (presence, [ (1, S.seq_all [ op (Lit 10); op (Lit 50) ]); (0, op (Lit 20)) ]) in
  check "an arm's proof does not stand for another arm's ends"
    (spans (unit_ (Mul (Lit 100, Var "d")) [ arms ]) = (2, 0, 1));
  print_endline
    "ok   c6 forms: the order check's pairs of forms; the span check's largest end of a form; controls"
