(* Lone_helper.checked_once: a check that reads its unit alone is asked once per unit of a pass.

   A round helper compiled alone is compiled twice in a pass (for `reserve-maintenance` and for its
   maintenance contract); its template check and its system-call check are kept under the
   helper's name with the unit they were asked of.  Controls: a unit of the same name with another
   body is asked again and replaces the kept one; a check that refuses keeps nothing; another
   name, and another argument of the check, is another entry; under a fact (the checks prove
   through Sysc_lin, which reads the facts in force) nothing is kept and nothing kept is taken.

   The compiler's own two calls on a helper cannot be made to see different units from outside:
   the helper is built from the code and its name, and no option changes between the two calls
   of a pass.  So the controls are of `checked_once` itself. *)
open Formalrv_compile
open Sysc_ir

let check label ok = if not ok then failwith ("checked once: " ^ label)

let () =
  let unit_ name body = { uname = name; uformals = [ "dbase" ]; ubody = body; uprogram = false } in
  let h k = Op (G1 ("H", QD (Gexpr.Add (Gexpr.Var "dbase", Gexpr.Lit k)))) in
  let a = unit_ "round" (Seq (h 0, h 1)) in
  (* the same unit built again: equal, not the same value *)
  let a' = unit_ "round" (Seq (h 0, h 1)) in
  let other_body = unit_ "round" (Seq (h 0, h 2)) in
  let other_name = unit_ "roundB" (Seq (h 0, h 1)) in
  let table = Hashtbl.create 4 and asked = ref 0 in
  let count (u : unit_) =
    incr asked;
    List.length (items u.ubody) + (!asked * 100)
  in
  let once u = Lone_helper.checked_once table u count in
  let first = once a in
  check "the first check of a unit is asked" (!asked = 1 && first = 102);
  check "the same unit is not asked again and has the value kept" (once a = 102 && once a' = 102 && !asked = 1);
  check "a unit of that name with another body is asked" (once other_body = 202 && !asked = 2);
  check "and replaces the kept one: the first unit is asked again" (once a = 302 && !asked = 3);
  check "another name is another entry"
    (once other_name = 402 && once a = 302 && once other_name = 402 && !asked = 4);
  check "another argument of the check is another entry"
    (Lone_helper.checked_once table ~arg:"local rounds" a count = 502
    && Lone_helper.checked_once table ~arg:"local rounds" a count = 502
    && once a = 302
    && !asked = 5);
  (* under a fact: asked every time, nothing kept, nothing kept taken *)
  let kept = Hashtbl.length table in
  Linear_bounds.with_facts
    ~ge:[ ([ ("n", 1) ], 0) ]
    (fun () ->
      check "a fact is in force" (Linear_bounds.has_facts ());
      check "under a fact the check is asked, whatever is kept" (once a = 602 && once a = 702 && !asked = 7);
      check "and nothing is kept there" (Hashtbl.length table = kept));
  check "outside it the kept verdict stands" (once a = 302 && !asked = 7);
  (* a check that refuses keeps nothing *)
  let refused = Hashtbl.create 4 and tries = ref 0 in
  let refuse (_ : unit_) : int =
    incr tries;
    failwith "refused"
  in
  let attempt () =
    match Lone_helper.checked_once refused a refuse with _ -> false | exception Failure _ -> true
  in
  check "a refusal is a refusal" (attempt ());
  check "and is asked again, not kept" (attempt () && !tries = 2 && Hashtbl.length refused = 0);
  print_endline "ok   checked once: asked once per unit; another body, another name, a refusal"
