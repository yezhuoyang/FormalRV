(* The modes of the mutation controls.  The clean listing passes the listing checks; then a mode plants its faults one at
   a time, and passes when every mutant is refused.  An accepted mutant is printed: either a checker misses a fault, or
   the mutant is the same program and the mode must not produce it. *)

let modes =
  [
    ("units", Unit_mutants.run ~gaps:false);
    ("gaps", Unit_mutants.run ~gaps:true);
    ("spans", Span_mutants.run);
    ("fan", Fan_mutants.run);
    ("clocks", Clock_mutants.run);
    ("family", Family_mutants.run);
    ("routes", Route_mutants.run);
  ]

let run session mode =
  match Mutant_session.refusal session session.Mutant_session.file with
  | Some m ->
      Printf.printf "the clean listing is refused: %s\n" m;
      false
  | None ->
      Printf.printf "clean listing: accepted\n";
      (List.assoc mode modes) session
