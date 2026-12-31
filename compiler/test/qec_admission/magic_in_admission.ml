(* `magic_in` header clauses (`prefetch-magic`): the reader and printer round-trip
   them, and Qec_magic_in accepts the delivery shapes it documents and refuses the others. *)
open Formalrv_compile

let header =
  String.concat "\n"
    [
      "params  i, n";
      "witness i=0, n=2";
      "";
      "codes:";
      "  Surface [[1,1,1]]:";
      "    stab    X[0]";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "";
    ]

let leaf ?(body = "  frame Z[LogicData[rv_database][0]]") ?(clause = " magic_in |CCZ> -> LogicalAncilla[0,3)")
    () =
  Printf.sprintf
    "gadget leaf[LogicData: 1, c: 0, ancilla: 0](a, rv_database, rv_ancillabase, rv_logicalancillabase, \
     rv_synbase, rv_recbase, Surface[1] LogicData, Surface[3*n + 3] LogicalAncilla)%s:\n\
     %s\n"
    clause body

let call base = Printf.sprintf "leaf(0, 0, 0, %s, 0, 0, LogicData, LogicalAncilla)" base

let program lines =
  "program[LogicData: 1, c: 0, ancilla: 0] (Surface[1] LogicData, Surface[3*n + 3] LogicalAncilla):\n"
  ^ String.concat "\n" (List.map (fun l -> "  " ^ l) lines)
  ^ "\n"

let file ?(gadgets = [ leaf () ]) lines = header ^ "\n" ^ String.concat "\n" gadgets ^ "\n" ^ program lines

let verdict text =
  match Qec_text_input.parse text with
  | exception Qec_text_operands.Error m -> `Unreadable m
  | f -> ( match Qec_magic_in.validate f with Ok () -> `Ok | Error m -> `Refused m)

let accepted = ref 0
and refused = ref 0

let expect_ok name text =
  match verdict text with
  | `Ok -> incr accepted
  | `Refused m ->
      Printf.printf "FAIL %s: refused: %s\n" name m;
      exit 1
  | `Unreadable m ->
      Printf.printf "FAIL %s: unreadable: %s\n%s\n" name m text;
      exit 1

let expect_refused name text =
  match verdict text with
  | `Refused m ->
      incr refused;
      Printf.printf "refused %s: %s\n" name m
  | `Ok ->
      Printf.printf "FAIL %s: accepted\n" name;
      exit 1
  | `Unreadable m ->
      Printf.printf "FAIL %s: unreadable: %s\n" name m;
      exit 1

let () =
  let straight = file [ "alloc LogicalAncilla[0,3)"; "1 magic |CCZ> -> LogicalAncilla[0,3)"; call "0" ] in
  (* round trip: the clause is printed back exactly as read *)
  let f = Qec_text_input.parse straight in
  let again = Qec_print.render f in
  (match Qec_text_input.parse again with
  | g when Qec_print.render g = again && (List.hd g.gadgets).gmagic_in <> [] -> ()
  | _ ->
      print_endline "FAIL: magic_in does not round-trip";
      exit 1);
  if (List.hd f.gadgets).gmagic_in <> [ (Qec_ast.MCczState, { Qec_ast.lo = Gexpr.Lit 0; hi = Gexpr.Lit 3 }) ]
  then (
    print_endline "FAIL: clause not parsed";
    exit 1);
  (* two clauses on one header *)
  expect_ok "two clauses"
    (file
       ~gadgets:
         [ leaf ~clause:" magic_in |CCZ> -> LogicalAncilla[0,3) magic_in |T> -> LogicalAncilla[3,4)" () ]
       [
         "alloc LogicalAncilla[0,4)";
         "1 magic |CCZ> -> LogicalAncilla[0,3)";
         "1 magic |T> -> LogicalAncilla[3,4)";
         call "0";
       ]);
  expect_ok "straight line" straight;
  expect_ok "no clause, no rule" (file ~gadgets:[ leaf ~clause:"" () ] [ call "0" ]);
  expect_ok "passed on by a caller's own clause"
    (file
       ~gadgets:
         [
           leaf ();
           "gadget wrap[LogicData: 1, c: 0, ancilla: 0](a, rv_database, rv_ancillabase, \
            rv_logicalancillabase, rv_synbase, rv_recbase, Surface[1] LogicData, Surface[3*n + 3] \
            LogicalAncilla) magic_in |CCZ> -> LogicalAncilla[0,3):\n\
           \  " ^ call "0" ^ "\n";
         ]
       [
         "alloc LogicalAncilla[0,3)";
         "1 magic |CCZ> -> LogicalAncilla[0,3)";
         "wrap(0, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)";
       ]);
  expect_ok "loop double buffer"
    (file
       [
         "alloc LogicalAncilla[0,3)";
         "1 magic |CCZ> -> LogicalAncilla[0,3)";
         "for 0 <= j < n:";
         "  " ^ call "j*3";
         "  alloc LogicalAncilla[j*3 + 3,j*3 + 3 + 3*(1 - (1 - (n - 1 - j))))";
         "  (1 - (1 - (n - 1 - j))) magic |CCZ> -> LogicalAncilla[j*3 + 3,j*3 + 3 + 3*(1 - (1 - (n - 1 - \
          j))))";
       ]);
  expect_refused "no delivery" (file [ call "0" ]);
  expect_refused "a statement on the delivered band between delivery and call"
    (file
       [
         "alloc LogicalAncilla[0,4)";
         "1 magic |CCZ> -> LogicalAncilla[0,3)";
         "prepare |Y+> -> LogicalAncilla[2,3)";
         call "0";
       ]);
  expect_ok "a LogicalAncilla statement outside the delivered band"
    (file
       [
         "alloc LogicalAncilla[0,4)";
         "1 magic |CCZ> -> LogicalAncilla[0,3)";
         "prepare |Y+> -> LogicalAncilla[3,4)";
         call "0";
       ]);
  expect_refused "wrong kind"
    (file [ "alloc LogicalAncilla[0,3)"; "3 magic |T> -> LogicalAncilla[0,3)"; call "0" ]);
  expect_refused "wrong band"
    (file [ "alloc LogicalAncilla[0,3)"; "1 magic |CCZ> -> LogicalAncilla[0,3)"; call "3" ]);
  expect_refused "one state, two calls"
    (file [ "alloc LogicalAncilla[0,3)"; "1 magic |CCZ> -> LogicalAncilla[0,3)"; call "0"; call "0" ]);
  expect_refused "loop without the next-trip magic"
    (file
       [
         "alloc LogicalAncilla[0,3)";
         "1 magic |CCZ> -> LogicalAncilla[0,3)";
         "for 0 <= j < n:";
         "  " ^ call "j*3";
       ]);
  expect_refused "loop without the prologue"
    (file
       [
         "for 0 <= j < n:";
         "  " ^ call "j*3";
         "  alloc LogicalAncilla[j*3 + 3,j*3 + 3 + 3*(1 - (1 - (n - 1 - j))))";
         "  (1 - (1 - (n - 1 - j))) magic |CCZ> -> LogicalAncilla[j*3 + 3,j*3 + 3 + 3*(1 - (1 - (n - 1 - \
          j))))";
       ]);
  expect_refused "loop writing the wrong trip"
    (file
       [
         "alloc LogicalAncilla[0,3)";
         "1 magic |CCZ> -> LogicalAncilla[0,3)";
         "for 0 <= j < n:";
         "  " ^ call "j*3";
         "  alloc LogicalAncilla[j*3 + 6,j*3 + 9)";
         "  1 magic |CCZ> -> LogicalAncilla[j*3 + 6,j*3 + 9)";
       ]);
  expect_ok "callee allocates blocks disjoint from its clause (below and above)"
    (file
       ~gadgets:
         [
           leaf ~clause:" magic_in |CCZ> -> LogicalAncilla[1,4)"
             ~body:
               "  alloc LogicalAncilla[4,5)\n\
               \  alloc LogicalAncilla[0,1)\n\
               \  prepare |Y+> -> LogicalAncilla[0,1)"
             ();
         ]
       [ "alloc LogicalAncilla[1,4)"; "1 magic |CCZ> -> LogicalAncilla[1,4)"; call "0" ]);
  expect_refused "callee band overlapping its clause"
    (file
       ~gadgets:
         [ leaf ~clause:" magic_in |CCZ> -> LogicalAncilla[1,4)" ~body:"  alloc LogicalAncilla[0,2)" () ]
       [ "alloc LogicalAncilla[1,4)"; "1 magic |CCZ> -> LogicalAncilla[1,4)"; call "0" ]);
  expect_refused "callee band in an unprovable relation to its clause"
    (file
       ~gadgets:[ leaf ~body:"  alloc LogicalAncilla[n,n + 1)" () ]
       [ "alloc LogicalAncilla[0,3)"; "1 magic |CCZ> -> LogicalAncilla[0,3)"; call "0" ]);
  expect_refused "callee allocates its own clause blocks"
    (file
       ~gadgets:[ leaf ~body:"  alloc LogicalAncilla[0,1)\n  prepare |Y+> -> LogicalAncilla[0,1)" () ]
       [ "alloc LogicalAncilla[0,3)"; "1 magic |CCZ> -> LogicalAncilla[0,3)"; call "0" ]);
  (* A gadget with three family formals (Gidney2025's adder cells: Cold, LogicalAncilla, Hot2): the base is
     the argument at `rv_logicalancillabase`, here 6, not the fifth from the end (the syndrome base, 0).  The
     cells are called under the two exclusive one-trip loops of a ripple chain. *)
  let leaf3 =
    "gadget leaf[LogicData: 1, c: 0, ancilla: 0](a, rv_database, rv_ancillabase, rv_logicalancillabase, \
     rv_synbase, rv_recbase, Surface[1] LogicData, Surface[3*n + 9] LogicalAncilla, Surface[1] Hot) magic_in \
     |CCZ> -> LogicalAncilla[0,3):\n\
    \  frame Z[LogicData[rv_database][0]]\n"
  in
  let call3 lanc syn = Printf.sprintf "leaf(0, 0, 0, %s, %s, 0, LogicData, LogicalAncilla, Hot)" lanc syn in
  let file3 lines =
    header ^ "\n" ^ leaf3 ^ "\n"
    ^ "program[LogicData: 1, c: 0, ancilla: 0] (Surface[1] LogicData, Surface[3*n + 9] LogicalAncilla, \
       Surface[1] Hot):\n"
    ^ String.concat "\n" (List.map (fun l -> "  " ^ l) lines)
    ^ "\n"
  in
  expect_ok "three families: the base is the logical-ancilla formal's argument"
    (file3 [ "alloc LogicalAncilla[6,9)"; "1 magic |CCZ> -> LogicalAncilla[6,9)"; call3 "6" "0" ]);
  expect_refused "three families: a state delivered at the syndrome base's value"
    (file3 [ "alloc LogicalAncilla[0,3)"; "1 magic |CCZ> -> LogicalAncilla[0,3)"; call3 "6" "0" ]);
  expect_ok "three families: delivered in the trip, under the chain's two one-trip loops"
    (file3
       [
         "for 0 <= j < n:";
         "  for 0 <= g < 1 - (1 - j):";
         "    alloc LogicalAncilla[j*3,j*3 + 3)";
         "    1 magic |CCZ> -> LogicalAncilla[j*3,j*3 + 3)";
         "    " ^ call3 "j*3" "j*5";
         "  for 0 <= e < 1 - (1 - (1 - j)):";
         "    alloc LogicalAncilla[j*3 + 3,j*3 + 6)";
         "    1 magic |CCZ> -> LogicalAncilla[j*3 + 3,j*3 + 6)";
         "    " ^ call3 "j*3 + 3" "j*5 + 2";
       ]);
  Printf.printf "magic_in: round trip exact; %d shapes accepted, %d refusal controls refused\n" !accepted
    !refused
