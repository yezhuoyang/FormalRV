(* `compact-layout` (Compact_layout): registers placed again at the parameter point.
   - a point's slack goes, and a register dead before another's first statement gives it its wires;
   - on the toy below the dead wire is still entangled when it is reused: the reset leaves the rest as it was (the
     relation between the two live wires, and the marginal of each, over random outcomes).  Dropping the resets breaks
     it, so the check can fail;
   - an address that does not go through its base stops the pass;
   - options off, the pass is not run. *)
open Formalrv_compile
open Qppm_ast

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

(* a is |+>, t is a Bell partner of a and is dropped entangled; s must start at |0> (its first read gives 0), then it
   copies a in Z. *)
let toy =
  String.concat "\n"
    [
      "params aBase, tBase, sBase, top";
      "program[q: top, c: 40]:";
      "  measure X q[aBase] -> c[0]";
      "  when c[0]:";
      "    frame Z q[aBase]";
      "  measure Z q[aBase] Z q[tBase] -> c[1]";
      "  when c[1]:";
      "    frame X q[tBase]";
      "  measure Z q[sBase] -> c[2]";
      "  measure Z q[aBase] Z q[sBase] -> c[3]";
      "  when c[3]:";
      "    frame X q[sBase]";
      "  measure Z q[aBase] -> c[4]";
      "  measure Z q[sBase] -> c[5]";
      "";
    ]

let point = [ ("aBase", 2); ("tBase", 9); ("sBase", 20); ("top", 31) ]

let run file seed =
  let st = Qppm_statevector.create seed in
  Qppm_statevector.run st file point (Option.get file.prog_body);
  let read i = Hashtbl.find_opt st.Qppm_statevector.records (C, i) = Some true in
  (read 2, read 4, read 5)

let relation file =
  let n = 400 in
  let same = ref 0 and ones = ref 0 and fresh = ref 0 in
  for seed = 1 to n do
    let first, a, s = run file seed in
    if a = s then incr same;
    if a then incr ones;
    if not first then incr fresh
  done;
  (!same, !ones, !fresh, n)

let rec strip = function
  | App (a, b) -> ( match (strip a, strip b) with Nop, x | x, Nop -> x | x, y -> App (x, y))
  | ForRange (v, _, _, _) when v = Compact_layout.binder -> Nop
  | p -> p

let () =
  Compact_layout.point := point;
  let src = Qppm_parse.parse_file toy in
  (* the statement after the `t` register's last use is `s`'s first: they may share *)
  let out, r = Compact_layout.apply src in
  check "the slack goes: 31 wires to 2" (r.before = 31 && r.after = 2);
  Printf.printf "wires %d -> %d, resets %d\n" r.before r.after r.resets;
  check "the reused wire is reset" (r.resets = 1);
  let same0, ones0, fresh0, n = relation src in
  let same1, ones1, fresh1, _ = relation out in
  check "off: s starts at |0>, the two wires agree in Z" (same0 = n && fresh0 = n);
  check "on: s starts at |0>, the two wires agree in Z" (same1 = n && fresh1 = n);
  let balanced k = k * 10 > n * 3 && k * 10 < n * 7 in
  check "off and on: each marginal is even" (balanced ones0 && balanced ones1);
  let no_reset = { out with prog_body = Option.map strip out.prog_body } in
  let _, _, fresh2, _ = relation no_reset in
  check "control: without the reset s does not start at |0>" (fresh2 < n);
  (* a call placed by `@ shift(base)`: the callee's wire w is the caller's base + w, and moves with the base *)
  let shifted_src =
    Qppm_parse.parse_file
      (String.concat "\n"
         ([ "params aBase, tBase, sBase, top"; "gadget rd():"; "  measure Z q[0] -> c[5]" ]
         @ List.filter
             (fun l -> l <> "params aBase, tBase, sBase, top" && l <> "  measure Z q[sBase] -> c[5]")
             (String.split_on_char '\n' toy)
         @ [ "  rd() @ shift(sBase)"; "" ]))
  in
  Compact_layout.point := point;
  let shifted_out, r = Compact_layout.apply shifted_src in
  Printf.printf "shifted call: wires %d -> %d, resets %d\n" r.before r.after r.resets;
  check "a shifted call: the slack goes, 31 wires to 2" (r.before = 31 && r.after = 2 && r.resets = 1);
  let same3, _, fresh3, _ = relation shifted_out in
  check "a shifted call: s starts at |0>, the two wires agree in Z" (same3 = n && fresh3 = n);
  (* per subroutine: the same statements as the body of the program's one call (Gidney2025's `gOnePrime(0, cb)`) *)
  let toy_lines = String.split_on_char '\n' toy in
  let body_lines = List.filter (fun l -> String.length l > 2 && String.sub l 0 2 = "  ") toy_lines in
  let wrapped_src =
    Qppm_parse.parse_file
      (String.concat "\n"
         ([ "params aBase, tBase, sBase, top"; "gadget main(first):" ]
         @ List.map
             (fun l -> "  " ^ l)
             (List.map
                (fun l ->
                  (* the call's argument stands for c[0] *)
                  if l = "  measure X q[aBase] -> c[0]" then "  measure X q[aBase] -> c[first]" else l)
                body_lines)
         @ [ "program[q: top, c: 40]:"; "  main(0) @ id()"; "" ]))
  in
  Compact_layout.point := point;
  let wrapped_out, r = Compact_layout.apply wrapped_src in
  Printf.printf "one call: wires %d -> %d, resets %d\n" r.before r.after r.resets;
  check "one call: its subroutines share, 31 wires to 2" (r.before = 31 && r.after = 2 && r.resets = 1);
  let same4, _, fresh4, _ = relation wrapped_out in
  check "one call: s starts at |0>, the two wires agree in Z" (same4 = n && fresh4 = n);
  let looped =
    Qppm_parse.parse_file
      (String.concat "\n"
         ([ "params aBase, tBase, sBase, top"; "gadget main(first):" ]
         @ List.map (fun l -> "  " ^ l) body_lines
         @ [ "program[q: top, c: 40]:"; "  for 0 <= first < 1:"; "    main(first) @ id()"; "" ]))
  in
  let _, r = Compact_layout.apply looped in
  check "a call under a loop is one statement" (r.resets = 0);
  (* a literal wire inside a moved register *)
  let literal =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "params aBase, sBase, top";
           "program[q: top, c: 8]:";
           "  measure Z q[aBase] -> c[0]";
           "  measure Z q[6] -> c[1]";
           "  measure Z q[sBase] -> c[2]";
           "";
         ])
  in
  Compact_layout.point := [ ("aBase", 5); ("sBase", 20); ("top", 31) ];
  let same_file, r = Compact_layout.apply literal in
  check "a literal address that does not move with its base: left as it was"
    (same_file == literal && List.exists (fun m -> String.length m > 10) r.notes);
  (* two registers a statement holds together do not share *)
  let held =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "params aBase, sBase, top"; "program[q: top, c: 8]:"; "  measure Z q[aBase] Z q[sBase] -> c[0]"; "";
         ])
  in
  Compact_layout.point := [ ("aBase", 3); ("sBase", 7); ("top", 9) ];
  let held', r = Compact_layout.apply held in
  (* one statement: the access is two wires, each in its register, so both stay live together *)
  check "registers one statement holds together do not share" (r.resets = 0 && r.after = 2);
  ignore held';
  Compact_layout.point := [];
  (* `point-ends`: C6's comparison of closed ends, sums and listing tables read *)
  let open Gexpr in
  Hashtbl.replace Sys_ast.listing_tables "rvTest" [| 3; 4 |];
  let total = Sum ("j", Lit 2, Arr ("rvTest", Var "j")) in
  check "point-ends: a closed end within its span" (Declared_spans.closed_at_point total (Lit 7));
  check "point-ends: a closed end past its span" (not (Declared_spans.closed_at_point total (Lit 6)));
  check "point-ends: an open end is not compared" (not (Declared_spans.closed_at_point (Var "x") (Lit 7)));
  check "point-ends: leaves closed-spans as it was" (not !Sysc_ir.closed_spans);
  Hashtbl.remove Sys_ast.listing_tables "rvTest";
  if !fails > 0 then exit 1;
  print_endline "compact layout: slack, shared wires, resets, refusals"
