(* `Qec_requires.pair_renamed`: the carried `requires` of a gadget whose formals hygiene renamed
   (`qecParamN`) read each source formal through the lowered formal at its position.

   Gidney2025's `gUnloop3` under `compact-layout` (G25 F29): a second hygiene run renamed
   `dlogBase`, `resBase`, `helpBase` to `qecParam92`-`94` after the first had renamed `addrBase`,
   `ppBase`, `recBase`, `cb` to `qecParam43`-`46`.  Paired in the order of their numbers, the carried
   `dlogBase + 3*(D + 2) <= resBase` landed on `addrBase` and `ppBase`, false at the call values.
   Checked:
   - one hygiene run (numbers in the formals' order): the pairing is the old one;
   - two runs: each source formal gets the lowered formal at its position;
   - a source formal gone before a renamed one (`mzDescending`'s `W` before `cb`) pairs with nothing,
     and the renamed `cb` stays `cb`'s;
   - a formal a copy was made for consumes nothing;
   - a renamed formal the specializer fixed keeps the old pairing by numbers. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL requires renames: %s\n" label;
    exit 1)

let pair ?(consts = []) ?(cloned = []) ps names = Qec_requires.pair_renamed ~ps ~names ~consts ~cloned

let () =
  let ps =
    [
      "w3";
      "W3a";
      "W3b";
      "ell";
      "modulus";
      "dlogBase";
      "resBase";
      "addrBase";
      "ppBase";
      "helpBase";
      "tOff";
      "ventC";
      "ventA";
      "recBase";
      "cb";
    ]
  in
  let consts = [ ("w3", 2); ("W3a", 2); ("W3b", 2); ("ell", 3) ] in
  (* one hygiene run *)
  let one =
    pair ~consts ps
      [
        "modulus";
        "dlogBase";
        "resBase";
        "qecParam43";
        "qecParam44";
        "helpBase";
        "tOff";
        "ventC";
        "ventA";
        "qecParam45";
        "qecParam46";
      ]
  in
  check "one run: addrBase, ppBase, recBase, cb in order"
    (one
    = [
        ("addrBase", "qecParam43"); ("ppBase", "qecParam44"); ("recBase", "qecParam45"); ("cb", "qecParam46");
      ]);
  (* two runs: the second run's numbers come after the first's *)
  let two =
    pair ~consts ps
      [
        "modulus";
        "qecParam92";
        "qecParam93";
        "qecParam43";
        "qecParam44";
        "qecParam94";
        "tOff";
        "ventC";
        "ventA";
        "qecParam45";
        "qecParam46";
      ]
  in
  check "two runs: each formal at its position"
    (two
    = [
        ("dlogBase", "qecParam92");
        ("resBase", "qecParam93");
        ("addrBase", "qecParam43");
        ("ppBase", "qecParam44");
        ("helpBase", "qecParam94");
        ("recBase", "qecParam45");
        ("cb", "qecParam46");
      ]);
  (* a gone formal before a renamed one *)
  let gone = pair ~consts:[ ("stride", 3) ] [ "W"; "base"; "stride"; "cb" ] [ "base"; "qecParam48" ] in
  check "a gone formal pairs with nothing; the renamed cb stays cb's" (gone = [ ("cb", "qecParam48") ]);
  (* a cloned formal *)
  let cloned = pair ~cloned:[ "n" ] [ "n"; "a"; "b" ] [ "qecParam1"; "qecParam2" ] in
  check "a cloned formal consumes nothing" (cloned = [ ("a", "qecParam1"); ("b", "qecParam2") ]);
  (* a renamed formal the specializer fixed: by numbers *)
  let fixed = pair ~consts:[ ("qecParam5", 7) ] [ "a"; "b"; "c" ] [ "qecParam6"; "c" ] in
  check "a fixed renamed formal: by numbers" (fixed = [ ("a", "qecParam5"); ("b", "qecParam6") ]);
  (* compact-layout: a carried conjunct false at a call the point closes is dropped, one true at
     every such call or left open by a call is kept *)
  let le = "\xe2\x89\xa4" and conj = " \xe2\x88\xa7 " in
  let source calls =
    String.concat "\n"
      [
        "code surface d=3";
        "params P";
        "gadget g(a, b):";
        "  measure Z q[a] -> m[0]";
        "spec g:";
        "  \xe2\x88\x80\xce\xb1 .";
        "  requires a + 3 " ^ le ^ " b" ^ conj ^ "a " ^ le ^ " P";
        "program[q: 16, c: 1]:";
      ]
    ^ "\n" ^ String.concat "\n" calls ^ "\n"
  in
  let carried calls point =
    let text = source calls in
    let surface = Code.resolve ~declared:[] "surface" 3 in
    let r = Qec_lowering.compile_with Qec_lowering.Chain surface (Qppm_parse.parse_file text) in
    check "the source lowers" (r.Rules1.refusals = []);
    let file, _ = Qec_requires.attach ~source:text r.Rules1.file in
    let file, dropped = Qec_requires.drop_false_at_calls ~point file in
    let g = List.find (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = "g") file.Qec_ast.gadgets in
    (Requires.to_string g.Qec_ast.grequires, List.length dropped)
  in
  let has (s : string) (sub : string) =
    let n = String.length s and m = String.length sub in
    let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
    go 0
  in
  let kept, n = carried [ "  g(2, 9)"; "  g(4, 7)" ] [ ("P", 5) ] in
  check
    ("true at every call: both kept (" ^ kept ^ ")")
    (n = 0 && has kept ("a + 3 " ^ le ^ " b") && has kept ("a " ^ le ^ " P"));
  let one, n = carried [ "  g(2, 9)"; "  g(5, 6)" ] [ ("P", 5) ] in
  check
    ("false at one call: dropped, the other kept (" ^ one ^ ")")
    (n = 1 && (not (has one ("a + 3 " ^ le ^ " b"))) && has one ("a " ^ le ^ " P"));
  let open_, n = carried [ "  g(5, 6)" ] [] in
  check
    ("a call the point leaves open keeps the conjunct over P (" ^ open_ ^ ")")
    (n = 1 && has open_ ("a " ^ le ^ " P"));
  print_endline
    "requires renames: carried requires read each renamed formal at its position, across two hygiene runs; a \
     gone or cloned formal consumes no name; a fixed renamed formal keeps the pairing by numbers; under \
     compact-layout a conjunct false at a call the point closes is dropped"
