(* `placed-requires` (prepare_qec, with `--requires`): a spec's placement variable is carried as the
   lowered gadget's data base.

   A `.qppm` spec is stated for every placement: `∀ base < dim . requires base + 3*n ≤ cb`, its
   registers at `q[base + ...]`.  The gadget itself has no such formal; a call `g(n, cb) @ shift(e)`
   is the spec at base = e, and the lowered gadget receives e as its data base `rv_database`.
   Carried by name, the conjunct kept `base`, which names nothing in the `.qec`: no call
   establishes it, and a checker of the `.qec` cannot evaluate it.
   Checked, on a gadget with one such conjunct and one over its formals only:
   - without the option the carried precondition reads `base` (as before);
   - with it, `rv_database`, and nothing else of the `.qec` changes;
   - a name the header quantifies below something else than `dim`, or that is a formal of the
     gadget, is left as it is;
   - `Requires.placement_binders` reads the names quantified below `dim` from a spec's header. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL placed requires: %s\n" label;
    exit 1)

let has (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let all = "\xe2\x88\x80"
and le = "\xe2\x89\xa4"
and conj = " \xe2\x88\xa7 "

let source (header : string) (formals : string) : string =
  String.concat "\n"
    [
      "code surface d=3";
      Printf.sprintf "gadget g(%s):" formals;
      "  measure Z q[0] -> m[0]";
      "spec g:";
      "  " ^ header;
      "  requires 2 " ^ le ^ " n" ^ conj ^ "base + 3*n " ^ le ^ " 40";
      "program[q: 8, c: 1]:";
      (if formals = "n" then "  g(2) @ shift(4)" else "  g(2, 1) @ shift(4)");
      "";
    ]

let lowered (text : string) (placed : bool) : string * string =
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain surface (Qppm_parse.parse_file text) in
  check "the source lowers" (r.Rules1.refusals = []);
  let file, _ = Qec_requires.attach ~placed ~source:text r.Rules1.file in
  let g = List.find (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = "g") file.Qec_ast.gadgets in
  (Requires.to_string g.Qec_ast.grequires, Qec_print.render file)

let () =
  let header = all ^ " base < dim . " ^ all ^ "\xce\xb1 ." in
  let text = source header "n" in
  check "the header's placement variable is read" (Requires.placement_binders text = [ ("g", [ "base" ]) ]);
  let plain, plain_file = lowered text false and placed, placed_file = lowered text true in
  (* " base": the spec's name on its own, not the end of `rv_database` *)
  check ("without the option the conjunct keeps the spec's name (" ^ plain ^ ")") (has plain " base + 3*n");
  check
    ("with it the conjunct reads the data base (" ^ placed ^ ")")
    (has placed "rv_database + 3*n" && not (has placed " base + 3*n"));
  check "the conjunct over the gadget's formals is the same"
    (has plain ("2 " ^ le ^ " n") && has placed ("2 " ^ le ^ " n"));
  (* nothing else of the file moves: the two texts differ in that one name *)
  let renamed =
    let b = Buffer.create (String.length plain_file) in
    let n = String.length plain_file and needle = "base + 3*n" in
    let m = String.length needle in
    let i = ref 0 in
    while !i < n do
      if !i + m <= n && String.sub plain_file !i m = needle then (
        Buffer.add_string b "rv_database + 3*n";
        i := !i + m)
      else (
        Buffer.add_char b plain_file.[!i];
        incr i)
    done;
    Buffer.contents b
  in
  check "nothing else of the `.qec` changes" (renamed = placed_file);
  (* a name quantified below something else is not a placement *)
  let other, _ = lowered (source (all ^ " base < 7 . " ^ all ^ "\xce\xb1 .") "n") true in
  check ("a name quantified below 7, not below dim, is left (" ^ other ^ ")") (has other " base + 3*n");
  (* a formal of that name is the gadget's own *)
  let formal, _ = lowered (source header "n, base") true in
  check
    ("a formal named like the placement variable is not replaced (" ^ formal ^ ")")
    (not (has formal "rv_database"));
  print_endline
    "placed requires: a spec's placement variable is carried as the lowered gadget's data base with the \
     option, under the spec's own name without it; a name quantified otherwise, or a formal, is left"
