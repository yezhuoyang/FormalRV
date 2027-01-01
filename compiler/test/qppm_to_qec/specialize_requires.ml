(* `specialize-requires` (prepare_qec, with `--requires` and `--specialize`): a carried conjunct
   reads the program parameters `--specialize` fixed as their values.

   A spec's `requires` may read a program parameter (`params M`), which no gadget has as a formal.
   `--specialize M=40` binds it in the lowered program, which then no longer declares `M`: carried
   by name, the conjunct names nothing the scheduler's facts can use.
   Checked, on a gadget with one conjunct over a program parameter and one over its formals only:
   - without the globals the carried precondition reads `M` (as before);
   - with them, `40`, and nothing else of the `.qec` changes;
   - a formal of the gadget named like the parameter is the gadget's own and is not replaced. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL specialize requires: %s\n" label;
    exit 1)

let has (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let le = "\xe2\x89\xa4"
and conj = " \xe2\x88\xa7 "

let source (formals : string) : string =
  String.concat "\n"
    [
      "code surface d=3";
      "params M";
      Printf.sprintf "gadget g(%s):" formals;
      "  measure Z q[0] -> m[0]";
      "spec g:";
      "  \xe2\x88\x80\xce\xb1 .";
      "  requires 2 " ^ le ^ " n" ^ conj ^ "3*n " ^ le ^ " M";
      "program[q: 8, c: 1]:";
      (if formals = "n" then "  g(2)" else "  g(2, 7)");
      "";
    ]

let lowered (text : string) (globals : (string * int) list) : string * string =
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain surface (Qppm_parse.parse_file text) in
  check "the source lowers" (r.Rules1.refusals = []);
  let file, _ = Qec_requires.attach ~globals ~source:text r.Rules1.file in
  let g = List.find (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = "g") file.Qec_ast.gadgets in
  (Requires.to_string g.Qec_ast.grequires, Qec_print.render file)

let () =
  let text = source "n" in
  let plain, plain_file = lowered text [] and fixed, fixed_file = lowered text [ ("M", 40) ] in
  check
    ("without the globals the conjunct reads the parameter (" ^ plain ^ ")")
    (has plain ("3*n " ^ le ^ " M"));
  check
    ("with them it reads its value (" ^ fixed ^ ")")
    (has fixed ("3*n " ^ le ^ " 40") && not (has fixed ("3*n " ^ le ^ " M")));
  check "the conjunct over the gadget's formals is the same"
    (has plain ("2 " ^ le ^ " n") && has fixed ("2 " ^ le ^ " n"));
  (* nothing else of the file moves: the two texts differ in that one operand *)
  let replaced =
    let b = Buffer.create (String.length plain_file) in
    let n = String.length plain_file and needle = "3*n " ^ le ^ " M" in
    let m = String.length needle in
    let i = ref 0 in
    while !i < n do
      if !i + m <= n && String.sub plain_file !i m = needle then (
        Buffer.add_string b ("3*n " ^ le ^ " 40");
        i := !i + m)
      else (
        Buffer.add_char b plain_file.[!i];
        incr i)
    done;
    Buffer.contents b
  in
  check "nothing else of the `.qec` changes" (replaced = fixed_file);
  (* a formal of that name is the gadget's own *)
  let formal, _ = lowered (source "n, M") [ ("M", 40) ] in
  check ("a formal named like the parameter is not replaced (" ^ formal ^ ")") (not (has formal "40"));
  print_endline
    "specialize requires: a carried conjunct reads a specialized program parameter as its value with the \
     option, by name without it; a gadget formal of that name is left"
