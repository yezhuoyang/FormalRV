(* Record parity through the three text layers.  A `.prog` guard
   `when ⊕ j < n . (c[e] ∧ P): body` compiles to the `.qppm` step
   `parity m[d] <- ⊕ ...` followed by `when m[d]:`; that text parses back to a
   `ParityC` node and compiles deterministically.  The `.qec` statement
   `parity c[d,d+1) <- ⊕ ...` renders and parses back to the same AST.
   Malformed guards are refused. *)
open Formalrv_compile

let fail fmt = Printf.ksprintf failwith fmt

let contains sub text =
  let n = String.length sub in
  let rec go i = i + n <= String.length text && (String.sub text i n = sub || go (i + 1)) in
  go 0

let with_prog text f =
  let path = Filename.temp_file "record_parity" ".prog" in
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc;
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () -> f path)

let source guard =
  String.concat "\n"
    [
      "params  n";
      "";
      "arrays  T";
      "";
      "map id()(i) = i";
      "";
      "program pgrid[q: 4, c: 3]:";
      "  for 0 \xe2\x89\xa4 i < 3:";
      "    measure i \xe2\x86\xa6 c[i]";
      "  " ^ guard;
      "    X(3)";
      "";
    ]

let good = "when \xe2\x8a\x95 j < 3 . (c[j] \xe2\x88\xa7 (T[j] >> 0) % 2 = 1):"

let rec has_parity = function
  | Qppm_ast.ParityC _ -> true
  | Qppm_ast.App (a, b) -> has_parity a || has_parity b
  | Qppm_ast.ForRange (_, _, _, b)
  | Qppm_ast.ForRangeH (_, _, _, b)
  | Qppm_ast.ForRangeDown (_, _, b)
  | Qppm_ast.Cond (_, b)
  | Qppm_ast.Embed (_, b) ->
      has_parity b
  | Qppm_ast.Ite (_, a, b) -> has_parity a || has_parity b
  | _ -> false

let check_prog_to_qppm () =
  let qppm = with_prog (source good) Progc.compile_path in
  if not (contains "parity m[" qppm) then fail "the `.qppm` has no parity step:\n%s" qppm;
  if not (contains "\xe2\x8a\x95 j < 3" qppm) then fail "the parity step lost its binder or count";
  let again = with_prog (source good) Progc.compile_path in
  if again <> qppm then fail "compiling the same guard twice gave different `.qppm` text";
  let parsed = Qppm_parse.parse_file qppm in
  match parsed.Qppm_ast.prog_body with
  | Some body when has_parity body -> ()
  | _ -> fail "the `.qppm` parity step did not parse back"

let refused_prog guard what =
  match with_prog (source guard) Progc.compile_path with
  | _ -> fail "a record-parity guard with %s was accepted" what
  | exception Failure message when contains "was accepted" message -> fail "%s" message
  | exception e ->
      let message = Printexc.to_string e in
      if not (contains "parity" message) then
        fail "a record-parity guard with %s was refused for another reason: %s" what message

let check_qec_round_trip () =
  let open Qec_ast in
  let open Gexpr in
  let sel = SelBits (CRec, { lo = Var "i"; hi = Add (Var "i", Lit 1) }, 0) in
  let body = seq_all [ Stmt (ParityRec ("i", Lit 3, Lit 1, [ sel ], { lo = Lit 3; hi = Lit 4 })) ] in
  let code = Code.rotated_surface 3 in
  let input =
    {
      params = [];
      witness = [];
      codes = [ code ];
      fsurgery = [];
      merged_decls = [];
      gadgets = [];
      prog_formals = [ FFam (code.Code.name, Lit 1, "Q") ];
      prog_q = Some (Lit 1);
      prog_c = Some (Lit 4);
      prog_anc = Some (Lit 0);
      body;
      ftotals = { t_qubits = Lit 1; t_bits = Lit 4; t_anc = Lit 0 };
    }
  in
  let text = Qec_print.render input in
  if not (contains "parity c[3,4) <- \xe2\x8a\x95 i < 3" text) then
    fail "the `.qec` parity statement did not render as expected:\n%s" text;
  let parsed = Qec_text_input.parse text in
  if parsed.body <> input.body then fail "the `.qec` parity statement did not parse back";
  if Qec_print.render parsed <> text then fail "the `.qec` parity statement did not re-render"

let () =
  check_prog_to_qppm ();
  refused_prog "when \xe2\x8a\x95 j < 3 . c[j]:" "no mask";
  refused_prog "when \xe2\x8a\x95 j . (c[j] \xe2\x88\xa7 (T[j] >> 0) % 2 = 1):" "no count";
  refused_prog "when \xe2\x8a\x95 j < 3 . (c[j] \xe2\x88\xa7 (T[j] >> 0) % 2 = 0):" "a negated mask";
  check_qec_round_trip ();
  Printf.printf
    "record parity text: .prog guard -> .qppm step (deterministic, parses back), .qec statement round trip, \
     3 malformed-guard refusals\n"
