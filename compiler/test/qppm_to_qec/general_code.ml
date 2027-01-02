(* Signed mixed-Pauli code rows through the executable declaration, the source
   `codes:` block, the symplectic well-formedness gate, both lowerings, and the
   named refusals of the CSS-only consumers.  The five-qubit code is the
   built-in non-CSS control; the six-boundary surface construction is checked
   separately below. *)
open Formalrv_compile
open Gexpr
open Test_support

let fail fmt = Printf.ksprintf failwith fmt
let checked = ref 0

let check name ok =
  if not ok then fail "general code: %s" name;
  incr checked

let five = Code.five_qubit

let negate i (b : Code.block) =
  {
    b with
    Code.stabs = List.mapi (fun j o -> if j = i then { o with Code.negative = true } else o) b.Code.stabs;
  }

let yy_code : Code.block =
  {
    name = "YY";
    n = 2;
    k = 1;
    d = 1;
    stabs = [ Code.oper_of_word "YY" ];
    log_x = [ Code.oper_of_word "XX" ];
    log_z = [ Code.oper_of_word "XZ" ];
    phases = [];
    tgates = [];
  }

let five_source =
  String.concat "\n"
    [
      "code FiveQubit d=3";
      "codes:";
      "  FiveQubit [[5,1,3]]:";
      "    stab    X[0]Z[1]Z[2]X[3]";
      "    stab    X[1]Z[2]Z[3]X[4]";
      "    stab    X[0]X[2]Z[3]Z[4]";
      "    stab    Z[0]X[1]X[3]Z[4]";
      "    logX[0] X[0]X[1]X[2]X[3]X[4]";
      "    logZ[0] Z[0]Z[1]Z[2]Z[3]Z[4]";
      "";
      "program[q: 1, c: 1]:";
      "  measure Z q[0] -> c[0]";
      "";
    ]

let signed_source =
  String.concat "\n"
    [
      "code Signed d=1";
      "codes:";
      "  Signed [[2,1,1]]:";
      "    stab    -Y[0]Y[1]";
      "    logX[0] X[0]X[1]";
      "    logZ[0] X[0]Z[1]";
      "";
      "program[q: 1, c: 1]:";
      "  measure Z q[0] -> c[0]";
      "";
    ]

let () =
  (* Rows print and read back byte for byte, sign and letters included. *)
  List.iter
    (fun text ->
      match Code.oper_parse text with
      | Ok row -> check ("row round trip " ^ text) (Code.oper_pretty row = text)
      | Error e -> fail "row %s did not parse: %s" text e)
    [ "X[0]"; "-X[0]Z[1]Y[2]"; "Z[3]Z[4]"; "-Y[7]"; "X[10]Z[2]" ];
  List.iter
    (fun text ->
      match Code.oper_parse text with
      | Ok _ -> fail "malformed row accepted: `%s`" text
      | Error _ -> incr checked)
    [ ""; "-"; "X"; "X[a]"; "X[0]Q[1]"; "X[0"; "X[]" ];
  check "a uniform row reports its letter" (Code.uniform_kind (Code.uniform Code.PZ [ 0; 1 ]) = Some Code.PZ);
  check "a mixed row reports no letter" (Code.uniform_kind (Code.oper_of_word "XZ") = None);
  check "an empty row reports no letter" (Code.uniform_kind { Code.negative = false; sites = [] } = None);

  (* The five-qubit code is a well-formed stabiliser code and not CSS. *)
  check "five-qubit code is well-formed" (Code.check_wf five).Code.wf_ok;
  check "five-qubit code is not CSS" (not (Code.is_css five));
  check "Steane is CSS" (Code.is_css Code.steane);
  check "symplectic rank of the four generators is 4" (Code.symplectic_rank 5 five.Code.stabs = 4);
  check "YY code is well-formed" (Code.check_wf yy_code).Code.wf_ok;
  check "signs leave well-formedness unchanged"
    ((Code.check_wf (negate 2 five)).Code.wf_ok && (Code.check_wf (negate 0 yy_code)).Code.wf_ok);
  check "commutation is symplectic, not same-letter"
    (Code.commutes (Code.oper_of_word "XZZXI") (Code.oper_of_word "IXZZX")
    && not (Code.commutes (Code.oper_of_word "XZZXI") (Code.oper_of_word "ZIIII")));
  let refused name (b : Code.block) needle =
    let wf = Code.check_wf b in
    if wf.Code.wf_ok then fail "malformed code accepted: %s" name;
    if not (List.exists (fun n -> contains n needle) wf.Code.wf_notes) then
      fail "%s: expected a note mentioning `%s`, got: %s" name needle (String.concat " | " wf.Code.wf_notes);
    incr checked
  in
  refused "anticommuting generators"
    { five with Code.stabs = [ Code.oper_of_word "XZZXI"; Code.oper_of_word "ZIIII" ] }
    "anticommute";
  refused "k disagrees with the symplectic rank" { five with Code.k = 2 } "symplectic rank";
  refused "logical anticommuting with a check"
    { five with Code.log_x = [ Code.oper_of_word "XIIII" ] }
    "anticommutes with check";
  refused "logical pair commuting" { five with Code.log_z = [ Code.oper_of_word "XXXXX" ] } "not symplectic";
  refused "empty row"
    { five with Code.stabs = { Code.negative = false; sites = [] } :: List.tl five.Code.stabs }
    "empty";
  refused "repeated qubit"
    {
      five with
      Code.stabs =
        { Code.negative = false; sites = [ (0, Code.PX); (0, Code.PZ) ] } :: List.tl five.Code.stabs;
    }
    "repeats";

  (* A source can declare its own code, in the `.qec` grammar. *)
  let src = Qppm_parse.parse_file five_source in
  check "the source carries its declared code" (src.Qppm_ast.codes_decl = [ five ]);
  check "the declared code resolves before the registry"
    (Code.resolve ~declared:src.Qppm_ast.codes_decl "FiveQubit" 3 == List.hd src.Qppm_ast.codes_decl);
  check "the registry still resolves the built-in name" (Code.resolve "fivequbit" 3 = five);
  (match Code.resolve "surface" 1000000 with
  | exception Failure why ->
      check "a distance without end is refused with the largest one"
        (contains why "the largest distance is 201")
  | _ -> fail "a distance without end was accepted");
  (match Code.resolve ~declared:src.Qppm_ast.codes_decl "FiveQubit" 5 with
  | _ -> fail "a distance disagreeing with the declared triple was accepted"
  | exception Failure _ -> incr checked);
  (match
     Qppm_parse.parse_file
       (String.concat "\n"
          [
            "codes:";
            "  Bad [[2,1,1]]:";
            "    stab    X[0]Q[1]";
            "";
            "program[q: 1, c: 1]:";
            "  measure Z q[0] -> c[0]";
            "";
          ])
   with
  | _ -> fail "a malformed declared row was accepted"
  | exception Qppm_parse.Parse_error _ -> incr checked);
  (match
     Qppm_parse.parse_file
       (String.concat "\n"
          [
            "codes:";
            "  Bad [[2,1,1]]:";
            "    logX[1] X[0]";
            "";
            "program[q: 1, c: 1]:";
            "  measure Z q[0] -> c[0]";
            "";
          ])
   with
  | _ -> fail "a mis-numbered logical representative was accepted"
  | exception Qppm_parse.Parse_error _ -> incr checked);

  (* R1 prints the declared rows as written; the listing extracts them with the general ladder. *)
  let target = (Rules1.compile five src).Rules1.file in
  let qec = Qec_print.render target in
  check "the .qec repeats the mixed rows"
    (contains qec "stab    X[0]Z[1]Z[2]X[3]" && contains qec "FiveQubit [[5,1,3]]:");
  let sys = Sys_statevector.compile target in
  let listing = Sys_render.render sys in
  check "the listing extracts a mixed row with CNOT and CZ" (contains listing "CZ" && contains listing "CNOT");
  check "the listing has no CY for an X/Z-only code" (not (contains listing "CY"));

  let src2 = Qppm_parse.parse_file signed_source in
  let signed = Code.resolve ~declared:src2.Qppm_ast.codes_decl "Signed" 1 in
  check "the signed declaration reads back negative" (List.hd signed.Code.stabs).Code.negative;
  check "the signed declaration is well-formed" (Code.check_wf signed).Code.wf_ok;
  let target2 = (Rules1.compile signed src2).Rules1.file in
  let qec2 = Qec_print.render target2 in
  check "the .qec repeats the sign" (contains qec2 "stab    -Y[0]Y[1]");
  let round =
    Qppm_parse.parse_file
      (String.concat "\n"
         (List.filter
            (fun l -> l <> "")
            (String.split_on_char '\n'
               ("codes:\n"
               ^ String.concat "\n"
                   (List.filter
                      (fun l -> contains l "[[" || contains l "stab" || contains l "log")
                      (String.split_on_char '\n' qec2))
               ^ "\n\nprogram[q: 1, c: 1]:\n  measure Z q[0] -> c[0]\n"))))
  in
  check "the printed codes section re-reads to the same declaration" (round.Qppm_ast.codes_decl = [ signed ]);
  let sys2 = Sys_statevector.compile target2 in
  let listing2 = Sys_render.render sys2 in
  check "a Y check extracts with CY" (contains listing2 "CY");

  let factor : Qec_ast.lfactor =
    { lfam = "LogicData"; patch = Lit 0; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }
  in
  let read = Qec_ast.Stmt (Qec_ast.MeasLogical (factor, { Qec_ast.lo = Lit 0; hi = Lit 1 })) in
  (match
     Sys_statevector.refusal
       {
         target2 with
         codes = [ yy_code ];
         prog_formals = [ Qec_ast.FFam (yy_code.name, Lit 1, "LogicData") ];
         merged_decls = [];
         body = read;
       }
   with
  | None -> fail "a transversal readout of a mixed representative was accepted"
  | Some m ->
      check "the refusal of the readout names the code"
        (contains m "uniform X or Z representative (code `YY`)"));
  Printf.printf "general code: %d checks (five-qubit, YY, signed rows, declared codes, named refusals)\n"
    !checked

(* This is the published six-boundary geometry, not the LP2 regression code
   or two disconnected copies of a one-qubit patch. The ordinary catalog
   printer/parser is also the optional export path used by integration. *)
let two_qubit_catalog d =
  let code = Code.two_qubit_surface d in
  let wf = Code.check_wf code in
  check "two-qubit surface stabilizer algebra" wf.Code.wf_ok;
  let text = "codes:\n" ^ String.concat "\n" (Qec_print.code_lines code) ^ "\n" in
  let codes, surgery = Qec_text_input.parse_catalog text in
  check "two-qubit surface exact catalog roundtrip" (codes = [ code ] && surgery = []);
  (code, text)

let () =
  let before = !checked in
  List.iter
    (fun d ->
      let code, _ = two_qubit_catalog d in
      check "two-qubit surface dimensions and independent checks"
        (code.n = 2 * d * d
        && code.k = 2
        && List.length code.stabs = code.n - 2
        && Code.symplectic_rank code.n code.stabs = code.n - 2);
      check "two-qubit surface is CSS with local weight-two/four checks"
        (Code.is_css code
        && List.for_all (fun row -> List.mem (List.length row.Code.sites) [ 2; 4 ]) code.stabs);
      check "two-qubit surface declares both logical pairs"
        (List.length code.log_x = 2 && List.length code.log_z = 2);
      (* Check equality modulo the signed stabilizer group, using the existing
       Pauli product and signed elimination. An unsigned span check alone
       would also accept the opposite boundary outcome. *)
      List.iter
        (fun (kind, logical, side) ->
          let boundary = Code.uniform kind (List.init d (fun y -> (y * (2 * d)) + side)) in
          let residual = Surgery_algebra.of_oper code.n boundary in
          Surgery_algebra.mul_into residual
            (Surgery_algebra.product_of_rows code.n code [ (logical, 0); (logical, 1) ]);
          let row = Surgery_algebra.oper_of_ps code.n residual in
          let rank, consistent = Code.symplectic_analysis code.n (row :: code.stabs) in
          check "six-boundary product equals its two logical operators" (rank = code.n - 2 && consistent);
          let rank, consistent =
            Code.symplectic_analysis code.n ({ row with Code.negative = not row.negative } :: code.stabs)
          in
          check "opposite signed boundary product refuses" (rank = code.n - 2 && not consistent))
        [ (Code.PX, Qppm_ast.X, 0); (Code.PZ, Qppm_ast.Z, (2 * d) - 1) ];
      let right_x = Code.uniform Code.PX (List.init d (fun y -> (y * (2 * d)) + ((2 * d) - 1))) in
      check "right X is not the left X1 X2 boundary"
        (List.exists (fun s -> not (Code.commutes right_x s)) code.stabs))
    [ 3; 5; 13 ];
  let code = Code.two_qubit_surface 5 in
  let boundary_rows = List.filter (fun row -> List.length row.Code.sites = 2) code.stabs in
  let expected =
    List.map
      (fun (kind, sites) -> Code.uniform kind sites)
      [
        (Code.PX, [ 0; 1 ]);
        (Code.PX, [ 2; 3 ]);
        (Code.PZ, [ 5; 6 ]);
        (Code.PZ, [ 7; 8 ]);
        (Code.PX, [ 41; 42 ]);
        (Code.PX, [ 43; 44 ]);
        (Code.PZ, [ 46; 47 ]);
        (Code.PZ, [ 48; 49 ]);
        (Code.PZ, [ 10; 20 ]);
        (Code.PZ, [ 30; 40 ]);
        (Code.PX, [ 9; 19 ]);
        (Code.PX, [ 29; 39 ]);
      ]
  in
  check "Figure 37 d5 exact six boundary segments"
    (List.sort compare boundary_rows = List.sort compare expected);
  check "Figure 37 d5 bright Z and dark X checkerboard"
    (List.mem (Code.uniform Code.PZ [ 0; 1; 10; 11 ]) code.stabs
    && List.mem (Code.uniform Code.PX [ 1; 2; 11; 12 ]) code.stabs);
  check "Figure 37 explicit coordinate convention for logicals"
    (code.log_x = [ Code.uniform Code.PX [ 4; 5; 6; 7; 8; 9 ]; Code.uniform Code.PX [ 45; 46; 47; 48; 49 ] ]
    && code.log_z
       = [ Code.uniform Code.PZ [ 0; 1; 2; 3; 4 ]; Code.uniform Code.PZ [ 40; 41; 42; 43; 44; 45 ] ]);
  check "missing surface boundary check refuses declared k"
    (not (Code.check_wf { code with stabs = List.tl code.stabs }).wf_ok);
  let bad =
    List.map
      (fun row -> if row = Code.uniform Code.PX [ 0; 1 ] then Code.uniform Code.PZ [ 0; 1 ] else row)
      code.stabs
  in
  check "changed surface boundary letter refuses" (not (Code.check_wf { code with stabs = bad }).wf_ok);
  check "incorrect surface logical representative refuses"
    (not (Code.check_wf { code with log_x = Code.uniform Code.PX [ 0 ] :: List.tl code.log_x }).wf_ok);
  List.iter
    (fun d ->
      check "two-qubit surface rejects unsupported distance"
        (try
           ignore (Code.two_qubit_surface d);
           false
         with Invalid_argument _ -> true))
    [ -1; 0; 1; 2; 4 ];
  check "two-qubit surface rejects overflowing dimensions"
    (try
       ignore (Code.two_qubit_surface max_int);
       false
     with Gexpr.Refused _ -> true);
  Printf.printf
    "two-qubit surface: %d checks, actual d3/d5/d13 rows, signed boundary products, catalog roundtrip and \
     refusal controls; no distance-search or fast-block schedule claim\n\
     %!"
    (!checked - before);
  match Array.to_list Sys.argv with
  | [ _ ] -> ()
  | [ _; "--export-two-qubit-surface"; distance; path ] ->
      let d =
        match int_of_string_opt distance with Some d -> d | None -> fail "distance must be an integer"
      in
      let code, text = two_qubit_catalog d in
      Artifact_io.write_file path text;
      Printf.printf "Exported %s [[%d,%d,%d]] with %d checks to %s\n%!" code.name code.n code.k code.d
        (List.length code.stabs) path
  | _ -> fail "usage: general_code [--export-two-qubit-surface DIST PATH]"
