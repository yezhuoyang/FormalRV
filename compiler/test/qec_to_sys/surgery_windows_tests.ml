(* Whole-orbit windows of an affine progression (Surgery_windows.windows): equal to a brute-force oracle that
   enumerates the trips (the module itself never does), on the LP24 orbit shape and on small shapes, over
   strides, offsets, block crossings and partial blocks. *)

open Formalrv_compile
open Surgery_window_passes

(* An authored cyclic support graph, imported without any workload. The extra
   Steane check is the product of two declared Z checks, so it preserves the
   code and closes the triangle on the logical X support {0,1,2}. *)
let authored_graph_test () =
  let open Qec_ast in
  let open Qec_shift in
  let code =
    {
      Code.steane with
      name = "CycleSteane";
      stabs = Code.steane.stabs @ [ Code.uniform Code.PZ [ 0; 1; 4; 5 ] ];
    }
  in
  let w = Surgery_generator.generate ~name:"AuthoredCycle" code [ [ (Qppm_ast.X, 0) ] ] in
  let decls = [ SPart w.part; SSystem w.system ] in
  let text =
    String.concat "\n"
      (("codes:" :: Qec_print.code_lines code) @ List.concat_map Qec_print.surgery_decl_lines decls)
    ^ "\n"
  in
  let codes, imported = Qec_text_input.parse_catalog text in
  check "declarations-only catalog preserves code and graph rows" (codes = [ code ] && imported = decls);
  let refuse_catalog label suffix =
    match Qec_text_input.parse_catalog (text ^ suffix) with
    | _ -> check label false
    | exception Qec_text_operands.Error _ -> ()
  in
  refuse_catalog "catalog rejects extraneous top-level content" "params hidden\n";
  refuse_catalog "catalog does not drop canonical templates"
    "  dropped = canonical_product base=CycleSteane factors=1 requires=unused\n";
  let source ~in_gadget code letter =
    let body = [ "  measure " ^ letter ^ " q[0] -> m[0]"; "  when m[0]:"; "    frame X q[0]" ] in
    let lines =
      if in_gadget then [ "gadget readOne():" ] @ body @ [ "program[q: 1, c: 1]:"; "  readOne()"; "" ]
      else [ "program[q: 1, c: 1]:" ] @ body @ [ "" ]
    in
    let f = Qppm_parse.parse_file (String.concat "\n" lines) in
    { f with Qppm_ast.codes_decl = [ code ] }
  in
  let run ?(in_gadget = true) code imported letter =
    let lower ~quiet:_ =
      Qec_lowering.compile_with (Qec_lowering.R1 "authored graph test") code (source ~in_gadget code letter)
    in
    let old = !(Optional_passes.merge_windows.cell) in
    Optional_passes.merge_windows.cell := true;
    Fun.protect
      ~finally:(fun () -> Optional_passes.merge_windows.cell := old)
      (fun () -> Surgery_windows_pass.lower_with_windows ~lower ~syms:imported)
  in
  let result, log = run code imported "X" in
  let f = Qec_text_input.parse (Qec_print.render result.Rules1.file) in
  check "authored provider survives complete QEC readback" (f.fsurgery = decls);
  check "the exact authored product replaces its serial merge" ((Qec_print.count_file f).merges = 0);
  let has text part =
    let n = String.length part in
    let rec go i = i + n <= String.length text && (String.sub text i n = part || go (i + 1)) in
    go 0
  in
  check "coverage reports one exact authored graph site"
    (List.exists (fun s -> has s "1 exact authored graph sites; 0 serial") log);
  (match
     (Qec_operand_families.validate f, Qec_scalar_scope.validate f, Qec_surgery_certificate.validate f)
   with
  | Ok (), Ok (), Ok () -> ()
  | a, b, c ->
      List.iter
        (function Error why -> Printf.printf "authored graph admission: %s\n" why | Ok () -> ())
        [ a; b; c ];
      check "full authored graph QEC is admitted" false);
  let graph = Option.get (Surgery_parts.graph_of_part codes w.part) in
  let shape = Merge_group_windows.gshape (Merge_group_windows.genv f) [ (code, [ (Qppm_ast.X, 0) ]) ] in
  check "provider reserves cycle rows in addition to base and vertex rows"
    (Array.length graph.gd_cycles = 1
    && shape.sys = w.system.sname
    && shape.rows = Array.length graph.gd_base + Array.length graph.gd_new + Array.length graph.gd_cycles);
  let unmatched, log = run code imported "Z" in
  check "uncovered catalog product stays serial with an explicit refusal"
    ((Qec_print.count_file unmatched.file).merges = 1
    && List.exists (fun s -> has s "generic replacement refused") log);
  let generic, _ = run code [] "Z" in
  check "codes without authored graph providers retain generic lowering"
    ((Qec_print.count_file generic.file).merges = 0);
  (* Two interleaved copies supply a real order-two symmetry as well as an
     authored graph. That symmetry must not bypass exact-provider selection. *)
  let copy bit (row : Code.oper) =
    { row with sites = List.map (fun (q, p) -> ((2 * q) + bit, p)) row.sites }
  in
  let paired =
    {
      code with
      name = "CyclePairs";
      n = 2 * code.n;
      k = 2 * code.k;
      stabs = List.concat_map (fun row -> [ copy 0 row; copy 1 row ]) code.stabs;
      log_x = List.concat_map (fun row -> [ copy 0 row; copy 1 row ]) code.log_x;
      log_z = List.concat_map (fun row -> [ copy 0 row; copy 1 row ]) code.log_z;
    }
  in
  let paired_w = Surgery_generator.generate ~name:"AuthoredPairs" paired [ [ (Qppm_ast.X, 0) ] ] in
  let sym = { yname = "exchange"; ycode = paired.name; yorder = 2; ystride = 1 } in
  Surgery_parts.check_symmetry [ paired ] sym;
  let paired_result, paired_log =
    run ~in_gadget:false paired [ SSym sym; SPart paired_w.part; SSystem paired_w.system ] "X"
  in
  check
    ("an admitted symmetry cannot bypass an authored graph provider: " ^ String.concat "; " paired_log)
    ((Qec_print.count_file paired_result.file).merges = 0
    && List.exists (fun s -> has s "1 exact authored graph sites; 0 serial") paired_log);
  (match Qec_surgery_certificate.validate paired_result.file with
  | Ok () -> ()
  | Error m -> check ("combined symmetry/provider output is admitted: " ^ m) false);
  (match Window_shapes.append_declarations decls [ SPart { w.part with psites = w.part.psites + 1 } ] with
  | _ -> check "conflicting catalog declarations are refused" false
  | exception Failure m ->
      check "conflicting catalog declarations name the conflict" (has m "conflicting surgery part"));
  (* Native symbolic readout: the real loop stays parameterized; only its finite
     logical residue chooses a declared provider. A later gadget reads the
     source cell, so both lowerers must preserve the source-register interface. *)
  let paired_other = Surgery_generator.generate ~name:"AuthoredPairs1" paired [ [ (Qppm_ast.X, 1) ] ] in
  let native_decls =
    [ SPart paired_w.part; SSystem paired_w.system; SPart paired_other.part; SSystem paired_other.system ]
  in
  let native_source =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "gadget readMany(n,base,cb):";
           "  for 0 <= i < n:";
           "    measure X q[base+i] -> c[cb+i]";
           "    when c[cb+i]:";
           "      frame Z q[base+i]";
           "gadget readLater(cb):";
           "  when c[cb]:";
           "    frame Z q[0]";
           "program[q: 4, c: 10]:";
           "  readMany(3,1,7)";
           "  readLater(7)";
           "";
         ])
  in
  let native_source = { native_source with Qppm_ast.codes_decl = [ paired ] } in
  let native_run ?(source = native_source) lowering declarations transform =
    let lower ~quiet:_ =
      let result = Qec_lowering.compile_with lowering paired source in
      transform { result with Rules1.file = { result.file with fsurgery = declarations } }
    in
    let old = !(Optional_passes.merge_windows.cell) in
    Optional_passes.merge_windows.cell := true;
    Fun.protect
      ~finally:(fun () -> Optional_passes.merge_windows.cell := old)
      (fun () ->
        Surgery_windows_pass.lower_with_native_windows ~catalog:([ paired ], declarations) ~lower
          ~syms:declarations)
  in
  List.iter
    (fun lowering ->
      let result, log = native_run lowering native_decls Fun.id in
      let file = Qec_text_input.parse (Qec_print.render result.Rules1.file) in
      check "native symbolic readout emits every exact residue arm"
        (List.exists (fun s -> has s "1 source measurements, 2 exact residue arms") log
        && (Qec_print.count_file file).merges = 0);
      check "native symbolic readout retains source store and reset"
        (has (Qec_print.render file) "source c[" && has (Qec_print.render file) "frame on source c[");
      match
        ( Qec_operand_families.validate file,
          Qec_scalar_scope.validate file,
          Qec_surgery_certificate.validate file )
      with
      | Ok (), Ok (), Ok () -> ()
      | a, b, c ->
          List.iter
            (function Error why -> Printf.printf "native graph admission: %s\n" why | Ok () -> ())
            [ a; b; c ];
          check "native symbolic readout is admitted after readback" false)
    [ Qec_lowering.R1 "native readout test"; Qec_lowering.Chain ];
  let selected_source =
    let open Qppm_ast in
    let selected =
      { qubit = Gexpr.Lit 0; kind = Z; reg = Q; sel = Some { creg = C; cidx = Gexpr.Var "cb" } }
    in
    let readers =
      seq_all
        [
          FrameP [ selected ];
          ParityC
            ( "j",
              Gexpr.Lit 1,
              { creg = C; cidx = Gexpr.Add (Gexpr.Var "cb", Gexpr.Var "j") },
              Gexpr.PIsZero (Gexpr.Lit 0),
              { creg = M; cidx = Gexpr.Lit 0 } );
          Cond ({ creg = M; cidx = Gexpr.Lit 0 }, FrameP [ { selected with sel = None } ]);
        ]
    in
    {
      native_source with
      gadgets =
        List.map
          (fun g -> if g.gname = "readLater" then { g with gbody = App (g.gbody, readers) } else g)
          native_source.gadgets;
    }
  in
  List.iter
    (fun lowering ->
      let result, log = native_run ~source:selected_source lowering native_decls Fun.id in
      let reader = List.find (fun (g : gadget) -> g.gname = "readLater") result.file.gadgets in
      let rec statements = function
        | Stmt s -> [ s ]
        | Seq (a, b) -> statements a @ statements b
        | ForRange (_, _, _, b) | Guard (_, b) -> statements b
        | _ -> []
      in
      let ss = statements reader.gbody in
      check "selected Pauli reads the kept source cell across a graph producer call"
        (List.exists
           (fun s ->
             List.exists
               (fun f -> match f.lsel with Some (SelSrc (Qppm_ast.C, _)) -> true | _ -> false)
               (Qec_operand_families.factors s))
           ss);
      check "parity family reads source cells rather than stale graph private exports"
        (List.exists (function ParityRec (_, _, _, [ SelSrc (Qppm_ast.C, _) ], _) -> true | _ -> false) ss
        && List.exists (fun s -> has s "1 source measurements, 2 exact residue arms") log))
    [ Qec_lowering.R1 "native source selector test"; Qec_lowering.Chain ];
  let inherited_calls = ref 0 in
  Local_plan.with_measurement_provider
    (fun _ _ _ ~source_store:_ ->
      incr inherited_calls;
      None)
    (fun () ->
      (match native_run Qec_lowering.Chain [ SPart paired_w.part; SSystem paired_w.system ] Fun.id with
      | _ -> check "symbolic dispatch refuses an incomplete residue catalog" false
      | exception Surgery_generator.Refused why ->
          check "incomplete catalog refusal names exact-provider boundary"
            (has why "generic replacement refused"));
      ignore (Qec_lowering.compile_with Qec_lowering.Chain paired native_source);
      check "native provider hook is restored after refusal" (!inherited_calls > 0));
  check "native source-binding policy is restored after lowering" (not (Local_plan.uses_source_bindings ()));
  (* Actual private source leaves have a decoded-band binding, unlike anonymous
     compiler measurements. Their logical ports and outcomes follow loop pitch. *)
  let private_source =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "gadget privateRead(n):";
           "  for 0 <= i < n:";
           "    prepare |Y+> -> anc[i]";
           "    measure X anc[i] -> m[i]";
           "    when m[i]:";
           "      frame Z q[0]";
           "program[q: 4, c: 0]:";
           "  privateRead(2)";
           "";
         ])
  in
  let private_source = { private_source with Qppm_ast.codes_decl = [ paired ] } in
  List.iter
    (fun lowering ->
      let result, log = native_run ~source:private_source lowering native_decls Fun.id in
      let file = result.Rules1.file in
      let rec statements = function
        | Stmt s -> [ s ]
        | Seq (a, b) -> statements a @ statements b
        | ForRange (_, _, _, b) | Guard (_, b) -> statements b
        | _ -> []
      in
      let ss = List.concat_map (fun (g : gadget) -> statements g.gbody) file.gadgets in
      check "private logical-port readout selects one fixed graph without residue dispatch"
        (List.exists
           (fun s -> has s "1 source measurements, 0 exact residue arms, 1 fixed singleton sites")
           log
        && (Qec_print.count_file file).merges = 0);
      check "private readout correction consumes the one-bit decoded outcome"
        (List.exists
           (function
             | CondFrame ([ SelBits (CRec, b, _) ], _) -> Gexpr.fold (Gexpr.Sub (b.hi, b.lo)) = Gexpr.Lit 1
             | _ -> false)
           ss
        && not (List.exists (function StoreSrc _ -> true | _ -> false) ss));
      check "loop relocation keeps the private graph target and slot together"
        (List.exists
           (function
             | Surgery { products = [ [ x ] ]; blocks = [ (fam, patch) ]; _ } ->
                 fam = "LogicalAncilla" && x.lfam = fam
                 && Gexpr.fold x.patch = Gexpr.fold patch
                 && List.exists
                      (fun v -> String.starts_with ~prefix:"i" v || String.starts_with ~prefix:"map" v)
                      (Code_layout.free_vars [] patch)
             | _ -> false)
           ss);
      let roundtrip = Qec_text_input.parse (Qec_print.render file) in
      match
        ( Qec_operand_families.validate roundtrip,
          Qec_scalar_scope.validate roundtrip,
          Qec_surgery_certificate.validate roundtrip )
      with
      | Ok (), Ok (), Ok () -> ()
      | a, b, c ->
          List.iter
            (function Error why -> Printf.printf "private graph admission: %s\n" why | Ok () -> ())
            [ a; b; c ];
          check "private graph passes existing admissions after readback" false)
    [ Qec_lowering.R1 "native private readout test"; Qec_lowering.Chain ];
  (* A source measurement at an explicit kept destination may use a provider;
     the anonymous internal M[0] measurement manifest must never invoke it. *)
  let f =
    {
      lfam = "LogicData";
      patch = Gexpr.Lit 0;
      logical = Gexpr.Mod (Gexpr.Var "q", Gexpr.Lit 2);
      lkind = Qppm_ast.X;
      bound_depth = 0;
      lsel = None;
    }
  in
  let p = Local_plan.measurement_protocol ~code:paired ~commuting:true [ f ] in
  let invoked = ref 0 in
  Local_plan.with_measurement_provider
    (fun _ _ _ ~source_store:_ ->
      incr invoked;
      None)
    (fun () ->
      ignore
        (Local_plan.place_measurement
           ~start:
             {
               syndrome = Gexpr.Lit 0;
               physical = Gexpr.Lit 0;
               records = Gexpr.Lit 0;
               logical = Gexpr.Lit 0;
               source = Gexpr.Lit 0;
             }
           ~block_name:"internal"
           ~destination:{ Qppm_ast.creg = Qppm_ast.M; cidx = Gexpr.Lit 0 }
           p));
  check "synthetic internal measurement cannot select the source provider" (!invoked = 0);
  (* All three private coordinate spaces relocate together, while the source
     result and subsequent source-cell continuation keep absolute indices. *)
  let one = { lo = Gexpr.Lit 2; hi = Gexpr.Lit 3 } and checks = { lo = Gexpr.Lit 3; hi = Gexpr.Lit 6 } in
  let syn = { lo = Gexpr.Lit 4; hi = Gexpr.Lit 13 } and rd = { lo = Gexpr.Lit 3; hi = Gexpr.Lit 5 } in
  let shape =
    Merge_group_windows.gshape
      (Merge_group_windows.genv_catalog [ paired ] native_decls)
      [ (paired, [ (Qppm_ast.X, 0) ]) ]
  in
  let target = [ { f with logical = Gexpr.Lit 0 } ] in
  let body =
    seq_all
      (Merge_group_windows.gwindow_body ~shape ~wname:"Relocated" ~target
         ~blocks:[ ("LogicData", Gexpr.Lit 0) ]
         ~rounds:(Gexpr.Lit 3) ~sanc:one ~chk:checks ~syn ~sout:one ~rd
      @ [
          Stmt (StoreSrc (Qppm_ast.C, Gexpr.Lit 7, SelBits (CRec, one, 2)));
          Stmt (CondFrame ([ SelSrc (Qppm_ast.C, Gexpr.Lit 7) ], target));
        ])
  in
  let shifted = shift_rec (Gexpr.Lit 30) 1 (shift_syn (Gexpr.Lit 20) 1 (shift_anc (Gexpr.Lit 10) body)) in
  let bshift n (b : band) = { lo = Gexpr.Add (Gexpr.Lit n, b.lo); hi = Gexpr.Add (Gexpr.Lit n, b.hi) } in
  let items = Window_operands.flatten shifted in
  check "graph allocation and decoder bands relocate in their own namespaces"
    (List.exists
       (function Stmt (Surgery s) -> s.sanc = bshift 10 one && s.sout = bshift 30 one | _ -> false)
       items
    && List.exists
         (function
           | Stmt (ExtractSurgery (_, _, a, s)) -> a = bshift 10 checks && s = bshift 20 syn | _ -> false)
         items
    && List.exists (function Stmt (SplitSurgery (_, _, _, r)) -> r = bshift 30 rd | _ -> false) items);
  check "source store moves its measured selector but not its source destination"
    (List.exists
       (function
         | Stmt (StoreSrc (Qppm_ast.C, Gexpr.Lit 7, SelBits (CRec, b, 2))) -> b = bshift 30 one | _ -> false)
       items
    && List.exists
         (function Stmt (CondFrame ([ SelSrc (Qppm_ast.C, Gexpr.Lit 7) ], _)) -> true | _ -> false)
         items);
  check "native graph record census includes syndrome and split outcomes"
    ((Qec_totals.totals_env [] shifted).t_bits = Gexpr.Lit 35);
  let port depth =
    { (List.hd target) with lfam = "LogicalAncilla"; patch = Gexpr.Lit 3; bound_depth = depth }
  in
  let port_body depth =
    seq_all
      (Merge_group_windows.gwindow_body ~shape ~wname:"PortRelocated"
         ~target:[ port depth ]
         ~blocks:[ ("LogicalAncilla", Gexpr.Lit 3) ]
         ~rounds:(Gexpr.Lit 3) ~sanc:one ~chk:checks ~syn ~sout:one ~rd)
  in
  List.iter
    (fun depth ->
      let moved = shift_lanc (Gexpr.Lit 10) 1 (port_body depth) in
      let expected = if depth > 1 then Gexpr.Add (Gexpr.Lit 10, Gexpr.Lit 3) else Gexpr.Lit 3 in
      let ss = Window_operands.flatten moved in
      check "logical-port surgery target, slot and split share the producer depth"
        (List.exists
           (function
             | Stmt (Surgery { products = [ [ x ] ]; blocks = [ (_, patch) ]; _ }) ->
                 x.patch = expected && patch = expected
             | _ -> false)
           ss
        && List.exists
             (function Stmt (SplitSurgery ([ [ x ] ], _, _, _)) -> x.patch = expected | _ -> false)
             ss))
    [ 0; 2 ];
  let old = { lo = Gexpr.Lit 4; hi = Gexpr.Lit 6 } and moved = { lo = Gexpr.Lit 20; hi = Gexpr.Lit 21 } in
  let untouched = { lo = Gexpr.Lit 30; hi = Gexpr.Lit 31 } in
  let factor =
    {
      lfam = "LogicData";
      patch = Gexpr.Lit 0;
      logical = Gexpr.Lit 0;
      lkind = Qppm_ast.X;
      bound_depth = 0;
      lsel = Some (SelNot (SelBits (CRec, old, 0)));
    }
  in
  let readers =
    Seq
      ( Stmt (Frame [ factor ]),
        Stmt
          (ParityRec
             ( "parityIndex",
               Gexpr.Lit 1,
               Gexpr.Lit 1,
               [ SelBits (CRec, old, 0); SelBits (CRec, untouched, 2) ],
               untouched )) )
  in
  (match Window_operands.rewrite_reads (Window_operands.same_band old) moved 3 readers with
  | Seq
      ( Stmt (Frame [ { lsel = Some (SelNot (SelBits (CRec, b, 3))); _ } ]),
        Stmt (ParityRec (_, _, _, [ SelBits (CRec, c, 3); SelBits (CRec, keep, 2) ], dest)) ) ->
      check "selected-factor and parity readers move together without changing unrelated bands"
        (b = moved && c = moved && keep = untouched && dest = untouched)
  | _ -> check "selected-factor and parity reader rewrite keeps guards and writer depth" false);
  let rotation =
    Stmt
      (PpmRot
         {
           rneg = false;
           rcommuting = true;
           raxis = [ factor ];
           rexp = Gexpr.Lit 3;
           rmagic = Gexpr.Lit 1;
           ranc = untouched;
           rbits = untouched;
           rrounds = Gexpr.Lit 3;
         })
  in
  (match Window_operands.rewrite_reads (Window_operands.same_band old) moved 3 rotation with
  | Stmt (PpmRot { raxis = [ { lsel = Some (SelNot (SelBits (CRec, b, 3))); _ } ]; ranc; rbits; _ }) ->
      check "rotation selector moves while its allocated bands stay fixed"
        (b = moved && ranc = untouched && rbits = untouched)
  | _ -> check "rotation selector participates in the shared factor mapper" false);
  Printf.printf
    "surgery windows: declarations-only graph catalog, exact provider and full row reservation, readback \
     admission, unmatched-product refusal and generic fallback passed\n"

let () =
  let shapes =
    [
      { Surgery_windows.k = 1480; ell = 91; nfree = 16 };
      { k = 37; ell = 4; nfree = 8 };
      { k = 20; ell = 3; nfree = 4 };
    ]
  in
  let cases = ref 0 in
  List.iter
    (fun (o : Surgery_windows.orbits) ->
      let reach = 3 * o.k in
      List.iter
        (fun a ->
          let step = max 1 (o.k / 7) in
          let c = ref 0 in
          while !c < reach do
            List.iter
              (fun (lo, len) ->
                let hi = lo + len in
                let got = Surgery_windows.window_products o ~c:!c ~a ~lo ~hi
                and want = if o.nfree mod a = 0 then oracle o ~c:!c ~a ~lo ~hi else 0 in
                incr cases;
                check
                  (Printf.sprintf "k=%d c=%d a=%d [%d,%d): %d against oracle %d" o.k !c a lo hi got want)
                  (got = want))
              [
                (0, 0);
                (0, 1);
                (0, o.k / a);
                (1, (o.k / a) + 3);
                (0, 2 * o.k / a);
                (2, 3 * o.k / a);
                (0, o.nfree * o.ell / a);
              ];
            c := !c + step
          done)
        [ 1; 2; 3; 4; 8; 16 ])
    shapes;
  (* the orbit sets are literal progressions: in a block covered whole by a stride-2 progression, 8 orbits *)
  let lp = { Surgery_windows.k = 1480; ell = 91; nfree = 16 } in
  (match Surgery_windows.windows lp ~c:1481 ~a:2 ~lo:0 ~hi:1000 with
  | [ w ] ->
      check "stride 2 over block 1 from label 1: orbits 1, 3, .., 15"
        (w.block = 1 && w.first_orbit = 1 && w.stride = 2 && w.count = 8)
  | ws -> check (Printf.sprintf "stride 2: one window, got %d" (List.length ws)) false);
  Printf.printf "surgery windows: %d progressions equal to the brute-force oracle; orbit sets literal\n"
    !cases;
  pass_test ();
  divmod_test ();
  conflict_test ();
  two_body_test "Z";
  two_body_test "X";
  fixup_test ();
  fixup_test ~trips:4 ~complete:true ();
  authored_graph_test ()
