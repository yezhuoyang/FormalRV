(* What the first lowering, `.qppm` to `.qec`, promises about its output: the bands of a measurement, the ports of
   prepared states, the widths of blocks, and the programs it refuses. *)
open Formalrv_compile
open Gexpr

let fail fmt = Printf.ksprintf failwith fmt
let eval env x = idx_eval (fun v -> List.assoc v env) x

let trivial : Code.block =
  {
    name = "Trivial";
    n = 1;
    k = 1;
    d = 1;
    stabs = [];
    log_x = [ Code.uniform Code.PX [ 0 ] ];
    log_z = [ Code.uniform Code.PZ [ 0 ] ];
    phases = [];
    tgates = [];
  }

let rec statements = function
  | Qec_ast.Skip | Qec_ast.Call _ -> []
  | Qec_ast.Stmt s -> [ s ]
  | Qec_ast.Seq (a, b) -> statements a @ statements b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> statements b

let check_descriptor name code source expected_parents =
  let ctx = Lowering_context.ctx_of_code code in
  let dst : Qppm_ast.csite = { cidx = Lit 0; creg = Qppm_ast.M } in
  let body, _ = Measurement_lowering.lower_measp ctx source dst in
  let sts = statements body in
  let merges =
    List.filter_map (function Qec_ast.MergeOp (target, Some m) -> Some (target, m) | _ -> None) sts
  in
  let target, m = match merges with [ x ] -> x | _ -> fail "%s: not exactly one typed merge" name in
  let plus = List.filter_map (function Qec_ast.PrepPlus b -> Some b | _ -> None) sts in
  if plus <> [ m.manc ] then fail "%s: surgery ancilla lacks explicit |+> preparation" name;
  let width (b : Qec_ast.band) = eval [] b.hi - eval [] b.lo in
  if width m.manc <> 1 then fail "%s: wrong surgery data ancilla width" name;
  if width m.mcheck_anc <> 2 * code.Code.d then fail "%s: wrong fresh check ancilla width" name;
  if width m.mout <> 2 * code.Code.d then fail "%s: wrong explicit check outcome width" name;
  let extraction = List.filter_map (function Qec_ast.Extract (_, Some e) -> Some e | _ -> None) sts in
  (match extraction with
  | [ e ] -> (
      if e.eparents <> Some target then fail "%s: extraction lost parent identities" name;
      let expected = expected_parents * Code.syndrome_width code in
      if width e.edst <> expected then fail "%s: parent checks counted factors, not distinct blocks" name;
      match e.eanc with
      | Some b when width b = expected -> ()
      | _ -> fail "%s: parent extraction lacks exact fresh ancilla band" name)
  | _ -> fail "%s: not exactly one parent extraction" name);
  if List.exists (function Qec_ast.MeasLogical _ -> true | _ -> false) sts then
    fail "%s: nondestructive measP lowered to destructive readout" name;
  let physical = List.filter_map (function Qec_ast.Alloc (Qec_ast.APhys, b) -> Some b | _ -> None) sts in
  List.iteri
    (fun i (b : Qec_ast.band) ->
      List.iteri
        (fun j (c : Qec_ast.band) ->
          if i < j && max (eval [] b.lo) (eval [] c.lo) < min (eval [] b.hi) (eval [] c.hi) then
            fail "%s: overlapping declared physical ancilla bands" name)
        physical)
    physical

let source_factor n kind : Qppm_ast.pfactor = { qubit = Lit n; kind; reg = Qppm_ast.Q; sel = None }

let check_alias_contract () =
  let ctx = Lowering_context.ctx_of_code trivial in
  let dst : Qppm_ast.csite = { cidx = Lit 0; creg = Qppm_ast.M } in
  let source =
    [
      { Qppm_ast.qubit = Var "a"; kind = Qppm_ast.X; reg = Qppm_ast.Q; sel = None };
      { Qppm_ast.qubit = Var "b"; kind = Qppm_ast.Z; reg = Qppm_ast.Q; sel = None };
    ]
  in
  let qec, _ = Measurement_lowering.lower_measp ctx source dst in
  let merges =
    List.filter_map (function Qec_ast.MergeOp (_, Some m) -> Some m | _ -> None) (statements qec)
  in
  (match merges with
  | [ m ] when not m.Qec_ast.mcommuting -> ()
  | _ -> fail "unresolved mixed-axis aliases lost their Hermiticity obligation");
  let source = List.map (fun (f : Qppm_ast.pfactor) -> { f with qubit = Lit 0 }) source in
  match Measurement_lowering.lower_measp ctx source dst with
  | _ -> fail "known mixed-axis alias accepted as a Hermitian measurement"
  | exception Lowering_context.Refuse1 _ -> ()

let check_invalid_codes () =
  let base = { trivial with d = 1 } in
  let source : Qppm_ast.qppm_file =
    {
      params = [];
      gadgets = [];
      prog_qubits = Some (Lit 0);
      prog_bits = Some (Lit 0);
      prog_body = Some Qppm_ast.Nop;
      code_decl = None;
      codes_decl = [];
      witness_decl = None;
    }
  in
  let target = (Rules1.compile base source).Rules1.file in
  let op kind support : Code.oper = Code.uniform kind support in
  let cases =
    [
      ("rank disagrees with k", { base with n = 2 });
      ("logical index out of range", { base with log_x = [ op Code.PX [ 1 ] ] });
      ("duplicate logical support", { base with log_x = [ op Code.PX [ 0; 0 ] ] });
      ("wrong logical representative kind", { base with log_x = [ op Code.PZ [ 0 ] ] });
      ("anticommuting checks", { base with n = 2; stabs = [ op Code.PX [ 0 ]; op Code.PZ [ 0 ] ] });
      ("commuting logical pair", { base with log_z = [ op Code.PX [ 0 ] ] });
    ]
  in
  List.iter
    (fun (name, code) ->
      if (Code.check_wf code).Code.wf_ok then fail "malformed code accepted: %s" name;
      (match Rules1.compile code source with
      | _ -> fail "the first lowering accepted %s" name
      | exception Lowering_context.Refuse1 _ -> ());
      match Sysc_admit.admit { target with codes = [ code ] } with
      | _ -> fail "the staged compiler accepted %s" name
      | exception Sysc_ir.Refused _ -> ())
    cases

let check_source_meas () =
  let r1 = Lowering_context.ctx_of_code Code.two_logical in
  let qec, _, _ = Statement_lowering.lower_in r1 [] [] 0 (Qppm_ast.Meas (Lit 1, Lit 7)) in
  let sts = statements qec in
  if List.exists (function Qec_ast.MeasLogical _ -> true | _ -> false) sts then
    fail "source Meas destroyed an LP2 block";
  match List.filter_map (function Qec_ast.MergeOp (target, Some _) -> Some target | _ -> None) sts with
  | [ [ f ] ] when eval [] f.logical = 1 && f.lkind = Qppm_ast.Z -> ()
  | _ -> fail "source Meas lost LP2 logical index one"

let check_prepared_call_exports () =
  let open Qppm_ast in
  let c0 : csite = { creg = C; cidx = Lit 0 } in
  let anc e : pfactor = { reg = Anc; kind = Z; qubit = e; sel = None } in
  let measure e = MeasP ([ source_factor 0 Z; anc e ], c0) in
  let leaf : gadget =
    { gname = "preparePort"; gparams = [ "slot" ]; gbody = PrepMagic (YPlus, Var "slot") }
  in
  let call name e = Call (name, [ e ], MapId) in
  let wrapper : gadget =
    { gname = "prepareWrapped"; gparams = [ "target" ]; gbody = call leaf.gname (Var "target") }
  in
  let source body : qppm_file =
    {
      params = [];
      gadgets = [ leaf; wrapper ];
      prog_qubits = Some (Lit 1);
      prog_bits = Some (Lit 1);
      prog_body = Some body;
      code_decl = None;
      codes_decl = [];
      witness_decl = None;
    }
  in
  let check label body expected =
    let result = Rules1.compile trivial (source body) in
    if result.Rules1.refusals <> [] then fail "%s: prepared-port gadget refused" label;
    let operands =
      statements result.file.Qec_ast.body
      |> List.concat_map (function Qec_ast.MergeOp (target, _) -> target | _ -> [])
    in
    let patches =
      List.filter_map
        (fun (f : Qec_ast.lfactor) -> if f.lfam = "LogicalAncilla" then Some (eval [] f.patch) else None)
        operands
    in
    if patches <> expected then fail "%s: caller did not address the prepared callee port" label
  in
  check "callee preparation" (seq_all [ call leaf.gname (Lit 7); measure (Lit 7) ]) [ 0 ];
  check "nested/nonzero preparation base"
    (seq_all [ PrepMagic (YPlus, Lit 8); call wrapper.gname (Lit 7); measure (Lit 7); measure (Lit 8) ])
    [ 1; 0 ];
  check "newest called preparation"
    (seq_all [ call leaf.gname (Lit 7); call leaf.gname (Lit 7); measure (Lit 7) ])
    [ 1 ];
  check "caller overwrites called preparation"
    (seq_all [ call leaf.gname (Lit 7); PrepMagic (YPlus, Lit 7); measure (Lit 7) ])
    [ 1 ];
  let refuse_case label file =
    match Rules1.compile trivial file with
    | result when result.Rules1.refusals <> [] -> ()
    | _ -> fail "%s accepted without a prepared-port binding" label
    | exception Lowering_context.Refuse1 _ -> ()
  in
  refuse_case "unprepared ancilla" (source (measure (Lit 7)));
  let loop_leaf = { leaf with gbody = ForRange ("i", Lit 0, Var "n", leaf.gbody) } in
  refuse_case "callee loop output"
    {
      (source (seq_all [ PrepMagic (YPlus, Lit 7); call leaf.gname (Lit 7); measure (Lit 7) ])) with
      gadgets = [ loop_leaf ];
      params = [ "n" ];
    };
  let guarded_leaf = { leaf with gbody = seq_all [ Meas (Lit 0, Lit 0); Cond (c0, leaf.gbody) ] } in
  refuse_case "callee guarded output"
    { (source (seq_all [ call leaf.gname (Lit 7); measure (Lit 7) ])) with gadgets = [ guarded_leaf ] };
  let consumer = { leaf with gbody = measure (Var "slot") } in
  refuse_case "caller preparation input to isolated callee"
    { (source (seq_all [ PrepMagic (YPlus, Lit 7); call leaf.gname (Lit 7) ])) with gadgets = [ consumer ] };
  refuse_case "unresolved newer preparation alias"
    {
      (source (seq_all [ PrepMagic (YPlus, Lit 7); call leaf.gname (Var "slot"); measure (Lit 7) ])) with
      params = [ "slot" ];
    };
  let capture : gadget = { gname = "capture"; gparams = []; gbody = Meas (Var "rv_database", Lit 0) } in
  refuse_case "free hidden call-base capture"
    {
      (source (Embed (Lit 2, Call (capture.gname, [], MapId)))) with
      gadgets = [ capture ];
      prog_qubits = Some (Lit 5);
    };
  refuse_case "hidden root parameter" { (source Nop) with params = [ "rv_recbase" ] };
  refuse_case "hidden loop binder" (source (ForRange ("rv_s", Lit 0, Lit 1, Nop)));
  refuse_case "hidden array name" (source (Meas (Arr ("rv_database", Lit 0), Lit 0)));
  let recursive : gadget =
    {
      gname = "recursivePrepare";
      gparams = [ "d" ];
      gbody =
        seq_all
          [
            PrepMagic (YPlus, Lit 7);
            Ite (PNonzero (Var "d"), Call ("recursivePrepare", [ Sub (Var "d", Lit 1) ], MapId), Nop);
            measure (Lit 7);
          ];
    }
  in
  refuse_case "recursive callee overwrites ancestor source port"
    { (source (Call (recursive.gname, [ Lit 2 ], MapId))) with gadgets = [ recursive ] }

let check_block_widths () =
  let check width env expected =
    let source : Qppm_ast.qppm_file =
      {
        params = [ "n" ];
        gadgets = [];
        prog_qubits = Some width;
        prog_bits = Some (Lit 0);
        prog_body = Some Qppm_ast.Nop;
        code_decl = None;
        codes_decl = [];
        witness_decl = None;
      }
    in
    let qec = (Rules1.compile Code.two_logical source).Rules1.file in
    (match qec.Qec_ast.prog_q with
    | Some width when eval env width = expected -> ()
    | _ -> fail "LP2 physical block width is not ceil(logical width / 2)");
    match qec.Qec_ast.prog_formals with
    | Qec_ast.FFam (_, width, _) :: _ when eval env width = expected -> ()
    | _ -> fail "LP2 declared family width disagrees with physical block count"
  in
  List.iter (fun n -> check (Lit n) [] ((n + 1) / 2)) [ 1; 2; 3 ];
  List.iter (fun n -> check (Var "n") [ ("n", n) ] ((n + 1) / 2)) [ 1; 2; 3 ]

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_source_register label cell file =
  match Rules1.compile trivial file with
  | result ->
      if not (List.mem cell (Qec_ast.file_source_reads result.file)) then
        fail "%s is not read from the source record register" label
  | exception Lowering_context.Refuse1 reason -> fail "%s was refused: %s" label reason

let check_conditional_record_refusal () =
  let c0 : Qppm_ast.csite = { creg = Qppm_ast.C; cidx = Lit 0 } in
  let m0 : Qppm_ast.csite = { creg = Qppm_ast.M; cidx = Lit 0 } in
  let source : Qppm_ast.qppm_file =
    {
      params = [];
      gadgets = [];
      prog_qubits = Some (Lit 2);
      prog_bits = Some (Lit 1);
      code_decl = None;
      codes_decl = [];
      witness_decl = None;
      prog_body =
        Some
          (Qppm_ast.seq_all
             [
               Qppm_ast.Meas (Lit 0, Lit 0);
               Qppm_ast.Cond (c0, Qppm_ast.MeasP ([ source_factor 1 Qppm_ast.Z ], m0));
               Qppm_ast.Cond (m0, Qppm_ast.FrameP [ source_factor 1 Qppm_ast.X ]);
             ]);
    }
  in
  reads_source_register "a conditionally unwritten measurement result" (Qppm_ast.M, Lit 0) source;
  let source =
    {
      source with
      prog_body =
        Some
          (Qppm_ast.seq_all
             [
               Qppm_ast.Meas (Lit 0, Lit 0);
               Qppm_ast.Cond (c0, Qppm_ast.PrepMagic (Qppm_ast.YPlus, Lit 7));
               Qppm_ast.MeasP
                 ( [
                     source_factor 1 Qppm_ast.Z;
                     { Qppm_ast.qubit = Lit 7; kind = Qppm_ast.Z; reg = Qppm_ast.Anc; sel = None };
                   ],
                   m0 );
             ]);
    }
  in
  match Rules1.compile trivial source with
  | _ -> fail "conditionally unprepared encoded ancilla escaped its guard"
  | exception Lowering_context.Refuse1 _ -> ()

let check_ccz_ports () =
  let r1 = Lowering_context.ctx_of_code Code.steane in
  let _, _, _ = Statement_lowering.lower_in r1 [] [] 0 (Qppm_ast.PrepMagic (Qppm_ast.CczState, Lit 7)) in
  let ports =
    List.init 3 (fun j ->
        Operand_lowering.of_factor r1
          { Qppm_ast.qubit = Lit (7 + j); kind = Qppm_ast.Z; reg = Qppm_ast.Anc; sel = None })
  in
  if List.map (fun (f : Qec_ast.lfactor) -> eval [] f.patch) ports <> [ 0; 1; 2 ] then
    fail "CCZ source ports do not bind three distinct encoded blocks"

let check_escaping_loop_record_refusals () =
  let c0 : Qppm_ast.csite = { creg = Qppm_ast.C; cidx = Lit 0 } in
  let outside = Qppm_ast.Cond (c0, Qppm_ast.FrameP [ source_factor 0 Qppm_ast.X ]) in
  let cases =
    [
      ( "possibly empty constant-slot overwrite",
        Qppm_ast.seq_all
          [
            Qppm_ast.Meas (Lit 0, Lit 0);
            Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Meas (Lit 1, Lit 0));
            outside;
          ] );
      ( "descending affine-slot overwrite",
        Qppm_ast.seq_all
          [
            Qppm_ast.Meas (Lit 1, Lit 0);
            Qppm_ast.ForRangeDown ("i", Lit 2, Qppm_ast.Meas (Var "i", Var "i"));
            outside;
          ] );
    ]
  in
  List.iter
    (fun (name, body) ->
      let source : Qppm_ast.qppm_file =
        {
          params = [ "n" ];
          gadgets = [];
          prog_qubits = Some (Lit 2);
          prog_bits = Some (Lit 2);
          prog_body = Some body;
          code_decl = None;
          codes_decl = [];
          witness_decl = None;
        }
      in
      reads_source_register name (Qppm_ast.C, Lit 0) source)
    cases;
  let symbolic : Qppm_ast.qppm_file =
    {
      params = [ "n" ];
      gadgets = [];
      prog_qubits = Some (Lit 2);
      prog_bits = Some (Add (Var "n", Lit 1));
      code_decl = None;
      codes_decl = [];
      witness_decl = None;
      prog_body =
        Some
          (Qppm_ast.seq_all
             [
               Qppm_ast.Meas (Lit 0, Lit 0);
               Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Meas (Lit 1, Var "i"));
               outside;
             ]);
    }
  in
  reads_source_register "a possibly empty affine loop's old value" (Qppm_ast.C, Lit 0) symbolic;
  let port : Qppm_ast.pfactor = { qubit = Lit 0; kind = Qppm_ast.Z; reg = Qppm_ast.Anc; sel = None } in
  let dst : Qppm_ast.csite = { creg = Qppm_ast.M; cidx = Lit 0 } in
  let source =
    {
      symbolic with
      params = [];
      prog_bits = Some (Lit 0);
      prog_body =
        Some
          (Qppm_ast.seq_all
             [
               Qppm_ast.PrepMagic (Qppm_ast.YPlus, Lit 0);
               Qppm_ast.ForRange ("i", Lit 0, Lit 2, Qppm_ast.PrepMagic (Qppm_ast.TState, Lit 0));
               Qppm_ast.MeasP ([ source_factor 0 Qppm_ast.Z; port ], dst);
             ]);
    }
  in
  match Rules1.compile trivial source with
  | _ -> fail "loop-reprepared encoded ancilla selected its stale pre-loop port"
  | exception Lowering_context.Refuse1 _ -> ()

let check_escaping_ite_refusals () =
  let c0 : Qppm_ast.csite = { creg = Qppm_ast.C; cidx = Lit 0 } in
  let source : Qppm_ast.qppm_file =
    {
      params = [ "n" ];
      gadgets = [];
      prog_qubits = Some (Lit 2);
      prog_bits = Some (Lit 1);
      code_decl = None;
      codes_decl = [];
      witness_decl = None;
      prog_body =
        Some
          (Qppm_ast.seq_all
             [
               Qppm_ast.Meas (Lit 0, Lit 0);
               Qppm_ast.Ite (PIsZero (Var "n"), Qppm_ast.Meas (Lit 0, Lit 0), Qppm_ast.Meas (Lit 1, Lit 0));
               Qppm_ast.Cond (c0, Qppm_ast.FrameP [ source_factor 0 Qppm_ast.X ]);
             ]);
    }
  in
  reads_source_register "a parameter-branch outcome" (Qppm_ast.C, Lit 0) source;
  let port : Qppm_ast.pfactor = { qubit = Lit 0; kind = Qppm_ast.Z; reg = Qppm_ast.Anc; sel = None } in
  let dst : Qppm_ast.csite = { creg = Qppm_ast.M; cidx = Lit 0 } in
  let source =
    {
      source with
      prog_body =
        Some
          (Qppm_ast.seq_all
             [
               Qppm_ast.PrepMagic (Qppm_ast.YPlus, Lit 0);
               Qppm_ast.Ite
                 ( PIsZero (Var "n"),
                   Qppm_ast.PrepMagic (Qppm_ast.YPlus, Lit 0),
                   Qppm_ast.PrepMagic (Qppm_ast.TState, Lit 0) );
               Qppm_ast.MeasP ([ source_factor 0 Qppm_ast.Z; port ], dst);
             ]);
    }
  in
  match Rules1.compile trivial source with
  | _ -> fail "parameter-branch preparation escaped and selected an inactive source port"
  | exception Lowering_context.Refuse1 _ -> ()

let check_rotation_alias_contract () =
  let contains needle text =
    let rec scan i =
      i + String.length needle <= String.length text
      && (String.sub text i (String.length needle) = needle || scan (i + 1))
    in
    scan 0
  in
  let source axis =
    {
      Qppm_ast.empty_file with
      params = [ "a"; "b" ];
      prog_qubits = Some (Lit 2);
      prog_bits = Some (Lit 0);
      prog_body =
        Some
          (Qppm_ast.PpmRot
             {
               pneg = false;
               paxis = axis;
               pexp = Lit 4;
               pmagic = Lit 7;
               anc_lo = Lit 0;
               anc_hi = Lit 0;
               c_lo = Lit 0;
               c_hi = Lit 0;
             });
    }
  in
  let check axis expected =
    let qec = (Rules1.compile trivial (source axis)).Rules1.file in
    (match statements qec.Qec_ast.body with
    | [ Qec_ast.PpmRot r ] when r.rcommuting = expected -> ()
    | _ -> fail "rotation factorwise-commutation metadata was lost");
    let text = Qec_print.render qec in
    if
      (not (contains "requires=commuting_factors(P)" text))
      || not (contains (if expected then "commuting=proved" else "commuting=required") text)
    then fail "rotation text omitted its explicit commuting-factor contract";
    if not (contains ("rcommuting := " ^ string_of_bool expected) (Lean_export.serialize_target qec)) then
      fail "Lean export omitted rotation commutation metadata"
  in
  check [ source_factor 0 Qppm_ast.X; source_factor 1 Qppm_ast.Z ] true;
  check [ source_factor 0 Qppm_ast.Y; source_factor 0 Qppm_ast.Y ] true;
  check
    [
      { (source_factor 0 Qppm_ast.X) with qubit = Var "a" };
      { (source_factor 1 Qppm_ast.Z) with qubit = Var "b" };
    ]
    false;
  (match Rules1.compile trivial (source [ source_factor 0 Qppm_ast.X; source_factor 0 Qppm_ast.Z ]) with
  | _ -> fail "anti-Hermitian aliased rotation was accepted"
  | exception Lowering_context.Refuse1 _ -> ());
  match Rules1.compile trivial (source []) with
  | _ -> fail "empty rotation axis was accepted by the public compiler API"
  | exception Lowering_context.Refuse1 _ -> ()

let () =
  check_descriptor "singleton" Code.steane [ source_factor 0 Qppm_ast.Y ] 1;
  check_descriptor "one block" Code.two_logical [ source_factor 0 Qppm_ast.X; source_factor 1 Qppm_ast.Z ] 1;
  check_descriptor "two blocks" Code.two_logical [ source_factor 0 Qppm_ast.X; source_factor 2 Qppm_ast.Z ] 2;
  check_alias_contract ();
  check_rotation_alias_contract ();
  check_invalid_codes ();
  check_source_meas ();
  check_block_widths ();
  check_prepared_call_exports ();
  check_ccz_ports ();
  check_conditional_record_refusal ();
  check_escaping_loop_record_refusals ();
  check_escaping_ite_refusals ();
  print_endline "contracts of the first lowering: PASS"
