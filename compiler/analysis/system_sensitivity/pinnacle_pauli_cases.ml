open Formalrv_compile
module C = Pinnacle_code

let require label ok = if not ok then failwith label

let rejects label f =
  require label
    (try
       f ();
       false
     with Invalid_argument _ -> true)

let () =
  let distances =
    if Array.exists (fun arg -> arg = "--jones-only" || arg = "--two-slot-providers") Sys.argv then []
    else if Array.exists (( = ) "--full") Sys.argv then [ 10; 16; 24 ]
    else [ 10 ]
  in
  List.iter
    (fun distance ->
      let c = Pinnacle.code distance in
      let h = c.k / 2 in
      let logicals =
        [
          Code.uniform Code.PX [ 0 ];
          Code.uniform Code.PY [ 0 ];
          { Code.negative = true; sites = [ (0, Code.PY); (h, Code.PY) ] };
          { Code.negative = false; sites = [ (0, Code.PX); (1, Code.PZ); (h, Code.PY) ] };
          Code.uniform Code.PY (List.init c.k Fun.id);
        ]
      in
      List.iteri
        (fun i logical ->
          let t = Pinnacle_pauli.make c logical in
          Pinnacle_pauli.check t;
          let components = List.length t.components in
          require "paper same-block gadget and bridge footprint"
            (t.gadget.physical_qubits = (2 * c.n) + (components * c.gadget) + ((components - 1) * c.bridge));
          require "at most four cyclic gadgets" (components <= 4);
          let bad = { t with logical = { logical with negative = not logical.negative } } in
          rejects "wrong logical parity sign rejected" (fun () -> Pinnacle_pauli.check bad);
          let bad = { t with gadget = { t.gadget with gauge_checks = List.tl t.gadget.gauge_checks } } in
          rejects "missing cycle check rejected" (fun () -> Pinnacle_pauli.check bad);
          let changed_code = { t.gadget.code with log_x = List.rev t.gadget.code.log_x } in
          rejects "logical packing corruption rejected" (fun () ->
              Pinnacle_pauli.check { t with gadget = { t.gadget with code = changed_code } });
          if i = 2 then begin
            let unit_, checked =
              Pinnacle_placement.measurement ~name:("GB" ^ string_of_int c.n ^ "MixedPauli") ~rounds:2 t
            in
            require "C2 checked every physical row"
              (checked
              = List.length t.gadget.parent_checks + List.length t.gadget.vertex_checks
                + List.length t.gadget.gauge_checks);
            require "full emitted physical protocol" (List.length (Sysc_ir.ops_of unit_.ubody) > 0);
            let changed = Array.copy t.contraction in
            changed.(0) <- (changed.(0) + 1) mod Array.length t.gadget.vertices;
            rejects "wrong contraction rejected" (fun () ->
                Pinnacle_pauli.check { t with contraction = changed })
          end;
          Printf.printf
            "GB%d arbitrary Pauli %d: %d seed gadgets, %d merged vertices, %d edges, %d physical qubits; \
             signed parity, codespace and spectator recovery passed\n\
             %!"
            c.n i components (Array.length t.gadget.vertices) (List.length t.gadget.edges)
            t.gadget.physical_qubits)
        logicals;
      let packed =
        Pinnacle_pauli.make_packed ~blocks:2 c
          { Code.negative = false; sites = [ (0, Code.PY); (c.k, Code.PY) ] }
      in
      Pinnacle_pauli.check packed;
      require "adjacent packed blocks retain all logical spectators" (packed.gadget.code.k = 2 * c.k);
      require "cross-block footprint uses one chain bridge per adjacent gadget"
        (packed.gadget.physical_qubits = (4 * c.n) + (4 * c.gadget) + (3 * c.bridge));
      let width = if distance = 24 then 26 else distance in
      let bounds = Pinnacle_pauli.chain_cut_bounds ~width ~components:4 in
      require "full expansion one is not incorrectly claimed for a four-component chain"
        (bounds.(2 * width) = width);
      require "the distance-thresholded bound covers the middle chain cut" (bounds.(2 * width) >= distance);
      let parsed =
        Qppm_parse.parse_file
          (Printf.sprintf "program[q: 1000, c: 100]:\n  measure Y data[7] Y data[%d] -> c[29]\n" (7 + h))
      in
      let source = Option.get parsed.prog_body in
      let t, unit_, _ =
        Pinnacle_symbolic.lower_measp ~name:"MappedMixedPauli" ~rounds:2 ~logical_base:7 ~physical_base:103
          ~blocks:1 c source
      in
      let physical = Sysc_ir.ops_of unit_.ubody |> List.concat_map Sysc_ir.op_qubits in
      let canonical = C.seed_measurement ~name:"CanonicalMixedPauli" ~rounds:2 t.gadget in
      let expected =
        Sysc_ir.ops_of canonical.ubody |> List.concat_map Sysc_ir.op_qubits
        |> List.map (function Sysc_ir.QD (Gexpr.Lit q) -> Sysc_ir.QD (Gexpr.Lit (q + 103)) | q -> q)
      in
      require "physical relocation preserves every operation's exact operands" (physical = expected);
      require "all parent operands are relocated inside their explicit physical block"
        (List.for_all
           (function Sysc_ir.QD (Gexpr.Lit q) -> q >= 103 && q < 103 + t.gadget.code.n | _ -> true)
           physical);
      require "existing source record identity survives lowering"
        (List.exists
           (function
             | Sysc_ir.Parity (_, _, _, _, Sysc_ir.BS (Qppm_ast.C, Gexpr.Lit 29), _) -> true | _ -> false)
           (Sysc_ir.ops_of unit_.ubody));
      let open Qppm_ast in
      let destination = { creg = M; cidx = Gexpr.Add (Gexpr.Var "record_base", Gexpr.Var "vertex") } in
      let mixed =
        MeasP
          ( [
              { qubit = Gexpr.Lit 7; kind = Y; reg = Q; sel = None };
              { qubit = Gexpr.Lit 7; kind = Y; reg = Anc; sel = None };
            ],
            destination )
      in
      let placement =
        [
          { Pinnacle_placement.register = Q; index = 7; logical = 0 };
          { Pinnacle_placement.register = Anc; index = 7; logical = h };
        ]
      in
      let placed, physical, _ =
        Pinnacle_placement.lower_measp_placed ~name:"ExplicitEnginePlacement" ~rounds:2 ~physical_base:103
          ~blocks:1 ~placement c mixed
      in
      require "Q and Anc with equal indices remain distinct source cells"
        (placed.logical = { Code.negative = false; sites = [ (0, Code.PY); (h, Code.PY) ] });
      require "symbolic result expression and M register preserved exactly"
        (List.exists
           (function Sysc_ir.Parity (_, _, _, _, Sysc_ir.BS (M, e), _) -> e = destination.cidx | _ -> false)
           (Sysc_ir.ops_of physical.ubody));
      require "symbolic result variables are explicit unit formals"
        (physical.uformals = [ "record_base"; "vertex" ]);
      let bound =
        Unit_rewrites.subst_prog [ ("record_base", Gexpr.Lit 11); ("vertex", Gexpr.Lit 7) ] physical.ubody
      in
      require "helper argument named vertex does not capture the parity-family binder"
        (List.exists
           (function
             | Sysc_ir.Parity ("vertex", _, _, [ Sysc_ir.BI (_, e, _) ], Sysc_ir.BS (M, Gexpr.Lit 18), _) ->
                 List.mem "vertex" (Sysc_ir.expr_vars e)
             | _ -> false)
           (Sysc_ir.ops_of bound));
      require "explicit placement preserves physical rows"
        (List.concat_map Sysc_ir.op_qubits (Sysc_ir.ops_of physical.ubody)
        = List.concat_map Sysc_ir.op_qubits (Sysc_ir.ops_of unit_.ubody));
      let lower placement ast =
        ignore
          (Pinnacle_placement.lower_measp_placed ~name:"RejectedPlacement" ~rounds:2 ~physical_base:103
             ~blocks:1 ~placement c ast)
      in
      rejects "missing engine placement fails closed" (fun () -> lower [ List.hd placement ] mixed);
      rejects "two source registers cannot alias one physical logical slot" (fun () ->
          lower
            [
              { Pinnacle_placement.register = Q; index = 7; logical = 0 };
              { Pinnacle_placement.register = Anc; index = 7; logical = 0 };
            ]
            mixed);
      rejects "duplicate placement source keys fail closed" (fun () ->
          lower (List.hd placement :: placement) mixed);
      rejects "placement outside the declared block fails closed" (fun () ->
          lower
            [
              { Pinnacle_placement.register = Q; index = 7; logical = 0 };
              { Pinnacle_placement.register = Anc; index = 7; logical = c.k };
            ]
            mixed);
      rejects "record-selected factors are not silently measured unconditionally" (fun () ->
          lower placement
            (MeasP ([ { qubit = Gexpr.Lit 7; kind = Y; reg = Q; sel = Some destination } ], destination)));
      rejects "symbolic quantum operands still need a concrete allocation" (fun () ->
          lower placement (MeasP ([ { qubit = Gexpr.Var "q"; kind = Y; reg = Q; sel = None } ], destination)));
      require "record-band expressions cannot leak into physical destination indices"
        (try
           lower placement
             (MeasP
                ( [ { qubit = Gexpr.Lit 7; kind = Y; reg = Q; sel = None } ],
                  { destination with cidx = Gexpr.RecBand (Gexpr.Lit 0, Gexpr.Lit 1, Gexpr.Lit 1) } ));
           false
         with Gexpr.Refused _ -> true);
      let y, prepared, _ =
        Pinnacle_placement.lower_yplus_placed ~name:"ResidentYPlus" ~rounds:2 ~physical_base:103 ~blocks:1
          ~placement c
          (PrepMagic (YPlus, Gexpr.Lit 7))
      in
      let expected_correction = List.nth y.gadget.code.log_x h in
      require "in-block Y preparation ends with a private-outcome logical correction"
        (match List.rev (Sysc_ir.ops_of prepared.ubody) with
        | Sysc_ir.Frame ([ Sysc_ir.BI ("pinnacle_result", Gexpr.Lit 0, Gexpr.Lit 1) ], sites) :: _ ->
            sites = Pinnacle_placement.physical_sites ~physical_base:103 expected_correction
        | _ -> false);
      rejects "Y preparation cannot use a commuting correction" (fun () ->
          Pinnacle_placement.check_yplus_correction y.gadget.code ~logical:h (Code.uniform Code.PY []));
      let bad_spectator =
        Pinnacle_pauli.oper_of_pauli y.gadget.code.n
          (Pinnacle_pauli.logical_target y.gadget.code
             { Code.negative = false; sites = [ (h, Code.PX); (0, Code.PZ) ] })
      in
      rejects "Y correction must not change another encoded logical qubit" (fun () ->
          Pinnacle_placement.check_yplus_correction y.gadget.code ~logical:h bad_spectator);
      let crop = [ { Pinnacle_placement.register = Q; index = 4; logical = c.k + 2 } ] in
      let _, cropped, _ =
        Pinnacle_placement.lower_measp_placed ~name:"CroppedMiddleBlock" ~rounds:2 ~physical_base:103
          ~blocks:3 ~placement:crop c
          (MeasP ([ { qubit = Gexpr.Lit 4; kind = Z; reg = Q; sel = None } ], { creg = C; cidx = Gexpr.Lit 0 }))
      in
      require "single active middle block leaves outer allocated blocks untouched"
        (List.for_all
           (function Sysc_ir.QD (Gexpr.Lit q) -> q >= 103 + c.n && q < 103 + (2 * c.n) | _ -> true)
           (List.concat_map Sysc_ir.op_qubits (Sysc_ir.ops_of cropped.ubody)));
      rejects "active-span cropping cannot bridge an inactive interior block" (fun () ->
          ignore
            (Pinnacle_placement.lower_measp_placed ~name:"GapMustRemainExplicit" ~rounds:2 ~physical_base:103
               ~blocks:3
               ~placement:
                 [
                   { Pinnacle_placement.register = Q; index = 4; logical = 0 };
                   { Pinnacle_placement.register = Anc; index = 7; logical = 2 * c.k };
                 ]
               c
               (MeasP
                  ( [
                      { qubit = Gexpr.Lit 4; kind = Z; reg = Q; sel = None };
                      { qubit = Gexpr.Lit 7; kind = Z; reg = Anc; sel = None };
                    ],
                    { creg = C; cidx = Gexpr.Lit 0 } ))));
      Printf.printf
        "GB%d packed adjacent blocks and parsed MeasP -> physical placement/record adapter passed\n%!" c.n)
    distances

let () =
  match Array.to_list Sys.argv |> List.find_index (( = ) "--two-slot-providers") with
  | None -> ()
  | Some at ->
      if at + 1 >= Array.length Sys.argv then
        invalid_arg "--two-slot-providers needs the actual Pinnacle QPPM source";
      let source = Artifact_io.read_file Sys.argv.(at + 1) in
      let file = Qppm_parse.parse_file source in
      let cascade =
        match Qppm_ast.find_gadget file "cxCascade" with
        | Some g -> g
        | None -> failwith "actual source has no cxCascade"
      in
      let frontier =
        Pinnacle_symbolic.measurement_frontier { file with gadgets = [ cascade ]; prog_body = None }
      in
      let products =
        List.filter_map
          (fun (site : Pinnacle_symbolic.measurement_site) ->
            match site.factors with
            | [ a; b ] when a.reg = Qppm_ast.Q && b.reg = Qppm_ast.Anc && a.sel = None && b.sel = None ->
                Some (site, a.kind, b.kind)
            | _ -> None)
          frontier.measurements
      in
      require "actual cxCascade has exactly the positive ZZ and XZ two-factor product shapes"
        (List.map (fun (_, a, b) -> (a, b)) products = [ (Qppm_ast.Z, Qppm_ast.Z); (Qppm_ast.X, Qppm_ast.Z) ]);
      let family = Pinnacle.code 16 in
      let code = Pinnacle_pauli.packed_code ~blocks:1 family in
      let refused label f =
        require label
          (try
             f ();
             false
           with Surgery_parts.Invalid _ -> true)
      in
      List.iteri
        (fun index ((site : Pinnacle_symbolic.measurement_site), la, ra) ->
          (* These labels exercise two declared seed rows, including the opposite
         logical sector. They are not a placement of the source's symbolic
         operands or an assertion about physical family adjacency. *)
          let li = if index = 0 then 0 else code.k / 2 and ri = code.k - 1 in
          let name =
            Printf.sprintf "PinnacleGB254Pair%s%s" (Qppm_ast.pkind_pretty la) (Qppm_ast.pkind_pretty ra)
          in
          let window, g =
            Pinnacle_seeds.declared_seed_pair_provider ~name family ~left:(la, li) ~right:(ra, ri)
          in
          let open Qec_ast in
          let parts = window.Surgery_system_generator.parts and system = window.bsystem in
          require "two-slot provider retains two original-code parts"
            (List.length parts = 2 && List.for_all (fun p -> p.pcode = code.name) parts);
          require "GB254 matching retains all part edges and global cycles"
            (system.sbridges = 16
            && List.length g.edges = 72
            && List.length g.gauge_checks = 41
            && List.length g.parent_checks = 508
            && List.length g.vertex_checks = 32);
          require "two slots measure their joint positive product"
            (List.filter_map (function SrProduct (j, refs) -> Some (j, refs) | _ -> None) system.srows
            = [ (0, [ (0, 0); (1, 0) ]) ]);
          require "serialized bridge incidence is the existing perfect matching"
            (List.filter_map (function SrBridge (b, sites) -> Some (b, sites) | _ -> None) system.srows
            = List.init 16 (fun v -> (v, [ (0, v); (1, v) ])));
          let declarations = List.map (fun p -> SPart p) parts @ [ SSystem system ] in
          let catalog = C.checked_catalog ~surgery:declarations [ code ] in
          let codes, reread = Qec_text_input.parse_catalog catalog in
          require "two-slot catalog roundtrip retains original code, slots, products and masks"
            (codes = [ code ] && reread = declarations);
          let views = List.map (fun p -> (p.pname, Surgery_parts.check_part codes p)) parts in
          ignore (Surgery_system.check_system views system);
          refused "without bridges the joint provider incorrectly measures both halves" (fun () ->
              ignore
                (Surgery_system.check_system views
                   {
                     system with
                     sbridges = 0;
                     srows = List.filter (function SrBridge _ | SrBy _ -> false | _ -> true) system.srows;
                   }));
          refused "duplicate bridge endpoint is rejected" (fun () ->
              ignore
                (Surgery_system.check_system views
                   {
                     system with
                     srows =
                       List.map
                         (function SrBridge (0, sites) -> SrBridge (0, List.hd sites :: sites) | row -> row)
                         system.srows;
                   }));
          let frame_row =
            List.find
              (function
                | SrBy (_, bits) -> List.exists (function SbBridge _ -> true | _ -> false) bits | _ -> false)
              system.srows
          in
          let damaged =
            match frame_row with
            | SrBy (ops, bits) ->
                let removed = ref false in
                SrBy
                  ( ops,
                    List.filter
                      (fun bit ->
                        match bit with
                        | SbBridge _ when not !removed ->
                            removed := true;
                            false
                        | _ -> true)
                      bits )
            | _ -> assert false
          in
          refused "corrupted cross-slot bridge readout mask is rejected" (fun () ->
              ignore
                (Surgery_system.check_system views
                   {
                     system with
                     srows = List.map (fun row -> if row = frame_row then damaged else row) system.srows;
                   }));
          refused "cross-slot logical frame coverage is required" (fun () ->
              ignore
                (Surgery_system.check_system views
                   { system with srows = List.filter (function SrBy _ -> false | _ -> true) system.srows }));
          refused "catalog construction does not enable the unsupported two-slot cycle protocol" (fun () ->
              ignore
                (Surgery_parts.select_graph_protocol ~codes ~parts ~system
                   ~check_rows:
                     (List.length g.parent_checks + List.length g.vertex_checks + List.length g.gauge_checks)
                   ()));
          Printf.printf
            "GB254 source cxCascade product %s%s, outcome %s[%s]: two declared slots, 16 matching bridges, \
             41 global cycles; catalog algebra/readback and corruption controls passed. No source placement \
             or two-slot System admission.\n\
             %!"
            (Qppm_ast.pkind_pretty la) (Qppm_ast.pkind_pretty ra)
            (Qppm_ast.creg_pretty site.destination.creg)
            (Prog.pretty site.destination.cidx))
        products;
      Printf.printf
        "Actual source joined MD5 %s; source operands/loops were inspected, not grounded or compiled by this \
         catalog test.\n\
         %!"
        (Digest.to_hex (Digest.string source))

let () =
  let open Qppm_ast in
  let open Gexpr in
  let destination = { creg = C; cidx = Add (Var "cb", Var "i") } in
  let factor = { qubit = Var "i"; kind = Z; reg = Anc; sel = Some { creg = M; cidx = Var "m" } } in
  let measure = MeasP ([ factor ], destination) in
  let file =
    {
      empty_file with
      gadgets =
        [
          {
            gname = "reachable";
            gparams = [ "cb" ];
            gbody =
              ForRange
                ( "i",
                  Lit 0,
                  Lit 8,
                  CondNot (destination, App (measure, Call ("leaf", [ Var "i" ], MapShift (Lit 9)))) );
          };
          { gname = "leaf"; gparams = [ "i" ]; gbody = Ite (PIsZero (Var "i"), measure, Nop) };
          { gname = "unused"; gparams = []; gbody = measure };
        ];
      prog_body = Some (Call ("reachable", [ Lit 23 ], MapId));
    }
  in
  let frontier = Pinnacle_symbolic.measurement_frontier file in
  require "inventory covers every declaration, not one representative call"
    (List.length frontier.measurements = 3 && List.length frontier.calls = 2);
  require "inventory matches existing independent AST census"
    (List.length frontier.measurements = (census_file file).c_measp);
  require "static reachability is distinguished from all declaration coverage"
    (frontier.reachable_units = [ "leaf"; "program"; "reachable" ] && frontier.missing_callees = []);
  let first = List.hd frontier.measurements in
  require "loop and negated source-record context retained" (List.length first.context = 2);
  require "selected quantum operand and exact result destination retained"
    (first.factors = [ factor ] && first.destination = destination);
  require "all independent missing adapter requirements retained"
    (first.requirements
    = [ "symbolic-logical-operands"; "record-selected-factors"; "ancilla-engine-placement-not-supplied" ]);
  require "call map and actual arguments retained"
    (List.exists
       (fun (c : Pinnacle_symbolic.call_site) ->
         c.callee = "leaf" && c.arguments = [ Var "i" ] && c.map = MapShift (Lit 9))
       frontier.calls);
  let missing =
    Pinnacle_symbolic.measurement_frontier { file with prog_body = Some (Call ("absent", [], MapId)) }
  in
  require "missing reachable callee is explicit" (missing.missing_callees = [ "absent" ]);
  rejects "duplicate source definitions cannot produce a misleading inventory" (fun () ->
      ignore
        (Pinnacle_symbolic.measurement_frontier { file with gadgets = List.hd file.gadgets :: file.gadgets }));
  Printf.printf
    "Whole-stage measurement frontier: source controls, call graph, selectors, record registers and missing \
     dependencies passed\n\
     %!"

let () =
  let option name =
    let rec find = function a :: b :: _ when a = name -> Some b | _ :: rest -> find rest | [] -> None in
    find (Array.to_list Sys.argv)
  in
  match option "--source" with
  | None -> ()
  | Some path ->
      let text = Artifact_io.read_file path in
      let file = Qppm_parse.parse_file text in
      let g = Option.get (Qppm_ast.find_gadget file Jones_toffoli.helper_name) in
      let contract = Pinnacle_jones.jones_preloaded_contract g in
      require "actual Jones helper preparation and record counts"
        (contract.y_preparations = 32
        && contract.t_inputs = [ 4; 10; 16; 22 ]
        && contract.source_measurements = 72 && contract.private_record_width = 72);
      let census = Qppm_ast.census Qppm_ast.census_zero g.gbody in
      require "Jones source admission covers every preparation, guard and frame"
        (census.c_prep = 36
        && census.c_measp = contract.source_measurements
        && census.c_cond = contract.source_guards
        && census.c_framep = contract.source_frames);
      let open Qppm_ast in
      let m i = { creg = M; cidx = Gexpr.Lit i } in
      require "preloaded T specifically refuses a conditionally executed source reset"
        (try
           ignore
             (Pinnacle_jones.jones_preloaded_contract
                {
                  g with
                  gbody =
                    App
                      ( MeasP ([ { qubit = Gexpr.Var "jA"; kind = Z; reg = Q; sel = None } ], m 72),
                        Cond (m 72, g.gbody) );
                });
           false
         with Invalid_argument reason ->
           reason = "Pinnacle preloaded T requires an unconditional first-use preparation");
      rejects "preloaded T does not erase prior source use" (fun () ->
          ignore
            (Pinnacle_jones.jones_preloaded_contract
               { g with gbody = App (PrepMagic (YPlus, Gexpr.Lit 4), g.gbody) }));
      rejects "private source records cannot be captured from the caller" (fun () ->
          ignore
            (Pinnacle_jones.jones_preloaded_contract
               { g with gbody = Cond ({ creg = C; cidx = Gexpr.Lit 0 }, g.gbody) }));
      Printf.printf
        "Actual Jones source contract: preparation dominance, unique private records and \
         conditional/prior-use T refusal controls passed\n\
         %!";
      if not (List.mem "--jones-contract-only" (Array.to_list Sys.argv)) then begin
        let distance = match option "--jones-distance" with None -> 16 | Some s -> int_of_string s in
        let c = Pinnacle.code distance in
        require "Jones integration fixture uses an actual Pinnacle processing family"
          (distance = 16 || distance = 24);
        let data = [ 20; 30; 40 ] in
        let core = List.init 4 (fun i -> c.k + i) in
        let available = List.init (3 * c.k) Fun.id |> List.filter (fun q -> not (List.mem q core)) in
        let placement =
          List.mapi (fun i index -> { Pinnacle_placement.register = Q; index; logical = c.k + i }) data
          @ [ { Pinnacle_placement.register = Anc; index = 0; logical = c.k + 3 } ]
          @ List.init 35 (fun i ->
                { Pinnacle_placement.register = Anc; index = i + 1; logical = List.nth available i })
        in
        let call =
          Call (Jones_toffoli.helper_name, List.map (fun i -> Gexpr.Lit (i - 9)) data, MapShift (Gexpr.Lit 9))
        in
        let lower preloaded_t =
          Pinnacle_jones.lower_jones_call ~name:"ParsedJonesPhysical" ~rounds:(c.distance + 2)
            ~physical_base:103 ~blocks:3 ~placement ~preloaded_t c file call
        in
        rejects "every original T preparation needs an explicit input" (fun () ->
            ignore (lower [ 4; 10; 16 ]));
        Printf.printf
          "Parsed %s:32 in-block Y resets,4 explicit preloaded T inputs,72 source measurements; lowering \
           GB%d...\n\
           %!"
          g.gname c.n;
        let result = lower contract.t_inputs in
        require "whole Jones physical body contains all measured protocols"
          (result.measurement_protocols = 104);
        let u = result.physical_unit in
        let operations = Sysc_ir.ops_of u.ubody in
        require "supplied T inputs are not silently charged as detached factory requests"
          (not (List.exists (function Sysc_ir.Magic _ -> true | _ -> false) operations));
        let outputs =
          List.filter_map
            (function
              | Sysc_ir.Parity (_, _, _, _, Sysc_ir.BI ("pinnacle_jones_records", Gexpr.Lit i, Gexpr.Lit 1), _)
                ->
                  Some i
              | _ -> None)
            operations
        in
        require "every original helper M cell is written exactly once in its private group"
          (List.sort compare outputs = List.init 72 Fun.id);
        require "no helper-private M cell leaks into the caller's source record register"
          (not
             (Sysc_ir.fold_prog
                (fun yes -> function
                  | Sysc_ir.Guard (bs, _) when List.exists (function Sysc_ir.BS _ -> true | _ -> false) bs ->
                      true
                  | Sysc_ir.Op (Sysc_ir.Parity (_, _, _, _, Sysc_ir.BS _, _)) -> true
                  | _ -> yes)
                false u.ubody));
        let definitions =
          Sysc_ir.fold_prog
            (fun xs -> function Sysc_ir.Def (n, _, _) | Sysc_ir.IDef (n, _, _) -> n :: xs | _ -> xs)
            [] u.ubody
        in
        require "all composed physical quantum/record groups have distinct names"
          (List.length definitions = List.length (List.sort_uniq compare definitions));
        Printf.printf "GB%d whole Jones VPC emitted:%d physical check rows; inserting native syscalls...\n%!"
          c.n result.checked_physical_rows;
        Sysc.reset_pass_state ();
        let routed = Sysc_syscall.unit_ ~limit:2 u in
        Sysc_check.syscalls routed;
        require "whole Jones physical groups satisfy existing C4 bounds" (Sysc_check.group_bounds routed = []);
        let allocated = Sysc_alloc.file ~qec_syn:(Gexpr.Lit 0) ~qec_rec:(Gexpr.Lit 0) [ routed ] in
        let asc = List.hd allocated.aunits in
        require "P5 removes all virtual group definitions"
          (not
             (Sysc_ir.fold_prog
                (fun yes -> function Sysc_ir.Def _ | Sysc_ir.IDef _ -> true | _ -> yes)
                false asc.ubody));
        require "P5 resolves every virtual quantum operand"
          (List.for_all
             (function Sysc_ir.QG _ -> false | _ -> true)
             (List.concat_map Sysc_ir.op_qubits (Sysc_ir.ops_of asc.ubody)));
        Printf.printf
          "GB%d actual Jones helper PASS:104 measured protocols,%d checked physical rows,C4 \
           routing/lifetimes/bounds and P5 allocation; source MD5 %s. Conditional component only:3-block \
           regression placement,4 independent T inputs,no machine timing/VM/engine claim.\n\
           %!"
          c.n result.checked_physical_rows
          (Digest.to_hex (Digest.string text));
        match option "--emit-jones" with
        | None -> ()
        | Some path ->
            Printf.printf "Optional allocated-component text rendering begins; checks above are complete\n%!";
            let out = open_out_bin path in
            output_string out (Sysc_ir.unit_pretty asc);
            close_out out;
            Printf.printf "Optional allocated-component text written to %s\n%!" path
      end

let () =
  if Array.exists (( = ) "--symbolic") Sys.argv then begin
    let open Qppm_ast in
    let open Gexpr in
    let source =
      let rec find = function
        | "--source" :: p :: _ -> p
        | _ :: xs -> find xs
        | [] -> invalid_arg "--symbolic needs --source"
      in
      find (Array.to_list Sys.argv)
    in
    let text = Artifact_io.read_file source in
    let file = Qppm_parse.parse_file text in
    let frontier = Pinnacle_symbolic.measurement_frontier file in
    let call =
      List.find
        (fun (s : Pinnacle_symbolic.call_site) -> s.caller = "program" && s.callee = "mzDescending")
        frontier.calls
    in
    let body = Pinnacle_symbolic.bind_symbolic_call file (Call (call.callee, call.arguments, call.map)) in
    let c = Pinnacle.code 16 in
    let code = Pinnacle_pauli.packed_code ~blocks:1 c in
    let binding =
      {
        Pinnacle_symbolic.layout =
          {
            Code_layout.name = "Processing";
            code;
            lo = Lit 0;
            hi = Var "pnTop";
            per = code.Code.k;
            lane = None;
          };
        physical_base = Var "physicalBase";
        family = c;
      }
    in
    let requires = List.concat_map Requires.parse [ "1 <= pnTop"; "1 <= f"; "pnAcc + f <= pnTop" ] in
    let lower ?(families = [ binding ]) ?(requires = requires) body =
      Pinnacle_symbolic.lower_symbolic_data ~name:"ActualMZDescending" ~rounds:2 ~families ~requires body
    in
    Printf.printf
      "Actual retained mzDescending call: compiling symbolic GB%d loop with explicit family contract...\n%!"
      c.n;
    let result = lower body in
    require "all code logical residues have checked physical measurement templates"
      (result.measurement_templates = c.k && result.checked_template_rows > 0);
    require "caller preconditions are retained exactly" (result.required = requires);
    let top = List.hd (List.rev result.units) in
    let binder, trip =
      match top.ubody with
      | Sysc_ir.For (v, Lit 0, Var "f", b) -> (v, b)
      | _ -> failwith "actual retained measurement loop changed or was sampled"
    in
    require "actual caller scalars remain symbolic formals"
      (List.for_all (fun p -> List.mem p top.uformals) [ "f"; "pnAcc"; "pnRead"; "pnTop"; "physicalBase" ]);
    for q = 0 to (3 * c.k) - 1 do
      let grounded =
        Unit_rewrites.subst_prog
          [
            (binder, Lit q);
            ("pnAcc", Lit 0);
            ("pnRead", Lit 137);
            ("pnTop", Lit 100);
            ("physicalBase", Lit 103);
          ]
          trip
      in
      match grounded with
      | Sysc_ir.Seq
          ( Sysc_ir.Call (_, [ Lit residue; Lit base; Lit destination ]),
            Sysc_ir.Guard ([ Sysc_ir.BS (C, Lit read) ], Sysc_ir.Call (_, [ Lit residue'; Lit base' ])) ) ->
          require "symbolic quotient/remainder preserve every block boundary and source record"
            (residue = q mod c.k
            && base = 103 + (c.n * (q / c.k))
            && destination = 237 + q
            && read = destination && residue' = residue && base' = base)
      | _ -> failwith "measurement and outcome-conditioned correction must remain separate"
    done;
    let dispatch =
      List.find
        (fun (u : Sysc_ir.unit_) -> List.length u.uformals = 3 && List.mem "sel" u.uformals)
        result.units
    in
    require "symbolic selector dispatch covers exactly all valid code residues"
      (match dispatch.ubody with
      | Sysc_ir.Cases (Var "sel", arms) -> List.map fst arms = List.init c.k Fun.id
      | _ -> false);
    require "every measurement helper forwards its source destination without private-record capture"
      (List.for_all
         (fun (u : Sysc_ir.unit_) ->
           if List.mem "pinnacle_destination" u.uformals then
             List.exists
               (function
                 | Sysc_ir.Parity (_, _, _, _, Sysc_ir.BS (C, Var "pinnacle_destination"), _) -> true
                 | _ -> false)
               (Sysc_ir.ops_of u.ubody)
           else true)
         result.units);
    let branches =
      lower
        (Ite
           ( PIsZero (Var "choice"),
             FrameP [ { qubit = Var "pnAcc"; kind = X; reg = Q; sel = None } ],
             Cond
               ( { creg = C; cidx = Var "pnRead" },
                 FrameP [ { qubit = Var "pnAcc"; kind = Z; reg = Q; sel = None } ] ) ))
    in
    require "parameter alternatives and runtime outcome controls remain distinct"
      (match (List.hd (List.rev branches.units)).ubody with
      | Sysc_ir.Cases
          (_, [ (0, Sysc_ir.Guard ([ Sysc_ir.BS (C, Var "pnRead") ], Sysc_ir.Call _)); (1, Sysc_ir.Call _) ])
        ->
          true
      | _ -> false);
    let bad body = ignore (lower body) in
    rejects "unproved logical family bounds fail closed" (fun () ->
        ignore (lower ~requires:(Requires.parse "1 <= pnTop") body));
    rejects "empty family contract fails closed" (fun () -> ignore (lower ~requires:[] body));
    rejects "negative physical family base fails closed" (fun () ->
        ignore (lower ~families:[ { binding with physical_base = Lit (-1) } ] body));
    let a = { binding with layout = { binding.layout with hi = Lit c.k }; physical_base = Lit 0 } in
    let b = { a with layout = { a.layout with name = "Other"; lo = Lit c.k; hi = Lit (2 * c.k) } } in
    rejects "distinct logical families cannot silently alias physical blocks" (fun () ->
        ignore (lower ~families:[ a; b ] ~requires:[] Nop));
    let b = { b with physical_base = Lit c.n } in
    require "disjoint supplied physical families retain the same logical layout admission"
      ((lower ~families:[ a; b ] ~requires:[] Nop).measurement_templates = 0);
    let cross =
      ForRange
        ( "cross",
          Lit 0,
          Lit (2 * c.k),
          MeasP ([ { qubit = Var "cross"; kind = Z; reg = Q; sel = None } ], { creg = C; cidx = Var "cross" })
        )
    in
    require "a source loop crossing unresolved family alternatives fails closed"
      (try
         ignore (lower ~families:[ a; b ] ~requires:[] cross);
         false
       with Invalid_argument _ | Code_layout.Invalid _ -> true);
    rejects "loop variables cannot capture the supplied physical base" (fun () ->
        ignore (lower ~families:[ { binding with physical_base = Var binder } ] body));
    rejects "call arguments cannot be captured by a source loop binder" (fun () ->
        ignore
          (Pinnacle_symbolic.bind_symbolic_call file
             (Call ("mzDescending", [ Lit 3; Var binder; Lit 1; Lit 0 ], MapId))));
    let factor = { qubit = Var "pnAcc"; kind = Z; reg = Q; sel = None } in
    let dst = { creg = C; cidx = Var "pnRead" } in
    rejects "selected operands remain explicit unsupported obligations" (fun () ->
        bad (MeasP ([ { factor with sel = Some dst } ], dst)));
    rejects "unbound Anc operands are never assigned a data family" (fun () ->
        bad (MeasP ([ { factor with reg = Anc } ], dst)));
    rejects "unscoped M destinations cannot alias caller records" (fun () ->
        bad (MeasP ([ factor ], { dst with creg = M })));
    Sysc.reset_pass_state ();
    let routed = List.map (Sysc_syscall.unit_ ~limit:2) result.units in
    List.iter
      (fun u ->
        Sysc_check.syscalls u;
        require "symbolic component C4 group bounds" (Sysc_check.group_bounds u = []))
      routed;
    let allocated = Sysc_alloc.file ~qec_syn:(Lit 0) ~qec_rec:(Lit 0) routed in
    require "P5 retains the actual full source loop"
      (List.exists
         (fun (u : Sysc_ir.unit_) ->
           u.uname = top.uname
           && Sysc_ir.fold_prog
                (fun found -> function Sysc_ir.For (_, Lit 0, Var "f", _) -> true | _ -> found)
                false u.ubody)
         allocated.aunits);
    require "P5 allocates every physical group in all finite dispatch arms"
      (List.for_all
         (fun (u : Sysc_ir.unit_) ->
           (not
              (Sysc_ir.fold_prog
                 (fun yes -> function Sysc_ir.Def _ | Sysc_ir.IDef _ -> true | _ -> yes)
                 false u.ubody))
           && List.for_all
                (function Sysc_ir.QG _ -> false | _ -> true)
                (List.concat_map Sysc_ir.op_qubits (Sysc_ir.ops_of u.ubody)))
         allocated.aunits);
    Printf.printf
      "Actual mzDescending PASS: %d exhaustive GB%d residue templates, %d C2 rows; source loop, symbolic \
       block addresses/records and measured guards preserved; all arms C4/P5. MD5 %s. Explicit caller layout \
       contract only; no full-paper placement/engine/VM claim.\n\
       %!"
      result.measurement_templates c.n result.checked_template_rows
      (Digest.to_hex (Digest.string text))
  end
