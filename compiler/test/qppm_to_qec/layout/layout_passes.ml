(* The source passes under a layout, and what a repeated lowering keeps. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Layout_fixtures

let () =
  (* A symbolic width can reach an address only through a callee's loop bound.
     Closed global widths specialize through that chain; caller-local bounds
     must remain local instead of escaping into a new gadget declaration. *)
  let options =
    [ Optional_passes.clone_by_value; Optional_passes.window_copies; Optional_passes.split_residues ]
  in
  let saved = List.map (fun (o : Optional_passes.t) -> (o, !(o.cell))) options in
  Fun.protect
    ~finally:(fun () -> List.iter (fun (o, value) -> o.Optional_passes.cell := value) saved)
    (fun () ->
      List.iter (fun (o : Optional_passes.t) -> o.cell := false) options;
      let helpers =
        "params w\n\
         gadget leaf(a):\n\
        \  frame X data[a]\n\
         gadget span(k, base):\n\
        \  for 1 <= i < k:\n\
        \    leaf(base+i) @ id()\n\
         gadget phase(width):\n\
        \  span(width/2, 16) @ id()\n\
        \  span(width-width/2, 32) @ id()\n"
      in
      let src = Qppm_parse.parse_file (helpers ^ "program[q: 64, c: 1]:\n  phase(w) @ id()\n") in
      let same, _ = Split_residues.apply src in
      check "address loop bounds leave disabled passes unchanged" (same == src);
      Optional_passes.clone_by_value.cell := true;
      let rel = Relevant_formals.of_file src in
      List.iter
        (fun (g, p) ->
          check
            ("address loop bound relevance " ^ g ^ "." ^ p)
            (List.mem Relevant_formals.Address (List.assoc p (Hashtbl.find rel.Relevant_formals.marks g))))
        [ ("span", "k"); ("phase", "width") ];
      let rewritten, _ = Split_residues.apply src in
      let phase =
        match rewritten.Qppm_ast.prog_body with
        | Some (Qppm_ast.Call (name, [ Var "w" ], Qppm_ast.MapId)) when name <> "phase" ->
            Option.get (Qppm_ast.find_gadget rewritten name)
        | _ -> failwith "closed symbolic loop width did not specialize its caller"
      in
      let calls =
        List.filter_map
          (function Data_footprint.Site (name, args, off, []) -> Some (name, args, off) | _ -> None)
          (Data_footprint.events phase.gbody)
      in
      check "two ordered calls retained for split symbolic widths" (List.length calls = 2);
      List.iter2
        (fun (name, args, off) (width, base) ->
          check "loop-bound clone keeps actual arguments and identity mapping"
            (args = [ width; Lit base ] && off = Lit 0);
          let g = Option.get (Qppm_ast.find_gadget rewritten name) in
          check "closed width replaces callee loop bound"
            (match g.gbody with Qppm_ast.ForRange (_, Lit 1, hi, _) -> fold hi = width | _ -> false))
        calls
        [ (fold (Div (Var "w", Lit 2)), 16); (fold (Sub (Var "w", Div (Var "w", Lit 2))), 32) ];
      let local =
        Qppm_parse.parse_file (helpers ^ "program[q: 64, c: 1]:\n  for 0 <= j < w:\n    phase(j) @ id()\n")
      in
      let local, _ = Split_residues.apply local in
      check "caller-local loop width is not captured by a value clone"
        (match local.prog_body with
        | Some (Qppm_ast.ForRange (v, Lit 0, Var "w", Qppm_ast.Call ("phase", [ Var a ], Qppm_ast.MapId))) ->
            v = a
        | _ -> false));
  print_endline "clone-by-value: symbolic loop bounds specialize through callers; local binders stay scoped"

let () =
  (* A rotation about a private ancilla (Beverland2022's kickback) stays a retained request under a
     layout without `synth-rotations`; with the pass its word items need a data wire, as before. *)
  let src =
    Qppm_parse.parse_file
      ("code steane d=3\nprogram[q: 3, c: 4]:\n"
     ^ "  ppmrot(pi/2^3) Z anc[0] with 2 magic states anc[1,3) c[0,4)\n")
  in
  let cell = Optional_passes.synth_rotations.cell in
  let saved = !cell in
  Fun.protect
    ~finally:(fun () -> cell := saved)
    (fun () ->
      cell := false;
      let same, items = Clone_by_family.synth_items layout src in
      check "an ancilla-axis rotation passes a layout without synth-rotations" (same == src && items = []);
      cell := true;
      check "with synth-rotations an ancilla-axis rotation is still refused"
        (match Clone_by_family.synth_items layout src with
        | _ -> false
        | exception Rotation_synthesis.Unsupported _ -> true));
  print_endline
    "multi-code synthesis items: an ancilla-axis rotation is retained without the pass, refused with it"

let () =
  (* L4's unit-local memo must never reuse membership across changed contexts.
     Use the real operand selector and membership prover, including refusals. *)
  let make_env () =
    Lower_gadget.selection_env
      { (Lowering_context.ctx_of_code Code.steane) with Lowering_context.layout = Some layout }
      ~gadget:false
  in
  let env = make_env () in
  let factor qubit : Qppm_ast.pfactor = { reg = Qppm_ast.Q; kind = Qppm_ast.X; qubit; sel = None } in
  let data name = function Lower_ir.Data (f, _) -> f.lfam = name | _ -> false in
  let unmapped = function Lower_ir.Unmapped _ -> true | _ -> false in
  let wire = factor (Lit 1) in
  check "memo initial family" (data "Memory" (Lower_select.operand env wire));
  let selector = Some { Qppm_ast.creg = Qppm_ast.C; cidx = Lit 9 } in
  check "memo attaches current axis and selector"
    (match Lower_select.operand env { wire with kind = Qppm_ast.Z; sel = selector } with
    | Lower_ir.Data (f, s) -> f.lfam = "Memory" && f.lkind = Qppm_ast.Z && s = selector
    | _ -> false);
  check "repeated membership shares one entry" (Lower_select.Resolutions.length env.resolution_cache = 1);
  check "memo includes embedded absolute offset"
    (data "Processor" (Lower_select.operand { env with wire_off = Lit 1 } wire));
  let renamed = List.map (fun (f : Code_layout.family) -> { f with name = "Other" ^ f.name }) layout in
  check "memo includes changed layout"
    (data "OtherMemory" (Lower_select.operand { env with layout = Some renamed } wire));
  check "a placed environment keeps its own operand map"
    (data "Processor"
       (Lower_select.operand
          { env with placement = Data_footprint.Placed (List.nth layout 1) }
          (factor (Lit 2))));
  let symbolic = factor (Var "memo_index") in
  let under facts e = Code_layout.with_facts facts (fun () -> Lower_select.operand e symbolic) in
  check "memo accepts membership justified by current facts"
    (data "Memory" (under [ (Var "memo_index", Lit 0) ] env));
  let successes = Lower_select.Resolutions.length env.resolution_cache in
  check "memo does not retain a success after its facts leave scope"
    (unmapped (Lower_select.operand env symbolic));
  check "membership refusals do not enter the memo"
    (Lower_select.Resolutions.length env.resolution_cache = successes);
  check "memo uses changed facts for the same symbolic wire"
    (data "Processor" (under [ (Lit 2, Var "memo_index"); (Var "memo_index", Lit 2) ] env));
  let in_loop binders = Lower_select.operand { env with binders } symbolic in
  check "memo uses the active loop bounds"
    (data "Memory" (in_loop [ ("memo_index", Lit 0, Lit 1) ])
    && data "Processor" (in_loop [ ("memo_index", Lit 2, Lit 3) ]));
  check "memo cannot admit a widened loop crossing a family boundary"
    (unmapped (in_loop [ ("memo_index", Lit 0, Lit 3) ]));
  check "memo preserves lexical binder order and shadowing"
    (data "Memory" (in_loop [ ("memo_index", Lit 0, Lit 1); ("memo_index", Lit 2, Lit 3) ])
    && data "Processor" (in_loop [ ("memo_index", Lit 2, Lit 3); ("memo_index", Lit 0, Lit 1) ]));
  check "new units do not inherit resolution entries"
    (Lower_select.Resolutions.length (make_env ()).resolution_cache = 0);
  let raw = factor (Add (Lit 0, Lit 1)) in
  check "distinct raw spelling and changed offset retain their exact mapping"
    (data "Memory" (Lower_select.operand env raw)
    && data "Processor" (Lower_select.operand { env with wire_off = Lit 1 } raw));
  check "a warm index cannot bypass source-index admission"
    (List.for_all
       (fun unsupported ->
         match Lower_select.operand env (factor (Add (Lit 1, Mul (Lit 0, unsupported)))) with
         | Lower_ir.Bad _ -> true
         | _ -> false)
       [ RecBand (Lit 0, Lit 1, Lit 1); Sum ("term", Lit 1, Var "term") ]);
  check "a warm index cannot bypass constant-fold overflow refusal"
    (try
       ignore (Lower_select.operand env (factor (Mul (Lit 0, Add (Lit max_int, Lit 1)))));
       false
     with Gexpr.Refused _ -> true);
  Printf.printf "L4 family-resolution memo: 17 context, refusal and operand controls passed\n%!"

(* Retention retries repeat resolution/allocation, but reuse layout selection.  The
   uncached entry point below is the same implementation, not a second evaluator. *)
let () =
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let layout =
    Code_layout.parse ~declared:[] "Data surface d=3 wires=[0,2)\nTail surface d=3 wires=[2,top)\n"
  in
  let source =
    Qppm_parse.parse_file
      "params top\n\
       code surface d=3\n\
       gadget emit():\n\
      \  measure Z data[0] -> c[0]\n\
      \  measure Z data[1] -> m[0]\n\
       gadget observe():\n\
      \  when c[0]:\n\
      \    frame Z data[0]\n\
      \  when m[0]:\n\
      \    frame Z data[1]\n\
       program[q: top, c: 1]:\n\
      \  emit() @ id()\n\
      \  observe() @ id()\n"
  in
  let saved_requires = !Code_layout.requires_source in
  let queries = ref 0 in
  (Code_layout.requires_source :=
     fun _ ->
       incr queries;
       []);
  Fun.protect ~finally:(fun () -> Code_layout.requires_source := saved_requires) @@ fun () ->
  let state () =
    ( !Code_layout.obligations,
      !Code_layout.carried,
      !Code_layout.unreadable,
      List.map (fun name -> (name, !Code_layout.site_facts name)) [ "emit"; "observe" ],
      !Code_layout.facts )
  in
  let run ~cached source =
    queries := 0;
    Lower_fuse.reset_counts ();
    let attempts = ref 0 in
    let outcome =
      try
        let result =
          if cached then Lower_passes.compile ~layout surface source
          else
            Gexpr.with_physical_fold_cache (fun () ->
                let cloned, _ = Clone_by_family.apply layout source in
                let analysis = Qppm_admission.prepare cloned in
                Rules1.with_source_register (fun () ->
                    incr attempts;
                    try Lower_passes.compile_analyzed ~layout surface analysis
                    with Lowering_context.Refuse1 why ->
                      Lowering_context.refuse "%s"
                        (Qppm_hygiene.source_diagnostic cloned (Qppm_admission.source analysis) why)))
        in
        Ok result
      with Lowering_context.Refuse1 why -> Error why
    in
    check "retention namespace/demand reset after success or exception"
      (!Record_exports.store_regs = [] && !Record_exports.store_wanted = []);
    (outcome, state (), !attempts, !queries)
  in
  let compare_run label source =
    let expected, before, attempts, uncached_queries = run ~cached:false source in
    let actual, after, _, cached_queries = run ~cached:true source in
    check (label ^ ": real unresolved source outcomes force retries") (attempts >= 2);
    check (label ^ ": final attempt keeps exactly the original layout state") (before = after);
    check (label ^ ": preparation is not repeated on retention retry") (cached_queries < uncached_queries);
    (match (expected, actual) with
    | Ok a, Ok b ->
        check
          (label ^ ": exact QEC output and complete resource/refusal ledgers")
          (Qec_print.render a.Rules1.file = Qec_print.render b.Rules1.file
          && a.drops = b.drops && a.refusals = b.refusals && a.pitched = b.pitched && a.bounds = b.bounds
          && a.unresolved = b.unresolved
          && a.recursion_contracts = b.recursion_contracts
          && a.recursion_layouts = b.recursion_layouts)
    | Error a, Error b -> check (label ^ ": exact final refusal") (a = b)
    | _ -> check (label ^ ": same acceptance/refusal") false);
    actual
  in
  let good = compare_run "C and M retention" source in
  (match good with
  | Ok result ->
      check "both source namespaces survive the repeated allocation"
        (List.mem (Qppm_ast.C, Lit 0) (Qec_ast.file_source_reads result.Rules1.file)
        && List.mem (Qppm_ast.M, Lit 0) (Qec_ast.file_source_reads result.file));
      check "symbolic unused-family obligations survive retries"
        (List.mem "layout: family Tail is nonempty: 2 < top" !Code_layout.obligations);
      check "the valid retention fixture has no missing gadgets or producers"
        (result.refusals = [] && result.unresolved = [])
  | Error _ -> check "valid retention fixture lowers" false);
  (* A refused source leaf remains in raw VQEC; it is reached only after the
     record-dependent calls can be allocated.  Failed suffix state is not hidden. *)
  let bad =
    {
      source with
      Qppm_ast.prog_body =
        Option.map (fun body -> Qppm_ast.App (body, Qppm_ast.Gate (Qppm_ast.GateX (Lit 0)))) source.prog_body;
    }
  in
  (match compare_run "retention followed by refusal" bad with
  | Error _ -> ()
  | Ok _ -> check "unsupported gate is still refused" false);
  let again = compare_run "fresh public invocation after refusal" source in
  (match (good, again) with
  | Ok a, Ok b ->
      check "no prepared state escapes one public invocation"
        (Qec_print.render a.Rules1.file = Qec_print.render b.Rules1.file)
  | _ -> check "valid source lowers again after refusal" false);
  (* An ordinary no-retry layout call must retain its original output. *)
  let local =
    {
      source with
      Qppm_ast.gadgets = [ List.hd source.gadgets ];
      prog_body = Some (Qppm_ast.Call ("emit", [], Qppm_ast.MapId));
    }
  in
  let expected, before, attempts, _ = run ~cached:false local in
  let actual, after, _, _ = run ~cached:true local in
  check "ordinary layout call has one attempt and identical final obligations" (attempts = 1 && before = after);
  match (expected, actual) with
  | Ok a, Ok b ->
      check "no-retry output remains exact" (Qec_print.render a.Rules1.file = Qec_print.render b.Rules1.file)
  | _ -> check "no-retry source lowers" false
