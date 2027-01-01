open Formalrv_compile
open Gexpr
open Lowering_context
open Gadget_table
open Gadget_lowering

let check why yes = if not yes then failwith ("export compaction: " ^ why)

let record n band =
  {
    esrc = Lit n;
    esrc_reg = Qppm_ast.M;
    emaybe_written = false;
    eopaque = false;
    eunsupported_escape = None;
    ebnd = None;
    eband = { lo = Lit band; hi = Lit (band + 1) };
    edepth = 0;
  }

let () =
  let newest = record 0 10 and old = record 0 0 and other = record 1 2 in
  check "definite latest record" (compact_record_exports [ newest; other; old ] = [ newest; other ]);
  List.iter
    (fun barrier ->
      check "nondefinite writer retains fallback" (compact_record_exports [ barrier; old ] = [ barrier; old ]))
    [
      { newest with emaybe_written = true };
      { newest with ebnd = Some ("i", Lit 0, Lit 2) };
      { newest with eopaque = true };
      { newest with eunsupported_escape = Some "unresolved" };
      { newest with esrc = Var "x" };
    ];
  let c = { old with esrc_reg = Qppm_ast.C } in
  check "register namespaces remain separate" (compact_record_exports [ newest; c; old ] = [ newest; c ]);
  check "unknown barriers remain"
    (compact_record_exports [ newest; { old with eopaque = true }; old ]
    = [ newest; { old with eopaque = true } ]);
  check "known overwritten conditional slot is dead"
    (compact_record_exports [ newest; { old with emaybe_written = true } ] = [ newest ]);
  let ports =
    [
      PreparedPort (Lit 0, Lit 20, 1);
      UncertainPort (Some (Lit 1), "guard");
      PreparedPort (Lit 1, Lit 10, 0);
      UncertainPort (Some (Lit 0), "old guard");
      PreparedPort (Lit 0, Lit 0, 0);
      UncertainPort (None, "unknown");
    ]
  in
  check "port latest writer and uncertain fallback"
    (compact_port_exports ports
    = [
        PreparedPort (Lit 0, Lit 20, 1);
        UncertainPort (Some (Lit 1), "guard");
        PreparedPort (Lit 1, Lit 10, 0);
        UncertainPort (None, "unknown");
      ]);
  (* Export volume stays bounded across a long chain, without changing cursor
     accounting or pruning a single measurement/preparation instruction. *)
  let text =
    "gadget leaf():\n  prepare |Y+> -> anc[0]\n  measure X anc[0] -> m[0]\n" ^ "gadget repeated():\n"
    ^ String.concat "" (List.init 1000 (fun _ -> "  leaf() @ id()\n"))
    ^ "program[q: 1, c: 0]:\n  repeated() @ id()\n  when m[0]:\n    frame X q[0]\n"
  in
  let input = Qppm_parse.parse_file text in
  let code = Code.rotated_surface 1 in
  let lowered = Gadget_lowering.lower_env_of (Lowering_context.ctx_of_code code) input.gadgets in
  let repeated = List.find (fun x -> x.lname = "repeated") lowered in
  check "record summary remains one slot" (List.length repeated.lcmap = 1);
  check "port summary remains one slot" (List.length repeated.lamap = 1);
  let result = Rules1.compile code input in
  check "latest imported outcome still resolves" (result.refusals = [] && Qec_ast.drops_lost result.drops = 0);
  print_endline
    "export compaction: latest writers, guarded/indexed/opaque barriers and 1000-call scaling passed"
