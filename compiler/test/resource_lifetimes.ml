open Formalrv_compile
open Gexpr
open Sys_ast

let check name ok = if not ok then failwith ("resource lifetime: " ^ name)
let value env e = idx_eval (fun v -> List.assoc v env) e
let rec events env shift = function
  | Case (sel, arms) -> (match List.assoc_opt (value env sel) arms with
      | Some b -> events env shift b | None -> [])
  | Skip -> []
  | Op o -> [env, shift + value env o.at, o]
  | Seq (a, b) -> events env shift a @ events env shift b
  | Guard (_, b) | GuardNot (_, b) -> events env shift b
  | ForRange (v, lo, hi, period, b) ->
      let lo = value env lo and hi = value env hi in
      List.init (max 0 (hi - lo)) (fun j ->
        events ((v, lo + j) :: env) (shift + j * value env period) b)
      |> List.concat
  | Call _ -> failwith "test expansion requires an explicit call-span assertion"

let range env s =
  let lo = value env s.sidx in
  let hi = match s.shi with None -> lo | Some h -> value env h in
  List.init (max 0 (hi - lo + 1)) (fun j -> lo + j)

let release_events p = events [] 0 p |> List.filter_map (fun (env, t, o) ->
  match o.kind with
  | ReleaseAncilla n -> Some (t, value env n, List.concat_map (range env) o.sites)
  | _ -> None)

let trivial : Code.block =
  { name = "LifetimeTest"; n = 1; k = 1; d = 1; stabs = []
  ; log_x = [Code.uniform Code.PX ([0])]
  ; log_z = [Code.uniform Code.PZ ([0])]; phases = []; tgates = [] }

let m = { Rules2.default_machine with reset_ns = 3; gate1q_ns = 5;
  gate2q_ns = 7; measure_ns = 11; route_latency_ns = 13;
  decoder_latency_ns = 17; magic_state_latency_ns = 19;
  pauli_frame_ns = Some 23 }

let a = site_at RAnc (Lit 0)
let alloc = Op (mk (RequestAncilla (Lit 1)) ~at:(Lit 0) ~sites:[a])
let measure t = Op (mk (Measure BZ) ~at:(Lit t) ~sites:[a] ~consumes:[a])
let one_release name expected p =
  check name (release_events (Rules2.release_at_last_use m p) = [expected, 1, [0]])

let check_lifetime_boundaries () =
  one_release "measurement retains qubit until measurement completion" 14
    (Seq (alloc, measure 3));
  one_release "guarded last use releases outside the guard" 14
    (Seq (alloc, Guard ([], measure 3)));
  one_release "last use inside repeated loop closes after its final iteration" 36
    (Seq (alloc, ForRange ("i", Lit 0, Lit 3, Lit 11, measure 3)));
  one_release "empty trailing loop does not postpone or predate the preceding use" 14
    (Seq (alloc, Seq (measure 3, ForRange ("i", Lit 0, Lit 0, Lit 11, measure 14))));
  let nested = Seq (alloc, ForRange ("i", Lit 0, Lit 2, Lit 22,
    ForRange ("j", Lit 0, Lit 2, Lit 11, measure 3))) in
  one_release "nested loops retain enclosing ownership" 47 nested;
  let later = Op (mk (Gate1q "H") ~at:(Lit 36) ~sites:[site_at RData (Lit 0)]) in
  let output = Rules2.release_at_last_use ~scope_end:(Lit 41) m
    (seq_all [alloc;ForRange ("i", Lit 0, Lit 3, Lit 11, measure 3);later]) in
  check "scope-end release follows all earlier-timestamp operations"
    (List.map (fun (_, t, _) -> t) (events [] 0 output) = [0;3;14;25;36;41]);
  let call_span nm args =
    check "callee and actual argument reach lifetime resolver" (nm = "consume" && args = [Lit 2]);
    Some (Lit 22) in
  let output = Rules2.release_at_last_use ~call_span m
    (Seq (alloc, Call ("consume", [Lit 2], Lit 3))) in
  (match List.rev (Rules2.spine_of output) with
   | Op {kind = ReleaseAncilla (Lit 1); at = Lit 25; _} :: _ -> ()
   | _ -> failwith "resource lifetime: retained call has no release at callee completion");
  let symbolic = Seq (alloc, ForRange ("i", Lit 0, Var "n", Lit 11, measure 3)) in
  let output = Rules2.release_at_last_use m symbolic in
  List.iter (fun n ->
    let expected = if n = 0 then 3 else 3 + n * 11 in
    let rs = events ["n", n] 0 output |> List.filter_map (fun (_, t, o) ->
      match o.kind with ReleaseAncilla _ -> Some t | _ -> None) in
    check "symbolic zero/nonzero loop lifetime" (rs = [expected])) [0; 1; 4];
  check "release has no machine duration" (Rules2.hold_of m (ReleaseAncilla (Lit 1)) = 0)

let magic_fixture count =
  let c = Rules2.ctx2_of ~m
    ~factory:(Factory_decl.of_fields ["latency",m.magic_state_latency_ns;"output_qubits",trivial.n;"workspace_qubits",2;"gates",0;"decoders",0;"classical_data_bandwidth",0;"qubit_routing_bandwidth",0]) trivial in
  let dst : Qec_ast.band = {lo = Lit 0; hi = count} in
  let request = Rules2.lower_stmt c (Qec_ast.Alloc (Qec_ast.ALogical, dst)) in
  let draws = Rules2.lower_stmt c (Qec_ast.Magic (Qec_ast.MTState, count, Some dst)) in
  c, Rules2.release_at_last_use ~scope_end:c.Rules2.t m (Seq (request, draws))

let check_magic_lifetimes () =
  List.iter (fun n ->
    let c, p = magic_fixture (Lit n) in
    check "counted magic advances whole clock" (value [] c.Rules2.t = 3 + n * 19);
    check "counted magic reserves all virtual identities" (value [] c.Rules2.pa_next = n * 3);
    let all = events [] 0 p in
    let draws = List.filter_map (fun (env, at, o) -> match o.kind with
      | RequestMagic 0 -> Some (at, List.concat_map (range env) o.sites,
          List.concat_map (range env) o.work)
      | _ -> None) all in
    check "each draw has distinct output and factory workspace"
      (draws = List.init n (fun j -> 3 + j * 19, [j], [n + 2*j; n + 2*j + 1]));
    let rs = release_events p in
    List.iteri (fun j (_, _, work) ->
      check "factory workspace closes exactly at delivery"
        (List.mem (3 + (j+1)*19, 2, work) rs)) draws;
    check "output allocation closes separately after final draw"
      (List.mem (3 + n*19, n, List.init n Fun.id) rs)) [1; 2; 4];
  let c, p = magic_fixture (Var "n") in
  List.iter (fun n ->
    check "symbolic magic clock" (value ["n", n] c.Rules2.t = 3 + n*19);
    let all = events ["n", n] 0 p in
    let work = List.filter_map (fun (env, _, o) -> match o.kind with
      | RequestMagic _ -> Some (List.concat_map (range env) o.work) | _ -> None) all in
    check "symbolic magic workspaces are distinct"
      (List.length (List.sort_uniq compare (List.concat work)) = n * 2)) [1; 3];
  (match Rules2.lower_stmt (Rules2.ctx2_of ~m trivial)
      (Qec_ast.Magic (Qec_ast.MTState, Lit 1, Some {lo=Lit 0;hi=Lit 1})) with
   | _ -> failwith "resource lifetime: unallocated magic destination accepted"
   | exception Rules2.Refuse2 _ -> ())

let check_machine_contract () =
  let kvs = Machine_decl.parse_line "machine pauli_frame_update=24 ns" in
  let authored = Rules2.machine_of_kvs kvs in
  check "authored frame timing reaches R2" (Rules2.frame_hold_ns authored = 24);
  check "frame hold uses its authored latency" (Rules2.hold_of m PauliFrameUpdate = 23);
  let c = Rules2.ctx2_of ~m trivial in
  let f : Qec_ast.lfactor = {lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.X;bound_depth=0; lsel = None} in
  ignore (Rules2.lower_stmt c (Qec_ast.Frame [f]));
  check "frame scheduling agrees with its hold" (c.Rules2.t = Lit 23);
  let rotated = PpmRotate {pneg=false;pexp=Lit 3;pmagic=Lit 1;prounds=Lit 1;pbits=Lit 0} in
  check "rotation completion includes its internal decoder" (Rules2.hold_of m rotated = 36);
  (match Machine_decl.parse_line "machine factory_tiles=??" with
   | _ -> failwith "resource lifetime: unknown factory footprint accepted"
   | exception Machine_decl.Bad _ -> ());
  let source = {Qppm_ast.empty_file with prog_qubits=Some (Lit 1);
    prog_bits=Some (Lit 1); prog_body=Some (Qppm_ast.Meas (Lit 0, Lit 0))} in
  let code = Code.rotated_surface 3 in
  let qec = (Rules1.compile code source).Rules1.file in
  let partial = ["pauli_frame_update", 23] in
  let sys = Rules2.compile ~m ~mkvs:partial code qec in
  (match Rules2.compile ~m ~mkvs:["gate1q", 999] code qec with
   | _ -> failwith "resource lifetime: conflicting API/source machine accepted"
   | exception Rules2.Refuse2 _ -> ());
  (match Rules2.compile ~m ~mkvs:kvs code qec with
   | _ -> failwith "resource lifetime: conflicting API/source frame timing accepted"
   | exception Rules2.Refuse2 _ -> ());
  ignore (Rules2.compile ~m ~mkvs:["qubits", 100] code qec);
  let raw = Rules2.extraction_gadget ~dreg:RData ~name:Rules2.extraction_gadget_name ~m code in
  let actual = List.find (fun g -> g.gname = raw.gname) sys.gadgets in
  check "instantaneous releases preserve extraction gadget span" (actual.gspan = raw.gspan);
  check "no derived cycle input is emitted"
    (not (List.exists (String.starts_with ~prefix:"# cycle") sys.mhdr))

(* Actual R2 instruction builders, rendered by the production printer. This
   deliberately flat region supports an independent Lean protocol certificate
   without a second handwritten copy of the target operations. *)
let write_system_fixture ?code_path ?magic_source_path path =
  let code = Code.rotated_surface 3 in
  let c = Rules2.ctx2_of ~m
    ~factory:(Factory_decl.of_fields ["latency",m.magic_state_latency_ns;"output_qubits",code.n;"workspace_qubits",2*code.n;"gates",0;"decoders",0;"classical_data_bandwidth",0;"qubit_routing_bandwidth",0]) code in
  let count = Code.check_count code in
  let abase = Rules2.fresh_pa c (Lit count) in
  let extraction = Rules2.surface_round c (Lit 0) abase (Lit 0) in
  let decode = Rules2.lower_stmt c (Qec_ast.Decode (Lit 1,
    Some (Qec_ast.CSyn, {lo=Lit 0; hi=Lit count}))) in
  let dst : Qec_ast.band = {lo=Lit 0; hi=Lit 1} in
  let allocation_source = Qec_ast.Alloc (Qec_ast.ALogical, dst) in
  let magic_source = Qec_ast.Magic (Qec_ast.MTState, Lit 1, Some dst) in
  let allocation = Rules2.lower_stmt c allocation_source in
  let magic = Rules2.lower_stmt c magic_source in
  let preparation_source = Qec_ast.Seq (Qec_ast.Stmt allocation_source,
    Qec_ast.Stmt magic_source) in
  let prefix = Rules2.release_at_last_use m (seq_all [extraction;decode]) in
  let prefix_operation_count = List.length (events [] 0 prefix) in
  let body = Rules2.release_at_last_use ~scope_end:c.Rules2.t m
    (seq_all [extraction;decode;allocation;magic]) in
  let body_events = events [] 0 body in
  check "exported preparation boundary follows the exact emitted prefix"
    (events [] 0 prefix = List.init prefix_operation_count (List.nth body_events));
  (match List.nth body_events prefix_operation_count,
         List.nth body_events (prefix_operation_count + 1) with
   | (_, _, {kind=RequestAncilla count; _}), (_, _, {kind=RequestMagic 0; _}) ->
       check "exported QEC preparation names the actual allocation/delivery pair"
         (count = Lit code.Code.n)
   | _ -> failwith "resource lifetime: exported preparation boundary misses its actual request");
  let sys : sys_file =
    { mhdr = ["# Actual R2 surface-code round, explicit decode and factory lifetime fixture."
      ; "# Factory output is discarded after delivery; this fixture certifies resource protocol only."
      ; "# cycle = 1 ns"; "# schedule d=3 react=17 factories=1"
      ; "# holds gate1q=5 gate2q=7 measure=11 transit=13 request_ancilla=3 request_magic=19 decode_syndrome=17 pauli_frame_update=23"
      ; "# factory workspace: 2 tiles x 9 physical qubits per tile (test machine assumption)"]
    ; mblock=[]; sblock=[]; params=[]; witness=[]; gadgets=[]; body
    ; ftotals={t_data=Lit 9;t_anc=c.Rules2.pa_next;t_c=Lit 0;t_syn=Lit count} } in
  let write path contents =
    let out = open_out_bin path in
    Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out contents) in
  write path (Sys_ast.render sys);
  Option.iter (fun path ->
    (* Export exactly the value used by [surface_round] above; do not reconstruct
       its checks from the target gates or a second code registry. *)
    let declaration = Lean_export.render (Lean_export.code_block code) in
    write path
      ("import FormalRV.QParamQEC.Syntax\n\n" ^
       "/-! Generated with the actual R2 system fixture by compiler/test/resource_lifetimes.ml.\n" ^
       "The existing OCaml AST exporter serializes the same source code declaration used for extraction.\n" ^
       "The exporter and its association with the generated system text remain a trusted boundary. -/\n\n" ^
       "namespace FormalRV.Examples.CompilerExport.SystemCode\n\n" ^
       "def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=\n  " ^ declaration ^
       "\n\nend FormalRV.Examples.CompilerExport.SystemCode\n")) code_path;
  Option.iter (fun path ->
    let source = Lean_export.render (Lean_export.target_prog preparation_source) in
    write path
      ("import FormalRV.Examples.CompilerExport.SystemCode\n\n" ^
       "/-! Exact QEC statements passed to the R2 builders for fixture 06's magic preparation.\n" ^
       "The indexed prefix includes the same explicit releases as the printed system trace.\n" ^
       "This exports a scoped preparation, not a complete QPPM program or injection.\n" ^
       "The exporter and association of these values with the target remain a trusted boundary. -/\n\n" ^
       "namespace FormalRV.Examples.CompilerExport.SystemMagicSource\n\n" ^
       "def source : FormalRV.QParamQEC.Syntax.Prog :=\n  " ^ source ^
       "\n\ndef prefixOperationCount : Nat := " ^ string_of_int prefix_operation_count ^
       "\n\nend FormalRV.Examples.CompilerExport.SystemMagicSource\n")) magic_source_path

(* Full R2 compilation of a source AST, including its retained extraction
   gadget. No target instruction is copied or reconstructed here. The outer
   source loop deliberately begins at two. A source frame update gives the
   extraction calls nonzero timestamps without introducing an opaque idle-QEC
   operation; all four rounds allocate and release their own check ancillas. *)
let structured_system_fixture () =
  let code = Code.rotated_surface 3 in
  let open Qec_ast in
  let checks = Code.check_count code in
  let per_trip = 2 * checks in
  let base = Mul (Sub (Var "trip", Lit 2), Lit per_trip) in
  let syndrome = {lo=base; hi=Add (base, Lit per_trip)} in
  let extraction = Extract (Lit 2, Some
    {eblk={fam="LogicData";blk=Lit 0;log=Lit 0}; edst=syndrome;
     eblocks=1; eanc=None; eparents=None; ephase = None; erange = None}) in
  let logical_x = {lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.X;bound_depth=0; lsel = None} in
  let source : qec_file =
    { params=[]; witness=[]; codes=[code]; fsurgery = []; merged_decls=[]; gadgets=[];
      prog_formals=[]; prog_q=Some (Lit 1); prog_c=Some (Lit (2*per_trip));
      prog_anc=Some (Lit 0);
      body=seq_all [Stmt (Frame [logical_x]);
        ForRange ("trip", Lit 2, Lit 4,
          seq_all [Stmt extraction; Stmt (Decode (Lit 2, Some (CSyn, syndrome)))])];
      ftotals={t_bits=Lit (2*per_trip);t_anc=Lit 0;t_qubits=Lit 1} } in
  Rules2.compile ~m code source

let rec calls env shift = function
  | Case (sel, arms) -> (match List.assoc_opt (value env sel) arms with
      | Some b -> calls env shift b | None -> [])
  | Skip | Op _ -> []
  | Call (nm, args, at) -> [nm, List.map (value env) args, shift + value env at]
  | Seq (a, b) -> calls env shift a @ calls env shift b
  | Guard (_, b) | GuardNot (_, b) -> calls env shift b
  | ForRange (v, lo, hi, period, b) ->
      let lo = value env lo and hi = value env hi in
      List.init (max 0 (hi-lo)) (fun j ->
        calls ((v,lo+j)::env) (shift+j*value env period) b) |> List.concat

let check_structured_fixture () =
  let sys = structured_system_fixture () in
  let expected = [0,0,23; 8,8,427; 16,16,848; 24,24,1252] in
  check "source nonzero loop lower bound, call offsets, and periods survive R2"
    (calls [] 0 sys.body = List.map (fun (ab,cb,at) ->
      Rules2.extraction_gadget_name,[0;ab;cb],at) expected);
  let round = List.find (fun g -> g.gname = Rules2.extraction_gadget_name) sys.gadgets in
  check "retained extraction gadget releases every allocated check ancilla"
    (List.sort compare (List.concat_map (fun (_,_,ss) -> ss) (release_events round.gbody))
      = List.init 8 Fun.id);
  check "all four call frames have distinct physical and syndrome identities"
    (sys.ftotals.t_anc = Lit 32 && sys.ftotals.t_syn = Lit 32);
  let bits = Ssa_check.check_bits sys [] in
  check ("authored syndrome calls and explicit decodes agree: " ^
    String.concat "; " bits.Ssa_check.b_notes) bits.b_ok;
  let anc = Ssa_check.check_ancillas sys [] in
  check ("structured physical allocations are distinct: " ^
    String.concat "; " anc.Ssa_check.a_notes) anc.a_ok;
  let schedule = Ssa_check.check_schedule sys in
  check ("structured timestamps respect callee spans: " ^
    String.concat "; " schedule.Ssa_check.s_notes) schedule.s_ok

let check_extraction_export_addresses () =
  let code = Code.rotated_surface 3 in
  List.iter (fun (dreg,name) ->
    let g = Rules2.extraction_gadget ~dreg ~name ~m code in
    let g = {g with gbody=Rules2.release_at_last_use ~scope_end:g.gspan m g.gbody} in
    let env = ["dbase",101;"abase",19;"cbase",37] in
    let before = events env 0 g.gbody in
    let after = events env 0 (Sys_ast.extraction_body_for_export g) in
    List.iter2 (fun (_,t,a) (_,u,b) ->
      check "explicit-address export preserves opcode and time" (a.kind=b.kind && t=u);
      let sites xs ys = List.iter2 (fun x y ->
        let offset = if x.sreg=RAnc then 19 else 0 in
        check "only local ancilla receives abase; caller-owned patch keeps dbase"
          (range env y=List.map ((+) offset) (range env x))) xs ys in
      sites a.sites b.sites; sites a.consumes b.consumes; sites a.work b.work;
      let bands xs ys = List.iter2 (fun x y ->
        let offset = if x.rreg=CSyn then 37 else 0 in
        check "local measurement and decode coordinates explicitly receive cbase"
          (value env y.rbase=offset+value env x.rbase && x.rlen=y.rlen)) xs ys in
      bands a.reads b.reads; bands a.writes b.writes) before after)
    [RData,Rules2.extraction_gadget_name; RAncPatch,Rules2.lanc_extraction_gadget_name];
  let lines = String.split_on_char '\n' (Sys_ast.render (structured_system_fixture ())) in
  check "production text states the extraction allocation's address argument"
    (List.mem "  @0 ns  request_ancilla  count=1  ancilla[abase]" lines);
  check "production text states the extraction measurement's address arguments"
    (List.mem "  @35 ns  measure  basis=X  ancilla[abase]  -> syndrome[cbase]" lines)

let check_export_parameter_closure () =
  let source = structured_system_fixture () in
  let base = {source with params=["declared"]; witness=[]; gadgets=[];
    ftotals={t_data=Lit 1;t_anc=Lit 1;t_c=Lit 0;t_syn=Lit 0}} in
  let params f =
    Sys_ast.render f |> String.split_on_char '\n' |> List.filter (fun line ->
      String.length line >= 8 && String.sub line 0 8 = "params  ") in
  let endpoint reg name = {sreg=reg;sidx=Lit 0;shi=Some (Var name);spauli=None} in
  let cases =
    [ "work_base", mk (RequestMagic 0) ~at:(Lit 0) ~sites:[a]
        ~work:[site_at RAnc (Var "work_base")]
    ; "work_end", mk (RequestMagic 0) ~at:(Lit 0) ~sites:[a]
        ~work:[endpoint RAnc "work_end"]
    ; "site_end", mk Route ~at:(Lit 0) ~sites:[endpoint RData "site_end"]
    ; "consumed_end", mk (Measure BZ) ~at:(Lit 0) ~sites:[a]
        ~consumes:[endpoint RAnc "consumed_end"] ] in
  List.iter (fun (name,op) ->
    (match params {base with body=Op op} with
     | _ -> failwith ("undeclared parameter silently exported: " ^ name)
     | exception Invalid_argument _ -> ());
    check ("explicit parameter used only in " ^ name ^ " survives export")
      (params {base with params=["declared";name];body=Op op} =
        ["params  declared, " ^ name])) cases;
  let local = mk (RequestMagic 0) ~at:(Lit 0) ~sites:[a]
    ~work:[{sreg=RAnc;sidx=Var "local";shi=Some (Var "outside");spauli=None}] in
  let g = {gname="scoped_workspace";gformals=["local"];gspan=Lit 1;
    gbody=Op local;gtotals=base.ftotals} in
  check "workspace index discovery respects the gadget's bound formals"
    (params {base with params=["declared";"outside"];gadgets=[g];body=Skip} =
      ["params  declared, outside"])

let write_structured_fixture path =
  let sys = structured_system_fixture () in
  let out = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () ->
    output_string out
      "# Actual Rules2.compile output of the structured Qec_ast fixture in test/resource_lifetimes.ml.\n";
    output_string out (Sys_ast.render sys))

let () =
  let code = Code.of_name "surface" 3 in
  let data = Rules2.extraction_gadget ~m code in
  let borrowed = Rules2.extraction_gadget ~m ~dreg:RAncPatch code in
  check "private extraction releases are independent of the borrowed block register"
    (release_events (Rules2.release_at_last_use ~private_extraction_frame:true m borrowed.gbody)
      = release_events (Rules2.release_at_last_use m data.gbody));
  let patch = site_at RAncPatch (Lit 0) in
  one_release "ordinary physical tags may alias and must retain the later use" 35
    (seq_all [alloc; measure 3; Op (mk (Gate1q "H") ~at:(Lit 30) ~sites:[patch])]);
  check_lifetime_boundaries ();
  check_magic_lifetimes ();
  check_machine_contract ();
  check_structured_fixture ();
  check_extraction_export_addresses ();
  check_export_parameter_closure ();
  print_endline "resource lifetimes: nested/call/guard/empty-loop release, counted factory workspace, and authored machine timing regressions passed";
  if Array.length Sys.argv = 3 && Sys.argv.(1) = "--write-fixture" then
    write_system_fixture Sys.argv.(2)
  else if Array.length Sys.argv = 4 && Sys.argv.(1) = "--write-fixture" then
    write_system_fixture ~code_path:Sys.argv.(3) Sys.argv.(2)
  else if Array.length Sys.argv = 5 && Sys.argv.(1) = "--write-fixture" then
    write_system_fixture ~code_path:Sys.argv.(3) ~magic_source_path:Sys.argv.(4) Sys.argv.(2)
  else if Array.length Sys.argv = 3 && Sys.argv.(1) = "--write-structured-fixture" then
    write_structured_fixture Sys.argv.(2)
