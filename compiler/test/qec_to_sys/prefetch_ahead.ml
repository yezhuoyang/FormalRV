(* The request-ahead family on small programs, each checked against the listing's own figures:
   - `prefetch-requests`: a gadget's first top-level request moves to its callers, past the statements before it;
   - `magic-in-apart`: the delivered blocks against the callee's own ancillas;
   - `late-requests`: a request moves toward its use, one factory latency ahead;
   - `rank-copies`: one copy of a recursive gadget per rank, each request at the copy's top level;
   - the factory budget still binds a request ahead (one factory: the pitch is a factory latency);
   - `Factory_rate`: production against demand, PASS and FAIL.
   Every listing here was also validated by resource_vm --validate-resources --require-specs;
   the compiler's dune tree cannot depend on the VM's project, so `PF_OUT=DIR` writes them for that. *)
open Formalrv_compile
open Test_support

let machine_of ~factories =
  String.concat ""
    [
      "machine { qubits: 100000000 total, decoders: 640 total, factories: ";
      string_of_int factories;
      " total, classical_data_bandwidth: 10000000 bits/us, ";
      "qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, max_parallel_gates: \
       1000000 total, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 1000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n";
      "spec factory:\n\
      \  resource { output_qubits: 9 total, workspace_qubits: 1000 total, latency: 135000 ns, gates: 10 \
       total, decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n";
      "spec factory_ccz:\n\
      \  resource { output_qubits: 27 total, workspace_qubits: 1000 total, latency: 135000 ns, gates: 10 \
       total, decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 27 qubits/us \
       }\n";
    ]

let machine_text = machine_of ~factories:8
let machine_text_default = machine_text

let source =
  "params n\n\
   code surface d=3\n\
   gadget cell(a, b):\n\
  \  measure Z data[a] -> c[3]\n\
  \  prepare |CCZ> -> ancilla[0]\n\
  \  measure Z data[a] Z ancilla[0] -> c[0]\n\
  \  measure Z data[b] Z ancilla[1] -> c[1]\n\
  \  measure X ancilla[2] -> c[2]\n\
  \  measure Z ancilla[0] -> c[4]\n\
  \  measure Z ancilla[1] -> c[5]\n\
   gadget chain(n):\n\
  \  for 0 <= i < n:\n\
  \    cell(i, i + 1)\n\
   program[q: n + 1, c: 100]:\n\
  \  chain(n)\n"

let guarded =
  "params n\n\
   code surface d=3\n\
   gadget cell(a, b):\n\
  \  prepare |CCZ> -> ancilla[0]\n\
  \  measure Z data[a] Z ancilla[0] -> c[0]\n\
  \  measure Z data[b] Z ancilla[1] -> c[1]\n\
  \  measure X ancilla[2] -> c[2]\n\
  \  measure Z ancilla[0] -> c[4]\n\
  \  measure Z ancilla[1] -> c[5]\n\
   gadget chain(n):\n\
  \  for 0 <= i < n:\n\
  \    if i != 0:\n\
  \      cell(i, i + 1)\n\
  \    if i = 0:\n\
  \      measure Z data[0] -> c[7]\n\
   program[q: n + 1, c: 100]:\n\
  \  chain(n)\n"

let ranked =
  "params n\n\
   code surface d=3\n\
   gadget walk(d, a):\n\
  \  if d != 0:\n\
  \    measure Z data[a] -> c[3]\n\
  \    prepare |CCZ> -> ancilla[0]\n\
  \    measure Z data[a] Z ancilla[0] -> c[0]\n\
  \    measure Z data[a + 1] Z ancilla[1] -> c[1]\n\
  \    measure X ancilla[2] -> c[2]\n\
  \    measure Z ancilla[0] -> c[4]\n\
  \    measure Z ancilla[1] -> c[5]\n\
  \    walk(d - 1, a + 1)\n\
  \  if d = 0:\n\
  \    measure Z data[a] -> c[6]\n\
   program[q: n + 1, c: 100]:\n\
  \  walk(n, 0)\n"

let ahead =
  "params n\n\
   code surface d=3\n\
   gadget work(a):\n\
  \  for 0 <= i < 40:\n\
  \    measure Z data[a] -> c[i]\n\
   gadget cell(a, b):\n\
  \  prepare |CCZ> -> ancilla[0]\n\
  \  measure Z data[a] Z ancilla[0] -> c[0]\n\
  \  measure Z data[b] Z ancilla[1] -> c[1]\n\
  \  measure X ancilla[2] -> c[2]\n\
   gadget both(n):\n\
  \  work(n)\n\
  \  cell(n, n + 1)\n\
   program[q: n + 2, c: 100]:\n\
  \  both(n)\n"

let fixups =
  "params n\n\
   code surface d=3\n\
   gadget fix(a, b):\n\
  \  prepare |CCZ> -> ancilla[0]\n\
  \  measure Z data[a] Z ancilla[0] -> c[0]\n\
  \  measure Z data[b] Z ancilla[1] -> c[1]\n\
  \  measure X ancilla[2] -> c[2]\n\
  \  measure Z ancilla[0] -> c[3]\n\
  \  measure Z ancilla[1] -> c[4]\n\
  \  prepare |Y+> -> ancilla[3]\n\
  \  measure Z data[a] Z ancilla[3] -> c[5]\n\
  \  measure X ancilla[3] -> c[6]\n\
  \  prepare |Y+> -> ancilla[4]\n\
  \  measure Z data[b] Z ancilla[4] -> c[7]\n\
  \  measure X ancilla[4] -> c[8]\n\
   program[q: n + 2, c: 100]:\n\
  \  fix(n, n + 1)\n"

let base =
  [
    "derive-contracts";
    "pack-calls";
    "pipeline-loops";
    "pack-loops";
    "parallel-decode";
    "late-items";
    "peel-first";
    "unroll-small";
  ]

let lowered source =
  let r =
    Qec_lowering.compile_with Qec_lowering.Chain
      (Code.resolve ~declared:[] "surface" 3)
      (Qppm_parse.parse_file source)
  in
  r.Rules1.file

let strip text =
  String.concat "\n"
    (List.filter
       (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
       (String.split_on_char '\n' text))

module Str_subst = struct
  let replace_all (s : string) (a : string) (b : string) : string =
    let la = String.length a and buf = Buffer.create (String.length s) in
    let rec go i =
      if i >= String.length s then ()
      else if i + la <= String.length s && String.sub s i la = a then (
        Buffer.add_string buf b;
        go (i + la))
      else (
        Buffer.add_char buf s.[i];
        go (i + 1))
    in
    go 0;
    Buffer.contents buf
end

let extra = ref []

let compile ?(machine_text = machine_text) file =
  Parameter_point.point := Some [ ("n", 6) ];
  let machine = Sysc_machine.of_text machine_text in
  Sysc.compile ~maintain:false ~keep_ir:false ~opts:(base @ !extra)
    ~machine_inputs:(Machine_text.machine_inputs machine_text)
    ~machine ~spec_text:""
    (Qec_text_input.parse (strip (Qec_print.render file)))

let write path text =
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let render (out : Compile_output.output) =
  Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file

(* compile, write the listing for the VM when asked, and give the program's runtime *)
let run ?machine_text tag file =
  let out = match machine_text with Some m -> compile ~machine_text:m file | None -> compile file in
  let text = render out in
  (match Sys.getenv_opt "PF_OUT" with
  | Some d ->
      write (d ^ "/" ^ tag ^ ".sysprog") text;
      write (d ^ "/m.machine") (Option.value ~default:machine_text_default machine_text);
      write (d ^ "/p.inputs") "n=6\n"
  | None -> ());
  let rec find_runtime = function
    | l :: r :: _ when l = "spec program:" -> r
    | _ :: rest -> find_runtime rest
    | [] -> ""
  in
  let line = find_runtime (String.split_on_char '\n' text) in
  let key = "runtime: " in
  let runtime =
    let rec at i =
      if i + String.length key > String.length line then 0
      else if String.sub line i (String.length key) = key then i + String.length key
      else at (i + 1)
    in
    let a = at 0 in
    let b = String.index_from line a ' ' in
    int_of_string (String.sub line a (b - a))
  in
  Printf.printf "%-10s %d ns\n" tag runtime;
  (runtime, text)

let opt c v = c.Optional_passes.cell := v

let apply f =
  let f', dropped = Prefetch_magic.apply f in
  List.iter (fun (g, w) -> Printf.printf "dropped %s: %s\n" g w) dropped;
  f'

let lowered_q q =
  let r = Qec_lowering.compile_with Qec_lowering.Chain (Code.resolve ~declared:[] "surface" 3) q in
  r.Rules1.file

let requests v = opt Optional_passes.prefetch_requests v

let () =
  (* a chain of cells whose request is not their first statement *)
  let c = lowered source in
  requests false;
  let same = Qec_print.render (apply c) = Qec_print.render c in
  check "off: the pass leaves the file as it is" same;
  let t_off, _ = run "chain-off" c in
  requests true;
  let c' = apply c in
  check "the cell gets a clause"
    (List.exists
       (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = "cell" && g.Qec_ast.gmagic_in <> [])
       c'.Qec_ast.gadgets);
  check "the result passes the authoritative check" (Qec_magic_in.validate c' = Ok ());
  let t_req, _ = run "chain-req" c' in
  check "a request ahead shortens the chain" (t_req * 2 < t_off);
  extra := [ "magic-in-apart" ];
  let t_apart, listing = run "chain-apart" c' in
  check "the delivered blocks apart shorten it further" (t_apart < t_req);
  (* the factory budget binds: at one factory the trips' requests cannot overlap *)
  let t_one, _ = run ~machine_text:(machine_of ~factories:1) "chain-one" c' in
  check "one factory: a factory latency per trip" (t_one >= 5 * 135000);
  (* the rate evaluator on the same listing *)
  let rate factories =
    Factory_rate.evaluate ~machine:(Sysc_machine.of_text (machine_of ~factories)) ~point:[ ("n", 6) ] listing
  in
  let r8 = rate 8 and r2 = rate 2 in
  print_endline (Factory_rate.render r8);
  print_endline (Factory_rate.render r2);
  check "rate: six states counted" (r8.Factory_rate.states = 6.);
  check "rate: eight factories keep up" (r8.Factory_rate.verdict = "PASS");
  check "rate: two factories do not, and a buffer is named"
    (r2.Factory_rate.verdict = "FAIL" && r2.Factory_rate.buffer_states > 0.);
  (* a leading request behind a presence: the System stage already overlaps it, so the pass leaves it *)
  extra := [];
  let g = lowered guarded in
  requests false;
  let t_goff, _ = run "lead-off" g in
  requests true;
  let g' = apply g in
  check "a leading request is left to the pipeliner" (Qec_print.render g' = Qec_print.render g);
  (* a first cell after other work: requested a factory latency ahead of its call *)
  extra := [ "magic-in-apart" ];
  let a = lowered ahead in
  requests false;
  let t_aoff, _ = run "first-off" a in
  requests true;
  opt Optional_passes.prefetch_magic true;
  let a' = apply a in
  let t_aon, _ = run "first-on" a' in
  check "the first cell no longer waits" (t_aon + 100000 < t_aoff);
  extra := [ "magic-in-apart"; "late-requests" ];
  let t_alate, late = run "first-late" a' in
  check "late-requests keeps the runtime" (t_alate = t_aon);
  check "late-requests: the state arrives at its use, not 135 us early"
    (contains late "@155275 ns  ancilla[rv_anc + 1240:rv_anc + 1266] request_magic"
    && contains late "@290275 ns  call cell");
  extra := [ "magic-in-apart"; "late-requests"; "prompt-releases" ];
  let t_prompt, late_prompt = run "first-prompt" a' in
  check "late-requests under prompt-releases"
    (t_prompt = t_aon && contains late_prompt "@155275 ns  ancilla[rv_anc + 1240:rv_anc + 1266] request_magic");
  (* a leading request delivered by its caller in a loop: measured against the pipeliner's own overlap *)
  extra := [ "magic-in-apart" ];
  let g2 = apply g in
  let t_gmagic, _ = run "lead-magic" g2 in
  Printf.printf "leading request, delivered by the caller: %d ns against %d ns\n" t_gmagic t_goff;
  opt Optional_passes.prefetch_magic false;
  (* a recursive gadget *)
  extra := [ "magic-in-apart" ];
  let q = Qppm_parse.parse_file ranked in
  requests false;
  let t_rec, _ = run "rank-off" (lowered_q q) in
  Rank_copies.point := [ ("n", 6) ];
  let q', log = Rank_copies.apply q in
  List.iter print_endline log;
  check "seven copies, the original gone"
    (List.length q'.Qppm_ast.gadgets = 7
    && List.for_all (fun (g : Qppm_ast.gadget) -> g.Qppm_ast.gname <> "walk") q'.Qppm_ast.gadgets);
  let r = lowered_q q' in
  let t_copies, _ = run "rank-copies" r in
  check "the copies alone keep the runtime within 1%" (t_copies * 100 <= t_rec * 101);
  requests true;
  let r' = apply r in
  let t_rank, _ = run "rank-req" r' in
  check "a node's request overlaps its parent's work" (t_rank < t_copies);
  check "the leaf copy has no clause, the nodes have"
    (List.for_all
       (fun (g : Qec_ast.gadget) ->
         g.Qec_ast.gmagic_in <> []
         = (g.Qec_ast.gname <> "walk__r0" && g.Qec_ast.gname <> "walk__r6"
           && String.length g.Qec_ast.gname > 6
           && String.sub g.Qec_ast.gname 0 6 = "walk__")
         || (not (String.length g.Qec_ast.gname > 6 && String.sub g.Qec_ast.gname 0 6 = "walk__"))
         || g.Qec_ast.gname = "walk__r6")
       r'.Qec_ast.gadgets);
  (* a rank reached with two values stays recursive *)
  let two =
    Qppm_parse.parse_file (Str_subst.replace_all ranked "  walk(n, 0)\n" "  walk(n, 0)\n  walk(2, 0)\n")
  in
  let two', _ = Rank_copies.apply two in
  check "two calls with two literal ranks: copies, each call its own"
    (List.exists (fun (g : Qppm_ast.gadget) -> g.Qppm_ast.gname = "walk__r6") two'.Qppm_ast.gadgets
    && List.exists (fun (g : Qppm_ast.gadget) -> g.Qppm_ast.gname = "walk__r2") two'.Qppm_ast.gadgets);
  let looped =
    Qppm_parse.parse_file
      (Str_subst.replace_all ranked "  walk(n, 0)\n" "  for 0 <= j < n:\n    walk(j, 0)\n")
  in
  let looped', _ = Rank_copies.apply looped in
  check "a rank read from a loop index stays as it is"
    (List.exists (fun (g : Qppm_ast.gadget) -> g.Qppm_ast.gname = "walk") looped'.Qppm_ast.gadgets);
  (* fix-up ancillas: `prompt-releases` gives the freed factory blocks back before the fix-ups ask *)
  requests false;
  let peak text =
    let line =
      List.find (fun l -> contains l "qubits:" && contains l "runtime:") (String.split_on_char '\n' text)
    in
    let key = "qubits: " in
    let rec at i =
      if String.sub line i (String.length key) = key then i + String.length key else at (i + 1)
    in
    let a = at 0 in
    int_of_string (String.sub line a (String.index_from line a ' ' - a))
  in
  let spec_only text =
    let rec go = function
      | "spec program:" :: r :: _ -> "spec program:\n" ^ r
      | _ :: rest -> go rest
      | [] -> ""
    in
    go (String.split_on_char '\n' text)
  in
  let fx = lowered fixups in
  extra := [];
  let _, plain = run "fix-off" fx in
  extra := [ "prompt-releases" ];
  let _, prompt = run "fix-prompt" fx in
  check "prompt-releases: a lower peak for the fix-ups" (peak (spec_only prompt) < peak (spec_only plain));
  (* the straight-line check stays strict: a statement that touches the delivered band ends the delivery *)
  let header =
    "params  i, n\n\
     witness i=0, n=2\n\n\
     codes:\n\
    \  Surface [[1,1,1]]:\n\
    \    stab    X[0]\n\
    \    logX[0] X[0]\n\
    \    logZ[0] Z[0]\n\n"
  in
  let leaf =
    "gadget leaf[LogicData: 1, c: 2, ancilla: 0](a, rv_database, rv_ancillabase, rv_logicalancillabase, \
     rv_synbase, rv_recbase, Surface[1] LogicData, Surface[3*n + 3] LogicalAncilla) magic_in |CCZ> -> \
     LogicalAncilla[0,3):\n\
    \  frame Z[LogicData[rv_database][0]]\n"
  in
  let prog mid =
    header ^ leaf
    ^ "\n\
       program[LogicData: 1, c: 2, ancilla: 0] (Surface[1] LogicData, Surface[3*n + 3] LogicalAncilla):\n\
      \  alloc LogicalAncilla[0,3)\n\
      \  1 magic |CCZ> -> LogicalAncilla[0,3)\n" ^ mid
    ^ "  leaf(0, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n"
  in
  let verdict mid = Qec_magic_in.validate (Qec_text_input.parse (prog mid)) in
  check "a statement outside the band: still delivered"
    (verdict "  alloc LogicalAncilla[3,4)\n  measure Z[LogicalAncilla[3][0]] -> c[0,1)\n" = Ok ());
  check "a statement on the band: refused"
    (match verdict "  measure Z[LogicalAncilla[1][0]] -> c[0,1)\n" with Error _ -> true | Ok () -> false);
  if !fails > 0 then exit 1
