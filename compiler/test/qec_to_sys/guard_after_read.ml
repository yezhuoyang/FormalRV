(* A guarded block is decided by the classical read of its selector: the listing prints the read,
   `SEL -> pauli_frame_update`, and then `when SEL:`.  The read takes the machine's
   `pauli_frame_update_ns`, and the body runs when it has ended.

   `pack-loops` places a guard as one item, by the footprint of its body.  That item did not wait for the
   read (soundness finding S15; F67 in docs/design/QEC_TO_SYS_PASSES.md; the VM's rule is in
   docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md, "Guards"):

   - a body that is free when its selector is decoded started with the read (first program below);
   - a read that `late-items` moves towards the end of its unit ended after the body had begun (second
     program: the body's qubit is busy 1,000 ns longer than the decode).

   A guard that waits for its read is the read and then the body.  Under `pipeline-loops` a trip follows the
   trip before it by what their conflicts need, and the read conflicts with nothing: a loop of guards on one
   qubit (third program) would run a trip every body's length, each read inside the body before it, trips
   that overlap by one read.  The period counts a guard from its read.

   The control reads the compiled listing: every guard has its read beside it, and no instruction of its
   body starts before that read ends.

   A negated selector of a body that is not frames only (the outcome-0 branch) is
   the negated guard `when ¬SEL:` after the read of its own bands; beside positive selectors it sits inside
   their guard, which has its own read. *)
open Formalrv_compile
open Sys_ast
open Test_support

let check label ok =
  if not ok then (
    Printf.printf "FAIL guard after read: %s\n" label;
    exit 1)

let frame_ns = 100

(* one merge whose two check records select a preparation on the merge's own ancilla; `tail` is what follows
   the split *)
let qec (tail : string list) =
  String.concat "\n"
    ([
       "params  n";
       "witness n=2";
       "";
       "codes:";
       "  Surface [[1,1,1]]:";
       "    logX[0] X[0]";
       "    logZ[0] Z[0]";
       "  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) \
        blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
        ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
        check_prepare=|+> check_read=X split=Z";
       "";
       "gadget refresh[LogicData: 1, c: 2, ancilla: 3](n, rv_database, rv_ancillabase, \
        rv_logicalancillabase, rv_synbase, rv_recbase, Surface[1] LogicData, Surface[n] LogicalAncilla):";
       "  alloc ancilla[0,1)";
       "  prepare |+> -> ancilla[0,1)";
       "  alloc ancilla[1,3)";
       "  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database][0]] with ancilla[0,1) checks \
        ancilla[1,3) -> c[0,2) commuting=proved";
       "  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)";
       "  decode rounds=1 syndrome[0,0)";
       "  decode rounds=1 c[0,2)";
       "  Z[LogicData[rv_database][0]] = split LogicDataMerged0";
     ]
    @ tail
    @ [
        "";
        "program[LogicData: 1, c: 2, ancilla: 3] (Surface[1] LogicData, Surface[n] LogicalAncilla):";
        "  refresh(n, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)";
        "";
      ])

let guard = [ "  when c[0,2):"; "    prepare |+> -> ancilla[0,1)" ]
let ready = qec guard
let held = qec ([ "  for 0 <= j < 20:"; "    prepare |+> -> ancilla[0,1)" ] @ guard)
let looped = qec [ "  for 0 <= j < 4:"; "    when c[0,2):"; "      prepare |+> -> ancilla[0,1)" ]
let negated = qec [ "  when \xc2\xacc[0,2):"; "    prepare |+> -> ancilla[0,1)" ]
let mixed = qec [ "  when c[0,1), \xc2\xacc[1,2):"; "    prepare |+> -> ancilla[0,1)" ]

let machine =
  String.concat ""
    [
      "machine { qubits: 32 total, factories: 0 total, max_parallel_gates: 4 total, decoders: 2 total, ";
      "classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 4 \
       qubits/us, ";
      "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 \
       ns, ";
      "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n";
    ]

let spec_text =
  String.concat ""
    [
      "spec refresh:\n";
      "  resource { qubits: 32 total, runtime: 1000000 ns, gates: 4 total, factories: 0 total, decoders: 2 \
       total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: \
       4 qubits/us }\n";
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 32 total, runtime_min: 1 ns, runtime: 1000000 ns }\n";
    ]

let compile (text : string) (opts : string list) : sys_file =
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine) ~spec_text
     (Qec_text_input.parse text))
    .Compile_output.file

let lit label (e : Gexpr.idx) : int =
  match Gexpr.fold e with
  | Gexpr.Lit n -> n
  | _ ->
      Printf.printf "FAIL guard after read: %s: a time is not a literal\n" label;
      exit 1

let rec flat : prog -> prog list = function Seq (a, b) -> flat a @ flat b | p -> [ p ]

(* the first trip's start of every instruction and call *)
let rec starts label : prog -> int list = function
  | Skip -> []
  | Op o -> [ lit label o.at ]
  | Seq (a, b) -> starts label a @ starts label b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> starts label b
  | Call (_, _, at) -> [ lit label at ]
  | Case (_, arms) -> List.concat_map (fun (_, b) -> starts label b) arms

(* (read's start, body's first start) of every guard, with its read among the statements beside it *)
let rec guards label (p : prog) : (int * int) list =
  let items = flat p in
  List.concat_map
    (function
      | Guard (bands, body) | GuardNot (bands, body) ->
          let reads =
            List.filter_map
              (function
                | Op { kind = PauliFrameUpdate; sites = []; reads; at; _ } when reads = bands ->
                    Some (lit label at)
                | _ -> None)
              items
          in
          check (label ^ ": a guard has one read of its selector beside it") (List.length reads = 1);
          let body_starts = starts label body in
          check (label ^ ": a guard's body has an instruction") (body_starts <> []);
          (List.hd reads, List.fold_left min max_int body_starts) :: guards label body
      | ForRange (_, _, _, _, b) -> guards label b
      | Case (_, arms) -> List.concat_map (fun (_, b) -> guards label b) arms
      | _ -> [])
    items

let guards_of label (f : sys_file) : (int * int) list =
  List.concat_map (fun (g : gadget) -> guards (label ^ ", " ^ g.gname) g.gbody) f.gadgets
  @ guards label f.body

(* the guards outermost first: [true] for a negated one *)
let rec kinds : prog -> bool list = function
  | Guard (_, b) -> false :: kinds b
  | GuardNot (_, b) -> true :: kinds b
  | Seq (a, b) -> kinds a @ kinds b
  | ForRange (_, _, _, _, b) -> kinds b
  | Case (_, arms) -> List.concat_map (fun (_, b) -> kinds b) arms
  | Skip | Op _ | Call _ -> []

let kinds_of (f : sys_file) = List.concat_map (fun (g : gadget) -> kinds g.gbody) f.gadgets @ kinds f.body

(* the period of the loop over [v] *)
let period label (v : string) (f : sys_file) : int =
  let rec go : prog -> int list = function
    | ForRange (v', _, _, p, b) -> (if v' = v then [ lit label p ] else []) @ go b
    | Seq (a, b) -> go a @ go b
    | Guard (_, b) | GuardNot (_, b) -> go b
    | Case (_, arms) -> List.concat_map (fun (_, b) -> go b) arms
    | Skip | Op _ | Call _ -> []
  in
  match List.concat_map (fun (g : gadget) -> go g.gbody) f.gadgets @ go f.body with
  | [ p ] -> p
  | _ ->
      Printf.printf "FAIL guard after read: %s: the listing has not one loop over `%s`\n" label v;
      exit 1

let () =
  let sets =
    [
      [];
      [ "late-items" ];
      [ "pack-loops" ];
      [ "pack-loops"; "late-items" ];
      [ "pack-loops"; "late-items"; "pipeline-loops" ];
      [ "pack-loops"; "late-items"; "pack-calls"; "peel-first"; "trip-clocks" ];
    ]
  in
  List.iter
    (fun (name, text) ->
      List.iter
        (fun opts ->
          let label = Printf.sprintf "%s under [%s]" name (String.concat "," opts) in
          let gs = guards_of label (compile text opts) in
          check (label ^ ": the listing has the program's guard") (List.length gs = 1);
          List.iter
            (fun (read, body) ->
              if body < read + frame_ns then (
                Printf.printf
                  "FAIL guard after read: %s: the read starts at %d ns and takes %d ns; the body starts at \
                   %d ns\n"
                  label read frame_ns body;
                exit 1))
            gs)
        sets)
    [
      ("the body is free at the decode", ready);
      ("the body is held past the decode", held);
      ("a loop of guards", looped);
    ];
  (* the two schedules the defect showed in: the guard waits for its read, and the read stays before its guard *)
  check "a packed guard whose body is free at the decode starts when the read ends"
    (guards_of "ready" (compile ready [ "pack-loops" ]) = [ (5800, 5900) ]);
  check "a late read ends when its packed guard starts"
    (guards_of "held" (compile held [ "pack-loops"; "late-items" ]) = [ (6700, 6800) ]);
  (* a trip is its read (100 ns) and its body (100 ns); at the body's 100 ns each read ran inside the body before *)
  let piped = compile looped [ "pack-loops"; "late-items"; "pipeline-loops" ] in
  check "a loop of guards on one qubit: each trip's guard waits for its read"
    (guards_of "looped" piped = [ (5800, 5900) ]);
  check "and a trip follows the trip before it by the read and the body" (period "looped" "j" piped = 200);
  List.iter
    (fun opts ->
      let after_reads gs = List.for_all (fun (read, body) -> body >= read + frame_ns) gs in
      let label = Printf.sprintf "a negated guard under [%s]" (String.concat "," opts) in
      let f = compile negated opts in
      check (label ^ ": the listing has one negated guard") (kinds_of f = [ true ]);
      check (label ^ ": its body starts when its read has ended") (after_reads (guards_of label f));
      let label = Printf.sprintf "a mixed guard under [%s]" (String.concat "," opts) in
      let f = compile mixed opts in
      check (label ^ ": the negated guard is inside the positive one") (kinds_of f = [ false; true ]);
      let gs = guards_of label f in
      check (label ^ ": each guard starts when its own read has ended") (List.length gs = 2 && after_reads gs))
    sets;
  check "the listing prints a negated guard with the .qec's negation sign"
    (contains (Sys_render.render (compile negated [])) "when \xc2\xacc[");
  print_endline
    "guard after read: under every option set a guard's body starts when the read of its selector has ended, \
     packed or not; a read placed late stays before its guard; a loop's period counts a guard from its read; \
     a negated guard, alone or inside a positive one, waits for the read of its own bands"
