(* The round-block check (L2b) and a block that every trip of a loop requests again.

   A round call is exempt from routes when the unit holds its window as one encoded block, and no
   operation that may give ancillas back meets the window while it is held: apart in space, or
   after the call's end, or over before the block's request.  For an operation of an earlier trip
   only the last can hold when the trips use the same ancillas, and L2b compared the operation's
   end with a literal bound of the request's start (`in_sequence`).  In a unit whose times all
   start with one symbolic term (a loop of n trips runs first: every later time is 1100*n + ...)
   that bound is 0 and nothing is proved.  The times are now also compared as printed, where the
   common term cancels (Gidney2025's `tailAfterPrimes`: a call of `powerProduct` in an earlier
   trip, before the trip's blocks).

   The program: n single-qubit preparations, then three trips that each allocate one logical
   ancilla, prepare |0> on it (three rounds through the round helper) and give it back.  The
   compiler gives each trip its own addresses (33*i + n), which space alone separates; the control
   rewrites the loop to use the first trip's addresses in every trip. *)
open Formalrv_compile
open Sys_ast

let check label ok =
  if not ok then (
    Printf.printf "FAIL round blocks, trips: %s\n" label;
    exit 1)

let qec =
  String.concat "\n"
    [
      "params  n";
      "witness n=2";
      "";
      "codes:";
      "  Surface [[9,1,3]]:";
      "    stab    X[1]X[2]";
      "    stab    X[0]X[1]X[3]X[4]";
      "    stab    X[4]X[5]X[7]X[8]";
      "    stab    X[6]X[7]";
      "    stab    Z[0]Z[3]";
      "    stab    Z[1]Z[2]Z[4]Z[5]";
      "    stab    Z[3]Z[4]Z[6]Z[7]";
      "    stab    Z[5]Z[8]";
      "    logX[0] X[0]X[3]X[6]";
      "    logZ[0] Z[0]Z[1]Z[2]";
      "";
      "program[LogicData: 0, c: 0, ancilla: 9] (Surface[0] LogicData, Surface[1] LogicalAncilla):";
      "  for 0 <= w < n:";
      "    alloc ancilla[0,1)";
      "    prepare |+> -> ancilla[0,1)";
      "  for 0 <= i < 3:";
      "    alloc LogicalAncilla[0,1)";
      "    prepare |0> -> LogicalAncilla[0,1)";
      "";
    ]

let machine =
  String.concat ""
    [
      "machine { qubits: 64 total, factories: 0 total, max_parallel_gates: 16 total, decoders: 2 total, ";
      "classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 32 \
       qubits/us, ";
      "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 \
       ns, ";
      "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n";
    ]

let round =
  "  resource { qubits: 64 total, runtime: 10000000 ns, gates: 16 total, factories: 0 total, decoders: 2 \
   total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 32 \
   qubits/us }\n"

let spec_text =
  String.concat ""
    [
      "spec surfaceRound:\n";
      round;
      "spec surfaceRoundLogicalAncilla:\n";
      round;
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 64 total, runtime_min: 1 ns, runtime: 100000000 ns }\n";
    ]

(* the loop over [v], with its body and its period rewritten *)
let rec in_loop (v : string) (f : Gexpr.idx -> prog -> Gexpr.idx * prog) : prog -> prog = function
  | ForRange (v', lo, hi, per, b) when v' = v ->
      let per, b = f per b in
      ForRange (v', lo, hi, per, b)
  | ForRange (v', lo, hi, per, b) -> ForRange (v', lo, hi, per, in_loop v f b)
  | Seq (a, b) -> Seq (in_loop v f a, in_loop v f b)
  | Guard (bs, b) -> Guard (bs, in_loop v f b)
  | GuardNot (bs, b) -> GuardNot (bs, in_loop v f b)
  | Case (sel, arms) -> Case (sel, List.map (fun (k, b) -> (k, in_loop v f b)) arms)
  | (Skip | Op _ | Call _) as p -> p

let () =
  let q = Qec_text_input.parse qec in
  let m = Sysc_machine.of_text machine in
  let out = Sysc.compile ~maintain:true ~keep_ir:false ~opts:[ "local-rounds" ] ~machine:m ~spec_text q in
  let code = List.hd q.Qec_ast.codes in
  let judge (f : sys_file) = Round_blocks.round_blocks ~machine:m ~code q f in
  let held (b : Round_blocks.round_block_counts) =
    b.Round_blocks.rb_unproved = [] && b.Round_blocks.rb_held = 1
  in
  let file = out.Compile_output.file in
  check "as compiled (a trip's block at 33*i + n), the round call is on a held block" (held (judge file));
  let period = ref 0 in
  let same_block per =
    {
      file with
      body =
        in_loop "i"
          (fun p b ->
            (period := match Gexpr.fold p with Gexpr.Lit k -> k | _ -> 0);
            ( (match per with Some k -> Gexpr.Lit k | None -> p),
              map_indices (Gexpr.subst_idx [ ("i", Gexpr.Lit 0) ]) b ))
          file.body;
    }
  in
  let reused = same_block None in
  check "the listing has the loop over i, at a literal period" (!period > 0);
  check "the rewritten loop is another listing" (reused.body <> file.body);
  check "every trip on the first trip's block: the trip before gave it back before this trip's request"
    (held (judge reused));
  (* controls: the same block at a period inside which the trip before still holds it *)
  check "one trip's period less 2100 ns (the block is given back 2000 ns before the trip ends): not proved"
    (not (held (judge (same_block (Some (!period - 2100))))));
  check "at half the period: not proved" (not (held (judge (same_block (Some (!period / 2))))));
  (* The kept judgement (Round_blocks.round_blocks_or_kept).  The compile judges the listing before
     its contract block is derived and keeps that judgement for the finished listing when both read
     the same: kept for a listing that differs only in what L2b does not read, made again for one
     that differs in the addresses of a round call or in a period. *)
  let has l s =
    let n = String.length s in
    let rec go i = i + n <= String.length l && (String.sub l i n = s || go (i + 1)) in
    go 0
  in
  check "the compile kept its early judgement of this listing, and its report says so"
    (List.exists
       (fun l -> has l "L2 round blocks: 1 calls" && has l "judged before the contract block was derived")
       out.Compile_output.report);
  let reads g = Round_blocks.round_blocks_reads ~machine:m ~code q g in
  let again ?kept g = Round_blocks.round_blocks_or_kept ?kept ~machine:m ~code q g in
  let b = judge file in
  (match reads file with
  | None -> check "the listing has a digest" false
  | Some d ->
      check "no kept judgement: the check runs" (snd (again file) = `Judged);
      check "the same listing: the judgement is kept" (again ~kept:(d, b) file = (b, `Kept));
      check "another machine block and contract block, which L2b does not read: kept"
        (again ~kept:(d, b) { file with mhdr = []; mblock = []; sblock = [] } = (b, `Kept));
      check "the round call at other addresses (every trip on the first trip's block): judged again"
        (reads reused <> Some d && again ~kept:(d, b) reused = (judge reused, `Judged));
      let overlapping = same_block (Some (!period / 2)) in
      let b', how = again ~kept:(d, b) overlapping in
      check "a loop at half its period is judged again, and not proved: the kept judgement is not handed over"
        (reads overlapping <> Some d && how = `Judged && not (held b')));
  print_endline
    "round blocks, trips: a block every trip requests again is proved held when the trip before gave it back \
     first, the unit's times starting with a symbolic term; trips that overlap on it are not; the judgement \
     made before the contract block is kept for a listing that reads the same and made again for one that \
     does not"
