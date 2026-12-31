(* `cover-overlap` (`Sysc_cover_overlap`; docs/design/COVER_ACCESS_PROPOSAL.md, E): two covering blocks
   that face one data qubit are not alive at once in the schedule the staged compiler writes.

     cover_overlap PREPARE_QEC QEC_SYS_STAGED

   The commands are run as a user runs them, on small sources laid out over one block of the toy
   code of `cover_lowering` (logical X rows 0 and 4 share data qubit 7; rows 0 and 2 share none) and
   two repetition blocks:

   - two covers on rows that share no qubit, under the packing options of the LDPC-cat listing: both
     are requested at the unit's start, they are alive together, and the compile is accepted;
   - two covers on rows 0 and 4, one after the other (`late-items`: the second is requested when it
     is used): accepted.  In the basic schedule the second is requested while the first is read, and
     the compile is refused; so it is under the packing options, where both are requested at the
     unit's start.  The refusals name the unit, the two statements, their lifetimes and the qubit;
   - rows 0 and 4 in two trips of a loop, the row not a number in the trip: accepted;
   - an accepted compile writes the listing it writes without the option, byte for byte, and a
     refused one writes none;
   - the sources of `cover_lowering`, the family form at each of its table words, under the packing
     options: accepted.

   What the lowering and the packers do not write is built by hand, a unit as P4 leaves it and its
   schedule: trips of a loop that overlap, a callee's cover inside the caller's, two calls at once,
   the alternatives of a `case`, a guard, two rows that are not numbers on one block and on two, a
   release after the readout, times that are not numbers, a loop whose range is not a number, and
   the refusals of what the check does not decide (a schedule in another order, a declared step, a
   unit that calls itself, a cover handed to a gadget, a stored block, addresses not told apart).

   Two shapes of the full-size LDPC-cat listing, by hand:
   - a decode in the scheduler's two forms (the plain one and the one with an input phase, each under
     its presence, for a width that is not a number): read as the unit's one decode where the two
     loops hold the same records, rounds and start and their counts are the scheduler's at the
     machine's threshold; accepted between two covers one after the other, refused on two covers
     alive together, and two operations (refused, the schedule in another order) where the records,
     the counts or the threshold differ or no threshold is given;
   - a cover whose end reads the trip count of a callee's loop: bounded where the count is a minimum
     written with presences with an arm that is a number (accepted; refused, naming the bound, where
     the bound does not suffice), undecided where it has no bound or is a choice on another
     condition. *)
open Formalrv_compile
open Sysc_ir
open Test_support
module S = Sys_ast

let checked = ref 0

let check label condition =
  if not condition then (
    Printf.printf "FAIL cover overlap: %s\n" label;
    exit 1);
  incr checked
(* ---- the commands ---- *)

let catalog =
  {|codes:
  RepCat3 [[3,1,3]]:
    stab    Z[0]Z[1]
    stab    Z[1]Z[2]
    logX[0] X[0]X[1]X[2]
    logZ[0] Z[0]
  CatLDPC11 [[11,6,2]]:
    stab    Z[1]Z[3]Z[6]
    stab    Z[0]Z[2]Z[4]Z[7]
    stab    Z[1]Z[5]Z[8]
    stab    Z[0]Z[9]
    stab    Z[2]Z[10]
    logX[0] X[0]X[7]X[9]
    logX[1] X[3]X[6]
    logX[2] X[1]X[6]X[8]
    logX[3] X[4]X[7]
    logX[4] X[2]X[7]X[10]
    logX[5] X[5]X[8]
    logZ[0] Z[0]
    logZ[1] Z[3]
    logZ[2] Z[1]
    logZ[3] Z[4]
    logZ[4] Z[2]
    logZ[5] Z[5]
|}

let layout = "Data CatLDPC11 d=2 wires=[0,6)\nAux RepCat3 d=3 wires=[6,8)\n"

let machine =
  String.concat "\n"
    [
      "machine { qubits: 50000 total, decoders: 1000 total, factories: 4 total, classical_data_bandwidth: \
       1000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, \
       max_parallel_gates: 25000 total, decoder_bandwidth: 100000 bits/us, gate1q_ns: 25 ns, gate2q_ns: 100 \
       ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, decoder_latency_ns: 9450 ns, \
       magic_state_latency_ns: 21000 ns, pauli_frame_update_ns: 40 ns, decoder_window_rounds: 10 total }";
      "spec factory:";
      "  resource { output_qubits: 3 total, workspace_qubits: 153 total, latency: 7000 ns, gates: 100 total, \
       decoders: 1 total, classical_data_bandwidth: 100 bits/us, qubit_routing_bandwidth: 3 qubits/us }";
      "spec factory_y:";
      "  resource { output_qubits: 3 total, workspace_qubits: 153 total, latency: 7000 ns, gates: 100 total, \
       decoders: 1 total, classical_data_bandwidth: 100 bits/us, qubit_routing_bandwidth: 3 qubits/us }";
      "spec inputs.maintenance@CatLDPC11:";
      "  resource { blocks: 1 total }";
      "spec inputs.maintenance@RepCat3:";
      "  resource { blocks: 2 total, logical_ancilla: 1 total }";
      "";
    ]

(* wires 0 .. 5 on the block, wires 6 and 7 on the repetition blocks *)
let source body = "code RepCat3 d=3\n\nprogram toy[q: 8, c: 2]:\n" ^ body

let sources =
  [
    ("apart", source "  CX(6, 0)\n  CX(7, 2)\n");
    ("shared", source "  CX(6, 0)\n  CX(7, 4)\n");
    ("trips", source "  for 0 ≤ i < 2:\n    CX(6, 4*i)\n") (* the sources of `cover_lowering` *);
    ("onto", source "  CX(6, 0)\n");
    ("inside", source "  CX(1, 3)\n");
    ("pair", source "  CX(6, 0)\n  CX(6, 4)\n");
    ("loop", source "  for 0 ≤ i < 2:\n    CX(6, 2*i)\n");
    ("read", source "  H(2)\n\n  measure 2 ↦ c[0]\n  when c[0]:\n    X(2)\n");
    ( "fan",
      "code RepCat3 d=3\n\n\
       arrays  T\n\n\
       program toy[q: 8, c: 2]:\n\
      \  for 0 ≤ j < 3:\n\
      \    if (T[0] >> j) % 2 = 1:\n\
      \      CX(6, 2*j)\n" );
  ]

let form stem = if stem = "pair" then Pass_select.TofOff else Pass_select.TofAndOpen
let basic = "colour-rounds,layered-rounds,derive-contracts,cat-gates"

(* the staged options of the LDPC-cat listing (COVER_ACCESS_PROPOSAL, section 11) *)
let packed =
  "pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,layered-rounds,factory-holds,derive-contracts,cat-gates,cat-rotations-outside,pack-loops,case-windows,min-arms"

let commands prepare staged =
  with_directory (fun directory ->
      let file name = Filename.concat directory name in
      let invoke command arguments =
        let code, text = run_program ~log:(file "command.log") command arguments in
        (code = 0, text)
      in
      Artifact_io.write_file (file "toy.codes") catalog;
      Artifact_io.write_file (file "toy.layout") layout;
      Artifact_io.write_file (file "toy.machine") machine;
      Artifact_io.write_file (file "empty.inputs") "";
      let lower ?(fanout = false) stem out =
        let ok, log =
          invoke prepare
            ([
               file (stem ^ ".qppm");
               "--code";
               "RepCat3";
               "--distance";
               "3";
               "--codes-from";
               file "toy.codes";
               "--layout";
               file "toy.layout";
               "--opt";
               "read-frames";
               "--opt";
               "reset-read";
               "--opt";
               "reset-read-linear";
               "--opt";
               "fuse-cx-pair";
               "--opt";
               "fuse-cx";
               "--opt";
               "cover-gates";
             ]
            @ (if fanout then [ "--opt"; "cover-fanout" ] else [])
            @ [ "-o"; file out ])
        in
        if not ok then (
          Printf.printf "FAIL cover overlap: prepare_qec on %s:\n%s\n" stem log;
          exit 1)
      in
      List.iter
        (fun (stem, text) ->
          Artifact_io.write_file (file (stem ^ ".prog")) text;
          Pass_select.tof_form := form stem;
          Fun.protect
            ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff)
            (fun () ->
              Artifact_io.write_file (file (stem ^ ".qppm")) (Progc.compile_path (file (stem ^ ".prog"))));
          lower stem (stem ^ ".qec"))
        sources;
      lower ~fanout:true "fan" "family.qec";
      (* the staged compiler on a stage: whether it wrote a listing, its log, the listing *)
      let compile ?(point = "empty.inputs") stem options =
        let target = file (stem ^ ".sysprog") in
        if Sys.file_exists target then Sys.remove target;
        let ok, log =
          invoke staged
            [
              file (stem ^ ".qec");
              "--machine";
              file "toy.machine";
              "--maintenance";
              "background";
              "--point";
              file point;
              "--opt";
              options;
              "-o";
              target;
            ]
        in
        (ok, log, if Sys.file_exists target then Some (Artifact_io.read_file target) else None)
      in
      (* accepted with the option, and the listing is the one written without it *)
      let accepted ?point label stem options =
        let ok, log, listing = compile ?point stem (options ^ ",cover-overlap") in
        if not ok then (
          Printf.printf "FAIL cover overlap: %s: the staged compiler refused:\n%s\n" label log;
          exit 1);
        let plain_ok, _, plain = compile ?point stem options in
        check
          (label ^ ": the listing is the one written without the option, byte for byte")
          (plain_ok && listing <> None && listing = plain);
        (log, Option.get listing)
      in
      let refused label stem options (message : string) =
        let ok, log, listing = compile stem (options ^ ",cover-overlap") in
        check (label ^ ": refused") (not ok);
        if not (contains log message) then (
          Printf.printf "FAIL cover overlap: %s: the refusal is not the expected one:\n%s\n" label log;
          exit 1);
        incr checked;
        check (label ^ ": no listing is written") (listing = None);
        let plain_ok, _, _ = compile stem options in
        check (label ^ ": the same compile without the option is accepted") plain_ok
      in
      let first = "the cover of `transversal CX LogicalAncilla[0] X[Data[0][0]]`"
      and second = "the cover of `transversal CX LogicalAncilla[1] X[Data[0][4]]`" in
      (* (a) rows that share no qubit, alive together *)
      (let log, listing = accepted "rows 0 and 2, packed" "apart" packed in
       check "rows 0 and 2, packed: the two covers are requested at the unit's start"
         (contains listing "  @0 ns  request_ancilla  count=3  patch  ancilla[0:2]\n"
         && contains listing "  @0 ns  request_ancilla  count=3  patch  ancilla[32:34]\n");
       check "rows 0 and 2, packed: two covers alive together, on different qubits"
         (contains log "cover-overlap: 2 covers in 1 units"
         && contains log "1 pairs alive together face different qubits"));
      (* (b) rows that share a qubit, one after the other *)
      (let log, _ = accepted "rows 0 and 4, one after the other" "shared" (basic ^ ",late-items") in
       check "rows 0 and 4, one after the other: two covers, never alive together"
         (contains log "cover-overlap: 2 covers in 1 units" && contains log "0 pairs alive together"));
      refused "rows 0 and 4, the second requested while the first is read" "shared" basic
        (Printf.sprintf
           "staged compilation refused: cover-overlap refused: program: %s is alive from 0 ns to 25325 ns \
            and %s from 24775 ns to 59890 ns: both face data[7]\n"
           first second);
      (* (c) rows that share a qubit, alive together *)
      refused "rows 0 and 4, packed" "shared" packed
        (Printf.sprintf
           "staged compilation refused: cover-overlap refused: program: %s is alive from 0 ns to 6125 ns and \
            %s from 0 ns to 16365 ns: both face data[7]\n"
           first second);
      (* rows 0 and 4 in two trips of a loop: a trip's cover ends before the next trip starts *)
      List.iter
        (fun (name, options) ->
          let log, listing = accepted ("rows 0 and 4 in two trips, " ^ name) "trips" options in
          check
            ("rows 0 and 4 in two trips, " ^ name ^ ": one cover a trip, through the helper")
            (contains log "cover-overlap: 1 covers in 1 units"
            && contains listing "call coverLayerX__CatLDPC11(4*i%6, "))
        [ ("basic", basic); ("packed", packed) ];
      (* (e) the sources of `cover_lowering` under the packing options *)
      List.iter
        (fun stem -> ignore (accepted (stem ^ ", packed") stem packed))
        [ "onto"; "inside"; "pair"; "loop"; "read" ];
      (* the family form and the same CNOTs one cover each, at every table word: one listing, accepted *)
      List.iter
        (fun stem ->
          let _, all = accepted (stem ^ ", every word") stem packed in
          for word = 0 to 7 do
            let point = Printf.sprintf "word%d.inputs" word in
            Artifact_io.write_file (file point) (Printf.sprintf "T=[%d]\n" word);
            let ok, _, listing = compile ~point stem (packed ^ ",cover-overlap") in
            check
              (Printf.sprintf "%s at the word %d, packed: accepted, the listing of every word" stem word)
              (ok && listing = Some all)
          done)
        [ "fan"; "family" ])

(* ---- units and schedules built by hand ---- *)

let lit n = Gexpr.Lit n
let var x = Gexpr.Var x
let ( +! ) a b = Gexpr.Add (a, b)
let measure_ns = 550

(* A cover of the group [g]: its qubits at ancilla[base ..], one over each data qubit of [over]; requested
   at [t], its layer at t + 250, read at [read], released when the readout ends.  The statements of the
   unit after P4 and the operations of its schedule, in one order. *)
let cover (g : string) ~(base : Gexpr.idx) ~(over : Gexpr.idx list) ~(t : int) ~(read : int) :
    prog list * S.prog list =
  let w = List.length over in
  let q i = QG (g, lit i) and a i = S.site_at S.RAnc (Gexpr.fold (base +! lit i)) in
  let whole = S.site_block S.RAnc base (lit w) in
  ( [ Def (g, lit w, GPhys); Op (Req g) ]
    @ List.mapi (fun i d -> Op (G2 ("CNOT", q i, QD d))) over
    @ List.init w (fun i -> Op (Meas (S.BX, q i, BQ (Rec, lit i, lit 1))))
    @ [ Op (Rel g) ],
    [ S.Op (S.mk ~at:(lit t) ~sites:[ whole ] (S.RequestAncilla (lit w))) ]
    @ List.mapi
        (fun i d -> S.Op (S.mk ~at:(lit (t + 250)) ~sites:[ a i; S.site_at S.RData d ] (S.Gate2q "CNOT")))
        over
    @ List.init w (fun i -> S.Op (S.mk ~at:(lit read) ~sites:[ a i ] (S.Measure S.BX)))
    @ [ S.Op (S.mk ~at:(lit (read + measure_ns)) ~sites:[ whole ] (S.ReleaseAncilla (lit w))) ] )

(* A cover laid over a row that is not a number: its layer is a call of the helper `coverLayerX__T`. *)
let helper = "coverLayerX__T"

let helper_unit : unit_ =
  {
    uname = helper;
    uformals = [ "sel"; "cw"; "dbase" ];
    uprogram = false;
    ubody =
      Cases
        ( var "sel",
          List.map
            (fun (j, sites) ->
              ( j,
                seq_all
                  (List.mapi
                     (fun i s -> Op (G2 ("CNOT", QP (var "cw" +! lit i), QD (var "dbase" +! lit s))))
                     sites) ))
            [ (0, [ 0; 7; 9 ]); (1, [ 3; 6 ]) ] );
  }

let dispatched (g : string) ~(base : Gexpr.idx) ~(block : int) ~(t : int) ~(read : int) :
    prog list * S.prog list =
  let w = 3 in
  let whole = S.site_block S.RAnc base (lit w) in
  ( [ Def (g, lit w, GPhys); Op (Req g); Call (helper, [ var "j"; var (Expand_env.base_var g); lit block ]) ]
    @ List.init w (fun i -> Op (Meas (S.BX, QG (g, lit i), BQ (Rec, lit i, lit 1))))
    @ [ Op (Rel g) ],
    [
      S.Op (S.mk ~at:(lit t) ~sites:[ whole ] (S.RequestAncilla (lit w)));
      S.Call (helper, [ var "j"; base; lit block ], lit (t + 250));
    ]
    @ List.init w (fun i ->
          S.Op (S.mk ~at:(lit read) ~sites:[ S.site_at S.RAnc (Gexpr.fold (base +! lit i)) ] (S.Measure S.BX)))
    @ [ S.Op (S.mk ~at:(lit (read + measure_ns)) ~sites:[ whole ] (S.ReleaseAncilla (lit w))) ] )

let unit_ ?(formals = []) name (body : prog list) : unit_ =
  { uname = name; uformals = formals; ubody = seq_all body; uprogram = name = "program" }

(* the check on units (callees first), each with its schedule; [covers]: unit, group, statement *)
let verdict ?(stored = []) ?decode_fit (covers : (string * string * string) list)
    (units : (unit_ * S.prog list) list) : (unit, string) result =
  Sysc_cover_overlap.reset ();
  Expand_env.cover_groups :=
    List.map (fun (u, g, s) -> (u, Some g, s)) covers @ List.map (fun (u, s) -> (u, None, s)) stored;
  Fun.protect
    ~finally:(fun () -> Expand_env.cover_groups := [])
    (fun () ->
      match
        Sysc_cover_overlap.check ~measure_ns ?decode_fit
          (Sysc_cover_overlap.roles (List.map fst units))
          (List.map (fun ((u : unit_), body) -> (u.uname, u.uformals, S.seq_all body)) units)
      with
      | () -> Ok ()
      | exception Sysc_cover_overlap.Overlap m -> Error m)

let accepted label v = check (label ^ ": accepted") (v = Ok ())

let refused label v (message : string) =
  match v with
  | Error m when m = message -> incr checked
  | Error m ->
      Printf.printf "FAIL cover overlap: %s: refused with\n  %s\nnot\n  %s\n" label m message;
      exit 1
  | Ok () ->
      Printf.printf "FAIL cover overlap: %s: accepted\n" label;
      exit 1

let by_hand () =
  let row0 = [ lit 0; lit 7; lit 9 ] and row4 = [ lit 2; lit 7; lit 10 ] and row2 = [ lit 1; lit 6; lit 8 ] in
  (* the two shapes of the commands above, by hand *)
  (let a, sa = cover "p1" ~base:(lit 0) ~over:row0 ~t:0 ~read:2000
   and b, sb = cover "p2" ~base:(lit 3) ~over:row4 ~t:2550 ~read:5000
   and c, sc = cover "p2" ~base:(lit 3) ~over:row4 ~t:2549 ~read:5000
   and d, sd = cover "p2" ~base:(lit 3) ~over:row2 ~t:0 ~read:5000 in
   let covers = [ ("program", "p1", "A"); ("program", "p2", "B") ] in
   accepted "a cover requested when the other's readout ends"
     (verdict covers [ (unit_ "program" (a @ b), sa @ sb) ]);
   refused "a cover requested a nanosecond before the other's readout ends"
     (verdict covers [ (unit_ "program" (a @ c), sa @ sc) ])
     "program: the cover of `A` is alive from 0 ns to 2550 ns and the cover of `B` from 2549 ns to 5550 ns: \
      both face data[7]";
   accepted "two covers alive together on rows that share no qubit"
     (verdict covers [ (unit_ "program" (a @ d), sa @ sd) ]);
   check "and the pair is counted" (!Sysc_cover_overlap.together = 1 && !Sysc_cover_overlap.covers = 2));
  (* the lifetime ends at the readout when every qubit is read, whatever the release: a release moved
     later (as `late-items` moves it) does not hold the cover *)
  (let a, sa = cover "p1" ~base:(lit 0) ~over:row0 ~t:0 ~read:2000
   and b, sb = cover "p2" ~base:(lit 3) ~over:row4 ~t:2550 ~read:5000 in
   let late =
     List.map
       (function S.Op ({ S.kind = S.ReleaseAncilla _; _ } as o) -> S.Op { o with S.at = lit 9000 } | x -> x)
       sa
   in
   let covers = [ ("program", "p1", "A"); ("program", "p2", "B") ] in
   accepted "a release after the readout does not prolong the cover"
     (verdict covers [ (unit_ "program" (a @ b), late @ sb) ]);
   (* one qubit not read: the cover lives to its release *)
   let unread = List.filter (function Op (Meas (_, QG (_, Gexpr.Lit 2), _)) -> false | _ -> true) a
   and unread_s =
     List.filter
       (function
         | S.Op { S.kind = S.Measure _; sites = [ { S.sidx = Gexpr.Lit 2; _ } ]; _ } -> false | _ -> true)
       late
   in
   refused "a cover with a qubit that is not read lives to its release"
     (verdict covers [ (unit_ "program" (unread @ b), unread_s @ sb) ])
     "program: the cover of `A` is alive from 0 ns to 9000 ns and the cover of `B` from 2550 ns to 5550 ns: \
      both face data[7]");
  (* trips of a loop: the cover of a trip against the next trip's *)
  (let body, sbody = cover "p1" ~base:(Gexpr.Mul (lit 3, var "v")) ~over:row0 ~t:0 ~read:2000 in
   let loop per =
     ( unit_ "program" [ For ("v", lit 0, lit 3, seq_all body) ],
       [ S.ForRange ("v", lit 0, lit 3, per, S.seq_all sbody) ] )
   in
   let covers = [ ("program", "p1", "A") ] in
   accepted "trips a cover's life apart" (verdict covers [ loop (lit 2550) ]);
   refused "trips that overlap"
     (verdict covers [ loop (lit 1000) ])
     "program: in the loop over v, a trip every 1000 ns, the cover of `A` is alive from 0 ns to 2550 ns and \
      the cover of `A` of the next trip from 1000 ns: both face data[0]";
   refused "trips with a declared step"
     (verdict covers [ loop (Gexpr.Mul (lit 3000, var "v")) ])
     "program: the trips of the loop over v have a declared step, and the cover of `A` is in it: the covers \
      of two trips are not compared";
   (* after the loop: from the first trip's start to the last trip's end *)
   let after t =
     let b, sb = cover "p2" ~base:(lit 20) ~over:row4 ~t ~read:(t + 2000) in
     ( unit_ "program" (For ("v", lit 0, lit 3, seq_all body) :: b),
       S.ForRange ("v", lit 0, lit 3, lit 3000, S.seq_all sbody) :: sb )
   in
   let covers = [ ("program", "p1", "A"); ("program", "p2", "B") ] in
   accepted "a cover after the last trip's" (verdict covers [ after 8550 ]);
   refused "a cover during the last trip's"
     (verdict covers [ after 8549 ])
     "program: the cover of `B` is alive from 8549 ns to 11099 ns and the cover of `A` from 0 ns to 8550 ns: \
      both face data[7]");
  (* a callee's cover and the caller's *)
  (let inner, sinner = cover "p1" ~base:(var "rv_anc") ~over:[ var "d"; var "d" +! lit 7 ] ~t:0 ~read:2000 in
   let callee = (unit_ ~formals:[ "d"; "rv_anc" ] "g" inner, sinner) in
   let caller block at =
     let own, sown = cover "p1" ~base:(lit 0) ~over:[ lit 7; lit 9 ] ~t:0 ~read:5000 in
     ( unit_ "program" (own @ [ Call ("g", [ lit block; lit 10 ]) ]),
       sown @ [ S.Call ("g", [ lit block; lit 10 ], lit at) ] )
   in
   let covers = [ ("g", "p1", "inner"); ("program", "p1", "own") ] in
   refused "a callee's cover inside the caller's, on one qubit"
     (verdict covers [ callee; caller 0 1000 ])
     "program: the cover of `own` is alive from 0 ns to 5550 ns and the cover of `inner` in g from 1000 ns \
      to 3550 ns: both face data[7]";
   accepted "a callee's cover inside the caller's, on another block"
     (verdict covers [ callee; caller 11 1000 ]);
   accepted "a callee's cover after the caller's" (verdict covers [ callee; caller 0 5550 ]);
   (* two calls of the gadget at once, on one block *)
   let twice at =
     ( unit_ "program" [ Call ("g", [ lit 0; lit 10 ]); Call ("g", [ lit 0; lit 20 ]) ],
       [ S.Call ("g", [ lit 0; lit 10 ], lit 0); S.Call ("g", [ lit 0; lit 20 ], lit at) ] )
   in
   refused "two calls at once"
     (verdict [ ("g", "p1", "inner") ] [ callee; twice 100 ])
     "program: the cover of `inner` in g is alive from 0 ns to 2550 ns and the cover of `inner` in g from \
      100 ns to 2650 ns: both face data[0]";
   accepted "two calls one after the other" (verdict [ ("g", "p1", "inner") ] [ callee; twice 2550 ]);
   (* a unit that calls itself *)
   refused "a unit that calls itself"
     (verdict
        [ ("g", "p1", "inner") ]
        [
          ( unit_ ~formals:[ "d"; "rv_anc" ] "g" (inner @ [ Call ("g", [ var "d"; var "rv_anc" +! lit 2 ]) ]),
            sinner @ [ S.Call ("g", [ var "d"; var "rv_anc" +! lit 2 ], lit 3000) ] );
        ])
     "g: it calls itself and the cover of `inner` is alive in it: the covers of two of its levels are not \
      compared");
  (* the alternatives of a `case` exclude each other; a guard's body is taken *)
  (let a, sa = cover "p1" ~base:(lit 0) ~over:row0 ~t:0 ~read:2000
   and b, sb = cover "p2" ~base:(lit 0) ~over:row4 ~t:0 ~read:2000
   and c, sc = cover "p3" ~base:(lit 3) ~over:row4 ~t:0 ~read:2000 in
   let covers = [ ("program", "p1", "A"); ("program", "p2", "B"); ("program", "p3", "C") ] in
   accepted "two alternatives of a case"
     (verdict covers
        [
          ( unit_ "program" [ Cases (var "s", [ (0, seq_all a); (1, seq_all b) ]) ],
            [ S.Case (var "s", [ (0, S.seq_all sa); (1, S.seq_all sb) ]) ] );
        ]);
   refused "an alternative of a case and a cover beside it"
     (verdict covers
        [
          ( unit_ "program" (Cases (var "s", [ (0, seq_all a); (1, seq_all b) ]) :: c),
            S.Case (var "s", [ (0, S.seq_all sa); (1, S.seq_all sb) ]) :: sc );
        ])
     "program: the cover of `C` is alive from 0 ns to 2550 ns and the cover of `A` from 0 ns to 2550 ns: \
      both face data[7]";
   let band = BQ (Rec, lit 9, lit 1) and sband = { S.rreg = S.CRec; rbase = lit 9; rlen = lit 1 } in
   refused "a cover under a guard and a cover beside it"
     (verdict covers
        [ (unit_ "program" (Guard ([ band ], seq_all a) :: c), S.Guard ([ sband ], S.seq_all sa) :: sc) ])
     "program: the cover of `C` is alive from 0 ns to 2550 ns and the cover of `A` from 0 ns to 2550 ns: \
      both face data[7]");
  (* rows that are not numbers: every row of the code *)
  (let two block at =
     let a, sa = dispatched "p1" ~base:(lit 0) ~block:0 ~t:0 ~read:2000
     and b, sb = dispatched "p2" ~base:(lit 3) ~block ~t:at ~read:(at + 2000) in
     [ (helper_unit, []); (unit_ ~formals:[ "j" ] "u" (a @ b), sa @ sb) ]
   in
   let covers = [ ("u", "p1", "A"); ("u", "p2", "B") ] in
   refused "two rows that are not numbers, on one block, at once"
     (verdict covers (two 0 100))
     "u: the cover of `A` is alive from 0 ns to 2550 ns and the cover of `B` from 100 ns to 2650 ns: both \
      face data[0]";
   accepted "two rows that are not numbers, one after the other" (verdict covers (two 0 2550));
   accepted "two rows that are not numbers, on two blocks, at once" (verdict covers (two 11 100));
   (* blocks whose addresses are not told apart *)
   let a, sa = dispatched "p1" ~base:(lit 0) ~block:0 ~t:0 ~read:2000 in
   let b, sb = cover "p2" ~base:(lit 3) ~over:[ var "b" +! lit 7 ] ~t:100 ~read:2100 in
   refused "a block at an address that is not a number"
     (verdict covers [ (helper_unit, []); (unit_ ~formals:[ "j"; "b" ] "u" (a @ b), sa @ sb) ])
     "u: the cover of `A` is alive from 0 ns to 2550 ns and the cover of `B` from 100 ns to 2650 ns: they \
      are not shown to face different qubits (data[0] and data[b + 7] are not told apart)");
  (* times that are not numbers: ordered where the provers order them *)
  (let a, sa = cover "p1" ~base:(lit 0) ~over:row0 ~t:0 ~read:2000
   and b, sb = cover "p2" ~base:(lit 3) ~over:row4 ~t:0 ~read:2000 in
   let from t = List.map (function S.Op o -> S.Op { o with S.at = Gexpr.fold (t +! o.S.at) } | x -> x) sb in
   let covers = [ ("u", "p1", "A"); ("u", "p2", "B") ] and u = unit_ ~formals:[ "t" ] "u" (a @ b) in
   accepted "a start that is not a number, after the other's end at every value"
     (verdict covers [ (u, sa @ from (var "t" +! lit 2550)) ]);
   refused "a start that is not a number"
     (verdict covers [ (u, sa @ from (var "t")) ])
     "u: the cover of `A` is alive from 0 ns to 2550 ns and the cover of `B` from t ns to t + 2550 ns, times \
      the check does not order: both face data[7]";
   (* a loop whose range is not a number: its trips are a period apart, and the rows that read its index
      are any qubit to a cover beside the loop *)
   let body, sbody = cover "p1" ~base:(Gexpr.Mul (lit 3, var "v")) ~over:[ var "v" ] ~t:0 ~read:2000 in
   let beside t =
     let c, sc = cover "p2" ~base:(var "rv_anc") ~over:row4 ~t ~read:(t + 2000) in
     ( unit_ ~formals:[ "n"; "rv_anc" ] "u" (For ("v", lit 0, var "n", seq_all body) :: c),
       S.ForRange ("v", lit 0, var "n", lit 3000, S.seq_all sbody)
       :: List.map
            (function
              | S.Op o -> S.Op { o with S.at = Gexpr.fold (Gexpr.Mul (lit 3000, var "n") +! o.S.at) } | x -> x)
            sc )
   in
   accepted "a cover after a loop whose range is not a number" (verdict covers [ beside 0 ]);
   let c, sc = cover "p2" ~base:(var "rv_anc") ~over:row4 ~t:100 ~read:2100 in
   refused "a cover beside a loop whose range is not a number"
     (verdict covers
        [
          ( unit_ ~formals:[ "n"; "rv_anc" ] "u" (For ("v", lit 0, var "n", seq_all body) :: c),
            S.ForRange ("v", lit 0, var "n", lit 3000, S.seq_all sbody) :: sc );
        ])
     "u: the cover of `B` is alive from 100 ns to 2650 ns and the cover of `A` from 0 ns to (n - 1)*3000 + \
      2550 ns: they are not shown to face different qubits (their qubits read the index of the loop over v, \
      whose range is not a number)");
  (* a decode in P6's two forms: a decode whose width is not a number and may pass the widest band that fits
     the decoder's latency ([fit] bits) is listed twice, the plain form and the form with an input phase, each
     under its presence; the unit has it once *)
  (let fit = 34 in
   let width = Gexpr.Mul (lit 40, var "w") in
   let pres e = Gexpr.Sub (lit 1, Gexpr.Sub (lit 1, e)) in
   let band base = { S.rreg = S.CSyn; rbase = lit base; rlen = width } in
   let small = Gexpr.fold (Gexpr.Mul (Gexpr.fold (pres width), pres (Gexpr.Sub (lit (fit + 1), width))))
   and big = Gexpr.fold (pres (Gexpr.Sub (width, lit fit))) in
   let plain base = S.Op (S.mk ~at:(lit 2600) ~reads:[ band base ] (S.DecodeSyndrome (lit 2)))
   and wide base =
     S.Op (S.mk ~at:(lit 2600) ~reads:[ band base ] (S.DecodeSyndromeInput (lit 2, Gexpr.Mul (lit 3, width))))
   in
   let two_forms ?(second = 100) ?(count = small) () =
     [
       S.ForRange ("rv_present1", lit 0, count, lit 9450, plain 100);
       S.ForRange ("rv_present2", lit 0, big, lit 12000, wide second);
     ]
   in
   let a, sa = cover "p1" ~base:(lit 0) ~over:row0 ~t:0 ~read:2000 in
   let decode = [ Op (Decode (lit 2, [ BA (Syn, lit 100, width) ], None)) ] in
   let unit_of b = unit_ ~formals:[ "w" ] "program" (a @ decode @ b) in
   let covers = [ ("program", "p1", "A"); ("program", "p2", "B") ] in
   let later, slater = cover "p2" ~base:(lit 3) ~over:row4 ~t:2550 ~read:5000
   and during, sduring = cover "p2" ~base:(lit 3) ~over:row4 ~t:2549 ~read:5000 in
   accepted "a decode listed in its two forms between two covers, one after the other"
     (verdict ~decode_fit:fit covers [ (unit_of later, sa @ two_forms () @ slater) ]);
   check "and both covers are placed" (!Sysc_cover_overlap.covers = 2);
   refused "the same with the second cover requested while the first is read"
     (verdict ~decode_fit:fit covers [ (unit_of during, sa @ two_forms () @ sduring) ])
     "program: the cover of `A` is alive from 0 ns to 2550 ns and the cover of `B` from 2549 ns to 5550 ns: \
      both face data[7]";
   refused "two decodes of other records are two operations"
     (verdict ~decode_fit:fit covers [ (unit_of later, sa @ two_forms ~second:300 () @ slater) ])
     "program: the schedule does not list the unit's operations in the unit's order (operation 9): the check \
      cannot place its covers";
   refused "two decodes whose counts are not the two forms' are two operations"
     (verdict ~decode_fit:fit covers
        [ (unit_of later, sa @ two_forms ~count:(Gexpr.fold (pres width)) () @ slater) ])
     "program: the schedule does not list the unit's operations in the unit's order (operation 9): the check \
      cannot place its covers";
   refused "the two forms at another threshold than the machine's are two operations"
     (verdict ~decode_fit:(fit + 1) covers [ (unit_of later, sa @ two_forms () @ slater) ])
     "program: the schedule does not list the unit's operations in the unit's order (operation 9): the check \
      cannot place its covers";
   refused "and so are they where no threshold is given"
     (verdict covers [ (unit_of later, sa @ two_forms () @ slater) ])
     "program: the schedule does not list the unit's operations in the unit's order (operation 9): the check \
      cannot place its covers");
  (* a cover whose end reads a trip count: a callee's loop of `n` trips, a cover a trip, called with the lesser
     of 2 and m written with presences, `[m - 2 >= 1]*2 + [m - 2 = 0]*m` *)
  (let body, sbody = cover "p1" ~base:(var "rv_anc") ~over:row0 ~t:0 ~read:2000 in
   let callee =
     ( unit_ ~formals:[ "n"; "rv_anc" ] "cascade" [ For ("u", lit 0, var "n", seq_all body) ],
       [ S.ForRange ("u", lit 0, var "n", lit 3000, S.seq_all sbody) ] )
   in
   let x = Gexpr.Sub (var "m", lit 2) in
   let lesser =
     Gexpr.Add
       ( Gexpr.Mul (Gexpr.Sub (lit 1, Gexpr.Sub (lit 1, Gexpr.Sub (lit 1, x))), var "m"),
         Gexpr.Mul (lit 2, Gexpr.Sub (lit 1, Gexpr.Sub (lit 1, x))) )
   in
   let caller count at =
     let b, sb = cover "p2" ~base:(lit 40) ~over:row4 ~t:at ~read:(at + 2000) in
     ( unit_ ~formals:[ "m" ] "program" (Call ("cascade", [ count; lit 10 ]) :: b),
       S.Call ("cascade", [ count; lit 10 ], lit 0) :: sb )
   in
   let covers = [ ("cascade", "p1", "A"); ("program", "p2", "B") ] in
   accepted "a cover after a callee's loop of at most two trips: the count is a minimum with the arm 2"
     (verdict covers [ callee; caller lesser 5550 ]);
   refused "a cover a nanosecond before the second trip's cover ends: the refusal names the bound"
     (verdict covers [ callee; caller lesser 5549 ])
     "program: the cover of `B` is alive from 5549 ns to 8099 ns and the cover of `A` in cascade from 0 ns \
      to ((1 - (1 - (1 - (m - 2))))*m + (1 - (1 - (m - 2)))*2 - 1)*3000 + 2550 ns, times the check does not \
      order: both face data[7]; with `(1 - (1 - (1 - (m - 2))))*m + (1 - (1 - (m - 2)))*2` at most 2, the \
      cover of `A` in cascade ends by 5550 ns";
   refused "a trip count with no bound stays undecided"
     (verdict covers [ callee; caller (var "m") 5550 ])
     "program: the cover of `B` is alive from 5550 ns to 8100 ns and the cover of `A` in cascade from 0 ns \
      to (m - 1)*3000 + 2550 ns, times the check does not order: both face data[7]";
   (* a sum of two presences that is no minimum (x is not b - a) is no bound *)
   let other =
     Gexpr.Add
       ( Gexpr.Mul (Gexpr.Sub (lit 1, Gexpr.Sub (lit 1, Gexpr.Sub (lit 1, var "k"))), var "m"),
         Gexpr.Mul (lit 2, Gexpr.Sub (lit 1, Gexpr.Sub (lit 1, var "k"))) )
   in
   check "a choice between 2 and m on another condition is not taken at 2"
     (match verdict covers [ callee; caller other 5550 ] with
     | Error m -> contains m "times the check does not order" && not (contains m "at most")
     | Ok () -> false));
  (* what the check does not decide *)
  let a, sa = cover "p1" ~base:(lit 0) ~over:row0 ~t:0 ~read:2000 in
  let covers = [ ("program", "p1", "A") ] in
  let swapped = match sa with x :: y :: rest -> y :: x :: rest | l -> l in
  refused "a schedule in another order"
    (verdict covers [ (unit_ "program" a, swapped) ])
    "program: the schedule does not list the unit's operations in the unit's order (operation 0): the check \
     cannot place its covers";
  let elsewhere =
    List.map
      (function
        | S.Op ({ S.kind = S.Measure _; sites = [ ({ S.sidx = Gexpr.Lit 1; _ } as s) ]; _ } as o) ->
            S.Op { o with S.sites = [ { s with S.sidx = lit 40 } ] }
        | x -> x)
      sa
  in
  refused "a readout of another qubit in the cover's place"
    (verdict covers [ (unit_ "program" a, elsewhere) ])
    "program: the schedule does not list the unit's operations in the unit's order (the readout of the cover \
     of `A` names other qubits): the check cannot place its covers";
  refused "a schedule with an operation less"
    (verdict covers [ (unit_ "program" a, List.filteri (fun i _ -> i < 7) sa) ])
    "program: the schedule lists 7 operations and the unit has 8: the check cannot place its covers";
  refused "a cover handed to a gadget"
    (verdict covers
       [
         (unit_ ~formals:[ "x" ] "other" [], []);
         ( unit_ "program" (a @ [ Call ("other", [ var (Expand_env.base_var "p1") ]) ]),
           sa @ [ S.Call ("other", [ lit 0 ], lit 0) ] );
       ])
    "program: the cover of `A` is handed to other: a cover is followed in the unit that prepares it";
  refused "a stored block as a cover"
    (verdict ~stored:[ ("program", "S") ] [] [ (unit_ "program" [], []) ])
    "program: `S` lays a stored block over the rows: a cover the check follows is a block its unit prepares \
     and reads"

let () =
  let prepare, staged =
    match Sys.argv with
    | [| _; p; s |] -> (p, s)
    | _ ->
        prerr_endline "usage: cover_overlap PREPARE_QEC QEC_SYS_STAGED";
        exit 2
  in
  by_hand ();
  commands prepare staged;
  Printf.printf
    "cover overlap: %d checks (covers that face one qubit alive together are refused, covers on different \
     qubits and covers one after the other are accepted, an accepted listing is unchanged, the sources of \
     cover_lowering pass under the packing options, a decode in its two forms is one operation, a trip count \
     that is a minimum is bounded, and what the check does not decide is refused)\n"
    !checked
