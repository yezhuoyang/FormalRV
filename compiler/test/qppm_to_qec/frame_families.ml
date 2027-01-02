(* Frame families (Pbc_frame ~families): Clifford frames carried as families over loop indices.  Each check runs a
   program and its rewrite on the state vector from random product inputs and compares the data state for every
   value of the records read afterwards. *)
open Formalrv_compile
open Gexpr
open Qppm_ast
module SV = Qppm_statevector

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what);
  flush stdout

let q ?(k = Z) i = { qubit = i; kind = k; reg = Q; sel = None }
let anc ?(k = Z) i = { qubit = i; kind = k; reg = Anc; sel = None }
let m i = { creg = M; cidx = i }

(* A quarter rotation exp(-i pi A / 4) as P6 emits it: a |Y+> ancilla, the joint read, the X read and its two
   corrections; [neg] adds the trailing frame of the inverse. *)
let quarter ?(neg = false) axis a r =
  seq_all
    ([
       PrepMagic (YPlus, a);
       MeasP (axis @ [ anc a ], m r);
       MeasP ([ anc ~k:X a ], m (Add (r, Lit 1)));
       Cond (m r, FrameP axis);
       Cond (m (Add (r, Lit 1)), FrameP axis);
     ]
    @ if neg then [ FrameP axis ] else [])

let file_of gadgets = { empty_file with gadgets }

(* the data state on [n] wires for each value of the records [observed], over [seeds] runs *)
let states ?(seeds = 200) ?(values = []) file body n observed =
  let table = Hashtbl.create 64 in
  for seed = 0 to seeds - 1 do
    let st = SV.create seed in
    let data = List.init n (fun i -> (Q, i)) in
    SV.seed_inputs st data;
    SV.run st file values body;
    let key =
      List.map (fun (c, k) -> Option.value (Hashtbl.find_opt st.SV.records (c, k)) ~default:false) observed
    in
    if not (Hashtbl.mem table key) then Hashtbl.replace table key (SV.reduced st data)
  done;
  table

let agree a b =
  let shared = ref 0 in
  let ok =
    Hashtbl.fold
      (fun k v acc ->
        match Hashtbl.find_opt b k with
        | Some w ->
            incr shared;
            acc && SV.close v w
        | None -> acc)
      a true
  in
  (ok, !shared)

let same_meaning ?values what n observed before after =
  let f = file_of [] in
  let ok, shared = agree (states ?values f before n observed) (states ?values f after n observed) in
  check (Printf.sprintf "%s (%d record values)" what shared) (ok && shared >= 1)

let v x = Var x
let ( +: ) a b = Add (a, b)

(* S = exp(-i pi Z / 4) and H = S Sx S on q[w], a CZ and a CNOT, each as P6's quarters at ancilla [a]
   (three slots) and records from [r] (six slots) *)
let s_gate w a r = quarter [ q w ] a r

let h_gate w a r =
  seq_all
    [
      quarter [ q w ] a r;
      quarter [ q ~k:X w ] (a +: Lit 1) (r +: Lit 2);
      quarter [ q w ] (a +: Lit 2) (r +: Lit 4);
    ]

let cz w1 w2 a r =
  seq_all
    [
      quarter [ q w1; q w2 ] a r;
      quarter ~neg:true [ q w1 ] (a +: Lit 1) (r +: Lit 2);
      quarter ~neg:true [ q w2 ] (a +: Lit 2) (r +: Lit 4);
    ]

let cnot c t a r =
  seq_all
    [
      quarter [ q c; q ~k:X t ] a r;
      quarter ~neg:true [ q c ] (a +: Lit 1) (r +: Lit 2);
      quarter ~neg:true [ q ~k:X t ] (a +: Lit 2) (r +: Lit 4);
    ]

let slot i k = Mul (Lit k, v i)

let rewrite ?(unroll = 0) ?(bounds = []) body =
  let out, r = Pbc_frame.apply_generated ~families:true ~unroll ~bounds body in
  (out, r)

(* whether a read into m[900 + ...] or m[950] reads a data factor of kind [k] *)
let rec reads k = function
  | App (a, b) | Ite (_, a, b) -> reads k a || reads k b
  | Cond (_, a) | CondNot (_, a) | ForRange (_, _, _, a) | ForRangeDown (_, _, a) -> reads k a
  | MeasP (fs, { cidx = Add (Lit 900, _) | Lit 950; _ }) -> List.exists (fun f -> f.reg = Q && f.kind = k) fs
  | _ -> false

(* the records [r0 .. r0 + n) of register m *)
let band r0 n = List.init n (fun j -> (M, r0 + j))

let () =
  (* the round-4 defect: a quarter on Z0 X1, then a Y read of q[0] *)
  let body =
    seq_all [ quarter [ q (Lit 0); q ~k:X (Lit 1) ] (Lit 0) (Lit 0); MeasP ([ q ~k:Y (Lit 0) ], m (Lit 9)) ]
  in
  let rewritten, _ = Pbc_frame.apply_generated body in
  same_meaning "Y read after a Z0 X1 quarter" 2 [ (M, 9) ] body rewritten;
  let gone p = Pbc_frame.data_quarters p in
  let loop i hi b = ForRange (i, Lit 0, hi, b) in
  let bounds = [ (Lit 1, v "n") ] in
  (* a family of S gates over a symbolic count, then X reads of the same wires: they read Y, and the S loop is gone
     until the body's exit *)
  let fam =
    seq_all
      [
        loop "i" (v "n") (s_gate (v "b" +: v "i") (Lit 100 +: slot "i" 3) (Lit 200 +: slot "i" 6));
        loop "j" (v "n") (MeasP ([ q ~k:X (v "b" +: v "j") ], m (Lit 900 +: v "j")));
      ]
  in
  let out, r = rewrite ~bounds fam in
  check "S family: one family, the X reads read Y"
    (r.Frame_quarters.families = 1 && reads Y out && not (reads X out));
  List.iter
    (fun n ->
      same_meaning
        ~values:[ ("n", n); ("b", 1) ]
        (Printf.sprintf "S family, X reads, n = %d" n)
        (n + 1) (band 900 n) fam out)
    [ 1; 2; 3 ];
  (* H gates: Z reads become X reads *)
  let hf =
    seq_all
      [
        loop "i" (v "n") (h_gate (v "b" +: v "i") (Lit 100 +: slot "i" 3) (Lit 200 +: slot "i" 6));
        loop "j" (v "n") (MeasP ([ q (v "b" +: v "j") ], m (Lit 900 +: v "j")));
      ]
  in
  let out, r = rewrite ~bounds hf in
  check "H family: one family, the Z reads read X" (r.families = 1 && reads X out && not (reads Z out));
  List.iter
    (fun n ->
      same_meaning
        ~values:[ ("n", n); ("b", 0) ]
        (Printf.sprintf "H family, Z reads, n = %d" n)
        n (band 900 n) hf out)
    [ 1; 2; 3 ];
  (* a read of a wire c the family may or may not hold is split three ways on c *)
  let sp =
    seq_all
      [
        loop "i" (v "n") (s_gate (v "b" +: v "i") (Lit 100 +: slot "i" 3) (Lit 200 +: slot "i" 6));
        MeasP ([ q ~k:X (v "c") ], m (Lit 950));
      ]
  in
  let out, r = rewrite ~bounds sp in
  check (Printf.sprintf "split: %d reads split on the wire" r.splits) (r.splits >= 1);
  List.iter
    (fun c ->
      same_meaning
        ~values:[ ("n", 2); ("b", 2); ("c", c) ]
        (Printf.sprintf "split read, c = %d" c)
        5
        [ (M, 950) ]
        sp out)
    [ 0; 1; 2; 3; 4 ];
  (* a CZ ladder: trips overlap but commute; X reads pick up Z on both neighbours *)
  let ladder =
    seq_all
      [
        loop "i"
          (Sub (v "n", Lit 1))
          (cz (v "i") (v "i" +: Lit 1) (Lit 100 +: slot "i" 3) (Lit 200 +: slot "i" 6));
        loop "j" (v "n") (MeasP ([ q ~k:X (v "j") ], m (Lit 900 +: v "j")));
      ]
  in
  let out, r = rewrite ~bounds:[ (Lit 2, v "n") ] ladder in
  check (Printf.sprintf "CZ ladder: one family, %d splits" r.splits) (r.families = 1);
  List.iter
    (fun n ->
      same_meaning
        ~values:[ ("n", n) ]
        (Printf.sprintf "CZ ladder, X reads, n = %d" n)
        n (band 900 n) ladder out)
    [ 2; 3; 4; 5; 6 ];
  (* a CNOT ladder does not commute trip with trip: no family; written out at a literal count, and executed at a
     symbolic one *)
  let cl hi =
    seq_all
      [
        loop "i" hi (cnot (v "i") (v "i" +: Lit 1) (Lit 100 +: slot "i" 3) (Lit 200 +: slot "i" 6));
        loop "j" (hi +: Lit 1) (MeasP ([ q ~k:X (v "j") ], m (Lit 900 +: v "j")));
      ]
  in
  let out, r = rewrite ~bounds (cl (Sub (v "n", Lit 1))) in
  check "CNOT ladder, symbolic count: no family" (r.families = 0 && gone out = gone (cl (Sub (v "n", Lit 1))));
  List.iter
    (fun n ->
      same_meaning
        ~values:[ ("n", n) ]
        (Printf.sprintf "CNOT ladder, symbolic, n = %d" n)
        n (band 900 n)
        (cl (Sub (v "n", Lit 1)))
        out)
    [ 2; 3; 4 ];
  List.iter
    (fun n ->
      let p = cl (Lit (n - 1)) in
      let out, r = rewrite ~unroll:64 p in
      (* one trip is a family of its own; more are written out *)
      check
        (Printf.sprintf "CNOT ladder, n = %d: %s, its reads conjugated" n
           (if n = 2 then "one family" else "written out"))
        ((if n = 2 then r.families = 1 else r.families = 0 && List.mem_assoc "loop written out" r.boundaries)
        && out <> p);
      same_meaning (Printf.sprintf "CNOT ladder, literal n = %d" n) n (band 900 n) p out)
    [ 2; 3; 4; 5; 6 ];
  (* a join whose arms leave different frames, selected on an index predicate *)
  let sel =
    seq_all
      [
        Ite
          ( PIsZero (Mod (v "k", Lit 2)),
            s_gate (Lit 0) (Lit 100) (Lit 200),
            h_gate (Lit 0) (Lit 110) (Lit 220) );
        MeasP ([ q ~k:X (Lit 0) ], m (Lit 950));
      ]
  in
  let out, r = rewrite sel in
  check
    (Printf.sprintf "index selection: %d selection, %d splits" r.selections r.splits)
    (r.selections = 1 && r.splits >= 1);
  List.iter
    (fun k ->
      same_meaning ~values:[ ("k", k) ] (Printf.sprintf "index selection, k = %d" k) 1 [ (M, 950) ] sel out)
    [ 0; 1 ];
  (* a join one of whose arms contradicts the facts keeps the other: in a loop over [0, 1), the arm k != 0 is gone *)
  let rec joins = function
    | Ite _ -> true
    | App (a, b) -> joins a || joins b
    | Cond (_, a) | CondNot (_, a) | ForRange (_, _, _, a) | ForRangeDown (_, _, a) -> joins a
    | _ -> false
  in
  let dead =
    loop "k" (Lit 1)
      (seq_all
         [
           s_gate (Lit 0) (Lit 100) (Lit 200);
           Ite
             ( PNonzero (v "k"),
               MeasP ([ q (Lit 0); q ~k:X (Lit 1) ], m (Lit 951)),
               MeasP ([ q ~k:X (Lit 0) ], m (Lit 950)) );
         ])
  in
  let out, _ = rewrite dead in
  check "a decided join keeps its live arm, read through the frame" ((not (joins out)) && reads Y out);
  same_meaning "a decided join" 2 [ (M, 950) ] dead out;
  (* a join on a measured record: the later read is a guarded pair *)
  let rs =
    seq_all
      [
        MeasP ([ q (Lit 1) ], m (Lit 940));
        Cond (m (Lit 940), s_gate (Lit 0) (Lit 100) (Lit 200));
        MeasP ([ q ~k:X (Lit 0) ], m (Lit 950));
      ]
  in
  let out, r = rewrite rs in
  check (Printf.sprintf "record selection: %d selection" r.selections) (r.selections = 1);
  same_meaning "record selection" 2 [ (M, 940); (M, 950) ] rs out;
  (* without the option nothing changes *)
  let off, _ = Pbc_frame.apply_generated fam in
  let off', _ = Pbc_frame.apply_generated ~families:false fam in
  check "families off: the same rewrite" (off = off')

(* ── across gadgets (Frame_contracts.across through the QPPM pass), T and CCZ under a frame, piecewise wires ── *)

let gadget name params body = { gname = name; gparams = params; gbody = body }

(* a T injection exp(-i pi A / 8) as an inline teleport: the joint read, the X read, its Pauli and its S fix-up *)
let t_inj axis a r =
  seq_all
    [
      PrepMagic (TState, a);
      MeasP (axis @ [ anc a ], m r);
      MeasP ([ anc ~k:X a ], m (r +: Lit 1));
      Cond (m (r +: Lit 1), FrameP axis);
      Cond (m r, quarter axis (a +: Lit 1) (r +: Lit 2));
    ]

(* a CCZ state consumed on three data wires: each Z couples a state qubit, each state qubit is read in X *)
let ccz_use w0 w1 w2 a r =
  seq_all
    ([ PrepMagic (CczState, a) ]
    @ List.concat
        (List.mapi
           (fun i w ->
             [
               MeasP ([ q w; anc (a +: Lit i) ], m (r +: Lit (2 * i)));
               MeasP ([ anc ~k:X (a +: Lit i) ], m (r +: Lit ((2 * i) + 1)));
             ])
           [ w0; w1; w2 ]))

let with_options f =
  let cells = Optional_passes.[ frame_families.cell; frame_contracts.cell; frame_entries.cell ] in
  List.iter (fun c -> c := true) cells;
  Fun.protect ~finally:(fun () -> List.iter (fun c -> c := false) cells) f

(* the program of [file] and of the pass's output on the state vector *)
let program_meaning ?values what n observed (file : qppm_file) =
  let r = with_options (fun () -> Clifford_frames.apply ~source:"" file) in
  let body (f : qppm_file) = Option.get f.prog_body in
  let ok, shared =
    agree (states ?values file (body file) n observed) (states ?values r.file (body r.file) n observed)
  in
  check
    (Printf.sprintf "%s (%d record values; exports %s; copies %s)" what shared
       (String.concat "," (List.map fst r.exports))
       (String.concat "," (List.map fst r.copies)))
    (ok && shared >= 1);
  r

(* With contracts the program drops its final frame (it changes no record).  Each program below undoes its own frame
   at the end (S then S dagger, H then H), so the frame dropped is the identity and the data states compare exactly. *)
let s_dag w a r = quarter ~neg:true [ q w ] a r

let () =
  let prog gadgets body = { (file_of gadgets) with prog_body = Some body } in
  (* a gadget leaves S on its wire; the caller reads X: the caller reads Y and the gadget materializes nothing *)
  let f =
    prog
      [ gadget "cell" [ "w" ] (s_gate (v "w") (Lit 100) (Lit 200)) ]
      (seq_all
         [
           Call ("cell", [ Lit 0 ], MapId);
           MeasP ([ q ~k:X (Lit 0) ], m (Lit 950));
           s_dag (Lit 0) (Lit 120) (Lit 240);
         ])
  in
  let r = program_meaning "contracts: an exported S read as Y by the caller" 1 [ (M, 950) ] f in
  check "contracts: cell exports" (List.mem_assoc "cell" r.exports && reads Y (Option.get r.file.prog_body));
  (* a frame entering a gadget that reads the wire: a copy reads Y *)
  let f =
    prog
      [ gadget "meas" [ "w" ] (MeasP ([ q ~k:X (v "w") ], m (Lit 950))) ]
      (seq_all
         [
           s_gate (Lit 0) (Lit 100) (Lit 200);
           Call ("meas", [ Lit 0 ], MapId);
           s_dag (Lit 0) (Lit 120) (Lit 240);
         ])
  in
  let r = program_meaning "entries: a frame entering a reading gadget" 1 [ (M, 950) ] f in
  check "entries: one copy" (List.length r.copies = 1);
  (* a family entering a gadget, keyed by the family pulled back to its formals *)
  let f =
    prog
      [
        gadget "readAll" [ "k" ]
          (ForRange ("j", Lit 0, v "k", MeasP ([ q ~k:X (v "j") ], m (Lit 900 +: v "j"))));
      ]
      (seq_all
         [
           ForRange ("i", Lit 0, v "n", s_gate (v "i") (Lit 100 +: slot "i" 3) (Lit 200 +: slot "i" 6));
           Call ("readAll", [ v "n" ], MapId);
           ForRange ("i", Lit 0, v "n", s_dag (v "i") (Lit 400 +: slot "i" 3) (Lit 500 +: slot "i" 6));
         ])
  in
  List.iter
    (fun n ->
      let r =
        program_meaning
          ~values:[ ("n", n) ]
          (Printf.sprintf "entries: a family entering a gadget, n = %d" n)
          n (band 900 n) f
      in
      check
        (Printf.sprintf "entries: the family's copy, n = %d" n)
        (List.mem_assoc "readAll__frame1" r.copies))
    [ 1; 2; 3 ];
  (* a T injection under an H frame is the rotation about H Z H = X: its joint read is on X *)
  let body =
    seq_all
      [
        h_gate (Lit 0) (Lit 100) (Lit 200);
        t_inj [ q (Lit 0) ] (Lit 110) (Lit 220);
        MeasP ([ q ~k:X (Lit 0) ], m (Lit 950));
      ]
  in
  let out, _ = rewrite body in
  same_meaning "a T injection under H" 1 [ (M, 950); (M, 220); (M, 221) ] body out;
  let rec reads_joint k = function
    | App (a, b) | Ite (_, a, b) -> reads_joint k a || reads_joint k b
    | Cond (_, a) | CondNot (_, a) -> reads_joint k a
    | MeasP (fs, { cidx = Lit 220; _ }) -> List.exists (fun f -> f.reg = Q && f.kind = k) fs
    | _ -> false
  in
  check "a T injection under H: the joint read is on X" (reads_joint X out);
  (* the same through a helper gadget: the copy measures the conjugated product *)
  let f =
    prog
      [ gadget "tHelper" [ "w" ] (t_inj [ q (v "w") ] (Lit 110) (Lit 220)) ]
      (seq_all
         [
           h_gate (Lit 0) (Lit 100) (Lit 200);
           Call ("tHelper", [ Lit 0 ], MapId);
           MeasP ([ q ~k:X (Lit 0) ], m (Lit 950));
           h_gate (Lit 0) (Lit 130) (Lit 260);
         ])
  in
  let r = program_meaning "a T helper under H" 1 [ (M, 950); (M, 220); (M, 221) ] f in
  check "a T helper under H: a copy" (List.mem_assoc "tHelper__frame1" r.copies);
  (* a CCZ consumption under an H frame on one of its wires: three commuting products, one conjugated *)
  let body =
    seq_all
      [
        h_gate (Lit 0) (Lit 100) (Lit 200);
        ccz_use (Lit 0) (Lit 1) (Lit 2) (Lit 110) (Lit 300);
        MeasP ([ q ~k:X (Lit 0) ], m (Lit 950));
      ]
  in
  let out, _ = rewrite body in
  (* every record: the state qubits' X reads carry no correction here, so the data state depends on them *)
  same_meaning "a CCZ consumption under H" 3
    [ (M, 950); (M, 300); (M, 301); (M, 302); (M, 303); (M, 304); (M, 305) ]
    body out;
  (* a loop whose wire k + 3 (k / 3) is affine on two pieces: split, each piece a family *)
  let w k = v k +: Mul (Lit 3, Div (v k, Lit 3)) in
  let pw =
    seq_all
      [
        ForRange ("k", Lit 0, Lit 6, s_gate (w "k") (Lit 100 +: slot "k" 3) (Lit 200 +: slot "k" 6));
        ForRange ("j", Lit 0, Lit 6, MeasP ([ q ~k:X (w "j") ], m (Lit 900 +: v "j")));
      ]
  in
  let out, r = Pbc_frame.apply_generated ~families:true pw in
  check
    (Printf.sprintf "piecewise: split, %d families" r.families)
    (List.mem_assoc "loop split by piece" r.boundaries && r.families >= 2 && reads Y out);
  same_meaning "piecewise wires" 9 (band 900 6) pw out

let () =
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
