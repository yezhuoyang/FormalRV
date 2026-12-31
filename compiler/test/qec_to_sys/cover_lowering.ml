(* `cover-gates` (docs/design/COVER_ACCESS_PROPOSAL.md): the lowering of a source onto a block with
   several logical qubits whose logical X rows are reached through covering blocks.

     cover_lowering PREPARE_QEC QEC_SYS_STAGED

   The commands are run as a user runs them, on small sources laid out over one block of a toy
   code of the LDPC-cat family (six logical qubits, a logical Z of weight one and a logical X of
   weight two or three) and one repetition block.

   The encoded stage of each source is run at the logical level on the stabilizer simulator, every
   logical qubit in a Bell pair with a reference qubit and every outcome a symbol, so one run
   covers every branch: a CNOT from the repetition block onto a qubit of the block, a CNOT inside
   the block, two CNOTs from one control (one covering block over the product of two rows that
   share a qubit), a loop of CNOTs whose target row is not a number in the loop, an X readout
   that returns its qubit to |0>, and a row of CNOTs a table word selects (`cover-fanout`: one
   covering block over the union of the rows, at every value of the word).  The Bell pairs end as the source's gates leave them.  Controls:
   without the frames of the lowering the pairs do not, and without `cover-gates` the same sources
   are lowered with no covering block.

   The staged compiler lists each stage in the operations of a cat qubit (`cat-gates`,
   `Gate_alphabet`), a row that is not a number through the `coverLayer` helper.

   A rotation on a qubit of the block (`synth-rotations`): its word has an item with a Y factor on
   its row, a call of the row's Y ladder.  With `cat-rotations-outside` the ladder stays as written
   with the items that call it, its CY lines outside the operations in the census, and its printed
   contract bounds every alternative, the heaviest row's routes though the rotation is on a light
   one; without the option, and when the program measures a Y product through the same ladder, the
   compile is refused at the ladder's CY. *)
open Formalrv_compile
open Qec_ast
open Test_support
module S = Sysc_stab

let check label condition =
  if not condition then (
    Printf.printf "FAIL cover lowering: %s\n" label;
    exit 1)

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

let layout = "Data CatLDPC11 d=2 wires=[0,6)\nAux RepCat3 d=3 wires=[6,7)\n"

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
      "  resource { blocks: 1 total, logical_ancilla: 1 total }";
      "";
    ]

(* the sources: wires 0 .. 5 on the block, wire 6 on the repetition block *)
let source body = "code RepCat3 d=3\n\nprogram toy[q: 7, c: 2]:\n" ^ body

let sources =
  [
    ("onto", source "  CX(6, 0)\n");
    ("inside", source "  CX(1, 3)\n");
    ("pair", source "  CX(6, 0)\n  CX(6, 4)\n");
    ("loop", source "  for 0 ≤ i < 2:\n    CX(6, 2*i)\n");
    ("read", source "  H(2)\n\n  measure 2 ↦ c[0]\n  when c[0]:\n    X(2)\n");
    ( "fan",
      "code RepCat3 d=3\n\n\
       arrays  T\n\n\
       program toy[q: 7, c: 2]:\n\
      \  for 0 ≤ j < 3:\n\
      \    if (T[0] >> j) % 2 = 1:\n\
      \      CX(6, 2*j)\n" );
  ]

(* The Toffoli form `TofAndOpen` selects two CNOTs from one control one by one; the plain form
   merges their Z quarters, which `fuse-cx-pair` reads as one CNOT onto two targets. *)
let form stem = if stem = "pair" then Pass_select.TofOff else Pass_select.TofAndOpen

(* ---- the encoded stage at the logical level ----

   Qubit l of the block is simulator qubit l, the repetition block's qubit is 6, reference l is
   7 + l, and each encoded ancilla block takes a fresh qubit when it is brought online. *)
let data = 7

type run = {
  t : S.t;
  mutable next : int;
  blocks : (int, int) Hashtbl.t;
  recs : (int, S.aff) Hashtbl.t;
  mutable readouts : S.aff list;
  frames : bool;
}

let xor_all = List.fold_left S.axor (S.aconst false)

(* [env] holds the loop variables and the table cells by their text (`T[0]`) *)
let eval env e =
  try Gexpr.idx_eval (fun v -> List.assoc v env) e
  with Not_found -> failwith ("cover lowering: `" ^ Gexpr.pp e ^ "` is not a number")

let qubit (r : run) env (f : lfactor) : int =
  if is_lanc f.lfam then Hashtbl.find r.blocks (eval env f.patch)
  else if f.lfam = "Aux" then 6 + eval env f.patch
  else (6 * eval env f.patch) + eval env f.logical

let letter = function Qppm_ast.X -> Code.PX | Qppm_ast.Y -> Code.PY | Qppm_ast.Z -> Code.PZ

let band_parity (r : run) env (b : band) : S.aff =
  xor_all
    (List.filter_map
       (fun i -> Hashtbl.find_opt r.recs i)
       (List.init (eval env b.hi - eval env b.lo) (fun d -> eval env b.lo + d)))

let selector (r : run) env : csel -> S.aff = function
  | SelBits (CRec, b, _) -> band_parity r env b
  | _ -> failwith "cover lowering: a selector other than a record band"

let rec interpret (r : run) env (p : prog) : unit =
  match p with
  | Skip -> ()
  | Seq (a, b) ->
      interpret r env a;
      interpret r env b
  | ForRange (v, lo, hi, body) ->
      for i = eval env lo to eval env hi - 1 do
        interpret r ((v, i) :: env) body
      done
  | Guard _ | Call _ -> failwith "cover lowering: a guard or a call in a test source's stage"
  | Stmt s -> (
      match s with
      | Alloc ((ALogical | ALogicalOf _), b) ->
          for i = eval env b.lo to eval env b.hi - 1 do
            Hashtbl.replace r.blocks i r.next;
            r.next <- r.next + 1
          done
      | PrepState (PSPlus, (PFresh b | PFreshOf (_, b))) ->
          for i = eval env b.lo to eval env b.hi - 1 do
            S.h r.t (Hashtbl.find r.blocks i)
          done
      | Transversal { tgate = "CX"; tblocks } -> (
          match transversal_form tblocks with
          | TCover { cover; letter = Qppm_ast.X; rows } ->
              List.iter (fun row -> S.cnot r.t (qubit r env cover) (qubit r env row)) rows
          | _ -> failwith "cover lowering: a transversal statement other than a cover of X rows")
      | TransversalFan { ugate = "CX"; ucover; ufan = fn } ->
          (* at the logical level: the CX from the cover onto every row its mask selects *)
          for v = eval env fn.flo to eval env fn.fhi - 1 do
            let env = (fn.fbinder, v) :: env in
            if eval env fn.fmask = 1 then S.cnot r.t (qubit r env ucover) (qubit r env fn.ffactor)
          done
      | MergeOp (tgt, Some m) ->
          let o = S.measure r.t (List.map (fun (f : lfactor) -> (qubit r env f, letter f.lkind)) tgt) in
          Hashtbl.replace r.recs (eval env m.mout.hi - 1) o
      | MeasLogical (f, b) ->
          let o = S.measure r.t [ (qubit r env f, letter f.lkind) ] in
          Hashtbl.replace r.recs (eval env b.lo) o;
          r.readouts <- r.readouts @ [ o ]
      | CondFrame (sels, tgt) ->
          if r.frames then begin
            let a = xor_all (List.map (selector r env) sels) in
            List.iter (fun (f : lfactor) -> S.apply_pauli_if r.t (qubit r env f) (letter f.lkind) a) tgt
          end
      | Alloc (APhys, _) | PrepPlus _ | Extract _ | Decode _ | Split _ -> ()
      | _ -> failwith "cover lowering: a statement the test does not expect in these stages")

let bell (r : run) l p = S.sign_of r.t [ (l, p); (data + l, p) ]
let is0 = function Some (a : S.aff) -> (not a.S.c) && a.S.vs = [] | None -> false

let logical ?(frames = true) ?(env = []) (file : qec_file) : run =
  let r =
    {
      t = S.create 40;
      next = 2 * data;
      blocks = Hashtbl.create 8;
      recs = Hashtbl.create 32;
      readouts = [];
      frames;
    }
  in
  for l = 0 to data - 1 do
    S.h r.t (data + l);
    S.cnot r.t (data + l) l
  done;
  check "the test's sources have no gadget" (file.gadgets = []);
  interpret r env file.body;
  r

(* the Bell pairs after the CNOTs [gates] (control, target) of the source, applied in order *)
let after_cnots (r : run) (gates : (int * int) list) : bool =
  (* X_c of pair c spreads onto the targets, Z_t onto the controls: the stabilizers of the final state *)
  let xs = Array.init data (fun l -> [ l ]) and zs = Array.init data (fun l -> [ l ]) in
  let toggle l q = if List.mem q l then List.filter (( <> ) q) l else q :: l in
  (* in the Heisenberg picture each later gate conjugates the earlier images *)
  List.iter
    (fun (c, t) ->
      Array.iteri (fun l img -> if List.mem c img then xs.(l) <- toggle img t) xs;
      Array.iteri (fun l img -> if List.mem t img then zs.(l) <- toggle img c) zs)
    gates;
  let holds p (l : int) (img : int list) =
    is0 (S.sign_of r.t ((data + l, p) :: List.map (fun q -> (q, p)) img))
  in
  List.for_all (fun l -> holds Code.PX l xs.(l) && holds Code.PZ l zs.(l)) (List.init data Fun.id)

let () =
  let prepare, staged =
    match Sys.argv with
    | [| _; p; s |] -> (p, s)
    | _ ->
        prerr_endline "usage: cover_lowering PREPARE_QEC QEC_SYS_STAGED";
        exit 2
  in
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
      let lower ?(fanout = false) ~cover stem =
        let out = file (stem ^ if not cover then ".plain.qec" else if fanout then ".fan.qec" else ".qec") in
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
             ]
            @ (if cover then [ "--opt"; "cover-gates" ] else [])
            @ (if fanout then [ "--opt"; "cover-fanout" ] else [])
            @ [ "-o"; out ])
        in
        if not ok then (
          Printf.printf "FAIL cover lowering: prepare_qec on %s:\n%s\n" stem log;
          exit 1);
        Artifact_io.read_file out
      in
      let stages =
        List.map
          (fun (stem, text) ->
            Artifact_io.write_file (file (stem ^ ".prog")) text;
            Pass_select.tof_form := form stem;
            Fun.protect
              ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff)
              (fun () ->
                Artifact_io.write_file (file (stem ^ ".qppm")) (Progc.compile_path (file (stem ^ ".prog"))));
            (stem, lower ~cover:true stem))
          sources
      in
      let stage stem = List.assoc stem stages in
      let parsed stem = Qec_text_input.parse (stage stem) in
      (* ---- what the chain writes ---- *)
      check "a CNOT onto the block: a fresh block of the file's code laid over the target's row"
        (contains (stage "onto") "transversal CX LogicalAncilla[0] X[Data[0][0]]"
        && contains (stage "onto") "merge Z[LogicalAncilla[0][0]] Z[Aux[0][0]]"
        && contains (stage "onto") "measure X[LogicalAncilla[0][0]]");
      check "its only products are of Z letters" (not (contains (stage "onto") "merge X["));
      check
        "two CNOTs from one control: one chain of four qubits over the product of two rows, declared in the \
         file at the block's distance"
        (contains (stage "pair") "Chain4Zd2 [[4,1,2]]:"
        && contains (stage "pair") "alloc LogicalAncilla@Chain4Zd2["
        && contains (stage "pair") "prepare |+> -> LogicalAncilla@Chain4Zd2["
        && contains (stage "pair") "transversal CX LogicalAncilla@Chain4Zd2[0] X[Data[0][0]] X[Data[0][4]]");
      check "in a loop the row is not a number, and the covering block moves with its trip"
        (contains (stage "loop") "transversal CX LogicalAncilla[i] X[Data["
        && contains (stage "loop") "%6]]"
        && contains (stage "loop") "extract Data[");
      check "an X readout: the covering measurement, then the qubit's Z measurement and an X frame"
        (contains (stage "read") "transversal CX LogicalAncilla[0] X[Data[0][2]]"
        && contains (stage "read") "extract LogicalAncilla[0][0] rounds=2"
        && contains (stage "read") "merge Z[Data[0][2]]"
        && contains (stage "read") "X[Data[0][2]]"
        && not (contains (stage "read") "|Y+>"));
      List.iter
        (fun (stem, text) ->
          check
            (stem ^ ": the stage reads back and prints the same text")
            (Qec_print.render (Qec_text_input.parse text) = text))
        stages;
      (* control: without the option no block is laid over a row *)
      List.iter
        (fun (stem, _) ->
          check
            (stem ^ ": without cover-gates the stage has no covering block")
            (not (contains (lower ~cover:false stem) "transversal CX")))
        sources;
      (* ---- the encoded stage at the logical level ---- *)
      List.iter
        (fun (stem, gates) ->
          check
            (stem ^ ": the Bell pairs end as the source's CNOTs leave them")
            (after_cnots (logical (parsed stem)) gates);
          check
            (stem ^ ": without the lowering's frames they do not")
            (not (after_cnots (logical ~frames:false (parsed stem)) gates)))
        [
          ("onto", [ (6, 0) ]);
          ("inside", [ (1, 3) ]);
          ("pair", [ (6, 0); (6, 4) ]);
          ("loop", [ (6, 0); (6, 2) ]);
        ];
      (let r = logical (parsed "read") in
       let o = match r.readouts with o :: _ -> o | [] -> S.aconst false in
       check "read: one readout of a covering block" (List.length r.readouts = 1 && o.S.vs <> []);
       check "read: its outcome is the X value the reference holds"
         (S.sign_of r.t [ (data + 2, Code.PX) ] = Some o);
       check "read: the qubit is back in |0>" (is0 (S.sign_of r.t [ (2, Code.PZ) ]));
       check "read: every other logical qubit keeps both correlations"
         (List.for_all
            (fun l -> l = 2 || (is0 (bell r l Code.PX) && is0 (bell r l Code.PZ)))
            (List.init data Fun.id)));
      (* ---- a row of CNOTs a table word selects (`cover-fanout`) ---- *)
      let fan = lower ~fanout:true ~cover:true "fan" in
      check
        "a selected row: one chain over the union of the three rows, its layer written as a merge writes a \
         family"
        (contains fan "Chain8Zd2 [[8,1,2]]:"
        && contains fan
             "transversal CX LogicalAncilla@Chain8Zd2[0] PROD j from 0 to 3 if T[0]/2^j%2 . \
              X[Data[2*j/6][2*j%6]]"
        && contains fan "merge Z[LogicalAncilla@Chain8Zd2[0][0]] Z[Aux[0][0]]"
        && contains fan "measure X[LogicalAncilla@Chain8Zd2[0][0]] -> c[6,14)");
      check "fan: the stage reads back and prints the same text"
        (Qec_print.render (Qec_text_input.parse fan) = fan);
      check "fan: without cover-fanout each selected CNOT has its own covering block"
        ((not (contains (stage "fan") " PROD ")) && contains (stage "fan") "transversal CX LogicalAncilla[");
      for word = 0 to 7 do
        let gates =
          List.filter_map (fun j -> if (word lsr j) land 1 = 1 then Some (6, 2 * j) else None) [ 0; 1; 2 ]
        in
        let env = [ ("T[0]", word) ] in
        check
          (Printf.sprintf "fan: at the word %d the Bell pairs end as the selected CNOTs leave them" word)
          (after_cnots (logical ~env (Qec_text_input.parse fan)) gates);
        check
          (Printf.sprintf "fan: at the word %d the stage without cover-fanout does the same" word)
          (after_cnots (logical ~env (parsed "fan")) gates);
        if word <> 0 then
          check
            (Printf.sprintf "fan: at the word %d, without the lowering's frames they do not" word)
            (not (after_cnots (logical ~frames:false ~env (Qec_text_input.parse fan)) gates))
      done;
      Artifact_io.write_file (file "fan.qec") fan;
      (* ---- the listing ---- *)
      List.iter
        (fun (stem, _) ->
          let ok, log =
            invoke staged
              [
                file (stem ^ ".qec");
                "--machine";
                file "toy.machine";
                "--maintenance";
                "background";
                "--point";
                file "empty.inputs";
                "--opt";
                "colour-rounds,layered-rounds,derive-contracts,cat-gates";
                "-o";
                file (stem ^ ".sysprog");
              ]
          in
          if not ok then (
            Printf.printf "FAIL cover lowering: the staged compiler on %s:\n%s\n" stem log;
            exit 1);
          let listing = Artifact_io.read_file (file (stem ^ ".sysprog")) in
          let census = Gate_alphabet.census listing in
          check
            (stem ^ ": the listing is in a cat qubit's operations")
            (Gate_alphabet.outside ~alphabet:Gate_alphabet.cat census = []);
          check
            (stem ^ ": it holds CNOT gates and X readouts")
            (List.mem_assoc "CNOT" census.Gate_alphabet.gates && census.Gate_alphabet.readouts_x > 0))
        sources;
      check
        "a selected row is listed as one gate a pair of the union, each under a case on its rows' mask bits"
        (let listing = Artifact_io.read_file (file "fan.sysprog") in
         contains listing "case T[0]%2:"
         && contains listing "case (T[0]/4%2 + T[0]%2)%2:"
         && contains listing "CNOT  ancilla[4], data[7]"
         && contains listing "request_ancilla  count=8  ancilla[");
      check "a row that is not a number is laid over through the helper, one alternative a row"
        (let listing = Artifact_io.read_file (file "loop.sysprog") in
         contains listing "gadget coverLayerX__CatLDPC11[" && contains listing "call coverLayerX__CatLDPC11(");
      check
        "a chain of another code than the file's is requested as plain ancilla qubits, with its own round \
         helper"
        (let listing = Artifact_io.read_file (file "pair.sysprog") in
         contains listing "call surfaceRoundLogicalAncilla__Chain4Zd2("
         && contains listing "request_ancilla  count=4  ancilla[");
      (* ---- a rotation on a qubit of the block ---- *)
      let rotation =
        "  ppmrot(-pi/2^(4)) Z q[1] with tSynth[4] magic states anc[0,synthAnc[4]) c[0,synthBits[4])\n"
      in
      Artifact_io.write_file (file "rot.inputs")
        "tSynth=[0,0,0,1,92,94,94,92]\nsynthAnc=[0,0,1,1,1,1,1,1]\nsynthBits=[0,0,3,8,1156,1190,1169,1162]\n";
      let rotated stem body options =
        Artifact_io.write_file (file (stem ^ ".qppm")) ("code RepCat3 d=3\n\nprogram[q: 7, c: 2]:\n" ^ body);
        let ok, log =
          invoke prepare
            [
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
              "synth-rotations";
              "--opt";
              "cover-gates";
              "-o";
              file (stem ^ ".qec");
            ]
        in
        if not ok then (
          Printf.printf "FAIL cover lowering: prepare_qec on %s:\n%s\n" stem log;
          exit 1);
        invoke staged
          [
            file (stem ^ ".qec");
            "--machine";
            file "toy.machine";
            "--maintenance";
            "background";
            "--point";
            file "rot.inputs";
            "--opt";
            "colour-rounds,layered-rounds,derive-contracts,cat-gates" ^ options;
            "-o";
            file (stem ^ ".sysprog");
          ]
      in
      let refusal =
        "cat-gates refused: logicalLadderY__CatLDPC11: CY ancilla[cq], data[dbase] is not an operation of a \
         cat qubit"
      in
      (let ok, log = rotated "rot" rotation ",cat-rotations-outside" in
       if not ok then (
         Printf.printf "FAIL cover lowering: the staged compiler on the rotation:\n%s\n" log;
         exit 1);
       check "rotation: the items that call no Z ladder and the Y ladder they call are left as written"
         (contains log
            "3 rotation item gadgets left as written, outside a cat qubit's operations, with 1 Y ladders \
             they call");
       let listing = Artifact_io.read_file (file "rot.sysprog") in
       let outside = Gate_alphabet.outside ~alphabet:Gate_alphabet.cat (Gate_alphabet.census listing) in
       check "rotation: the census reads the ladder: one CY an alternative, six rows, outside the operations"
         (List.assoc_opt "CY" outside = Some 6);
       check "rotation: an item that calls the Z ladder is rewritten with it (no CZ but the Y item's own)"
         (List.assoc_opt "CZ" outside = Some 1);
       (* row 1 routes the check qubit and two data qubits (30 qubits/us at a route of 100 ns); rows 0, 2 and 4 three *)
       let spec =
         let head = "spec logicalLadderY__CatLDPC11:\n" in
         let rec at i =
           if i + String.length head > String.length listing then ""
           else if String.sub listing i (String.length head) = head then
             let from = i + String.length head in
             String.sub listing from (String.index_from listing from '\n' - from)
           else at (i + 1)
         in
         at 0
       in
       check "rotation: the Y ladder's contract bounds every alternative, not only the rotation's row"
         (contains spec "qubit_routing_bandwidth: 40 qubits/us"));
      (let ok, log = rotated "rot" rotation "" in
       check "rotation: without `cat-rotations-outside` the compile is refused at the ladder's CY"
         ((not ok) && contains log refusal));
      let ok, log =
        rotated "both"
          (rotation ^ "  for 0 <= i < 2:\n    measure Y q[2·i] Z q[6] -> m[i]\n")
          ",cat-rotations-outside"
      in
      check "rotation: a Y ladder the program calls too is refused as before"
        ((not ok) && contains log refusal));
  print_endline
    "cover lowering: CNOTs onto a block and an X readout of it are lowered through covering blocks, the \
     encoded stage acts as the source at the logical level, the listings are in a cat qubit's operations, \
     and a rotation on the block keeps its Y ladder as written"
