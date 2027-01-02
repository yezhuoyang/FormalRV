(* The cat-state measurement of the .qec layer (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A), on the
   [[6,2,2]] code:

   1. the reader and the printer agree on the `cat` declaration and the `catmeasure` statement;
   2. admission (Qec_cat_measure_certificate) accepts the declaration and the statement and refuses a
      wrong sign, a representative that is not the product, a weight above the cat's, an undeclared
      product, two products that share a qubit (two that do not commute always do), a factor of
      another block and a band of the wrong width;
   3. a state-vector control of one cycle (Sysc_cat_measure.cycle): on a random state of the code
      space the parity of the value bits is an eigenvalue of the representative, the data qubits are
      left in that eigenspace's projection of the state, and every link bit is 0; for a product on
      two blocks, on a random state of two code blocks: the same with the product of the two
      representatives, every Bell pair of the stitch has the same parity, and on parity 1 the data
      carry the first block's representative besides;
   4. the staged compiler lowers the statement to a listing that passes its own checks;
   5. a statement on two blocks: admitted with its stitch and its frame update, refused without
      either, lowered by the staged compiler. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let has = Test_support.contains
let replace = Test_support.replace

let code_lines =
  [
    "codes:";
    "  SixTwoTwo [[6,2,2]]:";
    "    stab    X[0]X[1]X[3]X[4]";
    "    stab    X[1]X[2]X[4]X[5]";
    "    stab    Z[0]Z[1]Z[3]Z[4]";
    "    stab    Z[1]Z[2]Z[4]Z[5]";
    "    logX[0] X[0]X[2]X[4]";
    "    logX[1] X[1]X[3]X[5]";
    "    logZ[0] Z[0]Z[2]Z[4]";
    "    logZ[1] Z[1]Z[3]Z[5]";
  ]

let cat_lines =
  [
    "  cat Six on SixTwoTwo weight=4 verify=2:";
    "    gives[0] X[0] = X[0]X[2]X[4]";
    "    gives[1] Z[1] = Z[1]Z[3]Z[5]";
    "    gives[2] Y[0] = - Y[0]Y[2]Y[4]";
    "    gives[3] Z[0] = Z[0]Z[2]Z[4]";
    "    gives[4] X[1] = X[1]X[3]X[5]";
    "    gives[5] X[0]X[1] = X[2]X[5]";
  ]

let statement =
  "  Six W0 = catmeasure X[LogicData[0][0]] & Z[LogicData[0][1]] on LogicData[0] with ancilla[0,16) rounds=3 \
   -> c[0,2) commuting=proved disjoint=proved"

let text =
  String.concat "\n"
    (code_lines @ cat_lines
    @ [
        "";
        "program[LogicData: 1, c: 2, ancilla: 16] (SixTwoTwo[1] LogicData):";
        statement;
        "  decode rounds=3 c[0,2)";
        "";
      ])

let admitted t =
  match Qec_cat_measure_certificate.validate (Qec_text_input.parse t) with Ok () -> None | Error m -> Some m

let refused name needle t =
  match admitted t with
  | Some m when has m needle -> Printf.printf "ok   refused %s: %s\n" name m
  | Some m ->
      incr fails;
      Printf.printf "FAIL %s refused for another reason: %s\n" name m
  | None ->
      incr fails;
      Printf.printf "FAIL %s: admitted\n" name

(* ---- the state-vector control ---- *)
module Sim = struct
  open Sysc_ir

  (* a sparse state: basis value (bit q of the int is wire q) -> amplitude *)
  type t = {
    mutable amps : (int, Complex.t) Hashtbl.t;
    wires : (string * int, int) Hashtbl.t;
    mutable next : int;
    bits : (string * int, int) Hashtbl.t;
  }

  let wire s = function
    | QD (Gexpr.Lit q) -> q
    | QG (g, Gexpr.Lit i) -> (
        match Hashtbl.find_opt s.wires (g, i) with
        | Some w -> w
        | None ->
            let w = s.next in
            s.next <- w + 1;
            Hashtbl.replace s.wires (g, i) w;
            w)
    | _ -> failwith "sim: a qubit that is not literal"

  let map s f =
    let out = Hashtbl.create (Hashtbl.length s.amps) in
    Hashtbl.iter
      (fun x a ->
        List.iter
          (fun (y, b) ->
            let old = Option.value ~default:Complex.zero (Hashtbl.find_opt out y) in
            Hashtbl.replace out y (Complex.add old b))
          (f x a))
      s.amps;
    Hashtbl.filter_map_inplace (fun _ a -> if Complex.norm a < 1e-12 then None else Some a) out;
    s.amps <- out

  let bit x q = (x lsr q) land 1

  let h s q =
    let r = { Complex.re = sqrt 0.5; im = 0. } in
    map s (fun x a ->
        let a = Complex.mul r a in
        [ (x land lnot (1 lsl q), a); (x lor (1 lsl q), if bit x q = 1 then Complex.neg a else a) ])

  let z s q = map s (fun x a -> [ (x, if bit x q = 1 then Complex.neg a else a) ])

  let g2 s g c t =
    match g with
    | "CNOT" -> map s (fun x a -> [ ((if bit x c = 1 then x lxor (1 lsl t) else x), a) ])
    | "CZ" -> map s (fun x a -> [ (x, if bit x c = 1 && bit x t = 1 then Complex.neg a else a) ])
    | "CY" ->
        (* Y = i X Z: on |b> gives i (-1)^b |1-b> *)
        map s (fun x a ->
            if bit x c = 0 then [ (x, a) ]
            else
              [
                (x lxor (1 lsl t), Complex.mul a { Complex.re = 0.; im = (if bit x t = 1 then -1. else 1.) });
              ])
    | g -> failwith ("sim: gate " ^ g)

  (* measure wire q in X: H, then the Z outcome sampled by [coin] *)
  let measure_x s q coin =
    h s q;
    let p1 = Hashtbl.fold (fun x a acc -> if bit x q = 1 then acc +. Complex.norm2 a else acc) s.amps 0. in
    let total = Hashtbl.fold (fun _ a acc -> acc +. Complex.norm2 a) s.amps 0. in
    let m = if coin () *. total < p1 then 1 else 0 in
    Hashtbl.filter_map_inplace (fun x a -> if bit x q = m then Some a else None) s.amps;
    let n = sqrt (Hashtbl.fold (fun _ a acc -> acc +. Complex.norm2 a) s.amps 0.) in
    Hashtbl.filter_map_inplace (fun _ a -> Some (Complex.div a { Complex.re = n; im = 0. })) s.amps;
    m

  let rec run s coin env (p : prog) =
    let ev e = Gexpr.idx_eval (fun v -> List.assoc v env) e in
    let q = function
      | QG (g, i) -> wire s (QG (g, Gexpr.Lit (ev i)))
      | QD i -> wire s (QD (Gexpr.Lit (ev i)))
      | _ -> failwith "sim: qubit"
    in
    match p with
    | Skip | Def _ | IDef _ -> ()
    | Seq (a, b) ->
        run s coin env a;
        run s coin env b
    | For (v, lo, hi, b) ->
        for i = ev lo to ev hi - 1 do
          run s coin ((v, i) :: env) b
        done
    | Op (G1 ("H", x)) -> h s (q x)
    | Op (G1 ("Z", x)) -> z s (q x)
    | Op (G2 (g, c, t)) -> g2 s g (q c) (q t)
    | Op (Meas (Sys_ast.BX, x, BI (g, i, _))) -> Hashtbl.replace s.bits (g, ev i) (measure_x s (q x) coin)
    | _ -> failwith "sim: an operation the cycle should not hold"
end

(* a random state of the code space of [blocks] SixTwoTwo blocks, block b on wires 6 b .. 6 b + 5 *)
let code_state ?(blocks = 1) rng =
  let wires = 6 * blocks in
  let dim = 1 lsl wires in
  let v =
    Array.init dim (fun _ ->
        { Complex.re = Random.State.float rng 2. -. 1.; im = Random.State.float rng 2. -. 1. })
  in
  let apply_x mask v = Array.init dim (fun x -> v.(x lxor mask)) in
  let apply_z mask v =
    Array.init dim (fun x ->
        let par = ref 0 in
        for q = 0 to wires - 1 do
          if (mask lsr q) land 1 = 1 && (x lsr q) land 1 = 1 then par := 1 - !par
        done;
        if !par = 1 then Complex.neg v.(x) else v.(x))
  in
  let project f v =
    let w = f v in
    Array.init dim (fun x -> Complex.add v.(x) w.(x))
  in
  let v =
    List.fold_left
      (fun v b ->
        let m l = List.fold_left (fun a q -> a lor (1 lsl ((6 * b) + q))) 0 l in
        let v = project (apply_x (m [ 0; 1; 3; 4 ])) v in
        let v = project (apply_x (m [ 1; 2; 4; 5 ])) v in
        let v = project (apply_z (m [ 0; 1; 3; 4 ])) v in
        project (apply_z (m [ 1; 2; 4; 5 ])) v)
      v (List.init blocks Fun.id)
  in
  let n = sqrt (Array.fold_left (fun a c -> a +. Complex.norm2 c) 0. v) in
  Array.map (fun c -> Complex.div c { Complex.re = n; im = 0. }) v

(* a signed Pauli word on the data wires, applied to a dense vector *)
let apply_word ~negative (sites : (int * Code.pauli) list) (v : Complex.t array) =
  Array.init (Array.length v) (fun y ->
      (* <y| P |x>: x differs from y on the X and Y sites *)
      let x = List.fold_left (fun x (q, l) -> if l = Code.PZ then x else x lxor (1 lsl q)) y sites in
      let phase =
        List.fold_left
          (fun ph (q, l) ->
            let b = (x lsr q) land 1 in
            match l with
            | Code.PX -> ph
            | Code.PZ -> if b = 1 then Complex.neg ph else ph
            | Code.PY -> Complex.mul ph { Complex.re = 0.; im = (if b = 1 then -1. else 1.) })
          Complex.one sites
      in
      let a = Complex.mul phase v.(x) in
      if negative then Complex.neg a else a)

(* One cycle of a product whose parts are [parts] (weight of the cat, sign, sites; the part on block b
   names wires 6 b .. 6 b + 5) on a random state of as many code blocks. *)
let control ?word_negative ?(stitch = 0) rng ~verify (parts : (int * bool * (int * Code.pauli) list) list) =
  let open Sysc_ir in
  let counter = ref 0 in
  let fresh stem =
    incr counter;
    Printf.sprintf "%s%d" stem !counter
  in
  let when_present p body = match Gexpr.fold p with Gexpr.Lit 0 -> Skip | _ -> body in
  let cat_parts =
    List.map
      (fun (w, negative, sites) ->
        {
          Sysc_cat_measure.w;
          alternatives =
            [
              {
                Sysc_cat_measure.present = Gexpr.Lit 1;
                negative;
                sites = List.map (fun (q, l) -> (QD (Gexpr.Lit q), l)) sites;
              };
            ];
        })
      parts
  in
  let prog =
    Sysc_cat_measure.cycle ~fresh ~when_present ~verify ~stitch ~parts:cat_parts ~bits:"b" ~at:(Gexpr.Lit 0)
  in
  let blocks = List.length parts in
  let dim = 1 lsl (6 * blocks) in
  let psi = code_state ~blocks rng in
  let s =
    { Sim.amps = Hashtbl.create 64; wires = Hashtbl.create 64; next = 6 * blocks; bits = Hashtbl.create 64 }
  in
  Array.iteri (fun x a -> if Complex.norm a > 1e-12 then Hashtbl.replace s.Sim.amps x a) psi;
  Sim.run s (fun () -> Random.State.float rng 1.) [] prog;
  let bit i = Hashtbl.find s.Sim.bits ("b", i) in
  let band = function
    | BI (_, lo, len) ->
        List.init (Gexpr.idx_eval (fun _ -> 0) len) (fun i -> Gexpr.idx_eval (fun _ -> 0) lo + i)
    | _ -> failwith "band"
  in
  let parity l = List.fold_left (fun a i -> a lxor bit i) 0 l in
  let at = Gexpr.Lit 0 in
  let value_at = band (Sysc_cat_measure.value_bits ~verify ~stitch ~parts:cat_parts ~bits:"b" ~at) in
  let value = parity value_at in
  (* every bit before the stitch's is a link bit, and every bit of the cycle is accounted for *)
  let links = Sysc_cat_measure.link_bits ~verify cat_parts in
  let pairs =
    List.init
      (Sysc_cat_measure.pair_bits ~stitch cat_parts / 2)
      (fun l -> parity [ links + (2 * l); links + (2 * l) + 1 ])
  in
  let flip = match pairs with [] -> 0 | p :: _ -> p in
  let layout_ok =
    Hashtbl.length s.Sim.bits = Sysc_cat_measure.bits_per_cycle ~verify ~stitch cat_parts
    && (pairs = []
       || band (Sysc_cat_measure.stitch_bits ~verify ~stitch ~parts:cat_parts ~bits:"b" ~at)
          = [ links; links + 1 ])
    && List.hd value_at = links + (List.length pairs * 2)
  in
  (* the data state: the cat qubits are in a product state after their readout, so the amplitudes of the
     surviving basis states project to the data wires *)
  let got = Array.make dim Complex.zero in
  Hashtbl.iter (fun x a -> got.(x land (dim - 1)) <- Complex.add got.(x land (dim - 1)) a) s.Sim.amps;
  let negative = List.fold_left (fun n (_, neg, _) -> n <> neg) false parts in
  let sites = List.concat_map (fun (_, _, sites) -> sites) parts in
  let rp = apply_word ~negative:(Option.value ~default:negative word_negative) sites psi in
  let want =
    Array.init dim (fun x -> if value = 0 then Complex.add psi.(x) rp.(x) else Complex.sub psi.(x) rp.(x))
  in
  (* the stitch's flip leaves the first part's representative on the data *)
  let want =
    if flip = 0 then want
    else
      let _, _, first = List.hd parts in
      apply_word ~negative:false first want
  in
  let norm v = sqrt (Array.fold_left (fun a c -> a +. Complex.norm2 c) 0. v) in
  let nw = norm want and ng = norm got in
  (* equal up to a global phase: |<want|got>| = |want| |got| *)
  let inner =
    Array.fold_left Complex.add Complex.zero
      (Array.mapi (fun x c -> Complex.mul (Complex.conj want.(x)) c) got)
  in
  ( layout_ok
    && List.for_all (( = ) 0) (List.init links bit)
    && List.for_all (( = ) flip) pairs
    && nw > 1e-9
    && Float.abs (Complex.norm inner -. (nw *. ng)) < 1e-7,
    flip )

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 64 total, ";
      "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
      "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text =
  String.concat ""
    [
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 \
       ns }\n";
      "spec measOne:\n\
      \  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 64 total, factories: 1 total, \
       decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, \
       ancilla_bandwidth: 64 qubits/us }\n";
    ]

let compile ?(opts = []) text =
  match
    Sysc.compile ~maintain:true ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
      (Qec_text_input.parse text)
  with
  | out -> Ok (Sys_render.render out.Compile_output.file, out.Compile_output.report)
  | exception e -> Error (match e with Failure m -> m | e -> Printexc.to_string e)

let () =
  (* 1. reader and printer *)
  let f = Qec_text_input.parse text in
  check "one cat declaration is read"
    (List.length (List.filter (function Qec_ast.SCat _ -> true | _ -> false) f.Qec_ast.fsurgery) = 1);
  let r1 = Qec_print.render f in
  check "render is a fixed point" (r1 = Qec_print.render (Qec_text_input.parse r1));
  let lines = String.split_on_char '\n' r1 in
  check "every cat row and the statement are printed back"
    (List.for_all (fun l -> List.mem l lines) (cat_lines @ [ statement ]));
  (* 2. admission *)
  check "the declaration and the statement are admitted" (admitted text = None);
  refused "the opposite sign" "opposite sign"
    (replace "gives[2] Y[0] = - Y[0]Y[2]Y[4]" "gives[2] Y[0] = Y[0]Y[2]Y[4]" text);
  refused "a representative that is not the product" "not the declared rows' product"
    (replace "gives[0] X[0] = X[0]X[2]X[4]" "gives[0] X[0] = X[0]X[2]X[5]" text);
  refused "a weight above the cat's" "above the cat weight" (replace "weight=4" "weight=2" text);
  refused "rows out of order" "numbered from 0" (replace "gives[4] X[1]" "gives[7] X[1]" text);
  refused "a product the declaration does not give" "gives no representative"
    (replace "& Z[LogicData[0][1]]" "& Y[LogicData[0][1]]" text);
  refused "two products that share a qubit" "share data qubit"
    (replace "& Z[LogicData[0][1]]" "& Z[LogicData[0][0]]" text);
  refused "a product that anticommutes with another" "share data qubit"
    (replace "X[LogicData[0][0]] & Z[LogicData[0][1]]"
       "X[LogicData[0][0]] X[LogicData[0][1]] & Z[LogicData[0][1]]" text);
  refused "a factor of another block" "outside the measured blocks"
    (replace "& Z[LogicData[0][1]]" "& Z[LogicData[1][1]]" text);
  refused "an ancilla band of the wrong width" "ancilla band holds"
    (replace "with ancilla[0,16)" "with ancilla[0,12)" text);
  refused "an outcome band of the wrong width" "outcome band holds"
    (replace "-> c[0,2) commuting" "-> c[0,3) commuting" text);
  refused "an undeclared cat" "does not declare"
    (replace "  Six W0 = catmeasure" "  Seven W0 = catmeasure" text);
  (* 3. the state-vector control: every row of the declaration, several weights, random states and branches *)
  let rng = Random.State.make [| 2609; 5625; 16 |] in
  let rows =
    [
      (false, [ (0, Code.PX); (2, Code.PX); (4, Code.PX) ]);
      (false, [ (1, Code.PZ); (3, Code.PZ); (5, Code.PZ) ]);
      (true, [ (0, Code.PY); (2, Code.PY); (4, Code.PY) ]);
      (false, [ (2, Code.PX); (5, Code.PX) ]);
      (false, [ (0, Code.PX); (1, Code.PZ); (2, Code.PY); (3, Code.PZ); (4, Code.PX); (5, Code.PZ) ]);
    ]
  in
  List.iteri
    (fun k (negative, sites) ->
      let ok = ref true in
      List.iter
        (fun (w, verify) ->
          if List.length sites <= w then
            for _ = 1 to 12 do
              if not (fst (control rng ~verify [ (w, negative, sites) ])) then ok := false
            done)
        [ (2, 1); (3, 2); (4, 2); (6, 0); (6, 3); (7, 1) ];
      check (Printf.sprintf "one cycle measures representative %d and leaves its eigenspace" k) !ok)
    rows;
  (* a control of the control: against the representative with the other sign the check fails *)
  check "the control tells a sign"
    (not
       (fst
          (control ~word_negative:false rng ~verify:1
             [ (4, true, [ (0, Code.PY); (2, Code.PY); (4, Code.PY) ]) ])));
  (* a product on two blocks: the part on the second block names wires 6 to 11 *)
  let second = List.map (fun (q, l) -> (q + 6, l)) in
  let flips = ref 0 and runs = ref 0 in
  List.iteri
    (fun k ((na, a), (nb, b)) ->
      let ok = ref true in
      List.iter
        (fun (extra_a, extra_b, verify, stitch) ->
          for _ = 1 to 6 do
            let good, flip =
              control rng ~verify ~stitch
                [ (List.length a + extra_a, na, a); (List.length b + extra_b, nb, second b) ]
            in
            if not good then ok := false;
            incr runs;
            flips := !flips + flip
          done)
        [ (0, 0, 1, 1); (1, 0, 2, 4); (0, 2, 0, 3) ];
      check (Printf.sprintf "one cycle measures the product %d on two blocks through two stitched cats" k) !ok)
    [
      (List.nth rows 0, List.nth rows 1);
      (List.nth rows 2, List.nth rows 0);
      (List.nth rows 3, List.nth rows 2);
      (List.nth rows 1, List.nth rows 3);
    ];
  check "the stitch flips in some runs and not in others" (!flips > 0 && !flips < !runs);
  (* 4. the staged compiler *)
  (match compile text with
  | Error m -> check ("the statement is lowered (" ^ m ^ ")") false
  | Ok (listing, report) ->
      (match Sys.getenv_opt "CAT_MEASURE_DUMP" with
      | Some d ->
          Out_channel.with_open_bin (Filename.concat d "cat_measure.sysprog") (fun oc ->
              output_string oc listing)
      | None -> ());
      check "the statement is lowered; C4 and C6 hold"
        (List.exists (fun l -> has l "C4 system calls:") report
        && List.exists (fun l -> has l "C6 capacity:") report);
      check "the listing reads cat qubits in X" (has listing "basis=X"));
  (* a logical qubit that is a gadget's argument: one alternative a declared row, each under its presence *)
  let symbolic =
    String.concat "\n"
      (code_lines @ cat_lines
      @ [
          "";
          "gadget measOne[LogicData: 1, c: 1, ancilla: 8](rv_database, rv_ancillabase, \
           rv_logicalancillabase, rv_synbase, rv_recbase, j, SixTwoTwo[1] LogicData):";
          "  Six W = catmeasure Z[LogicData[0][j]] on LogicData[0] with ancilla[0,8) rounds=2 -> c[0,1) \
           commuting=proved disjoint=proved";
          "  decode rounds=2 c[0,1)";
          "";
          "program[LogicData: 1, c: 1, ancilla: 8] (SixTwoTwo[1] LogicData):";
          "  measOne(0, 0, 0, 0, 0, 1, LogicData)";
          "";
        ])
  in
  check "a symbolic logical qubit is admitted" (admitted symbolic = None);
  (match compile symbolic with
  | Error m -> check ("a symbolic logical qubit is lowered (" ^ m ^ ")") false
  | Ok (listing, _) ->
      (match Sys.getenv_opt "CAT_MEASURE_DUMP" with
      | Some d ->
          Out_channel.with_open_bin (Filename.concat d "cat_measure_symbolic.sysprog") (fun oc ->
              output_string oc listing)
      | None -> ());
      (* the couplings of both rows are in the gadget, each in a loop of zero or one trip *)
      check "a symbolic logical qubit is dispatched over the declared rows"
        (has listing "< 1 - j " && has listing "data[4]" && has listing "data[5]"));
  (match
     compile
       (replace "    gives[3] Z[0] = Z[0]Z[2]Z[4]\n" ""
          (replace "gives[4] X[1]" "gives[3] X[1]" (replace "gives[5] X[0]X[1]" "gives[4] X[0]X[1]" symbolic)))
   with
  | Error m -> check "a case without a declared row is refused" (has m "gives no representative")
  | Ok _ -> check "a case without a declared row is refused" false);
  (* 5. a product on two blocks *)
  let two_statement =
    "  Six+Six W1 = catmeasure X[LogicData[0][0]] Z[LogicData[1][1]] & Z[LogicData[0][1]] on LogicData[0], \
     LogicData[1] stitch=2 with ancilla[0,28) rounds=3 -> c[0,3) commuting=proved disjoint=proved"
  in
  let two =
    String.concat "\n"
      (code_lines @ cat_lines
      @ [
          "";
          "program[LogicData: 2, c: 3, ancilla: 28] (SixTwoTwo[2] LogicData):";
          two_statement;
          "  decode rounds=3 c[0,3)";
          "  frame on c[2,3) X[LogicData[0][0]]";
          "";
        ])
  in
  check "a statement on two blocks is admitted" (admitted two = None);
  check "it is printed back"
    (List.mem two_statement (String.split_on_char '\n' (Qec_print.render (Qec_text_input.parse two))));
  refused "a product on two blocks without its frame update" "no frame update"
    (replace "  frame on c[2,3) X[LogicData[0][0]]\n" "" two);
  refused "a frame update of another operator" "no frame update"
    (replace "frame on c[2,3) X[LogicData[0][0]]" "frame on c[2,3) Z[LogicData[0][0]]" two);
  refused "a product on two blocks without a stitch" "needs `stitch=K`" (replace " stitch=2" "" two);
  refused "one block named twice" "names one block twice"
    (replace "on LogicData[0], LogicData[1]" "on LogicData[0], LogicData[0]" two);
  refused "one cat for two blocks" "names 1 cats for 2 blocks" (replace "Six+Six W1" "Six W1" two);
  refused "two blocks, an ancilla band of the wrong width" "ancilla band holds"
    (replace "with ancilla[0,28)" "with ancilla[0,24)" two);
  refused "two blocks, no bit for the stitch" "outcome band holds"
    (replace "-> c[0,3) commuting" "-> c[0,2) commuting" two);
  refused "a stitch without a product on two blocks" "without a product on two blocks"
    (replace "on LogicData[0] with ancilla[0,16)" "on LogicData[0] stitch=2 with ancilla[0,16)" text);
  (match compile two with
  | Error m -> check ("a statement on two blocks is lowered (" ^ m ^ ")") false
  | Ok (listing, report) ->
      (match Sys.getenv_opt "CAT_MEASURE_DUMP" with
      | Some d ->
          Out_channel.with_open_bin (Filename.concat d "cat_measure_two.sysprog") (fun oc ->
              output_string oc listing)
      | None -> ());
      check "a statement on two blocks is lowered; C4 and C6 hold"
        (List.exists (fun l -> has l "C4 system calls:") report
        && List.exists (fun l -> has l "C6 capacity:") report));
  (* 7. two blocks of a loop that are one block at a trip *)
  let on_blocks (a, b) ~first =
    let lines =
      [
        "";
        "program[LogicData: 8, c: 24, ancilla: 28] (SixTwoTwo[8] LogicData):";
        Printf.sprintf "  for %d <= x < %d:" first (first + 2);
        Printf.sprintf
          "    Six+Six W1 = catmeasure X[LogicData[%s][0]] Z[LogicData[%s][1]] on LogicData[%s], \
           LogicData[%s] stitch=2 with ancilla[0,20) rounds=3 -> c[2 * x,2 * x + 2) commuting=proved \
           disjoint=proved"
          a b a b;
        "    decode rounds=3 c[2 * x,2 * x + 2)";
        Printf.sprintf "    frame on c[2 * x + 1,2 * x + 2) X[LogicData[%s][0]]" a;
        "";
      ]
    in
    compile (String.concat "\n" (code_lines @ cat_lines @ lines))
  in
  let name (a, b) ~first = Printf.sprintf "blocks %s and %s from x = %d" a b first in
  let meet blocks ~first =
    check
      (name blocks ~first ^ " are refused")
      (match on_blocks blocks ~first with Error m -> has m "not shown to be different" | Ok _ -> false)
  in
  let differ blocks ~first =
    check (name blocks ~first ^ " are lowered") (Result.is_ok (on_blocks blocks ~first))
  in
  meet ("0", "x") ~first:0;
  meet ("x", "0") ~first:0;
  meet ("1", "x") ~first:0;
  meet ("x", "2 * x") ~first:0;
  differ ("0", "x") ~first:1;
  differ ("x", "x + 1") ~first:0;
  differ ("x + 3", "x + 1") ~first:0;
  if !fails > 0 then (
    Printf.printf "%d FAILED\n" !fails;
    exit 1)
  else print_endline "cat measure: all checks hold"
