(* `cat-measure` (Cat_measure_pass): the lowering that writes every product measurement as a cat-state
   measurement, on the [[6,2,2]] code with two logical qubits a block.

   1. A product on one block, a product on two blocks and a gadget whose wire depends on its
      argument are lowered: one statement on one block, one stitched statement on two with its
      frame update, and one arm a residue of the wire; no merge is left.
   2. The output declares the rows its statements use, and no other row of the catalog.
   3. Admission accepts the output and the staged compiler lowers it.
   4. A product on three blocks and a product without a declared representative are refused by name.
   5. Lanes and relays (layout attributes `per=` and `lane= slot=`, on the [[6,4,2]] iceberg code): two
      families of one lane share its blocks; a product on three blocks is relayed through a hole of
      the other data block, an X factor through a hole in |0>, a Z factor through a hole prepared in
      |+>.  Interpreted at the logical level (each statement an ideal measurement of its product, its
      outcome its first bit, the stitch parity 0, the frame updates applied), on random states and on
      every branch of outcomes, the relay leaves the state the product's measurement leaves, with its
      probability, and the hole back in its resting state.
   6. Run-time block frames (`block-frames`): an in-block quarter rotation is a `frame clifford`, a
      measurement under it a cat-state measurement via the frame; both lowerings are the source at
      the logical level.
   7. Trip arms: a product whose two wires move apart with a loop index is placed at each trip; a
      wire written with an exact quotient is the other wire plus a number.
   8. Blocks told apart: for random products of two wires of a loop, the output run with numbers measures the
      source's product once at each trip, on one block or on two different ones, and the staged compiler
      expands it. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let has = Test_support.contains
let replace_once = Test_support.replace
let count = Test_support.count

let catalog_text =
  String.concat "\n"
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
      "  cat Six on SixTwoTwo weight=4 verify=2:";
      "    gives[0] X[0] = X[0]X[2]X[4]";
      "    gives[1] Z[1] = Z[1]Z[3]Z[5]";
      "    gives[2] Y[0] = - Y[0]Y[2]Y[4]";
      "    gives[3] Z[0] = Z[0]Z[2]Z[4]";
      "    gives[4] X[1] = X[1]X[3]X[5]";
      "    gives[5] X[0]X[1] = X[2]X[5]";
      "    gives[6] Z[0]Z[1] = Z[2]Z[5]";
      "";
    ]

let source body =
  String.concat "\n"
    ([
       "gadget sweep(n, base):";
       "  for 0 <= k < n:";
       "    measure Z q[base + k] -> c[k]";
       "program[q: 6, c: 8]:";
     ]
    @ body @ [ "" ])

let layout_text = "Mem SixTwoTwo d=2 wires=[0, 6)\n"

let lower_with ?(catalog = catalog_text) ?(layout_text = layout_text) ?(source = source) body =
  let codes, declarations = Qec_text_input.parse_catalog catalog in
  let code = List.hd codes in
  let src = { (Qppm_parse.parse_file (source body)) with Qppm_ast.codes_decl = codes } in
  let layout = Code_layout.parse ~declared:codes layout_text in
  let chain ~quiet:_ =
    let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout code src in
    { r with Rules1.file = { r.Rules1.file with Qec_ast.fsurgery = declarations } }
  in
  match
    Cat_measure_pass.lowerer ~holes:(Code_layout.holes layout) ~catalog:(codes, declarations) chain
      ~quiet:true
  with
  | r, log -> Ok (r, log)
  | exception Failure m -> Error m

let lower body = lower_with body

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
      "spec sweep:\n\
      \  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 64 total, factories: 1 total, \
       decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, \
       ancilla_bandwidth: 64 qubits/us }\n";
    ]

(* ---- 5. lanes and relays ---- *)

(* The [[6,4,2]] iceberg code: checks X^6 and Z^6, logical qubit l on X[0] X[l+1] and Z[l+1] Z[5]. *)
let iceberg_text =
  String.concat "\n"
    ([
       "codes:";
       "  Iceberg [[6,4,2]]:";
       "    stab    X[0]X[1]X[2]X[3]X[4]X[5]";
       "    stab    Z[0]Z[1]Z[2]Z[3]Z[4]Z[5]";
     ]
    @ List.init 4 (fun l -> Printf.sprintf "    logX[%d] X[0]X[%d]" l (l + 1))
    @ List.init 4 (fun l -> Printf.sprintf "    logZ[%d] Z[%d]Z[5]" l (l + 1))
    @ [ "  cat Ice on Iceberg weight=4 verify=2:" ]
    (* every product of at most two logical qubits of one letter each, on its representative *)
    @ (let rows = ref [] and n = ref 0 in
       let rep kind l =
         match kind with `X -> [ (0, 'X'); (l + 1, 'X') ] | `Z -> [ (l + 1, 'Z'); (5, 'Z') ]
       in
       let name = function `X -> "X" | `Z -> "Z" in
       let product factors =
         let tbl = Hashtbl.create 8 in
         List.iter
           (fun (kind, l) ->
             List.iter
               (fun (q, c) ->
                 let x, z = Option.value ~default:(false, false) (Hashtbl.find_opt tbl q) in
                 Hashtbl.replace tbl q (if c = 'X' then (not x, z) else (x, not z)))
               (rep kind l))
           factors;
         let qs = List.sort compare (Hashtbl.fold (fun q v acc -> (q, v) :: acc) tbl []) in
         let ys = List.length (List.filter (fun (_, v) -> v = (true, true)) qs) in
         (* X then Z on one qubit is -iY; two letters on two logical qubits commute, so the sign is that
          of the Y's: (-i)^ys, real for an even count *)
         let sign = if ys mod 4 = 2 then "- " else "" in
         sign
         ^ String.concat ""
             (List.filter_map
                (fun (q, v) ->
                  match v with
                  | true, false -> Some (Printf.sprintf "X[%d]" q)
                  | false, true -> Some (Printf.sprintf "Z[%d]" q)
                  | true, true -> Some (Printf.sprintf "Y[%d]" q)
                  | false, false -> None)
                qs)
       in
       let add factors =
         let lhs = String.concat "" (List.map (fun (k, l) -> Printf.sprintf "%s[%d]" (name k) l) factors) in
         rows := !rows @ [ Printf.sprintf "    gives[%d] %s = %s" !n lhs (product factors) ];
         incr n
       in
       List.iter (fun k -> List.iter (fun l -> add [ (k, l) ]) [ 0; 1; 2; 3 ]) [ `X; `Z ];
       List.iter
         (fun (a, b) ->
           List.iter (fun (ka, kb) -> add [ (ka, a); (kb, b) ]) [ (`X, `X); (`Z, `Z); (`X, `Z); (`Z, `X) ])
         [ (0, 1); (0, 2); (0, 3); (1, 2); (1, 3); (2, 3) ];
       !rows)
    @ [ "" ])

(* A logical state of [n] qubits, dense: the measurements of the products and the frame updates. *)
let pauli_apply n (state : Complex.t array) (factors : (int * Qppm_ast.pkind) list) =
  Array.init (1 lsl n) (fun y ->
      (* (P psi)(y) = phase * psi(x), x = y with the X and Y letters flipped *)
      let x = List.fold_left (fun x (q, k) -> if k = Qppm_ast.Z then x else x lxor (1 lsl q)) y factors in
      let phase =
        List.fold_left
          (fun ph (q, k) ->
            let b = (x lsr q) land 1 in
            match k with
            | Qppm_ast.X -> ph
            | Qppm_ast.Z -> if b = 1 then Complex.neg ph else ph
            (* Y|0> = i|1>, Y|1> = -i|0> *)
            | Qppm_ast.Y -> Complex.mul ph (if b = 0 then Complex.i else Complex.neg Complex.i))
          Complex.one factors
      in
      Complex.mul phase state.(x))

let project n state factors outcome =
  let p = pauli_apply n state factors in
  let s = if outcome = 0 then 0.5 else -0.5 in
  Array.mapi
    (fun i a ->
      Complex.add
        (Complex.mul { Complex.re = 0.5; im = 0. } a)
        (Complex.mul { Complex.re = s; im = 0. } p.(i)))
    state

let norm2 v = Array.fold_left (fun acc a -> acc +. Complex.norm2 a) 0. v

(* The statements of a lowered program body, in order (literal products, no loops). *)
let rec flatten = function Qec_ast.Stmt s -> [ s ] | Qec_ast.Seq (a, b) -> flatten a @ flatten b | _ -> []

(* Every branch of the statements' outcomes at the logical level: (records, state). *)
let interpret n (qubit : Qec_ast.lfactor -> int) (stmts : Qec_ast.stmt list) (state : Complex.t array) =
  let lit e = match Gexpr.fold e with Gexpr.Lit v -> v | _ -> failwith "a symbolic index" in
  let parity records (sels : Qec_ast.csel list) =
    List.fold_left
      (fun acc -> function
        | Qec_ast.SelBits (_, b, _) ->
            let acc = ref acc in
            for i = lit b.Qec_ast.lo to lit b.Qec_ast.hi - 1 do
              acc := !acc lxor Option.value ~default:0 (List.assoc_opt i records)
            done;
            !acc
        | _ -> failwith "a selector the control does not read")
      0 sels
  in
  let rec go records state = function
    | [] -> [ (records, state) ]
    | Qec_ast.CatMeasure c :: rest ->
        let factors =
          List.map (fun (f : Qec_ast.lfactor) -> (qubit f, f.Qec_ast.lkind)) (List.concat c.cmproducts)
        in
        let lo = lit c.cmout.Qec_ast.lo and hi = lit c.cmout.Qec_ast.hi in
        List.concat_map
          (fun m ->
            let s = project n state factors m in
            if norm2 s < 1e-14 then []
            else
              (* the outcome its first bit, the stitch's parity 0 *)
              let records = ((lo, m) :: List.init (hi - lo - 1) (fun i -> (lo + 1 + i, 0))) @ records in
              go records s rest)
          [ 0; 1 ]
    | Qec_ast.CondFrame (sels, target) :: rest ->
        let state =
          if parity records sels = 1 then
            pauli_apply n state (List.map (fun (f : Qec_ast.lfactor) -> (qubit f, f.Qec_ast.lkind)) target)
          else state
        in
        go records state rest
    | _ :: rest -> go records state rest
  in
  go [] state stmts

let random_state n seed =
  let st = Random.State.make [| seed |] in
  let v =
    Array.init (1 lsl n) (fun _ ->
        { Complex.re = Random.State.float st 2. -. 1.; im = Random.State.float st 2. -. 1. })
  in
  let r = sqrt (norm2 v) in
  Array.map (fun a -> Complex.div a { Complex.re = r; im = 0. }) v

(* A relay of [product] (literal wires, one wire a block at logical 0, every other logical qubit a
   hole starting in |0>) on [layout_text]: it is relayed (the statements' names in [expect]), and at
   the logical level, on random states of the wires, each branch is the product's measurement of the
   state with the branch probabilities summing to the product's, the holes back at rest: in |0>, but
   one Z factor's hole in |+> (logical 2). *)
let relay_case what ~layout_text ~(blocks : int) product expect =
  let source body = String.concat "\n" ([ Printf.sprintf "program[q: %d, c: 2]:" blocks ] @ body @ [ "" ]) in
  match lower_with ~catalog:iceberg_text ~layout_text ~source [ "  measure " ^ product ^ " -> c[0]" ] with
  | Error m -> check (what ^ " (" ^ m ^ ")") false
  | Ok (r, log) ->
      let text = Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      check (what ^ ": relayed")
        (List.exists (fun l -> has l "statements of relays") log && List.for_all (has text) expect);
      (* logical qubit l of block b is qubit 4b + l *)
      let qubit (f : Qec_ast.lfactor) =
        match (Gexpr.fold f.Qec_ast.patch, Gexpr.fold f.Qec_ast.logical) with
        | Gexpr.Lit b, Gexpr.Lit l -> (4 * b) + l
        | _ -> failwith "a symbolic factor"
      in
      let n = 4 * blocks in
      let rec letters = function
        | k :: w :: rest ->
            ( Scanf.sscanf w "q[%d]" (fun w -> 4 * w),
              match k with "X" -> Qppm_ast.X | "Y" -> Qppm_ast.Y | _ -> Qppm_ast.Z )
            :: letters rest
        | _ -> []
      in
      let direct = letters (String.split_on_char ' ' product) in
      let stmts = flatten r.Rules1.file.Qec_ast.body in
      let zero q v =
        Array.for_all Fun.id (Array.mapi (fun x a -> (x lsr q) land 1 = 0 || Complex.norm a < 1e-9) v)
      in
      let plus q v =
        let w = pauli_apply n v [ (q, Qppm_ast.X) ] in
        Array.for_all Fun.id (Array.mapi (fun x a -> Complex.norm (Complex.sub a w.(x)) < 1e-9) v)
      in
      let ok = ref true in
      for seed = 1 to 6 do
        let data = random_state blocks seed in
        let state =
          Array.init (1 lsl n) (fun x ->
              if
                List.exists
                  (fun b -> List.exists (fun l -> (x lsr ((4 * b) + l)) land 1 = 1) [ 1; 2; 3 ])
                  (List.init blocks Fun.id)
              then Complex.zero
              else
                data.(List.fold_left
                        (fun acc b -> acc lor (((x lsr (4 * b)) land 1) lsl b))
                        0 (List.init blocks Fun.id)))
        in
        let branches = interpret n qubit stmts state in
        List.iter
          (fun m ->
            let want = project n state direct m in
            let mine = List.filter (fun (records, _) -> List.assoc_opt 0 records = Some m) branches in
            let total = List.fold_left (fun acc (_, s) -> acc +. norm2 s) 0. mine in
            if abs_float (total -. norm2 want) > 1e-9 then ok := false;
            List.iter
              (fun (_, s) ->
                (* the holes at rest: every logical 1 and 3 in |0>, logical 2 in |0> on all blocks but at
                   most one, where it is in |+> *)
                let holes1 =
                  List.for_all
                    (fun b -> zero ((4 * b) + 1) s && zero ((4 * b) + 3) s)
                    (List.init blocks Fun.id)
                in
                let twos = List.filter (fun b -> not (zero ((4 * b) + 2) s)) (List.init blocks Fun.id) in
                let holes2 = match twos with [] -> true | [ b ] -> plus ((4 * b) + 2) s | _ -> false in
                (* with the holes taken back to |0>, the product's projection up to a phase and the weight *)
                let s =
                  match twos with
                  | [ b ] ->
                      let q = (4 * b) + 2 in
                      Array.init (1 lsl n) (fun x ->
                          if (x lsr q) land 1 = 1 then Complex.zero
                          else Complex.mul { Complex.re = sqrt 2.; im = 0. } s.(x))
                  | _ -> s
                in
                let inner = ref Complex.zero in
                Array.iteri (fun i a -> inner := Complex.add !inner (Complex.mul (Complex.conj want.(i)) a)) s;
                let w2 = norm2 want and s2 = norm2 s in
                if
                  (not (holes1 && holes2))
                  || (w2 > 1e-12 && abs_float (Complex.norm !inner -. sqrt (w2 *. s2)) > 1e-7)
                then ok := false)
              mine)
          [ 0; 1 ]
      done;
      check (what ^ ": on every branch the product's measurement, with its probability") !ok

let lanes_and_relays () =
  (* two families in one lane: their wires j share block j *)
  (match
     lower_with ~catalog:iceberg_text
       ~layout_text:
         "A Iceberg d=2 wires=[0, 3) per=2 lane=L slot=0\nB Iceberg d=2 wires=[3, 6) per=2 lane=L slot=2\n"
       ~source:(fun body -> String.concat "\n" ([ "program[q: 6, c: 2]:" ] @ body @ [ "" ]))
       [ "  measure Z q[1] X q[4] -> c[0]" ]
   with
  | Error m -> check ("a lane holds its families' wires on its blocks (" ^ m ^ ")") false
  | Ok (r, _) ->
      let text = Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      check "a lane holds its families' wires on its blocks"
        (has text "= catmeasure Z[L[0][1]] X[L[0][3]] on L[0] with ancilla" && has text "(Iceberg[2] L"));
  (match
     try
       Ok
         (Code_layout.parse
            ~declared:(fst (Qec_text_input.parse_catalog iceberg_text))
            "A Iceberg d=2 wires=[0, 3) per=2 lane=L slot=0\nB Iceberg d=2 wires=[3, 6) per=3 lane=L slot=1\n")
     with Code_layout.Invalid m -> Error m
   with
  | Error m ->
      check "families of one lane on the same logical qubits are refused" (has m "share logical qubits")
  | Ok _ -> check "families of one lane on the same logical qubits are refused" false);
  (* one wire a block, three blocks: logical 0 the wire, 1 the X factors' hole, 2 the Z factors' *)
  let layout_text = "Mem Iceberg d=2 wires=[0, 3) per=1\n" in
  relay_case "an X factor relayed through a hole in |0>" ~layout_text ~blocks:3 "Z q[0] X q[1] Z q[2]"
    [ "Copy = catmeasure"; "Out = catmeasure" ];
  relay_case "a Z factor relayed through a hole prepared in |+>" ~layout_text ~blocks:3 "Z q[0] Z q[1] Z q[2]"
    [ "Prep = catmeasure"; "Copy = catmeasure"; "Out = catmeasure" ]

(* ---- 6. run-time block frames ---- *)

(* ppmc's quarter rotation on [axis] (the `|Y+>` gadget), with port anc[anc] and records m[m], m[m + 1] *)
let quarter axis anc m neg =
  let ax = String.concat " " axis in
  [
    Printf.sprintf "  prepare |Y+> -> anc[%d]" anc;
    Printf.sprintf "  measure %s Z anc[%d] -> m[%d]" ax anc m;
    Printf.sprintf "  measure X anc[%d] -> m[%d]" anc (m + 1);
    Printf.sprintf "  when m[%d]:" m;
    Printf.sprintf "    frame %s" ax;
    Printf.sprintf "  when m[%d]:" (m + 1);
    Printf.sprintf "    frame %s" ax;
  ]
  @ if neg then [ Printf.sprintf "  frame %s" ax ] else []

(* ppmc's CX(c, t): the quarters on Z_c X_t, -Z_c, -X_t *)
let cx c t anc m =
  quarter [ Printf.sprintf "Z q[%d]" c; Printf.sprintf "X q[%d]" t ] anc m false
  @ quarter [ Printf.sprintf "Z q[%d]" c ] (anc + 1) (m + 2) true
  @ quarter [ Printf.sprintf "X q[%d]" t ] (anc + 2) (m + 4) true

let block_frames () =
  let layout_text = "Mem Iceberg d=2 wires=[0, 4) per=2\n" in
  let source body = String.concat "\n" ([ "program[q: 4, c: 2]:" ] @ body @ [ "" ]) in
  let body = cx 0 1 0 0 @ cx 1 2 3 6 @ [ "  measure Z q[0] -> c[0]" ] in
  let lowered frames =
    Optional_passes.block_frames.cell := frames;
    Fun.protect
      ~finally:(fun () -> Optional_passes.block_frames.cell := false)
      (fun () -> lower_with ~catalog:iceberg_text ~layout_text ~source body)
  in
  match (lowered false, lowered true) with
  | Error m, _ | _, Error m -> check ("block frames: both lowerings (" ^ m ^ ")") false
  | Ok (plain, _), Ok (framed, log) ->
      let text r = Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      (match Sys.getenv_opt "CAT_MEASURE_DUMP" with
      | Some d ->
          Out_channel.with_open_bin (Filename.concat d "block_frames_plain.qec") (fun oc ->
              output_string oc (text plain));
          Out_channel.with_open_bin (Filename.concat d "block_frames.qec") (fun oc ->
              output_string oc (text framed))
      | None -> ());
      check "block frames: an in-block CX is three Clifford frames, the cross-block CX's single quarters too"
        (count (text framed) "frame clifford on" = 5
        && has (text framed) "frame clifford on Mem[0] Z[Mem[0][0]] X[Mem[0][1]]"
        && List.exists (fun l -> has l "statements of relays") log);
      check "block frames: the printer and the reader agree"
        (text framed = Qec_print.render (Qec_text_input.parse (text framed)));
      check "block frames: the output is admitted"
        (Qec_cat_measure_certificate.validate (Qec_text_input.parse (text framed)) = Ok ());
      (match
         Qec_cat_measure_certificate.validate
           (Qec_text_input.parse
              (replace_once "frame clifford on Mem[0] Z[Mem[0][0]] X[Mem[0][1]]"
                 "frame clifford on Mem[0] Z[Mem[0][0]] X[Mem[1][1]]" (text framed)))
       with
      | Error m -> check "block frames: a Clifford frame across two blocks is refused" (has m "another block")
      | Ok () -> check "block frames: a Clifford frame across two blocks is refused" false
      | exception _ -> check "block frames: a Clifford frame across two blocks is refused" true);
      (* the staged compiler: the premise clifford_frame, declared, or a refusal *)
      let staged premise =
        (* the |Y+> port of the quarter across two blocks comes from a factory *)
        let machine =
          machine_text
          ^ "spec factory:\n\
            \  resource { output_qubits: 6 total, workspace_qubits: 100 total, latency: 1000 ns, gates: 10 \
             total, decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 6 \
             qubits/us }\n"
          ^
          if premise then
            "spec premise.clifford_frame:\n\
            \  resource { latency: 1000 ns, workspace_qubits: 0 total, gates: 0 total, decoders: 0 total, \
             classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 \
             qubits/us }\n\
            \  source \"test: a block's Clifford frame tracked at run time\"\n"
          else ""
        in
        Fun.protect
          ~finally:(fun () -> Expand_premise.premises := [])
          (fun () ->
            match
              Sysc.compile ~maintain:true ~keep_ir:false
                ~opts:(if premise then [ "premise=clifford_frame" ] else [])
                ~machine:(Sysc_machine.of_text machine)
                ~spec_text:
                  "spec program:\n\
                  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: \
                   100000000000000 ns }\n"
                (Qec_text_input.parse (text framed))
            with
            | out -> Ok out
            | exception e -> Error (match e with Failure m -> m | e -> Printexc.to_string e))
      in
      (match staged true with
      | Ok out ->
          check "block frames: the staged compiler lowers a Clifford frame to the premise clifford_frame"
            (List.exists (fun l -> has l "C4 system calls:") out.Compile_output.report)
      | Error m ->
          check
            ("block frames: the staged compiler lowers a Clifford frame to the premise clifford_frame (" ^ m
           ^ ")")
            false);
      (match staged false with
      | Error m ->
          check "block frames: without the premise the staged compiler refuses a Clifford frame"
            (has m "premise clifford_frame")
      | Ok _ -> check "block frames: without the premise the staged compiler refuses a Clifford frame" false);
      check "block frames: every cat-state measurement is made via frame, none without"
        (count (text framed) "= catmeasure" = count (text framed) " via frame"
        && not (has (text plain) " via frame"));
      (* The logical level, on random states of the four wires and on random paths of outcomes (each drawn by
         its probability): the source is CX(0,1), CX(1,2), then M(Z_0).  The last measurement of a lowering is
         the source's: its outcome's probability is the source's, and after it the wires hold the source's
         state for that outcome, the holes and the ports factored out.  Data block b's logical l is qubit
         4b + l (wire w at block w / 2, logical w mod 2), port block p is qubit 8 + p. *)
      let n = 14 in
      let wire_qubit w = (4 * (w / 2)) + (w mod 2) in
      let qubit (f : Qec_ast.lfactor) =
        match (Gexpr.fold f.Qec_ast.patch, Gexpr.fold f.Qec_ast.logical) with
        | Gexpr.Lit b, Gexpr.Lit 0 when f.Qec_ast.lfam = "LogicalAncilla" -> 8 + b
        | Gexpr.Lit b, Gexpr.Lit l when f.Qec_ast.lfam <> "LogicalAncilla" -> (4 * b) + l
        | _ -> failwith "a factor the control does not place"
      in
      let factors t = List.map (fun (f : Qec_ast.lfactor) -> (qubit f, f.Qec_ast.lkind)) t in
      let lit e = match Gexpr.fold e with Gexpr.Lit v -> v | _ -> failwith "a symbolic index" in
      let rng = Random.State.make [| 2609 |] in
      let normalize v =
        let r = sqrt (norm2 v) in
        Array.map (fun a -> Complex.div a { Complex.re = r; im = 0. }) v
      in
      let rec flat = function
        | Qec_ast.Seq (a, b) -> flat a @ flat b
        | Qec_ast.Skip -> []
        | Qec_ast.Stmt st -> [ st ]
        | _ -> failwith "a structure the control does not read"
      in
      (* the source on the four wires: amplitudes indexed by wire bits *)
      let cx c t v = Array.init 16 (fun x -> if (x lsr c) land 1 = 1 then v.(x lxor (1 lsl t)) else v.(x)) in
      let ok = ref true in
      let run (r : Rules1.result) seed =
        let stmts = flat r.Rules1.file.Qec_ast.body in
        let last = List.length (List.filter (function Qec_ast.CatMeasure _ -> true | _ -> false) stmts) in
        let data = random_state 4 seed in
        let source = cx 1 2 (cx 0 1 data) in
        let src_proj m = Array.init 16 (fun x -> if x land 1 = m then source.(x) else Complex.zero) in
        let state =
          ref
            (Array.init (1 lsl n) (fun x ->
                 if List.exists (fun q -> (x lsr q) land 1 = 1) [ 2; 3; 6; 7; 8; 9; 10; 11; 12; 13 ] then
                   Complex.zero
                 else
                   data.(List.fold_left
                           (fun acc w -> acc lor (((x lsr wire_qubit w) land 1) lsl w))
                           0 [ 0; 1; 2; 3 ])))
        in
        let records = ref [] and seen = ref 0 and final = ref (-1) in
        let parity sels =
          List.fold_left
            (fun acc -> function
              | Qec_ast.SelBits (_, b, _) ->
                  let acc = ref acc in
                  for i = lit b.Qec_ast.lo to lit b.Qec_ast.hi - 1 do
                    acc := !acc lxor Option.value ~default:0 (List.assoc_opt i !records)
                  done;
                  !acc
              | _ -> failwith "a selector the control does not read")
            0 sels
        in
        List.iter
          (function
            | Qec_ast.CatMeasure c ->
                incr seen;
                let fs = factors (List.concat c.cmproducts) in
                let p0 = norm2 (project n !state fs 0) in
                if !seen = last && abs_float (p0 -. (norm2 (src_proj 0) /. norm2 source)) > 1e-9 then
                  ok := false;
                let m = if Random.State.float rng 1. < p0 then 0 else 1 in
                if !seen = last then final := m;
                state := normalize (project n !state fs m);
                let lo = lit c.cmout.Qec_ast.lo and hi = lit c.cmout.Qec_ast.hi in
                records := ((lo, m) :: List.init (hi - lo - 1) (fun i -> (lo + 1 + i, 0))) @ !records
            | Qec_ast.CondFrame (sels, t) -> if parity sels = 1 then state := pauli_apply n !state (factors t)
            | Qec_ast.Frame t -> state := pauli_apply n !state (factors t)
            | Qec_ast.CliffordFrame { cfneg; cfaxis } ->
                (* exp(-i pi/4 P), exp(+i pi/4 P) when negative: (1 - i s P)/sqrt 2 *)
                let pv = pauli_apply n !state (factors cfaxis)
                and c = { Complex.re = 0.; im = (if cfneg then 1. else -1.) /. sqrt 2. } in
                state :=
                  Array.mapi
                    (fun x a ->
                      Complex.add
                        (Complex.mul { Complex.re = 1. /. sqrt 2.; im = 0. } a)
                        (Complex.mul c pv.(x)))
                    !state
            | Qec_ast.PrepState (Qec_ast.PSYPlus, Qec_ast.PFresh b) ->
                (* a fresh port in |0>: H, then S *)
                let q = 8 + lit b.Qec_ast.lo and r = { Complex.re = 1. /. sqrt 2.; im = 0. } in
                let v = !state in
                state :=
                  Array.init (1 lsl n) (fun x ->
                      let a0 = v.(x land lnot (1 lsl q)) and a1 = v.(x lor (1 lsl q)) in
                      if (x lsr q) land 1 = 0 then Complex.mul r (Complex.add a0 a1)
                      else Complex.mul Complex.i (Complex.mul r (Complex.sub a0 a1)))
            | Qec_ast.Alloc _ | Qec_ast.Decode _ | Qec_ast.StoreSrc _ -> ()
            | _ -> failwith "a statement the control does not read")
          stmts;
        (* the wires hold the source's state for the final outcome, the other qubits a product *)
        let want = normalize (src_proj !final) in
        let fidelity = ref 0. in
        for rest = 0 to (1 lsl n) - 1 do
          if List.for_all (fun w -> (rest lsr wire_qubit w) land 1 = 0) [ 0; 1; 2; 3 ] then begin
            let a = ref Complex.zero in
            for d = 0 to 15 do
              let x =
                List.fold_left
                  (fun acc w -> acc lor (((d lsr w) land 1) lsl wire_qubit w))
                  rest [ 0; 1; 2; 3 ]
              in
              a := Complex.add !a (Complex.mul (Complex.conj want.(d)) !state.(x))
            done;
            fidelity := !fidelity +. Complex.norm2 !a
          end
        done;
        if !final < 0 || abs_float (!fidelity -. 1.) > 1e-9 then ok := false
      in
      for seed = 1 to 24 do
        run plain seed;
        run framed seed
      done;
      check "block frames: at the logical level both lowerings are the source, on every path drawn" !ok

(* ---- 7. trip arms ---- *)

(* Two wires that move apart with the loop index are not one wire plus numbers: the product is
   placed at each of the loop's trips, one arm a trip, on two blocks or on one. *)
let trip_arms () =
  match lower [ "  for 0 <= k < 3:"; "    measure Z q[k] Z q[5 - k] -> c[k]" ] with
  | Error m -> check ("trip arms: the loop is lowered (" ^ m ^ ")") false
  | Ok (r, _) -> (
      let text = Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      check "trip arms: one arm a trip, each on the blocks of its trip"
        (count text "rv_catChoice" = 3
        && has text "Arm0 = catmeasure Z[Mem[0][0]] Z[Mem[2][1]] on Mem[0], Mem[2] stitch=4 with ancilla"
        && has text "Arm1 = catmeasure Z[Mem[0][1]] Z[Mem[2][0]] on Mem[0], Mem[2] stitch=4 with ancilla"
        && has text "Arm2 = catmeasure Z[Mem[1][0]] Z[Mem[1][1]] on Mem[1] with ancilla");
      check "trip arms: the output is admitted"
        (Qec_cat_measure_certificate.validate (Qec_text_input.parse text) = Ok ());
      match
        Sysc.compile ~maintain:true ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine_text)
          ~spec_text (Qec_text_input.parse text)
      with
      | out ->
          check "trip arms: the staged compiler lowers the output"
            (List.exists (fun l -> has l "C4 system calls:") out.Compile_output.report)
      | exception e ->
          check
            ("trip arms: the staged compiler lowers the output ("
            ^ (match e with Failure m -> m | e -> Printexc.to_string e)
            ^ ")")
            false)

(* A wire written with an exact quotient, `(6·k + 3)/3 = 2·k + 1`, is the other wire plus one: the
   product has its arms by residues though the loop's bound is the gadget's argument. *)
let quotient_wires () =
  let source body =
    String.concat "\n"
      ([
         "gadget pairs(n, base):";
         "  for 0 <= k < n:";
         "    measure Z q[base + 2·k] Z q[base + (6·k + 3)/3] -> c[k]";
         "program[q: 6, c: 8]:";
       ]
      @ body @ [ "" ])
  in
  match lower_with ~source [ "  pairs(2, 1)" ] with
  | Error m -> check ("quotient wires: the gadget is lowered (" ^ m ^ ")") false
  | Ok (r, _) ->
      let text = Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      check "quotient wires: one arm a residue, on one block or on two"
        (count text "rv_catChoice" = 2
        && count text "Arm0 = catmeasure" = 1
        && count text "Arm1 = catmeasure" = 1
        && has text "stitch=4")

(* Two wires of a gadget's two formals are independent: one arm for each pair of their residues. *)
let two_classes () =
  let source body =
    String.concat "\n"
      ([ "gadget two(a, b):"; "  measure Z q[a] Z q[b] -> c[0]"; "program[q: 6, c: 8]:" ] @ body @ [ "" ])
  in
  match lower_with ~source [ "  two(0, 3)"; "  two(1, 4)" ] with
  | Error m -> check ("two classes: the gadget is lowered (" ^ m ^ ")") false
  | Ok (r, _) ->
      let text = Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      (* a and b are independent: their blocks may be one, so each pair of residues has an arm where
         they differ and, unless the two factors would be one qubit there, one where they are one
         block: 2 + 2 + 1 + 1 arms, each selected by both residues and the blocks' equality *)
      check
        "two classes: one arm for each pair of residues and each case of the blocks, each selected by all \
         three"
        (List.for_all (fun i -> count text (Printf.sprintf "Arm%d = catmeasure" i) = 1) [ 0; 1; 2; 3; 4; 5 ]
        && count text "Arm6 = catmeasure" = 0
        && count text "rv_catChoice" = 18
        && count text "Six LogicDataMerged0Cat1Arm1 = catmeasure" = 1
        && count text "Six LogicDataMerged0Cat1Arm3 = catmeasure" = 1)

(* ---- 8. blocks told apart ---- *)

(* The cat-state measurements of a lowered program in the order they run, each as its blocks and its wires. *)
let measured (file : Qec_ast.qec_file) : (int list * int list) list =
  let out = ref [] in
  let rec run env = function
    | Qec_ast.Stmt (Qec_ast.CatMeasure c) ->
        let value = Prog_ast.eval_e env in
        let wire (f : Qec_ast.lfactor) = (2 * value f.patch) + value f.logical in
        let blocks = List.map (fun (_, patch) -> value patch) c.cmblocks in
        out := (blocks, List.map wire (List.concat c.cmproducts)) :: !out
    | Qec_ast.Seq (a, b) ->
        run env a;
        run env b
    | Qec_ast.ForRange (v, lo, hi, body) ->
        for i = Prog_ast.eval_e env lo to Prog_ast.eval_e env hi - 1 do
          run ((v, i) :: env) body
        done
    | Qec_ast.Call (name, args) ->
        let g = List.find (fun g -> g.Qec_ast.gname = name) file.gadgets in
        run
          (List.combine
             (List.map (function Qec_ast.FIdx v | Qec_ast.FFam (v, _, _) -> v) g.Qec_ast.gformals)
             (List.map (Prog_ast.eval_e env) args))
          g.gbody
    | _ -> ()
  in
  run [] file.body;
  List.rev !out

(* The product of wires a·k + b and c·k + d for k < n: in the program itself, where a wire may be a number, or in
   a gadget, where n is an argument and every wire is counted from the register's base. *)
let told_apart_case ~in_gadget (letter, (a, b), (c, d), n) =
  let loop bound =
    [
      Printf.sprintf "  for 0 <= k < %s:" bound;
      Printf.sprintf "    measure %s q[%d·k + %d] %s q[%d·k + %d] -> c[k]" letter a b letter c d;
    ]
  in
  let source body =
    String.concat "\n"
      ((if in_gadget then "gadget pair(n):" :: loop "n" else []) @ [ "program[q: 24, c: 8]:" ] @ body @ [ "" ])
  in
  let body = if in_gadget then [ Printf.sprintf "  pair(%d)" n ] else loop (string_of_int n) in
  let layout_text = "Mem SixTwoTwo d=2 wires=[0, 24)\n" in
  match lower_with ~layout_text ~source body with
  | Error m -> Error m
  | Ok (r, _) -> (
      let text = Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      let file = Qec_text_input.parse text in
      let want = List.init n (fun k -> List.sort compare [ (a * k) + b; (c * k) + d ]) in
      let got = measured file in
      if List.map (fun (_, wires) -> List.sort compare wires) got <> want then Error "other products"
      else if
        List.exists
          (fun (blocks, wires) ->
            List.sort compare blocks <> List.sort_uniq compare (List.map (fun w -> w / 2) wires))
          got
      then Error "a product on other blocks"
      else
        let machine = Sysc_machine.of_text machine_text in
        Sysc.reset_pass_state ();
        match
          Sysc_expand.expand_file ~code:(List.hd file.codes) ~machine ~data_family:"Mem"
            ~data_blocks:(Gexpr.Lit 12) file
        with
        | _ -> Ok text
        | exception Failure m -> Error m)

let told_apart () =
  (match told_apart_case ~in_gadget:false ("Z", (0, 0), (1, 1), 4) with
  | Error m -> check ("blocks told apart: wires 0 and k + 1 (" ^ m ^ ")") false
  | Ok text ->
      check "blocks told apart: wires 0 and k + 1 have an arm for the trip where they share a block"
        (count text "= catmeasure" = 3 && has text "Z[Mem[0][0]] Z[Mem[0][1]] on Mem[0] with"));
  let random = Random.State.make [| 20270102 |] in
  let below = Random.State.int random in
  let rec case () =
    let a, b, c, d, n = (below 4, below 7, below 4, below 7, 1 + below 5) in
    if List.exists (fun k -> (a * k) + b = (c * k) + d) (List.init n Fun.id) then case ()
    else ((if below 2 = 0 then "X" else "Z"), (a, b), (c, d), n)
  in
  let failed = ref [] in
  for _ = 1 to 300 do
    let ((letter, (a, b), (c, d), n) as case) = case () in
    List.iter
      (fun in_gadget ->
        match told_apart_case ~in_gadget case with
        | Ok _ -> ()
        | Error m ->
            failed := Printf.sprintf "%s on %d·k + %d and %d·k + %d, k < %d: %s" letter a b c d n m :: !failed)
      [ false; true ]
  done;
  List.iter print_endline !failed;
  check "blocks told apart: 300 random products are measured once a trip, on their own blocks" (!failed = [])

let () =
  (match lower [ "  measure Z q[0] Z q[1] -> c[0]"; "  measure X q[1] X q[2] -> c[1]"; "  sweep(3, 2)" ] with
  | Error m -> check ("the program is lowered (" ^ m ^ ")") false
  | Ok (r, log) -> (
      check "nothing is refused or dropped" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
      let file = (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
      let text = Qec_print.render file in
      (match Sys.getenv_opt "CAT_MEASURE_DUMP" with
      | Some d ->
          Out_channel.with_open_bin (Filename.concat d "cat_measure_pass.qec") (fun oc ->
              output_string oc text)
      | None -> ());
      (* 1 *)
      check "a product on one block is one statement on it"
        (has text "= catmeasure Z[Mem[0][0]] Z[Mem[0][1]] on Mem[0] with ancilla");
      check "a product on two blocks is one stitched statement"
        (has text "Six+Six "
        && has text "= catmeasure X[Mem[0][1]] X[Mem[1][0]] on Mem[0], Mem[1] stitch=4 with ancilla");
      check "its flip is a frame update of the part on the first block"
        (has text " X[Mem[0][1]]\n" && count text "frame on c[" >= 1);
      check "a wire that depends on the argument has one arm a residue"
        (count text "rv_catChoice" = 2
        && count text "Arm0 = catmeasure" = 1
        && count text "Arm1 = catmeasure" = 1);
      check "no merge is left"
        ((not (has text "= merge ")) && List.exists (fun l -> has l "0 merges or surgeries left") log);
      (* 2: Z[0]Z[1], X[1], X[0], Z[0], Z[1] *)
      let rows =
        match List.filter_map (function Qec_ast.SCat d -> Some d | _ -> None) file.Qec_ast.fsurgery with
        | [ d ] ->
            List.map
              (fun (r : Qec_ast.cat_row) -> Cat_measure_certificate.product_pretty r.Qec_ast.cglogical)
              d.Qec_ast.crows
        | _ -> []
      in
      check "the rows used are declared, and no other" (rows = [ "X[0]"; "Z[1]"; "Z[0]"; "X[1]"; "Z[0] Z[1]" ]);
      (* 3 *)
      check "the output is admitted" (Qec_cat_measure_certificate.validate (Qec_text_input.parse text) = Ok ());
      match
        Sysc.compile ~maintain:true ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine_text)
          ~spec_text (Qec_text_input.parse text)
      with
      | out ->
          check "the staged compiler lowers the output"
            (List.exists (fun l -> has l "C4 system calls:") out.Compile_output.report)
      | exception e ->
          check
            ("the staged compiler lowers the output ("
            ^ (match e with Failure m -> m | e -> Printexc.to_string e)
            ^ ")")
            false));
  (* 4 *)
  (match lower [ "  measure Z q[0] Z q[2] Z q[4] -> c[0]" ] with
  | Error m -> check "a product on three blocks is refused" (has m "is on 3 blocks")
  | Ok _ -> check "a product on three blocks is refused" false);
  (match lower [ "  measure Y q[0] Y q[1] -> c[0]" ] with
  | Error m ->
      check "a product without a declared representative is refused"
        (has m "gives no representative of `Y[0] Y[1]`")
  | Ok _ -> check "a product without a declared representative is refused" false);
  lanes_and_relays ();
  block_frames ();
  trip_arms ();
  quotient_wires ();
  two_classes ();
  told_apart ();
  if !fails > 0 then (
    Printf.printf "%d FAILED\n" !fails;
    exit 1)
  else print_endline "cat measure pass: all checks hold"
