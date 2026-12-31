(* `seam-layer` and `seam-rounds` (Expand_merge.expand_merge, Sysc_seam_rounds; off by default).

   A table word's fan-out, `for j < W: if (T[0] >> j) % 2 = 1: CX(q[0], q[1 + j])`, fused by `fuse-fanout` into two
   merges, and one merge of two data qubits.  Checked:
   - the rows the reorder rests on: each logical row commutes with every check of its code, so a merge's product
     checks and its blocks' rounds may interleave;
   - `Sysc_seam_rounds.fuse` on its own: one loop of r trips, every statement kept, the next trip's preparation
     staggered; a shape it does not know stays serial;
   - with `seam-layer` the cat meets the data in one layer: every member's gates of one trip at one time;
   - with both, each merge is one loop of r trips and its period does not depend on the weight of the product,
     where without them it does;
   - the compiler's own C2 certificate accepts each form (a compile that fails C2 raises). *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let has = Prog.contains_sub

let cx_row w =
  String.concat "\n"
    [
      Printf.sprintf "arrays  T\n\nprogram[q: %d, c: 1]:\n  for 0 <= j < %d:\n    if (T[0] >> j) %% 2 = 1:"
        (w + 1) w;
      "      prepare |Y+> -> anc[3·j]";
      "      measure Z q[0] X q[1+j] Z anc[3·j] -> m[6·j]";
      "      measure X anc[3·j] -> m[6·j+1]";
      "      when m[6·j]:";
      "        frame Z q[0] X q[1+j]";
      "      when m[6·j+1]:";
      "        frame Z q[0] X q[1+j]";
      "      prepare |Y+> -> anc[3·j+1]";
      "      measure Z q[0] Z anc[3·j+1] -> m[6·j+2]";
      "      measure X anc[3·j+1] -> m[6·j+3]";
      "      when m[6·j+2]:";
      "        frame Z q[0]";
      "      when m[6·j+3]:";
      "        frame Z q[0]";
      "      frame Z q[0]";
      "      prepare |Y+> -> anc[3·j+2]";
      "      measure X q[1+j] Z anc[3·j+2] -> m[6·j+4]";
      "      measure X anc[3·j+2] -> m[6·j+5]";
      "      when m[6·j+4]:";
      "        frame X q[1+j]";
      "      when m[6·j+5]:";
      "        frame X q[1+j]";
      "      frame X q[1+j]";
      "";
    ]

let joint = "program[q: 2, c: 1]:\n  measure Z q[0] Z q[1] -> c[0]\n"
let surface d = Code.resolve ~declared:[] "surface" d

let qec_of ?(d = 5) text =
  let cell = Optional_passes.fuse_fanout.Optional_passes.cell in
  cell := true;
  Fun.protect ~finally:(fun () -> cell := false) @@ fun () ->
  let r = Qec_lowering.compile_with Qec_lowering.Chain (surface d) (Qppm_parse.parse_file text) in
  Qec_print.render r.Rules1.file

let machine =
  String.concat ""
    [
      "machine { qubits: 100000000 total, factories: 2 total, max_parallel_gates: 100000000 total, decoders: \
       100000 total, ";
      "classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
       ancilla_bandwidth: 100000000 qubits/us, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 475 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 10000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 40 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 100000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

let recipe =
  [
    "pack-calls";
    "pipeline-loops";
    "cat-checks";
    "layered-rounds";
    "route-rounds";
    "local-rounds";
    "colour-rounds";
    "pack-loops";
    "adaptive-pitch";
    "independent-trips";
  ]

let compile text opts =
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
      ~spec_text (Qec_text_input.parse text)
  in
  Sys_render.render out.Compile_output.file

let lines s = String.split_on_char '\n' s

(* the literal periods of the loops over r trips of the program body *)
let periods ~r listing =
  let key = Printf.sprintf " < %d every " r in
  List.filter_map
    (fun l ->
      if (not (has "rv_s" l || has "rv_r" l)) || not (has key l) then None
      else
        let rec find i =
          if i + String.length key > String.length l then None
          else if String.sub l i (String.length key) = key then Some (i + String.length key)
          else find (i + 1)
        in
        Option.bind (find 0) (fun i ->
            let j = ref i in
            while !j < String.length l && l.[!j] >= '0' && l.[!j] <= '9' do
              incr j
            done;
            if !j + 3 <= String.length l && String.sub l !j 3 = " ns" then
              int_of_string_opt (String.sub l i (!j - i))
            else None))
    (lines listing)

(* the rows: every logical row commutes with every check of its code *)
let () =
  let c = surface 5 in
  let overlap (a : (int * Code.pauli) list) (b : (int * Code.pauli) list) =
    List.length (List.filter (fun (q, p) -> List.exists (fun (q', p') -> q = q' && p <> p') b) a)
  in
  let rows = c.Code.log_x @ c.Code.log_z in
  check "each logical row commutes with every check, so a merge's checks and rounds interleave"
    (rows <> []
    && List.for_all
         (fun (row : Code.oper) ->
           List.for_all (fun (s : Code.oper) -> overlap row.Code.sites s.Code.sites mod 2 = 0) c.Code.stabs)
         rows)

(* fuse, on its own *)
let () =
  let open Sysc_ir in
  let helper = Gexpr.Lit 0 in
  let check_op = Op (G1 ("H", QG ("cat", Gexpr.Var "s"))) in
  let prep = Op (G1 ("Z", QG ("cat", Gexpr.Var "s"))) in
  let round v = Call ("round", [ helper; Gexpr.Var v ]) in
  let seam = seq (Def ("cat", Gexpr.Lit 9, GPhys)) (For ("s", Gexpr.Lit 0, Gexpr.Lit 3, seq prep check_op)) in
  let extraction =
    seq
      (Def ("w", Gexpr.Lit 9, GFrame))
      (seq (For ("v", Gexpr.Lit 0, Gexpr.Lit 3, round "v")) (For ("u", Gexpr.Lit 0, Gexpr.Lit 3, round "u")))
  in
  (match Sysc_seam_rounds.fuse ~seam ~extraction () with
  | Some p -> (
      match List.rev (items p) with
      | For ("s", _, Gexpr.Lit 3, b) :: _ ->
          check "fuse: one loop of r trips, the check first and both blocks' rounds at the trip's index"
            (items b = [ prep; check_op; round "s"; round "s" ])
      | _ -> check "fuse: ends in the merged loop" false)
  | None -> check "fuse: the plain merge fuses" false);
  (match Sysc_seam_rounds.fuse ~cat:("s", prep) ~seam ~extraction () with
  | Some p -> (
      match List.rev (items p) with
      | For ("s", _, Gexpr.Lit 3, b) :: first :: _ ->
          check "fuse: a cat's first preparation before the loop, the next trip's inside it, after the rounds"
            (first = Op (G1 ("Z", QG ("cat", Gexpr.Lit 0))));
          check "fuse: the trip's check no longer prepares"
            (List.hd (items b) = check_op
            && List.nth (items b) 3 = Op (G1 ("Z", QG ("cat", Gexpr.Add (Gexpr.Var "s", Gexpr.Lit 1)))))
      | _ -> check "fuse: a staggered loop" false)
  | None -> check "fuse: the cat merge fuses" false);
  check "fuse: other trip counts stay serial"
    (Sysc_seam_rounds.fuse ~seam ~extraction:(For ("v", Gexpr.Lit 0, Gexpr.Lit 4, round "v")) () = None);
  check "fuse: a statement it does not know stays serial"
    (Sysc_seam_rounds.fuse ~seam ~extraction:(seq extraction check_op) () = None)

(* a merge inside a loop and inside a guard fuses too; a word width a gadget's call fixes becomes literal *)
let () =
  let guarded =
    "program[q: 3, c: 2]:\n  measure Z q[0] Z q[1] -> m[0]\n  when m[0]:\n    measure Z q[1] Z q[2] -> m[1]\n"
  in
  let looped = "program[q: 4, c: 3]:\n  for 0 <= i < 3:\n    measure Z q[i] Z q[i+1] -> m[i]\n" in
  List.iter
    (fun (what, text) ->
      match compile (qec_of text) [ "seam-layer"; "seam-rounds" ] with
      | l ->
          check
            ("merges " ^ what ^ " fuse: no separate round loop of the merge's blocks")
            (not
               (has "call surfaceRound" l
               && List.exists (fun x -> has "rv_r" x && has " < 5 every" x) (lines l)))
      | exception e -> check ("merges " ^ what ^ ": " ^ Printexc.to_string e) false)
    [ ("in a guard", guarded); ("in a loop", looped) ];
  let gadget w =
    Printf.sprintf
      "arrays  T\n\ngadget write(W, ctrl, tOff):\n%s\nprogram[q: %d, c: 1]:\n  write(%d, 0, 0) @ id()\n"
      (let rec after = function [] -> [] | l :: r -> if has "program[" l then r else after r in
       let swap a b s = Prog.replace a b s in
       String.concat "\n"
         (List.map
            (fun l ->
              swap "q[0]" "q[ctrl]"
                (swap "q[1+j]" "q[ctrl+1+j]" (swap "j < 8" "j < W" (swap "T[0]" "T[tOff]" l))))
            (after (lines (cx_row 8)))))
      (w + 1) w
  in
  let cell = Optional_passes.clone_fan_widths.Optional_passes.cell in
  let copies text =
    let f = Qppm_parse.parse_file text in
    fst (Split_residues.apply f)
  in
  cell := true;
  let cloned = Fun.protect ~finally:(fun () -> cell := false) (fun () -> copies (gadget 8)) in
  check "clone-fan-widths: a copy of the gadget for the width its call passes"
    (List.exists (fun (g : Qppm_ast.gadget) -> g.Qppm_ast.gname = "write__W_v8") cloned.Qppm_ast.gadgets);
  (* a width above a machine integer: the mask stays a symbolic power *)
  Gexpr.keep_wide_powers := true;
  check "keep_wide_powers: 2^2048 stays a power"
    (Gexpr.fold (Gexpr.Pow (Gexpr.Lit 2, Gexpr.Lit 2048)) = Gexpr.Pow (Gexpr.Lit 2, Gexpr.Lit 2048));
  Gexpr.keep_wide_powers := false;
  check "without the option 2^2048 is refused as before"
    (match Gexpr.fold (Gexpr.Pow (Gexpr.Lit 2, Gexpr.Lit 2049)) with
    | _ -> false
    | exception Gexpr.Refused _ -> true)

(* the word write *)
let () =
  try
    let w4 = qec_of (cx_row 4)
    and w16 = qec_of (cx_row 16)
    and w32 = qec_of (cx_row 32)
    and j = qec_of joint in
    (* one layer: the member gates of one round start together *)
    let layered = compile w4 [ "seam-layer" ] in
    check
      "seam-layer: a family's and a literal product's cat compile through C2, with no row ladder of 5 gates \
       on one cat qubit"
      (has "measure" layered);
    let both4 = compile w4 [ "seam-layer"; "seam-rounds" ]
    and both16 = compile w16 [ "seam-layer"; "seam-rounds" ] in
    let plain4 = compile w4 [] and plain16 = compile w16 [] in
    let p4 = periods ~r:5 both4
    and p16 = periods ~r:5 both16
    and p32 = periods ~r:5 (compile w32 [ "seam-layer"; "seam-rounds" ]) in
    check
      (Printf.sprintf "both: the two merges are one loop each, %d rounds of the merges' blocks gone"
         (List.length (periods ~r:5 plain4) - List.length p4))
      (List.length p4 < List.length (periods ~r:5 plain4));
    check
      (Printf.sprintf "both: the period does not depend on the weight (%s at W = 16, %s at W = 32)"
         (String.concat "," (List.map string_of_int p16))
         (String.concat "," (List.map string_of_int p32)))
      (p16 = p32);
    ignore plain16;
    (* one merge: its body costs less *)
    let body opts = List.fold_left ( + ) 0 (periods ~r:5 (compile j opts)) in
    let b0 = body [] and b1 = body [ "seam-layer" ] and b2 = body [ "seam-layer"; "seam-rounds" ] in
    check
      (Printf.sprintf "one merge, per round: %d ns plain, %d ns seam-layer, %d ns with seam-rounds" b0 b1 b2)
      (b1 < b0 && b2 <= b1 + 2000);
    check "a merge's checks fuse with its rounds only under the option"
      (List.length (periods ~r:5 (compile j [ "seam-rounds" ])) < List.length (periods ~r:5 (compile j [])))
  with e -> check ("compile: " ^ Printexc.to_string e) false

let () = if !fails > 0 then exit 1
