(* `literal-members` (Expand_checks.members_enumerated; off by default; GidneyEkera2021 F18).

   A table word's fan-out onto targets in mixed radix, `for j < W: if (T[0] >> j) % 2 = 1: CX(q[0], q[1 + k%2 + 3*(k/2)])`
   with k = W - (j + 1), fused by `fuse-fanout` into a family merge whose member patch has no linear form.  Checked:
   - the prover on its own: distinct values over a literal range are proved, a repeat, a symbolic range, a summand
     naming another variable and an empty range are not;
   - the compiled merge: without the option its members are not proved distinct and run one after another on one
     check qubit; with it the family runs through the cat, every member's gates of a round at one time, and the round's period
     does not depend on W;
   - the compiler's own C2 certificate accepts both forms (a compile that fails C2 raises). *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let has = Prog.contains_sub

(* the targets 1 + k%2 + 3*(k/2): 1, 2, 4, 5, 7, 8, ... for k = 0, 1, 2, ... *)
let target w = Printf.sprintf "1+((%d-(j+1)) mod 2)+((%d-(j+1))//2)·3" w w

let span w =
  1
  + (let k = w - 1 in
     (k mod 2) + (3 * (k / 2)))
  + 1

let cx_row w =
  let t = target w in
  String.concat "\n"
    [
      Printf.sprintf "arrays  T\n\nprogram[q: %d, c: 1]:\n  for 0 <= j < %d:\n    if (T[0] >> j) %% 2 = 1:"
        (span w) w;
      "      prepare |Y+> -> anc[3·j]";
      Printf.sprintf "      measure Z q[0] X q[%s] Z anc[3·j] -> m[6·j]" t;
      "      measure X anc[3·j] -> m[6·j+1]";
      "      when m[6·j]:";
      Printf.sprintf "        frame Z q[0] X q[%s]" t;
      "      when m[6·j+1]:";
      Printf.sprintf "        frame Z q[0] X q[%s]" t;
      "      prepare |Y+> -> anc[3·j+1]";
      "      measure Z q[0] Z anc[3·j+1] -> m[6·j+2]";
      "      measure X anc[3·j+1] -> m[6·j+3]";
      "      when m[6·j+2]:";
      "        frame Z q[0]";
      "      when m[6·j+3]:";
      "        frame Z q[0]";
      "      frame Z q[0]";
      "      prepare |Y+> -> anc[3·j+2]";
      Printf.sprintf "      measure X q[%s] Z anc[3·j+2] -> m[6·j+4]" t;
      "      measure X anc[3·j+2] -> m[6·j+5]";
      "      when m[6·j+4]:";
      Printf.sprintf "        frame X q[%s]" t;
      "      when m[6·j+5]:";
      Printf.sprintf "        frame X q[%s]" t;
      Printf.sprintf "      frame X q[%s]" t;
      "";
    ]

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
    "seam-layer";
    "seam-rounds";
  ]

let compile text opts =
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
      ~spec_text (Qec_text_input.parse text)
  in
  Sys_render.render out.Compile_output.file

let lines s = String.split_on_char '\n' s

(* the literal periods of the merges' round loops (r = 5 trips) *)
let periods listing =
  let key = " < 5 every " in
  List.filter_map
    (fun l ->
      if (not (has "rv_s" l)) || not (has key l) then None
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

(* the prover on its own *)
let () =
  let open Gexpr in
  let k = Sub (Lit 8, Add (Var "j", Lit 1)) in
  let fan ?(lo = Lit 0) ?(hi = Lit 8) patch =
    {
      Qec_ast.fbinder = "j";
      flo = lo;
      fhi = hi;
      fmask = Lit 1;
      finput = false;
      fsrc = None;
      frec = None;
      ffactor =
        {
          Qec_ast.lfam = "LogicData";
          patch;
          logical = Lit 0;
          lkind = Qppm_ast.X;
          bound_depth = 0;
          lsel = None;
        };
    }
  in
  let mixed = Add (Var "base", Add (Mod (k, Lit 4), Mul (Div (k, Lit 4), Lit 7))) in
  let proved ?lo ?hi p = Expand_checks.members_enumerated (fan ?lo ?hi p) (fold p) in
  check "off: nothing is counted" (not (proved mixed));
  Expand_checks.literal_members := true;
  check "GE2021's leaf targets k%4 + 7*(k/4), k = 8 - (j + 1): distinct over j < 8" (proved mixed);
  check "a repeat (k%4 over j < 8) is not distinct" (not (proved (Add (Var "base", Mod (k, Lit 4)))));
  check "a symbolic range is not counted" (not (proved ~hi:(Var "W") mixed));
  check "a summand naming another variable with j is not counted"
    (not (proved (Add (Var "base", Mod (Add (Var "j", Var "x"), Lit 4)))));
  check "one member is not a family to prove" (not (proved ~hi:(Lit 1) mixed));
  Expand_checks.literal_members := false

(* the compiled word write *)
let () =
  try
    let w4 = qec_of (cx_row 4) and w8 = qec_of (cx_row 8) in
    check "the fan-out is one family merge with a mixed-radix member patch"
      (has "PROD j from 0 to 4" w4 && has "%2" w4);
    let off = compile w4 []
    and on4 = compile w4 [ "literal-members" ]
    and on8 = compile w8 [ "literal-members" ] in
    (* a member loop of the merge's checks with a period: its members one after another (the frame loops after the
       merge, `rv_fan_g`, are not the merge's) *)
    let serial l =
      List.exists
        (fun x -> has "for 0 <= rv_fan" x && (not (has "rv_fan_g" x)) && not (has "every 0 ns" x))
        (lines l)
    in
    check "off: the members are not proved distinct, so they run one after another" (serial off);
    check "on: the family runs through a cat, its members' gates of a round at one time"
      (has "rv_cat" on4 && not (serial on4));
    let p4 = periods on4 and p8 = periods on8 and poff = periods off in
    check
      (Printf.sprintf "on: the merges' round periods (%s at W = 4, %s at W = 8) do not depend on W"
         (String.concat "," (List.map string_of_int p4))
         (String.concat "," (List.map string_of_int p8)))
      (p4 <> [] && List.sort compare p4 = List.sort compare p8);
    check
      (Printf.sprintf "on: the word write's round is shorter (%d ns against %d ns off)"
         (List.fold_left max 0 p4) (List.fold_left max 0 poff))
      (List.fold_left max 0 p4 < List.fold_left max 0 poff)
  with e -> check ("compile: " ^ Printexc.to_string e) false

let () = if !fails > 0 then exit 1
