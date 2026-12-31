(* `bit-slots` (Span_bounds.bit_slots; off by default): a span charges a bit of a parameter table as set.

   A gadget that updates a frame under each of four bits of a table `T`, and a gadget that calls it three times
   at three offsets of the table, on the toy canonical lifted-product code [[100, 26, 4]].  The update under a
   bit is a loop of `T[..] / 2 % 2` trips.  Checked:
   - off (with `trip-clocks`): the loop over the four bits has a step that reads the table, the gadget a span
     that reads it, and the loop over the three calls a step that reads it;
   - on: no step, no span and no time stamp reads the table; the loops have periods; the trip count of an update
     still reads its bit, so what runs is the same;
   - the bound itself (`Span_bounds.bits_bound`): on expressions of the forms a span takes, at tables drawn at
     random, the upper bound is at least the expression and the lower bound at most, and neither reads a table
     where every read is under `% 2`. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n%!" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n%!" what)

let has = Prog.contains_sub

let source =
  String.concat "\n"
    [
      "gadget g(a, t):";
      "  for 0 <= l < 4:";
      "    if (T[t+l] >> 1) % 2 = 1:";
      "      frame Z q[a]";
      "";
      "gadget h(a, n):";
      "  for 0 <= k < n:";
      "    g(a, 4·k) @ id()";
      "";
      "program[q: 20, c: 1]:";
      "  h(0, 3) @ id()";
      "";
    ]

let toy =
  let c =
    match Lp_canonical.canonical ~pivots:[ 2; 3 ] (Lp_canonical.find_named "toy") with
    | Ok c -> c
    | Error m -> failwith m
  in
  Lp_canonical.block ~name:"Toy" ~d:4 c

let qec =
  let source = Qppm_parse.parse_file source in
  let catalog =
    Qec_text_input.parse
      (String.concat "\n"
         (("codes:" :: Qec_print.code_lines toy)
         @ [ ""; "program[LogicData: 1, c: 0, ancilla: 0] (Toy[1] LogicData):"; "  skip"; "" ]))
  in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let declared = Code.resolve ~declared:source.Qppm_ast.codes_decl "Toy" 4 in
  Lowering_context.wires_per_block := Some 20;
  Fun.protect ~finally:(fun () -> Lowering_context.wires_per_block := None) @@ fun () ->
  Qec_print.render (Qec_lowering.compile_with (Qec_lowering.R1 "test") declared source).Rules1.file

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
  String.concat ""
    (List.map
       (fun u ->
         Printf.sprintf
           "spec %s:\n\
           \  resource { qubits_min: 1 total, qubits: 100000000 total, runtime_min: 0 ns, runtime: \
            100000000000000 ns%s }\n"
           u
           (if u = "program" then ""
            else
              ", gates: 100000000 total, factories: 2 total, decoders: 100000 total, \
               classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
               ancilla_bandwidth: 100000000 qubits/us"))
       [ "g"; "h"; "program" ])

let recipe =
  [
    "pack-calls";
    "pipeline-loops";
    "cat-checks";
    "layered-rounds";
    "route-rounds";
    "colour-rounds";
    "pack-loops";
    "adaptive-pitch";
    "independent-trips";
    "fan-ladders";
    "seam-layer";
    "actual-services";
    "trip-clocks";
  ]

let compile opts =
  Sys_render.render
    (Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
       ~spec_text (Qec_text_input.parse qec))
      .Compile_output.file

let lines s = String.split_on_char '\n' s

(* the part of a loop's header after ` step `, and the part of a gadget's header after ` spans ` *)
let after key l =
  let n = String.length key in
  let rec go i =
    if i + n > String.length l then None
    else if String.sub l i n = key then Some (String.sub l (i + n) (String.length l - i - n))
    else go (i + 1)
  in
  go 0

let reads_table s = has "T[" s
let steps listing = List.filter_map (after " step ") (List.filter (fun l -> has "for " l) (lines listing))
let spans listing = List.filter_map (after " spans ") (List.filter (fun l -> has "gadget " l) (lines listing))

(* the text between a statement's `@` and its ` ns  ` *)
let stamp_exprs listing =
  List.filter_map
    (fun l ->
      let l = String.trim l in
      if String.length l > 0 && l.[0] = '@' then
        let key = " ns  " and n = 5 in
        let rec go i =
          if i + n > String.length l then Some l
          else if String.sub l i n = key then Some (String.sub l 0 i)
          else go (i + 1)
        in
        go 0
      else None)
    (lines listing)

let counts listing = List.filter (fun l -> has "for " l && has "< T[" l) (lines listing)

(* ---- the bound ---- *)
open Gexpr

let rec eval (table : int -> int) (env : (string * int) list) (e : expr) : int =
  match e with
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> eval table env a + eval table env b
  | Sub (a, b) -> max 0 (eval table env a - eval table env b)
  | Mul (a, b) -> eval table env a * eval table env b
  | Div (a, b) -> eval table env a / eval table env b
  | Mod (a, b) -> eval table env a mod eval table env b
  | Arr (_, i) -> table (eval table env i)
  | Sum (w, n, b) ->
      let n = eval table env n in
      let rec go i acc = if i >= n then acc else go (i + 1) (acc + eval table ((w, i) :: env) b) in
      go 0 0
  | Pow _ | TableMax _ | IfLt _ | RecBand _ -> failwith "eval"

let rec reads (e : expr) : bool =
  match e with
  | Arr _ -> true
  | Lit _ | Var _ | RecBand _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> reads a || reads b
  | TableMax (_, a) -> reads a
  | IfLt (a, b, c, d) -> reads a || reads b || reads c || reads d
  | Sum (_, n, b) -> reads n || reads b

let bit i c = Mod (Div (Arr ("T", i), Lit c), Lit 2)

let samples =
  [
    ("a frame's slot under a bit", Mul (Lit 2000, bit (Add (Var "a", Var "l")) 8));
    ("the complement of a bit", Sub (Lit 1, bit (Var "a") 1));
    ("the slots of four bits", Sum ("w", Lit 4, Mul (Lit 2000, bit (Add (Var "a", Var "w")) 2)));
    ("a product of two bits", Mul (bit (Var "a") 1, bit (Var "l") 2));
    ("a constant less three slots", Sub (Lit 7, Mul (bit (Var "a") 4, Lit 3)));
    ("a presence of a bit", Sub (Lit 1, Sub (Lit 1, bit (Var "l") 1)));
    ("a sum of as many slots as a bit", Sum ("w", bit (Var "a") 1, Lit 40));
    ("half the slots of four bits", Div (Sum ("w", Lit 4, Mul (Lit 30, bit (Var "w") 1)), Lit 2));
    ("a span without a table", Add (Mul (Lit 3, Var "a"), Lit 5));
  ]

let () =
  try
    let state = Random.State.make [| 20261113 |] in
    List.iter
      (fun (what, e) ->
        let up = Span_bounds.bits_bound true e and down = Span_bounds.bits_bound false e in
        let ok = ref true in
        for _ = 1 to 200 do
          let seed = Random.State.bits state in
          let table i = Hashtbl.hash (seed, i) land 0xffff in
          let env = [ ("a", Random.State.int state 50); ("l", Random.State.int state 50) ] in
          let v = eval table env e in
          if not (eval table env up >= v && v >= eval table env down) then ok := false
        done;
        check
          (Printf.sprintf "%s: between its bounds at 200 tables, and the bounds read no table" what)
          (!ok && (not (reads up)) && not (reads down));
        if not (reads e) then check (Printf.sprintf "%s: left as it is" what) (up = e && down = e))
      samples;
    (* a table read that is no bit stays *)
    let word = Mul (Lit 10, Arr ("T", Var "a")) in
    check "a table's word, not a bit of it, is left as it is" (Span_bounds.bits_bound true word = word);
    check "the update under a table bit is lowered under the bit" (has "T[" qec);
    let off = compile [] in
    check "off: a loop's step reads the table" (List.exists reads_table (steps off));
    check "off: a gadget's span reads the table" (List.exists reads_table (spans off));
    check "off: the update's trip count reads its bit" (counts off <> []);
    let on = compile [ "bit-slots" ] in
    check "on: no step reads the table" (not (List.exists reads_table (steps on)));
    check "on: no span reads the table" (not (List.exists reads_table (spans on)));
    check "on: no time stamp reads the table"
      (stamp_exprs on <> [] && not (List.exists reads_table (stamp_exprs on)));
    check "on: the update's trip count still reads its bit, as many updates as off"
      (List.length (counts on) = List.length (counts off) && counts on <> []);
    check "on: the bit's loop has a period" (List.for_all (fun l -> has " every " l) (counts on))
  with e -> check ("bit-slots: " ^ Printexc.to_string e) false

let () =
  if !fails > 0 then (
    Printf.printf "%d FAILED\n" !fails;
    exit 1)
  else print_endline "bit-slots: all passed"
