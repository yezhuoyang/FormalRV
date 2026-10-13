(* `late-prep` (staged option, with `late-items`): a fresh logical ancilla is prepared just before
   its first use.

   The list scheduler starts every item as early as its inputs allow, and `late-items` moves late
   only the items that hold no ancillas of their own.  The first rounds of a fresh logical ancilla
   hold their measure qubits, so they stayed at the unit's start, and with them the patch's request
   and its encoder: the patch was held, and maintained, until its first use.

   The program: a |T> state from a factory (135,000 ns) and a |Y+> ancilla, then their joint Z
   measurement.  The |Y+> patch is needed when the |T> state arrives.  Without the option it is
   requested and prepared at the program's start and waits; with it, it is prepared so that its
   rounds end where the joint measurement begins.
   Checked: the patch's request and its rounds move late and nothing else moves; the program ends
   when it ended; the patch's qubit-time falls; without `late-items` the option changes nothing.
   (Gidney2025's adder cell: the two logical ancillas of the carry's CNOTs were held from the
   cell's start, 297 and 399 us, 150 us of which the cell waits for its magic state.) *)
open Formalrv_compile
open Sys_ast

let check label ok = if not ok then (Printf.printf "FAIL late prep: %s\n" label; exit 1)

let machine_text = String.concat "" [
  "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 100000 total, ";
  "decoders: 64 total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ";
  "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, ";
  "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
  "pauli_frame_update_ns: 25 ns }\n\n";
  "spec factory:\n";
  "  resource { output_qubits: 9 total, workspace_qubits: 40 total, latency: 135000 ns, gates: 8 total, decoders: 1 total, ";
  "classical_data_bandwidth: 16 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n" ]
let spec_text =
  "spec program:\n  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

let src = String.concat "\n"
  [ "code surface d=3"; "program[q: 1, c: 2]:"; "  prepare |T> -> anc[0]"; "  prepare |Y+> -> anc[1]"
  ; "  measure Z anc[0] Z anc[1] -> c[0]"; "  measure X anc[1] -> c[1]"; "" ]

let qec () =
  let src = Qppm_parse.parse_file src in
  let layout = Code_layout.parse ~declared:[] "Hot surface d=3 wires=[0, 1)\n" in
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  check "the program lowers without drops" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
  Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file

let compile opts text =
  let text = String.concat "\n" (List.filter (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
      (String.split_on_char '\n' text)) in
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
     (Qec_text_input.parse text)).Sysc.file

let lit (e : Gexpr.idx) : int =
  match Gexpr.fold e with Gexpr.Lit n -> n | e -> Printf.printf "FAIL late prep: not a number: %s\n" (Gexpr.pp e); exit 1

(* every statement of the program with its time: an operation by its printed line without the
   time, a call by its name and first argument; a loop's statements once, at the first trip's time *)
let statements (f : sys_file) : (string * int) list =
  let rec go : prog -> (string * int) list = function
    | Skip -> []
    | Op o -> [ (op_line { o with at = Gexpr.Lit 0 }, lit o.at) ]
    | Call (name, args, at) ->
        [ (name ^ "(" ^ (match args with a :: _ -> Gexpr.pp a | [] -> "") ^ ")", lit at) ]
    | Seq (a, b) -> go a @ go b
    | ForRange (_, _, _, _, b) | Guard (_, b) -> go b
    | Case (_, arms) -> List.concat_map (fun (_, b) -> go b) arms in
  go f.body

let time_of label (l : (string * int) list) (pred : string -> bool) : int =
  match List.filter (fun (s, _) -> pred s) l with
  | [ (_, t) ] -> t
  | found -> Printf.printf "FAIL late prep: %s: %d statements match\n" label (List.length found); exit 1

let contains (sub : string) (s : string) : bool =
  let n = String.length sub and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  let text = qec () in
  let base = [ "pack-calls"; "pack-loops" ] in
  let late = statements (compile (base @ [ "late-items" ]) text) in
  let prep = statements (compile (base @ [ "late-items"; "late-prep" ]) text) in
  (* the |Y+> patch is ancilla[49:57]: its request, its encoder, its three rounds, its release *)
  let request l = time_of "the patch's request" l (fun s -> contains "request_ancilla" s && contains "ancilla[49:57]" s) in
  let release l = time_of "the patch's release" l (fun s -> contains "release_ancilla" s && contains "ancilla[49:57]" s) in
  let encoder l = time_of "the encoder" l (fun s -> s = "encodeYPlus(49)") in
  let rounds l = List.sort compare (List.filter_map (fun (s, t) ->
      if s = "surfaceRoundLogicalAncilla(49)" then Some t else None) l) in
  let magic l = time_of "the magic request" l (contains "request_magic") in
  check "the |T> state is requested at 250 ns in both" (magic late = 250 && magic prep = 250);
  check "with `late-items` alone the patch is requested and encoded when the program starts (0 and 250 ns)"
    (request late = 0 && encoder late = 250);
  check "and its rounds follow at once (1,700 ns), 133,550 ns before the state arrives"
    (match rounds late with first :: _ -> first = 1700 | [] -> false);
  (* the state arrives at 250 + 135,000 ns; three rounds of 6,725 ns end there when they start at 115,075 *)
  check "with `late-prep` the rounds start so that they end when the state arrives (115,075 ns)"
    (match rounds prep with first :: _ -> first = 135250 - 3 * 6725 | [] -> false);
  check "the encoder (1,450 ns) and the request (250 ns) are just before them" (encoder prep = 113625 && request prep = 113375);
  check "the patch is released when it was" (release prep = release late);
  check "its qubit-time: 9 qubits for 197,000 ns without the option, for 83,625 ns with it"
    (9 * (release late - request late) = 1773000 && 9 * (release prep - request prep) = 752625);
  (* nothing else moves: the statements other than the three of the preparation, with their times *)
  let moved s = (contains "request_ancilla" s && contains "ancilla[49:57]" s) || s = "encodeYPlus(49)" in
  let others l =
    let first_rounds = match rounds l with t :: _ -> t | [] -> -1 in
    List.sort compare (List.filter (fun (s, t) -> not (moved s) && not (s = "surfaceRoundLogicalAncilla(49)" && t = first_rounds)) l) in
  check "every other statement is where `late-items` put it" (others prep = others late);
  check "among them the rounds of the merge's extraction, on both blocks at one time (141,175 ns)"
    (List.mem ("surfaceRoundLogicalAncilla(0)", 141175) prep && List.mem ("surfaceRoundLogicalAncilla(49)", 141175) prep);
  check "the program ends when it ended"
    (List.fold_left (fun m (_, t) -> max m t) 0 prep = List.fold_left (fun m (_, t) -> max m t) 0 late);
  check "without `late-items` the option changes nothing"
    (render (compile (base @ [ "late-prep" ]) text) = render (compile base text));
  print_endline
    "late prep: a |Y+> ancilla used when a |T> state arrives was requested and prepared at the program's start; \
     with the option its request, encoder and rounds end where its first use begins, and nothing else moves"
