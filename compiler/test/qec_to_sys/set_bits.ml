(* `set-bits` (Loop_clocks.selected_bit; off by default; Pinnacle F22).

   A table word written bit by bit, `for j < 8: if (T[0] >> j) % 2 = 1: CX(q[0], q[1 + j])`, at a point that gives
   T entry by entry.  Checked:
   - the selector on its own: a bit of a point table, plain or in presence form, becomes a read of its bits table
     at a width above every bit index; a table the point does not give, a selector that is no bit test, an index
     with no upper bound and the option off are left alone;
   - the compiled write: with `trip-clocks` and the option the loop over the bits declares its step through the
     bits table, so the write lasts its set bits; without the option its step is the widest trip's, set or not.
   The listing's selector still reads T: the VM checks each declared step against the arm T selects, and refuses a
   bits table that disagrees with the table it is given (`STEP_FIT`; run on this program: T = 129 compiled, run with
   T = 255 or with T bounded, refused). *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let has = Prog.contains_sub

let row =
  String.concat "\n"
    [
      "arrays  T\n\nprogram[q: 9, c: 1]:\n  for 0 <= j < 8:\n    if (T[0] >> j) % 2 = 1:";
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

let qec_of text =
  let r =
    Qec_lowering.compile_with Qec_lowering.Chain
      (Code.resolve ~declared:[] "surface" 5)
      (Qppm_parse.parse_file text)
  in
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
      "spec factory:\n\
      \  resource { output_qubits: 25 total, workspace_qubits: 1352 total, latency: 23000 ns, gates: 624 \
       total, ";
      "decoders: 1 total, classical_data_bandwidth: 1248 bits/us, qubit_routing_bandwidth: 625 qubits/us }\n";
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
    "trip-clocks";
  ]

let compile ~table text opts =
  Parameter_point.point_tables := [ ("T", [| table |]) ];
  Fun.protect ~finally:(fun () -> Parameter_point.point_tables := []) @@ fun () ->
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
      ~spec_text (Qec_text_input.parse text)
  in
  Sys_render.render out.Compile_output.file

let lines s = String.split_on_char '\n' s

(* the loop over the word's bits, as printed *)
let bit_loop l = List.find_opt (fun x -> has "for 0 <= j < 8" x) (lines l)

(* the selector on its own *)
let () =
  let open Gexpr in
  let bit = Mod (Div (Arr ("T", Lit 0), Pow (Lit 2, Var "j")), Lit 2) in
  let upper = function Var "j" -> Some 7 | _ -> None in
  let sel ?(upper = upper) e = Loop_clocks.selected_bit ~upper e in
  Hashtbl.replace Loop_clocks.point_tables "T" [| 129 |];
  check "off: no selector is read through a bits table" (sel bit = None);
  Loop_clocks.set_bits := true;
  check "a bit of a point table: its bits table at the bit's index"
    (sel bit = Some (fold (Arr ("rvBits_T_8", Var "j"))));
  check "the bits table: entry k is bit k of T[0] = 129"
    (Hashtbl.find_opt Sys_ast.listing_tables "rvBits_T_8" = Some [| 1; 0; 0; 0; 0; 0; 0; 1 |]);
  check "its presence form too" (sel (Sub (Lit 1, Sub (Lit 1, bit))) = sel bit);
  check "a table the point does not give is left alone"
    (sel (Mod (Div (Arr ("U", Lit 0), Pow (Lit 2, Var "j")), Lit 2)) = None);
  check "a selector that is no bit test is left alone" (sel (Mod (Arr ("T", Lit 0), Lit 3)) = None);
  check "an index with no upper bound is left alone" (sel ~upper:(fun _ -> None) bit = None);
  Loop_clocks.set_bits := false;
  Hashtbl.reset Loop_clocks.point_tables

(* the compiled write *)
let () =
  try
    let q = qec_of row in
    let on129 = compile ~table:129 q [ "set-bits" ] and on255 = compile ~table:255 q [ "set-bits" ] in
    let off129 = compile ~table:129 q [] in
    let step l = Option.value ~default:"" (bit_loop l) in
    check
      (Printf.sprintf "on: the loop over the bits steps through the bits table (%s)"
         (String.trim (step on129)))
      (has "step" (step on129) && has "rvBits_T_8[j]" (step on129));
    check "on: the bits table is printed with the listing"
      (has "table rvBits_T_8 = [1, 0, 0, 0, 0, 0, 0, 1]" on129);
    check "on, T = 255: every bit set, the same table read, its own entries"
      (has "rvBits_T_8[j]" (step on255) && has "table rvBits_T_8 = [1, 1, 1, 1, 1, 1, 1, 1]" on255);
    check
      (Printf.sprintf "off: one step per bit, set or not (%s)" (String.trim (step off129)))
      (has "every" (step off129) && not (has "rvBits" off129))
  with e -> check ("compile: " ^ Printexc.to_string e) false

let () = if !fails > 0 then exit 1
