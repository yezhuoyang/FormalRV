(* `record-fanout` (Rules1, `mask=record`) and `gradient-readout` (Gradient_readout).

   A row of gates from one control, each guarded by a record, against one product whose members those records select:
   - the identity on the state vector: the row, and the fan-out written with selected factors (`Z q[t]^m[r]`, the
     `.qppm`'s own form of what `mask=record` prints), leave the same state for every outcome; a dropped frame does not;
   - the lowering: the parities, one family merge, the frames under the member's bit; printed and read back;
   - the System stage: C2 accepts it, the members' contacts are guarded, and the row's time does not grow with its
     width, where the guarded CZs do.
   A semiclassical readout's guarded rotations against one addition onto a phase gradient, on the state vector with
   Zhou2025's own adder, with a wrong weight caught. *)
open Formalrv_compile
open Qppm_ast
open Qppm_statevector

let checked = ref 0

let check name ok =
  if not ok then (
    Printf.printf "FAIL %s\n" name;
    exit 1)
  else incr checked

let t = Printf.sprintf

(* a quarter rotation about `factors`, then its corrections *)
let quarter k r factors =
  t
    "      prepare |Y+> -> anc[3·j+%d]\n\
    \      measure %s Z anc[3·j+%d] -> m[7·j+%d]\n\
    \      measure X anc[3·j+%d] -> m[7·j+%d]\n\
    \      when m[7·j+%d]:\n\
    \        frame %s\n\
    \      when m[7·j+%d]:\n\
    \        frame %s\n"
    k factors k r k (r + 1) r factors (r + 1) factors

let gate_cz =
  quarter 0 0 "Z q[0]" ^ "      frame Z q[0]\n" ^ quarter 1 2 "Z q[1+j]" ^ "      frame Z q[1+j]\n"
  ^ quarter 2 4 "Z q[0] Z q[1+j]"

let gate_cx =
  quarter 0 0 "Z q[0] X q[1+j]" ^ quarter 1 2 "Z q[0]" ^ "      frame Z q[0]\n" ^ quarter 2 4 "X q[1+j]"
  ^ "      frame X q[1+j]\n"

(* the row: wires q[0] and q[1, w], records c[2j], c[2j+1] set beforehand *)
let row w gate =
  t
    "arrays T\n\n\
     program[q: %d, c: %d]:\n\
    \  for 0 <= j < %d:\n\
    \    parity m[7·j+6] <- ⊕ i < 2 . (c[2·j+i] ∧ (T[j] >> i) %% 2 = 1)\n\
    \    when m[7·j+6]:\n\
     %s"
    (w + 1) (2 * w) w gate

(* the same row with selected factors: M(Z_c Z_p), M(X_p  prod L_t^r), read p, frames *)
let selected ?(drop_frame = false) w letter =
  let r j = (7 * j) + 6 in
  let members = String.concat " " (List.init w (fun j -> t "%s q[%d]^m[%d]" letter (1 + j) (r j))) in
  let frames =
    String.concat ""
      (List.init w (fun j ->
           if drop_frame && j = 1 then ""
           else
             t
               "  when m[%d]:\n\
               \    when m[900]:\n\
               \      frame %s q[%d]\n\
               \    when m[902]:\n\
               \      frame %s q[%d]\n"
               (r j) letter (1 + j) letter (1 + j)))
  in
  let parities =
    String.concat ""
      (List.init w (fun j ->
           t "  parity m[%d] <- ⊕ i < 2 . (c[%d+i] ∧ (T[%d] >> i) %% 2 = 1)\n" (r j) (2 * j) j))
  in
  t
    "arrays T\n\n\
     program[q: %d, c: %d]:\n\
     %s  measure X anc[50] -> m[899]\n\
    \  when m[899]:\n\
    \    frame Z anc[50]\n\
    \  measure Z q[0] Z anc[50] -> m[900]\n\
    \  measure X anc[50] %s -> m[901]\n\
    \  measure Z anc[50] -> m[902]\n\
    \  when m[901]:\n\
    \    frame Z q[0]\n\
     %s"
    (w + 1) (2 * w) parities members frames

let table seed name i = Hashtbl.hash (seed, name, i) land 3

(* [seed] draws the outcomes; [world] the records read and the table *)
let runs file ~world ~seed ~inputs body =
  let st = create seed in
  seed_inputs st inputs;
  List.iteri
    (fun r _ -> Hashtbl.replace st.records (C, r) (Hashtbl.hash (world, r) land 1 = 1))
    (List.init 40 Fun.id);
  run st file ~tables:(table world) [] body;
  st

(* equal up to a global phase, whichever amplitude `reduced` took for its phase *)
let same_ray a b =
  let dot = Array.fold_left C.add C.zero (Array.map2 (fun x y -> C.mul (C.conj x) y) a b) in
  abs_float (C.norm dot -. 1.) < 1e-7

let identity () =
  List.iter
    (fun (w, gate, letter) ->
      let a = Qppm_parse.parse_file (row w gate) in
      let b = Qppm_parse.parse_file (selected w letter) in
      let wrong = Qppm_parse.parse_file (selected ~drop_frame:true w letter) in
      let inputs = List.init (w + 1) (fun i -> (Q, i)) in
      let caught = ref false in
      for seed = 1 to 40 do
        let world = seed in
        let x = runs a ~world ~seed ~inputs (Option.get a.prog_body) in
        let y = runs b ~world ~seed:(seed + 500) ~inputs (Option.get b.prog_body) in
        check "a row and its selected fan-out keep the same state"
          (close (reduced x inputs) (reduced y inputs));
        let z = runs wrong ~world ~seed:(seed + 900) ~inputs (Option.get wrong.prog_body) in
        if not (close (reduced x inputs) (reduced z inputs)) then caught := true
      done;
      check "a dropped member frame is caught" !caught)
    [ (2, gate_cz, "Z"); (3, gate_cz, "Z"); (2, gate_cx, "X"); (3, gate_cx, "X") ]

let surface d = Code.resolve ~declared:[] "surface" d

(* the row, the records it reads measured first; [width] widens the program, [gadgets] and [tail] add to it *)
let row_source ?(width = 0) ?(gadgets = "") ?(tail = "") w =
  let measures = t "  for 0 <= j < %d:\n    measure Z q[%d+j] -> c[j]\n" (2 * w) (w + 1) in
  Str.global_replace
    (Str.regexp_string (t "program[q: %d, c: %d]:\n" (w + 1) (2 * w)))
    (t "%sprogram[q: %d, c: %d]:\n%s" gadgets (max width ((3 * w) + 1)) (2 * w) measures)
    (row w gate_cz)
  ^ tail

(* lowered by R1, the oracle, unless [lowering] says otherwise *)
let lowered ?(on = true) ?(lowering = Qec_lowering.R1 "test") ?layout ?src w =
  let cell = Optional_passes.record_fanout.Optional_passes.cell in
  let cz = Optional_passes.fuse_cz.Optional_passes.cell in
  cell := on;
  cz := true;
  Fun.protect ~finally:(fun () ->
      cell := false;
      cz := false)
  @@ fun () ->
  let src = Option.value src ~default:(row_source w) in
  let r = Qec_lowering.compile_with lowering ?layout (surface 3) (Qppm_parse.parse_file src) in
  Qec_print.render r.Rules1.file

let has = Prog.contains_sub

(* The chain's rule (Lower_fuse.match_row) against R1's: the same record product where R1 lowers;
   and under a multi-family layout with a shifted call, which R1 refuses (#30, Gidney2025's `gLoop1`), the row
   is still one product. *)
let chain () =
  let count sub s = List.length (List.filter (has sub) (String.split_on_char '\n' s)) in
  check "the option is no longer R1's alone" (Qec_lowering.lowering_of ~layout:None = Qec_lowering.Chain);
  List.iter
    (fun w ->
      check (t "the chain gives R1's bytes, row of %d" w) (lowered ~lowering:Qec_lowering.Chain w = lowered w);
      check
        (t "and without the option, row of %d" w)
        (lowered ~on:false ~lowering:Qec_lowering.Chain w = lowered ~on:false w))
    [ 2; 4 ];
  let layout =
    Code_layout.parse ~declared:[] "Hot surface d=3 wires=[0, 13)\nCold surface d=3 wires=[13, 16)\n"
  in
  let src =
    row_source ~width:16 ~gadgets:"gadget single():\n  measure Z data[0] -> c[0]\n\n"
      ~tail:"  single() @ shift(14)\n" 4
  in
  check "R1 refuses the shifted call under the layout"
    (match lowered ~layout ~src 4 with
    | _ -> false
    | exception Lowering_context.Refuse1 why -> has "shifted calls need specialization" why);
  let on = lowered ~lowering:Qec_lowering.Chain ~layout ~src 4 in
  let off = lowered ~on:false ~lowering:Qec_lowering.Chain ~layout ~src 4 in
  check "the chain lowers it, the row one product" (count "mask=record c[" on = 1 && has "single" on);
  check "with the option off, no record product" (not (has "mask=record" off))

let lowering () =
  let on = lowered 4 and off = lowered ~on:false 4 in
  check "the option off prints no record family" (not (has "mask=record" off));
  let count sub s = List.length (List.filter (has sub) (String.split_on_char '\n' s)) in
  check "one family merge, on the row's records"
    (count "mask=record c[" on = 1 && count "* PROD j from 0 to 4" on = 1);
  check "no written-out CZ is left" (count "Y+" on = 0);
  check "the frames run under the member's bit" (count "when c[" on >= 1);
  check "the text reads back to itself" (Qec_print.render (Qec_text_input.parse on) = on);
  (* the rule leaves another shape alone: two members with one fixed factor mentioning the binder *)
  let cell = Optional_passes.record_fanout.Optional_passes.cell in
  cell := true;
  let other =
    Qppm_parse.parse_file "arrays T\n\nprogram[q: 9, c: 8]:\n  for 0 <= j < 4:\n    measure Z q[j] -> c[j]\n"
  in
  let r = Qec_lowering.compile_with (Qec_lowering.R1 "test") (surface 3) other in
  cell := false;
  check "a loop that is no row is left as it is" (not (has "mask=record" (Qec_print.render r.Rules1.file)))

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
    "parallel-decode";
    "derive-contracts";
  ]

(* the compile's own contract (C2 raises if it refuses) *)
let compile text =
  Parameter_point.point := Some [ ("rv_none", 0) ];
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:recipe ~machine:(Sysc_machine.of_text machine)
      ~spec_text (Qec_text_input.parse text)
  in
  Sys_render.render out.Compile_output.file

(* the program's runtime, from its printed contract *)
let span listing =
  let rec find = function
    | l :: c :: _ when String.starts_with ~prefix:"spec program:" l ->
        ignore (Str.search_forward (Str.regexp "runtime: \\([0-9]+\\) ns") c 0);
        int_of_string (Str.matched_group 1 c)
    | _ :: r -> find r
    | [] -> failwith "no program contract"
  in
  find (String.split_on_char '\n' listing)

let system () =
  let on4 = compile (lowered 4)
  and on16 = compile (lowered 16)
  and off4 = compile (lowered ~on:false 4)
  and off16 = compile (lowered ~on:false 16) in
  check "the members' contacts run under guards" (has "when c[" on4);
  let s = span in
  Printf.printf "row of 4: %d ns written out, %d ns one product; row of 16: %d ns, %d ns\n" (s off4) (s on4)
    (s off16) (s on16);
  check "one product is shorter than the guarded gates" (s on4 < s off4 && s on16 < s off16);
  check "its time hardly grows with the row's width" (s on16 - s on4 < s off16 - s off4)

(* ── gradient-readout ─────────────────────────────────────────────────────────── *)

let zhou = lazy (Qppm_parse.parse_path (Test_support.repo "FormalRV/Audit/Zhou2025/Zhou2025.qppm"))

(* the gadgets the addition needs, Zhou2025's own, and a program of one readout row on x = q[0] *)
let readout g d_end =
  let paper = Lazy.force zhou in
  let keep = [ "relocAdder"; "relocMajChain"; "relocUmaChainRev"; "cuccaroMAJ"; "cuccaroUMA" ] in
  let gadgets = List.filter (fun (x : gadget) -> List.mem x.gname keep) paper.gadgets in
  let prep = (Qppm_parse.parse_file (Gradient_readout.templates g)).gadgets in
  let src =
    t
      "arrays tSynth, synthAnc, synthBits\n\n\
       program[q: 1, c: 9]:\n\
      \  for 1 <= d < %d:\n\
      \    when c[8-d]:\n\
      \      ppmrot(-pi/2^(d+1)) Z q[0] with tSynth[d+1] magic states anc[0,synthAnc[d+1]) c[0,synthBits[d+1])\n"
      d_end
  in
  let f = Qppm_parse.parse_file src in
  ({ f with gadgets }, prep)

let gradient () =
  List.iter
    (fun g ->
      Gradient_readout.bits := g;
      let f, prep = readout g g in
      let out, n = Gradient_readout.apply f in
      check "the readout row is rewritten" (n = 1);
      let body = Option.get out.prog_body in
      let width = 1 in
      let source_body =
        App (Call (Gradient_readout.prep_name, [ Lit width ], MapId), Option.get f.prog_body)
      in
      let source = { f with gadgets = prep @ f.gadgets } in
      let grad = List.init g (fun i -> (Q, width + i)) in
      let inputs = [ (Q, 0) ] in
      let data = inputs @ grad in
      for seed = 1 to 12 do
        let run_one (file : qppm_file) sd entry =
          let st = create sd in
          seed_inputs st inputs;
          for r = 0 to 8 do
            Hashtbl.replace st.records (C, r) (Hashtbl.hash (seed, r) land 1 = 1)
          done;
          run st file ~tables:(fun _ _ -> 0) [] entry;
          st
        in
        let a = run_one source seed source_body in
        let b = run_one out (seed + 77) body in
        check "the addition gives the rotation's phase and leaves the gradient"
          (same_ray (reduced a data) (reduced b data))
      done;
      let shifted =
        Qppm_parse.parse_file
          (Str.global_replace
             (Str.regexp_string (t "pi/2^(d+1)"))
             "pi/2^(d+2)"
             (t
                "arrays tSynth, synthAnc, synthBits\n\n\
                 program[q: 1, c: 9]:\n\
                \  for 1 <= d < %d:\n\
                \    when c[8-d]:\n\
                \      ppmrot(-pi/2^(d+1)) Z q[0] with tSynth[d+1] magic states anc[0,synthAnc[d+1]) \
                 c[0,synthBits[d+1])\n"
                g))
      in
      let shifted = { shifted with gadgets = source.gadgets } in
      let differs = ref false in
      for seed = 1 to 12 do
        let run_one (file : qppm_file) sd entry =
          let st = create sd in
          seed_inputs st inputs;
          for r = 0 to 8 do
            Hashtbl.replace st.records (C, r) (Hashtbl.hash (seed, r) land 1 = 1)
          done;
          run st file ~tables:(fun _ _ -> 0) [] entry;
          st
        in
        let a =
          run_one shifted seed
            (App (Call (Gradient_readout.prep_name, [ Lit width ], MapId), Option.get shifted.prog_body))
        in
        let b = run_one out (seed + 77) body in
        if not (same_ray (reduced a data) (reduced b data)) then differs := true
      done;
      check "a rotation of another angle does not agree" !differs;
      (* with `record-fanout` a row of the load is one product *)
      let cell = Optional_passes.record_fanout.Optional_passes.cell in
      cell := true;
      let r l =
        Fun.protect
          ~finally:(fun () -> cell := false)
          (fun () ->
            cell := true;
            Qec_print.render (Qec_lowering.compile_with l (surface 3) out).Rules1.file)
      in
      let r1 = r (Qec_lowering.R1 "test") in
      check "the load's row lowers to one product" (has "mask=record" r1);
      check "the chain gives R1's bytes for the load's rows" (r Qec_lowering.Chain = r1))
    [ 3; 4 ];
  Gradient_readout.bits := 32;
  (* without an adder, or another shape: nothing *)
  let f =
    Qppm_parse.parse_file
      "arrays tSynth, synthAnc, synthBits\n\n\
       program[q: 1, c: 9]:\n\
      \  for 1 <= d < 3:\n\
      \    when c[8-d]:\n\
      \      ppmrot(-pi/2^(d+1)) Z q[0] with tSynth[d+1] magic states anc[0,synthAnc[d+1]) c[0,synthBits[d+1])\n"
  in
  check "no adder in the program: left as it is" (snd (Gradient_readout.apply f) = 0);
  let g, _ = readout 3 3 in
  let two =
    {
      g with
      prog_body =
        Some
          (Option.get
             (Qppm_parse.parse_file
                "arrays tSynth, synthAnc, synthBits\n\n\
                 program[q: 1, c: 9]:\n\
                \  for 1 <= d < 3:\n\
                \    when c[8-d]:\n\
                \      ppmrot(-pi/2^(d+2)) Z q[0] with tSynth[d+1] magic states anc[0,synthAnc[d+1]) \
                 c[0,synthBits[d+1])\n")
               .prog_body);
    }
  in
  check "an angle that is not the row's: left as it is" (snd (Gradient_readout.apply two) = 0)

let () =
  identity ();
  lowering ();
  chain ();
  system ();
  gradient ();
  Printf.printf "record fanout: %d checks\n" !checked
