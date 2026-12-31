(* The staged .qec -> .sysprog compiler on multi-code files (YOKED_COLD_STORAGE_PROPOSAL.md §3 P2).

   A two-family program, Hot (surface d=3, k=1) and Cold (the yoked fixture
   YokedSurface2D_d3_w4 [[144,2,12]], phases inner every 1 round and outer every 312), is lowered
   through the pass chain with a layout (as `prepare_qec --layout`), once with literal widths and
   once with symbolic ones, and compiled by the staged compiler (as `qec_sys_staged`) in the three
   maintenance modes.  Checked: the per-code helpers and their names, the data width
   sum_F blocks_F * n_F, the per-code contracts `spec maintenance@<Code>[.<phase>]` with their
   `blocks` fields, explicit idle maintenance per family with its own helpers and cadence, and
   that C2, C4 and C6 accept.  Refusal: a phased family code with no period-1 phase in background
   mode. *)
open Formalrv_compile
open Gexpr

let check label ok = if not ok then failwith ("multi-code sys: " ^ label)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let count text needle =
  let n = String.length needle in
  let rec go i acc =
    if i + n > String.length text then acc
    else if String.sub text i n = needle then go (i + n) (acc + 1)
    else go (i + 1) acc
  in
  go 0 0

let line_after text needle =
  let n = String.length needle in
  let rec go i =
    if i + n > String.length text then failwith ("multi-code sys: no " ^ needle)
    else if String.sub text i n = needle then
      let j = try String.index_from text (i + n) '\n' with Not_found -> String.length text in
      String.sub text (i + n) (j - i - n)
    else go (i + 1)
  in
  go 0

(* the text of `key: ` in a resource line, up to its unit *)
let field_text line key =
  let v = line_after line (key ^ ": ") in
  let stop =
    try String.index v ',' with Not_found -> ( try String.index v '}' with Not_found -> String.length v)
  in
  String.trim (String.sub v 0 stop)

let field line key = int_of_string (List.hd (String.split_on_char ' ' (field_text line key)))

let gadget_span sys name =
  let l = line_after sys ("gadget " ^ name ^ "[") in
  int_of_string (List.hd (String.split_on_char ' ' (line_after l ") spans ")))

let contract sys name = line_after sys ("spec " ^ name ^ ":\n  resource { ")
let qubits = 1000000

let machine_text =
  String.concat ""
    [
      "machine { qubits: ";
      string_of_int qubits;
      " total, factories: 1 total, max_parallel_gates: 64 total, ";
      "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
      "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

(* the program and the one authored gadget; every helper's contract is derived *)
let spec_text =
  Printf.sprintf
    "spec program:\n\
    \  resource { qubits_min: 1 total, qubits: %d total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n\
     spec coldpair:\n\
    \  resource { qubits: %d total, runtime: 100000000000 ns, gates: 64 total, factories: 1 total, decoders: \
     64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, \
     ancilla_bandwidth: 64 qubits/us }\n"
    qubits qubits

(* Hot holds wires [0, hot), one block each; Cold the 2*m wires after, two per block.  The
   program measures Z Z on two Hot wires, X (Hot) Z (Cold) across the families, and calls
   `coldpair` (Z Z on two Cold wires) at every Cold block. *)
let literal_src =
  "code surface d=3\n\
   gadget coldpair():\n\
  \  measure Z data[0] Z data[1] -> c[0]\n\
   program[q: 6, c: 2]:\n\
  \  measure Z data[0] Z data[1] -> c[0]\n\
  \  measure X data[1] Z data[2] -> c[1]\n\
  \  for 0 <= j < 2:\n\
  \    coldpair() @ shift(2 + 2*j)\n"

let literal_layout = "Hot surface d=3 wires=[0, 2)\nCold YokedSurface2D_d3_w4 d=12 wires=[2, 6)\n"

let symbolic_src =
  "params hot, m\n\
   code surface d=3\n\
   gadget coldpair():\n\
  \  measure Z data[0] Z data[1] -> c[0]\n\
   program[q: hot + 2*m, c: 2]:\n\
  \  for 0 <= i < hot:\n\
  \    measure Z data[i] -> c[0]\n\
  \  for 0 <= j < m:\n\
  \    coldpair() @ shift(hot + 2*j)\n"

let symbolic_layout =
  "Hot surface d=3 wires=[0, hot)\nCold YokedSurface2D_d3_w4 d=12 wires=[hot, hot + 2*m)\n"

(* `prepare_qec --code surface --distance 3 --layout L --codes-from FIXTURE`, then the text
   `qec_sys_staged` reads *)
let prepare yoked src layout_text =
  let src = { (Qppm_parse.parse_file src) with Qppm_ast.codes_decl = yoked } in
  let layout = Code_layout.parse ~declared:yoked layout_text in
  let surface = Code.resolve ~declared:yoked "surface" 3 in
  check "a layout is lowered by the pass chain"
    (Qec_lowering.lowering_of ~layout:(Some layout) = Qec_lowering.Chain);
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  check "the layout lowers without drops" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
  Qec_print.render r.Rules1.file

let compile ~mode text =
  let text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  let f = Qec_text_input.parse text in
  Expand_maintenance.explicit_maintenance := mode = `Explicit;
  Fun.protect ~finally:(fun () -> Expand_maintenance.explicit_maintenance := false) @@ fun () ->
  let out =
    Sysc.compile ~maintain:(mode = `Background) ~keep_ir:false ~opts:[]
      ~machine:(Sysc_machine.of_text machine_text) ~spec_text f
  in
  (out, Sys_render.render out.Compile_output.file)

let report_has (out : Compile_output.output) needle =
  List.exists (fun l -> has l needle) out.Compile_output.report

let accepted what (out : Compile_output.output) =
  check
    (what ^ ": C2 accepts every helper against its own code")
    (report_has out "match the declared codes `Surface`, `YokedSurface2D_d3_w4`");
  check (what ^ ": C4 accepts") (report_has out "C4 system calls:");
  check (what ^ ": C6 accepts") (report_has out "C6 capacity:")

(* the program header's data register *)
let data_width sys =
  line_after (line_after sys "\nprogram[") "data: " |> String.split_on_char ',' |> List.hd |> String.trim

let yoked_name = "YokedSurface2D_d3_w4"

let () =
  let fixture = match Sys.argv with [| _; f |] -> f | _ -> failwith "usage: multicode_sys FIXTURE.qec" in
  let yoked = (Qec_text_input.parse (Artifact_io.read_file fixture)).Qec_ast.codes in
  let period =
    match yoked with
    | [
     {
       Code.phases =
         [ { Code.pname = "inner"; period = Lit 1; _ }; { Code.pname = "outer"; period = Lit p; _ } ];
       _;
     };
    ] ->
        p
    | _ -> failwith "multi-code sys: the fixture's phases"
  in
  (* ---- literal widths: Hot 2 blocks of 9, Cold 2 blocks of 144 ---- *)
  let lit = prepare yoked literal_src literal_layout in
  let out, none = compile ~mode:`None lit in
  accepted "literal, none" out;
  Printf.printf "literal: data register %s\n" (data_width none);
  check "literal: the data register is 2*9 + 2*144 qubits" (data_width none = "306");
  check "literal: no maintenance contract without maintenance" (not (has none "spec maintenance"));
  (* the per-code helpers: the Hot block's and the Cold block's merge extractions (all checks) *)
  List.iter
    (fun h -> check ("literal: helper " ^ h) (has none ("gadget " ^ h ^ "[")))
    [ "surfaceRound__Surface"; "surfaceRound__" ^ yoked_name ];
  check "literal: no single-code helper name"
    ((not (has none "gadget surfaceRound[")) && not (has none "call surfaceRound("));
  check "literal: a helper's data operand is its own code's block"
    (has none "gadget surfaceRound__Surface[data: dbase + 9,"
    && has none ("gadget surfaceRound__" ^ yoked_name ^ "[data: dbase + 144,"));
  check "literal: the Cold merge's representative ladder carries its code"
    (has none ("logicalLadderZ__" ^ yoked_name));
  (* background *)
  let out, bg = compile ~mode:`Background lit in
  accepted "literal, background" out;
  let ms = contract bg "maintenance@Surface"
  and my = contract bg ("maintenance@" ^ yoked_name)
  and mo = contract bg ("maintenance@" ^ yoked_name ^ ".outer") in
  Printf.printf
    "literal, background:\n\
    \  spec maintenance@Surface: %s\n\
    \  spec maintenance@%s: %s\n\
    \  spec maintenance@%s.outer: %s\n"
    ms yoked_name my yoked_name mo;
  check "literal: no single-code contract"
    ((not (has bg "spec maintenance:")) && not (has bg "spec maintenance."));
  check "literal: Surface: 2 blocks of 9, all 8 checks, encoded ancillas"
    (field ms "blocks" = 2
    && field ms "block_qubits" = 9
    && field ms "measure_qubits" = 8
    && field ms "logical_ancilla" = 1
    && field ms "round" = gadget_span none "surfaceRound__Surface");
  (* the phase helpers are maintenance-only in background mode (not emitted); explicit mode emits
     them, with the same passes *)
  let _, ex0 = compile ~mode:`Explicit lit in
  let ri = gadget_span ex0 ("surfaceRound__" ^ yoked_name ^ "__inner") in
  check "literal: the outer contract's round is the outer helper's"
    (field (contract bg ("maintenance@" ^ yoked_name ^ ".outer")) "round"
    = gadget_span ex0 ("surfaceRound__" ^ yoked_name ^ "__outer"));
  check "literal: yoked: 2 blocks of 144, its inner phase every round"
    (field my "blocks" = 2
    && field my "block_qubits" = 144
    && field my "measure_qubits" = 128
    && field my "round" = ri
    && not (has my "logical_ancilla"));
  check "literal: yoked outer: 2 blocks, 14 checks every 312 inner rounds"
    (field mo "blocks" = 2
    && field mo "measure_qubits" = 14
    && field mo "syndrome_bits" = 14
    && field mo "period" = period * ri
    && not (has mo "block_qubits"));
  check "literal: the contracts follow the families" (count bg "spec maintenance@" = 3);
  (* explicit: every extraction maintains every other block of every family with its own code *)
  let out, ex = compile ~mode:`Explicit lit in
  accepted "literal, explicit" out;
  check "literal, explicit: no background contract" (not (has ex "spec maintenance"));
  List.iter
    (fun h -> check ("literal, explicit: idle maintenance calls " ^ h) (has ex ("call " ^ h ^ "(")))
    [
      "surfaceRound__Surface";
      "surfaceRound__" ^ yoked_name ^ "__inner";
      "surfaceRound__" ^ yoked_name ^ "__outer";
    ];
  check "literal, explicit: idle yoked blocks are maintained by phase, never with all their checks at once"
    (count ex ("call surfaceRound__" ^ yoked_name ^ "(")
    = count none ("call surfaceRound__" ^ yoked_name ^ "("));
  (* Wall time: an idle family gets ceil(rounds * W / S) rounds
     of its own helper, W the scheduled span of one extraction round, S the idle helper's span; a
     phased family counts its base (period-1) rounds so, and a period-P phase ceil(base / P).  The
     scheduler runs an extraction's slot loops one after another, so W is the sum of the slots'
     helper spans (it was their maximum, which undercounted: 98 idle Hot rounds for an extraction
     that lasts 110).  The program's first extraction is 3 rounds on two Hot blocks; the second 12
     rounds on Hot[1] and Cold[0]. *)
  let s_hot = gadget_span ex "surfaceRound__Surface"
  and s_full = gadget_span ex ("surfaceRound__" ^ yoked_name)
  and s_in = gadget_span ex ("surfaceRound__" ^ yoked_name ^ "__inner")
  and s_out = gadget_span ex ("surfaceRound__" ^ yoked_name ^ "__outer") in
  List.iter
    (fun (h, s) ->
      check
        ("the pre-P2 span of " ^ h ^ " is its emitted span")
        (Hashtbl.find_opt Expand_maintenance.helper_spans h = Some s))
    [
      ("surfaceRound__Surface", s_hot);
      ("surfaceRound__" ^ yoked_name, s_full);
      ("surfaceRound__" ^ yoked_name ^ "__inner", s_in);
      ("surfaceRound__" ^ yoked_name ^ "__outer", s_out);
    ];
  let ceil_div a b = (a + b - 1) / b in
  (* the trip counts of the maintenance round loops of the program body, in order *)
  let index_of text needle =
    let k = String.length needle in
    let rec go i =
      if i + k > String.length text then failwith ("multi-code sys: no " ^ needle)
      else if String.sub text i k = needle then i
      else go (i + 1)
    in
    go 0
  in
  let maint_rounds sys =
    let p = index_of sys "\nprogram[" in
    let body = String.sub sys p (String.length sys - p) in
    List.filter_map
      (fun l ->
        let l = String.trim l in
        if String.length l > 23 && String.sub l 0 23 = "for 0 <= rv_maint_round" then
          Some (int_of_string (List.nth (String.split_on_char ' ' l) 5))
        else None)
      (String.split_on_char '\n' body)
  in
  let got = maint_rounds ex in
  let w1 = 3 * (s_hot + s_hot) and w2 = 12 * (s_hot + s_full) in
  let want =
    [
      ceil_div w1 s_in;
      ceil_div (ceil_div w1 s_in) period;
      ceil_div w2 s_hot;
      ceil_div w2 s_in;
      ceil_div (ceil_div w2 s_in) period;
    ]
  in
  Printf.printf
    "literal, explicit, idle rounds by wall time (spans: Surface %d, %s %d, inner %d, outer %d ns):\n\
    \  3-round Hot extraction: idle Cold inner %d, outer %d (rounds before: 3, 1)\n\
    \  12-round Hot+Cold extraction: idle Hot %d, idle Cold inner %d, outer %d (rounds before: 12, 12, 1)\n"
    s_hot yoked_name s_full s_in s_out (List.nth got 0) (List.nth got 1) (List.nth got 2) (List.nth got 3)
    (List.nth got 4);
  check "literal, explicit: idle rounds cover the extraction's wall time" (got = want);
  check
    "literal, explicit: the 12-round Hot+Cold extraction keeps idle Hot blocks for 110 rounds (its scheduled \
     span)"
    (List.nth got 2 = 110);
  check
    "literal, explicit: the 3-round extraction of two Hot blocks keeps idle Cold blocks for 2 inner rounds"
    (List.nth got 0 = 2);
  (* the schedule is compared with the wall time the idle rounds cover *)
  check "literal, explicit: C6 checks the idle cadence against the schedule"
    (report_has out "C6 idle cadence: ");
  (* L2 derives the idle demand from the schedule (the scheduled spans of the listing's own helpers),
     not from P2's counts: the listing meets it exactly, and a listing one idle round short fails it
     (compiler/_scratch tools/idle_fault_control.sh injects that fault into P2 and watches L2 refuse) *)
  check
    "literal, explicit: L2 checks the idle entries against the scheduled wall time, and the listing meets \
     them exactly"
    (report_has out "L2 idle cadence: " && report_has out "0 exceed it");
  (* the scheduled extent of the program's second extraction: its two slot loops, from the listing *)
  let extraction_extent sys helpers =
    let p = index_of sys "\nprogram[" in
    let lines = Array.of_list (String.split_on_char '\n' (String.sub sys p (String.length sys - p))) in
    let extents = ref [] in
    Array.iteri
      (fun i l ->
        let l = String.trim l in
        if String.length l > 13 && String.sub l 0 13 = "for 0 <= rv_r" && i + 1 < Array.length lines then begin
          let trips = int_of_string (List.nth (String.split_on_char ' ' l) 5)
          and per = int_of_string (List.nth (String.split_on_char ' ' l) 7) in
          let call = String.trim lines.(i + 1) in
          let at = int_of_string (String.sub call 1 (String.index call ' ' - 1)) in
          match List.find_opt (fun (h, _) -> has call ("call " ^ h ^ "(")) helpers with
          | Some (_, span) -> extents := (at, at + ((trips - 1) * per) + span) :: !extents
          | None -> ()
        end)
      lines;
    List.rev !extents
  in
  (match
     extraction_extent ex [ ("surfaceRound__Surface", s_hot); ("surfaceRound__" ^ yoked_name, s_full) ]
   with
  | [ (a0, _); (_, b1); (a2, _); (_, b3) ] ->
      Printf.printf
        "  scheduled extraction spans: %d ns (3 rounds, two Hot slots), %d ns (12 rounds, Hot and Cold slots)\n"
        (b1 - a0) (b3 - a2);
      check "literal, explicit: the scheduled spans are the wall times counted" (b1 - a0 = w1 && b3 - a2 = w2)
  | l ->
      failwith
        (Printf.sprintf "multi-code sys: %d extraction slot loops in the program, 4 expected" (List.length l)));
  (* a phase extraction on a Cold block (P3's open point): the other phase and the other families
     follow its wall time, rounds * span(outer) *)
  let header_field key =
    let v = line_after (line_after lit "\nprogram[") (key ^ ": ") in
    int_of_string (String.trim (List.hd (String.split_on_char ']' (List.hd (String.split_on_char ',' v)))))
  in
  let anc = header_field "ancilla" in
  let old_header = Printf.sprintf ", ancilla: %d]" anc
  and new_header = Printf.sprintf ", ancilla: %d]" (anc + 28) in
  let p = index_of lit "\nprogram[" in
  let i = p + index_of (String.sub lit p (String.length lit - p)) old_header in
  let lit_phase =
    String.sub lit 0 i ^ new_header
    ^ String.sub lit (i + String.length old_header) (String.length lit - i - String.length old_header)
    ^ Printf.sprintf
        "  extract Cold[0][0] phase=outer rounds=2 using ancilla[%d,%d) -> syndrome[100000,100028)\n\
        \  decode rounds=2 syndrome[100000,100028)\n"
        anc (anc + 28)
  in
  let out, exp = compile ~mode:`Explicit lit_phase in
  accepted "literal, explicit, phase=outer extraction" out;
  let got = maint_rounds exp in
  let last3 = List.filteri (fun j _ -> j >= List.length got - 3) got in
  Printf.printf
    "  2-round phase=outer extraction on Cold[0]: idle Hot %d, Cold inner %d (both blocks), Cold outer %d \
     (rounds before: 2, 2, 1)\n"
    (List.nth last3 0) (List.nth last3 1) (List.nth last3 2);
  check
    "literal, explicit: a phase=outer extraction drives the inner cadence and the idle Hot blocks by its \
     wall time"
    (last3
    = [ ceil_div (2 * s_out) s_hot; ceil_div (2 * s_out) s_in; ceil_div (ceil_div (2 * s_out) s_in) period ]);
  (* ---- symbolic widths: Hot `hot` blocks, Cold (2*m + 1)/2 ---- *)
  let sym = prepare yoked symbolic_src symbolic_layout in
  let out, nones = compile ~mode:`None sym in
  accepted "symbolic, none" out;
  (* the layout's unproved obligations reach the staged compiler as `requires` facts, read like
     every carried precondition (Expand_env.unit_requires, then Linear_bounds.facts_of_requires) *)
  (match Hashtbl.find_opt Expand_env.unit_requires "coldpair" with
  | Some r ->
      Printf.printf "symbolic: coldpair requires %s (the staged compiler's facts)\n" (Requires.to_string r);
      let texts = List.map Requires.clause_text r in
      check "symbolic: the nonempty families are coldpair's `requires` facts"
        (List.mem "0 < hot" texts && List.mem "hot < hot + 2*m" texts);
      check "symbolic: they are read as facts" (List.length (fst (Linear_bounds.facts_of_requires r)) = 2)
  | None -> failwith "multi-code sys: the symbolic layout's obligations were not carried into coldpair");
  let w = data_width nones in
  Printf.printf "symbolic: data register %s\n" w;
  check "symbolic: the data width is symbolic" (has w "hot" && has w "m");
  let width =
    (Qec_text_input.parse sym).Qec_ast.prog_formals
    |> List.filter_map (function
         | Qec_ast.FFam (ty, c, n) when n <> "LogicalAncilla" -> Some (c, if ty = "Surface" then 9 else 144)
         | _ -> None)
  in
  check "symbolic: Hot hot blocks of 9 and Cold (2*m + 1)/2 of 144"
    (List.map (fun (c, n) -> (fold (subst_idx [ ("hot", Lit 3); ("m", Lit 5) ] c), n)) width
    = [ (Lit 3, 9); (Lit 5, 144) ]);
  let out, bgs = compile ~mode:`Background sym in
  accepted "symbolic, background" out;
  let ss = contract bgs "maintenance@Surface"
  and ys = contract bgs ("maintenance@" ^ yoked_name)
  and os = contract bgs ("maintenance@" ^ yoked_name ^ ".outer") in
  Printf.printf
    "symbolic, background:\n\
    \  spec maintenance@Surface: %s\n\
    \  spec maintenance@%s: %s\n\
    \  spec maintenance@%s.outer: %s\n"
    ss yoked_name ys yoked_name os;
  check "symbolic: Surface blocks: hot" (field_text ss "blocks" = "hot total");
  check "symbolic: yoked blocks: (2*m + 1)/2"
    (field_text ys "blocks" = "(2*m + 1)/2 total" && field_text os "blocks" = "(2*m + 1)/2 total");
  check "symbolic: the rounds are the literal compile's"
    (field ss "round" = field ms "round"
    && field ys "round" = field my "round"
    && field os "period" = field mo "period");
  let out, exs = compile ~mode:`Explicit sym in
  accepted "symbolic, explicit" out;
  check "symbolic, explicit: idle maintenance per family"
    (has exs "call surfaceRound__Surface("
    && has exs ("call surfaceRound__" ^ yoked_name ^ "__inner(")
    && has exs ("call surfaceRound__" ^ yoked_name ^ "__outer("));
  (* ---- refusal: a family's phased code with no period-1 phase, in background mode ---- *)
  let slow =
    List.map
      (fun (c : Code.block) ->
        {
          c with
          Code.phases =
            List.map
              (fun (ph : Code.phase) ->
                if ph.Code.pname = "inner" then { ph with Code.period = Lit 2 } else ph)
              c.Code.phases;
        })
      yoked
  in
  let slow_qec = prepare slow literal_src literal_layout in
  (match compile ~mode:`Background slow_qec with
  | _ -> failwith "multi-code sys: background maintenance of a code with no period-1 phase was accepted"
  | exception Sysc_ir.Refused m ->
      Printf.printf "refused as required: %s\n" m;
      check "the refusal names the code and its periods"
        (has m ("phased code `" ^ yoked_name ^ "` needs a phase of period 1") && has m "inner every 2"));
  let out, _ = compile ~mode:`Explicit slow_qec in
  accepted "no period-1 phase, explicit" out;
  print_endline
    "multi-code sys: per-code helpers, data width, per-code contracts (literal and symbolic), explicit \
     per-family maintenance, C2/C4/C6 and the no-period-1 refusal passed"
