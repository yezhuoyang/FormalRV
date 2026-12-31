(* The listing checks refuse a listing with one fault in it: the mutation controls (`tools/listing_mutants`) on two small
   programs, each compiled with options whose faults the modes plant.  A mode that plants nothing fails, so that an option
   that stops taking effect is seen. *)

open Formalrv_compile
open Lp_window_stages
open Listing_mutants

(* [trips] trips: a joint measurement of a wire with an ancilla, and a frame on its outcome; with [levels], then a loop
   whose trip k measures one wire 2^k times, so that the trips differ in length *)
let joint ?(levels = false) trips =
  String.concat "\n"
  @@ [
       "gadget toyAdd(a):";
       Printf.sprintf "  for 0 <= k < %d:" trips;
       "    prepare |Y+> -> anc[k]";
       "    measure Z q[a+k] Z anc[k] -> m[2*k]";
       "    measure X anc[k] -> m[2*k+1]";
       "    when m[2*k]:";
       "      frame Z q[a+k]";
     ]
  @ (if levels then
       [
         "  for 0 <= k < 3:";
         "    for 0 <= j < 2^k:";
         Printf.sprintf "      measure X q[a] -> m[%d+2^k+j]" (2 * trips);
       ]
     else [])
  @ [ ""; "program[q: 40, c: 1]:"; "  toyAdd(0)"; "  toyAdd(20)"; "" ]

(* [block]: the qubits of a block, which the factories deliver *)
let listing ~block ~opts qec =
  let out =
    Sysc.compile ~maintain:true ~keep_ir:true ~opts ~listing_checks:false
      ~machine:(Sysc_machine.of_text (machine block))
      ~spec_text (Qec_text_input.parse qec)
  in
  Mutant_session.session ~limit:2 ~vsc:out.Compile_output.vsc out.Compile_output.checked
    out.Compile_output.file

let controls name session modes =
  List.iter
    (fun mode ->
      Printf.printf "%s, %s: " name mode;
      check
        (Printf.sprintf "%s: every fault of `%s` is refused" name mode)
        (Mutation_controls.run session mode))
    modes

(* round helpers of a planar patch, with trip clocks *)
let on_surface_code () =
  let code = Code.resolve ~declared:[] "surface" 3 in
  let stage =
    Qec_lowering.compile_with (Qec_lowering.R1 "test") code (Qppm_parse.parse_file (joint ~levels:true 4))
  in
  let session =
    listing ~block:9
      ~opts:
        [
          "pack-calls";
          "pipeline-loops";
          "colour-rounds";
          "parallel-decode";
          "route-rounds";
          "trip-clocks";
          "round-major";
          "layered-rounds";
          "pack-loops";
          "independent-trips";
          "dyadic-clocks";
          "local-rounds";
        ]
      (Qec_print.render stage.Rules1.file)
  in
  controls "surface code" session [ "units"; "spans"; "clocks"; "routes" ];
  controls "surface code, without K6" (Mutant_session.without_k6 session) [ "routes" ]

(* the ladders of a code of many logical qubits, dispatched on a symbolic wire *)
let on_dispatched_ladders () =
  let stage, _ =
    with_wires_per_block 20 (fun () -> lower_with ~source:(joint ~levels:false) bt st ~trips:4 [])
  in
  let session =
    listing ~block:100
      ~opts:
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
        ]
      stage
  in
  controls "dispatched ladders" session [ "units"; "spans"; "fan"; "family" ]

let () =
  on_surface_code ();
  on_dispatched_ladders ();
  finish "listing_mutant_tests"
