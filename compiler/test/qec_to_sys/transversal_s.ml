(* `transversal-s` (Transversal_rules.transversal_s_window, Expand_states.expand_transversal): a quarter rotation of a Z logical is
   S on a code that declares it.  Run with TS_OUT=DIR to write the listings for the resource VM. *)
open Formalrv_compile
open Qppm_sim
open Test_support

let machine_text =
  String.concat ""
    [
      "machine { qubits: 100000000 total, decoders: 640 total, factories: 8 total, classical_data_bandwidth: \
       10000000 bits/us, ";
      "qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, max_parallel_gates: \
       1000000 total, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 1000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n";
      "spec factory:\n\
      \  resource { output_qubits: 7 total, workspace_qubits: 1000 total, latency: 135000 ns, gates: 10 \
       total, decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n";
    ]

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let quarter ~neg =
  String.concat "\n"
    ([
       "gadget q():";
       "  prepare |Y+> -> anc[0]";
       "  measure Z q[0] Z anc[0] -> m[0]";
       "  measure X anc[0] -> m[1]";
       "  when m[0]:";
       "    frame Z q[0]";
       "  when m[1]:";
       "    frame Z q[0]";
     ]
    @ (if neg then [ "  frame Z q[0]" ] else [])
    @ [ "program[q: 1, c: 10]:"; "  q()"; "" ])

let declared (code : Code.block) =
  let on g = List.init code.Code.n (fun q -> (g, [ q ])) in
  {
    code with
    Code.name = code.Code.name ^ "S";
    tgates =
      [
        { Code.tname = "S"; tops = on "Sdg"; trelabel = None };
        { Code.tname = "Sdg"; tops = on "S"; trelabel = None };
      ];
  }

let rec gates = function
  | Qec_ast.Seq (a, b) -> gates a @ gates b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> gates b
  | Qec_ast.Stmt (Qec_ast.Transversal x) -> [ x.tgate ]
  | _ -> []

let rec merges = function
  | Qec_ast.Seq (a, b) -> merges a + merges b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> merges b
  | Qec_ast.Stmt (Qec_ast.MergeOp _) -> 1
  | _ -> 0

let lowered code ~on ~neg =
  Optional_passes.transversal_s.cell := on;
  Sysc_transversal.reset ();
  let f =
    (Qec_lowering.compile_with (Qec_lowering.R1 "test") code (Qppm_parse.parse_file (quarter ~neg)))
      .Rules1.file
  in
  Optional_passes.transversal_s.cell := false;
  f

let listing file =
  let machine = Sysc_machine.of_text machine_text in
  Parameter_point.point := Some [];
  let strip text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false
      ~opts:[ "derive-contracts"; "pack-calls"; "late-items" ]
      ~machine_inputs:(Machine_text.machine_inputs machine_text)
      ~machine ~spec_text:""
      (Qec_text_input.parse (strip (Qec_print.render file)))
  in
  Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file

let write path text =
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc

let () =
  Random.init 20261102;
  (* the rotation is S: on |+>, the amplitude of |1> is i (+-i for the negative rotation), for every outcome *)
  List.iter
    (fun neg ->
      let f = Qppm_parse.parse_file (quarter ~neg) in
      for _ = 1 to 8 do
        let r = sqrt 0.5 in
        let st = { re = [| r; r |]; im = [| 0.; 0. |]; bits = 1 } in
        run f st "q" [];
        let d = (st.re.(0) *. st.re.(0)) +. (st.im.(0) *. st.im.(0)) in
        let re1 = ((st.re.(1) *. st.re.(0)) +. (st.im.(1) *. st.im.(0))) /. d
        and im1 = ((st.im.(1) *. st.re.(0)) -. (st.re.(1) *. st.im.(0))) /. d in
        check
          (Printf.sprintf "the %s rotation is %s"
             (if neg then "negative" else "positive")
             (if neg then "S-dagger" else "S"))
          (Float.abs re1 < 1e-9 && Float.abs (im1 -. if neg then -1. else 1.) < 1e-9)
      done)
    [ false; true ];
  let code = declared Code.steane in
  check "Steane's Sdg on every qubit is its S" (Sysc_transversal.admits code "S" = Ok ());
  check "and S on every qubit its S-dagger" (Sysc_transversal.admits code "Sdg" = Ok ());
  let off = lowered code ~on:false ~neg:false
  and on = lowered code ~on:true ~neg:false
  and on_neg = lowered code ~on:true ~neg:true in
  let body (f : Qec_ast.qec_file) = (List.hd f.gadgets).gbody in
  check "off: a surgery" (gates (body off) = [] && merges (body off) > 0);
  check "on: the gate, no merge" (gates (body on) = [ "S" ] && merges (body on) = 0);
  check "the negative rotation: its inverse" (gates (body on_neg) = [ "Sdg" ]);
  (* a code without the gate keeps its surgery: the rotated surface code's S is the mid-round fold *)
  let surface = lowered (Code.rotated_surface 3) ~on:true ~neg:false in
  check "the surface code keeps its surgery" (gates (body surface) = [] && merges (body surface) > 0);
  (* Zhou2025 F22: the fold-transversal S as "a single physical gate layer followed by qubit rearrangement" is no
     gate of the rotated surface code: S (or S-dagger) on a diagonal's qubits and CZ on its mirrored pairs, for both
     diagonals, then no relabelling, the fold itself or the rotation of H, maps an X face onto an X face times a Z on
     the mirrored X face, which no data layer repairs.  (Why a fold S is applied mid-round instead.) *)
  List.iter
    (fun d ->
      let rs = Code.rotated_surface d in
      let folds = [ ("main", fun r c -> (c, r)); ("anti", fun r c -> (d - 1 - c, d - 1 - r)) ] in
      let relabels mirror =
        [
          None;
          Some
            (Array.init (d * d) (fun q ->
                 let r, c = mirror (q / d) (q mod d) in
                 (r * d) + c));
          (Code.rotated_surface_h d).Code.trelabel;
        ]
      in
      let any =
        List.exists
          (fun (_, mirror) ->
            let fixed =
              List.filter
                (fun q ->
                  let r, c = mirror (q / d) (q mod d) in
                  (r * d) + c = q)
                (List.init (d * d) Fun.id)
            in
            let pairs =
              List.filter_map
                (fun q ->
                  let r, c = mirror (q / d) (q mod d) in
                  let p = (r * d) + c in
                  if q < p then Some (q, p) else None)
                (List.init (d * d) Fun.id)
            in
            List.exists
              (fun s1 ->
                List.exists
                  (fun trelabel ->
                    let tops =
                      List.map (fun q -> (s1, [ q ])) fixed @ List.map (fun (a, b) -> ("CZ", [ a; b ])) pairs
                    in
                    let code =
                      {
                        rs with
                        Code.name = Printf.sprintf "SurfaceFold%d" d;
                        tgates =
                          [ { Code.tname = "S"; tops; trelabel }; { Code.tname = "Sdg"; tops; trelabel } ];
                      }
                    in
                    Sysc_transversal.reset ();
                    Sysc_transversal.admits code "S" = Ok () || Sysc_transversal.admits code "Sdg" = Ok ())
                  (relabels mirror))
              [ "S"; "Sdg" ])
          folds
      in
      check (Printf.sprintf "d = %d: no fold S is a data layer of the rotated surface code" d) (not any);
      Sysc_transversal.reset ();
      check
        (Printf.sprintf "control, d = %d: the same certificate admits its H (data layer and rotation)" d)
        (Sysc_transversal.admits (Code.with_builtin_tgates rs) "H" = Ok ()))
    [ 3; 5 ];
  Sysc_transversal.reset ();
  let text_on = listing on and text_off = listing off in
  check "the listing runs Sdg on the block" (contains text_on "Sdg ");
  (match Sys.getenv_opt "TS_OUT" with
  | Some d ->
      write (d ^ "/off.sysprog") text_off;
      write (d ^ "/on.sysprog") text_on;
      write (d ^ "/m.machine") machine_text
  | None -> ());
  if !fails > 0 then exit 1;
  print_endline "transversal s: a quarter rotation as a declared gate"
