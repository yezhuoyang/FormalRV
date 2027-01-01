(* `frame-order` (staged option) and its check C4c (Sysc_check.record_frames, frame_cursors).

   A unit's records are in two frames: the `.qec` frame (the records the `.qec` names) and the
   invented frame (the records the compiler adds: a merge's joint outcome, a split's).  P5 puts
   every invented frame above the program's `.qec` extents, so a `.qec` record and an invented
   record never share a cell; the scheduler's linear forms cannot show that where a `.qec` offset
   is a product of a formal and a loop index.

   The program: `grid(k)` measures two disjoint pairs of blocks in each of 3*k trips.  A trip's
   `.qec` records are at `i*(k*12) + j*12`, a product of the formal k and the index i.  Without the
   option the second merge's invented record waits for the first merge's `.qec` records (not proved
   apart), with it the two merges of a trip overlap.  Checked:
   - the option shortens `grid` and leaves the round helper as it was;
   - the report states what C4c proved: the unit's bands, the frame handed to `grid`, the round
     helper's outcomes through `cbase`, the invented frames handed on;
   - the rule (Address_separation.frame_apart) answers only once the check has passed, only for one form in
     the `.qec` frame and one in the invented frame of the same register, and not for a form that
     reads both;
   - controls on the check with units written out: a band that ends above its unit's extent, a
     band proved only at the loop's last trip, a frame handed to a gadget above the caller's
     extent, a helper's band through a base above the extent, a helper's band in an invented group
     of the other register, a helper's band below its base. *)
open Formalrv_compile
open Gexpr
open Sysc_ir

let check label ok =
  if not ok then (
    Printf.printf "FAIL frame order: %s\n" label;
    exit 1)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 100000 total, ";
      "decoders: 64 total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 10000 \
       qubits/us, ";
      "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n\
   spec grid:\n\
  \  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 100000 total, factories: 1 total, \
   decoders: 64 total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, \
   ancilla_bandwidth: 10000 qubits/us }\n"

let source =
  "code surface d=3\n\
   gadget grid(k):\n\
  \  for 0 <= i < 3:\n\
  \    for 0 <= j < k:\n\
   \x20     measure Z data[0] Z data[1] -> c[2*(i*k + j)]\n\
   \x20     measure Z data[2] Z data[3] -> c[2*(i*k + j) + 1]\n\
   program[q: 4, c: 12]:\n\
  \  grid(2)\n"

let qec () =
  let r =
    Qec_lowering.compile_with Qec_lowering.Chain
      (Code.resolve ~declared:[] "surface" 3)
      (Qppm_parse.parse_file source)
  in
  let text = Qec_print.render r.Rules1.file in
  String.concat "\n"
    (List.filter
       (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
       (String.split_on_char '\n' text))

let base = [ "pack-calls"; "pipeline-loops"; "parallel-decode"; "pack-loops"; "late-items" ]

let compile opts text =
  Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
    (Qec_text_input.parse text)

(* a gadget's span at k = 1 *)
let span (out : Compile_output.output) (name : string) : int =
  match
    List.find_opt (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname = name) out.Compile_output.file.Sys_ast.gadgets
  with
  | Some g -> (
      match fold (subst_idx [ ("k", Lit 1) ] g.Sys_ast.gspan) with
      | Lit n -> n
      | e ->
          Printf.printf "FAIL frame order: the span of `%s` is not a number at k = 1: %s\n" name (pp e);
          exit 1)
  | None ->
      Printf.printf "FAIL frame order: no gadget `%s` in the listing\n" name;
      exit 1

(* ---- the check on units written out ---- *)
let read b = Op (Frame ([ b ], []))
let gadget name formals body = { uname = name; uformals = formals; ubody = body; uprogram = false }
let program body = { uname = "program"; uformals = []; ubody = body; uprogram = true }

let qsyn = Expand_env.qec_syn_frame
and qrec = Expand_env.qec_rec_frame

let frames ?(requires = fun _ -> None) extents units =
  Sysc_check.record_frames ~extents ~requires
    ~decide:(fun e -> Unit_rewrites.decide_presences e)
    ~round_helper:Expand_env.is_round_helper
    ~base_var:(fun v -> if Expand_env.is_base_var v then Some (Expand_env.group_of_base_var v) else None)
    ~syn_frame:qsyn ~rec_frame:qrec units

(* [want]: the unit bands, the frames handed on, the bands through a formal, the bands in a group *)
let proved label want (r : Sysc_check.record_frames) =
  let bad = r.Sysc_check.rf_unproved in
  let have =
    (r.Sysc_check.rf_bands, r.Sysc_check.rf_frames, r.Sysc_check.rf_through, r.Sysc_check.rf_hosted)
  in
  check (Printf.sprintf "%s: proved (%s)" label (String.concat "; " bad)) (bad = []);
  check
    (Printf.sprintf "%s: counts (have %d, %d, %d, %d)" label r.Sysc_check.rf_bands r.Sysc_check.rf_frames
       r.Sysc_check.rf_through r.Sysc_check.rf_hosted)
    (have = want)

let refused label needle (r : Sysc_check.record_frames) =
  let bad = r.Sysc_check.rf_unproved in
  check (label ^ ": refused") (bad <> []);
  check
    (Printf.sprintf "%s: the refusal names it (%s)" label (String.concat "; " bad))
    (List.exists (fun m -> has m needle) bad)

let () =
  (* ---- end to end ---- *)
  let text = qec () in
  let plain = compile base text and ordered = compile (base @ [ "frame-order" ]) text in
  check
    (Printf.sprintf "the option shortens `grid` (%d ns with it, %d without, at k = 1)" (span ordered "grid")
       (span plain "grid"))
    (span ordered "grid" < span plain "grid");
  check "the round helper is as it was" (span ordered "surfaceRound" = span plain "surfaceRound");
  let line (out : Compile_output.output) =
    List.find_opt (fun l -> has l "C4 record frames") out.Compile_output.report
  in
  check "without the option the report has no record-frame line" (line plain = None);
  (match line ordered with
  | Some l ->
      check
        ("the report counts the unit bands, the frames and the helper bands: " ^ l)
        (has l "8 `.qec` bands, 2 `.qec` frames handed to gadgets and 4 bands of the units the compiler added"
        && has l "2 invented frames handed on lie at or above their caller's, 0 of them")
  | None -> check "the report has the record-frame line" false);
  (* a compile leaves the rule as its last pass set it; `reset`, which starts every pass, turns it off *)
  Sysc_lin.reset ();
  let sig_of e = (Linear_terms.span_of e (Lit 1)).Linear_terms.sig_ in
  let in_qec = sig_of (Add (Var qrec, Mul (Var "k", Var "i")))
  and invented = sig_of (Add (Var Sysc_alloc.frame_ic, Mul (Var "i", Lit 3)))
  and both = sig_of (Add (Var qrec, Var Sysc_alloc.frame_ic))
  and other = sig_of (Add (Var Sysc_alloc.frame_is, Lit 0)) in
  check "the rule answers nothing before the check has passed"
    (not (Address_separation.frame_apart in_qec invented));
  Address_separation.frame_atoms := [ (qrec, Sysc_alloc.frame_ic); (qsyn, Sysc_alloc.frame_is) ];
  check "a `.qec` record and an invented record are apart"
    (Address_separation.frame_apart in_qec invented && Address_separation.frame_apart invented in_qec);
  check "they are separated at any offsets" (Address_separation.separated in_qec 0 100 invented 0 100);
  check "a form that reads both frames is not judged"
    ((not (Address_separation.frame_apart both invented)) && not (Address_separation.frame_apart in_qec both));
  check "the two registers are not compared" (not (Address_separation.frame_apart in_qec other));
  check "a form is not apart from itself" (not (Address_separation.frame_apart in_qec in_qec));
  Sysc_lin.reset ();
  check "`reset` turns the rule off" (not (Address_separation.frame_apart in_qec invented));
  (* ---- the check, unit by unit ---- *)
  let k = Var "k" and i = Var "i" in
  let ext_g = (Lit 9, Mul (k, Lit 2)) in
  let extents = [ ("g", ext_g); ("program", (Lit 9, Lit 8)) ] in
  let call_g at = program (Call ("g", [ Lit 4; Lit 0; Lit at ])) in
  let g body = gadget "g" [ "k"; qsyn; qrec ] body in
  let loop body = For ("i", Lit 0, k, body) in
  proved "a band of every trip, the last ending at the extent" (1, 2, 0, 0)
    (frames extents [ g (loop (read (BQ (Rec, Mul (i, Lit 2), Lit 2)))); call_g 0 ]);
  refused "a band one cell further" "is not proved inside the unit's extent"
    (frames extents [ g (loop (read (BQ (Rec, Add (Mul (i, Lit 2), Lit 1), Lit 2)))); call_g 0 ]);
  refused "a band outside any loop at the extent's end" "is not proved inside the unit's extent"
    (frames extents [ g (read (BQ (Rec, Mul (k, Lit 2), Lit 1))); call_g 0 ]);
  refused "a frame handed to a gadget one cell above the caller's extent" "frame handed to `g`"
    (frames extents [ g Skip; call_g 1 ]);
  (* a helper: one syndrome bit at `cbase + 3` *)
  let h = gadget "h" [ "cbase" ] (read (BQ (Syn, Add (Var "cbase", Lit 3), Lit 1))) in
  proved "a helper's band through a base in the `.qec` frame, ending at the extent" (0, 2, 1, 0)
    (frames extents [ h; g (Call ("h", [ Add (Var qsyn, Lit 5) ])); call_g 0 ]);
  refused "the same one cell further" "is not proved inside the unit's extent"
    (frames extents [ h; g (Call ("h", [ Add (Var qsyn, Lit 6) ])); call_g 0 ]);
  let base = Var (Expand_env.base_var "o1") in
  proved "a helper's band in an invented group of its register" (0, 2, 0, 1)
    (frames extents [ h; g (Seq (IDef ("o1", Lit 8, Syn), Call ("h", [ base ]))); call_g 0 ]);
  refused "a helper's syndrome band in an invented group of the record register" "of another register"
    (frames extents [ h; g (Seq (IDef ("o1", Lit 8, Rec), Call ("h", [ base ]))); call_g 0 ]);
  let below = gadget "h" [ "cbase" ] (read (BQ (Syn, Sub (Var "cbase", Lit 1), Lit 1))) in
  refused "a helper's band below its base" "is not proved at or above the base of `o1`"
    (frames extents [ below; g (Seq (IDef ("o1", Lit 8, Syn), Call ("h", [ base ]))); call_g 0 ]);
  (* a helper that takes a band as its base and its length *)
  let span = gadget "s" [ "r0"; "n0" ] (read (BQ (Rec, Var "r0", Var "n0"))) in
  proved "a helper's band given as a base and a length, ending at the extent" (0, 2, 1, 0)
    (frames extents [ span; g (Call ("s", [ Add (Var qrec, Mul (k, Lit 2)); Lit 0 ])); call_g 0 ]);
  refused "the same with one cell more" "is not proved inside the unit's extent"
    (frames extents [ span; g (Call ("s", [ Add (Var qrec, Mul (k, Lit 2)); Lit 1 ])); call_g 0 ]);
  (* an extent with a presence the unit's precondition decides: 2 + 6*[k >= 1] cells *)
  let pres = Sub (Lit 1, Sub (Lit 1, k)) in
  let extents_p = [ ("g", (Lit 9, Add (Lit 2, Mul (pres, Lit 6)))); ("program", (Lit 9, Lit 8)) ] in
  let band8 = g (read (BQ (Rec, Lit 0, Lit 8))) in
  let pre name = if name = "g" then Some (Requires.parse "0 < k") else None in
  proved "an extent whose presence the precondition decides" (1, 2, 0, 0)
    (frames ~requires:pre extents_p [ band8; call_g 0 ]);
  refused "the same without the precondition" "is not proved inside the unit's extent"
    (frames extents_p [ band8; call_g 0 ]);
  (* a compiler-added unit that hosts a gadget's `.qec` frame in a group of its own *)
  let host at =
    gadget "w" []
      (Seq
         ( IDef ("o1", Lit 9, Syn),
           Seq
             ( IDef ("o2", Lit 8, Rec),
               Call
                 ("g", [ Lit 4; Add (Var (Expand_env.base_var "o1"), Lit at); Var (Expand_env.base_var "o2") ])
             ) ))
  in
  proved "a gadget's frames hosted in a compiler-added unit's groups" (0, 0, 0, 2)
    (frames extents [ g Skip; host 0; program (Call ("w", [])) ]);
  (* after allocation: an invented frame handed on below the caller's *)
  let fs name =
    if name = "g" then Some [ "k"; qsyn; qrec; Sysc_alloc.frame_is; Sysc_alloc.frame_ic ] else None
  in
  let cursors ?(program_hosts = false) (u : unit_) =
    Sysc_check.frame_cursors ~formals:fs ~extents
      ~requires:(fun _ -> None)
      ~syn_frame:qsyn ~rec_frame:qrec ~inv_syn:Sysc_alloc.frame_is ~inv_rec:Sysc_alloc.frame_ic
      ~bases:(if u.uprogram then (Lit 9, Lit 8) else (Var Sysc_alloc.frame_is, Var Sysc_alloc.frame_ic))
      ~program_hosts u
  in
  check "invented frames at the program's extents are proved"
    (cursors (program (Call ("g", [ Lit 4; Lit 0; Lit 0; Lit 9; Lit 8 ]))) = (2, 0, []));
  check "an invented record frame one cell below is refused"
    (match cursors (program (Call ("g", [ Lit 4; Lit 0; Lit 0; Lit 9; Lit 7 ]))) with
    | 1, 0, [ m ] -> has m "not proved at or above 8"
    | _ -> false);
  (* a hosted `.qec` frame: the callee's invented frame at or above its end (9 syndrome cells, 2*4 record cells) *)
  let is_ = Var Sysc_alloc.frame_is and ic = Var Sysc_alloc.frame_ic in
  let hosting gap =
    gadget "w"
      [ Sysc_alloc.frame_is; Sysc_alloc.frame_ic ]
      (Call ("g", [ Lit 4; is_; ic; Add (is_, Lit 9); Add (ic, Lit gap) ]))
  in
  check "a hosted frame below its callee's invented frame is proved" (cursors (hosting 8) = (2, 2, []));
  check "a hosted record frame that reaches into the callee's invented frame is refused"
    (match cursors (hosting 7) with
    | 2, 1, [ m ] -> has m "is not proved at or above the frame's end"
    | _ -> false);
  check "the program's calls are proved so when it hosts a frame"
    (match cursors ~program_hosts:true (program (Call ("g", [ Lit 4; Lit 9; Lit 8; Lit 18; Lit 15 ]))) with
    | 2, 1, [ m ] -> has m "is not proved at or above the frame's end"
    | _ -> false);
  print_endline
    "frame order: with the option the two merges of a trip overlap; C4c proves the `.qec` bands, the frames \
     handed on and the helpers' bands inside their extents or an invented group, and refuses each unit that \
     breaks it"
