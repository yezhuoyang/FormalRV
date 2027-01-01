(* `Reset_read_check`: the side condition of `reset-read`, proved or reported.

   The rule turns `H q; measure Z q -> c; when c: [body; frame X q]` into an X read of q, its
   reset and `when c: body`, when the body does not NAME q.  The check proves, from the gadget's
   carried preconditions, that every data qubit the body names is another qubit than q.

   The gadget of these cases reads q[i] and its guarded body is one frame on another index:
   - `q[i + 1]`: another qubit at every i, proved with no precondition;
   - `q[j]`, j a second formal, no precondition: the rule applies (j is not i by name), and the
     check reports the application: at i = j the body acts on the read qubit;
   - `q[j]` with the precondition `i < j`: proved;
   - `q[j]` with a precondition that does not separate them (`j < 8`): reported. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL reset read check: %s\n" label;
    exit 1)

(* ppmc's H on q[i]: three quarter rotations, about Z, X and Z *)
let quarter (axis : string) (a : int) (m : int) : string list =
  [
    Printf.sprintf "  prepare |Y+> -> anc[%d]" a;
    Printf.sprintf "  measure %s q[i] Z anc[%d] -> m[%d]" axis a m;
    Printf.sprintf "  measure X anc[%d] -> m[%d]" a (m + 1);
    Printf.sprintf "  when m[%d]:" m;
    Printf.sprintf "    frame %s q[i]" axis;
    Printf.sprintf "  when m[%d]:" (m + 1);
    Printf.sprintf "    frame %s q[i]" axis;
  ]

let source ?(transported = false) ?(source_record = false) ~(formals : string) ~(other : string)
    ~(requires : string option) ~(call : string) () : string =
  let h = quarter "Z" 0 0 @ quarter "X" 1 2 @ quarter "Z" 2 4 in
  let outcome = if source_record then "c[0]" else "m[6]" in
  let read =
    [
      Printf.sprintf "  measure %s q[i] -> %s" (if transported then "X" else "Z") outcome;
      "  when " ^ outcome ^ ":";
    ]
    @ (if other = "" then [] else [ Printf.sprintf "    frame Z q[%s]" other ])
    @ [ Printf.sprintf "    frame %s q[i]" (if transported then "Z" else "X") ]
  in
  String.concat "\n"
    ([ "code surface d=3"; Printf.sprintf "gadget g(%s):" formals ]
    @ (if transported then read @ h else h @ read)
    @ (match requires with Some r -> [ "spec g:"; "  requires " ^ r ] | None -> [])
    @ (if source_record then [ "gadget observe():"; "  when c[0]:"; "    frame Z q[7]" ] else [])
    @ [ "program[q: 8, c: 1]:"; "  " ^ call ]
    @ (if source_record then [ "  observe() @ id()" ] else [])
    @ [ "" ])

(* the applications the lowering recorded for a source, judged from the gadget's carried preconditions *)
let verdicts (text : string) : Reset_read_check.verdict list =
  Optional_passes.reset_read.cell := true;
  Fun.protect ~finally:(fun () -> Optional_passes.reset_read.cell := false) @@ fun () ->
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain surface (Qppm_parse.parse_file text) in
  check "the source lowers" (r.Rules1.refusals = []);
  let file, _ = Qec_requires.attach ~source:text r.Rules1.file in
  Reset_read_check.check
    ~requires:
      (List.map (fun (g : Qec_ast.gadget) -> (g.Qec_ast.gname, g.Qec_ast.grequires)) file.Qec_ast.gadgets)
    ~fixed:(fun _ -> [])
    ()

let () =
  List.iter
    (fun transported ->
      (* the transported orientation, and a guard written as a conditional frame (as a source-register
     retry prints it), are the opt-in `reset-read-transported` *)
      Optional_passes.reset_read_transported.cell := true;
      let source = source ~transported in
      let proved v = v.Reset_read_check.not_proved = [] in
      (match verdicts (source ~formals:"i" ~other:"i+1" ~requires:None ~call:"g(2)" ()) with
      | [ v ] ->
          check "q[i + 1] is another qubit than q[i]: proved with no precondition"
            (proved v && v.Reset_read_check.proved = 1)
      | l -> check (Printf.sprintf "one application for q[i + 1] (found %d)" (List.length l)) false);
      (match verdicts (source ~formals:"i, j" ~other:"j" ~requires:None ~call:"g(2, 0)" ()) with
      | [ v ] ->
          check "q[j] with no precondition: the rule applies and the check reports it" (not (proved v));
          let lines, ok = Reset_read_check.report [ v ] in
          check "the report names the unit and does not pass"
            ((not ok)
            && List.exists
                 (fun l -> String.length l > 21 && String.sub l 0 21 = "reset-read NOT PROVED")
                 lines)
      | l -> check (Printf.sprintf "one application for q[j] (found %d)" (List.length l)) false);
      (match verdicts (source ~formals:"i, j" ~other:"j" ~requires:(Some "i < j") ~call:"g(2, 5)" ()) with
      | [ v ] -> check "q[j] under `i < j`: proved" (proved v)
      | l -> check (Printf.sprintf "one application under i < j (found %d)" (List.length l)) false);
      (match verdicts (source ~formals:"i, j" ~other:"j" ~requires:(Some "j < 8") ~call:"g(2, 5)" ()) with
      | [ v ] -> check "q[j] under `j < 8`, which does not separate them: reported" (not (proved v))
      | l -> check (Printf.sprintf "one application under j < 8 (found %d)" (List.length l)) false);
      let text = source ~source_record:true ~formals:"i" ~other:"" ~requires:None ~call:"g(2)" () in
      let surface = Code.resolve ~declared:[] "surface" 3 in
      let parsed = Qppm_parse.parse_file text in
      let compile ?layout ?(input = parsed) backend =
        Optional_passes.reset_read.cell := true;
        Fun.protect
          ~finally:(fun () -> Optional_passes.reset_read.cell := false)
          (fun () ->
            let result = Qec_lowering.compile_with backend ?layout surface input in
            let selected =
              match backend with
              | Qec_lowering.Chain -> List.length !Lower_fuse.reset_reads
              | Qec_lowering.R1 _ -> !Measurement_lowering.reset_read_count
            in
            check
              (Printf.sprintf "reset-read is selected after source-register retry (%d selections)" selected)
              (selected > 0);
            result)
      in
      let chain = compile Qec_lowering.Chain and r1 = compile (Qec_lowering.R1 "reset-read regression") in
      List.iter
        (fun result ->
          check "both orientations/backends lower the retained source outcome"
            (result.Rules1.refusals = [] && result.unresolved = []);
          let text = Qec_print.render result.file in
          check "the emitted file contains exactly one destructive X readout"
            (List.length
               (List.filter
                  (fun line -> String.starts_with ~prefix:"measure X[" (String.trim line))
                  (String.split_on_char '\n' text))
            = 1);
          check "reset-read stores the source C outcome for a caller's feedback"
            (List.exists
               (fun line -> String.starts_with ~prefix:"source c[" (String.trim line))
               (String.split_on_char '\n' text)))
        [ chain; r1 ];
      check "both orientations retain identical chain/R1 source stores and protocols"
        (Qec_print.render chain.file = Qec_print.render r1.file);
      (* R1's layout path does not infer a gadget formal's wire range from its call.
     Instantiate this fixture's wire at its sole actual i=2 in both backends; its
     retained cross-gadget source record and both H orientations stay unchanged. *)
      let fixed =
        {
          parsed with
          Qppm_ast.gadgets =
            List.map
              (fun (g : Qppm_ast.gadget) ->
                if g.gname = "g" then
                  { g with gbody = Qppm_ast.map_exprs (Prog.subst_e [ ("i", Gexpr.Lit 2) ]) g.gbody }
                else g)
              parsed.gadgets;
        }
      in
      let layout = Code_layout.parse ~declared:[] "LogicData surface d=3 wires=[0,8)\n" in
      let chain_layout = compile ~layout ~input:fixed Qec_lowering.Chain in
      let r1_layout = compile ~layout ~input:fixed (Qec_lowering.R1 "layout reset-read retry regression") in
      check "layout retry reruns reset-read and preserves the R1 protocol"
        (chain_layout.Rules1.refusals = [] && chain_layout.unresolved = []
        && Qec_print.render chain_layout.file = Qec_print.render r1_layout.file);
      check "a correction body touching the reset wire is not fused"
        (verdicts (source ~formals:"i" ~other:"i" ~requires:None ~call:"g(2)" ()) = []);
      let items = Measurement_lowering.flatten_items (List.hd parsed.Qppm_ast.gadgets).gbody in
      let measured = if transported then 0 else 15 in
      let selected =
        List.mapi
          (fun i p ->
            match p with
            | Qppm_ast.MeasP ([ f ], dst) when i = measured ->
                Qppm_ast.MeasP ([ { f with sel = Some { creg = Qppm_ast.C; cidx = Gexpr.Lit 0 } } ], dst)
            | _ -> p)
          items
      in
      check "selected readout is not mistaken for an unconditional reset"
        (Measurement_lowering.match_reset_read selected = None);
      let hmeasure = if transported then 3 else 1 in
      let selected_h =
        List.mapi
          (fun i p ->
            match p with
            | Qppm_ast.MeasP (f :: fs, dst) when i = hmeasure ->
                Qppm_ast.MeasP ({ f with sel = Some { creg = Qppm_ast.C; cidx = Gexpr.Lit 0 } } :: fs, dst)
            | _ -> p)
          items
      in
      check "selected H factor is not mistaken for the generated private capsule"
        (Measurement_lowering.match_reset_read selected_h = None);
      let guard = if transported then 1 else 16 in
      let private_read =
        List.mapi
          (fun i p ->
            match p with
            | Qppm_ast.Cond (s, b) when i = guard ->
                Qppm_ast.Cond
                  ( s,
                    Qppm_ast.App
                      ( Qppm_ast.Cond
                          ( { creg = Qppm_ast.M; cidx = Gexpr.Lit 0 },
                            Qppm_ast.FrameP
                              [ { reg = Qppm_ast.Q; kind = Qppm_ast.Z; qubit = Gexpr.Lit 7; sel = None } ] ),
                        b ) )
            | _ -> p)
          items
      in
      check "a retained body cannot read a removed private H outcome"
        (Measurement_lowering.match_reset_read private_read = None))
    [ false; true ];
  Optional_passes.reset_read_transported.cell := false;
  (* without the option the transported orientation is not a reset read, as before it *)
  let transported_items =
    Measurement_lowering.flatten_items
      (List.hd
         (Qppm_parse.parse_file
            (source ~transported:true ~formals:"i" ~other:"i+1" ~requires:None ~call:"g(2)" ()))
           .Qppm_ast.gadgets)
        .gbody
  in
  check "without reset-read-transported the transported orientation is left as it is"
    (Measurement_lowering.match_reset_read transported_items = None);
  (* operands a layout placed on a family of 98 logical qubits a block: wire w is (w / 98, w mod 98), so two
     wires a constant apart are two qubits; two wires not ordered, or blocks of two sizes, are reported *)
  let placed ?(k = 98) (w : Gexpr.idx) : Qec_ast.lfactor =
    {
      Qec_ast.lkind = Qppm_ast.Z;
      lfam = "Data";
      patch = Gexpr.Div (w, Gexpr.Lit k);
      logical = Gexpr.Mod (w, Gexpr.Lit k);
      bound_depth = 0;
      lsel = None;
    }
  in
  let at (v : string) (n : int) = Gexpr.Add (Gexpr.Var v, Gexpr.Lit n) in
  let judged q body =
    (Reset_read_check.application ~requires:[] ~fixed:[] ("g", q, body, [])).Reset_read_check.not_proved = []
  in
  check "placed wires b + 12 and b + 13 are other qubits than b + 14"
    (judged (placed (at "b" 14)) [ placed (at "b" 12); placed (at "b" 13) ]);
  check "placed wires b + 14 and c + 12 are not told apart"
    (not (judged (placed (at "b" 14)) [ placed (at "c" 12) ]));
  check "the same wire is not told apart from itself"
    (not (judged (placed (at "b" 14)) [ placed (at "b" 14) ]));
  check "blocks of two sizes are not compared by their wires"
    (not (judged (placed (at "b" 14)) [ placed ~k:49 (at "b" 12) ]));
  print_endline
    "reset read check: both Hadamard orientations preserve source outcomes in both backends; disjointness is \
     proved or reported"
