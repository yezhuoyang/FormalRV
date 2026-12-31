open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("quantum emission: " ^ name)

let rejects name thunk =
  try
    ignore (thunk ());
    failwith ("quantum emission accepted " ^ name)
  with Prog.Perr _ -> ()

let approx = { Ppmc.zero_counts with synth_eps = Var "compilerE" }

let multiline =
  [
    "  requires 1 ≤ dim";
    "  assumes {{ |0⟩_q[0,dim) }}";
    "  ensures {{ |0⟩_q[0]";
    "    ⊗ |0⟩_q[1,dim) }}";
    "  outcomes none";
  ]

let post lines = Progc.clause_text "ensures" lines

let put path lines =
  let oc = open_out_bin path in
  output_string oc (String.concat "\n" lines ^ "\n");
  close_out oc

let () =
  let exact = Progc.spec_lines approx multiline in
  check "suffix follows the complete multiline assertion"
    (post exact = "{{ |0⟩_q[0] ⊗ |0⟩_q[1,dim) }}  within ||.|| <= compilerE");
  check "exact zero is byte-preserving" (Progc.spec_lines Ppmc.zero_counts multiline = multiline);
  let inherited = Progc.annotate_quantum "sourceE" multiline in
  let composed = Progc.spec_lines ~continuity:"L" approx inherited in
  check "source quantum allowance is retained with explicit continuity"
    (post composed = "{{ |0⟩_q[0] ⊗ |0⟩_q[1,dim) }}  within ||.|| <= (compilerE + ((L) * (sourceE)))");
  check "zero additional error still retains scaled source error"
    (post (Progc.spec_lines ~continuity:"L" Ppmc.zero_counts inherited)
    = "{{ |0⟩_q[0] ⊗ |0⟩_q[1,dim) }}  within ||.|| <= ((L) * (sourceE))");
  let header = "params dim, sourceE, sourceP, ppm0_ResourceContinuity_0" in
  let assembly_source = header :: "spec program:" :: inherited in
  let f =
    { Prog.empty_prog_file with fparams = [ "dim"; "sourceE"; "sourceP"; "ppm0_ResourceContinuity_0" ] }
  in
  let assembled = Progc.assemble f assembly_source [] Qppm_ast.Nop (Lit 1) (Lit 0) "program" in
  check "assembly declares a fresh explicit source-error continuity input"
    (Prog.starts_with "params  dim, sourceE, sourceP, ppm0_ResourceContinuity_0, ppm0_ResourceContinuity_1\n"
       assembled
    && List.length (Prog.split_on "((ppm0_ResourceContinuity_1) * (sourceE))" assembled) = 2);
  rejects "missing source-error continuity" (fun () -> Progc.spec_lines approx inherited);
  rejects "error before a tensor continuation" (fun () ->
      Progc.spec_lines approx [ "ensures {{ |0⟩_q[0] within ||.|| <= sourceE"; "⊗ |0⟩_q[1] }}" ]);
  rejects "misplaced assumes allowance" (fun () ->
      Progc.spec_lines approx [ "assumes {{ |0⟩_q[0] }} within ||.|| <= sourceE"; "ensures {{ |0⟩_q[0] }}" ]);
  rejects "duplicate allowance" (fun () ->
      Progc.spec_lines ~continuity:"L" approx
        [ "ensures {{ |0⟩_q[0] }} within ||.|| <= first within ||.|| <= second" ]);
  rejects "malformed allowance" (fun () ->
      Progc.spec_lines ~continuity:"L" approx [ "ensures {{ |0⟩_q[0] }} within ||.|| <= (" ]);
  rejects "unfinished ensures" (fun () -> Progc.spec_lines approx [ "ensures {{ |0⟩_q[0]"; "outcomes none" ]);
  let wrapped =
    [
      "requires 1 ≤ dim";
      "assumes {{ |0⟩_q[0] }}";
      "ensures {{ |0⟩_q[0] }} within";
      "||.|| <= sourceE";
      "outcomes none";
    ]
  in
  check "a wrapped quantum suffix is retained"
    (snd (Progc.quantum_source (Progc.spec_lines ~continuity:"L" approx wrapped))
    = Some "(compilerE + ((L) * (sourceE)))");
  rejects "wrapped misplaced assumes allowance" (fun () ->
      Progc.spec_lines approx
        [ "assumes {{ |0⟩_q[0] }} within"; "||.|| <= sourceE"; "ensures {{ |0⟩_q[0] }}" ]);
  let inline =
    [ "requires 1 ≤ dim"; "assumes {{ |0⟩_q[0] }}"; "∀ x < 2 . ensures {{ |x⟩_q[0] }}"; "outcomes none" ]
  in
  let inline_output = Progc.spec_lines approx inline in
  check "inline binder preserved, without unspecified fallback"
    (List.exists (Prog.starts_with "  ∀ x < 2 . ensures") inline_output
    && not (List.exists (fun l -> List.length (Prog.split_on "unspecified" l) > 1) inline_output));
  let probability =
    [
      "requires 1 ≤ dim";
      "assumes {{ 2 * |0⟩_q[0] }}";
      "ensures {{ |0⟩_q[0] }} within ||.|| <= sourceE";
      "outcomes Pr[ c[0] = 0 ] = 1 within";
      "probability <= sourceP";
    ]
  in
  let probability_output = Progc.spec_lines ~continuity:"L" ~readout_continuity:"a + b" approx probability in
  let approximate_body = Passes.to_ppm (Prog.CRz (Lit 0, Lit 4)) in
  let assembled_probability =
    Progc.assemble f
      (header :: "spec program:" :: List.map (fun line -> "  " ^ line) probability)
      [] approximate_body (Lit 1) (Lit 1) "program"
  in
  check "assembly declares separate resource and readout continuity inputs"
    (List.length (Prog.split_on "ppm0_ResourceContinuity_1" assembled_probability) > 1
    && List.length (Prog.split_on "ppm0_ReadoutContinuity_1" assembled_probability) > 1
    && List.length (Prog.split_on "(1 * (sourceP))" assembled_probability) = 2);
  rejects "authored probability is not a normalization proof" (fun () ->
      Progc.spec_lines ~continuity:"L" approx probability);
  (* Optional actual-source controls write only to the caller's explicit scratch directory.
     The companion Lean test reparses these independently and checks the exact recurrence. *)
  if Array.length Sys.argv = 3 then begin
    let root = Sys.argv.(1) and output = Sys.argv.(2) in
    put (Filename.concat output "compound.lines") (Progc.spec_lines ~continuity:"a + b" approx inherited);
    put (Filename.concat output "inline.lines") inline_output;
    put (Filename.concat output "wrapped.lines") (Progc.spec_lines ~continuity:"L" approx wrapped);
    put (Filename.concat output "probability.lines") probability_output;
    List.iter
      (fun (stem, rel, unit) ->
        let source = Progc.load_prog (Filename.concat root rel) in
        let rows = Prog.spec_blocks (Prog.split_on "\n" source) in
        let lines =
          match List.assoc_opt unit rows with
          | Some lines -> lines
          | None -> failwith ("missing actual source row " ^ unit)
        in
        let original, old_error = Progc.quantum_source lines in
        check (stem ^ " has a complete source assertion") (Prog.ends_with "}}" original);
        check (stem ^ " current source error is exact") (old_error = None);
        let emitted = Progc.spec_lines approx lines in
        check (stem ^ " exact full assertion preserved") (fst (Progc.quantum_source emitted) = original);
        let inherited = Progc.annotate_quantum "sourceE" lines in
        let composed = Progc.spec_lines ~continuity:"continuity" approx inherited in
        put (Filename.concat output (stem ^ ".exact.lines")) emitted;
        put (Filename.concat output (stem ^ ".inherited.lines")) composed;
        Printf.printf "actual source %s: multiline exact/inherited controls passed\n" stem)
      [
        ("Shor-program", "Examples/Shor/Shor.prog", "shor");
        ("Gidney2025-program", "Audit/Gidney2025/Gidney2025.prog", "gidney2025");
        ("Gidney2025-gGradientPrep", "Audit/Gidney2025/Gidney2025.prog", "gGradientPrep");
        ("CainXu2026-program", "Audit/CainXu2026/CainXu2026.prog", "cainxu2026");
        ("CainXu2026-cxIQFT", "Audit/CainXu2026/CainXu2026.prog", "cxIQFT");
      ];
    let source =
      Progc.load_prog
        (Filename.concat root "Audit/CompilationApproximation_2026_09_05/ScopedInheritedRz.prog")
    in
    let lines = List.assoc "program" (Prog.spec_blocks (Prog.split_on "\n" source)) in
    check "actual inherited Rz source has its authored 1/16 allowance"
      (snd (Progc.quantum_source lines) = Some "1/16");
    put
      (Filename.concat output "ScopedInheritedRz.actual.lines")
      (Progc.spec_lines ~continuity:"continuity" approx lines);
    print_endline "actual ScopedInheritedRz source: authored 1/16 retained"
  end;
  print_endline "quantum emission: multiline placement, inherited error, and refusal controls passed"
