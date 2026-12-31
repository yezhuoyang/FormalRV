open Formalrv_compile

let check label condition = if not condition then failwith ("source spec slicing: " ^ label)

let () =
  check "blank and comment lines preserve the full semantic row"
    (Prog.spec_blocks
       [
         "spec first:";
         "  requires 1 <= dim";
         "";
         "   ";
         "# comment";
         "  assumes {{ |0> }}";
         "  # comment";
         "";
         "  ensures {{ |0> }}";
         "";
         "  outcomes none";
       ]
    = [
        ("first", [ "  requires 1 <= dim"; "  assumes {{ |0> }}"; "  ensures {{ |0> }}"; "  outcomes none" ]);
      ]);
  check "resource comments cannot close the resource block"
    (Prog.spec_blocks
       [
         "spec first:";
         "  requires 1 <= dim";
         "  resource { toffoli: 0,";
         "";
         "# }";
         "  # }";
         "  clifford: 1";
         "  }";
         "";
         "  ensures {{ |0> }}";
         "  outcomes none";
       ]
    = [ ("first", [ "  requires 1 <= dim"; "  ensures {{ |0> }}"; "  outcomes none" ]) ]);
  check "a real unindented block closes the active spec"
    (Prog.spec_blocks
       [
         "spec first:";
         "  requires 1 <= dim";
         "";
         "# still first";
         "  ensures {{ |0> }}";
         "gadget next[q:1]():";
         "  H(0)";
         "  ensures not_a_spec";
         "";
         "spec second:";
         "  requires 2 <= dim";
         "  ensures {{ |1> }}";
       ]
    = [
        ("first", [ "  requires 1 <= dim"; "  ensures {{ |0> }}" ]);
        ("second", [ "  requires 2 <= dim"; "  ensures {{ |1> }}" ]);
      ]);
  (* An explicit path also checks the real source without baking a machine path into runtest. *)
  if Array.length Sys.argv > 1 then begin
    let text = Artifact_io.read_file Sys.argv.(1) in
    let row = List.assoc "gidneyInterior" (Prog.spec_blocks (Prog.split_on "\n" text)) in
    let expected =
      [
        "  ∀ x < 2^(3*i+5) .";
        "  requires   1 ≤ i  ∧  3*i + 5 ≤ dim";
        "  assumes    {{ |x⟩_q[0, 3*i+5) }}";
        "  ensures    {{ |vInt(i, x)⟩_q[0, 3*i+5) }}";
        "  outcomes   none";
      ]
    in
    check "actual MeasAdder binder/requires/assumes/ensures/outcomes survive" (row = expected);
    check "source resource column remains outside the semantic slice"
      (not (List.exists (fun l -> Prog.starts_with "resource" (Prog.trim l)) row));
    print_endline "actual MeasAdder source row retained"
  end;
  print_endline "source spec slicing regressions passed"
