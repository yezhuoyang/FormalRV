open Formalrv_compile
open Gexpr
open Qppm_ast

let parse = Qppm_parse.parse_file
let fail label = failwith ("specialization: " ^ label)
let check label value = if not value then fail label
let run params = Statements.run ~params

let () =
  let refused label action =
    match action () with _ -> fail ("accepted " ^ label) | exception Qppm_specialize.Refused _ -> ()
  in
  let specialized_source =
    parse
      "params n, x\n\
       witness n=2, x=3\n\
       gadget work(n):\n\
      \  for 0 <= x < n:\n\
      \    frame X data[x]\n\
       program[q: n+x+5, c: 1]:\n\
      \  work(n+1)\n\
      \  for 0 <= x < n:\n\
      \    frame X data[x]\n"
  in
  (let specialized, report = Qppm_specialize.apply ~bindings:[ ("n", 2) ] specialized_source in
   check "specialized global declaration"
     (specialized.params = [ "x" ]
     && specialized.witness_decl = Some [ ("x", 3) ]
     && report.specialized = [ ("n", 2) ]);
   check "specialized headers"
     (fold (of_gexpr (Option.get specialized.prog_qubits)) = Add (Lit 2, Add (Var "x", Lit 5))
     || Gexpr.idx_eval (fun _ -> 3) (of_gexpr (Option.get specialized.prog_qubits)) = 10);
   check "specialization respects formal and loop shadowing"
     (run [ ("n", 2); ("x", 3) ] specialized_source = run [ ("x", 3) ] specialized);
   check "no call is expanded" (List.map (fun g -> g.gname) specialized.gadgets = [ "work" ]));
  refused "unknown specialization" (fun () ->
      Qppm_specialize.apply ~bindings:[ ("absent", 1) ] specialized_source);
  refused "negative specialization" (fun () ->
      Qppm_specialize.apply ~bindings:[ ("n", -1) ] specialized_source);
  refused "conflicting witness specialization" (fun () ->
      Qppm_specialize.apply ~bindings:[ ("n", 1) ] specialized_source);
  refused "duplicate specialization" (fun () ->
      Qppm_specialize.apply ~bindings:[ ("n", 2); ("n", 2) ] specialized_source);
  refused "table specialization" (fun () ->
      Qppm_specialize.apply
        ~bindings:[ ("T", 2) ]
        (parse "params T\nprogram[q: 4, c: 1]:\n  frame X data[T[0]]\n"));
  for n = 0 to 5 do
    List.iter
      (fun different ->
        let text =
          "params n\n\
           gadget leaf(count):\n\
          \  for 0 <= k < count:\n\
          \    frame X data[k]\n\
           gadget wrapper(count):\n\
          \  leaf(count+1)\n\
           program[q: n+4, c: 1]:\n\
          \  wrapper(n)\n"
          ^ if different then "  wrapper(n+1)\n" else "  wrapper(n)\n"
        in
        let original = parse text in
        let specialized, report = Qppm_specialize.apply ~bindings:[ ("n", n) ] original in
        check "closed-file constant propagation preserves execution"
          (run [ ("n", n) ] original = run [] specialized);
        check "all call sites must agree before changing an interface"
          (List.mem_assoc "wrapper" report.specialized_calls = not different);
        check "constants propagate through retained wrappers"
          (List.mem_assoc "leaf" report.specialized_calls = not different))
      [ false; true ]
  done;
  print_endline "specialization: execution traces, retained calls and refusal controls passed"
