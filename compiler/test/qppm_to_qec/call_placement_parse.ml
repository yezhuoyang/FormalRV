open Formalrv_compile

let file placement =
  "code surface d=3\n\ngadget touch():\n" ^ "  measure Z data[0] -> c[0]\n\nprogram[q: 2, c: 1]:\n  touch()"
  ^ placement ^ "\n"

let () =
  List.iter
    (fun placement ->
      match Qppm_parse.parse_file (file placement) with
      | _ -> failwith ("call placement silently accepted: " ^ placement)
      | exception Qppm_parse.Parse_error _ -> ())
    [
      " @ shfit(1)";
      " @ reverse()";
      " @ id(1)";
      " @ shift()";
      " @ shift(1, 2)";
      " @ id() trailing()";
      " @ shift(1) trailing()";
    ];
  List.iter
    (fun (placement, expected) ->
      let source = Qppm_parse.parse_file (file placement) in
      (match source.prog_body with
      | Some (Qppm_ast.Call ("touch", [], actual)) when actual = expected -> ()
      | _ -> failwith ("call placement not preserved: " ^ placement));
      if expected = Qppm_ast.MapId then begin
        let result = Rules1.compile (Code.of_name "surface" 3) source in
        if result.refusals <> [] then failwith "identity placement refused"
      end)
    [
      ("", Qppm_ast.MapId);
      (" @ id()", MapId);
      (" @ shift(1)", MapShift (Gexpr.Lit 1));
      (" @ shift((1 + 2) - 2)", MapShift (Gexpr.Sub (Add (Lit 1, Lit 2), Lit 2)));
    ];
  Printf.printf "call placement parser: seven refusal and four retained-map controls passed\n"
