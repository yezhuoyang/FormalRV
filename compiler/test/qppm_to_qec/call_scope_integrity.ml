open Formalrv_compile

let source = Qppm_parse.parse_file
let captured = source "params n\ncode surface d=1\ngadget leaf():\n  frame X data[n]\ngadget outer(n):\n  leaf()\nprogram[q: 2, c: 0]:\n  outer(1)\n"

let rejected name input =
  match Rules1.compile (Code.of_name "surface" 1) input with
  | _ -> failwith ("captured call accepted: " ^ name)
  | exception Lowering_context.Refuse1 reason ->
      if not (String.starts_with ~prefix:"call scope:" reason) then failwith reason

let () =
  if Array.length Sys.argv = 3 && Sys.argv.(1) = "--audit-source" then begin
    let input = source (Artifact_io.read_file Sys.argv.(2)) in
    (match Qppm_scope.check input with
     | None -> print_endline "loop scope: accepted"
     | Some name -> Printf.printf "loop scope: shadowed binder %s\n" name);
    (match Qppm_call_scope.check input with
     | None -> print_endline "call scope: accepted"
     | Some conflict -> Printf.printf "call scope: %s -> %s captures %s\n"
         conflict.caller conflict.callee conflict.scalar);
    print_endline "Scope checks only; no compilation or paper resource proof asserted."
  end else if Array.length Sys.argv > 1 && Sys.argv.(1) = "--reproduce" then
    (match Rules1.compile (Code.of_name "surface" 1) captured with
     | _ -> print_endline "implicit callee capture: ACCEPTED by R1"
     | exception Lowering_context.Refuse1 reason -> print_endline ("implicit callee capture: REFUSED " ^ reason))
  else begin
    rejected "direct" captured;
    let transitive = source "params n\ncode surface d=1\ngadget leaf():\n  frame X data[n]\ngadget bridge():\n  leaf()\ngadget outer(n):\n  bridge()\nprogram[q: 2, c: 0]:\n  outer(1)\n" in
    rejected "transitive" transitive;
    let empty = source "params n\ncode surface d=1\ngadget leaf():\n  frame X data[n]\ngadget outer(n):\n  for 0 <= i < 0:\n    leaf()\nprogram[q: 2, c: 0]:\n  frame X data[0]\n" in
    rejected "uncalled and empty" empty;
    let explicit = source "params n\ncode surface d=1\ngadget leaf(n):\n  frame X data[n]\ngadget outer(n):\n  leaf(n)\nprogram[q: 2, c: 0]:\n  outer(1)\n" in
    assert (Qppm_call_scope.check explicit = None);
    ignore (Rules1.compile (Code.of_name "surface" 1) explicit);
    let unrelated = source "params n\ncode surface d=1\ngadget leaf():\n  frame X data[n]\ngadget outer(k):\n  leaf()\nprogram[q: 2, c: 0]:\n  outer(1)\n" in
    assert (Qppm_call_scope.check unrelated = None);
    ignore (Rules1.compile (Code.of_name "surface" 1) unrelated);
    let cyclic = source "params n\ncode surface d=1\ngadget leaf():\n  frame X data[n]\n  bridge()\ngadget bridge():\n  leaf()\ngadget outer(n):\n  bridge()\nprogram[q: 2, c: 0]:\n  frame X data[0]\n" in
    assert (Option.is_some (Qppm_call_scope.check cyclic));
    let name i = "bridge" ^ string_of_int i in
    let chain = List.init 80 (fun i ->
      { Qppm_ast.gname = name i; gparams = [];
        gbody = Qppm_ast.Call ((if i = 79 then "leaf" else name (i+1)), [], Qppm_ast.MapId) }) in
    let deep = { captured with gadgets = chain @ List.map (fun (g : Qppm_ast.gadget) ->
      if g.gname = "outer" then {g with gbody = Qppm_ast.Call(name 0,[],Qppm_ast.MapId)}
      else g) captured.gadgets } in
    assert (Option.is_some (Qppm_call_scope.check deep));
    print_endline "call scope integrity: direct/transitive/cyclic capture, empty bodies, explicit actuals and unrelated locals passed"
  end
