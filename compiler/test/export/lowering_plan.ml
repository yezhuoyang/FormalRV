open Formalrv_compile
open Gexpr
module S = Qppm_ast
module T = Qec_ast

let require label p = if not p then failwith ("lowering plan: " ^ label)

let read_fixture name =
  let root = if Sys.file_exists "test/fixtures/translation" then "test/" else "" in
  Artifact_io.read_file (root ^ "../fixtures/translation/" ^ name ^ ".qppm")

let rec size (p : Gadget_table.lowering_plan) = 1 + List.fold_left (fun n p -> n + size p) 0 p.children

let rec inspect (p : Gadget_table.lowering_plan) =
  List.iter inspect p.children;
  require "lossless successful node" (T.drops_lost p.losses = 0);
  let sources = List.map (fun (p : Gadget_table.lowering_plan) -> p.source_node) p.children in
  let expected =
    match p.source_node with
    | S.App (a, b) -> [ a; b ]
    | S.ForRange (_, _, _, b) | S.ForRangeH (_, _, _, b) | S.ForRangeDown (_, _, b) | S.Embed (_, b) -> [ b ]
    | S.Ite (pred, a, b) -> (
        match fold (of_gpred pred) with Lit 0 -> [ b ] | Lit 1 -> [ a ] | _ -> [ a; b ])
    | S.Cond (_, (S.MeasP _ | S.FrameP _)) -> []
    | S.Cond (_, b) -> [ b ]
    | _ -> []
  in
  require "every actually lowered source child is recorded in order" (sources = expected);
  (match (p.source_node, p.children) with
  | S.App _, [ a; b ] ->
      require "sequence snapshots link exactly"
        (p.before = a.before && a.after = b.before && p.after = b.after);
      require "sequence emission is the actual child emission"
        (p.target_node = T.mk_seq a.target_node b.target_node)
  | S.Call (name, _, _), [] ->
      let callee = Option.get p.callee in
      require "call keeps its selected native summary" (callee.lname = name);
      require "self call carries a finite stub, not an unfolded body"
        (callee.lself_rank = None || callee.lbody = T.Skip);
      require "call remains one target node"
        (match p.target_node with T.Call (target, _) -> target = name | _ -> false)
  | (S.ForRange _ | S.ForRangeH _ | S.ForRangeDown _), [ _ ] ->
      require "loop records its actual four-coordinate pitch" (p.loop_pitch <> None)
  | _ -> ());
  require "only loop nodes claim a pitch"
    (match p.source_node with
    | S.ForRange _ | S.ForRangeH _ | S.ForRangeDown _ -> true
    | _ -> p.loop_pitch = None);
  require "only call nodes claim a callee"
    (match p.source_node with S.Call _ -> true | _ -> p.callee = None)

let compile text =
  let source = Qppm_parse.parse_file text in
  let normalized = Qppm_hygiene.normalize source in
  let name, d = Option.value source.code_decl ~default:("surface", 1) in
  let code = Code.resolve ~declared:source.codes_decl name d in
  let roots = ref [] in
  let result = Rules1.compile ~plans:(fun owner plan -> roots := (owner, plan) :: !roots) code source in
  let plain = Rules1.compile code source in
  require "capturing evidence changes no compiler result" (result = plain);
  require "one plan per emitted definition plus the main body"
    (List.length !roots = List.length result.file.gadgets + List.length (Option.to_list source.prog_body));
  List.iter
    (fun (owner, plan) ->
      let source_body, target_body =
        match owner with
        | None -> (Option.get normalized.prog_body, result.file.body)
        | Some name ->
            ( (List.find (fun (g : S.gadget) -> g.gname = name) normalized.gadgets).gbody,
              (List.find (fun (g : T.gadget) -> g.gname = name) result.file.gadgets).gbody )
      in
      require "plan is attached to the actual source and emitted body"
        (plan.Gadget_table.source_node = source_body && plan.target_node = target_body);
      inspect plan)
    !roots;
  (result, !roots)

let () =
  require "character reflection preserves Unicode scalars and newlines"
    (Lean_export.render (Lean_export.string_as_chars "A\n\195\169\240\157\149\143")
    = "(String.ofList [Char.ofNat 65, Char.ofNat 10, Char.ofNat 233, Char.ofNat 120143])");
  (try
     ignore (Lean_export.render (Lean_export.string_as_chars "\255"));
     failwith "malformed UTF-8 was accepted"
   with Lean_export.Refused _ -> ());
  List.iter
    (fun name ->
      let result, roots = compile (read_fixture name) in
      require "actual recursive fixtures accepted" (result.refusals = []);
      List.iter
        (fun (report : Recursive_contract.report) ->
          let root = List.assoc (Some report.name) roots in
          let rec check (p : Gadget_table.lowering_plan) =
            (match p.callee with
            | Some callee when callee.lself_rank <> None ->
                require "self-call evidence does not depend on an external caller"
                  (callee.lrecursion = Some report);
                require "probe's zero widths never leak into the final plan"
                  (Call_summary.widths callee.lsummary = report.solved)
            | _ -> ());
            List.iter check p.children
          in
          check root)
        result.recursion_contracts;
      Printf.printf "%s: %d finite native plan nodes\n" name
        (List.fold_left (fun n (_, p) -> n + size p) 0 roots))
    [
      "RecursiveLoop";
      "RecursivePortPreservation";
      "RecursivePortRewrite";
      "CallResources";
      "UncalledRecursive";
      "HeaderLoop";
      "RecordSelection";
      "AllocationBounds";
      "ScopedLoopParents";
      "NestedPortBounds";
    ];
  let headers, _ = compile (read_fixture "HeaderLoop") in
  let sweep = List.find (fun (g : T.gadget) -> g.gname = "sweep") headers.file.gadgets in
  require "loop data capacity is parametric, not one syntactic patch"
    (sweep.gtotals.t_qubits = Var "n" && headers.file.ftotals.t_qubits = Var "n");
  let text =
    "params n\n\
     code surface d=1\n\
     gadget walk(d):\n\
    \  later()\n\
    \  if d != 0:\n\
    \    walk(d-1)\n\
     gadget later():\n\
    \  prepare |T> -> ancilla[7]\n\
     program[q: 1, c: 2]:\n\
    \  walk(n)\n"
  in
  let _, roots = compile text in
  require "failed forward probe does not publish partial plans"
    (List.length roots = 3 && List.length (List.filter (fun (owner, _) -> owner = Some "walk") roots) = 1);
  let _, large = compile (text ^ "\nwitness n=1000000000\n") in
  require "plan size is independent of witness recursion depth"
    (List.map (fun (owner, p) -> (owner, size p)) roots = List.map (fun (owner, p) -> (owner, size p)) large);
  let control =
    "params n\n\
     code surface d=1\n\
     program[q: 1, c: 2]:\n\
    \  measure Z data[0] -> c[0]\n\
    \  when c[0]:\n\
    \    prepare |CCZ> -> ancilla[7]\n\
    \  for n > j >= 0:\n\
    \    measure Z data[0] -> c[1]\n\
    \  if n != 0:\n\
    \    prepare |T> -> ancilla[10]\n\
    \  else:\n\
    \    prepare |Y+> -> ancilla[11]\n"
  in
  let _, roots = compile control in
  let rec guarded (p : Gadget_table.lowering_plan) =
    match (p.source_node, p.children) with
    | S.Cond (_, S.PrepMagic _), [ child ] ->
        require "guard reserves all three CCZ slots"
          (p.after.resources.logical = child.after.resources.logical);
        require "body has definite ports but guard exit has uncertain ports"
          (List.exists (function Lowering_context.PreparedPort _ -> true | _ -> false) child.after.ports
          && List.for_all (function Lowering_context.UncertainPort _ -> true | _ -> false) p.after.ports)
    | _ -> List.iter guarded p.children
  in
  List.iter (fun (_, p) -> guarded p) roots;
  let ctx = Lowering_context.ctx_of_code (Code.of_name "surface" 1) in
  let emitted = ref [] in
  (try
     ignore
       (Statement_lowering.lower_in
          ~capture:(fun p -> emitted := p :: !emitted)
          ctx [] [] 0
          (S.App (S.PrepMagic (S.TState, Lit 0), S.Call ("missing", [], S.MapId))));
     failwith "expected failed body"
   with Lowering_context.Refuse1 _ -> ());
  require "failed subtree is not published" (!emitted = []);
  print_endline
    "lowering plans: source/emission links, final recursive summaries, branch states and failed-probe \
     isolation passed"
