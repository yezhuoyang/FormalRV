open Formalrv_compile
open Gexpr
open Qppm_ast

let require label condition = if not condition then failwith label
let source = Qppm_parse.parse_file (Artifact_io.read_file Sys.argv.(1))
let gadget = List.hd source.gadgets
let child = Call ("walk", [Sub (Var "d", Lit 1)], MapId)

let count body = Gadget_lowering.self_call_count { gadget with gbody = body }
let refused body =
  match count body with
  | _ -> failwith "unknown recursive loop multiplicity was accepted"
  | exception Lowering_context.Refuse1 reason ->
      require "specific multiplicity refusal"
        (String.starts_with ~prefix:"gadget `walk`: recursive call multiplicity" reason)

let rec calls = function
  | Qec_ast.Call (name, args) -> [name, args]
  | Seq (a, b) -> calls a @ calls b
  | ForRange (_, _, _, body) | Guard (_, body) -> calls body
  | _ -> []

let () =
  require "actual two-trip loop has two children" (Gadget_lowering.self_call_count gadget = 2);
  require "head-first multiplicity" (count (ForRangeH ("j", Lit 0, Lit 2, child)) = 2);
  require "descending multiplicity" (count (ForRangeDown ("j", Lit 2, child)) = 2);
  require "empty recursive range" (count (ForRange ("j", Lit 2, Lit 0, child)) = 0);
  require "nested multiplicity saturates" (count (ForRange ("j", Lit 0, Lit 2,
    ForRangeDown ("k", Lit 2, child))) = 3);
  require "large multiplicity cannot overflow"
    (count (ForRange ("j", Lit 0, Lit max_int, child)) = 3);
  require "ordinary symbolic loops remain supported"
    (count (ForRange ("j", Lit 0, Var "n", FrameP [])) = 0);
  refused (ForRange ("j", Lit 0, Var "n", child));
  refused (ForRangeDown ("j", Var "n", child));
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  require "fixed recursive fixture compiles" (result.refusals = []);
  let target = List.hd result.file.gadgets in
  let contract = Option.get (Recursive_contract.analyze gadget) in
  require "actual emitted recursive guard"
    (Recursive_contract.emitted_guarded contract target.gbody);
  let self = Qec_ast.Call ("walk", [Sub (Var "d", Lit 1)]) in
  let positive = Sub (Lit 1, Sub (Lit 1, Var "d")) in
  let checked = Recursive_contract.emitted_guarded contract in
  require "unguarded recursive target refused" (not (checked self));
  require "runtime guard cannot license zero reservation"
    (not (checked (Qec_ast.Guard ([], self))));
  require "emitted rank capture refused"
    (not (checked (Qec_ast.ForRange ("branch", Lit 0, positive,
      Qec_ast.ForRange ("d", Lit 0, Lit 1, self)))));
  require "nested runtime guard preserves established scalar rank"
    (checked (Qec_ast.ForRange ("branch", Lit 0, positive,
      Qec_ast.Guard ([], Qec_ast.ForRange ("i", Lit 0, Var "trips", self)))));
  (match calls target.gbody with
   | ["walk", args] ->
       let physical = List.nth args 2 in
       let at j = idx_eval (function "d" -> 2 | "j" -> j | _ -> 0) physical in
       require "first child starts after the local allocation" (at 0 = 3);
       require "second child starts after all nine first-child qubits" (at 1 = 12)
   | _ -> failwith "recursive call was lost or duplicated in emitted syntax");
  for depth = 1 to 6 do
    let actual = idx_eval (function "d" -> depth | _ -> 0) target.gtotals.t_anc in
    require "binary recursive header" (actual = 3 * ((1 lsl (depth + 1)) - 1))
  done;
  print_endline "recursive multiplicity: loops, nesting, overflow, emitted guards and child frames passed"
