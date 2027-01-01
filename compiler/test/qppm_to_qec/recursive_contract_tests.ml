open Formalrv_compile
open Gexpr
open Qppm_ast

let require label b = if not b then failwith label

let rec calls = function
  | Qec_ast.Call (_, args) -> [ args ]
  | Seq (a, b) -> calls a @ calls b
  | ForRange (_, _, _, body) | Guard (_, body) -> calls body
  | _ -> []

let refuses fragment run =
  match run () with
  | _ -> failwith ("accepted: " ^ fragment)
  | (exception Lowering_context.Refuse1 reason) | (exception Recursive_contract.Refused reason) ->
      let n = String.length fragment in
      let rec contains i =
        i + n <= String.length reason && (String.sub reason i n = fragment || contains (i + 1))
      in
      require ("wrong diagnostic: " ^ reason) (contains 0)

let () =
  (* The reader accepts program syntax; the emitter's trailing count ledger is metadata. *)
  let text =
    Artifact_io.read_file Sys.argv.(2)
    |> String.split_on_char '\n'
    |> List.filter (fun line -> not (String.starts_with ~prefix:"resource {" line))
    |> String.concat "\n"
  in
  let old = Qec_text_input.parse text in
  let gadget = List.hd old.gadgets in
  let env = function "d" -> 2 | "W" -> 1 | _ -> 0 in
  (match calls gadget.gbody with
  | [ first; second ] ->
      let start = idx_eval env (List.nth first 3) in
      let next = idx_eval env (List.nth second 3) in
      let child_width = idx_eval (function "d" -> 1 | "W" -> 2 | _ -> 0) gadget.gtotals.t_anc in
      require "actual old children 18 apart" (next - start = 18);
      require "actual child needs 24" (child_width = 24);
      require "actual six-qubit overlap" (start + child_width - next = 6)
  | _ -> failwith "archived recursive calls changed");
  let source = Qppm_parse.parse_file (Artifact_io.read_file Sys.argv.(1)) in
  refuses "calls itself with another `W`" (fun () -> Rules1.compile (Code.of_name "surface" 1) source);
  (* Production alpha-renaming must expose loop capture before recurrence admission. *)
  let shadowed = Qppm_parse.parse_file (Artifact_io.read_file Sys.argv.(3)) in
  refuses "calls itself with another `W`" (fun () -> Rules1.compile (Code.of_name "surface" 1) shadowed);
  let call d w = Call ("walk", [ d; w ], MapId) in
  let down = Sub (Var "d", Lit 1) in
  let guard body = Ite (PNonzero (Var "d"), body, Nop) in
  let base body = { gname = "walk"; gparams = [ "d"; "W" ]; gbody = body } in
  refuses "every recursive call must decrease" (fun () ->
      Recursive_contract.analyze (base (guard (App (call down (Var "W"), call (Var "d") (Var "W"))))));
  refuses "positive `d`" (fun () -> Recursive_contract.analyze (base (call down (Var "W"))));
  refuses "positive `d`" (fun () ->
      Recursive_contract.analyze (base (Cond ({ cidx = Lit 0; creg = C }, call down (Var "W")))));
  refuses "shadows recursion rank" (fun () ->
      Recursive_contract.analyze (base (guard (ForRange ("d", Lit 0, Lit 2, call down (Var "W"))))));
  let changing = base (guard (call down (Add (Var "W", Lit 1)))) in
  let contract = Option.get (Recursive_contract.analyze changing) in
  let constant : Recursive_contract.resources =
    { syndrome = Lit 0; physical = Lit 3; logical = Lit 0; records = Lit 2; source = Lit 0 }
  in
  ignore (Recursive_contract.solve contract constant);
  List.iter
    (fun resources ->
      refuses "calls itself with another `W`" (fun () -> Recursive_contract.solve contract resources))
    [
      { constant with syndrome = Var "W" };
      { constant with physical = Var "W" };
      { constant with logical = Var "W" };
      { constant with records = Var "W"; source = Lit 0 };
    ];
  (* Independent recurrence evaluation, including a rank in the second formal.
     This checks the actual OCaml solver, not a second copy of its closed form. *)
  List.iter
    (fun children ->
      let child = Call ("cost", [ Var "W"; down ], MapId) in
      let g =
        {
          gname = "cost";
          gparams = [ "W"; "d" ];
          gbody = guard (if children = 1 then child else App (child, child));
        }
      in
      let checked = Option.get (Recursive_contract.analyze g) in
      require "rank need not be first" (Recursive_contract.rank checked = "d");
      let solved =
        Recursive_contract.solve checked
          {
            syndrome = Var "W";
            physical = Mul (Lit 3, Var "W");
            logical = Lit 1;
            records = Add (Var "W", Lit 2);
            source = Lit 0;
          }
      in
      List.iter
        (fun w ->
          for depth = 0 to 6 do
            let rec reference local = function
              | 0 -> local
              | n -> local + (children * reference local (n - 1))
            in
            let eval = idx_eval (function "d" -> depth | "W" -> w | _ -> 0) in
            List.iter
              (fun (expression, local) ->
                require "solved resource recurrence" (eval expression = reference local depth))
              [ (solved.syndrome, w); (solved.physical, 3 * w); (solved.logical, 1); (solved.records, w + 2) ]
          done)
        [ 0; 1; 3 ])
    [ 1; 2 ];
  (* Use the parsed bug fixture with stationary calls and the rank moved to the
     second formal. This exercises the real lowering caller of the new API. *)
  let rec stationary = function
    | Call ("walk", _, placement) -> Call ("walk", [ Var "W"; down ], placement)
    | App (a, b) -> App (stationary a, stationary b)
    | Ite (p, a, b) -> Ite (p, stationary a, stationary b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, stationary b)
    | other -> other
  in
  let original = List.hd source.gadgets in
  let fixed =
    {
      source with
      gadgets = [ { original with gparams = [ "W"; "d" ]; gbody = stationary original.gbody } ];
      prog_body = Some (Call ("walk", [ Var "W"; Var "n" ], MapId));
    }
  in
  let result = Rules1.compile (Code.of_name "surface" 1) fixed in
  require "actual second-rank program compiles" (result.refusals = []);
  (match result.recursion_contracts with
  | [ report ] ->
      require "report is from actual second-rank lowering"
        (report.name = "walk" && report.formals = [ "W"; "d" ] && report.rank = "d");
      require "actual report retains two source edges" (List.length report.actuals = 2);
      require "actual report has the probed physical cost"
        (idx_eval (function "W" -> 1 | _ -> 0) report.local.physical = 3)
  | _ -> failwith "missing or duplicated production recurrence report");
  require "actual recursion remains two calls" (List.length (calls (List.hd result.file.gadgets).gbody) = 2);
  let totals = (List.hd result.file.gadgets).gtotals in
  (* At zero depth the admitted self calls cannot execute, so they reserve zero. *)
  let at_zero = idx_eval (function "d" -> 0 | "W" -> 1 | _ -> 0) totals.t_anc in
  require "inactive recursive calls reserve zero at the base case" (at_zero = 3);
  (* A failed probe waits for a forward-declared callee; it cannot install a
     recursive entry without its report. The next pass may then succeed. *)
  let later = { gname = "later"; gparams = []; gbody = FrameP [] } in
  let walk =
    { (List.hd fixed.gadgets) with gbody = App (Call ("later", [], MapId), (List.hd fixed.gadgets).gbody) }
  in
  let ctx = Lowering_context.ctx_of_code (Code.of_name "surface" 1) in
  let first = Gadget_lowering.lower_pass ctx [ "walk"; "later" ] [ walk; later ] [] in
  require "failed probe did not install an unsolved recursive gadget"
    (Gadget_table.lenv_find first "walk" = None);
  require "forward callee was lowered" (Gadget_table.lenv_find first "later" <> None);
  let second = Gadget_lowering.lower_pass ctx [ "walk"; "later" ] [ walk; later ] first in
  (match Gadget_table.lenv_find second "walk" with
  | Some lowered -> require "retried recursion has a solved report" (lowered.lrecursion <> None)
  | None -> failwith "recursive lowering did not recover after a transient probe failure");
  List.iter
    (fun (lo, hi, children) ->
      let input =
        Qppm_parse.parse_file
          (Printf.sprintf
             "params n\n\
              code surface d=1\n\
              gadget walk(d):\n\
             \  measure Z data[0] -> c[0]\n\
             \  if d != 0:\n\
             \    for %s <= j < %s:\n\
             \      walk(d-1)\n\
              program[q: 1, c: 1]:\n\
             \  walk(n)\n"
             lo hi)
      in
      let result = Rules1.compile (Code.of_name "surface" 1) input in
      require "constant-span recursion has no lowering loss"
        (result.refusals = [] && result.unresolved = [] && Qec_ast.drops_lost result.drops = 0);
      match result.recursion_contracts with
      | [ report ] -> require "symbolic endpoints use their constant span" (report.children = children)
      | _ -> failwith "missing constant-span recursion report")
    [ ("d", "d+2", 2); ("d+2", "d+4", 2); ("d+4", "d+2", 1) ];
  print_endline
    "recursive contract: overlap/refusal controls, 168 recurrence checks, actual second-rank lowering and \
     three symbolic-endpoint spans passed"
