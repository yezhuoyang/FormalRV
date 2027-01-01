open Formalrv_compile
open Qec_ast

let require label condition = if not condition then failwith label

let read_qec path =
  Artifact_io.read_file path |> String.split_on_char '\n'
  |> List.filter (fun line -> not (String.starts_with ~prefix:"resource {" line))
  |> String.concat "\n" |> Qec_text_input.parse

(* Execute only the actual emitted allocation/control syntax needed by this fixture.
   Call actuals are evaluated simultaneously; physical frames add at each call. *)
let allocations (file : qec_file) depth =
  let rec run fuel env base = function
    | Skip -> []
    | Stmt (Alloc (APhys, band)) -> [ (base + Gexpr.idx_eval env band.lo, base + Gexpr.idx_eval env band.hi) ]
    | Stmt _ -> []
    | Seq (a, b) -> run fuel env base a @ run fuel env base b
    | ForRange (name, lo, hi, body) ->
        let lo = Gexpr.idx_eval env lo and hi = Gexpr.idx_eval env hi in
        List.init
          (max 0 (hi - lo))
          (fun offset -> run fuel (fun v -> if v = name then lo + offset else env v) base body)
        |> List.concat
    | Call (name, args) ->
        require "recursive allocation expansion terminates" (fuel > 0);
        let g = List.find (fun g -> g.gname = name) file.gadgets in
        let bindings =
          List.combine g.gformals args
          |> List.filter_map (function
               | FIdx name, actual -> Some (name, Gexpr.idx_eval env actual)
               | FFam _, _ -> None)
        in
        let entered name = Option.value (List.assoc_opt name bindings) ~default:(env name) in
        run (fuel - 1) entered (base + entered "rv_ancillabase") g.gbody
    | Guard _ -> failwith "unexpected runtime guard in allocation fixture"
  in
  let root = List.hd file.gadgets in
  run (depth + 2) (function "d" -> depth | _ -> 0) 0 root.gbody

let disjoint bands =
  let rec check = function (_, hi) :: ((lo, _) :: _ as rest) -> hi <= lo && check rest | _ -> true in
  check (List.sort compare bands)

let () =
  let old = read_qec Sys.argv.(2) in
  let before = allocations old 1 in
  require "old output has the parent/leaf collision" (not (disjoint before));
  require "old parent and first leaf both allocate qubit six"
    (List.length (List.filter (fun (lo, _) -> lo = 6) before) = 2);
  let source = Artifact_io.read_file Sys.argv.(1) |> Qppm_parse.parse_file in
  let fixed = Rules1.compile (Code.of_name "surface" 1) source in
  require "fixed trailing-cost recursion compiles" (fixed.refusals = []);
  for depth = 0 to 6 do
    let bands = allocations fixed.file depth in
    let size = 3 * ((1 lsl (depth + 1)) - 1) in
    require "all active allocations are disjoint" (disjoint bands);
    require "all active allocations fit the recursive frame"
      (List.for_all (fun (lo, hi) -> 0 <= lo && lo < hi && hi <= size) bands);
    require "all source measurements survive" (List.length bands = 2 * ((1 lsl (depth + 1)) - 1));
    require "actual recursive header equals the required size for this fixture"
      (Gexpr.idx_eval (function "d" -> depth | _ -> 0) (List.hd fixed.file.gadgets).gtotals.t_anc = size)
  done;
  (* Make every resource namespace nonempty: distance-three syndrome storage and
     a trailing magic preparation in addition to the measurement. *)
  let enriched =
    {
      source with
      Qppm_ast.code_decl = Some ("surface", 3);
      Qppm_ast.gadgets =
        List.map
          (fun (g : Qppm_ast.gadget) ->
            { g with gbody = Qppm_ast.App (g.gbody, Qppm_ast.PrepMagic (Qppm_ast.TState, Gexpr.Lit 0)) })
          source.gadgets;
    }
  in
  let four = Rules1.compile (Code.of_name "surface" 3) enriched in
  require "four-resource trailing recursion compiles" (four.refusals = []);
  let rec calls = function
    | Call (_, args) -> [ args ]
    | Seq (a, b) -> calls a @ calls b
    | ForRange (_, _, _, body) -> calls body
    | _ -> []
  in
  let second = List.nth (calls (List.hd four.file.gadgets).gbody) 1 in
  let local = (List.hd four.recursion_contracts).local in
  List.iter2
    (fun position cost ->
      let eval d = Gexpr.idx_eval (function "d" -> d | _ -> 0) in
      require "nonzero local resource in each namespace" (eval 0 cost > 0);
      require "zero-rank self reservation vanishes in each namespace" (eval 0 (List.nth second position) = 0);
      require "positive-rank self reservation retains the leaf width"
        (eval 1 (List.nth second position) = eval 0 cost))
    [ 2; 3; 4; 5 ]
    [ local.physical; local.logical; local.syndrome; local.records ];
  print_endline "recursive layout: archived collision; depths 0..6; all four reservation guards passed"
