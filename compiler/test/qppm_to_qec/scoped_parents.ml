open Formalrv_compile
open Gexpr
open Qec_ast
open Qec_shift

let factor ?(family = "LogicalAncilla") depth patch : lfactor =
  { lfam = family; patch; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = depth; lsel = None }

let count ?(scoped = false) env factors =
  let _, expression = distinct_block_slots ~separate_logical_scopes:scoped factors in
  idx_eval env expression

let check_count name expected actual =
  if expected <> actual then failwith (Printf.sprintf "%s: expected %d, got %d" name expected actual)

let source loop =
  Printf.sprintf
    "params n\n\
     code steane\n\
     program[q: 0, c: 1]:\n\
    \  prepare |T> -> ancilla[0]\n\
    \  %s:\n\
    \    prepare |Y+> -> ancilla[1]\n\
    \    measure Z ancilla[0] Z ancilla[1] -> c[0]\n"
    loop

let rec extracts env = function
  | Skip -> []
  | Seq (a, b) -> extracts env a @ extracts env b
  | ForRange (binder, lo, hi, body) ->
      let lower = idx_eval env lo and upper = idx_eval env hi in
      List.init
        (max 0 (upper - lower))
        (fun i -> extracts (fun name -> if name = binder then lower + i else env name) body)
      |> List.flatten
  | Guard (_, body) -> extracts env body
  | Stmt (Extract (_, Some site)) -> [ (env, site) ]
  | Stmt _ | Call _ -> []

let check_loop loop =
  let code = Code.of_name "steane" 3 in
  let result = Rules1.compile code (Qppm_parse.parse_file (source loop)) in
  let env _ = 0 in
  match extracts env result.file.body with
  | [ (env, site) ] ->
      let parents = Option.get site.eparents in
      let keys = List.map (fun f -> (f.lfam, idx_eval env f.patch)) parents |> List.sort_uniq compare in
      check_count "relocated parents" 2 (List.length keys);
      let expected = List.length keys * Code.syndrome_width code in
      check_count "parent syndrome bits" expected (idx_eval env site.edst.hi - idx_eval env site.edst.lo);
      let workspace = Option.get site.eanc in
      check_count "parent extraction workspace" expected
        (idx_eval env workspace.hi - idx_eval env workspace.lo)
  | _ -> failwith "expected exactly one executed extraction"

let check_empty loop =
  let code = Code.of_name "steane" 3 in
  let result = Rules1.compile code (Qppm_parse.parse_file (source loop)) in
  let env _ = 0 in
  check_count "empty loop executions" 0 (List.length (extracts env result.file.body));
  let logical =
    List.find_map
      (function FFam (_, width, "LogicalAncilla") -> Some width | _ -> None)
      result.file.prog_formals
  in
  check_count "empty loop keeps only the imported logical block" 1 (idx_eval env (Option.get logical));
  check_count "empty loop physical workspace" 0 (idx_eval env result.file.ftotals.t_anc);
  check_count "empty loop syndrome storage" 0 (idx_eval env result.file.ftotals.t_bits)

(* Exercise the production transform, not a second implementation of its factor rule. *)
let move base above parents =
  match shift_lanc base above (Stmt (Frame parents)) with
  | Stmt (Frame shifted) -> shifted
  | _ -> failwith "logical relocation changed the instruction constructor"

let check_relocation () =
  let pool =
    [
      factor 0 (Lit 0);
      factor 1 (Lit 2);
      factor 2 (Lit 0);
      factor 3 (Lit 2);
      factor 3 (Lit 3);
      factor ~family:"LogicData" 0 (Lit 0);
      factor ~family:"LogicData" 7 (Lit 0);
      factor ~family:"LogicData" 0 (Lit 2);
    ]
  in
  let checked = ref 0 in
  let check parents =
    List.iter
      (fun trip ->
        let env name = if name = "i" then trip else 0 in
        let shifted = move (Add (Lit 4, Mul (Var "i", Lit 5))) 1 parents in
        check_count "scoped count equals production relocated count" (count ~scoped:true env parents)
          (count env shifted);
        List.iter2
          (fun original relocated ->
            if
              original.lfam <> relocated.lfam
              || original.logical <> relocated.logical
              || original.lkind <> relocated.lkind
              || original.bound_depth <> relocated.bound_depth
            then failwith "logical relocation changed factor metadata")
          parents shifted;
        incr checked)
      [ 0; 1; 4; 17 ]
  in
  check [];
  List.iter
    (fun a ->
      check [ a ];
      List.iter
        (fun b ->
          check [ a; b ];
          List.iter (fun c -> check [ a; b; c ]) pool)
        pool)
    pool;
  !checked

let check_nested () =
  let source =
    "params n\n\
     code steane\n\
     program[q: 0, c: 1]:\n\
    \  prepare |T> -> ancilla[0]\n\
    \  for 0 <= i < 1:\n\
    \    prepare |Y+> -> ancilla[1]\n\
    \    for 0 <= j < 1:\n\
    \      prepare |T> -> ancilla[2]\n\
    \      measure Z ancilla[0] Z ancilla[1] Z ancilla[2] -> c[0]\n"
  in
  let code = Code.of_name "steane" 3 in
  let result = Rules1.compile code (Qppm_parse.parse_file source) in
  match extracts (fun _ -> 0) result.file.body with
  | [ (env, site) ] ->
      let parents = Option.get site.eparents in
      check_count "nested three-scope parents" 3 (count env parents);
      let expected = 3 * Code.syndrome_width code in
      check_count "nested syndrome width" expected (idx_eval env site.edst.hi - idx_eval env site.edst.lo);
      let workspace = Option.get site.eanc in
      check_count "nested workspace width" expected (idx_eval env workspace.hi - idx_eval env workspace.lo)
  | _ -> failwith "expected one nested extraction"

let rec logical_reservations env depth = function
  | Skip -> []
  | Seq (a, b) -> logical_reservations env depth a @ logical_reservations env depth b
  | ForRange (binder, lo, hi, body) ->
      let lower = idx_eval env lo and upper = idx_eval env hi in
      List.init
        (max 0 (upper - lower))
        (fun i ->
          logical_reservations (fun name -> if name = binder then lower + i else env name) (depth + 1) body)
      |> List.flatten
  | Guard (_, body) -> logical_reservations env depth body
  | Stmt (Alloc (ALogical, band)) -> [ (depth, idx_eval env band.lo, idx_eval env band.hi) ]
  | Stmt _ | Call _ -> []

let check_interleaved () =
  let source =
    "params n\n\
     code steane\n\
     program[q: 0, c: 1]:\n\
    \  for 0 <= i < 1:\n\
    \    prepare |T> -> ancilla[0]\n\
    \    for 0 <= j < 1:\n\
    \      prepare |Y+> -> ancilla[1]\n\
    \    prepare |T> -> ancilla[2]\n\
    \    measure Z ancilla[0] Z ancilla[2] -> c[0]\n"
  in
  let code = Code.of_name "steane" 3 in
  let result = Rules1.compile code (Qppm_parse.parse_file source) in
  let env _ = 0 in
  if logical_reservations env 0 result.file.body <> [ (1, 0, 1); (2, 1, 2); (1, 2, 3) ] then
    failwith "interleaved logical reservations lost their individual scope or band";
  match extracts env result.file.body with
  | [ (env, site) ] ->
      let parents = Option.get site.eparents in
      let addresses = List.map (fun f -> idx_eval env f.patch) parents in
      if addresses <> [ 0; 2 ] then failwith "interleaved measurement selected the wrong parents";
      check_count "interleaved extraction width"
        (2 * Code.syndrome_width code)
        (idx_eval env site.edst.hi - idx_eval env site.edst.lo)
  | _ -> failwith "expected one interleaved extraction"

let check_repeated_imports () =
  let code = Code.of_name "steane" 3 in
  let text = source "for 0 <= i < n" in
  List.iter
    (fun lower ->
      let result = lower code (Qppm_parse.parse_file text) in
      if result.Rules1.refusals <> [] then failwith "untouched imported port was refused";
      List.iter
        (fun n ->
          let env name = if name = "n" then n else 0 in
          let sites = extracts env result.file.body in
          check_count "repeated extraction count" n (List.length sites);
          let expected_bands = (0, 0, 1) :: List.init n (fun i -> (1, 1 + i, 2 + i)) in
          if logical_reservations env 0 result.file.body <> expected_bands then
            failwith "repeated loop lost the imported allocation or per-trip scope";
          let logical =
            List.find_map
              (function FFam (_, width, "LogicalAncilla") -> Some width | _ -> None)
              result.file.prog_formals
          in
          check_count "repeated logical pool" (n + 1) (idx_eval env (Option.get logical));
          let expected = 2 * Code.syndrome_width code in
          let merge_width = 1 + (2 * Code.rounds code) in
          let physical_stride = merge_width + expected in
          List.iteri
            (fun i (site_env, site) ->
              let parents = Option.get site.eparents in
              if
                List.map (fun f -> (f.lfam, idx_eval site_env f.patch, f.bound_depth)) parents
                <> [ ("LogicalAncilla", 0, 0); ("LogicalAncilla", 1 + i, 1) ]
              then failwith "repeated loop moved an inherited parent or lost its original depth";
              check_count "repeated parent syndrome width" expected
                (idx_eval site_env site.edst.hi - idx_eval site_env site.edst.lo);
              check_count "repeated parent syndrome placement" (i * expected) (idx_eval site_env site.edst.lo);
              let workspace = Option.get site.eanc in
              check_count "repeated parent workspace width" expected
                (idx_eval site_env workspace.hi - idx_eval site_env workspace.lo);
              check_count "repeated parent workspace placement"
                ((i * physical_stride) + merge_width)
                (idx_eval site_env workspace.lo);
              List.iteri
                (fun j (other_env, other) ->
                  if i <> j then begin
                    let other_workspace = Option.get other.eanc in
                    if
                      not
                        (idx_eval site_env site.edst.hi <= idx_eval other_env other.edst.lo
                        || idx_eval other_env other.edst.hi <= idx_eval site_env site.edst.lo)
                    then failwith "repeated syndrome allocations overlap";
                    if
                      not
                        (idx_eval site_env workspace.hi <= idx_eval other_env other_workspace.lo
                        || idx_eval other_env other_workspace.hi <= idx_eval site_env workspace.lo)
                    then failwith "repeated extraction workspaces overlap"
                  end)
                sites)
            sites;
          check_count "repeated physical workspace total" (n * physical_stride)
            (idx_eval env result.file.ftotals.t_anc);
          let storage = idx_eval env result.file.ftotals.t_bits in
          if storage < n * expected then
            failwith "repeated syndrome storage does not cover all extraction sites";
          if n = 0 then check_count "empty repeated loop storage" 0 storage)
        [ 0; 1; 2; 4 ];
      (* The read precedes this overwrite: later trips need the preceding trip's
       binding, so only the untouched-port case above is admitted. *)
      let overwritten = text ^ "    prepare |T> -> ancilla[0]\n" in
      match lower code (Qppm_parse.parse_file overwritten) with
      | _ -> failwith "expected repeated may-overwrite imported-port refusal"
      | exception Lowering_context.Refuse1 message ->
          if
            not
              (String.ends_with ~suffix:"loop-carried overwrite requires previous-iteration state selection"
                 message)
          then failwith ("unexpected repeated imported-port refusal: " ^ message))
    [ (fun code source -> Rules1.compile code source); (fun code source -> Lower_passes.compile code source) ]

let check_siblings n =
  let source =
    "params n\n\
     code steane\n\
     program[q: 1, c: 1]:\n\
    \  prepare |T> -> ancilla[0]\n\
    \  for 0 <= i < n:\n\
    \    if i = 0:\n\
    \      prepare |T> -> ancilla[1]\n\
    \    else:\n\
    \      prepare |Y+> -> ancilla[1]\n\
    \  for 0 <= j < n:\n\
    \    prepare |T> -> ancilla[2]\n\
    \    measure Z q[0] Z ancilla[2] -> c[0]\n\
    \  prepare |Y+> -> ancilla[3]\n\
    \  measure Z ancilla[0] Z ancilla[3] -> c[0]\n"
  in
  let code = Code.of_name "steane" 3 in
  let result = Rules1.compile code (Qppm_parse.parse_file source) in
  let env name = if name = "n" then n else 0 in
  let sites = extracts env result.file.body in
  check_count "sibling extraction count" (n + 1) (List.length sites);
  List.iteri
    (fun j (site_env, site) ->
      let expected = if j < n then 1 + (2 * n) + j else 1 + (3 * n) in
      let parents = Option.get site.eparents in
      if List.map (fun f -> idx_eval site_env f.patch) parents <> [ 0; expected ] then
        failwith "sibling loop reused a reserved address or lost the caller parent";
      check_count "sibling extraction width"
        (2 * Code.syndrome_width code)
        (idx_eval site_env site.edst.hi - idx_eval site_env site.edst.lo))
    sites;
  let bands = logical_reservations env 0 result.file.body in
  List.iteri
    (fun i (_, lo, hi) ->
      List.iteri
        (fun j (_, other_lo, other_hi) ->
          if i <> j && not (hi <= other_lo || other_hi <= lo) then
            failwith "sibling logical allocation bands overlap")
        bands)
    bands

(* Under a layout the merge's band comes from Local_plan.measurement_protocol_for_families, which
   counts blocks before relocation like the single-code protocol: a loop trip's fresh block at
   local index 0 is not the enclosing block 0 (Beverland2022's PSSPC rotation). *)
let check_families () =
  let code = Code.of_name "steane" 3 in
  let width target =
    idx_eval
      (fun _ -> 0)
      (Local_plan.measurement_protocol_for_families ~code_of:(fun _ -> code) ~commuting:true target)
        .parent_width
  in
  let block = Code.syndrome_width code in
  check_count "layout: blocks of two scopes at local index 0" (2 * block)
    (width [ factor 0 (Lit 0); factor 2 (Lit 0) ]);
  check_count "layout: one block named twice in one scope" block
    (width [ factor 1 (Lit 0); factor 1 (Lit 0) ]);
  check_count "layout: two blocks of one scope" (2 * block) (width [ factor 1 (Lit 0); factor 1 (Lit 1) ]);
  check_count "layout: data depth is irrelevant" block
    (width [ factor ~family:"LogicData" 0 (Lit 0); factor ~family:"LogicData" 1 (Lit 0) ])

let () =
  let env _ = 0 in
  let distinct_scopes = [ factor 0 (Lit 0); factor 1 (Lit 0) ] in
  check_count "fresh scope" 2 (count ~scoped:true env distinct_scopes);
  check_count "an addressed alias ignores scope metadata" 1 (count env distinct_scopes);
  check_count "same-scope alias" 1 (count ~scoped:true env [ factor 1 (Lit 0); factor 1 (Lit 0) ]);
  check_count "data depth is irrelevant" 1
    (count ~scoped:true env [ factor ~family:"LogicData" 0 (Lit 0); factor ~family:"LogicData" 1 (Lit 0) ]);
  let symbolic = [ factor 1 (Var "i"); factor 1 (Var "j") ] in
  check_count "symbolic same-scope alias" 1 (count ~scoped:true env symbolic);
  check_count "symbolic same-scope separation" 2
    (count ~scoped:true (fun name -> if name = "j" then 1 else 0) symbolic);
  List.iter check_loop
    [
      "for 0 <= i < 1";
      "for 0 <= i < 1 headfirst";
      "for 1 > i >= 0";
      "for 3 <= i < 4";
      "for 3 <= i < 4 headfirst";
    ];
  List.iter check_empty [ "for 3 <= i < 3"; "for 3 <= i < 3 headfirst"; "for 0 > i >= 0" ];
  let unresolved = [ factor 0 (Lit 0); factor 1 (Lit 0); factor 2 (Lit 0) ] in
  let middle = move (Lit 1) 1 unresolved in
  check_count "intermediate scoped parents" 3 (count ~scoped:true env middle);
  check_count "intermediate addresses still alias" 2 (count env middle);
  check_count "two-stage final parents" 3 (count env (move (Lit 1) 0 middle));
  check_nested ();
  check_interleaved ();
  List.iter check_siblings [ 0; 1; 2; 5 ];
  check_repeated_imports ();
  check_families ();
  let cases = check_relocation () in
  Printf.printf
    "scoped parents: three loop forms, nonzero/empty ranges, nested/interleaved/sibling scopes, repeated \
     imported-port placements and overwrite refusals in both allocators, layout merge widths, and %d \
     relocation cases checked\n"
    cases
