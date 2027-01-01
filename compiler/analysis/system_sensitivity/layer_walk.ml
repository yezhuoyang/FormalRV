(* Contract interpretation of complete, parsed PPM/QEC artifacts. This is an
   analysis model, not a resource-admission or semantic-correctness checker.
   Calls retain their bodies; only cost-independent arguments are projected out
   of memo keys. Ordinary loops compose serially; declared __par loops compose
   by maximum span and summed work under an unlimited parallel-service model. *)

open Formalrv_compile
open Walk_costs
open Contract_nodes

(* A placement that is not value + slope * trip over the trips of the loop
   being relocated: the loop is then walked as any other. *)
exception Unmovable

(* [no_relocate]: loops (gadget, binder) that are never relocated. *)
let rec run ?(free_table_indices = false) ?trip_limit ?unknown_tables ?capture_plan ?share_calls ?no_relocate
    ~point ~arrays ~profile decls root =
  if not free_table_indices then
    run_keyed ?trip_limit ?unknown_tables ?capture_plan ?share_calls ?no_relocate ~point ~arrays ~profile
      decls root
  else begin
    free_tables := Option.value ~default:[] unknown_tables;
    Fun.protect
      ~finally:(fun () -> free_tables := [])
      (fun () ->
        run_keyed ?trip_limit ?unknown_tables ?capture_plan ?share_calls ?no_relocate ~point ~arrays ~profile
          decls root)
  end

and run_keyed ?(trip_limit = 5000000) ?(unknown_tables = []) ?(capture_plan = false) ?(share_calls = false)
    ?(no_relocate = []) ~point ~arrays ~profile decls root =
  let shared_plans = ref 0 in
  if Hashtbl.length decls > 0 then trace_phase "preparing cost dependencies";
  List.iter (fun (tag, p) -> if Q.sign p < 0 then refuse ("negative price: " ^ tag)) profile.prices;
  Hashtbl.iter
    (fun _ d ->
      d.body <- forget_predicates ~capture_plan unknown_tables d.body;
      d.needed <- Names.empty)
    decls;
  let root = forget_predicates ~capture_plan unknown_tables root in
  let root = prune_zero decls root in
  prepare decls;
  let placing = prepare_placements decls in
  (* Opt-in dependency inspection stops before interpreting or publishing a
     stage. It is diagnostic only: cache keys and numerical contracts below
     are unchanged. Prefixes also match specialized declarations. *)
  let dependency_filters =
    match Sys.getenv_opt "FORMALRV_LAYER_DEPS" with
    | None -> []
    | Some s -> String.split_on_char ',' s |> List.map String.trim |> List.filter (( <> ) "")
  in
  let dependency_matches n = List.exists (fun prefix -> String.starts_with ~prefix n) dependency_filters in
  let inspected =
    Hashtbl.fold (fun n d acc -> if dependency_matches n then (n, d) :: acc else acc) decls []
    |> List.sort (fun (a, _) (b, _) -> String.compare a b)
  in
  List.iter
    (fun (n, d) ->
      Printf.eprintf "Layer dependencies [%s] %s formals=[%s] needed=[%s]\n%!" profile.name n
        (String.concat "," d.formals)
        (String.concat "," (Names.elements d.needed)))
    inspected;
  if inspected <> [] && Sys.getenv_opt "FORMALRV_LAYER_DEPS_ONLY" = Some "1" then begin
    Printf.eprintf "Layer dependency inspection complete; no stage evaluated or written.\n%!";
    Stdlib.exit 0
  end;
  let inspected_misses = Hashtbl.create 16 in
  if Hashtbl.length decls > 0 then trace_phase "interpreting contract graph";
  ignore (dependencies decls root);
  let deps_cache = Node_cache.create 1024 in
  let node_dependencies body =
    match Node_cache.find_opt deps_cache body with
    | Some vars -> vars
    | None ->
        let vars = dependencies decls body in
        Node_cache.add deps_cache body vars;
        vars
  in
  let placing_cache = Node_cache.create 1024 in
  let node_placements body =
    match Node_cache.find_opt placing_cache body with
    | Some vars -> vars
    | None ->
        let vars = placements decls placing body in
        Node_cache.add placing_cache body vars;
        vars
  in
  (* The relocated loops being walked, innermost first (number, trips, the
     trip being walked counted from the first), and for each name of the frame
     being walked the loops it moves with and its slope a trip of each. *)
  let around = ref [] and slopes = ref [] in
  let loop_of loop = List.find (fun (l, _, _) -> l = loop) !around in
  let relocated = ref [] and repeated = ref [] and loops = ref 0 in
  (* The loops relocated since the list was [mark]: [relocated] gets a loop at
     each of its runs, a walk of it or a call found again that holds it. *)
  let since mark =
    let rec go l = if l == mark then [] else match l with entry :: rest -> entry :: go rest | [] -> [] in
    go !relocated
  in
  (* c x + d y over the loops, entries that cancel dropped *)
  let rec mix c x d y =
    let cons (i, k) rest = if k = 0 then rest else (i, k) :: rest in
    match (x, y) with
    | [], l -> List.fold_right (fun (i, k) acc -> cons (i, d * k) acc) l []
    | l, [] -> List.fold_right (fun (i, k) acc -> cons (i, c * k) acc) l []
    | (i, k) :: xs, (j, l) :: ys ->
        if i < j then cons (i, c * k) (mix c xs d y)
        else if j < i then cons (j, d * l) (mix c x d ys)
        else cons (i, (c * k) + (d * l)) (mix c xs d ys)
  in
  let stats =
    {
      calls_computed = 0;
      cache_hits = 0;
      loops_collapsed = 0;
      trips_visited = 0;
      parallel_loops = 0;
      unknown_branches = 0;
      charges_computed = 0;
      charge_cache_hits = 0;
    }
  in
  let notes =
    ref
      (Names.of_list
         [
           "Runtime guards reserve every guarded body, including mutually exclusive guards: an all-taken \
            upper envelope, not an observed path.";
           "Ordinary sequence/loop composition is serial; __par loops use maximum span and summed work under \
            unlimited parallel services.";
           "Cost interpretation does not validate requires, quantum semantics, placement, fault tolerance, \
            or finite machine admission.";
           "Work quantities are separate from span and need not sum to span in parallel regions or \
            unresolved branches.";
         ])
  in
  let note s = notes := Names.add s !notes in
  if unknown_tables <> [] then
    note
      "Unavailable-table predicates use branch envelopes; encoded zero-or-one mask loops use the shared \
       interval evaluator's unconditional upper bound, not an invented table value.";
  let global = List.map (fun (k, v) -> (k, Some v)) point in
  let table_maxima = Hashtbl.create 64 and table_presence = Expr_cache.create 256 in
  let rec has_tablemax e =
    match Expr_cache.find_opt table_presence e with
    | Some b -> b
    | None ->
        let b =
          match e with
          | Gexpr.TableMax _ -> true
          | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
              has_tablemax a || has_tablemax b
          | Arr (_, a) -> has_tablemax a
          | IfLt (a, b, c, d) -> List.exists has_tablemax [ a; b; c; d ]
          | RecBand (a, b, c) -> List.exists has_tablemax [ a; b; c ]
          | Sum (_, a, b) -> has_tablemax a || has_tablemax b
          | Lit _ | Var _ -> false
        in
        Expr_cache.add table_presence e b;
        b
  in
  let eval env e =
    let lookup key =
      match List.assoc_opt key env with
      | Some (Some n) when n >= 0 -> n
      | Some _ -> raise (Unavailable key)
      | None -> (
          match String.index_opt key '[' with
          | Some i when String.length key > i + 2 && key.[String.length key - 1] = ']' -> (
              let name = String.sub key 0 i in
              let index = String.sub key (i + 1) (String.length key - i - 2) |> int_of_string in
              match arrays name index with Some n when n >= 0 -> n | _ -> raise (Unavailable key))
          | _ -> raise (Unavailable key))
    in
    (* Only table-prefix results are substituted. Prefix evaluation and every
       surrounding arithmetic operation still use the shared index evaluator. *)
    let rec materialize e =
      if not (has_tablemax e) then e
      else
        match e with
        | Gexpr.TableMax (name, bound) ->
            let upper = Gexpr.idx_eval lookup (index_image (materialize bound)) in
            let value =
              match Hashtbl.find_opt table_maxima (name, upper) with
              | Some value -> value
              | None ->
                  let value = Gexpr.idx_eval lookup (Gexpr.TableMax (name, Lit upper)) in
                  Hashtbl.add table_maxima (name, upper) value;
                  value
            in
            Lit value
        | Add (a, b) -> Add (materialize a, materialize b)
        | Sub (a, b) -> Sub (materialize a, materialize b)
        | Mul (a, b) -> Mul (materialize a, materialize b)
        | Pow (a, b) -> Pow (materialize a, materialize b)
        | Div (a, b) -> Div (materialize a, materialize b)
        | Mod (a, b) -> Mod (materialize a, materialize b)
        | Arr (n, a) -> Arr (n, materialize a)
        | IfLt (a, b, c, d) -> IfLt (materialize a, materialize b, materialize c, materialize d)
        | Lit _ | Var _ | RecBand _ | Sum _ -> e
    in
    try
      let e = materialize e in
      if conditional_count e then
        let box =
          List.map (fun (k, v) -> (k, match v with Some n -> Sysc_box.point n | None -> Sysc_box.top)) env
        in
        match Sysc_box.eval box e with
        | lo, Some hi when lo = hi -> lo
        | _ -> raise (Unavailable "non-exact conditional count")
      else Gexpr.idx_eval lookup (index_image e)
    with
    | Gexpr.Refused s -> raise (Unavailable s)
    | Failure s -> raise (Unavailable s)
  in
  let known env e = try Some (eval env e) with Unavailable _ -> None in
  let required env what e =
    match known env e with
    | Some x when x >= 0 -> x
    | _ -> refuse ("unavailable, negative or overflowing " ^ what ^ ": " ^ Gexpr.pp e)
  in
  let loop_upper ?uncertain env lower binder e =
    match known env e with
    | Some n when n >= 0 -> n
    | _ when lower = 0 -> (
        match Sysc_box.upper [] e with
        | Some upper when upper <= 1 ->
            note
              "Unavailable zero-or-one loop guards reserve their shared interval upper bound, including bits \
               of unavailable large constants; known guards retain their actual value.";
            (match uncertain with None -> () | Some flag -> flag := true);
            upper
        | _ -> required env ("loop upper bound " ^ binder) e)
    | _ -> required env ("loop upper bound " ^ binder) e
  in
  let uncertain_loop_plan uncertain value =
    match uncertain with
    | Some flag when !flag ->
        stats.unknown_branches <- stats.unknown_branches + 1;
        note "Captured zero-or-one loop reservations retain an unresolved execution envelope.";
        branch_bound zero value
    | _ -> value
  in
  let pred env = function
    | Gexpr.PIsZero e -> Option.map (( = ) 0) (known env e)
    | Gexpr.PNonzero e -> Option.map (( <> ) 0) (known env e)
    | Gexpr.PTestBit (e, k) -> (
        match (known env e, known env k) with
        | Some _, Some k when k >= Sys.int_size - 1 -> Some false
        | Some x, Some k -> Some ((x lsr k) land 1 = 1)
        | _ -> None)
  in
  (* The slopes of [e] over the trips of the relocated loops around: [e] is
     exactly its value at their first trips plus, for each loop, the slope
     times the number of that loop's trips after its first, at every trip of
     every loop; None when that is not shown. Sums and products by a value
     that does not move are exact; a truncated difference is exact when it
     keeps one sign over all the trips (its least and greatest values, at the
     corners of the trips, are both not negative or both not positive: it is
     then the plain difference, or zero, throughout); anything else is exact
     only when nothing in it moves. *)
  let rec slope env e : (int * int) list option =
    if !slopes = [] then Some []
    else
      let still es = if List.for_all (fun e -> slope env e = Some []) es then Some [] else None in
      match e with
      | Gexpr.Lit _ -> Some []
      | Var x -> Some (Option.value ~default:[] (List.assoc_opt x !slopes))
      | Add (a, b) -> (
          match (slope env a, slope env b) with Some x, Some y -> Some (mix 1 x 1 y) | _ -> None)
      | Sub (a, b) -> (
          match (slope env a, slope env b) with
          | Some [], Some [] -> Some []
          | Some x, Some y -> (
              match (known env a, known env b) with
              | Some va, Some vb ->
                  let d = mix 1 x (-1) y in
                  let first =
                    List.fold_left
                      (fun acc (loop, s) ->
                        let _, _, k = loop_of loop in
                        acc - (s * !k))
                      (va - vb) d
                  in
                  let reach pick =
                    List.fold_left
                      (fun acc (loop, s) ->
                        let _, n, _ = loop_of loop in
                        acc + pick 0 (s * (n - 1)))
                      first d
                  in
                  if reach min >= 0 then Some d else if reach max <= 0 then Some [] else None
              | _ -> None)
          | _ -> None)
      | Mul (a, b) -> (
          match (slope env a, slope env b) with
          | Some [], Some [] -> Some []
          | Some [], Some y -> Option.map (fun va -> mix va y 0 []) (known env a)
          | Some x, Some [] -> Option.map (fun vb -> mix vb x 0 []) (known env b)
          | _ -> None)
      | Pow (a, b) | Div (a, b) | Mod (a, b) | Sum (_, a, b) -> still [ a; b ]
      | Arr (_, a) | TableMax (_, a) -> still [ a ]
      | IfLt (a, b, c, d) -> still [ a; b; c; d ]
      | RecBand (a, b, c) -> still [ a; b; c ]
  in
  let moved_slope env e = match slope env e with Some s -> s | None -> raise Unmovable in
  (* a value at the trips being walked, taken back to the first trips *)
  let at_first s x =
    List.fold_left
      (fun x (loop, sl) ->
        let _, _, k = loop_of loop in
        x - (sl * !k))
      x s
  in
  let cache = Call_cache.create 1024 and active = Call_cache.create 64 in
  (* for each computed call: the loops relocated inside it, as [relocated] holds them *)
  let call_loops = Call_cache.create 1024 in
  let trips_now () = List.map (fun (_, _, k) -> !k) !around in
  (* The number of a relocated loop. The loop met again at another trip of the
     relocated loops around it is the same loop, on cells that move with
     those loops, as it is when the loop around is walked once: one number
     for one body, the same loops around, the same trips, and the same value
     at the first trips and the same slopes of the binder's first value and
     of every name that places a cell of the body (the cells of the body are
     a function of these). *)
  let loop_numbers = Node_cache.create 64 in
  (* A loop that runs again at the same trips of the loops around it runs on
     the same cells: [ran] is told each run (a walk of the loop, or a call
     found again that holds it) and reports the second. *)
  let loop_last = Hashtbl.create 64 in
  let ran loop =
    let now = trips_now () in
    if Hashtbl.find_opt loop_last loop = Some now then repeated := loop :: !repeated
    else Hashtbl.replace loop_last loop now
  in
  (* the names a call's key gives the first-trip value and the slopes of a formal: one string each *)
  let key_names = Hashtbl.create 64 in
  let key_name v loop =
    match Hashtbl.find_opt key_names (v, loop) with
    | Some s -> s
    | None ->
        let s = if loop < 0 then v ^ "#first" else Printf.sprintf "%s#slope%d" v loop in
        Hashtbl.add key_names (v, loop) s;
        s
  in
  let active_names = ref [] and next_progress = ref 1000000 in
  let progress = match Sys.getenv_opt "FORMALRV_LAYER_PROGRESS" with Some "1" -> true | _ -> false in
  let visit n binder =
    stats.trips_visited <- stats.trips_visited + n;
    if progress && stats.trips_visited >= !next_progress then begin
      Printf.eprintf "Layer progress: trips=%d loop=%s gadget=%s calls=%d charges=%d table_prefixes=%d\n%!"
        stats.trips_visited binder
        (match !active_names with n :: _ -> n | [] -> "program")
        stats.calls_computed stats.charges_computed (Hashtbl.length table_maxima);
      next_progress := ((stats.trips_visited / 1000000) + 1) * 1000000
    end
  in
  (* A conditional price table is a function of its decision operands, not of
     the separate caller indices that produced those operands. For example,
     all IQFT rungs at the same angle depth have identical word charges. Record
     every operand and nonconditional branch expression, so this memo remains
     exact even when a profile uses more than one condition or varying leaves. *)
  let charge_caches = Node_cache.create 128 in
  let computed_caches = Node_cache.create 64 in
  let computed_opt_caches = Node_cache.create 64 in
  let computed_placed_caches = Node_cache.create 64 in
  let charge_inputs cs =
    let inputs = ref [] in
    let add e = if not (List.exists (Gexpr.equal_shared e) !inputs) then inputs := e :: !inputs in
    let rec take = function
      | Gexpr.Lit _ -> ()
      | IfLt (a, b, c, d) ->
          take_operand a;
          take_operand b;
          take c;
          take d
      | (Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b)) as e
        when conditional_count e ->
          take a;
          take b
      | e -> add e
    and take_operand = function Gexpr.Lit _ -> () | e -> add e in
    List.iter (fun c -> take c.count) cs;
    List.rev !inputs
  in
  (* A node's results are kept for at most [cache_cap] keys: a node whose keys
     do not recur (a unit called once per pair of qubits) would keep one entry
     per call. The cache saves only time. *)
  let cache_cap = 1 lsl 18 in
  let remember values key value = if Hashtbl.length values < cache_cap then Hashtbl.add values key value in
  let evaluate env cs =
    stats.charges_computed <- stats.charges_computed + 1;
    let evaluated = if capture_plan then Some (ref []) else None in
    let x =
      List.fold_left
        (fun acc c ->
          let n = required env ("charge " ^ c.tag) c.count in
          let price =
            match List.assoc_opt c.tag profile.prices with
            | Some p -> p
            | None -> refuse ("missing price for charge: " ^ c.tag)
          in
          let count = Z.of_int n in
          (match evaluated with None -> () | Some xs -> xs := (c.tag, count) :: !xs);
          serial acc
            { span = Q.mul price (Q.of_int n); counts = Counts.singleton c.tag count; ordered_plan = None })
        zero cs
    in
    match evaluated with
    | None -> x
    | Some xs -> (
        match !xs with [] -> x | xs -> { x with ordered_plan = Some (Plan_charges (List.rev xs)) })
  in
  let rec walk env = function
    | Zero -> zero
    | Computed (inputs, compute) as node -> (
        let values =
          match Node_cache.find_opt computed_caches node with
          | Some values -> values
          | None ->
              let values = Hashtbl.create 16 in
              Node_cache.add computed_caches node values;
              values
        in
        let key = List.map (required env "computed contract input") inputs in
        match Hashtbl.find_opt values key with
        | Some value ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            value
        | None ->
            let value = fresh env (charges (compute key)) in
            remember values key value;
            value)
    | Computed_opt (inputs, compute) as node -> (
        let values =
          match Node_cache.find_opt computed_opt_caches node with
          | Some values -> values
          | None ->
              let values = Hashtbl.create 16 in
              Node_cache.add computed_opt_caches node values;
              values
        in
        let key =
          List.map (fun e -> match known env e with Some x when x >= 0 -> Some x | _ -> None) inputs
        in
        match Hashtbl.find_opt values key with
        | Some value ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            value
        | None ->
            let value = fresh env (charges (compute key)) in
            remember values key value;
            value)
    | Computed_placed (inputs, cells, compute) as node -> (
        let values =
          match Node_cache.find_opt computed_placed_caches node with
          | Some values -> values
          | None ->
              let values = Hashtbl.create 16 in
              Node_cache.add computed_placed_caches node values;
              values
        in
        let natural e = match known env e with Some x when x >= 0 -> Some x | _ -> None in
        let key = List.map natural inputs in
        (* inside relocated loops: the value at their first trips *)
        let placed =
          {
            cells =
              List.map
                (fun e ->
                  let s = if !around = [] then [] else moved_slope env e in
                  (Option.map (at_first s) (natural e), s))
                cells;
            trips = List.rev_map (fun (loop, n, _) -> (loop, n)) !around;
          }
        in
        (* the generic hash reads a bounded prefix: the placements come after the inputs *)
        let full = (Hashtbl.hash_param 256 1024 (key, placed), (key, placed)) in
        match Hashtbl.find_opt values full with
        | Some value ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            value
        | None ->
            let value = fresh env (charges (compute key placed)) in
            (* a key holds the placements: the table starts again past a few
               thousand keys (the caller keeps its own units; this saves time only) *)
            if Hashtbl.length values >= 4096 then Hashtbl.reset values;
            Hashtbl.add values full value;
            value)
    | Charges cs as node -> (
        let inputs, values =
          match Node_cache.find_opt charge_caches node with
          | Some x -> x
          | None ->
              let x = (charge_inputs cs, Hashtbl.create 64) in
              Node_cache.add charge_caches node x;
              x
        in
        let key = List.map (required env "charge input") inputs in
        match Hashtbl.find_opt values key with
        | Some x ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            x
        | None ->
            let x = evaluate env cs in
            Hashtbl.add values key x;
            x)
    | Sequence (a, b) -> serial (walk env a) (walk env b)
    | Envelope (a, b) ->
        stats.unknown_branches <- stats.unknown_branches + 1;
        note
          "Declared unavailable-table predicates use branch envelopes; table values and address-dependent \
           predicate indices are not inferred.";
        branch_bound (walk env a) (walk env b)
    | Choice (c, a, b) -> (
        match pred env c with
        | Some true -> walk env a
        | Some false -> walk env b
        | None ->
            stats.unknown_branches <- stats.unknown_branches + 1;
            note
              "Unresolved input predicates use maximum branch span and componentwise maximum work; no branch \
               probabilities are assumed.";
            branch_bound (walk env a) (walk env b))
    | Loop (v, lo, hi, is_par, body) -> walk_loop env false v lo hi is_par body
    | Loop_down (v, hi, is_par, body) -> walk_loop env true v (Gexpr.Lit 0) hi is_par body
    | Parallel_candidate (v, lo, hi, body, _, probe) -> (
        let a = required env ("parallel candidate lower bound " ^ v) lo in
        let uncertain = if capture_plan then Some (ref false) else None in
        let b = loop_upper ?uncertain env a v hi in
        let known_env = List.filter_map (function k, Some v -> Some (k, v) | _, None -> None) env in
        match probe known_env a b with
        | None -> walk env (Loop (v, lo, hi, false, body))
        | Some capacity ->
            if capacity <= 0 then refuse "nonpositive parallel candidate capacity";
            stats.parallel_loops <- stats.parallel_loops + 1;
            note
              "Additional parallel loops are admitted by the supplied support checker, with contiguous \
               capacity-limited batches; factory inventory between batches is not modeled.";
            let n = max 0 (b - a) in
            let value =
              if n = 0 then zero
              else if not (Names.mem v (node_dependencies body)) then begin
                stats.loops_collapsed <- stats.loops_collapsed + 1;
                let one = walk ((v, Some a) :: env) body in
                let batches = 1 + ((n - 1) / capacity) in
                let all = repeat ~parallel:true n one in
                (* A parallel candidate runs capacity-limited batches in order.
                 Preserve that order even when identical trips collapse. *)
                let ordered_plan =
                  match one.ordered_plan with
                  | None -> None
                  | Some _ ->
                      let full =
                        repeated_plan ~parallel:false (n / capacity)
                          (repeated_plan ~parallel:true capacity one.ordered_plan)
                      in
                      let tail = repeated_plan ~parallel:true (n mod capacity) one.ordered_plan in
                      sequence_plan full tail
                in
                { all with span = Q.mul (Q.of_int batches) one.span; ordered_plan }
              end
              else begin
                if n > trip_limit - stats.trips_visited then refuse ("parallel candidate visit limit: " ^ v);
                visit n v;
                let all = ref zero and batch = ref zero and used = ref 0 in
                for i = a to b - 1 do
                  batch := parallel !batch (walk ((v, Some i) :: env) body);
                  incr used;
                  if !used = capacity || i = b - 1 then (
                    all := serial !all !batch;
                    batch := zero;
                    used := 0)
                done;
                !all
              end
            in
            uncertain_loop_plan uncertain value)
    | Invoke (n, args) -> (
        let d = find decls n in
        let placed = placing_of placing n in
        let bindings =
          List.fold_left2
            (fun acc v e ->
              if Names.mem v d.needed || Names.mem v placed then (v, known env e) :: acc else acc)
            [] d.formals args
        in
        (* Inside relocated loops: the slopes of each formal that places cells. *)
        let moving =
          if !around = [] then []
          else
            List.fold_left2
              (fun acc v e ->
                if not (Names.mem v placed) then acc
                else match moved_slope env e with [] -> acc | s -> (v, s) :: acc)
              [] d.formals args
        in
        (* Free globals are inherited; caller-local variables cannot silently
           override them because only declared formals enter a callee frame. *)
        let inner = bindings @ global in
        (* A call is one computation per value of what its work reads and,
           for the placement of its cells, per value at the first trips of the
           relocated loops around, per loop and per slope: the units inside
           receive the placements at those first trips. A formal that only
           places cells and moves with the trips is in the key by that value
           and those slopes alone, so that the call is found again at the
           other trips (found again, its formals have the values the slopes
           give at that trip, and every placement inside follows from them). *)
        let moves v = List.mem_assoc v moving && not (Names.mem v d.needed) in
        let key =
          ( n,
            List.filter_map
              (fun v -> if moves v then None else Some (v, Option.join (List.assoc_opt v inner)))
              (Names.elements (Names.union d.needed placed))
            @
            if !around = [] then []
            else
              List.map (fun (loop, _, _) -> ("#loop", Some loop)) !around
              @ List.concat_map
                  (fun (v, s) ->
                    (key_name v (-1), Option.map (at_first s) (Option.join (List.assoc_opt v inner)))
                    :: List.map (fun (loop, sl) -> (key_name v loop, Some sl)) s)
                  (List.sort compare moving) )
        in
        match Call_cache.find_opt cache key with
        | Some value ->
            stats.cache_hits <- stats.cache_hits + 1;
            (* the loops relocated inside run once more *)
            (match Call_cache.find_opt call_loops key with
            | Some inside ->
                List.iter (fun (loop, _) -> ran loop) inside;
                relocated := inside @ !relocated
            | None -> ());
            value
        | None ->
            if dependency_matches n then begin
              let seen = Option.value ~default:0 (Hashtbl.find_opt inspected_misses n) in
              if seen < 5 then begin
                Hashtbl.replace inspected_misses n (seen + 1);
                let values =
                  List.map
                    (fun (v, value) -> v ^ "=" ^ match value with None -> "?" | Some i -> string_of_int i)
                    (snd key)
                in
                Printf.eprintf "Layer cache miss [%s] %s #%d [%s]\n%!" profile.name n (seen + 1)
                  (String.concat "," values)
              end
            end;
            if Call_cache.mem active key then refuse ("non-decreasing recursive cost call: " ^ n);
            Call_cache.add active key ();
            stats.calls_computed <- stats.calls_computed + 1;
            active_names := n :: !active_names;
            let outer = !slopes and mark = !relocated in
            slopes := moving;
            let value =
              match walk inner d.body with
              | value ->
                  slopes := outer;
                  (match since mark with
                  | [] -> ()
                  | inside -> Call_cache.replace call_loops key (List.sort_uniq compare inside));
                  value
              | exception e ->
                  slopes := outer;
                  active_names := List.tl !active_names;
                  Call_cache.remove active key;
                  raise e
            in
            let value =
              if not share_calls then value
              else
                match value.ordered_plan with
                | Some p ->
                    incr shared_plans;
                    { value with ordered_plan = Some (Plan_shared (!shared_plans, p)) }
                | None -> value
            in
            active_names := List.tl !active_names;
            Call_cache.remove active key;
            Call_cache.add cache key value;
            value)
  (* A unit's charges come back from its Computed node as a fresh node, built
     for one key: with no input to vary they are evaluated, not cached under a
     node never seen again (one cache table per unit call held millions of empty
     tables for the textbook transform's 8.4e6 rotations). *)
  and fresh env node =
    match node with Charges cs when charge_inputs cs = [] -> evaluate env cs | node -> walk env node
  and walk_loop env descending v lo hi is_par body =
    let a = required env ("loop lower bound " ^ v) lo in
    let uncertain = if capture_plan then Some (ref false) else None in
    let b = loop_upper ?uncertain env a v hi in
    let n = max 0 (b - a) in
    if is_par then stats.parallel_loops <- stats.parallel_loops + 1;
    (* The binder hides a moving name of the frame; it moves itself only in
       a relocated loop. *)
    let outer = !slopes in
    let under bound f =
      slopes := bound @ List.remove_assoc v outer;
      Fun.protect ~finally:(fun () -> slopes := outer) f
    in
    let each_trip () =
      if n > trip_limit - stats.trips_visited then refuse ("cost-varying loop visit limit: " ^ v);
      visit n v;
      let acc = ref zero in
      for step = 0 to n - 1 do
        let i = if descending then b - 1 - step else a + step in
        acc :=
          (if is_par then parallel else serial) !acc (under [] (fun () -> walk ((v, Some i) :: env) body))
      done;
      !acc
    in
    let owner = match !active_names with g :: _ -> g | [] -> "program" in
    (* as any other loop: once when nothing in the body reads the binder *)
    let value () =
      if n = 0 then zero
      else if Names.mem v (node_dependencies body) || Names.mem v (node_placements body) then each_trip ()
      else begin
        stats.loops_collapsed <- stats.loops_collapsed + 1;
        let first = if descending then b - 1 else a in
        let mark = !relocated in
        let one = under [] (fun () -> walk ((v, Some first) :: env) body) in
        (* every trip runs the loops relocated inside on the same cells *)
        if n >= 2 then repeated := List.map fst (since mark) @ !repeated;
        repeat ~parallel:is_par n one
      end
    in
    let value =
      if
        n = 0
        || (not (Names.mem v (node_placements body)))
        || descending || is_par || n < 2
        || List.mem (owner, v) no_relocate
      then value ()
      else begin
        (* A relocated loop: the placement of its cells moves with the trip. Its
         plan opens each trip with the loop's charge; the body is walked once,
         at the first trip, when its work is the same every trip, and trip by
         trip otherwise. Its number is kept also when a placement turns out
         not to move so and the loop is walked as any other. *)
        let names = !active_names and mark = !relocated and outside = !around in
        (* the binder's first value moves with the loops around as the lower
         bound is shown to (not shown: it is its value at this trip) *)
        let low = Option.value ~default:[] (slope env lo) in
        let key =
          ( List.map (fun (l, _, _) -> l) outside,
            n,
            (v, Some (at_first low a), low)
            :: List.map
                 (fun x ->
                   let s = Option.value ~default:[] (List.assoc_opt x outer) in
                   (x, Option.map (at_first s) (Option.join (List.assoc_opt x env)), s))
                 (Names.elements (Names.remove v (node_placements body))) )
        in
        let numbers =
          match Node_cache.find_opt loop_numbers body with
          | Some t -> t
          | None ->
              let t = Hashtbl.create 4 in
              Node_cache.add loop_numbers body t;
              t
        in
        let full = (Hashtbl.hash_param 256 1024 key, key) in
        let loop =
          match Hashtbl.find_opt numbers full with
          | Some loop -> loop
          | None ->
              incr loops;
              Hashtbl.add numbers full !loops;
              !loops
        in
        ran loop;
        let moves = [ (v, mix 1 low 1 [ (loop, 1) ]) ] in
        let opening =
          {
            zero with
            ordered_plan = (if capture_plan then Some (Plan_charges [ (trip_tag, Z.of_int loop) ]) else None);
          }
        in
        let trip = ref 0 in
        around := (loop, n, trip) :: outside;
        match
          Fun.protect
            ~finally:(fun () -> around := outside)
            (fun () ->
              if not (Names.mem v (node_dependencies body)) then begin
                stats.loops_collapsed <- stats.loops_collapsed + 1;
                repeat ~parallel:false n
                  (serial opening (under moves (fun () -> walk ((v, Some a) :: env) body)))
              end
              else begin
                if n > trip_limit - stats.trips_visited then refuse ("cost-varying loop visit limit: " ^ v);
                visit n v;
                let acc = ref zero in
                for k = 0 to n - 1 do
                  trip := k;
                  acc :=
                    serial !acc
                      (serial opening (under moves (fun () -> walk ((v, Some (a + k)) :: env) body)))
                done;
                !acc
              end)
        with
        | all ->
            relocated := (loop, (owner, v)) :: !relocated;
            all
        | exception Unmovable ->
            (* the loops relocated inside the try are in no plan *)
            relocated := mark;
            active_names := names;
            if capture_plan then
              Printf.eprintf
                "loop %s of %s is walked as any other: a placement of its source cells does not move by a \
                 fixed slope\n\
                 %!"
                v owner;
            value ()
      end
    in
    uncertain_loop_plan uncertain value
  in
  let answer = walk global root in
  if Hashtbl.length table_maxima > 0 then
    note
      (Printf.sprintf
         "Exact table maxima are reused for %d distinct table-prefix bounds; values come from the supplied \
          arrays and shared index evaluator."
         (Hashtbl.length table_maxima));
  {
    totals = { span_ns = answer.span; work = Counts.bindings answer.counts };
    stats;
    diagnostics = Names.elements !notes;
    plan = (if capture_plan then Some (plan_or_empty answer.ordered_plan) else None);
    relocated =
      (let seen = Hashtbl.create 16 in
       List.filter
         (fun (loop, _) ->
           (not (Hashtbl.mem seen loop))
           &&
           (Hashtbl.add seen loop ();
            true))
         (List.rev !relocated));
    repeated = List.sort_uniq compare !repeated;
  }

let add_decl decls n formals body =
  if Hashtbl.mem decls n then refuse ("duplicate gadget: " ^ n);
  Hashtbl.add decls n { formals; body; needed = Names.empty }

let run_ppm ?free_table_indices ?trip_limit ?parallel_rule ?(parallel_loops = []) ?unknown_tables
    ?(gadget_charges = fun (_ : Qppm_ast.gadget) -> []) ~point ~arrays ~profile (file : Qppm_ast.qppm_file) =
  let decls = Hashtbl.create (List.length file.gadgets) in
  (* A profile may annotate a certified representation at each actual call.
     The complete body is retained; this hook never replaces its leaf work. *)
  List.iter
    (fun (g : Qppm_ast.gadget) ->
      add_decl decls g.gname g.gparams
        (Sequence (charges (gadget_charges g), ppm_body ?parallel_rule profile g.gbody)))
    file.gadgets;
  mark_parallel_loops decls parallel_loops;
  let root =
    match file.prog_body with
    | Some p -> ppm_body ?parallel_rule profile p
    | None -> refuse "PPM program body absent"
  in
  run ?free_table_indices ?trip_limit ?unknown_tables ~point ~arrays ~profile decls root

let run_qec ?free_table_indices ?trip_limit ?(parallel_loops = []) ?unknown_tables ~point ~arrays ~profile
    (file : Qec_ast.qec_file) =
  trace_phase "building QEC contract graph";
  let decls = Hashtbl.create (List.length file.gadgets) in
  List.iter
    (fun (g : Qec_ast.gadget) ->
      add_decl decls g.gname (formal_names g.gformals) (qec_body profile file.codes g.gformals g.gbody))
    file.gadgets;
  mark_parallel_loops decls parallel_loops;
  let root = qec_body profile file.codes file.prog_formals file.body in
  run ?free_table_indices ?trip_limit ?unknown_tables ~point ~arrays ~profile decls root
