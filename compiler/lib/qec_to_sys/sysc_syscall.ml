(* P4 syscalls: make every resource request of the program explicit
   (design section 4.4).

   - Each GPhys group is requested where it is defined and released right after
     the last statement of its defining block that uses it (a use inside a loop
     or a guard ends with that loop or guard).
   - Each GWork group is acquired by the `request_magic` that names it and
     released right after that statement.
   - Every two-qubit gate is preceded by a route covering both operands.  A run
     of consecutive gates shares one route while the union of their qubits fits
     the machine's per-route capacity; a request, a release, a loop, a guard or
     a call ends the run, since each would invalidate or hide the route.

   The result is checked by `Sysc_check.syscalls` (the judgement `⊢wc`). *)

open Sysc_ir

let key_memo : (qubit, string) Hashtbl.t = Hashtbl.create 4096

let qubit_key q =
  match Hashtbl.find_opt key_memo q with
  | Some k -> k
  | None ->
      let k =
        match q with
        | QD e -> "d:" ^ Gexpr.pp (Gexpr.fold e)
        | QG (g, e) -> g ^ ":" ^ Gexpr.pp (Gexpr.fold e)
        | QA e -> "a:" ^ Gexpr.pp (Gexpr.fold e)
        | QP e -> "p:" ^ Gexpr.pp (Gexpr.fold e)
      in
      if Hashtbl.length key_memo > 1_000_000 then Hashtbl.reset key_memo;
      Hashtbl.replace key_memo q k;
      k

(* Groups a statement uses: its qubits, and group bases passed to a call.  Each
   group once, in linear time (sequences are long and left-nested). *)
let groups_used (p : prog) : string list =
  let seen = Hashtbl.create 16 and out = ref [] in
  let add g =
    if not (Hashtbl.mem seen g) then (
      Hashtbl.add seen g ();
      out := g :: !out)
  in
  let add_exprs es =
    List.iter
      (fun e ->
        List.iter
          (fun v -> if Expand_env.is_base_var v then add (Expand_env.group_of_base_var v))
          (expr_vars e))
      es
  in
  let rec go = function
    | Skip | Def _ | IDef _ -> ()
    | Op o -> List.iter (fun q -> match group_of q with Some g -> add g | None -> ()) (op_qubits o)
    | Seq _ as p -> List.iter go (items p)
    | For (_, lo, hi, b) ->
        add_exprs [ lo; hi ];
        go b
    | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (s, alts) ->
        add_exprs [ s ];
        List.iter (fun (_, b) -> go b) alts
    | Call (_, args) -> add_exprs args
  in
  go p;
  !out

let items = Sysc_ir.items

(* Insert requests and releases in one block, recursively. *)
let rec lifetimes (kinds : (string, gkind) Hashtbl.t) (p : prog) : prog =
  let its =
    List.rev
    @@ List.rev_map
         (function
           | For (v, lo, hi, b) -> For (v, lo, hi, lifetimes kinds b)
           | Guard (bs, b) -> Guard (bs, lifetimes kinds b)
           | GuardNot (bs, b) -> GuardNot (bs, lifetimes kinds b)
           | Cases (s, alts) -> Cases (s, List.map (fun (j, b) -> (j, lifetimes kinds b)) alts)
           | it -> it)
         (items p)
  in
  let arr = Array.of_list its in
  let n = Array.length arr in
  let uses = Array.map groups_used arr in
  let last_use = Hashtbl.create 64 in
  for i = n - 1 downto 0 do
    List.iter (fun g -> if not (Hashtbl.mem last_use g) then Hashtbl.replace last_use g i) uses.(i)
  done;
  let last g from = match Hashtbl.find_opt last_use g with Some i -> max i from | None -> from in
  let after = Array.make n [] in
  let out = ref [] in
  Array.iteri
    (fun i it ->
      (match it with
      | Def (g, _, k) -> (
          Hashtbl.replace kinds g k;
          match k with
          | GPhys ->
              out := Op (Req g) :: it :: !out;
              let j = last g i in
              after.(j) <- after.(j) @ [ Op (Rel g) ]
          | GWork ->
              out := it :: !out;
              let j = last g i in
              if j = i then refuse "factory workspace `%s` is never used" g;
              after.(j) <- after.(j) @ [ Op (Rel g) ]
          | GFrame -> out := it :: !out)
      | _ -> out := it :: !out);
      (* Releases scheduled after a Def are emitted after its request. *)
      List.iter (fun r -> out := r :: !out) after.(i))
    arr;
  seq_all (List.rev !out)

(* `local-rounds` (Expand_checks.local_rounds): the qubits of a round helper's own patch
   extraction, the data qubits `dbase + i` (i < n of the helper's code) in its block
   register and the check ancillas it requests itself.  None for any other unit, and for a
   round helper with a check that is not a face of one planar patch of its block
   (Expand_checks.local_round): there every two-qubit gate is routed. *)
let patch_local ~(code : Code.block) (u : unit_) : (qubit -> bool) option =
  match Expand_env.round_helper_kind u.uname with
  | Some (port, _) when Expand_checks.patch_local_helper code u.uname ->
      let n = (Expand_env.helper_code code u.uname).Code.n in
      let own = Hashtbl.create 64 in
      ignore
        (fold_prog (fun () -> function Def (g, _, GPhys) -> Hashtbl.replace own g () | _ -> ()) () u.ubody);
      let site e =
        match Gexpr.fold (Gexpr.Sub (e, Gexpr.Var "dbase")) with
        | Gexpr.Lit i ->
            i >= 0 && i < n && Gexpr.fold (Gexpr.Add (Gexpr.Var "dbase", Gexpr.Lit i)) = Gexpr.fold e
        | _ -> false
      in
      Some
        (function
        | QG (g, _) -> Hashtbl.mem own g
        | QD e -> (not port) && site e
        | QP e -> port && site e
        | QA _ -> false)
  | _ -> None

(* Route bundles over runs of operations in one block, recursively.  `local`: a two-qubit
   gate whose operands both satisfy it gets no route (`local-rounds`). *)
let rec routes ?(one_route = false) ?(local = fun _ -> false) ~(limit : int) (p : prog) : prog =
  let its =
    List.rev
    @@ List.rev_map
         (function
           | For (v, lo, hi, b) -> For (v, lo, hi, routes ~one_route ~local ~limit b)
           | Guard (bs, b) -> Guard (bs, routes ~one_route ~local ~limit b)
           | GuardNot (bs, b) -> GuardNot (bs, routes ~one_route ~local ~limit b)
           | Cases (s, alts) -> Cases (s, List.map (fun (j, b) -> (j, routes ~one_route ~local ~limit b)) alts)
           | it -> it)
         (items p)
  in
  (* A run is a maximal list of operations that are neither Req nor Rel. *)
  let out = ref [] in
  let run = ref [] in
  let flush () =
    let ops = List.rev !run in
    run := [];
    (* Bundles: a route is inserted before the first gate of a bundle.  A gate joins
       the current bundle when it shares a qubit with it (a check ancilla's ladder, a
       merge's joint ladder) and the union still fits one route; otherwise it opens a
       new bundle, so independent ladders get independent routes. *)
    let bundles = ref [] and cur = ref [] and cur_keys = ref [] in
    let members : (string, unit) Hashtbl.t = Hashtbl.create 64 in
    let close () =
      if !cur <> [] then bundles := (List.rev !cur_keys, List.rev !cur) :: !bundles;
      cur := [];
      cur_keys := [];
      Hashtbl.reset members
    in
    List.iter
      (fun it ->
        match it with
        | Op (G2 (_, a, b)) when not (local a && local b) ->
            let ka = qubit_key a and kb = qubit_key b in
            if ka = kb then refuse "a two-qubit gate names one qubit twice: %s" (qubit_pretty a);
            let shares = Hashtbl.mem members ka || Hashtbl.mem members kb in
            let fresh = List.filter (fun (k, _) -> not (Hashtbl.mem members k)) [ (ka, a); (kb, b) ] in
            if !cur_keys <> [] && ((not shares) || Hashtbl.length members + List.length fresh > limit) then
              close ();
            let fresh = List.filter (fun (k, _) -> not (Hashtbl.mem members k)) [ (ka, a); (kb, b) ] in
            List.iter
              (fun (k, q) ->
                Hashtbl.replace members k ();
                cur_keys := (k, q) :: !cur_keys)
              fresh;
            cur := it :: !cur
        | _ ->
            (* A non-gate operation joins the current bundle's span: it does not
             invalidate a route. *)
            if !cur_keys = [] then bundles := ([], [ it ]) :: !bundles else cur := it :: !cur)
      ops;
    close ();
    (* `one_route`: every gate of the run under one route over their union, when it fits *)
    if one_route then begin
      let seen = Hashtbl.create 64 and keys = ref [] in
      List.iter
        (fun (ks, _) ->
          List.iter
            (fun ((k, _) as kq) ->
              if not (Hashtbl.mem seen k) then (
                Hashtbl.add seen k ();
                keys := kq :: !keys))
            ks)
        (List.rev !bundles);
      if !keys <> [] && List.length !keys <= limit then
        bundles := [ (List.rev !keys, List.concat_map snd (List.rev !bundles)) ]
    end;
    List.iter
      (fun (keys, body) ->
        (* The route qubits in first-use order. *)
        if keys <> [] then begin
          let seen = Hashtbl.create 16 in
          let qs =
            List.filter_map
              (fun (k, q) ->
                if Hashtbl.mem seen k then None
                else (
                  Hashtbl.add seen k ();
                  Some q))
              keys
          in
          out := Op (Route qs) :: !out
        end;
        List.iter (fun it -> out := it :: !out) body)
      (List.rev !bundles)
  in
  List.iter
    (fun it ->
      match it with
      | Op (Req _ | Rel _) | For _ | Guard _ | GuardNot _ | Cases _ | Call _ | Def _ | IDef _ ->
          flush ();
          out := it :: !out
      | Op _ -> run := it :: !run
      | _ ->
          flush ();
          out := it :: !out)
    its;
  flush ();
  seq_all (List.rev !out)

let unit_ ?(one_route = false) ?local ~(limit : int) (u : unit_) : unit_ =
  let kinds = Hashtbl.create 16 in
  let b = Sysc_ir.timed_hook ("P4 lifetimes " ^ u.uname) (fun () -> lifetimes kinds u.ubody) in
  { u with ubody = Sysc_ir.timed_hook ("P4 routes " ^ u.uname) (fun () -> routes ~one_route ?local ~limit b) }

(* The machine's per-route capacity: a single route must fit the routing
   bandwidth over one route latency, and a gate routes two qubits. *)
let route_limit (m : Sysc_machine.t) : int =
  let qubits_per_us = m.Sysc_machine.routing_bw and latency_ns = m.Sysc_machine.route_ns in
  match Decode_batch.rounds_per_job ~bits_per_us:qubits_per_us ~latency_ns ~checks:1 with
  | Ok n when n >= 2 -> n
  | _ ->
      refuse
        "routing: %d qubits/us over %d ns cannot route two qubits, or the bandwidth-time product overflows"
        qubits_per_us latency_ns

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () = Hashtbl.reset key_memo
