(* C4: the system-call judgement ⊢wc (design 4.4), on VSC.

   It is independent of the pass that produced its input: it derives the judgement again from the rules and
   refuses the compilation on any violation. *)

open Sysc_ir

exception Violation of string

let violation fmt = Printf.ksprintf (fun s -> raise (Violation s)) fmt
let key = Sysc_syscall.qubit_key

(* the live groups: the list (in the order the messages print it) and a set for membership (a
   round helper of a yoked LP code holds thousands at once) *)
module SS = Set.Make (String)

type wc = { live : string list; live_set : SS.t; routes : Live_routes.t }

(* `List.assoc_opt` over a unit's definitions, as a table: the binding found first in [l] *)
let first_bindings (l : (string * 'a) list) : (string, 'a) Hashtbl.t =
  let t = Hashtbl.create 64 in
  List.iter (fun (k, v) -> if not (Hashtbl.mem t k) then Hashtbl.replace t k v) l;
  t

let defs_of (p : prog) : (string * gkind) list =
  fold_prog (fun acc -> function Def (g, _, k) -> (g, k) :: acc | _ -> acc) [] p

(* `local_rounds` (the code of the file; Expand_checks.local_rounds): in a round helper, a
   two-qubit gate whose operands both lie in the helper's own patch extraction needs no
   route.  The set is derived here from the helper's name (its code and register) and its
   own definitions, not from P4: a data qubit whose index is exactly `dbase + i` with
   0 <= i < n of the helper's code, in the helper's block register (`data`, or the port
   register of a logical-ancilla helper), or an element of a group the helper defines and
   requests itself (live, as every operand must be).  Only when every check the helper measures
   is a face of one planar patch of its block (Expand_checks.local_round, read from the code's
   declaration and the helper's phase here): any other helper keeps the route test on every
   gate.  And only when the helper's body has
   no route operation at all, read here: P4 gives a helper under the rule no route (all its
   two-qubit gates are check gates inside the patch), so a body with a route is a helper that
   keeps its routes, and then every gate of it needs one, whatever the caller passes. *)
let syscalls ?(local_rounds : Code.block option) (u : unit_) : unit =
  let kinds = first_bindings (defs_of u.ubody) in
  let has_route = fold_prog (fun acc -> function Op (Route _) -> true | _ -> acc) false u.ubody in
  let in_patch : qubit -> bool =
    match (local_rounds, Expand_env.round_helper_info u.uname) with
    | Some code, Some k when (not has_route) && Expand_checks.local_round code u.uname -> (
        let n = (Expand_env.helper_code code u.uname).Code.n in
        let site e =
          match Exact_forms.exact (Gexpr.fold e) with [ ("dbase", 1) ], i -> i >= 0 && i < n | _ -> false
        in
        function
        | QG (g, _) -> Hashtbl.find_opt kinds g = Some GPhys
        | QD e -> (not k.Expand_env.hport) && site e
        | QP e -> k.Expand_env.hport && site e
        | QA _ -> false)
    | _ -> fun _ -> false
  in
  let records = fold_prog (fun acc -> function IDef (g, _, _) -> g :: acc | _ -> acc) [] u.ubody in
  let kind g =
    match Hashtbl.find_opt kinds g with
    | Some k -> k
    | None -> violation "%s: group `%s` is used but never defined" u.uname g
  in
  let where = u.uname in
  let is_live st q =
    match q with
    | QG (g, _) -> SS.mem g st.live_set
    | QD _ | QP _ -> true
    | QA _ -> violation "%s: an allocated qubit %s reached the system-call check" where (qubit_pretty q)
  in
  let need_live st what q =
    if not (is_live st q) then
      violation "%s: %s uses %s, which is not between its request and its release" where what (qubit_pretty q)
  in
  let end_routes_of st groups = { st with routes = Live_routes.end_at_groups st.routes groups } in
  let rec go st p =
    match p with
    | Skip | Def _ | IDef _ -> st
    | Seq _ as p -> List.fold_left go st (items p)
    | Op o -> op st o
    | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) ->
        let st' = go { st with routes = Live_routes.none } b in
        if not (SS.equal st'.live_set st.live_set) then
          violation "%s: a loop or guard body changes the live groups (entry {%s}, exit {%s})" where
            (String.concat "," st.live) (String.concat "," st'.live);
        { st with routes = Live_routes.none }
    | Cases (_, alts) ->
        (* each alternative from the same state, with no live route; none may change
           the live groups, since which one runs is decided at run time *)
        List.iter
          (fun (j, b) ->
            let st' = go { st with routes = Live_routes.none } b in
            if not (SS.equal st'.live_set st.live_set) then
              violation "%s: case alternative %d changes the live groups" where j)
          alts;
        { st with routes = Live_routes.none }
    | Call (name, args) ->
        List.iter
          (fun v ->
            if Expand_env.is_base_var v && not (List.mem (Expand_env.group_of_base_var v) records) then
              let g = Expand_env.group_of_base_var v in
              match kind g with
              | GPhys ->
                  if not (SS.mem g st.live_set) then
                    violation "%s: call `%s` reads group `%s` outside its lifetime" where name g
              | GWork -> violation "%s: call `%s` receives factory workspace `%s`" where name g
              | GFrame -> ())
          (List.concat_map expr_vars args);
        { st with routes = Live_routes.none }
  and op st o =
    match o with
    | Req g ->
        if kind g <> GPhys then violation "%s: request of non-physical group `%s`" where g;
        if SS.mem g st.live_set then violation "%s: group `%s` requested twice" where g;
        end_routes_of { st with live = g :: st.live; live_set = SS.add g st.live_set } [ g ]
    | Rel g ->
        if not (SS.mem g st.live_set) then violation "%s: release of `%s`, which is not live" where g;
        end_routes_of
          { st with live = List.filter (( <> ) g) st.live; live_set = SS.remove g st.live_set }
          [ g ]
    | Route qs ->
        if List.length qs < 2 then violation "%s: a route names fewer than two qubits" where;
        List.iter (need_live st "a route") qs;
        let ks = List.map key qs in
        { st with routes = Live_routes.(add (end_at_keys st.routes ks) ks) }
    | G2 (g, a, b) ->
        need_live st g a;
        need_live st g b;
        let ka = key a and kb = key b in
        if ka = kb then violation "%s: %s acts on one qubit twice" where g;
        if (not (in_patch a && in_patch b)) && not (Live_routes.cover st.routes ka kb) then
          violation "%s: %s %s, %s has no live route covering both operands" where g (qubit_pretty a)
            (qubit_pretty b);
        st
    | Magic (_, out, work) -> (
        List.iter (need_live st "request_magic output") out;
        let ws = List.sort_uniq compare (List.filter_map group_of work) in
        match ws with
        | [ w ] ->
            if kind w <> GWork then violation "%s: magic workspace `%s` is not a workspace group" where w;
            if SS.mem w st.live_set then violation "%s: magic workspace `%s` acquired twice" where w;
            end_routes_of { st with live = w :: st.live; live_set = SS.add w st.live_set } [ w ]
        | [] when work = [] -> st
        | _ -> violation "%s: magic workspace must be one workspace group" where)
    | G1 _ | Meas _ | Frame _ | Rotate _ | Premise _ ->
        List.iter (need_live st (op_pretty o)) (op_qubits o);
        st
    | Decode _ | Parity _ -> st
    | ReqA _ | RelA _ -> violation "%s: an allocated request reached the system-call check" where
  in
  let final = go { live = []; live_set = SS.empty; routes = Live_routes.none } u.ubody in
  if final.live <> [] then violation "%s: groups never released: %s" where (String.concat ", " final.live)
