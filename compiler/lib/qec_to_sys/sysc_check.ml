(* Stage checkers of the staged compiler (design section 6).  Each checker is
   independent of the pass that produced its input: it re-derives the
   judgement from the rules and refuses the compilation on any violation.

   C4  the system-call judgement ⊢wc (design 4.4), on VSC. *)

open Sysc_ir

exception Violation of string

let violation fmt = Printf.ksprintf (fun s -> raise (Violation s)) fmt
let key = Sysc_syscall.qubit_key

(* C4: ⊢wc *)

(* The live routes, each with the keys of its qubits, indexed by key and by the group of a key
   (its text before the first `:`, a group element's key being `g:index`), so that a gate's
   covering route, and the routes a request, a release or a new route ends, are found without
   scanning every live route (a round helper of a yoked LP code keeps thousands live at once:
   list scans take 137 s of C4 per check of it, three checks per compile). *)
module IS = Set.Make (Int)
module IM = Map.Make (Int)
module SM = Map.Make (String)

type routes = { keys_of : string list IM.t; by_key : IS.t SM.t; by_group : IS.t SM.t; next : int }

let no_routes = { keys_of = IM.empty; by_key = SM.empty; by_group = SM.empty; next = 0 }
let group_of_key k = match String.index_opt k ':' with Some i -> Some (String.sub k 0 i) | None -> None
let ids_of m k = Option.value ~default:IS.empty (SM.find_opt k m)

let add_route (r : routes) (ks : string list) : routes =
  let id = r.next in
  let put m k = SM.add k (IS.add id (ids_of m k)) m in
  {
    keys_of = IM.add id ks r.keys_of;
    by_key = List.fold_left put r.by_key ks;
    by_group =
      List.fold_left (fun m k -> match group_of_key k with Some g -> put m g | None -> m) r.by_group ks;
    next = id + 1;
  }

let remove_routes (r : routes) (ids : IS.t) : routes =
  IS.fold
    (fun id r ->
      match IM.find_opt id r.keys_of with
      | None -> r
      | Some ks ->
          let drop m k =
            let s = IS.remove id (ids_of m k) in
            if IS.is_empty s then SM.remove k m else SM.add k s m
          in
          {
            r with
            keys_of = IM.remove id r.keys_of;
            by_key = List.fold_left drop r.by_key ks;
            by_group =
              List.fold_left
                (fun m k -> match group_of_key k with Some g -> drop m g | None -> m)
                r.by_group ks;
          })
    ids r

(* a live route holds both keys *)
let covers (r : routes) (ka : string) (kb : string) : bool =
  let b = ids_of r.by_key kb in
  IS.exists (fun id -> IS.mem id b) (ids_of r.by_key ka)

(* the live groups: the list (in the order the messages print it) and a set for membership (a
   round helper of a yoked LP code holds thousands at once) *)
module SS = Set.Make (String)

type wc = { live : string list; live_set : SS.t; routes : routes }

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
  (* the routes with a key of one of the groups [gs] (a key `g:...`) end; for a group name with a
     `:` (none is), every route is read *)
  let kill st gs =
    let ids =
      List.fold_left
        (fun acc g ->
          if String.contains g ':' then
            IM.fold
              (fun id ks acc ->
                if
                  List.exists
                    (fun k ->
                      String.length k > String.length g && String.sub k 0 (String.length g + 1) = g ^ ":")
                    ks
                then IS.add id acc
                else acc)
              st.routes.keys_of acc
          else IS.union acc (ids_of st.routes.by_group g))
        IS.empty gs
    in
    { st with routes = remove_routes st.routes ids }
  in
  let kill_keys st ks =
    {
      st with
      routes =
        remove_routes st.routes
          (List.fold_left (fun acc k -> IS.union acc (ids_of st.routes.by_key k)) IS.empty ks);
    }
  in
  let rec go st p =
    match p with
    | Skip | Def _ | IDef _ -> st
    | Seq _ as p -> List.fold_left go st (items p)
    | Op o -> op st o
    | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) ->
        let st' = go { st with routes = no_routes } b in
        if not (SS.equal st'.live_set st.live_set) then
          violation "%s: a loop or guard body changes the live groups (entry {%s}, exit {%s})" where
            (String.concat "," st.live) (String.concat "," st'.live);
        { st with routes = no_routes }
    | Cases (_, alts) ->
        (* each alternative from the same state, with no live route; none may change
           the live groups, since which one runs is decided at run time *)
        List.iter
          (fun (j, b) ->
            let st' = go { st with routes = no_routes } b in
            if not (SS.equal st'.live_set st.live_set) then
              violation "%s: case alternative %d changes the live groups" where j)
          alts;
        { st with routes = no_routes }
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
        { st with routes = no_routes }
  and op st o =
    match o with
    | Req g ->
        if kind g <> GPhys then violation "%s: request of non-physical group `%s`" where g;
        if SS.mem g st.live_set then violation "%s: group `%s` requested twice" where g;
        kill { st with live = g :: st.live; live_set = SS.add g st.live_set } [ g ]
    | Rel g ->
        if not (SS.mem g st.live_set) then violation "%s: release of `%s`, which is not live" where g;
        kill { st with live = List.filter (( <> ) g) st.live; live_set = SS.remove g st.live_set } [ g ]
    | Route qs ->
        if List.length qs < 2 then violation "%s: a route names fewer than two qubits" where;
        List.iter (need_live st "a route") qs;
        let ks = List.map key qs in
        let st = kill_keys st ks in
        { st with routes = add_route st.routes ks }
    | G2 (g, a, b) ->
        need_live st g a;
        need_live st g b;
        let ka = key a and kb = key b in
        if ka = kb then violation "%s: %s acts on one qubit twice" where g;
        if (not (in_patch a && in_patch b)) && not (covers st.routes ka kb) then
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
            kill { st with live = w :: st.live; live_set = SS.add w st.live_set } [ w ]
        | [] when work = [] -> st
        | _ -> violation "%s: magic workspace must be one workspace group" where)
    | G1 _ | Meas _ | Frame _ | Rotate _ | Premise _ ->
        List.iter (need_live st (op_pretty o)) (op_qubits o);
        st
    | Decode _ | Parity _ -> st
    | ReqA _ | RelA _ -> violation "%s: an allocated request reached the system-call check" where
  in
  let final = go { live = []; live_set = SS.empty; routes = no_routes } u.ubody in
  if final.live <> [] then violation "%s: groups never released: %s" where (String.concat ", " final.live)

(* C4c: record frames (staged option `frame-order`)

   What `Address_separation.frame_apart` rests on: in every run of a unit U of the `.qec` (a gadget, the
   program), with `.qec` frame Q and extent X (`Sysc_expand.qec_extents`, its presences decided by
   U's carried preconditions, as U's body has them) and invented frame I, per register:
     (a) every record U names through its `.qec` frame formal lies in [Q, Q + X);
     (b) every record U names through its invented frame formal lies at or above I;
     (c) I >= Q + X.
   Then a `.qec` record and an invented record of one run share no cell.  (c) holds for the
   program (Q = 0, and P5 starts its invented frames at X) and is carried to every callee:
   - a callee whose `.qec` frame is handed inside U's (proved here: its end, with the callee's
     extent at the call's arguments, at or below Q + X) gets an invented frame at or above I
     (`frame_cursors`), so its I' >= I >= Q + X >= Q' + X';
   - a callee whose `.qec` frame is handed inside an invented group of U (a rotation's word walk
     hosts its items' records so) has (c) proved directly after allocation (`frame_cursors`).
   (a) is proved here, before allocation: every `.qec` band `BQ (k, lo, len)` of U ends at or
   below X; every band a unit the compiler added (a round helper, a surgery window's round unit,
   a dispatch or frame helper, a word walk: a unit with no `.qec` extent) reads or writes through
   its formals, and every `.qec` frame handed to a gadget, is either inside [Q, Q + X) or starts
   at or above the base of one invented group of U, of the band's register (then it is (b)'s).
   (b): an invented record of U itself is at a cursor of P5, the frame's base plus naturals.
   A compiler-added unit's bands are taken over its formals, through its calls: the bands at one
   formal plus numbers as their hull (a round helper's thousands of outcomes), any other as its
   start and end; a band inside an invented group of the unit's own is (b)'s there.
   A band end is taken at its largest over the enclosing loops' ranges, a start at its smallest,
   loop by loop from the innermost, in two ways, either of which proves it: with `Gexpr.extremes`
   at every loop (a bound over the range, the form `Sysc_expand.qec_extents` writes an extent in);
   and, where the form is exactly linear in the binder with a coefficient c >= 0, with the value at
   the loop's upper bound less c (the route of C4b: no truncated subtraction is formed), the c
   summed into a slack.  A comparison is of polynomials with nonnegative coefficients
   (`Polynomial_forms.geq`), else by the linear prover under the unit's carried preconditions. *)
type record_frames = {
  rf_bands : int; (* `.qec` bands of the `.qec`'s units, inside their extents *)
  rf_frames : int; (* `.qec` frames handed to gadgets, inside the caller's extent *)
  rf_through : int; (* bands of compiler-added units through their formals *)
  rf_hosted : int; (* bands and frames inside an invented group of the caller *)
  rf_program_hosts : bool; (* the program hands a `.qec` frame inside an invented group *)
  rf_extents : (string * (Gexpr.idx * Gexpr.idx)) list (* the extents with presences decided *);
  rf_unproved : string list;
}

let record_frames ~(extents : (string * (Gexpr.idx * Gexpr.idx)) list)
    ~(requires : string -> Requires.t option) ~(decide : Gexpr.idx -> Gexpr.idx)
    ~(round_helper : string -> bool) ~(base_var : string -> string option) ~(syn_frame : string)
    ~(rec_frame : string) (units : unit_ list) : record_frames =
  let by_name = Hashtbl.create 64 in
  List.iter (fun (u : unit_) -> Hashtbl.replace by_name u.uname u) units;
  let under : type a. string -> (unit -> a) -> a =
   fun name k ->
    match requires name with
    | Some r ->
        let ge, ne = Linear_bounds.facts_of_requires r in
        Linear_bounds.with_facts ~ge ~ne k
    | None -> k ()
  in
  let extents =
    List.map (fun (name, (s, r)) -> (name, under name (fun () -> (decide s, decide r)))) extents
  in
  (* a unit the compiler added: no `.qec` extent, its record bands at its formals *)
  let through (name : string) = not (List.mem_assoc name extents) in
  let ext_of (pair : Gexpr.idx * Gexpr.idx) (k : ckind) = match k with Syn -> fst pair | Rec -> snd pair in
  let frame_name (k : ckind) = match k with Syn -> syn_frame | Rec -> rec_frame in
  let bands = ref 0 and frames = ref 0 and through_bands = ref 0 and hosted = ref 0 in
  let program_hosts = ref false and unproved = ref [] in
  let fail where fmt = Printf.ksprintf (fun m -> unproved := (where ^ ": " ^ m) :: !unproved) fmt in
  (* the coefficient of [v] in [e], where [e] reads [v] only under sums, products by a number and
     subtractions that never truncate *)
  let coefficient (v : string) (e : Gexpr.idx) : int option =
    let rec linear_only (x : Gexpr.idx) =
      match x with
      | Gexpr.Lit _ | Gexpr.Var _ -> true
      | Gexpr.Add (a, b) -> linear_only a && linear_only b
      | Gexpr.Mul (Gexpr.Lit _, a) | Gexpr.Mul (a, Gexpr.Lit _) -> linear_only a
      | Gexpr.Sub (a, b) when Exact_forms.sub_is_exact a b -> linear_only a && linear_only b
      | x -> not (List.mem v (expr_vars x))
    in
    if not (linear_only e) then None
    else
      match try Some (Exact_forms.exact e) with _ -> None with
      | Some (terms, _) -> Some (match List.assoc_opt v terms with Some c -> c | None -> 0)
      | None -> None
  in
  (* innermost loop first: a bound of an inner range may read an outer binder.  [upper]: forms
     with a slack each, the value over the loops being at most each form less its slack (a loop
     that runs no trip has no value to bound): by `Gexpr.extremes` throughout, and by the linear
     route where a loop allows it *)
  let upper (loops : (string * Gexpr.idx * Gexpr.idx) list) ((e, slack) : Gexpr.idx * int) :
      (Gexpr.idx * int) list =
    let route ~linear =
      List.fold_left
        (fun acc (v, lo, hi) ->
          match acc with
          | None -> None
          | Some (e, _) when not (List.mem v (expr_vars e)) -> acc
          | Some (e, slack) -> (
              match if linear then coefficient v e else None with
              | Some c when c >= 0 -> Some (Gexpr.fold (Gexpr.subst_idx [ (v, hi) ] e), slack + c)
              | Some _ -> Some (Gexpr.fold (Gexpr.subst_idx [ (v, lo) ] e), slack)
              | None -> Option.map (fun (_, h) -> (Gexpr.fold h, slack)) (Gexpr.extremes ~v ~lo ~hi e)))
        (Some (Gexpr.fold e, slack))
        loops
    in
    match (route ~linear:false, route ~linear:true) with
    | Some x, Some y when x = y -> [ x ]
    | x, y -> List.filter_map Fun.id [ x; y ]
  in
  let uppers loops (tops : (Gexpr.idx * int) list) = List.concat_map (upper loops) tops in
  let lower (loops : (string * Gexpr.idx * Gexpr.idx) list) (e : Gexpr.idx) : Gexpr.idx option =
    List.fold_left
      (fun acc (v, lo, hi) ->
        match acc with
        | None -> None
        | Some e when not (List.mem v (expr_vars e)) -> acc
        | Some e -> (
            match coefficient v e with
            | Some c when c >= 0 -> Some (Gexpr.fold (Gexpr.subst_idx [ (v, lo) ] e))
            (* a negative coefficient: the last trip's value is above the value at the upper bound *)
            | Some _ -> Some (Gexpr.fold (Gexpr.subst_idx [ (v, hi) ] e))
            | None -> Option.map (fun (l, _) -> Gexpr.fold l) (Gexpr.extremes ~v ~lo ~hi e)))
      (Some (Gexpr.fold e))
      loops
  in
  (* one answer per pair of forms and unit (the facts in force are the unit's) *)
  let memo = Hashtbl.create 256 in
  let geq (big : Gexpr.idx) (small : Gexpr.idx) : bool =
    let key = (Gexpr.pp (Gexpr.fold big), Gexpr.pp (Gexpr.fold small)) in
    match Hashtbl.find_opt memo key with
    | Some r -> r
    | None ->
        let r =
          (try Polynomial_forms.geq big small with _ -> false)
          ||
          try
            Linear_bounds.provable_ge
              (Linear_facts.fsub (Linear_bounds.form_of big) (Linear_bounds.form_of small))
          with _ -> false
        in
        Hashtbl.replace memo key r;
        r
  in
  (* the end [tops] (forms and their slacks, any of which bounds it) at or below [limit] *)
  let inside (limit : Gexpr.idx) (tops : (Gexpr.idx * int) list) : bool =
    List.exists (fun (t, slack) -> geq (Gexpr.Add (limit, Gexpr.Lit slack)) t) tops
  in
  let show e = Gexpr.pp (Gexpr.fold e) in
  let show_top (tops : (Gexpr.idx * int) list) =
    match tops with
    | [] -> "(no bound over a loop)"
    | _ ->
        String.concat ", or "
          (List.map
             (fun (e, slack) -> if slack = 0 then show e else Printf.sprintf "%s less %d" (show e) slack)
             tops)
  in
  let op_bands loops (o : op) : ((string * Gexpr.idx * Gexpr.idx) list * band) list =
    match o with
    | Parity (v, n, _, bs, d, _) ->
        (* the family's bands move with the family binder over [0, n) *)
        (loops, d) :: List.map (fun b -> ((v, Gexpr.Lit 0, n) :: loops, b)) bs
    | Meas (_, _, r) -> [ (loops, r) ]
    | Premise (_, _, bs) -> List.map (fun b -> (loops, b)) bs
    | o -> List.map (fun b -> (loops, b)) (op_reads o)
  in
  let kinds_of (u : unit_) =
    fold_prog (fun acc -> function IDef (g, _, k) -> (g, k) :: acc | _ -> acc) [] u.ubody
  in
  let groups_of (e : Gexpr.idx) = List.filter (fun v -> base_var v <> None) (expr_vars e) in
  (* a band [lo, tops) inside one invented group of the unit, of the band's register: (b)'s *)
  let in_group where kinds loops (k : ckind) what (lo : Gexpr.idx) : bool =
    match groups_of lo with
    | [ var ] -> (
        let g = Option.get (base_var var) in
        if List.mem (frame_name k) (expr_vars lo) then (
          fail where "%s reads a `.qec` frame and an invented group" what;
          false)
        else if List.assoc_opt g kinds <> Some k then (
          fail where "%s is a %s band in the group `%s` of another register" what (ckind_pretty k) g;
          false)
        else
          match lower loops lo with
          | Some low when geq low (Gexpr.Var var) -> true
          | low ->
              fail where "%s (start %s) is not proved at or above the base of `%s`" what
                (match low with Some l -> show l | None -> "(no bound over a loop)")
                g;
              false)
    | _ ->
        fail where "%s reads two invented groups" what;
        false
  in
  (* A unit the compiler added: its bands over its formals *)
  let hulls :
      ( string,
        [ `Formal of ckind * string * int * int | `Shape of ckind * Gexpr.idx * (Gexpr.idx * int) list ] list
      )
      Hashtbl.t =
    Hashtbl.create 16
  in
  let active = Hashtbl.create 16 in
  let rec hull_of (name : string) =
    match Hashtbl.find_opt hulls name with
    | Some h -> h
    | None when Hashtbl.mem active name ->
        fail name "the unit is recursive";
        []
    | None ->
        Hashtbl.replace active name ();
        let formal = ref [] and shapes = ref [] in
        (match Hashtbl.find_opt by_name name with
        | None -> fail name "the unit is not among the units"
        | Some u ->
            let kinds = kinds_of u in
            let at_formal (e : Gexpr.idx) : (string * int) option =
              match try Some (Exact_forms.exact (Gexpr.fold e)) with _ -> None with
              | Some ([ (f, 1) ], c) when List.mem f u.uformals -> Some (f, c)
              | _ -> None
            in
            let closed e = List.for_all (fun v -> List.mem v u.uformals) (expr_vars e) in
            (* a band [lo, tops) under [loops], its end given as forms with slacks *)
            let one loops k what (lo : Gexpr.idx) (tops : (Gexpr.idx * int) list) =
              if groups_of lo <> [] then (if in_group name kinds loops k what lo then incr hosted)
              else
                match (lower loops lo, uppers loops tops) with
                | Some l, (_ :: _ as ts) -> (
                    let ends f =
                      List.filter_map
                        (fun (t, slack) ->
                          match at_formal t with Some (f', c) when f' = f -> Some (c - slack) | _ -> None)
                        ts
                    in
                    match at_formal l with
                    | Some (f, a) when ends f <> [] ->
                        let b = List.fold_left min max_int (ends f) in
                        let same, rest = List.partition (fun (k', f', _, _) -> k' = k && f' = f) !formal in
                        formal :=
                          List.fold_left
                            (fun (k, f, l, t) (_, _, l', t') -> (k, f, min l l', max t t'))
                            (k, f, a, b) same
                          :: rest
                    | _ ->
                        let ts = List.filter (fun (t, _) -> closed t) ts in
                        if closed l && ts <> [] then begin
                          let key = (k, show l, show_top ts) in
                          if not (List.mem_assoc key !shapes) then
                            shapes := (key, `Shape (k, l, ts)) :: !shapes
                        end
                        else
                          fail name "%s [%s, %s) is not over the unit's formals" what (show l) (show_top ts))
                | _ -> fail name "%s has no bound over a loop" what
            in
            let rec go loops (p : prog) =
              match p with
              | Skip | Def _ | IDef _ -> ()
              | Seq _ -> List.iter (go loops) (items p)
              | For (v, lo, hi, b) -> go ((v, lo, hi) :: loops) b
              | Guard (bs, b) | GuardNot (bs, b) ->
                  List.iter (fun x -> band loops x) bs;
                  go loops b
              | Cases (_, arms) -> List.iter (fun (_, b) -> go loops b) arms
              | Op o -> List.iter (fun (ls, x) -> band ls x) (op_bands loops o)
              | Call (callee, args) -> (
                  match Hashtbl.find_opt by_name callee with
                  | Some (c : unit_) when List.length c.uformals = List.length args ->
                      let env = List.combine c.uformals args in
                      if through callee then
                        List.iter
                          (function
                            | `Formal (k, f, a, b) ->
                                let base = List.assoc f env in
                                one loops k
                                  (Printf.sprintf "the %s band of `%s` at `%s`" (ckind_pretty k) callee f)
                                  (Gexpr.Add (base, Gexpr.Lit a))
                                  [ (Gexpr.Add (base, Gexpr.Lit b), 0) ]
                            | `Shape (k, lo, tops) ->
                                one loops k
                                  (Printf.sprintf "a %s band of `%s`" (ckind_pretty k) callee)
                                  (Gexpr.subst_idx env lo)
                                  (List.map (fun (t, s) -> (Gexpr.subst_idx env t, s)) tops))
                          (hull_of callee)
                      else
                        (* a gadget of the `.qec`: the frame it is handed is a band of this unit *)
                        List.iter
                          (fun (k : ckind) ->
                            match List.assoc_opt (frame_name k) env with
                            | None -> ()
                            | Some base ->
                                one loops k
                                  (Printf.sprintf "the %s frame handed to `%s`" (ckind_pretty k) callee)
                                  base
                                  [
                                    ( Gexpr.Add
                                        (base, Gexpr.subst_idx env (ext_of (List.assoc callee extents) k)),
                                      0 );
                                  ])
                          [ Syn; Rec ]
                  | _ -> fail name "the call of `%s` does not match a unit's formals" callee)
            and band loops (x : band) =
              match x with
              | BQ (k, lo, len) -> one loops k (band_pretty x) lo [ (Gexpr.Add (lo, len), 0) ]
              (* a round helper is built frame-local: its syndrome bits are at `cbase` plus the
                  band's base (Footprints.round_frame) *)
              | BA (Syn, lo, len) when round_helper name ->
                  one loops Syn (band_pretty x)
                    (Gexpr.Add (Gexpr.Var "cbase", lo))
                    [ (Gexpr.Add (Gexpr.Var "cbase", Gexpr.Add (lo, len)), 0) ]
              | BA _ -> fail name "an absolute band %s before allocation" (band_pretty x)
              | BI _ | BS _ -> ()
            in
            go [] u.ubody);
        Hashtbl.remove active name;
        let h = List.map (fun (k, f, a, b) -> `Formal (k, f, a, b)) !formal @ List.rev_map snd !shapes in
        Hashtbl.replace hulls name h;
        h
  in
  (* A unit of the `.qec` *)
  let unit_ (u : unit_) =
    let where = if u.uprogram then "program" else u.uname in
    Hashtbl.reset memo;
    under where @@ fun () ->
    let own = List.assoc where extents in
    let frame k = if List.mem (frame_name k) u.uformals then Gexpr.Var (frame_name k) else Gexpr.Lit 0 in
    let limit k = Gexpr.Add (frame k, ext_of own k) in
    let kinds = kinds_of u in
    (* a band [lo, tops) the unit names through a callee, in its `.qec` frame or in a group *)
    let placed loops (k : ckind) what (count : int ref) (lo : Gexpr.idx) (tops : (Gexpr.idx * int) list) =
      if groups_of lo <> [] then begin
        if in_group where kinds loops k what lo then (
          incr hosted;
          true)
        else false
      end
      else begin
        let ts = uppers loops tops in
        if inside (limit k) ts then (
          incr count;
          false)
        else (
          fail where "%s (end %s) is not proved inside the unit's extent %s" what (show_top ts)
            (show (limit k));
          false)
      end
    in
    let rec go loops (p : prog) =
      match p with
      | Skip | Def _ | IDef _ -> ()
      | Seq _ -> List.iter (go loops) (items p)
      | For (v, lo, hi, b) -> go ((v, lo, hi) :: loops) b
      | Guard (bs, b) | GuardNot (bs, b) ->
          List.iter (fun x -> band loops x) bs;
          go loops b
      | Cases (_, arms) -> List.iter (fun (_, b) -> go loops b) arms
      | Op o -> List.iter (fun (ls, x) -> band ls x) (op_bands loops o)
      | Call (name, args) -> (
          match Hashtbl.find_opt by_name name with
          | Some (c : unit_) when List.length c.uformals = List.length args ->
              let env = List.combine c.uformals args in
              if through name then
                List.iter
                  (function
                    | `Formal (k, f, a, b) ->
                        let base = List.assoc f env in
                        ignore
                          (placed loops k
                             (Printf.sprintf "the %s band of `%s` at `%s`" (ckind_pretty k) name f)
                             through_bands
                             (Gexpr.Add (base, Gexpr.Lit a))
                             [ (Gexpr.Add (base, Gexpr.Lit b), 0) ])
                    | `Shape (k, lo, tops) ->
                        ignore
                          (placed loops k
                             (Printf.sprintf "a %s band of `%s`" (ckind_pretty k) name)
                             through_bands (Gexpr.subst_idx env lo)
                             (List.map (fun (t, s) -> (Gexpr.subst_idx env t, s)) tops)))
                  (hull_of name)
              else
                List.iter
                  (fun (k : ckind) ->
                    match List.assoc_opt (frame_name k) env with
                    | None -> ()
                    | Some base ->
                        let in_a_group =
                          placed loops k
                            (Printf.sprintf "the %s frame handed to `%s`" (ckind_pretty k) name)
                            frames base
                            [
                              (Gexpr.Add (base, Gexpr.subst_idx env (ext_of (List.assoc name extents) k)), 0);
                            ]
                        in
                        if in_a_group && u.uprogram then program_hosts := true)
                  [ Syn; Rec ]
          | _ -> fail where "the call of `%s` does not match a unit's formals" name)
    and band loops (x : band) =
      match x with
      | BQ (k, lo, len) ->
          let ts = upper loops (Gexpr.Add (lo, len), 0) in
          if inside (ext_of own k) ts then incr bands
          else
            fail where "%s (end %s) is not proved inside the unit's extent %s" (band_pretty x) (show_top ts)
              (show (ext_of own k))
      | BA _ -> fail where "an absolute band %s before allocation" (band_pretty x)
      | BI _ | BS _ -> ()
    in
    go [] u.ubody
  in
  (* the compiler-added units first, under no unit's preconditions: their bands serve every caller *)
  List.iter (fun (u : unit_) -> if (not u.uprogram) && through u.uname then ignore (hull_of u.uname)) units;
  List.iter (fun (u : unit_) -> if u.uprogram || not (through u.uname) then unit_ u) units;
  {
    rf_bands = !bands;
    rf_frames = !frames;
    rf_through = !through_bands;
    rf_hosted = !hosted;
    rf_program_hosts = !program_hosts;
    rf_extents = extents;
    rf_unproved = List.rev !unproved;
  }

(* C4c after allocation, for the calls of one unit U (see above).  Every call hands its callee
   invented frames at or above U's own ([bases]: U's invented frame bases, syndrome then record:
   its frame formals, or for the program the extents its invented frames start at; a unit with no
   invented frame hands none on, which P5's formals show).  And where a callee's `.qec` frame is
   not handed inside U's `.qec` frame (it does not read U's `.qec` frame formal; for the program:
   [program_hosts], the program hands a `.qec` frame inside an invented group somewhere), the
   callee's invented frame is proved at or above the end of its `.qec` frame, with the callee's
   extent ([extents], presences decided) at the call's arguments.
   Returns the frames proved at or above the caller's, the hosted frames proved below their
   callee's invented frame, and what was not proved. *)
let frame_cursors ~(formals : string -> string list option)
    ~(extents : (string * (Gexpr.idx * Gexpr.idx)) list) ~(requires : string -> Requires.t option)
    ~(syn_frame : string) ~(rec_frame : string) ~(inv_syn : string) ~(inv_rec : string)
    ~(bases : Gexpr.idx * Gexpr.idx) ~(program_hosts : bool) (u : unit_) : int * int * string list =
  let where = if u.uprogram then "program" else u.uname in
  let proved = ref 0 and hosted = ref 0 and unproved = ref [] in
  let geq (big : Gexpr.idx) (small : Gexpr.idx) =
    (try Polynomial_forms.geq big small with _ -> false)
    ||
    try
      Linear_bounds.provable_ge (Linear_facts.fsub (Linear_bounds.form_of big) (Linear_bounds.form_of small))
    with _ -> false
  in
  let rec go (p : prog) =
    match p with
    | Seq _ -> List.iter go (items p)
    | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | Call (name, args) -> (
        match formals name with
        | Some fs when List.length fs = List.length args ->
            let env = List.combine fs args in
            List.iter
              (fun (qf, f, base, pick) ->
                match List.assoc_opt f env with
                | None -> ()
                | Some a -> (
                    if geq a base then incr proved
                    else
                      unproved :=
                        Printf.sprintf "%s: the call of `%s` passes `%s` = %s, not proved at or above %s"
                          where name f
                          (Gexpr.pp (Gexpr.fold a))
                          (Gexpr.pp (Gexpr.fold base))
                        :: !unproved;
                    match (List.assoc_opt qf env, List.assoc_opt name extents) with
                    | Some q, Some ext ->
                        let inside_own =
                          if u.uprogram then not program_hosts else List.mem qf (expr_vars q)
                        in
                        if not inside_own then begin
                          let top = Gexpr.Add (q, Gexpr.subst_idx env (pick ext)) in
                          if geq a top then incr hosted
                          else
                            unproved :=
                              Printf.sprintf
                                "%s: the call of `%s` hosts its `.qec` frame `%s` = %s outside this unit's; \
                                 its invented frame `%s` = %s is not proved at or above the frame's end %s"
                                where name qf
                                (Gexpr.pp (Gexpr.fold q))
                                f
                                (Gexpr.pp (Gexpr.fold a))
                                (Gexpr.pp (Gexpr.fold top))
                              :: !unproved
                        end
                    | Some _, None ->
                        unproved :=
                          Printf.sprintf "%s: `%s` takes a `.qec` frame and has no `.qec` extent" where name
                          :: !unproved
                    | None, _ -> ()))
              [ (syn_frame, inv_syn, fst bases, fst); (rec_frame, inv_rec, snd bases, snd) ]
        | _ -> ())
    | Skip | Op _ | Def _ | IDef _ -> ()
  in
  (match requires where with
  | Some r ->
      let ge, ne = Linear_bounds.facts_of_requires r in
      Linear_bounds.with_facts ~ge ~ne (fun () -> go u.ubody)
  | None -> go u.ubody);
  (!proved, !hosted, List.rev !unproved)

(* C4b: group bounds (obligation 3)

   Every element `QG (g, e)` a unit uses lies inside its group: the maximum of `e` over
   every enclosing loop's range is below the group's width.  Proved symbolically:
   `width - (max + 1)` must have an exact linear form with nonnegative coefficients
   and constant.  An index that cannot be proved in bounds is returned as an
   obligation (it is not silently accepted). *)
let group_bounds (u : unit_) : string list =
  let widths =
    first_bindings (fold_prog (fun acc -> function Def (g, w, _) -> (g, w) :: acc | _ -> acc) [] u.ubody)
  in
  let unproved = ref [] in
  let upper (loops : (string * Gexpr.idx * Gexpr.idx) list) (e : Gexpr.idx) : Gexpr.idx option =
    List.fold_left
      (fun acc (v, lo, hi) ->
        match acc with
        | None -> None
        | Some e when not (List.mem v (expr_vars e)) -> Some e
        | Some e -> (
            match Gexpr.extremes ~v ~lo ~hi e with Some (_, h) -> Some (Gexpr.fold h) | None -> None))
      (Some e) loops
  in
  let nonneg (e : Gexpr.idx) =
    let t, c = Exact_forms.exact (Gexpr.fold e) in
    c >= 0 && List.for_all (fun (v, k) -> k >= 0 && String.length v > 0 && v.[0] <> '(') t
  in
  (* One answer per (group, index, enclosing loops): expanded templates repeat
     the same element indices many times. *)
  let memo = Hashtbl.create 1024 in
  (* Linear route, loop by loop (innermost first): if the index is exactly linear
     in the binder v with coefficient c >= 0, then on a nonempty loop
     e(v) <= e(hi - 1) = e(hi) - c; with a negative coefficient e(v) <= e(lo).
     Summing the slacks, e + 1 <= w follows from e_k + 1 <= w + (sum of c),
     checked as a polynomial inequality (Polynomial_forms.geq).  No truncated
     subtraction is ever formed. *)
  let linear_route loops w e =
    let rec go e slack = function
      | [] -> Some (e, slack)
      | (v, lo, hi) :: rest ->
          if not (List.mem v (expr_vars e)) then go e slack rest
          else
            let t, _ = Exact_forms.exact (Gexpr.fold e) in
            (* v may occur only where Exact_forms.exact reads the index linearly *)
            let rec linear_only (x : Gexpr.idx) =
              match x with
              | Gexpr.Lit _ | Gexpr.Var _ -> true
              | Gexpr.Add (a, b) -> linear_only a && linear_only b
              | Gexpr.Mul (Gexpr.Lit _, a) | Gexpr.Mul (a, Gexpr.Lit _) -> linear_only a
              | Gexpr.Sub (a, b) when Exact_forms.sub_is_exact a b -> linear_only a && linear_only b
              | x -> not (List.mem v (expr_vars x))
            in
            if not (linear_only (Gexpr.fold e)) then None
            else
              let c = match List.assoc_opt v t with Some c -> c | None -> 0 in
              if c >= 0 then go (Gexpr.fold (Gexpr.subst_idx [ (v, hi) ] e)) (slack + c) rest
              else go (Gexpr.fold (Gexpr.subst_idx [ (v, lo) ] e)) slack rest
    in
    match go e 0 loops with
    | None -> false
    | Some (ek, slack) -> Polynomial_forms.geq (Gexpr.Add (w, Gexpr.Lit slack)) (Gexpr.Add (ek, Gexpr.Lit 1))
  in
  (* A presence loop `for p < 1 - (1 - (A - B))` runs only when B < A: an index e <= B of a
     group of width w >= A is in bounds inside it. *)
  let guarded loops w e =
    List.exists
      (fun (_, lo, hi) ->
        match (Gexpr.fold lo, Gexpr.fold hi) with
        | Gexpr.Lit 0, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Sub (a, b))) ->
            Polynomial_forms.geq b e && Polynomial_forms.geq w a
        | _ -> false)
      loops
  in
  (* Blocked: an index s * W + t, s a loop index over [0, S), of a group of width S * W, is in
     bounds when t < W is: s * W + t <= (S - 1) * W + W - 1.  Also (s + c) * W + t in a group of
     width at least (S + c) * W (`seam-rounds` names the next trip's cat). *)
  let rec terms (x : Gexpr.idx) = match x with Gexpr.Add (a, b) -> terms a @ terms b | x -> [ x ] in
  let rec blocked loops w e =
    let ts = terms (Gexpr.fold e) in
    List.exists
      (fun term ->
        let found v c bw =
          List.find_opt (fun (x, lo, _) -> x = v && Gexpr.fold lo = Gexpr.Lit 0) loops
          |> Option.map (fun (_, _, hi) -> (v, c, hi, bw))
        in
        let pick =
          match term with
          | Gexpr.Mul (Gexpr.Var v, bw) | Gexpr.Mul (bw, Gexpr.Var v) -> found v 0 bw
          | Gexpr.Mul (Gexpr.Add (Gexpr.Var v, Gexpr.Lit c), bw)
          | Gexpr.Mul (bw, Gexpr.Add (Gexpr.Var v, Gexpr.Lit c))
          | Gexpr.Mul (Gexpr.Add (Gexpr.Lit c, Gexpr.Var v), bw)
          | Gexpr.Mul (bw, Gexpr.Add (Gexpr.Lit c, Gexpr.Var v)) ->
              found v c bw
          | _ -> None
        in
        match pick with
        | Some (v, c, hi, bw)
          when (not (List.mem v (expr_vars bw)))
               && ((Polynomial_forms.equal (Gexpr.Mul (hi, bw)) w && c = 0)
                  || Polynomial_forms.geq w (Gexpr.Mul (Gexpr.Add (hi, Gexpr.Lit c), bw))) ->
            let rest = List.filter (fun t -> t != term) ts in
            let t = List.fold_left (fun acc x -> Gexpr.Add (acc, x)) (Gexpr.Lit 0) rest in
            let inner = List.filter (fun (x, _, _) -> x <> v) loops in
            (not (List.mem v (expr_vars t))) && proved inner bw t
        | _ -> false)
      ts
  (* Blocked at a literal block (the loop over the blocks unrolled): an index c * W + t, c a
     literal, of a group of width S * W, S a literal above c, is in bounds when t < W is:
     c * W + t <= (S - 1) * W + W - 1. *)
  and literal_block loops w e =
    let split =
      match Gexpr.fold w with
      | (Gexpr.Mul (Gexpr.Lit s, bw) | Gexpr.Mul (bw, Gexpr.Lit s)) when s >= 2 -> Some (s, bw)
      | _ -> None
    in
    match (split, Gexpr.fold e) with
    | Some (s, bw), Gexpr.Add (a, b) ->
        let at x t =
          List.exists
            (fun c -> Polynomial_forms.equal x (Gexpr.Mul (Gexpr.Lit c, bw)))
            (List.init (s - 1) (fun c -> c + 1))
          && proved loops bw t
        in
        at a b || at b a
    | _ -> false
  (* a loop bound min(a, b), written a - (a - b): both a and b bound the index *)
  and min_bound loops w e =
    List.exists
      (fun (v, lo, hi) ->
        match Gexpr.fold hi with
        | Gexpr.Sub (a, Gexpr.Sub (a', b)) when a = a' ->
            let with_hi h = List.map (fun ((x, _, _) as l) -> if x = v then (v, lo, h) else l) loops in
            proved (with_hi b) w e || proved (with_hi a) w e
        | _ -> false)
      loops
  (* A loop bound A - c (possibly one side of a min) has trips only when v + c < A: an index
     e <= v + c of a group of width w >= A is in bounds inside it. *)
  and sub_bound loops w e =
    List.exists
      (fun (v, _, hi) ->
        let sides =
          match Gexpr.fold hi with Gexpr.Sub (a, Gexpr.Sub (a', b)) when a = a' -> [ a; b ] | h -> [ h ]
        in
        List.exists
          (function
            | Gexpr.Sub (big, c) ->
                Polynomial_forms.geq (Gexpr.Add (Gexpr.Var v, c)) e && Polynomial_forms.geq w big
            | _ -> false)
          sides)
      loops
  and proved loops w e =
    linear_route loops w e || guarded loops w e || sub_bound loops w e || blocked loops w e
    || literal_block loops w e || min_bound loops w e
    ||
    match upper loops e with
    | None -> false
    | Some m -> (
        match (Gexpr.fold m, Gexpr.fold w) with
        | Gexpr.Lit a, Gexpr.Lit b -> a + 1 <= b
        | _ ->
            nonneg (Gexpr.Sub (w, Gexpr.Add (m, Gexpr.Lit 1)))
            && Polynomial_forms.equal
                 (Gexpr.Add (Gexpr.Sub (w, Gexpr.Add (m, Gexpr.Lit 1)), Gexpr.Add (m, Gexpr.Lit 1)))
                 w)
  in
  let check ctx loops q =
    match q with
    | QG (g, e) -> (
        match Hashtbl.find_opt widths g with
        | None -> ()
        | Some w ->
            let k = (g, e, ctx) in
            let ok =
              match Hashtbl.find_opt memo k with
              | Some r -> r
              | None ->
                  let r = proved loops w e in
                  Hashtbl.replace memo k r;
                  r
            in
            if not ok then
              unproved :=
                Printf.sprintf "%s: element %s of group %s (width %s) not proved in bounds" u.uname
                  (Gexpr.pp (Gexpr.fold e))
                  g
                  (Gexpr.pp (Gexpr.fold w))
                :: !unproved)
    | _ -> ()
  in
  (* ctx numbers the enclosing-loop context, the memo's third key *)
  let contexts = ref 0 in
  let rec go ctx loops = function
    | Skip | Def _ | IDef _ | Call _ -> ()
    | Seq _ as p -> List.iter (go ctx loops) (items p)
    | For (v, lo, hi, b) ->
        incr contexts;
        go !contexts ((v, lo, hi) :: loops) b
    | Guard (_, b) | GuardNot (_, b) -> go ctx loops b
    | Cases (_, alts) -> List.iter (fun (_, b) -> go ctx loops b) alts
    | Op o -> List.iter (check ctx loops) (op_qubits o)
  in
  go 0 [] u.ubody;
  List.sort_uniq compare !unproved
