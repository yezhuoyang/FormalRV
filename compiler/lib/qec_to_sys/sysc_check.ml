(* Stage checkers of the staged compiler (design section 6).  Each checker is
   independent of the pass that produced its input: it re-derives the
   judgement from the rules and refuses the compilation on any violation.

   C4  the system-call judgement ⊢wc (design 4.4), on VSC. *)

open Sysc_ir

exception Violation of string

let violation fmt = Printf.ksprintf (fun s -> raise (Violation s)) fmt

let key = Sysc_syscall.qubit_key

(* ---------------- C4: ⊢wc ---------------- *)

(* The live routes, each with the keys of its qubits, indexed by key and by the group of a key
   (its text before the first `:`, a group element's key being `g:index`), so that a gate's
   covering route, and the routes a request, a release or a new route ends, are found without
   scanning every live route (a round helper of a yoked LP code keeps thousands live at once:
   the list scans took 137 s of C4 per check of it, three checks per compile). *)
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
  { keys_of = IM.add id ks r.keys_of
  ; by_key = List.fold_left put r.by_key ks
  ; by_group = List.fold_left (fun m k -> match group_of_key k with Some g -> put m g | None -> m) r.by_group ks
  ; next = id + 1 }
let remove_routes (r : routes) (ids : IS.t) : routes =
  IS.fold (fun id r ->
    match IM.find_opt id r.keys_of with
    | None -> r
    | Some ks ->
        let drop m k = let s = IS.remove id (ids_of m k) in if IS.is_empty s then SM.remove k m else SM.add k s m in
        { r with keys_of = IM.remove id r.keys_of
               ; by_key = List.fold_left drop r.by_key ks
               ; by_group = List.fold_left (fun m k -> match group_of_key k with Some g -> drop m g | None -> m) r.by_group ks })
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

(* `local_rounds` (the code of the file; Sysc_expand.local_rounds): in a round helper, a
   two-qubit gate whose operands both lie in the helper's own patch extraction needs no
   route.  The set is derived here from the helper's name (its code and register) and its
   own definitions, not from P4: a data qubit whose index is exactly `dbase + i` with
   0 <= i < n of the helper's code, in the helper's block register (`data`, or the port
   register of a logical-ancilla helper), or an element of a group the helper defines and
   requests itself (live, as every operand must be).  Only when the helper's code is one
   planar patch (Sysc_expand.planar_patch, read from the code's declaration here): a helper
   of any other code keeps the route test on every gate.  And only when the helper's body has
   no route operation at all, read here: P4 gives a helper under the rule no route (all its
   two-qubit gates are check gates inside the patch), so a body with a route is a helper that
   keeps its routes, and then every gate of it needs one, whatever the caller passes. *)
let syscalls ?(local_rounds : Code.block option) (u : unit_) : unit =
  let kinds = first_bindings (defs_of u.ubody) in
  let has_route = fold_prog (fun acc -> function Op (Route _) -> true | _ -> acc) false u.ubody in
  let in_patch : qubit -> bool = match local_rounds, Sysc_expand.round_helper_info u.uname with
    | Some code, Some k when not has_route && Sysc_expand.planar_patch (Sysc_expand.helper_code code u.uname) ->
        let n = (Sysc_expand.helper_code code u.uname).Code.n in
        let site e = match Sysc_lin.exact (Gexpr.fold e) with
          | [ ("dbase", 1) ], i -> i >= 0 && i < n
          | _ -> false in
        (function
          | QG (g, _) -> Hashtbl.find_opt kinds g = Some GPhys
          | QD e -> not k.Sysc_expand.hport && site e
          | QP e -> k.Sysc_expand.hport && site e
          | QA _ -> false)
    | _ -> fun _ -> false in
  let records = fold_prog (fun acc -> function IDef (g, _, _) -> g :: acc | _ -> acc) [] u.ubody in
  let kind g = match Hashtbl.find_opt kinds g with
    | Some k -> k | None -> violation "%s: group `%s` is used but never defined" u.uname g in
  let where = u.uname in
  let is_live st q = match q with
    | QG (g, _) -> SS.mem g st.live_set
    | QD _ | QP _ -> true
    | QA _ -> violation "%s: an allocated qubit %s reached the system-call check" where (qubit_pretty q) in
  let need_live st what q =
    if not (is_live st q) then
      violation "%s: %s uses %s, which is not between its request and its release" where what (qubit_pretty q) in
  (* the routes with a key of one of the groups [gs] (a key `g:...`) end; for a group name with a
     `:` (none is), every route is read *)
  let kill st gs =
    let ids = List.fold_left (fun acc g ->
        if String.contains g ':' then
          IM.fold (fun id ks acc -> if List.exists (fun k -> String.length k > String.length g
              && String.sub k 0 (String.length g + 1) = g ^ ":") ks then IS.add id acc else acc) st.routes.keys_of acc
        else IS.union acc (ids_of st.routes.by_group g)) IS.empty gs in
    { st with routes = remove_routes st.routes ids } in
  let kill_keys st ks =
    { st with routes = remove_routes st.routes (List.fold_left (fun acc k -> IS.union acc (ids_of st.routes.by_key k)) IS.empty ks) } in
  let rec go st p = match p with
    | Skip | Def _ | IDef _ -> st
    | Seq _ as p -> List.fold_left go st (items p)
    | Op o -> op st o
    | For (_, _, _, b) | Guard (_, b) ->
        let st' = go { st with routes = no_routes } b in
        if not (SS.equal st'.live_set st.live_set) then
          violation "%s: a loop or guard body changes the live groups (entry {%s}, exit {%s})" where
            (String.concat "," st.live) (String.concat "," st'.live);
        { st with routes = no_routes }
    | Cases (_, alts) ->
        (* each alternative from the same state, with no live route; none may change
           the live groups, since which one runs is decided at run time *)
        List.iter (fun (j, b) ->
          let st' = go { st with routes = no_routes } b in
          if not (SS.equal st'.live_set st.live_set) then
            violation "%s: case alternative %d changes the live groups" where j) alts;
        { st with routes = no_routes }
    | Call (name, args) ->
        List.iter (fun v ->
          if Sysc_expand.is_base_var v && not (List.mem (Sysc_expand.group_of_base_var v) records) then
            let g = Sysc_expand.group_of_base_var v in
            match kind g with
            | GPhys -> if not (SS.mem g st.live_set) then
                violation "%s: call `%s` reads group `%s` outside its lifetime" where name g
            | GWork -> violation "%s: call `%s` receives factory workspace `%s`" where name g
            | GFrame -> ()) (List.concat_map expr_vars args);
        { st with routes = no_routes }
  and op st o = match o with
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
        need_live st g a; need_live st g b;
        let ka = key a and kb = key b in
        if ka = kb then violation "%s: %s acts on one qubit twice" where g;
        if not (in_patch a && in_patch b)
           && not (covers st.routes ka kb) then
          violation "%s: %s %s, %s has no live route covering both operands" where g
            (qubit_pretty a) (qubit_pretty b);
        st
    | Magic (_, out, work) ->
        List.iter (need_live st "request_magic output") out;
        let ws = List.sort_uniq compare (List.filter_map group_of work) in
        (match ws with
         | [ w ] ->
             if kind w <> GWork then violation "%s: magic workspace `%s` is not a workspace group" where w;
             if SS.mem w st.live_set then violation "%s: magic workspace `%s` acquired twice" where w;
             kill { st with live = w :: st.live; live_set = SS.add w st.live_set } [ w ]
         | [] when work = [] -> st
         | _ -> violation "%s: magic workspace must be one workspace group" where)
    | G1 _ | Meas _ | Frame _ | Rotate _ ->
        List.iter (need_live st (op_pretty o)) (op_qubits o); st
    | Decode _ | Parity _ -> st
    | ReqA _ | RelA _ -> violation "%s: an allocated request reached the system-call check" where in
  let final = go { live = []; live_set = SS.empty; routes = no_routes } u.ubody in
  if final.live <> [] then
    violation "%s: groups never released: %s" where (String.concat ", " final.live)

(* ---------------- C4b: group bounds (obligation 3) ----------------

   Every element `QG (g, e)` a unit uses lies inside its group: the maximum of `e` over
   every enclosing loop's range is below the group's width.  Proved symbolically:
   `width - (max + 1)` must have an exact linear form with nonnegative coefficients
   and constant.  An index that cannot be proved in bounds is returned as an
   obligation (it is not silently accepted). *)
let group_bounds (u : unit_) : string list =
  let widths = first_bindings (fold_prog (fun acc -> function Def (g, w, _) -> (g, w) :: acc | _ -> acc) [] u.ubody) in
  let unproved = ref [] in
  let upper (loops : (string * Gexpr.idx * Gexpr.idx) list) (e : Gexpr.idx) : Gexpr.idx option =
    List.fold_left (fun acc (v, lo, hi) -> match acc with
      | None -> None
      | Some e when not (List.mem v (expr_vars e)) -> Some e
      | Some e -> (match Gexpr.extremes ~v ~lo ~hi e with Some (_, h) -> Some (Gexpr.fold h) | None -> None))
      (Some e) loops in
  let nonneg (e : Gexpr.idx) =
    let t, c = Sysc_lin.exact (Gexpr.fold e) in
    c >= 0 && List.for_all (fun (v, k) -> k >= 0 && String.length v > 0 && v.[0] <> '(') t in
  (* One answer per (group, index, enclosing loops): expanded templates repeat
     the same element indices many times. *)
  let memo = Hashtbl.create 1024 in
  (* Linear route, loop by loop (innermost first): if the index is exactly linear
     in the binder v with coefficient c >= 0, then on a nonempty loop
     e(v) <= e(hi - 1) = e(hi) - c; with a negative coefficient e(v) <= e(lo).
     Summing the slacks, e + 1 <= w follows from e_k + 1 <= w + (sum of c),
     checked as a polynomial inequality (Sysc_lin.geq).  No truncated
     subtraction is ever formed. *)
  let linear_route loops w e =
    let rec go e slack = function
      | [] -> Some (e, slack)
      | (v, lo, hi) :: rest ->
          if not (List.mem v (expr_vars e)) then go e slack rest
          else
            let t, _ = Sysc_lin.exact (Gexpr.fold e) in
            (* v may occur only where Sysc_lin.exact reads the index linearly *)
            let rec linear_only (x : Gexpr.idx) = match x with
              | Gexpr.Lit _ | Gexpr.Var _ -> true
              | Gexpr.Add (a, b) -> linear_only a && linear_only b
              | Gexpr.Mul (Gexpr.Lit _, a) | Gexpr.Mul (a, Gexpr.Lit _) -> linear_only a
              | Gexpr.Sub (a, b) when Sysc_lin.sub_is_exact a b ->
                  linear_only a && linear_only b
              | x -> not (List.mem v (expr_vars x)) in
            if not (linear_only (Gexpr.fold e)) then None
            else
              let c = match List.assoc_opt v t with Some c -> c | None -> 0 in
              if c >= 0 then go (Gexpr.fold (Gexpr.subst_idx [ (v, hi) ] e)) (slack + c) rest
              else go (Gexpr.fold (Gexpr.subst_idx [ (v, lo) ] e)) slack rest in
    match go e 0 loops with
    | None -> false
    | Some (ek, slack) -> Sysc_lin.geq (Gexpr.Add (w, Gexpr.Lit slack)) (Gexpr.Add (ek, Gexpr.Lit 1)) in
  (* A presence loop `for p < 1 - (1 - (A - B))` runs only when B < A: an index e <= B of a
     group of width w >= A is in bounds inside it. *)
  let guarded loops w e =
    List.exists (fun (_, lo, hi) -> match Gexpr.fold lo, Gexpr.fold hi with
      | Gexpr.Lit 0, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Sub (Gexpr.Lit 1, Gexpr.Sub (a, b))) ->
          Sysc_lin.geq b e && Sysc_lin.geq w a
      | _ -> false) loops in
  (* Blocked: an index s * W + t, s a loop index over [0, S), of a group of width S * W, is in
     bounds when t < W is: s * W + t <= (S - 1) * W + W - 1. *)
  let rec terms (x : Gexpr.idx) = match x with
    | Gexpr.Add (a, b) -> terms a @ terms b | x -> [ x ] in
  let rec blocked loops w e =
    let ts = terms (Gexpr.fold e) in
    List.exists (fun term ->
      let pick = match term with
        | Gexpr.Mul (Gexpr.Var v, bw) | Gexpr.Mul (bw, Gexpr.Var v) ->
            List.find_opt (fun (x, lo, _) -> x = v && Gexpr.fold lo = Gexpr.Lit 0) loops
            |> Option.map (fun (_, _, hi) -> (v, hi, bw))
        | _ -> None in
      match pick with
      | Some (v, hi, bw) when not (List.mem v (expr_vars bw))
                              && Sysc_lin.equal (Gexpr.Mul (hi, bw)) w ->
          let rest = List.filter (fun t -> t != term) ts in
          let t = List.fold_left (fun acc x -> Gexpr.Add (acc, x)) (Gexpr.Lit 0) rest in
          let inner = List.filter (fun (x, _, _) -> x <> v) loops in
          not (List.mem v (expr_vars t)) && proved inner bw t
      | _ -> false) ts
  (* Blocked at a literal block (the loop over the blocks unrolled): an index c * W + t, c a
     literal, of a group of width S * W, S a literal above c, is in bounds when t < W is:
     c * W + t <= (S - 1) * W + W - 1. *)
  and literal_block loops w e =
    let split = match Gexpr.fold w with
      | Gexpr.Mul (Gexpr.Lit s, bw) | Gexpr.Mul (bw, Gexpr.Lit s) when s >= 2 -> Some (s, bw)
      | _ -> None in
    match split, Gexpr.fold e with
    | Some (s, bw), Gexpr.Add (a, b) ->
        let at x t = List.exists (fun c -> Sysc_lin.equal x (Gexpr.Mul (Gexpr.Lit c, bw))) (List.init (s - 1) (fun c -> c + 1))
                     && proved loops bw t in
        at a b || at b a
    | _ -> false
  (* a loop bound min(a, b), written a - (a - b): both a and b bound the index *)
  and min_bound loops w e =
    List.exists (fun (v, lo, hi) -> match Gexpr.fold hi with
      | Gexpr.Sub (a, Gexpr.Sub (a', b)) when a = a' ->
          let with_hi h = List.map (fun ((x, _, _) as l) -> if x = v then (v, lo, h) else l) loops in
          proved (with_hi b) w e || proved (with_hi a) w e
      | _ -> false) loops
  (* A loop bound A - c (possibly one side of a min) has trips only when v + c < A: an index
     e <= v + c of a group of width w >= A is in bounds inside it. *)
  and sub_bound loops w e =
    List.exists (fun (v, _, hi) ->
      let sides = match Gexpr.fold hi with
        | Gexpr.Sub (a, Gexpr.Sub (a', b)) when a = a' -> [ a; b ]
        | h -> [ h ] in
      List.exists (function
        | Gexpr.Sub (big, c) ->
            Sysc_lin.geq (Gexpr.Add (Gexpr.Var v, c)) e && Sysc_lin.geq w big
        | _ -> false) sides) loops
  and proved loops w e =
    linear_route loops w e || guarded loops w e || sub_bound loops w e || blocked loops w e
    || literal_block loops w e || min_bound loops w e ||
    match upper loops e with
    | None -> false
    | Some m ->
        match Gexpr.fold m, Gexpr.fold w with
        | Gexpr.Lit a, Gexpr.Lit b -> a + 1 <= b
        | _ -> nonneg (Gexpr.Sub (w, Gexpr.Add (m, Gexpr.Lit 1)))
               && Sysc_lin.equal (Gexpr.Add (Gexpr.Sub (w, Gexpr.Add (m, Gexpr.Lit 1)), Gexpr.Add (m, Gexpr.Lit 1))) w in
  let check ctx loops q = match q with
    | QG (g, e) -> (match Hashtbl.find_opt widths g with
        | None -> ()
        | Some w ->
            let k = (g, e, ctx) in
            let ok = match Hashtbl.find_opt memo k with
              | Some r -> r
              | None -> let r = proved loops w e in Hashtbl.replace memo k r; r in
            if not ok then
              unproved := Printf.sprintf "%s: element %s of group %s (width %s) not proved in bounds"
                  u.uname (Gexpr.pp (Gexpr.fold e)) g (Gexpr.pp (Gexpr.fold w)) :: !unproved)
    | _ -> () in
  (* ctx numbers the enclosing-loop context, the memo's third key *)
  let contexts = ref 0 in
  let rec go ctx loops = function
    | Skip | Def _ | IDef _ | Call _ -> ()
    | Seq _ as p -> List.iter (go ctx loops) (items p)
    | For (v, lo, hi, b) -> incr contexts; go !contexts ((v, lo, hi) :: loops) b
    | Guard (_, b) -> go ctx loops b
    | Cases (_, alts) -> List.iter (fun (_, b) -> go ctx loops b) alts
    | Op o -> List.iter (check ctx loops) (op_qubits o) in
  go 0 [] u.ubody;
  List.sort_uniq compare !unproved
