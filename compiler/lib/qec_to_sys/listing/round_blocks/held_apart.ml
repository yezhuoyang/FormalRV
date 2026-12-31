(* A window a call names, against the operations that may give ancillas back (part (b) of the round-block check, L2b): each
   is apart from the window in space, or starts after the call's last end, or ends before the block's request starts, in
   the call's own trip of the loops they share and in every other trip of each of them. *)

open Gexpr
open Block_env
open Unit_facts
open Call_scopes
open Trip_ends
module S = Sys_ast

(* the window [b, b + n) a call names, under the facts around the call *)
type window = {
  u : Call_scopes.t;
  call : call;
  n : int;
  b : idx;
  text : string;
  facts : facts;
  ctx : Sysc_prove.ctx;
}

type request = { rframes : frame list; rat : idx } (* the request that opened the block of the window *)

type pair = {
  w : window;
  span : idx; (* the call's *)
  held : request;
  x : event;
  shared : frame list;
  cown : frame list;
  oown : frame list (* the scopes both have, the call's, the operation's *);
  own_ids : string;
}

let pair (w : window) (span : idx) (held : request) (x : event) : pair =
  let shared, cown, oown = split w.call.cframes x.eframes in
  (* a scope of the call's own that the window does not read and that surely runs (a loop of literal bounds, lo < hi) adds
     no fact a result can depend on *)
  let own_ids =
    frame_ids
      (List.filter
         (function
           | Loop (_, v, lo, hi, _) ->
               let runs = match (fold lo, fold hi) with Lit a, Lit z -> a < z | _ -> false in
               reads v w.b || not runs
           | _ -> true)
         cown)
  in
  { w; span; held; x; shared; cown; oown; own_ids }

let nothing (p : pair) = Lazy.force p.x.eranges = Some []
let kind (p : pair) = Block_goals.kind p.w.u.env.goals

(* the operation reads a binder of the call's own scopes that its own scopes do not bind: a free name the call's facts
   would capture *)
let captured { x; cown; _ } =
  let binders = List.filter_map (function Loop (_, v, _, _, _) -> Some v | _ -> None) in
  let own = binders x.eframes in
  match List.filter (fun v -> not (List.mem v own)) (binders cown) with
  | [] -> false
  | theirs -> (
      let reads e = List.exists (fun v -> reads v e) theirs in
      reads x.eat
      || (match x.edur with Some d -> reads d | None -> false)
      ||
      match Lazy.force x.eranges with
      | Some rs -> List.exists (fun (lo, len) -> reads lo || reads len) rs
      | None -> false)

(* Space, cached: every range of the operation (at the trip [on] puts it) apart from the window at [b'].  A range is above
   the window or below it, two goals of which one is asked for.  The side the operation was last proved on (the operation
   and the trip case; else the side of the attempt before) is put first: a goal that fails costs a search, one that holds
   does not, and the disjunction of the two has the same value in either order.  None: the quick attempt did not prove it
   and the deep one was not asked for. *)
let space (p : pair) case (ctx : Sysc_prove.ctx Lazy.t) lean (on : idx -> idx) (b' : idx) ~(deeply : bool) :
    bool option =
  let { u = { env; name; _ }; call; n; b; _ } = p.w in
  let goals = env.goals in
  let key =
    Printf.sprintf "%s|%s|%d|%s|%d|%s|%s|%s" name call.callee n (pp b) p.x.eid case (frame_ids p.shared)
      p.own_ids
  in
  let answer r =
    Hashtbl.replace env.apart key r;
    Some r
  in
  match (Hashtbl.find_opt env.apart key, Lazy.force p.x.eranges) with
  | Some r, _ -> Some r
  | None, None -> answer false
  | None, Some ranges ->
      let sides (lo, len) c =
        let lo = on lo and len = on len in
        [ (c, lo, Add (b', Lit n)); (c, b', Add (lo, len)) ]
      in
      let which = if case = "same" then "same" else "trip" in
      let quick range =
        let below = Option.value ~default:env.side_last (Hashtbl.find_opt env.side_of (p.x.eid, case)) in
        let gs = sides range (Lazy.force ctx) in
        match Block_goals.quick_which goals (if below then List.rev gs else gs) with
        | Some i ->
            let below = if i = 1 then not below else below in
            Hashtbl.replace env.side_of (p.x.eid, case) below;
            env.side_last <- below;
            true
        | None -> false
      in
      let tried = key ^ "|quick" in
      if
        (not (Hashtbl.mem env.apart tried))
        && kind p ("space quick " ^ which) (fun () -> List.for_all quick ranges)
      then answer true
      else begin
        (* the quick attempt failed: not tried again for this window *)
        Hashtbl.replace env.apart tried false;
        if not deeply then None
        else
          answer
            (kind p ("space deep " ^ which) (fun () ->
                 List.for_all
                   (fun range ->
                     Block_goals.deep goals (sides range) (Lazy.force ctx) lean
                     || Block_goals.any_geq goals (sides range goals.none))
                   ranges))
      end

let call_key (p : pair) = Printf.sprintf "c%d" p.w.call.cid
let event_key (p : pair) = Printf.sprintf "e%d" p.x.eid

let in_same_trip (p : pair) : bool =
  let { w = { u; call; b; facts; ctx = cctx; _ }; span; held; x; shared; cown; oown; _ } = p in
  let env = u.env in
  let goals = env.goals in
  exclusive cown oown || nothing p
  ||
  let names, renamed = rename env ~among:(expressions facts) oown in
  (* built when a goal is put to it: most operations are answered from `apart` or by the plain comparison of the bounded
     times *)
  let ctx = lazy (if renamed = [] then cctx else Block_goals.context goals (facts @ facts_of renamed)) in
  let s e = subst_idx names e in
  let xat = s x.eat in
  let call_end = fold (Add (Add (call.at, offset_max cown), span)) in
  let lean = lazy (Block_goals.context goals (facts_of (List.filter is_loop (call.cframes @ renamed)))) in
  let itself = x.eid = call.cid in
  (* after the call's last end, or over before the request starts *)
  let time c =
    if itself then []
    else
      (c, xat, call_end)
      ::
      (match x.edur with Some d -> [ (c, held.rat, Add (Add (xat, offset_max renamed), s d)) ] | None -> [])
  in
  (* the same, with the latest end over every trip of the scopes that are not shared (an end bounded over its loops, as C6
     bounds a span) *)
  let bounded c =
    if itself then []
    else
      let k = List.length shared in
      (match late u (call_key p) call.cframes k (Add (call.at, span)) with
      | Some e -> [ (c, xat, e) ]
      | None -> [])
      @
      match x.edur with
      | Some d -> (
          match late u (event_key p) x.eframes k (Add (x.eat, d)) with
          | Some e -> [ (c, held.rat, e) ]
          | None -> [])
      | None -> []
  in
  (* A disjunction, so its value does not depend on the order; the order is by what an attempt costs when it fails and how
     often it holds (Gidney2025 accx and GidneyEkera2021): the bounded times without search, the quick space attempt, the
     bounded times in the facts of the shared scopes alone (the ends read no other binder), space deeply, the bounded times
     in all the facts, and last the times themselves (their quick attempt held for no operation of either program and cost
     a search each). *)
  kind p "time bounded, plain" (fun () ->
      List.exists (fun (_, a, b) -> Block_goals.plain_ge goals a b) (bounded goals.none))
  ||
  match space p "same" ctx lean s b ~deeply:false with
  | Some true -> true
  | found ->
      kind p "time bounded, quick" (fun () -> Block_goals.quick goals (bounded (prefix_context u shared)))
      || (found = None && space p "same" ctx lean s b ~deeply:true = Some true)
      || kind p "time bounded, deep" (fun () -> Block_goals.any_geq goals (bounded (Lazy.force ctx)))
      || kind p "time quick" (fun () -> Block_goals.quick goals (time (Lazy.force ctx)))
      || kind p "time deep" (fun () -> Block_goals.deep goals time (Lazy.force ctx) lean)

(* The operation in a later or an earlier trip than the call's of a loop both are in: the loop's trip w for the earlier of
   the two, w + d (d >= 1) for the later; the scopes inside the loop are read at their own trips. *)
let in_other_trip (p : pair) (dir : [ `Later | `Earlier ]) lid v lo hi per : bool =
  let { w = { u; call; b; _ }; span; held; x; shared; cown; oown; _ } = p in
  let env = u.env and requires = u.requires in
  let goals = env.goals in
  let request_inside = List.exists (is_loop_at lid) held.rframes in
  (* in sequence: the earlier one ends within its trip's step *)
  let in_sequence () =
    kind p "trip in sequence" (fun () ->
        match dir with
        | `Later ->
            within_trip u (call_key p) call.cframes lid (Add (call.at, span)) (Block_goals.lower goals x.eat)
        | `Earlier -> (
            request_inside
            &&
            match x.edur with
            | Some d ->
                within_trip u (event_key p) x.eframes lid (Add (x.eat, d)) (Block_goals.lower goals held.rat)
            | None -> false))
  in
  (* `in_sequence ()` is already known to hold (the call, or the operation, was found to end within its trip's step for an
     operation before this one): the space attempt, which is put first below and costs a search when it fails, is not
     made.  The disjunction below has the same value. *)
  let in_sequence_known =
    match dir with
    | `Later -> within_trip_known u (call_key p) lid
    | `Earlier -> request_inside && x.edur <> None && within_trip_known u (event_key p) lid
  in
  nothing p || in_sequence_known
  ||
  let outer = before lid shared and here = from lid shared in
  let inner = List.tl here in
  (* the loop's two trips, new among the scopes and facts they join *)
  let around = expressions (facts_of outer @ requires) @ frame_exprs (here @ cown @ oown) in
  let w = made env (Printf.sprintf "rv_l2bw%d" lid) around in
  let d = made env (Printf.sprintf "rv_l2bd%d" lid) (Var w :: around) in
  let later = Add (Var w, Var d) in
  let vc, vr = match dir with `Later -> (Var w, later) | `Earlier -> (later, Var w) in
  let at_trip trip =
    let s = subst_idx [ (v, trip) ] in
    function
    | Loop (i, x, lo, hi, per) -> Loop (i, x, s lo, s hi, s per)
    | Arm (i, sel, k) -> Arm (i, s sel, k)
    | Guard _ as fr -> fr
  in
  (* the call's scopes inside the loop, at its trip; the operation's, at its trip, renamed apart *)
  let cin = List.map (at_trip vc) (inner @ cown) in
  let trips = [ (Var d, Lit 1); (Var w, lo); (hi, Add (later, Lit 1)) ] in
  let names, renamed =
    rename env
      ~among:(expressions (facts_of outer @ facts_of cin @ requires @ trips))
      (List.map (at_trip vr) (inner @ oown))
  in
  let sr e = subst_idx names (subst_idx [ (v, vr) ] e) and sc e = subst_idx [ (v, vc) ] e in
  let ctx =
    lazy (Block_goals.context goals (facts_of outer @ facts_of cin @ requires @ facts_of renamed @ trips))
  in
  let lean =
    lazy (Block_goals.context goals (facts_of (List.filter is_loop (outer @ cin @ renamed)) @ trips))
  in
  let offset x = if S.declared_step v per then None else Some (Mul (Sub (x, lo), per)) in
  let b' = sc b and xat = sr x.eat in
  let call_end =
    fold
      (Add
         ( Add
             ( Add
                 ( sc call.at,
                   match offset vc with
                   | Some o -> o
                   | None ->
                       Sum ("rv_l2bstep", Sub (hi, lo), subst_idx [ (v, Add (lo, Var "rv_l2bstep")) ] per) ),
               offset_max cin ),
           sc span ))
  in
  let start = fold (Add (Add (xat, Option.value ~default:(Lit 0) (offset vr)), offset_min renamed)) in
  let case = Printf.sprintf "%s%d" (match dir with `Later -> "+" | `Earlier -> "-") lid in
  (* the operation, in an earlier trip, is over before the request of the call's own trip starts (a request inside the
     loop: each trip has its own).  The times are compared as printed, so a part both read cancels (a unit whose times all
     start with one symbolic term), where `in_sequence` compares the operation's end with a literal bound of the request's
     start *)
  let before_request c =
    match (dir, x.edur, offset vc, offset vr) with
    | `Earlier, Some dx, Some oc, Some ox when request_inside ->
        let rq_in = List.map (at_trip vc) (List.tl (from lid held.rframes)) in
        [
          ( c,
            fold (Add (Add (sc held.rat, oc), offset_min rq_in)),
            fold (Add (Add (Add (xat, ox), offset_max renamed), sr dx)) );
        ]
    | _ -> []
  in
  let time c = (c, start, call_end) :: before_request c in
  match space p case ctx lean sr b' ~deeply:false with
  | Some true -> true
  | found ->
      in_sequence ()
      || kind p "trip time quick" (fun () -> Block_goals.quick goals (time (Lazy.force ctx)))
      || (found = None && space p case ctx lean sr b' ~deeply:true = Some true)
      || kind p "trip time deep" (fun () -> Block_goals.deep goals time (Lazy.force ctx) lean)

let trace (p : pair) =
  let scope = function
    | Loop (_, v, lo, hi, per) -> Printf.sprintf "%s in [%s,%s) every %s" v (pp lo) (pp hi) (pp per)
    | Arm (_, s, k) -> Printf.sprintf "case %s=%d" (pp s) k
    | Guard _ -> "guard"
  in
  Printf.eprintf "[l2b]   %s: %s (%s) may give back a qubit of the window while it is held\n%!" p.w.text
    p.x.ewhat
    (String.concat " / " (List.map scope p.x.eframes))

(* None when no operation of the unit gives back a qubit of the window while it is held; else the first that may *)
let disturbed_by (w : window) (span : idx) (held : request) : string option =
  List.find_map
    (fun (x : event) ->
      let p = pair w span held x in
      let bad case =
        if w.u.env.trace then trace p;
        Some (Printf.sprintf "%s (in %s)" x.ewhat case)
      in
      if captured p || not (in_same_trip p) then bad "the same trip"
      else
        List.find_map
          (function
            | Loop (lid, v, lo, hi, per) when not (Sysc_ir.at_most_one lo hi) ->
                if not (in_other_trip p `Later lid v lo hi per) then bad ("a later trip of the loop over " ^ v)
                else if not (in_other_trip p `Earlier lid v lo hi per) then
                  bad ("an earlier trip of the loop over " ^ v)
                else None
            | _ -> None)
          p.shared)
    w.u.events
