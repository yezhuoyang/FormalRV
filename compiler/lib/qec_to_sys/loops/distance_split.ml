(* A nest cut where the words that its trips call become empty (`distance-loops`). *)

open Gexpr
open Sysc_ir
open Unit_rewrites
open Presence_split

(* Optimization `distance-loops` (design 4.6a, S4).  A nest

     for olo <= t < ohi:   ... ; for lo <= v < t + k: B(t, v) ; ...

   whose inner trips call word walks at the distance `t + k - v + c` (a rotation of the inverse
   QFT: its word, hence its time and its ancillas, is a table value read at the distance) is
   rewritten so that the distance is the inner index.  With d the last distance at which a walk
   of B has a word (read from the walks' tables) and cut = max(olo, lo + d - k), the first outer
   index whose inner loop has at least d trips, and T = cut + t:

     for olo <= t < min(ohi, cut):   ... ; for lo <= v < t + k: B(t, v) ; ...        as it was
     for 0 <= t < ohi - cut:         ... ; for lo <= v < T + k - d: B(T, v)          far
                                           for 0 <= v < d: B(T, T + k - d + v) ; ... near

   The two outer loops run the same trips in the same order (olo <= cut, and the first ends
   where the second starts, or at ohi), and so do the far and the near loop (lo <= T + k - d
   where T >= cut): the program is the same for any d, which only decides the cost.  In the near
   loop the distance is `d + c - v`, free of the outer index: the loop's trip count, steps and
   offsets are the same at every outer trip, so a reader of the listing (the resource VM) takes
   the second outer loop as one range instead of one trip at a time.

   In the far loop a call of an empty walk is then written at the walk's first empty index: a
   walk is a unit whose body is one loop of `T[e]` trips; where e >= K at every trip of the far
   loop and every entry of the table T from K on is zero, `walk(e, ...)` and `walk(K, ...)` are
   both the loop of no trips.  The call stays (the listing still runs one walk per rotation of
   the .qec, which L2 counts), but its time and its ancillas no longer read a table at an index
   that changes with the trip.  (Textbook Shor's inverse QFT at n = 4096: 8,264,145 of its
   8,386,560 rotation pairs are such calls.)  K is an index of T; the original index can lie
   beyond T's length, where a reader of the listing refuses the read (the VM: TABLE_BOUNDS).
   The rewritten call does not read there: wherever the original listing is accepted the two
   are the same program, and the rewrite can only remove that refusal.  (In `qftInv` the
   refusal stays in fact: the gadget's header keeps the .qec's `tablemax(synthBits, n - 1 + 3)`,
   which the same reader refuses past the table, so the accepted valuations are the same.)

   Checked in the pass: the near loop's fact (the inner loop has at least d trips in the second
   outer loop) and each rewritten call's `e >= K` are decided by Sysc_lin and proved again by
   Sysc_prove (for a cut that is not a literal, see `cut_by_distance`); the work census of the cut nest equals the original's; the zeros are read from
   the table.  Nothing after P2 re-derives it (C2 ran before; K4-K6 compare from this pass's
   output on). *)
let distance_cuts = ref 0
let distance_refused = ref 0
let distance_empty_calls = ref 0

(* the units in which a nest was cut (the driver records them: a later pass may treat the
   loops that call such a unit) *)
let distance_units : string list ref = ref []

(* SYSC_DISTANCE_KEEP_FAR=1 (a control): the far loops keep their calls as they are, so the
   output is the cut alone *)
let keep_far () = Sys.getenv_opt "SYSC_DISTANCE_KEEP_FAR" = Some "1"

(* A word walk: a unit whose body is one loop of `T[f]` trips, f a formal and T a listing table.
   The position of f among the formals, and K: every entry of T from K on is zero (K is an
   index of T: a table whose last entry is not zero has no empty walk). *)
let walk_of (callee : string -> (string list * prog) option) (g : string) : (int * int) option =
  match callee g with
  | None -> None
  | Some (formals, body) -> (
      match items body with
      | [ For (_, Lit 0, Arr (t, Var f), _) ] -> (
          let rec pos i = function [] -> None | x :: r -> if x = f then Some i else pos (i + 1) r in
          match (Hashtbl.find_opt Sys_ast.listing_tables t, pos 0 formals) with
          | Some entries, Some k ->
              let last = ref (-1) in
              Array.iteri (fun i x -> if x <> 0 then last := i) entries;
              if !last + 1 < Array.length entries then Some (k, !last + 1) else None
          | _ -> None)
      | _ -> None)

(* The unit's carried preconditions as a context of the second prover. *)
(* An index as the linear expression it equals under the facts in force, when its exact form
   reads variables only: `(30 + t) - (t + v) + 2` is `32 - v` where v <= 29. *)
let linear_opt (e : idx) : idx option =
  let plain a = a <> "" && not (String.contains a '(') in
  match Linear_bounds.form_of e with
  | terms, c when List.for_all (fun (a, _) -> plain a) terms -> (
      let side sign =
        let ts =
          List.filter_map
            (fun (a, k) ->
              if k * sign > 0 then Some (if abs k = 1 then Var a else Mul (Lit (abs k), Var a)) else None)
            terms
        in
        let ts = if c * sign > 0 then ts @ [ Lit (abs c) ] else ts in
        match ts with [] -> None | x :: r -> Some (List.fold_left (fun acc y -> Add (acc, y)) x r)
      in
      match (side 1, side (-1)) with
      | None, None -> Some (Lit 0)
      | Some p, None -> Some (fold p)
      | Some p, Some n -> Some (fold (Sub (p, n)))
      | None, Some _ -> None)
  | _ -> None
  | exception _ -> None

let rec has_sub (e : idx) : bool =
  match e with
  | Sub _ -> true
  | Add (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> has_sub a || has_sub b
  | Arr (_, a) | TableMax (_, a) -> has_sub a
  | _ -> false

(* Every truncated subtraction that the facts make linear, written so. *)
let rec relinear (e : idx) : idx =
  if not (has_sub e) then e
  else
    match linear_opt e with
    | Some r -> r
    | None -> (
        match e with
        | Sub (a, b) -> fold (Sub (relinear a, relinear b))
        | Add (a, b) -> fold (Add (relinear a, relinear b))
        | Mul (a, b) -> fold (Mul (relinear a, relinear b))
        | Div (a, b) -> Div (relinear a, relinear b)
        | Mod (a, b) -> Mod (relinear a, relinear b)
        | Pow (a, b) -> Pow (relinear a, relinear b)
        | Arr (t, a) -> Arr (t, relinear a)
        | TableMax (t, a) -> TableMax (t, relinear a)
        | e -> e)

(* lo <= v <= hi - 1 as facts of Sysc_lin and as a context of Sysc_prove *)
let range_facts (v : string) (lo : idx) (hi : idx) : Linear_facts.form list =
  let f = Linear_bounds.form_of in
  [
    Linear_facts.fsub (f (Var v)) (f lo);
    Linear_facts.fadd (Linear_facts.fsub (Linear_bounds.below_form hi) (f (Var v))) ([], -1);
  ]

let range_ctx (v : string) (lo : idx) (hi : idx) : Sysc_prove.ctx =
  let c0 = Sysc_prove.empty () in
  let pv = Sysc_prove.poly c0 (Var v) in
  let ctx =
    Sysc_prove.extend
      (Sysc_prove.extend (pre_ctx ()) (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
      (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1))
  in
  match hi with
  | Sub (a, k) ->
      Sysc_prove.extend ctx
        (Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 (Add (Add (Var v, k), Lit 1))))
  | _ -> ctx

(* The last distance hi - v at which a walk called by the body has a word: over the calls of
   word walks whose counted formal is bound to `hi - v + c` (c a literal), the largest K - c - 1.
   None when the body holds no such call. *)
let inner_distance callee (v : string) (lo : idx) (hi : idx) (body : prog) : int option =
  let f = Linear_bounds.form_of in
  Linear_bounds.with_facts ~ge:(range_facts v lo hi) (fun () ->
      fold_prog
        (fun acc -> function
          | Call (g, args) -> (
              match walk_of callee g with
              | Some (k, zero_from) when k < List.length args -> (
                  match
                    try Some (Linear_facts.fsub (f (List.nth args k)) (Linear_facts.fsub (f hi) (f (Var v))))
                    with _ -> None
                  with
                  | Some ([], c) ->
                      let d = zero_from - c - 1 in
                      Some (match acc with Some x -> max x d | None -> d)
                  | _ -> acc)
              | _ -> acc)
          | _ -> acc)
        None body)

(* The body of a loop over [lo, hi) with every call of a walk that is empty at every trip
   written at the walk's first empty index; the calls rewritten. *)
let empty_walks_at_first callee (v : string) (lo : idx) (hi : idx) (body : prog) : prog * int =
  let f = Linear_bounds.form_of in
  let ctx = range_ctx v lo hi in
  let count = ref 0 in
  let rec go (p : prog) : prog =
    match p with
    | Call (g, args) -> (
        match walk_of callee g with
        | Some (k, zero_from) when k < List.length args ->
            let a = List.nth args k in
            if
              fold a <> Lit zero_from
              && (try Linear_bounds.provable_ge (Linear_facts.fsub (f a) ([], zero_from)) with _ -> false)
              && try Sysc_prove.geq ~ctx a (Lit zero_from) with _ -> false
            then (
              incr count;
              Call (g, List.mapi (fun i x -> if i = k then Lit zero_from else x) args))
            else p
        | _ -> p)
    | Seq _ -> seq_all (List.map go (items p))
    | Guard (bs, b) -> Guard (bs, go b)
    | GuardNot (bs, b) -> GuardNot (bs, go b)
    | p -> p
  in
  let body = Linear_bounds.with_facts ~ge:(range_facts v lo hi) (fun () -> go body) in
  (body, !count)

(* The inner loop `for lo <= v < hi: body` as its far and its near loop, where hi - lo >= d
   holds (the caller's fact, in force as facts of Sysc_lin): the trips below hi - d as they
   were, then the last d with the index counted from hi - d. *)
let cut_inner ~(tag : string) (v : string) (lo : idx) (hi : idx) (d : int) (body : prog) : prog * prog =
  let mentions e = List.mem v (expr_vars e) in
  let far_hi = match linear_opt (Sub (hi, Lit d)) with Some e -> e | None -> fold (Sub (hi, Lit d)) in
  let near_body =
    Linear_bounds.with_facts
      ~ge:[ ([ (v, -1) ], d - 1) ]
      (fun () ->
        map_idx_prog
          (fun e -> if mentions e then relinear e else e)
          (subst_prog [ (v, fold (Add (far_hi, Var v))) ] body))
  in
  let near_body =
    if defines body then rename_groups (fun g -> if defines_group g body then g ^ tag else g) near_body
    else near_body
  in
  (For (v, lo, far_hi, body), For (v, Lit 0, Lit d, near_body))

(* `distance-loops`, the depth form.  A loop whose trips call word walks at its own
   index plus a literal,

     for lo <= v < hi:  B(v)          with a walk called at `v + c`

   (a semi-classical inverse QFT written over the depths of its rotations, `Rz(q, d)` for
   1 <= d < j % n + 1), is cut where every such call is empty.  With b = K - c the least index
   from which the call `v + c` reaches its walk's first empty index K (the largest over the
   calls) and B = max(lo, b), a literal:

     for lo <= v < min(hi, B):  B(v)                                          near, as it was
     for min(hi, B) <= v < hi:  B(v), each walk empty at every trip written at K      far

   The two loops run the same trips in the same order for every hi, and meet at min(hi, B),
   the bound by which the listing's census (L2, `Work_census.range_pair`) joins two ranges of one
   loop.  Every far trip has v >= B (where hi <= B the far loop is empty), so a call is rewritten
   when its index is at least K over [B, hi).  In the far loop the calls no longer read the table
   at an index that moves with the trip: its trips are alike, and its span is its trip count
   times one trip.  Checked: each rewritten call's index (`empty_walks_at_first`: Sysc_lin and
   Sysc_prove), at least one call rewritten, and the work census of the two loops equal to the
   original's.  Counted in [depth_cuts]; a candidate not taken (B not a literal, a proof or the
   census) in [depth_refused]. *)
let depth_cuts = ref 0
let depth_refused = ref 0

(* The least index b from which every walk called at `v + c` is empty (b = K - c), over the
   body's calls; None when it calls none so. *)
let depth_bound callee (v : string) (body : prog) : int option =
  let f = Linear_bounds.form_of in
  fold_prog
    (fun acc -> function
      | Call (g, args) -> (
          match walk_of callee g with
          | Some (k, zero_from) when k < List.length args -> (
              match try Some (Linear_facts.fsub (f (List.nth args k)) (f (Var v))) with _ -> None with
              | Some ([], c) ->
                  let b = zero_from - c in
                  Some (match acc with Some x -> max x b | None -> b)
              | _ -> acc)
          | _ -> acc)
      | _ -> acc)
    None body

let cut_by_depth callee (v : string) (lo : idx) (hi : idx) (body : prog) : prog option =
  let mentions e = List.mem v (expr_vars e) in
  if mentions lo || mentions hi then None
  else
    match depth_bound callee v body with
    | None -> None
    | Some b -> (
        let bb = fold (Add (lo, Sub (Lit b, lo))) in
        (* max lo b *)
        let near_hi = fold (Sub (hi, Sub (hi, bb))) in
        (* min hi bb *)
        match (bb, fold (Sub (hi, bb))) with
        | _, Lit 0 -> None (* the far loop has no trip *)
        | Lit _, _ ->
            let n = !depth_cuts + 1 in
            let far_body =
              if defines body then
                rename_groups
                  (fun g -> if defines_group g body then Printf.sprintf "%s#depth%d" g n else g)
                  body
              else body
            in
            let near = For (v, lo, near_hi, body) in
            if not (same_census (For (v, lo, hi, body)) (seq_all [ near; For (v, near_hi, hi, far_body) ]))
            then (
              incr depth_refused;
              None)
            else
              let fbody, rewritten = empty_walks_at_first callee v bb hi far_body in
              if rewritten = 0 || keep_far () then (
                incr depth_refused;
                None)
              else begin
                incr depth_cuts;
                distance_empty_calls := !distance_empty_calls + rewritten;
                Some (seq_all [ near; For (v, near_hi, hi, fbody) ])
              end
        | _ ->
            incr depth_refused;
            None)

let rec distance_loops (callee : string -> (string list * prog) option) (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map (distance_loops callee) (items p)))
  | For (t, olo, ohi, obody) -> (
      let obody = distance_loops callee obody in
      match cut_by_distance callee t olo ohi obody with
      | Some q -> q
      | None -> (
          match cut_by_depth callee t olo ohi obody with Some q -> q | None -> For (t, olo, ohi, obody)))
  | Guard (bs, body) -> Guard (bs, distance_loops callee body)
  | GuardNot (bs, body) -> GuardNot (bs, distance_loops callee body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, distance_loops callee a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

and cut_by_distance callee (t : string) (olo : idx) (ohi : idx) (obody : prog) : prog option =
  let mentions x e = List.mem x (expr_vars e) in
  let f = Linear_bounds.form_of in
  let its = items obody in
  (* an inner loop over [lo, t + k), lo and k free of both indices, with a distance d >= 1 *)
  let candidate (it : prog) =
    match it with
    | For (v, lo, hi, body)
      when v <> t && (not (mentions v lo)) && (not (mentions v hi)) && (not (mentions t lo)) && mentions t hi
      -> (
        let k = fold (subst_idx [ (t, Lit 0) ] hi) in
        match try Some (Linear_facts.fsub (f hi) (Linear_facts.fadd (f (Var t)) (f k))) with _ -> None with
        | Some ([], 0) -> (
            match inner_distance callee v lo hi body with
            | Some d when d >= 1 -> Some (v, lo, hi, k, body, d)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match List.filter_map (fun it -> Option.map (fun c -> (it, c)) (candidate it)) its with
  | [ (inner, (v, lo, hi, k, body, d)) ] when (not (mentions t olo)) && not (mentions t ohi) ->
      let cut = fold (Add (olo, Sub (fold (Sub (Add (lo, Lit d), k)), olo))) in
      (* max olo (lo + d - k) *)
      let first_hi = fold (Sub (ohi, Sub (ohi, cut))) in
      (* min ohi cut *)
      let shifted = fold (Add (cut, Var t)) in
      let shift = subst_prog [ (t, shifted) ] in
      let hi' = fold (subst_idx [ (t, shifted) ] hi) in
      (* the inner loop has at least d trips at every trip of the second outer loop: proved by
         Sysc_prove, and decided again by Sysc_lin.  Where the cut is itself a truncated
         subtraction (lo or k not literal: a window `for w*(i0/w) <= v < t + i0`) Sysc_lin reads it
         as an atom and cannot decide; the second look is then that no sampled valuation
         violates the bound (as `presence-split` takes a breakpoint `a - k`), and the proved
         bound is given to Sysc_lin as a fact for the rest, which reads exact forms. *)
      let need = try Some (Linear_facts.fsub (f hi') (Linear_facts.fadd (f lo) ([], d))) with _ -> None in
      let by_lin =
        match need with Some g -> ( try Linear_bounds.provable_ge g with _ -> false) | None -> false
      in
      let enough =
        (try Sysc_prove.geq ~ctx:(pre_ctx ()) hi' (Add (lo, Lit d)) with _ -> false)
        && (by_lin || Sysc_prove.sample_violation hi' (Add (lo, Lit d)) = None)
      in
      let under_need (k : unit -> prog option) : prog option =
        match need with Some g when not by_lin -> Linear_bounds.with_facts ~ge:[ g ] k | _ -> k ()
      in
      if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
        Printf.eprintf
          "[distance] loop %s in [%s, %s) over %s in [%s, %s): distance %d, cut at %s, at least %d inner \
           trips after it %b\n\
           %!"
          v (pp lo) (pp hi) t (pp olo) (pp ohi) d (pp cut) d enough;
      if not enough then (
        incr distance_refused;
        None)
      else
        under_need @@ fun () ->
        begin
          let n = !distance_cuts + 1 in
          let far, near = cut_inner ~tag:(Printf.sprintf "#near%d" n) v lo hi' d (shift body) in
          let second (far : prog) =
            let b =
              seq_all (List.concat_map (fun it -> if it == inner then [ far; near ] else [ shift it ]) its)
            in
            let b =
              if defines obody then
                rename_groups (fun g -> if defines_group g obody then Printf.sprintf "%s#dist%d" g n else g) b
              else b
            in
            For (t, Lit 0, fold (Sub (ohi, cut)), b)
          in
          let first = For (t, olo, first_hi, obody) in
          (* the translation check: the same work before and after the cut *)
          if not (same_census (For (t, olo, ohi, obody)) (seq_all [ first; second far ])) then (
            incr distance_refused;
            None)
          else begin
            incr distance_cuts;
            let far =
              if keep_far () then far
              else
                match far with
                | For (_, flo, fhi, fbody) ->
                    let b, rewritten = empty_walks_at_first callee v flo fhi fbody in
                    distance_empty_calls := !distance_empty_calls + rewritten;
                    For (v, flo, fhi, b)
                | _ -> far
            in
            Some (seq_all [ first; second far ])
          end
        end
  | _ -> None

let reset () =
  distance_cuts := 0;
  distance_refused := 0;
  depth_cuts := 0;
  depth_refused := 0;
  distance_empty_calls := 0;
  distance_units := []
