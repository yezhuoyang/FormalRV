(* K6: the schedule only chooses times. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Scope_order

let c6_report = { ordered = 0; not_compared = 0; c6_open = [] }

let rec k6 ~(recursive : string -> bool) (where : string) (asc : prog) (listing : S.prog) : unit =
  let t0 = Unix.gettimeofday () in
  k6_scope ~recursive where asc listing;
  if k6_stats then k6_note 3 t0;
  let before = List.length c6_report.c6_open in
  let t1 = Unix.gettimeofday () in
  c6_order c6_report where asc listing;
  if k6_stats then begin
    k6_note 5 t1;
    Printf.eprintf "[k6 stats] %s: k6_scope %.1f s, c6_order %.1f s\n%!" where (t1 -. t0)
      (Unix.gettimeofday () -. t1)
  end;
  match c6_report.c6_open with
  | m :: _ when List.length c6_report.c6_open > before -> changed "%s" m
  | _ -> ()

and k6_scope ~(recursive : string -> bool) (where : string) (asc : prog) (listing : S.prog) : unit =
  let need : (string, int) Hashtbl.t = Hashtbl.create 64 in
  let bump t k d = Hashtbl.replace t k (d + Option.value ~default:0 (Hashtbl.find_opt t k)) in
  (* the ASC's operations and calls, and its control statements in order *)
  let controls = ref [] in
  let requests = ref [] in
  List.iter
    (fun it ->
      match it with
      | Skip -> ()
      | Op (ReqA (b, n, _)) -> requests := (b, n) :: !requests
      | Op o -> ( match asc_key o with Some k -> bump need k 1 | None -> ())
      | Call (n, args) -> bump need (call_key n args) 1
      | For _ | Guard _ | GuardNot _ | Cases _ -> controls := it :: !controls
      | Seq _ | Def _ | IDef _ -> changed "%s: an unplaced statement reached scheduling" where)
    (items asc);
  let controls = ref (List.rev !controls) in
  let have : (string, int) Hashtbl.t = Hashtbl.create 64 in
  (* an operation of symbolic width under a 0/1-trip loop: one occurrence, however many
     exclusive forms it is written in *)
  let wrapped : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let wrapped_op (p : S.prog) : string option =
    match p with
    | S.ForRange (v, lo, hi, _, S.Op o)
      when fold lo = Lit 0 && at_most_one lo hi && not (List.mem v (expr_vars o.S.at)) ->
        listing_key o
    | _ -> None
  in
  let plain_requests : (string, int) Hashtbl.t = Hashtbl.create 8 and batches = ref [] in
  let rec take (it : S.prog) =
    (k6_where :=
       match it with
       | S.Op _ -> "k6 take op"
       | S.ForRange _ -> "k6 take loop"
       | S.Case _ -> "k6 take dispatch"
       | S.Guard _ | S.GuardNot _ -> "k6 take guard"
       | S.Call _ -> "k6 take call"
       | _ -> "k6 take");
    match it with
    | S.Skip -> ()
    | S.Op { S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } ->
        bump plain_requests
          ("request:ancilla:" ^ ck site.S.sidx ^ ":"
          ^ (match site.S.shi with Some h -> ck h | None -> "")
          ^ "+" ^ ck n)
          1
    | S.Op o -> ( match listing_key o with Some k -> bump have k 1 | None -> ())
    | S.Call (n, args, _) ->
        (* a recursive unit is passed its span as a last argument *)
        let args = if recursive n then List.filteri (fun i _ -> i < List.length args - 1) args else args in
        bump have (call_key n args) 1
    | S.Seq _ -> List.iter take (s_items it)
    | S.ForRange (v, lo, hi, _, body) -> (
        match !controls with
        | For (v', lo', hi', b) :: rest when v = v' && same lo lo' && same hi hi' -> (
            controls := rest;
            (* a body that runs at most once runs where the count of its trips is 1: the scheduler can have
                read the count so, and a scope that differs is read again with it *)
            try k6_scope ~recursive where b body
            with Changed _ when fold lo = Lit 0 && expr_vars hi <> [] && at_most_one lo hi ->
              let once = Gexpr.replace ~part:(fold hi) ~by:(Lit 1) in
              k6_scope ~recursive where
                (Unit_rewrites.map_idx_prog (fun e -> once (fold e)) b)
                (S.map_indices (fun e -> once (fold e)) body))
        | _ when batch it <> None -> batches := Option.get (batch it) :: !batches
        (* an empty presence has no operation to keep in order, and `case-windows` and `frame-layers` place it
            without closing the segment before it *)
        | _
          when body = S.Skip
               && List.exists
                    (function For (v', lo', hi', Skip) -> v = v' && same lo lo' && same hi hi' | _ -> false)
                    !controls ->
            let rec drop = function
              | For (v', lo', hi', Skip) :: rest when v = v' && same lo lo' && same hi hi' -> rest
              | c :: rest -> c :: drop rest
              | [] -> []
            in
            controls := drop !controls
        | _ -> (
            match wrapped_op it with
            | Some k -> Hashtbl.replace wrapped k ()
            | None ->
                changed "%s: the listing has a loop over `%s` where the allocated program has none" where v))
    | S.Guard (bs, body) -> (
        match !controls with
        | Guard (bs', b) :: rest when List.map band_key bs = List.map bkey bs' ->
            controls := rest;
            k6_scope ~recursive where b body
        | _ -> changed "%s: the listing has a guard the allocated program does not have there" where)
    | S.GuardNot (bs, body) -> (
        match !controls with
        | GuardNot (bs', b) :: rest when List.map band_key bs = List.map bkey bs' ->
            controls := rest;
            k6_scope ~recursive where b body
        | _ -> changed "%s: the listing has a negated guard the allocated program does not have there" where)
    | S.Case (sel, arms) -> (
        match !controls with
        | Cases (sel', alts) :: rest when same sel sel' && List.map fst arms = List.map fst alts ->
            controls := rest;
            List.iter2 (fun (_, body) (_, b) -> k6_scope ~recursive where b body) arms alts
        | For (v1, l1, p1, b1) :: For (v2, l2, p2, b2) :: rest when fold l1 = Lit 0 && fold l2 = Lit 0 ->
            (* two exclusive presences `[x >= 1]` and `[x = 0]`, as a dispatch on `[x >= 1]` *)
            let pos, zero =
              match (presence p1, presence p2) with
              | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) -> ((v2, p2, b2), (v1, b1))
              | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) -> ((v1, p1, b1), (v2, b2))
              | _ ->
                  changed
                    "%s: the listing has a dispatch where the allocated program has two loops that are not \
                     exclusive presences"
                    where
            in
            let vp, pp_, bp = pos and vz, bz = zero in
            if not (same sel pp_) then
              changed "%s: a dispatch does not select on the presence its loops had" where;
            controls := rest;
            List.iter
              (fun (j, body) ->
                if j = 1 then k6_scope ~recursive where (Unit_rewrites.subst_prog [ (vp, Lit 0) ] bp) body
                else if j = 0 then
                  k6_scope ~recursive where (Unit_rewrites.subst_prog [ (vz, Lit 0) ] bz) body
                else changed "%s: a presence dispatch has an arm %d" where j)
              arms
        | _ -> changed "%s: the listing has a dispatch the allocated program does not have there" where)
  in
  List.iter take (s_items listing);
  k6_where := "k6 after take";
  if !controls <> [] then
    changed "%s: %d loops, guards or dispatches of the allocated program are missing from the listing" where
      (List.length !controls);
  (* every request of the allocated program: as one operation, or as its batches *)
  let t_req = Unix.gettimeofday () in
  k6_where := "k6 requests";
  Fun.protect ~finally:(fun () -> if k6_stats then k6_note 4 t_req) @@ fun () ->
  List.iter
    (fun (b, n) ->
      let k = request_key b n in
      match Hashtbl.find_opt plain_requests k with
      | Some c when c > 0 -> Hashtbl.replace plain_requests k (c - 1)
      | _ -> (
          match List.partition (batch_of b n) !batches with
          | _ :: more, rest -> batches := more @ rest
          | [], _ ->
              changed "%s: the request of %s ancillas at %s is not in the listing" where
                (pp (fold n))
                (pp (fold b))))
    (List.rev !requests);
  Hashtbl.iter
    (fun k c -> if c > 0 then changed "%s: the listing has `%s`, the allocated program does not" where k)
    plain_requests;
  if !batches <> [] then
    changed "%s: the listing has a batched request the allocated program does not have" where;
  Hashtbl.iter
    (fun k () ->
      if Hashtbl.mem have k then
        changed "%s: `%s` is in the listing both plainly and under a presence loop" where k;
      Hashtbl.replace have k 1)
    wrapped;
  (* A second reading, only where the plain keys disagree: the operations and calls of this scope
     whose keys are counted differently on the two sides are keyed again under the symbolic nest
     identity (`ck_nest`) and counted again.  Equal keys still denote equal naturals, so what
     differs after it is a real difference; a scope whose keys agree is never read twice, and an
     operation under a presence loop keeps its plain key *)
  let count t k = Option.value ~default:0 (Hashtbl.find_opt t k) in
  let odd : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  Hashtbl.iter (fun k n -> if count have k <> n then Hashtbl.replace odd k ()) need;
  Hashtbl.iter (fun k h -> if count need k <> h then Hashtbl.replace odd k ()) have;
  if Hashtbl.length odd > 0 then begin
    k6_where := "k6 nest keys";
    let nest = with_nest_keys in
    let rekey t k k' =
      if k' <> k then (
        bump t k (-1);
        bump t k' 1)
    in
    List.iter
      (fun it ->
        match it with
        | Op (ReqA _) -> ()
        | Op o -> (
            match asc_key o with
            | Some k when Hashtbl.mem odd k -> Option.iter (rekey need k) (nest (fun () -> asc_key o))
            | _ -> ())
        | Call (n, args) ->
            let k = call_key n args in
            if Hashtbl.mem odd k then rekey need k (nest (fun () -> call_key n args))
        | _ -> ())
      (items asc);
    List.iter
      (fun it ->
        match it with
        | S.Op { S.kind = S.RequestAncilla _; _ } -> ()
        | S.Op o -> (
            match listing_key o with
            | Some k when Hashtbl.mem odd k -> Option.iter (rekey have k) (nest (fun () -> listing_key o))
            | _ -> ())
        | S.Call (n, args, _) ->
            let args =
              if recursive n then List.filteri (fun i _ -> i < List.length args - 1) args else args
            in
            let k = call_key n args in
            if Hashtbl.mem odd k then rekey have k (nest (fun () -> call_key n args))
        | _ -> ())
      (s_items listing);
    let drop_zero t = Hashtbl.filter_map_inplace (fun _ c -> if c = 0 then None else Some c) t in
    drop_zero need;
    drop_zero have;
    k6_where := "k6 after nest keys"
  end;
  (* every key counted differently, both sides: a key the listing spells another way shows up as
     one missing and one extra *)
  let diffs = ref [] in
  Hashtbl.iter
    (fun k n ->
      let h = Option.value ~default:0 (Hashtbl.find_opt have k) in
      if h <> n then
        diffs := Printf.sprintf "the allocated program has `%s` %d time(s), the listing %d" k n h :: !diffs)
    need;
  Hashtbl.iter
    (fun k h ->
      if not (Hashtbl.mem need k) then
        diffs := Printf.sprintf "the listing has `%s` (%d), the allocated program does not" k h :: !diffs)
    have;
  match List.sort compare !diffs with [] -> () | ds -> changed "%s: %s" where (String.concat "; " ds)

let reset () =
  c6_report.ordered <- 0;
  c6_report.not_compared <- 0;
  c6_report.c6_open <- []
