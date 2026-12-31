(* Facts a gadget's formals have at every call site.

   A gadget's wires are expressions over its formals (`q[base + w - (u + 1)]`); which family such a
   wire lies in is known only from what the callers pass.  The gadget's own `requires` need not say
   (`gQftMeasure` states `base + w <= top`, not that `base` starts in the cold register).  Here a
   small set of candidate facts about the formals that act as wire bases is tested at each call site
   of the gadget, and a candidate holding at every reachable site is a fact of the gadget:

     F.lo <= p        p <= F.hi        p + q <= F.hi        (F a family; p, q formals added together
                                                           in a wire or its bounded endpoint)
     endpoint + 1 <= F.hi                                 (declared globals and at least one formal)
     q <= p                                               (q subtracted in a wire from a sum naming p)
     m <= p                                               (m the least literal bound over the sites)

   Soundness.  A candidate is kept only if it is proved at every reachable call site, under the
   caller's own facts and the trip facts of the loops around the site; the gadget body runs only
   through those sites.  The facts steer the compiler's untrusted decisions (family membership), as
   the `requires` facts do; the verified side re-checks membership.  A gadget with no reachable call
   site gets none.

   Cost.  A site's proof of a candidate is made under the trip facts of the loops its actuals name
   alone and memoized by the gadget's source, so copies of one source share it; of the candidates
   bounding one expression by a family's limits the weakest is tried first, and when it fails the
   group is done.  FORMALRV_SITE_FACTS_LOG=1 prints each gadget's time, =2 its phases. *)
open Gexpr
open Qppm_ast
module D = Data_footprint

let table : (string, (idx * idx) list) Hashtbl.t = Hashtbl.create 16

(* the site proofs of a [compute]: (gadget, conclusion, actuals, loops, caller, caller's facts) *)
let proofs :
    ( string * (idx * idx) * idx list * (string * idx * idx) list * string option * (idx * idx) list,
      bool )
    Hashtbl.t =
  Hashtbl.create 4096

let facts_of (g : string) = Option.value ~default:[] (Hashtbl.find_opt table g)

(* [p] occurs in [e] only through additions, and as the minuend of a subtraction (a wire base):
   `base + w - (u + 1)`.  A formal under a product, a quotient, a power or a table read is no base. *)
let additive p e =
  let rec occurs = function
    | Var v -> v = p
    | Lit _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> occurs a || occurs b
    | Arr (_, x) | TableMax (_, x) -> occurs x
    | IfLt (a, b, x, y) -> occurs a || occurs b || occurs x || occurs y
    | RecBand _ | Sum _ -> true
  in
  let rec linear = function
    | Var _ | Lit _ -> true
    | Add (a, b) -> linear a && linear b
    | Sub (a, b) -> linear a && not (occurs b)
    | e -> not (occurs e)
  in
  occurs e && linear e

(* `--opt site-bounds`: the candidates below marked so (bounded endpoints, the bounded part of an
   unknown footprint, scaled and passed-on formals, proved-empty sites), the finite interval
   prover, and further rounds while the table changes.  Off, a round proposes and proves what it
   did before the option. *)
let wide () = !(Optional_passes.site_bounds.cell)

(* The ranges a site's interval reads: its loops', and for a caller's formal with literal bounds
   among the caller's facts (`38 <= j`, `j + 1 <= 133`), those: the GCD step's tr is
   min(77, 295 - (3000·j + 1000·t)/1413) at a group copy's site, at least 12 *)
let site_ranges facts binders =
  let loops = List.map (fun (v, lo, hi) -> (v, (lo, hi))) binders in
  let uppers =
    List.filter_map
      (function
        | Var v, Lit h -> Some (v, h + 1)
        | Add (Var v, Lit k), Lit h when h >= k -> Some (v, h - k + 1)
        | _ -> None)
      facts
  in
  let from_facts =
    List.filter_map
      (fun v ->
        if List.mem_assoc v loops then None
        else
          let hi = List.fold_left (fun m (w, h) -> if w = v then min m h else m) max_int uppers in
          let lo =
            List.fold_left
              (fun m fact -> match fact with Lit k, Var w when w = v -> max m k | _ -> m)
              0 facts
          in
          if lo < hi then Some (v, (Lit lo, Lit hi)) else None)
      (List.sort_uniq compare (List.map fst uppers))
  in
  loops @ from_facts

let round (fs : Code_layout.t) (file : qppm_file) : unit =
  let wide = wide () in
  let prove ~hyps a b =
    if wide then Code_layout.prove_le ~hyps ~monus:true ~finite:true a b
    else Nat_inequality.le ~hyps ~monus:true a b
  in
  let previous = Hashtbl.copy table in
  Hashtbl.reset table;
  (* A gadget decided in this round reads its facts of this round; another, the last round's.  The
     gadgets are decided callers first (below), so a fact reaches a chain of callees in one round. *)
  let decided = Hashtbl.create 64 in
  (Code_layout.site_facts :=
     fun g ->
       if Hashtbl.mem decided g then Option.value ~default:[] (Hashtbl.find_opt table g)
       else Option.value ~default:[] (Hashtbl.find_opt previous g));
  match file.prog_body with
  | None -> ()
  | Some _ -> (
      try
        let tb = D.table file.gadgets in
        let contexts =
          (match file.prog_body with Some b -> [ (None, D.events (Lower_desugar.desugar b)) ] | None -> [])
          @ List.map (fun g -> (Some g.gname, D.events (Lower_desugar.desugar g.gbody))) file.gadgets
        in
        let contexts = D.reachable_contexts tb file.prog_body contexts in
        let sites = Hashtbl.create 16 in
        List.iter
          (fun (ctx, evs) ->
            List.iter
              (function
                | D.Site (h, actuals, _, binders) when Hashtbl.mem tb.D.gadgets h ->
                    Hashtbl.replace sites h
                      ((ctx, actuals, binders) :: Option.value ~default:[] (Hashtbl.find_opt sites h))
                | _ -> ())
              evs)
          contexts;
        (* callers first: the reverse postorder of the calls from the program body, then the rest *)
        let calls = Hashtbl.create 64 in
        List.iter
          (fun (ctx, evs) ->
            List.iter
              (function
                | D.Site (h, _, _, _) when Hashtbl.mem tb.D.gadgets h -> Hashtbl.add calls ctx h | _ -> ())
              evs)
          contexts;
        let seen = Hashtbl.create 64 and order = ref [] in
        let rec visit ctx =
          List.iter
            (fun h ->
              if not (Hashtbl.mem seen h) then begin
                Hashtbl.replace seen h ();
                visit (Some h);
                order := h :: !order
              end)
            (List.rev (Hashtbl.find_all calls ctx))
        in
        visit None;
        let ordered =
          List.filter_map (fun h -> List.find_opt (fun (x : gadget) -> x.gname = h) file.gadgets) !order
          @ List.filter (fun (x : gadget) -> not (Hashtbl.mem seen x.gname)) file.gadgets
        in
        List.iter
          (fun (g : gadget) ->
            let t0 = Sys.time () in
            (match Hashtbl.find_opt sites g.gname with
            | None | Some [] -> ()
            | Some ss ->
                (* Keep single-base candidates tied to actual wires. Bounded endpoints
             propose pairs and upper bounds: base+i with i<n exposes base+(n-1).
             These are guesses, still proved at every site below; an endpoint
             never supplies a fact by itself. Reuse the footprint's binder
             elimination and omit endpoints whose expressions are unsupported. *)
                let own_events = D.events (Lower_desugar.desugar g.gbody) in
                let accesses =
                  List.sort_uniq compare
                    (List.filter_map
                       (function D.Access (w, binders) -> Some (w, binders) | _ -> None)
                       own_events)
                in
                (* Call-only wrappers have no direct Access events. Reuse their
             transitive footprint only to propose candidates: its bounds and
             largest-trip equations are not added to the hypothesis context.
             [plain] removes those private largest-trip names using h-1;
             the ordinary scope filter below still rejects any escaped name.
             One unbounded callee (a recursive lookup) makes the whole footprint
             unknown; its bounded part (`Data_footprint.bounded_part`) still
             proposes. *)
                let mark what =
                  if Sys.getenv_opt "FORMALRV_SITE_FACTS_LOG" = Some "2" then
                    Printf.eprintf "site-facts time: %s %s %.2f s\n%!" g.gname what (Sys.time () -. t0)
                in
                let transitive =
                  if (not wide) || accesses <> [] then []
                  else
                    let bounded = D.bounded_part tb g.gname in
                    (if Sys.getenv_opt "FORMALRV_SITE_FACTS_TRACE" = Some g.gname then
                       match D.footprint tb g.gname with
                       | D.Unknown why ->
                           Printf.eprintf
                             "site-facts candidates: %s footprint unknown (%s); %d terms from its bounded part\n\
                              %!"
                             g.gname why (List.length bounded)
                       | D.Known _ -> ());
                    List.filter_map
                      (fun term ->
                        try Some (term.Code_layout.tlo, Code_layout.plain term) with Refused _ -> None)
                      bounded
                in
                let wires = List.map fst accesses @ List.concat_map (fun (lo, hi) -> [ lo; hi ]) transitive in
                mark (Printf.sprintf "transitive (%d terms)" (List.length transitive));
                let endpoints =
                  List.filter_map
                    (fun (w, binders) ->
                      if (not wide) || binders = [] then None
                      else
                        try
                          Option.map
                            (fun term -> (Code_layout.plain term, List.map (fun (v, _, _) -> v) binders))
                            (Code_layout.term_of ~binders w)
                        with Refused _ -> None)
                    accesses
                  @ List.map (fun (_, hi) -> (hi, [])) transitive
                in
                let upper_endpoints =
                  List.sort_uniq compare
                    (List.filter_map
                       (fun (endpoint, locals) ->
                         try
                           let e = fold (Add (endpoint, Lit 1)) in
                           let names = List.sort_uniq compare (Qppm_scope.expr [] e) in
                           if
                             (not (List.exists (fun name -> List.mem name g.gparams) names))
                             || List.exists
                                  (fun name ->
                                    List.mem name locals || Code_layout.is_fresh name
                                    || not (List.mem name g.gparams || List.mem name file.params))
                                  names
                           then None
                           else Some (e, List.filter (fun name -> not (List.mem name g.gparams)) names)
                         with Refused _ -> None)
                       endpoints)
                in
                let bases e = List.filter (fun p -> additive p e) g.gparams in
                let singles = List.sort_uniq compare (List.concat_map bases wires) in
                (* A formal that is no wire base but scales one (`pnR + k*w3` in a call's actuals), or that the
             gadget passes on to a callee (`j` of `pnReverseRound`), is bounded by the range its callers
             pass: `k + 1 <= W3b`.  Proposed, for an actual that is a sum or difference
             of names and literals over a caller binder (`k`, `W3a-1-x`), from that binder's globals-only
             upper bound and from the actual's leading minuend; or from the caller's previous-round bound on
             a formal it passes on; or from a literal upper bound of the actual (`upper_bound`: the GCD
             step's register width `min(n + 2, …) <= n + 2`).  Like every candidate, proved at every site
             below. *)
                let scalars =
                  if not wide then []
                  else
                    let names e =
                      try Some (List.sort_uniq compare (Qppm_scope.expr [] e)) with Refused _ -> None
                    in
                    let keep_fold e = try fold e with Refused _ -> e in
                    let names_in v e = match names e with Some ns -> List.mem v ns | None -> false in
                    let rec unit_affine = function
                      | Var _ | Lit _ -> true
                      | Add (x, y) | Sub (x, y) -> unit_affine x && unit_affine y
                      | _ -> false
                    in
                    let rec minuend = function Sub (x, _) -> minuend x | e -> e in
                    (* a literal upper bound of an actual at its site: its interval over the site's loops, and of
               a conditional `g·a + (1 − g)·b` (`if x < y then a else b`, g = 1 − (1 − (y − x)) its 0/1
               guard) the larger of its arms' bounds, or for a minimum (a = x, b = y) the smaller *)
                    let rec upper_bound facts binders e =
                      match e with
                      | Add (Mul (g, a), Mul (Sub (Lit 1, g'), b)) when g = g' -> (
                          let minimum =
                            match g with Sub (Lit 1, Sub (Lit 1, Sub (y, x))) -> x = a && y = b | _ -> false
                          in
                          match (upper_bound facts binders a, upper_bound facts binders b) with
                          | Some p, Some q -> Some (if minimum then min p q else max p q)
                          | (Some p, None | None, Some p) when minimum -> Some p
                          | _ -> None)
                      | _ -> (
                          try Option.map snd (Code_layout.interval (site_ranges facts binders) e)
                          with Refused _ -> None)
                    in
                    let actuals_here =
                      List.concat_map (function D.Site (_, args, _, _) -> args | _ -> []) own_events
                    in
                    let in_wire_product p = List.exists (fun e -> names_in p e && not (additive p e)) wires in
                    let scaled =
                      List.filter
                        (fun p ->
                          (not (List.mem p singles))
                          && (List.exists (names_in p) actuals_here || in_wire_product p))
                        g.gparams
                    in
                    let global h =
                      match names h with
                      | Some ns ->
                          if
                            List.for_all
                              (fun name -> List.mem name file.params && not (List.mem name g.gparams))
                              ns
                          then Some ns
                          else None
                      | None -> None
                    in
                    List.sort_uniq compare
                      (List.concat_map
                         (fun (ctx, actuals, binders) ->
                           if List.length actuals <> List.length g.gparams then []
                           else
                             List.concat_map
                               (fun p ->
                                 let a = keep_fold (List.assoc p (List.combine g.gparams actuals)) in
                                 let over = List.filter (fun (v, _, _) -> names_in v a) binders in
                                 let from_binders =
                                   if over = [] || not (unit_affine a) then []
                                   else
                                     List.map (fun (_, _, hi) -> keep_fold hi) over
                                     @ match a with Sub _ -> [ minuend a ] | _ -> []
                                 in
                                 let from_caller =
                                   match (a, ctx) with
                                   | Var q, Some caller ->
                                       List.filter_map
                                         (function
                                           | Add (Var q', Lit 1), rhs when q' = q -> Some rhs | _ -> None)
                                         (Option.value ~default:[] (Hashtbl.find_opt previous caller))
                                   | _ -> []
                                 in
                                 List.filter_map
                                   (fun h -> Option.map (fun ns -> (p, h, ns)) (global h))
                                   (from_binders @ from_caller))
                               scaled)
                         ss)
                    (* a literal bound, for a formal a wire names (the GCD step's width D): one candidate, the
               largest bound, when every site has one *)
                    @ List.filter_map
                        (fun p ->
                          let bounds =
                            List.map
                              (fun (ctx, actuals, binders) ->
                                if List.length actuals <> List.length g.gparams then None
                                else
                                  upper_bound (Code_layout.facts_of_unit ctx) binders
                                    (List.assoc p (List.combine g.gparams actuals)))
                              ss
                          in
                          if bounds = [] || List.mem None bounds then None
                          else
                            Some (p, Lit (List.fold_left (fun m b -> max m (Option.get b)) 0 bounds + 1), []))
                        (List.filter (fun p -> List.exists (names_in p) wires) g.gparams)
                in
                (* A literal lower bound of a formal a wire or a call of the gadget names: the least over the
             sites, when every site has one above 0 (a copy called from one part of a loop cut at a family
             boundary, `Split_conditions.part_calls`: the GCD flag store's j >= 36).  At a site, the
             actual's interval over the site's loops, the smaller arm's of a conditional, or for a formal
             of the caller its proved lower bound.  Proved at every site below. *)
                mark (Printf.sprintf "scalars (%d)" (List.length scalars));
                let lowers =
                  if not wide then []
                  else
                    let names_in v e = try List.mem v (Qppm_scope.expr [] e) with Refused _ -> false in
                    let actuals_here =
                      List.concat_map (function D.Site (_, args, _, _) -> args | _ -> []) own_events
                    in
                    let rec lower_bound facts binders e =
                      match e with
                      | Add (Mul (g, a), Mul (Sub (Lit 1, g'), b)) when g = g' -> (
                          match (lower_bound facts binders a, lower_bound facts binders b) with
                          | Some p, Some q -> Some (min p q)
                          | _ -> None)
                      | Var q when not (List.exists (fun (v, _, _) -> v = q) binders) ->
                          List.fold_left
                            (fun m fact ->
                              match fact with
                              | Lit k, Var q' when q' = q -> Some (max k (Option.value ~default:k m))
                              | _ -> m)
                            None facts
                      | _ -> (
                          try Option.map fst (Code_layout.interval (site_ranges facts binders) e)
                          with Refused _ -> None)
                    in
                    List.filter_map
                      (fun p ->
                        let bounds =
                          List.map
                            (fun (ctx, actuals, binders) ->
                              if List.length actuals <> List.length g.gparams then None
                              else
                                lower_bound (Code_layout.facts_of_unit ctx) binders
                                  (List.assoc p (List.combine g.gparams actuals)))
                            ss
                        in
                        if bounds = [] || List.mem None bounds then None
                        else
                          match List.fold_left (fun m b -> min m (Option.get b)) max_int bounds with
                          | m when m > 0 -> Some (p, m)
                          | _ -> None)
                      (List.filter (fun p -> List.exists (names_in p) (wires @ actuals_here)) g.gparams)
                in
                (* A formal subtracted in a wire from a sum naming another (`D + uB - tr`, the GCD step's low
             end): `tr <= D`, without which the wire's low end is not known.  Proposed for each such
             pair, proved at every site below like the others. *)
                let relations =
                  if not wide then []
                  else
                    let rec subs = function
                      | Sub (x, Var q) -> (x, q) :: subs x
                      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
                          subs a @ subs b
                      | IfLt (a, b, x, y) -> subs a @ subs b @ subs x @ subs y
                      | Arr (_, x) | TableMax (_, x) -> subs x
                      | _ -> []
                    in
                    List.sort_uniq compare
                      (List.concat_map
                         (fun w ->
                           List.concat_map
                             (fun (x, q) ->
                               if not (List.mem q g.gparams) then []
                               else
                                 List.filter_map
                                   (fun p -> if p <> q && additive p x then Some (q, p) else None)
                                   g.gparams)
                             (subs w))
                         wires)
                in
                if singles = [] && upper_endpoints = [] && scalars = [] && relations = [] && lowers = [] then
                  ()
                else begin
                  let pairs =
                    List.sort_uniq compare
                      (List.concat_map
                         (fun e ->
                           let b = bases e in
                           List.concat_map
                             (fun p -> List.filter_map (fun q -> if p < q then Some (p, q) else None) b)
                             b)
                         (wires @ List.map fst endpoints))
                  in
                  mark (Printf.sprintf "lowers %d, relations %d" (List.length lowers) (List.length relations));
                  let candidates =
                    List.concat_map
                      (fun (f : Code_layout.family) ->
                        (if fold f.lo = Lit 0 then [] else List.map (fun p -> `Lo (f, p)) singles)
                        @ List.map (fun p -> `Hi1 (f, p)) singles
                        @ List.map (fun p -> `Hi1s (f, p)) singles
                        @ List.map (fun (p, q) -> `Hi2 (f, p, q)) pairs
                        @ List.map (fun (p, q) -> `Hi2s (f, p, q)) pairs
                        @ List.map (fun (e, globals) -> `HiEndpoint (f, e, globals)) upper_endpoints)
                      fs
                    @ List.map (fun (p, h, globals) -> `HiScalar (p, h, globals)) scalars
                    @ List.map (fun (q, p) -> `Rel (q, p)) relations
                    @ List.map (fun (p, m) -> `LoScalar (p, m)) lowers
                  in
                  let value p actuals = List.assoc p (List.combine g.gparams actuals) in
                  let conclusion = function
                    | `Lo (f, p) -> (f.Code_layout.lo, Var p)
                    | `Hi1 (f, p) -> (Var p, f.Code_layout.hi)
                    | `Hi1s (f, p) -> (Add (Var p, Lit 1), f.Code_layout.hi)
                    | `Hi2s (f, p, q) -> (Add (Add (Var p, Var q), Lit 1), f.Code_layout.hi)
                    | `Hi2 (f, p, q) -> (Add (Var p, Var q), f.Code_layout.hi)
                    | `HiEndpoint (f, e, _) -> (e, f.Code_layout.hi)
                    | `HiScalar (p, h, _) -> (Add (Var p, Lit 1), h)
                    | `Rel (q, p) -> (Var q, Var p)
                    | `LoScalar (p, m) -> (Lit m, Var p)
                  in
                  (* One proof per site, shared by its candidate queries. A literal
               empty trip supplies v+1<=0; proving 1<=0 with the existing
               arithmetic establishes vacuity without erasing the source loop
               or changing its record/port effects. Previous-round facts are
               the only inferred premises visible here. *)
                  let ss =
                    List.map
                      (fun (ctx, actuals, binders) ->
                        let facts = Code_layout.facts_of_unit ctx in
                        ( ctx,
                          actuals,
                          binders,
                          facts,
                          lazy
                            ((* Keep ordinary sites on their existing proof path. Literal
                   empty ranges are only an applicability test; the renamed
                   trip facts must still certify the contradiction below. *)
                             wide
                            && List.exists
                                 (fun (_, lo, hi) ->
                                   try
                                     match (fold lo, fold hi) with
                                     | Lit lo, Lit hi -> lo >= 0 && hi >= 0 && hi <= lo
                                     | _ -> false
                                   with Refused _ -> false)
                                 binders
                            && Code_layout.with_facts facts (fun () ->
                                   Code_layout.by_trip_facts ~binders (Lit 1) (fun ~hyps one ->
                                       Code_layout.prove_le ~hyps ~monus:true ~finite:true one (Lit 0)))) ))
                      ss
                  in
                  let tried = ref 0 and held = ref 0 in
                  let holds cand =
                    List.for_all
                      (fun (ctx, actuals, all_binders, facts, impossible) ->
                        (* A vacuous trip does not excuse malformed arity or a caller
                   local capturing an ambient read in an endpoint candidate. *)
                        let scope_ok =
                          match cand with
                          | `HiEndpoint (_, _, globals) | `HiScalar (_, _, globals) ->
                              let caller_formals =
                                Option.fold ~none:[]
                                  ~some:(fun name -> (Hashtbl.find tb.D.gadgets name).gparams)
                                  ctx
                              in
                              let locals = caller_formals @ List.map (fun (v, _, _) -> v) all_binders in
                              not (List.exists (fun name -> List.mem name locals) globals)
                          | _ -> true
                        in
                        if List.length actuals <> List.length g.gparams || not scope_ok then false
                        else
                          Lazy.force impossible
                          ||
                          (* the candidate reads the actuals of the formals it names and the trip facts of the
                   loops those name (with the loops their bounds name), and is proved under those
                   alone: so its proof is the same at every site, and every copy of the gadget's
                   source, that agree on them (the GCD group's parts on the bases they share), and
                   rests on no other loop's trip facts *)
                          let lo_c, hi_c = conclusion cand in
                          let named = List.filter (fun p -> mentions p lo_c || mentions p hi_c) g.gparams in
                          let read = List.map (fun p -> value p actuals) named in
                          let rec close bs =
                            let more =
                              List.filter
                                (fun ((v, _, _) as b) ->
                                  (not (List.mem b bs))
                                  && (List.exists (mentions v) read
                                     || List.exists (fun (_, l, h) -> mentions v l || mentions v h) bs))
                                all_binders
                            in
                            if more = [] then bs else close (bs @ more)
                          in
                          let binders = List.filter (fun b -> List.mem b (close [])) all_binders in
                          let key =
                            (Code_layout.origin_of g.gname, conclusion cand, read, binders, ctx, facts)
                          in
                          match Hashtbl.find_opt proofs key with
                          | Some proved -> proved
                          | None ->
                              let proved =
                                let proved =
                                  Code_layout.with_facts facts (fun () ->
                                      match cand with
                                      | `Lo ((f : Code_layout.family), p) ->
                                          Code_layout.by_trip_facts ~binders (value p actuals) (fun ~hyps w ->
                                              prove ~hyps f.lo w)
                                      | `Hi1 ((f : Code_layout.family), p) ->
                                          Code_layout.by_trip_facts ~binders (value p actuals) (fun ~hyps w ->
                                              prove ~hyps w f.hi)
                                      | `Hi1s ((f : Code_layout.family), p) ->
                                          Code_layout.by_trip_facts ~binders
                                            (Add (value p actuals, Lit 1))
                                            (fun ~hyps w -> prove ~hyps w f.hi)
                                      | `Hi2s ((f : Code_layout.family), p, q) ->
                                          Code_layout.by_trip_facts ~binders
                                            (Add (Add (value p actuals, value q actuals), Lit 1))
                                            (fun ~hyps w -> prove ~hyps w f.hi)
                                      | `Hi2 ((f : Code_layout.family), p, q) ->
                                          Code_layout.by_trip_facts ~binders
                                            (Add (value p actuals, value q actuals))
                                            (fun ~hyps w -> prove ~hyps w f.hi)
                                      | `HiEndpoint ((f : Code_layout.family), e, _) -> (
                                          try
                                            Code_layout.by_trip_facts ~binders
                                              (subst_idx (List.combine g.gparams actuals) e)
                                              (fun ~hyps w -> prove ~hyps w f.hi)
                                          with Refused _ -> false)
                                      | `HiScalar (p, h, _) -> (
                                          try
                                            Code_layout.by_trip_facts ~binders
                                              (Add (value p actuals, Lit 1))
                                              (fun ~hyps w -> prove ~hyps w h)
                                          with Refused _ -> false)
                                      | `LoScalar (p, m) -> (
                                          try
                                            Code_layout.by_trip_facts ~binders (value p actuals)
                                              (fun ~hyps w -> prove ~hyps (Lit m) w)
                                          with Refused _ -> false)
                                      | `Rel (q, p) -> (
                                          try
                                            Code_layout.by_trip_facts_rn ~binders (fun ~hyps ~rn ->
                                                prove ~hyps (rn (value q actuals)) (rn (value p actuals)))
                                          with Refused _ -> false))
                                in
                                (* Diagnostics observe the existing failed decision; they add no
                   facts and do not turn a refused bound into an assumption. *)
                                if (not proved) && Sys.getenv_opt "FORMALRV_SITE_FACTS_TRACE" = Some g.gname
                                then begin
                                  let lo, hi = conclusion cand in
                                  Printf.eprintf
                                    "site-facts unresolved: %s candidate %s <= %s; caller=%s; actuals=[%s]; \
                                     binders=[%s]\n\
                                     %!"
                                    g.gname (pp lo) (pp hi) (D.describe_context ctx)
                                    (String.concat "; " (List.map pp actuals))
                                    (String.concat "; "
                                       (List.map
                                          (fun (v, l, h) -> v ^ " in [" ^ pp l ^ "," ^ pp h ^ ")")
                                          binders))
                                end;
                                proved
                              in
                              Hashtbl.replace proofs key proved;
                              incr tried;
                              if proved then incr held;
                              proved)
                      ss
                  in
                  (* The candidates bounding one expression by numbers are tried strongest first (upper bounds
               ascending, lower bounds descending), and the first that holds ends the group: a weaker
               bound of the same expression follows from it (`p <= f.hi` for each of a layout's
               families).  The others are tried as they come. *)
                  let number e = match try fold e with Refused _ -> e with Lit n -> Some n | _ -> None in
                  let bounded cand =
                    let lo, hi = conclusion cand in
                    match (number hi, number lo) with
                    | Some n, _ -> Some (`Upper (try fold lo with Refused _ -> lo), n)
                    | None, Some n -> Some (`Lower (try fold hi with Refused _ -> hi), -n)
                    | None, None -> None
                  in
                  let groups = ref [] and others = ref [] in
                  List.iter
                    (fun cand ->
                      match bounded cand with
                      | Some (key, n) -> (
                          groups :=
                            match List.assoc_opt key !groups with
                            | Some cs -> (key, (cand, n) :: cs) :: List.remove_assoc key !groups
                            | None -> (key, [ (cand, n) ]) :: !groups)
                      | None -> others := cand :: !others)
                    candidates;
                  mark (Printf.sprintf "%d candidates, %d sites" (List.length candidates) (List.length ss));
                  (* The weakest of a group is tried first: when it fails every stronger one fails too (`e + 1
               <= 603` fails, so does `e + 1 <= 515`), one proof for a group of a layout's families *)
                  let strongest =
                    List.filter_map
                      (fun (_, cs) ->
                        let sorted = List.stable_sort (fun (_, a) (_, b) -> compare a b) (List.rev cs) in
                        let weakest = fst (List.nth sorted (List.length sorted - 1)) in
                        if not (holds weakest) then None
                        else
                          List.find_map
                            (fun (cand, _) -> if holds cand then Some (conclusion cand) else None)
                            sorted)
                      (List.rev !groups)
                  in
                  let kept =
                    List.filter_map
                      (fun cand -> if not (holds cand) then None else Some (conclusion cand))
                      (List.rev !others)
                    @ strongest
                  in
                  mark
                    (Printf.sprintf "%d site proofs, %d held, %d facts kept" !tried !held (List.length kept));
                  if Sys.getenv_opt "FORMALRV_SITE_FACTS_TRACE" = Some g.gname then
                    List.iter
                      (fun (lo, hi) ->
                        Printf.eprintf "site-facts kept: %s %s <= %s\n%!" g.gname (pp lo) (pp hi))
                      kept;
                  if kept <> [] then Hashtbl.replace table g.gname kept
                end);
            Hashtbl.replace decided g.gname ();
            if Sys.getenv_opt "FORMALRV_SITE_FACTS_LOG" = Some "1" then
              Printf.eprintf "site-facts: %s %.2f s, %d facts\n%!" g.gname
                (Sys.time () -. t0)
                (List.length (facts_of g.gname)))
          ordered;
        Code_layout.site_facts := facts_of
      with _ ->
        Hashtbl.reset table;
        Code_layout.site_facts := fun _ -> [])

(** Rounds, so that a gadget's sites can use the facts of their callers (proved at the callers' own sites,
    hence valid wherever the caller runs). *)
let compute (fs : Code_layout.t) (file : qppm_file) : unit =
  Hashtbl.reset table;
  Hashtbl.reset proofs;
  let snapshot () = List.sort compare (Hashtbl.fold (fun g facts acc -> (g, facts) :: acc) table []) in
  let before = ref [] in
  for _ = 1 to 3 do
    before := snapshot ();
    round fs file
  done;
  (* A bound proved in the last round may reach a callee one wrapper deeper (a range passed down
     `pnReverseRound -> pnReverseHalfA -> pnReverseStep` to a cascade, a base down the six wrappers of
     Beverland's runway adder).  Continue only while a round changes the table, at most six more; a
     table already stable after three rounds is unchanged. *)
  let extra = ref 0 in
  while wide () && !extra < 6 && snapshot () <> !before do
    before := snapshot ();
    round fs file;
    incr extra
  done

(** The largest literal value a formal takes over all reachable call sites of its gadget, when every site
    passes a closed literal; used to bound a count (a record count) that mentions a formal. *)
let formal_max (file : qppm_file) (g : string) (p : string) : int option =
  match file.prog_body with
  | None -> None
  | Some _ -> (
      try
        let tb = D.table file.gadgets in
        let contexts =
          (match file.prog_body with Some b -> [ (None, D.events (Lower_desugar.desugar b)) ] | None -> [])
          @ List.map
              (fun (h : gadget) -> (Some h.gname, D.events (Lower_desugar.desugar h.gbody)))
              file.gadgets
        in
        let contexts = D.reachable_contexts tb file.prog_body contexts in
        let gd = Hashtbl.find tb.D.gadgets g in
        let values =
          List.concat_map
            (fun (_, evs) ->
              List.filter_map
                (function
                  | D.Site (h, actuals, _, _) when h = g && List.length actuals = List.length gd.gparams ->
                      Some
                        (match fold (List.assoc p (List.combine gd.gparams actuals)) with
                        | Lit n -> Some n
                        | _ -> None)
                  | _ -> None)
                evs)
            contexts
        in
        if values = [] || List.exists (fun v -> v = None) values then None
        else Some (List.fold_left (fun m v -> max m (Option.get v)) 0 values)
      with _ -> None)
