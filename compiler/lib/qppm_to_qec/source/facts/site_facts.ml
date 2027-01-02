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
   group is done. *)
open Gexpr
open Qppm_ast
module D = Data_footprint

let table : (string, (idx * idx) list) Hashtbl.t = Hashtbl.create 16
let facts_in table g = Option.value ~default:[] (Hashtbl.find_opt table g)
let facts_of (g : string) = facts_in table g

(* `--opt site-bounds`: the candidates over ranges and last values, the calls that never run, the finite
   interval prover, and further rounds while the table changes. *)
let wide () = !(Optional_passes.site_bounds.cell)
let number e = match try fold e with Refused _ -> e with Lit n -> Some n | _ -> None

(* The expression that a candidate bounds by a number, and the number so that a smaller one is a stronger
   claim. *)
let numeric (c : Fact_candidates.t) =
  let folded e = try fold e with Refused _ -> e in
  match (number c.high, number c.low) with
  | Some n, _ -> Some (`Upper (folded c.low), n)
  | None, Some n -> Some (`Lower (folded c.high), -n)
  | None, None -> None

(* The candidates that bound one expression by numbers, as a list each, and the others. *)
let grouped candidates =
  let groups, others =
    List.fold_left
      (fun (groups, others) c ->
        match numeric c with
        | Some (key, n) ->
            let same = Option.value ~default:[] (List.assoc_opt key groups) in
            ((key, (c, n) :: same) :: List.remove_assoc key groups, others)
        | None -> (groups, c :: others))
      ([], []) candidates
  in
  (List.rev_map (fun (_, same) -> List.rev same) groups, List.rev others)

(* The strongest candidate of a group that holds; the weaker ones follow from it (`p <= f.hi` for each family of
   a layout). The weakest is tried first: when it fails, they all do. *)
let strongest holds group =
  let ascending = List.stable_sort (fun (_, a) (_, b) -> compare a b) group in
  let weakest = fst (List.nth ascending (List.length ascending - 1)) in
  if holds weakest then List.find_opt holds (List.map fst ascending) else None

let kept holds candidates =
  let groups, others = grouped candidates in
  List.map
    (fun (c : Fact_candidates.t) -> (c.low, c.high))
    (List.filter holds others @ List.filter_map (strongest holds) groups)

let round (layout : Code_layout.t) (file : qppm_file) : unit =
  let wide = wide () in
  let previous = Hashtbl.copy table in
  Hashtbl.reset table;
  (* A gadget decided in this round has its facts of this round, another those of the last one. Callers are
     decided first, so a fact reaches a chain of callees in one round. *)
  let decided = Hashtbl.create 64 in
  (Code_layout.site_facts := fun g -> facts_in (if Hashtbl.mem decided g then table else previous) g);
  let decide tables sites (g : gadget) =
    (match Hashtbl.find_all sites g.gname with
    | [] -> ()
    | calls -> (
        let uses = Formal_uses.of_gadget ~wide tables file g in
        let caller_facts = facts_in previous in
        match Fact_candidates.all ~wide ~caller_facts layout file g uses calls with
        | [] -> ()
        | candidates -> (
            let calls = List.map (Site_proofs.prepare ~wide) calls in
            match kept (Site_proofs.holds ~wide tables g calls) candidates with
            | [] -> ()
            | facts -> Hashtbl.replace table g.gname facts)));
    Hashtbl.replace decided g.gname ()
  in
  if Option.is_some file.prog_body then (
    try
      let tables = D.table file.gadgets in
      let sites, callees = Site_calls.index tables (Site_calls.contexts tables file) in
      List.iter (decide tables sites) (Site_calls.callers_first callees file.gadgets);
      Code_layout.site_facts := facts_of
    with _ ->
      Hashtbl.reset table;
      Code_layout.site_facts := fun _ -> [])

(** Rounds, so that a gadget's sites can use the facts of their callers (proved at the callers' own sites,
    hence valid wherever the caller runs). *)
let compute (layout : Code_layout.t) (file : qppm_file) : unit =
  Hashtbl.reset table;
  Site_proofs.reset ();
  let snapshot () = List.sort compare (Hashtbl.fold (fun g facts acc -> (g, facts) :: acc) table []) in
  let before = ref [] in
  for _ = 1 to 3 do
    before := snapshot ();
    round layout file
  done;
  (* A bound proved in the last round may reach a callee one wrapper deeper (a range passed down
     `pnReverseRound -> pnReverseHalfA -> pnReverseStep` to a cascade, a base down the six wrappers of
     Beverland's runway adder).  Continue only while a round changes the table, at most six more; a
     table already stable after three rounds is unchanged. *)
  let extra = ref 0 in
  while wide () && !extra < 6 && snapshot () <> !before do
    before := snapshot ();
    round layout file;
    incr extra
  done

(** The largest literal value a formal takes over all reachable call sites of its gadget, when every site
    passes a closed literal; used to bound a count (a record count) that mentions a formal. *)
let formal_max (file : qppm_file) (g : string) (p : string) : int option =
  if Option.is_none file.prog_body then None
  else
    try
      let tables = D.table file.gadgets in
      let sites, _ = Site_calls.index tables (Site_calls.contexts tables file) in
      let callee = Hashtbl.find tables.gadgets g in
      let values =
        List.filter_map
          (fun site -> Option.map (fun e -> number e) (Site_calls.actual callee site p))
          (Hashtbl.find_all sites g)
      in
      if values = [] || List.mem None values then None
      else Some (List.fold_left max 0 (List.filter_map Fun.id values))
    with _ -> None
