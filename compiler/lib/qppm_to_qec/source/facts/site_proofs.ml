(* A candidate fact proved at every call of its gadget. *)
open Gexpr
open Qppm_ast

type facts = (idx * idx) list

(* The proofs made: a claim about given actuals under the loops they read, for one caller and its facts. Copies
   of one source gadget share them. *)
let proofs :
    (string * (idx * idx) * idx list * (string * idx * idx) list * string option * facts, bool) Hashtbl.t =
  Hashtbl.create 4096

let reset () = Hashtbl.reset proofs

type prepared = {
  site : Site_calls.t;
  facts : facts;  (** of the caller *)
  never : bool Lazy.t;  (** the call is in a loop proved to have no trip *)
}

let prove ~wide ~hyps low high =
  if wide then Code_layout.prove_le ~hyps ~monus:true ~finite:true low high
  else Nat_inequality.le ~hyps ~monus:true low high

(* A loop with a literal empty range gives v + 1 <= 0, and 1 <= 0 proved from the trip facts shows that the call
   never runs. The loop itself stays in the program. *)
let never_runs facts loops =
  let empty (_, lo, hi) =
    try match (fold lo, fold hi) with Lit lo, Lit hi -> lo >= 0 && hi >= 0 && hi <= lo | _ -> false
    with Refused _ -> false
  in
  List.exists empty loops
  && Code_layout.with_facts facts (fun () ->
         Code_layout.by_trip_facts ~binders:loops (Lit 1) (fun ~hyps one ->
             prove ~wide:true ~hyps one (Lit 0)))

let prepare ~wide (site : Site_calls.t) =
  let facts = Code_layout.facts_of_unit site.caller in
  { site; facts; never = lazy (wide && never_runs facts site.loops) }

(* The loops that the expressions [read] name, and those that the bounds of these loops name. *)
let loops_of read loops =
  let rec close chosen =
    let more =
      List.filter
        (fun ((v, _, _) as loop) ->
          (not (List.mem loop chosen))
          && (List.exists (mentions v) read
             || List.exists (fun (_, lo, hi) -> mentions v lo || mentions v hi) chosen))
        loops
    in
    if more = [] then chosen else close (chosen @ more)
  in
  let chosen = close [] in
  List.filter (fun loop -> List.mem loop chosen) loops

(* A parameter of the program that the claim reads is the caller's own name at a call where the caller has a
   formal or a loop of that name. *)
let captures (tables : Data_footprint.table) (site : Site_calls.t) globals =
  globals <> []
  &&
  let formals =
    match site.caller with Some name -> (Hashtbl.find tables.gadgets name).gparams | None -> []
  in
  let locals = formals @ List.map (fun (v, _, _) -> v) site.loops in
  List.exists (fun name -> List.mem name locals) globals

let proved ~wide facts loops env (c : Fact_candidates.t) =
  let at_call = subst_idx env in
  try
    Code_layout.with_facts facts (fun () ->
        match c.formals_in with
        | Low ->
            Code_layout.by_trip_facts ~binders:loops (at_call c.low) (fun ~hyps e ->
                prove ~wide ~hyps e c.high)
        | High ->
            Code_layout.by_trip_facts ~binders:loops (at_call c.high) (fun ~hyps e ->
                prove ~wide ~hyps c.low e)
        | Both ->
            Code_layout.by_trip_facts_rn ~binders:loops (fun ~hyps ~rn ->
                prove ~wide ~hyps (rn (at_call c.low)) (rn (at_call c.high))))
  with Refused _ -> false

(** The candidate holds at every one of the [sites]. At each it is proved from the caller's facts and the trip
    facts of the loops that its actuals read, and from no other loop's: the proof is then the same at every
    call that agrees on them. *)
let holds ~wide tables (g : gadget) sites (c : Fact_candidates.t) =
  List.for_all
    (fun { site; facts; never } ->
      if List.length site.actuals <> List.length g.gparams || captures tables site c.globals then false
      else
        Lazy.force never
        ||
        let env = List.combine g.gparams site.actuals in
        let read =
          List.filter_map (fun (p, e) -> if mentions p c.low || mentions p c.high then Some e else None) env
        in
        let loops = loops_of read site.loops in
        let key = (Code_layout.origin_of g.gname, (c.low, c.high), read, loops, site.caller, facts) in
        match Hashtbl.find_opt proofs key with
        | Some known -> known
        | None ->
            let result = proved ~wide facts loops env c in
            Hashtbl.replace proofs key result;
            result)
    sites
