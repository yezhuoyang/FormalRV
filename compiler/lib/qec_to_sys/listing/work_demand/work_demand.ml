(* L2, the work that the .qec demands, compared with the work of the listing (Work_census).

   Entry point: [demand]. *)

open Gexpr
module S = Sys_ast
open Listing_walk
open Helper_check
open Work_census

type line = string * string * string * string (* unit, entry, listing, demand *)

type demand_report = {
  units : int;
  cadence : int;
      (* idle entries of a multi-code file, checked as
                                           listing >= the .qec-only demand *)
  exact : int; (* entries where the listing equals the demand *)
  more : line list;
  unproved : line list;
  unchecked : string list (* compiler-introduced units with no .qec demand *);
  at_point : int;
      (* entries of `exact` and `more` proved at the
                                             parameter point only (`point-checks`) *)
}

(* `point-checks` (Pinnacle): an L2 entry the symbolic proof leaves open
   within [l2_split_fuel] case splits is decided at the parameter point.  [l2_point_envs] gives each
   unit's environments there (Sysc_box.envs_of: one per instance the program calls, or their hull;
   Sysc sets it with C5's); the entry holds when, under every one of them, the lower end of the
   listing's interval is at least the upper end of the demand's (Sysc_box.eval: exact where every
   name has one value).  It then holds at the point, not at every parameter value. *)
let l2_point_envs : (string -> Sysc_box.env list) option ref = ref None
let l2_split_fuel = 64

(* What the units compared so far add to the report, latest first. *)
type tally = {
  mutable t_cadence : int;
  mutable t_exact : int;
  mutable t_at_point : int;
  mutable t_more : line list;
  mutable t_unproved : line list;
}

(* listing >= demand under every environment, with the hulls of both sides over them *)
let holds_at_point (envs : Sysc_box.env list) (listing : idx) (demand : idx) :
    bool * Sysc_box.itv * Sysc_box.itv =
  let ivs = List.map (fun env -> (Sysc_box.eval env listing, Sysc_box.eval env demand)) envs in
  let ok =
    envs <> []
    && List.for_all (fun ((lh, _), (_, hw)) -> match hw with Some x -> lh >= x | None -> false) ivs
  in
  let hull l = match l with [] -> Sysc_box.top | x :: r -> List.fold_left Sysc_box.hull x r in
  (ok, hull (List.map fst ivs), hull (List.map snd ivs))

(* ---- the entries of a unit ---- *)

(* The entries of both censuses, per kind of work and guard depth d: the listing's work under at most d guards covers
   the demand under at most d guards (work the listing does unconditionally covers guarded demand; work it moves under
   a guard does not cover unguarded demand). *)
let entries ~(listing : census) ~(demand : census) : (string * idx * idx) list =
  let rec split k d =
    if Filename.check_suffix k "@guard" then split (Filename.chop_suffix k "@guard") (d + 1) else (k, d)
  in
  let depth_of l =
    List.map
      (fun (k, x) ->
        let b, d = split k 0 in
        (b, d, x))
      l
  in
  let want = depth_of demand and have = depth_of listing in
  let bases = List.sort_uniq compare (List.map (fun (b, _, _) -> b) (want @ have)) in
  let upto l b d =
    List.fold_left (fun acc (b', d', x) -> if b' = b && d' <= d then fold (Add (acc, x)) else acc) (Lit 0) l
  in
  List.concat_map
    (fun b ->
      let deepest = List.fold_left (fun m (b', d', _) -> if b' = b then max m d' else m) 0 (want @ have) in
      List.init (deepest + 1) (fun d ->
          ((if d = 0 then b else Printf.sprintf "%s@guard<=%d" b d), upto have b d, upto want b d)))
    bases

(* Runs [judge] under the unit's carried preconditions, as C2 and C6 judge it (every call establishes them): a placed
   block index `rv_database + c - 1376` is a truncated subtraction that only the carried `1376 <= rv_database + c`
   makes exact. *)
let under_requires (name : string) judge =
  match Hashtbl.find_opt Expand_env.unit_requires name with
  | None -> judge None
  | Some r ->
      let ge, ne = Linear_bounds.facts_of_requires r in
      let ctx = Sysc_prove.context (Linear_bounds.ge_pairs r) in
      (* the same preconditions for the second proof of a demand split (`Presence_split.split_sums`) *)
      let saved = !Presence_split.split_pre in
      Presence_split.split_pre := Linear_bounds.ge_pairs r;
      Fun.protect
        ~finally:(fun () -> Presence_split.split_pre := saved)
        (fun () -> Linear_bounds.with_facts ~ge ~ne (fun () -> judge (Some ctx)))

(* A side of an entry with the presences that the preconditions decide (as P2 decides them in the unit's body), then
   the sums of a presence that counts. *)
let decided ctx (e : idx) : idx =
  let e = if !Demand_terms.census_forms then Demand_terms.census_form e else e in
  if ctx = None then e
  else fold (Presence_counts.counted (fold (Unit_rewrites.decide_presences ~sums:true (fold e))))

(* Whether the listing's count [h] is the demand's [w], or more, at every valuation. *)
let compared ctx (h : idx) (w : idx) : [ `Equal | `More | `More_split | `Open ] =
  (* a loop `presence-split` cut leaves the listing two sums where the demand has one, its
     body holding the presences the cut decided: the demand's sum split there too
     (`Presence_split.split_sums`: an identity, every decision proved twice) *)
  let split_demand () =
    let w' = fold (Presence_split.split_sums w) in
    w' <> w && Sysc_prove.geq ?ctx h w'
  in
  if Sysc_prove.equal ?ctx h w then `Equal
  else if Sysc_prove.geq ?ctx h w then `More
  else if split_demand () then `More_split
  else `Open

(* Judges entry [k] of unit [name], where the listing counts [h] and the .qec demands [w]. *)
let judge (t : tally) ~(name : string) ctx ((k, h, w) : string * idx * idx) : unit =
  let h = decided ctx h and w = decided ctx w in
  (* the entry is reported with both sides whole; with `census-forms` the proof reads them
     without the summands they share *)
  let line k = (name, k, pp h, pp w) in
  let h, w = if !Demand_terms.census_forms then Demand_terms.cancel_common h w else (h, w) in
  let exact () = t.t_exact <- t.t_exact + 1 in
  let more line = t.t_more <- line :: t.t_more in
  match Demand_terms.zero_demand h w with
  | Some `Equal -> exact ()
  | Some `More -> more (line k)
  | None -> (
      let envs = Option.map (fun f -> f name) !l2_point_envs in
      let symbolic () = compared ctx h w in
      let verdict =
        match envs with None -> symbolic () | Some _ -> Sysc_prove.with_split_fuel l2_split_fuel symbolic
      in
      let point =
        match (verdict, envs) with `Open, Some envs -> Some (holds_at_point envs h w) | _ -> None
      in
      match (verdict, point) with
      | _, Some (true, ih, iw) ->
          t.t_at_point <- t.t_at_point + 1;
          if ih = iw && fst ih = Option.value ~default:(-1) (snd ih) then exact ()
          else
            more
              ( name,
                k ^ " (at the parameter point only, `point-checks`)",
                Sysc_box.pretty ih ^ " at the point",
                Sysc_box.pretty iw ^ " at the point" )
      | `Equal, _ -> exact ()
      | `More, _ -> more (line k)
      | `More_split, _ -> more (line (k ^ " (the demand split as the loop was)"))
      | `Open, _ ->
          (* not proved: sample valuations, to tell a listing that is short from a goal the
             prover cannot close *)
          let sampled =
            match Sysc_prove.sample_violation h w with
            | Some m -> "SHORT OF THE DEMAND: " ^ m
            | None -> "no valuation found where the listing is short"
          in
          t.t_unproved <- line (k ^ " [" ^ sampled ^ "]") :: t.t_unproved)

(* ---- a file ---- *)

(* In a multi-code file (Qec_families.is_multi), a unit's typed data families, from its own formals, with the codes the
   file declares. *)
let typed_families (q : Qec_ast.qec_file) (formals : Qec_ast.formal list) :
    (string * Code.block * idx) list option =
  if not (Qec_families.is_multi q) then None
  else
    Some
      (List.filter_map
         (function
           | Qec_ast.FFam (ty, c, v) when v <> "LogicalAncilla" -> (
               match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.codes with
               | Some b -> Some (v, b, c)
               | None -> refusal "the family `%s` has the undeclared code `%s`" v ty)
           | _ -> None)
         formals)

let demand ?only ~(code : Code.block) ~(data_family : string) ~(extent : idx * idx) (q : Qec_ast.qec_file)
    (f : S.sys_file) : demand_report =
  let synth = List.exists (fun (g : Qec_ast.gadget) -> Expand_env.has_prefix "synthItem" g.gname) q.gadgets in
  let count formals =
    List.find_map (function Qec_ast.FFam (_, c, v) when v = data_family -> Some c | _ -> None) formals
  in
  (* the scheduled span of a round helper of the listing (its gadget's `gspan`, a literal) *)
  let span name =
    match List.find_opt (fun (g : S.gadget) -> g.S.gname = name) f.S.gadgets with
    | Some g -> ( match fold g.S.gspan with Lit v -> Some v | _ -> None)
    | None -> None
  in
  let t = { t_cadence = 0; t_exact = 0; t_at_point = 0; t_more = []; t_unproved = [] } in
  let unit_ name formals qbody lbody =
    let e : Demand_env.t =
      {
        unit = name;
        code;
        family = data_family;
        count = count formals;
        synth;
        families = typed_families q formals;
        span;
        cadence = 0;
        seam = None;
      }
    in
    (* A gadget names its invented frames; the program's start at its .qec extents. *)
    let invented (reg : S.creg) (base : idx) =
      let syn = match reg with S.CSyn -> true | _ -> false in
      if name = "program" then Sysc_prove.geq base (if syn then fst extent else snd extent)
      else List.mem (if syn then Sysc_alloc.frame_is else Sysc_alloc.frame_ic) (Sysc_ir.expr_vars base)
    in
    let demand = at_step (name ^ ": census of the .qec") (fun () -> Qec_census.of_prog e qbody) in
    let listing = at_step (name ^ ": census of the listing") (fun () -> listing_census ~invented lbody) in
    t.t_cadence <- t.t_cadence + e.cadence;
    let entries = entries ~listing ~demand in
    under_requires name (fun ctx -> List.iter (judge t ~name ctx) entries)
  in
  let unchecked = ref [] in
  List.iter
    (fun (g : S.gadget) ->
      match List.find_opt (fun (x : Qec_ast.gadget) -> x.gname = g.S.gname) q.gadgets with
      | Some x ->
          if selected only g.S.gname then
            prof "L2" g.S.gname (fun () -> unit_ g.S.gname x.gformals x.gbody g.S.gbody)
      | None ->
          (* a window's round unit is checked by C2 row by row and counted by its caller's demand *)
          if not (Expand_env.is_local_helper g.S.gname || Window_slots.is_window_unit g.S.gname) then
            unchecked := g.S.gname :: !unchecked)
    f.S.gadgets;
  List.iter
    (fun (x : Qec_ast.gadget) ->
      if not (List.exists (fun (g : S.gadget) -> g.S.gname = x.gname) f.S.gadgets) then
        refusal "the .qec gadget `%s` has no unit in the listing" x.gname)
    q.gadgets;
  if selected only "program" then
    prof "L2" "program" (fun () -> unit_ "program" q.prog_formals q.body f.S.body);
  {
    units = List.length q.gadgets + 1;
    cadence = t.t_cadence;
    exact = t.t_exact;
    more = List.rev t.t_more;
    unproved = List.rev t.t_unproved;
    unchecked = List.rev !unchecked;
    at_point = t.t_at_point;
  }

let reset () =
  l2_point_envs := None;
  Demand_terms.reset ()
