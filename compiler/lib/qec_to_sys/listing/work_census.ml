(* L2, the work that a listing does. *)

open Gexpr
module S = Sys_ast
open Listing_walk

(* L2: the work the .qec demands

   A census per unit, read twice: from the `.qec` unit, by the definition of the templates
   (design 4.2, 4.5), and from the listing unit, by counting what it executes.  Each entry is
   a symbolic count over the unit's parameters: a loop sums its body over its range, a guard
   counts as taken on both sides, a dispatch counts the arm its selector names.

     rounds:data, rounds:port     calls of the round helpers; one entry per (code, phase):
                                  `rounds:data:<phase>` for a phase's helper, and in a
                                  multi-code file `rounds:data@<Code>[:<phase>]`, with `+`
                                  for rounds into invented bands (idle maintenance, re-encoding)
     decoded:syndrome, decoded:c  bits read by decodes of bands the .qec declares, per register
     decoded:syndrome+, decoded:c+  the same for bands the compiler invents (a re-encoding,
                                  idle maintenance, a cat check): above the unit's .qec extent
     magic:<state>                magic-state requests
     call:<unit>                  calls of each authored unit

   The listing's entry must be at least the demand's at every valuation (`Sysc_prove.geq`);
   the report says where it is equal and where it is more.  The demand is an upper bound of
   what the `.qec` requires: under `--maintenance explicit` an idle block is one not surely
   covered by the extraction.

   The demand is computed from the `.qec` and the declared codes only, never from P2's output.
   Explicit maintenance of a phased code: a period-1 phase runs every round of the extraction
   and a phase of period P ceil(rounds / P) rounds, each on the blocks the extraction does not
   surely cover for that phase; the decoded bits are those rounds times the phase's checks.
   In a multi-code file the idle rounds follow the scheduled span of the extraction: the rounds
   of the family's base round helper (its unphased helper, or its period-1 phase's, else the
   shortest phase's) that cover `rounds` rounds of the extraction's wall time, ceil(rounds *
   wall / span).  The demand takes `wall` from the `.qec`, the codes and the schedule alone:
   the sum of the scheduled spans (the `gspan` of the listing's own round helpers) of the
   helpers the extraction's slots run one after another (a slot under a symbolic presence
   counts as present, and each member of a family merge as one run of its helper), and `span`
   from the listing's helper of the family's base phase.  It never reads P2's counts.  The
   listing must be at least that; Sysc's C6 idle cadence (every compile) checks that the
   extraction as scheduled lasts no longer than that wall.  The report counts these entries
   (`cadence`).  A family whose base helper is absent from the listing keeps the part the
   `.qec` determines alone (its extraction's rounds, else one round), which an absent helper
   cannot meet. *)

type census = (string * idx) list

let cadd (a : census) (b : census) : census =
  List.fold_left
    (fun acc (k, v) ->
      match List.assoc_opt k acc with
      | Some x -> (k, fold (Add (x, v))) :: List.remove_assoc k acc
      | None -> (k, v) :: acc)
    a b

let cmap (f : idx -> idx) (c : census) : census = List.map (fun (k, v) -> (k, f v)) c
let call_key n = "call:" ^ n
let magic_key k = "magic:" ^ S.magic_state_pretty k

(* `invented base`: the band at `base` lies in the unit's invented frame. *)
(* Work under a guard runs only when the guard is taken: its census is kept apart, one key per
   enclosing guard, so the listing must do under as many guards what the .qec does under its
   own.  (Counting a guarded body as if taken on both sides would not see work moved under a
   guard.) *)
let under_guard (c : census) : census = List.map (fun (k, x) -> (k ^ "@guard", x)) c

(* The census entry of a round helper: its register, and its code and phase when its name
   carries them.  The unphased helpers of a single-code file keep `rounds:data`, `rounds:port`. *)
let round_key ~(port : bool) ~(code : string option) ~(phase : string option) : string =
  (if port then "rounds:port" else "rounds:data")
  ^ (match code with None -> "" | Some c -> "@" ^ c)
  ^ match phase with None -> "" | Some p -> ":" ^ p

(* Two loops that `distance-loops` made of one, `for lo <= v < min(hi, c)` and
   `for 0 <= w < hi - c`, the second doing at w what the first does at c + w (every entry of
   their censuses proved equal), are the one loop over [lo, hi) where lo <= c.  Their census is
   written as that loop's: the same count at every valuation, in the form the demand has (the
   prover reads a sum as an atom and does not split one over two ranges). *)
(* Where L2 is (development: the replay tool prints it every 30 s under SYSC_C6_STATS=1): the
   step, then the loop binders around the node the census reads *)
let l2_where : string list ref = ref []
let l2_count = ref 0

let at_step (what : string) (f : unit -> 'a) : 'a =
  Sysc_prove.check_deadline ();
  let saved = !l2_where in
  l2_where := what :: saved;
  Fun.protect ~finally:(fun () -> l2_where := saved) f

(* SYSC_L2_TRACE=FILE (development): the time of a census step *)
let census_trace (what : string) (f : unit -> 'a) : 'a =
  at_step what @@ fun () ->
  match Sys.getenv_opt "SYSC_L2_TRACE" with
  | None -> f ()
  | Some file ->
      let t0 = Unix.gettimeofday () in
      let r = f () in
      let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
      Printf.fprintf oc "census %s: %.2f s\n" what (Unix.gettimeofday () -. t0);
      close_out oc;
      r

let cut_loops_census (v1 : string) (lo1 : idx) (hi1 : idx) (c1 : unit -> census) (v2 : string) (lo2 : idx)
    (hi2 : idx) (c2 : unit -> census) : census option =
  census_trace ("cut loops " ^ v1 ^ "/" ^ v2) @@ fun () ->
  match (fold lo2, fold hi2) with
  | Lit 0, Sub (hi, c) when fold hi1 = fold (Sub (hi, Sub (hi, c))) && Sysc_prove.geq c lo1 ->
      let c1 = c1 () and c2 = c2 () in
      let at k (cs : census) = Option.value ~default:(Lit 0) (List.assoc_opt k cs) in
      (* the second loop's binder is written into the first loop's entries: it must not already
         be a free name there or in the bounds (the same binder in both loops is its own) *)
      let fresh e = not (Gexpr.mentions v2 e) in
      if
        fresh c && fresh hi && fresh lo1
        && (v1 = v2 || List.for_all (fun (_, x) -> fresh x) c1)
        && List.for_all
             (fun k -> Sysc_prove.equal (fold (subst_idx [ (v1, Add (c, Var v2)) ] (at k c1))) (at k c2))
             (List.sort_uniq compare (List.map fst c1 @ List.map fst c2))
      then Some (cmap (Sysc_prove.sum_range v1 lo1 hi) c1)
      else None
  | _ -> None

(* Two loops that `call-ranges` made of one: `for lo <= v < m` and `for m <= v < hi` over the same
   index, meeting at a bound m = min(H, b) for a literal b (the only form that pass prints),
   with lo <= m <= hi proved and every entry of their censuses proved equal.  They are the one
   loop over [lo, hi): the first sum ends where the second starts, and neither is empty by its
   bounds being out of order.  The merged loop (with the first's body) is counted in their
   place; a chain of ranges is merged pair by pair, each pair proved.  The order of the bounds is
   asked without a context, which is enough for what `call-ranges` prints: its loops start at 0
   (a first range [lo, min(H, b)) from a literal lo > 0 is out of order where H < lo, and would
   not be joined). *)
let range_pair (census_of : S.prog -> census) (a : S.prog) (b : S.prog) : S.prog option =
  match (a, b) with
  | S.ForRange (v1, lo1, hi1, step, b1), S.ForRange (v2, lo2, hi2, _, b2)
    when census_trace ("range bounds " ^ v1) (fun () ->
             v1 = v2
             && fold lo2 = fold hi1
             && (match fold hi1 with Sub (h, Sub (h', Lit _)) -> h = h' | _ -> false)
             && (not (List.mem v1 (Sysc_ir.expr_vars lo1)))
             && (not (List.mem v1 (Sysc_ir.expr_vars hi1)))
             && (not (List.mem v1 (Sysc_ir.expr_vars hi2)))
             && Sysc_prove.geq hi1 lo1 && Sysc_prove.geq hi2 hi1) ->
      let c1 = census_of b1 and c2 = census_of b2 in
      let at k (cs : census) = Option.value ~default:(Lit 0) (List.assoc_opt k cs) in
      if
        census_trace ("range pair " ^ v1) (fun () ->
            List.for_all
              (fun k -> Sysc_prove.equal (at k c1) (at k c2))
              (List.sort_uniq compare (List.map fst c1 @ List.map fst c2)))
      then Some (S.ForRange (v1, lo1, hi2, step, b1))
      else None
  | _ -> None

(* the census of a listing body by node: a body is a tree whose loops the checks below read more
   than once (a pair of loops is read for the join, then again as two parts) *)
module ProgNodes = Hashtbl.Make (struct
  type t = S.prog

  let equal = ( == )
  let hash = Hashtbl.hash
end)

let listing_census ~(invented : S.creg -> idx -> bool) (p : S.prog) : census =
  let memo = ProgNodes.create 64 in
  (* consecutive ranges of one loop (`call-ranges`) joined, whichever way the sequence nests: the
     sequence with the pair replaced by the one loop.  The last pair asked is kept, so that the
     arm below does not make the pair's proofs twice. *)
  let asked : (S.prog * S.prog * S.prog option) option ref = ref None in
  let rec ranges (a : S.prog) (b : S.prog) : S.prog option =
    match !asked with
    | Some (a', b', r) when a' == a && b' == b -> r
    | _ ->
        let r =
          match (a, b) with
          | _, S.Seq (b1, rest) when match (a, b1) with S.ForRange _, S.ForRange _ -> true | _ -> false ->
              Option.map (fun m -> S.Seq (m, rest)) (range_pair go a b1)
          | S.Seq (pre, a1), _ when match (a1, b) with S.ForRange _, S.ForRange _ -> true | _ -> false ->
              Option.map (fun m -> S.Seq (pre, m)) (range_pair go a1 b)
          | S.ForRange _, S.ForRange _ -> range_pair go a b
          | _ -> None
        in
        asked := Some (a, b, r);
        r
  and go (p : S.prog) : census =
    match ProgNodes.find_opt memo p with
    | Some c -> c
    | None ->
        let c = go_node p in
        ProgNodes.add memo p c;
        c
  and go_node (p : S.prog) : census =
    match p with
    | S.Skip -> []
    | S.Seq (a, b) when match ranges a b with Some _ -> true | None -> false -> go (Option.get (ranges a b))
    | S.Seq (a, b) -> (
        (* two adjacent loops that are one loop cut by `distance-loops`; any other sequence, and
           a pair not proved to be one, is the sum of its two parts *)
        let cut =
          match (a, b) with
          | S.ForRange (v1, lo1, hi1, _, b1), S.ForRange (v2, lo2, hi2, _, b2) ->
              cut_loops_census v1 lo1 hi1 (fun () -> go b1) v2 lo2 hi2 (fun () -> go b2)
          | S.ForRange (v1, lo1, hi1, _, b1), S.Seq (S.ForRange (v2, lo2, hi2, _, b2), rest) ->
              Option.map
                (fun c -> cadd c (go rest))
                (cut_loops_census v1 lo1 hi1 (fun () -> go b1) v2 lo2 hi2 (fun () -> go b2))
          | _ -> None
        in
        match cut with Some c -> c | None -> cadd (go a) (go b))
    | S.Op o -> (
        match o.S.kind with
        | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ ->
            List.fold_left
              (fun acc (r : S.rec_band) ->
                let k =
                  match r.S.rreg with
                  | S.CSyn -> "decoded:syndrome"
                  | S.CRec -> "decoded:c"
                  | S.CSrc _ -> refusal "a decode reads the source record register"
                in
                cadd acc [ ((if invented r.S.rreg r.S.rbase then k ^ "+" else k), r.S.rlen) ])
              [] o.S.reads
        | S.RequestMagic k -> [ (magic_key k, Lit 1) ]
        | _ -> [])
    | S.ForRange (v, lo, hi, _, b) ->
        let c = at_step ("loop " ^ v) (fun () -> go b) in
        at_step ("sum over " ^ v) (fun () -> cmap (Sysc_prove.sum_range v lo hi) c)
    | S.Guard (_, b) | S.GuardNot (_, b) -> under_guard (go b)
    | S.Case (sel, arms) when Sys_lines.record_case sel arms <> None ->
        (* a record case (`record-cases`): its arms are the two guards of the source, each counted as taken,
           as the source's census counts them *)
        List.fold_left (fun acc (_, b) -> cadd acc (go b)) [] arms
    | S.Case (sel, arms) ->
        List.fold_left
          (fun acc (j, b) -> cadd acc (cmap (fun x -> fold (Mul (Qec_ast.idx_equal sel (Lit j), x))) (go b)))
          [] arms
    | S.Call (n, args, _) -> (
        match Expand_env.round_helper_info n with
        | Some k ->
            let key =
              round_key ~port:k.Expand_env.hport ~code:k.Expand_env.hcode ~phase:k.Expand_env.hphase
            in
            (* multi-code: a round into an invented syndrome band (above the unit's .qec
                extent) is idle maintenance or a re-encoding, counted apart (`+`) *)
            let key =
              match (k.Expand_env.hcode, args) with
              | Some _, [ _; _; cbase ] when invented S.CSyn cbase -> key ^ "+"
              | _ -> key
            in
            [ (key, Lit 1) ]
        | None -> (
            match Hashtbl.find_opt Lattice_templates.lattice_block_units n with
            (* a lattice merge's round of blocks' own checks (Lattice_extraction.expand_lattice_extract): a round
                 of each block the unit measures *)
            | Some ports -> List.map (fun port -> (round_key ~port ~code:None ~phase:None, Lit 1)) ports
            | None -> if Expand_env.is_derived_helper n then [] else [ (call_key n, Lit 1) ]))
  in
  go p

let reset () =
  l2_where := [];
  l2_count := 0
