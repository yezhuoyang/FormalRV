(* L2, the work that the .qec demands, compared with the work of the listing. *)

open Gexpr
module S = Sys_ast
open Listing_walk
open Helper_check
open Work_census

type demand_env = {
  dunit : string; (* the unit's name *)
  dcode : Code.block;
  dfamily : string;
  dcount : idx option (* the blocks of the unit's data register *);
  dsynth : bool;
  dfamilies : (string * Code.block * idx) list option;
      (* a multi-code file: the unit's data families (its typed formals), each with its
         declared code and its blocks; None: a single-code file *)
  dspan : string -> int option (* the scheduled span (ns) of a round helper of the listing *);
  mutable dcadence : int; (* idle entries whose listing count follows the schedule *)
  mutable dseam : (Qec_ast.ltarget * string * Qec_ast.fan option) option;
}

(* ceil(a / p) for a period p *)
let ceil_div (a : idx) (p : idx) : idx =
  match fold p with Lit 1 -> a | p -> fold (Div (Add (a, Sub (p, Lit 1)), p))

let qec_census (e : demand_env) (p : Qec_ast.prog) : census =
  let multi = e.dfamilies <> None in
  let per_all = Lit (Code.check_count e.dcode) in
  (* the code of a factor's block: the file's one code; in a multi-code file its family's, and
     the encoded-ancilla code `dcode` for a LogicalAncilla block *)
  let code_of (f : Qec_ast.lfactor) : Code.block =
    match (e.dfamilies, Qec_ast.lanc_code f.Qec_ast.lfam) with
    (* a `LogicalAncilla@CODE` block is one of the declared code CODE *)
    | _, Some name -> (
        match Expand_env.find_code name with
        | Some c -> c
        | None when name = e.dcode.Code.name -> e.dcode
        | None -> refusal "the family `%s` names a code the file does not declare" f.Qec_ast.lfam)
    | Some fs, None when not (Expand_operands.is_port f) -> (
        match List.find_opt (fun (n, _, _) -> n = f.Qec_ast.lfam) fs with
        | Some (_, c, _) -> c
        | None -> refusal "the factor family `%s` is not a declared family of its unit" f.Qec_ast.lfam)
    | _ -> e.dcode
  in
  let tag (c : Code.block) = if multi then Some c.Code.name else None in
  let checks (c : Code.block) (phase : string option) : int =
    try List.length (Code.phase_checks c phase) with Failure m -> refusal "%s" m
  in
  let rounds_key ?phase (f : Qec_ast.lfactor) =
    round_key ~port:(Expand_operands.is_port f) ~code:(tag (code_of f)) ~phase
  in
  (* the entry of rounds the compiler adds (a re-encoding, idle maintenance): in a multi-code
     file apart from the extractions' own rounds (the listing side: a round into an invented band) *)
  let added key = if multi then key ^ "+" else key in
  (* `d` rounds of every check of the block's own code, and their decode *)
  let reencode ~port (c : Code.block) =
    let r = Lit (Code.rounds c) and per = Lit (Code.check_count c) in
    [ (added (round_key ~port ~code:(tag c) ~phase:None), r); ("decoded:syndrome+", fold (Mul (r, per))) ]
  in
  (* explicit maintenance of `blocks` idle blocks of code [c] over an extraction of `base`
     rounds of its base phase: every check each round, or each phase at its period *)
  let maintain (c : Code.block) ~(covers : string -> bool) ~(base : idx) ~(idle : idx) ~(all : idx) : census =
    match c.Code.phases with
    | [] ->
        [
          (added (round_key ~port:false ~code:(tag c) ~phase:None), fold (Mul (base, idle)));
          ("decoded:syndrome+", fold (Mul (Mul (base, idle), Lit (Code.check_count c))));
        ]
    | phases ->
        List.fold_left
          (fun acc (ph : Code.phase) ->
            let trips = ceil_div base ph.Code.period in
            let blocks = if covers ph.Code.pname then idle else all in
            cadd acc
              [
                ( added (round_key ~port:false ~code:(tag c) ~phase:(Some ph.Code.pname)),
                  fold (Mul (trips, blocks)) );
                ("decoded:syndrome+", fold (Mul (Mul (trips, blocks), Lit (checks c (Some ph.Code.pname)))));
              ])
          [] phases
  in
  let stmt (s : Qec_ast.stmt) : census =
    incr l2_count;
    match s with
    | Qec_ast.MergeOp (tgt, Some m) ->
        e.dseam <- Some (tgt, m.Qec_ast.mname, m.Qec_ast.mfan);
        []
    | Qec_ast.MergeBatch (ts, Some m) ->
        e.dseam <- Some (List.concat ts, m.Qec_ast.mname, None);
        []
    | Qec_ast.Split _ ->
        e.dseam <- None;
        []
    (* a premise (docs/design/PREMISE_LAYER.md) replaced this extraction, or this syndrome decode: no rounds *)
    | Qec_ast.Extract (_, Some st)
      when Hashtbl.mem Expand_premise.premised (e.dunit, "merge:" ^ st.Qec_ast.eblk.Qec_ast.fam) ->
        []
    | Qec_ast.Decode (_, Some (Qec_ast.CSyn, b))
      when Hashtbl.mem Expand_premise.premised (e.dunit, "syndrome:" ^ pp (fold b.Qec_ast.lo)) ->
        []
    | Qec_ast.Extract (_, Some st)
      when Hashtbl.mem Expand_premise.premised (e.dunit, "extract:" ^ pp (fold st.Qec_ast.edst.Qec_ast.lo)) ->
        []
    | Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), (Qec_ast.PFresh b | Qec_ast.PFreshOf (_, b)))
      when Hashtbl.mem Expand_premise.premised (e.dunit, "prep:" ^ pp (fold b.Qec_ast.lo)) ->
        []
    | Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PLogical f)
      when Hashtbl.mem Expand_premise.premised
             (e.dunit, "prep:" ^ f.Qec_ast.lfam ^ ":" ^ pp (fold f.Qec_ast.patch)) ->
        []
    | Qec_ast.Extract (rounds, site) ->
        let last_name, last_parents =
          match e.dseam with Some (t, n, _) -> (Some n, Some t) | None -> (None, None)
        in
        (* a direct extraction of a declared data family of a multi-code file names that family *)
        let data_family =
          match (e.dfamilies, site) with
          | Some fs, Some st when List.exists (fun (n, _, _) -> n = st.Qec_ast.eblk.Qec_ast.fam) fs ->
              st.Qec_ast.eblk.Qec_ast.fam
          | _ -> e.dfamily
        in
        let plan =
          match Qec_extraction_targets.resolve ~data_family ~last_name ~last_parents site with
          | Ok p -> p
          | Error m -> refusal "%s" m
        in
        let slots, _ = Qec_extraction_targets.slots plan in
        (* the phase the extraction selects: its helper measures that phase's checks only *)
        let phase = match site with Some st -> st.Qec_ast.ephase | None -> None in
        (* on a merge's extraction, per parent: the phase where the parent's code declares
           phases, every check of an unphased parent (`Code.parent_phase`) *)
        let of_merge =
          match (e.dseam, site) with Some (_, n, _), Some st -> st.Qec_ast.eblk.Qec_ast.fam = n | _ -> false
        in
        let phase_of (f : Qec_ast.lfactor) : string option =
          if not of_merge then phase
          else try Code.parent_phase (code_of f) phase with Failure m -> refusal "%s" m
        in
        let own =
          List.fold_left
            (fun acc (f, first, _) ->
              cadd acc [ (rounds_key ?phase:(phase_of f) f, fold (Mul (first, rounds))) ])
            [] slots
        in
        let fan =
          match (e.dseam, site) with
          | Some (_, n, Some fn), Some st when st.Qec_ast.eblk.Qec_ast.fam = n -> Some fn
          | _ -> None
        in
        let members =
          match fan with
          | Some fn -> (
              match site with
              | Some { Qec_ast.erange = Some (_, b); _ } ->
                  (* `over FAM[PLO, PHI)`: one round per block of the range, as the .qec states *)
                  [
                    ( rounds_key ?phase:(phase_of fn.Qec_ast.ffactor) fn.Qec_ast.ffactor,
                      fold (Mul (rounds, Expand_extract.range_width b.Qec_ast.lo b.Qec_ast.hi)) );
                  ]
              | _ ->
                  [
                    ( rounds_key ?phase:(phase_of fn.Qec_ast.ffactor) fn.Qec_ast.ffactor,
                      fold
                        (Mul
                           ( rounds,
                             Sysc_prove.sum_range fn.Qec_ast.fbinder fn.Qec_ast.flo fn.Qec_ast.fhi
                               (Expand_operands.member_weight fn) )) );
                  ])
          | None -> []
        in
        (* the blocks of family [fam] the extraction surely covers *)
        let sure fam =
          List.length
            (List.filter
               (fun ((f : Qec_ast.lfactor), first, _) ->
                 (not (Expand_operands.is_port f))
                 && fold first = Lit 1
                 && ((not multi) || f.Qec_ast.lfam = fam))
               slots)
        in
        let covers ph = match phase with None -> true | Some q -> q = ph in
        let idle =
          if not !Expand_maintenance.explicit_maintenance then []
          else
            match (e.dfamilies, e.dcount) with
            | None, Some count ->
                let blocks = fold (Sub (count, Lit (sure e.dfamily))) in
                if e.dcode.Code.phases = [] then
                  [
                    ("rounds:data", fold (Mul (rounds, blocks)));
                    ("decoded:syndrome+", fold (Mul (Mul (rounds, blocks), per_all)));
                  ]
                else maintain e.dcode ~covers ~base:rounds ~idle:blocks ~all:count
            | None, None -> []
            | Some fs, _ ->
                (* the round helpers the extraction itself runs, by census entry *)
                (* (the slots surely present: a slot under a symbolic presence, or a family
                 member under its mask, may not run) *)
                let run =
                  List.filter_map
                    (fun (f, first, _) -> if fold first = Lit 1 then Some (rounds_key ?phase f) else None)
                    slots
                in
                (* the extraction's wall time per round, as the schedule runs it: every slot's
                 round helper one after another (Expand_extract.expand_extract_multi) *)
                let helper_of (f : Qec_ast.lfactor) =
                  Expand_env.round_helper_name ?code:(tag (code_of f)) ~port:(Expand_operands.is_port f) phase
                in
                let span_of name =
                  match e.dspan name with
                  | Some v -> v
                  | None ->
                      refusal
                        "the idle maintenance of an extraction needs the scheduled span of the round helper \
                         `%s`, which the listing does not have as a literal"
                        name
                in
                let wall =
                  fold
                    (List.fold_left
                       (fun acc (f, first, _) ->
                         if fold first = Lit 0 then acc else Add (acc, Lit (span_of (helper_of f))))
                       (match fan with
                       | Some fn ->
                           Mul
                             ( fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)),
                               Lit (span_of (helper_of fn.Qec_ast.ffactor)) )
                       | None -> Lit 0)
                       slots)
                in
                List.fold_left
                  (fun acc (fam, (c : Code.block), count) ->
                    (* the family's base round helper: its unphased one, or its period-1 phase's *)
                    let base_key =
                      match c.Code.phases with
                      | [] -> Some (round_key ~port:false ~code:(tag c) ~phase:None)
                      | phases ->
                          Option.map
                            (fun (ph : Code.phase) ->
                              round_key ~port:false ~code:(tag c) ~phase:(Some ph.Code.pname))
                            (List.find_opt (fun (ph : Code.phase) -> fold ph.Code.period = Lit 1) phases)
                    in
                    (* the span of the helper that counts the base rounds: Expand_maintenance.maintain_register's *)
                    let base_span =
                      match c.Code.phases with
                      | [] -> e.dspan (Expand_env.round_helper_name ~code:c.Code.name ~port:false None)
                      | phases -> (
                          let spans =
                            List.map
                              (fun (ph : Code.phase) ->
                                ( fold ph.Code.period,
                                  e.dspan
                                    (Expand_env.round_helper_name ~code:c.Code.name ~port:false
                                       (Some ph.Code.pname)) ))
                              phases
                          in
                          match List.find_opt (fun (p, _) -> p = Lit 1) spans with
                          | Some (_, s) -> s
                          | None ->
                              if List.exists (fun (_, s) -> s = None) spans then None
                              else Some (List.fold_left (fun m (_, s) -> min m (Option.get s)) max_int spans))
                    in
                    let base =
                      match base_span with
                      | Some span ->
                          (* ceil(rounds * wall / span), written out here, not P2's function *)
                          if fold wall = Lit span then rounds
                          else fold (Div (Add (Mul (rounds, wall), Lit (span - 1)), Lit (max 1 span)))
                      | None -> (
                          match base_key with
                          | Some k when List.mem k run -> rounds
                          | _ -> fold (Sub (Lit 1, Sub (Lit 1, rounds))))
                    in
                    (* one round, when there is one *)
                    let demand =
                      maintain c ~covers ~base ~idle:(fold (Sub (count, Lit (sure fam)))) ~all:count
                    in
                    e.dcadence <- e.dcadence + List.length demand;
                    cadd acc demand)
                  [] fs
        in
        cadd (cadd own members) idle
    | Qec_ast.Decode (_, Some (reg, b)) ->
        [
          ( (match reg with Qec_ast.CSyn -> "decoded:syndrome" | Qec_ast.CRec -> "decoded:c"),
            fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) );
        ]
    (* a surgery window's rounds: per round one call of each slot's round unit (Expand_windows.extract_window) *)
    | Qec_ast.ExtractSurgery (w, rounds, _, _) ->
        List.map
          (fun (u, slots) -> (call_key u, fold (Mul (rounds, Lit slots))))
          (Option.value ~default:[] (Hashtbl.find_opt Expand_windows.window_calls (e.dunit, w)))
    (* a surgery window's split decodes its readout band (Expand_windows.split_window) *)
    | Qec_ast.SplitSurgery (_, _, _, b) -> [ ("decoded:c", fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo))) ]
    (* a fresh |Y+> is one factory request (Expand_states.request_state), with no rounds *)
    | Qec_ast.PrepState (Qec_ast.PSYPlus, Qec_ast.PFresh _) -> [ (magic_key 3, Lit 1) ]
    | Qec_ast.PrepState (_, Qec_ast.PFresh b) ->
        if Hashtbl.mem Expand_checks.preps_before_merge (e.dunit, pp (fold b.Qec_ast.lo)) then []
        else reencode ~port:true e.dcode
    | Qec_ast.PrepState (_, Qec_ast.PFreshOf (code, b)) ->
        if Hashtbl.mem Expand_checks.preps_before_merge (e.dunit, pp (fold b.Qec_ast.lo)) then []
        else reencode ~port:true (code_of (Qec_ast.block_factor (Qec_ast.lanc_of code) b.Qec_ast.lo))
    | Qec_ast.PrepState (_, Qec_ast.PLogical f) -> reencode ~port:false (code_of f)
    | Qec_ast.MeasLogical (f, b) ->
        if
          Expand_operands.is_port f
          || Hashtbl.mem Expand_checks.reads_before_reset (e.dunit, pp (fold b.Qec_ast.lo))
        then []
        else reencode ~port:false (code_of f)
    | Qec_ast.Magic (k, count, _) ->
        [
          ( magic_key
              (match k with Qec_ast.MTState -> 0 | Qec_ast.MCczState -> 1 | Qec_ast.MAutoCczState -> 2),
            count );
        ]
    | Qec_ast.PpmRot { rneg; raxis; _ } when e.dsynth && raxis <> [] ->
        let kinds = List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind) raxis in
        let shape = Rotation_synthesis.shape kinds in
        (* a multi-code file: the walk of the axis' family (one family; P2 refuses an axis over two) *)
        let name =
          if Expand_env.is_multi () then
            Rotation_synthesis.family_rotation_name rneg shape (List.hd raxis).Qec_ast.lfam
          else Rotation_synthesis.rotation_name rneg shape
        in
        [ (call_key name, Lit 1) ]
    | _ -> []
  in
  let rec go (p : Qec_ast.prog) : census =
    match p with
    | Qec_ast.Skip -> []
    | Qec_ast.Stmt s -> stmt s
    | Qec_ast.Seq (a, b) ->
        let x = go a in
        let y = go b in
        at_step "add" (fun () -> cadd x y)
    | Qec_ast.ForRange (v, lo, hi, b) ->
        let seam = e.dseam in
        let c = at_step ("qec loop " ^ v) (fun () -> go b) in
        if e.dseam != seam then e.dseam <- None;
        at_step ("qec sum over " ^ v) (fun () -> cmap (Sysc_prove.sum_range v lo hi) c)
    (* an `expected_fixup` premise replaced this guarded correction *)
    | Qec_ast.Guard (_, b)
      when match Expand_premise.first_merge_name b with
           | Some n -> Hashtbl.mem Expand_premise.premised (e.dunit, "fixup:" ^ n)
           | None -> false ->
        []
    | Qec_ast.Guard (_, b) ->
        let seam = e.dseam in
        let c = go b in
        if e.dseam != seam then e.dseam <- None;
        under_guard c
    (* a `call` premise replaced this call (Expand_premise.lower_premise_calls): no call of it in the listing *)
    | Qec_ast.Call (n, _) when Hashtbl.mem Expand_premise.premised (e.dunit, "call:" ^ n) -> []
    | Qec_ast.Call (n, _) -> [ (call_key n, Lit 1) ]
  in
  go p

type demand_report = {
  units : int;
  cadence : int;
      (* idle entries of a multi-code file, checked as
                                           listing >= the .qec-only demand *)
  exact : int; (* entries where the listing equals the demand *)
  more : (string * string * string * string) list (* unit, entry, listing, demand *);
  unproved : (string * string * string * string) list;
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

(* Option `census-forms` (a check option): L2 reads the listing's census and the demand in one form,
   the nested presences simplified at every depth (`Sysc_prove.simp_presence_deep`) and then the
   literals and like terms of every sum collected (`Gexpr.norm`), both exact over the naturals.
   Pinnacle's pnLoop1: the listing's `1 - ((p - 1) + (1 - (1 - (1 - y))))` is the demand's
   presence p = `1 - (1 - y)`, and its `121 + (33 + (29 + x))` the demand's `183 + x`, inside sums
   the prover keys by their bodies; without the option it splits on them for hours. *)
let census_forms = ref false
let census_form (e : idx) : idx = Gexpr.norm (Sysc_prove.simp_presence_deep (fold e))

(* `census-forms`, then: the summands the census and the demand share are removed before the proof
   (addition over the naturals is cancellative: c + x >= c + y iff x >= y, and so for =).  A product
   of names and literals with a sum is distributed first (exact), so that W1*(a + b) meets
   W1*a + W1*b.  The summands are compared as shared DAGs (`Gexpr.equal_shared`).  pnLoop1's
   `decoded:c`: a common summand of 517 KB over 127 bit-count presences, which the prover
   would normalize for every case it splits. *)
let census_terms (e : idx) : idx list =
  let rec small = function Lit _ | Var _ -> true | Mul (a, b) -> small a && small b | _ -> false in
  let is_sum = function Add _ -> true | _ -> false in
  let rec go (f : idx option) (e : idx) : idx list =
    let by k = Some (match f with None -> k | Some f -> Mul (f, k)) in
    match e with
    | Add (a, b) -> go f a @ go f b
    | Mul (k, s) when small k && is_sum s -> go (by k) s
    | Mul (s, k) when small k && is_sum s -> go (by k) s
    | Lit 0 -> []
    | e -> [ (match f with None -> e | Some k -> Mul (k, e)) ]
  in
  go None (fold e)

let cancel_common (listing : idx) (demand : idx) : idx * idx =
  let rec remove x = function
    | [] -> None
    | y :: r -> if Gexpr.equal_shared x y then Some r else Option.map (fun r -> y :: r) (remove x r)
  in
  let rest_l, rest_d =
    List.fold_left
      (fun (ls, ds) t -> match remove t ds with Some ds -> (ls, ds) | None -> (t :: ls, ds))
      ([], census_terms demand)
      (census_terms listing)
  in
  let sum l = List.fold_left (fun a b -> Add (a, b)) (Lit 0) l in
  (fold (sum (List.rev rest_l)), fold (sum rest_d))

(* A demand of 0 (work the compiler introduces, which the .qec does not name: Pinnacle's surgery
   rounds) is met by every listing, at every valuation: an index expression denotes a natural.  The
   entry is equal when the listing folds to 0, more otherwise (no normal form is computed: one of
   pnLoop1's takes 100 s).  Asked listing >= 0 like any entry, the prover takes, on
   pnLoop1's census of surgery rounds (sums over 127 bit-count presences times table bits),
   minutes per entry and hours per unit. *)
let zero_demand (listing : idx) (demand : idx) : [ `Equal | `More ] option =
  if fold demand <> Lit 0 then None else if fold listing = Lit 0 then Some `Equal else Some `More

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

let demand ?only ~(code : Code.block) ~(data_family : string) ~(extent : idx * idx) (q : Qec_ast.qec_file)
    (f : S.sys_file) : demand_report =
  let synth =
    List.exists
      (fun (g : Qec_ast.gadget) -> Expand_env.has_prefix "synthItem" g.Qec_ast.gname)
      q.Qec_ast.gadgets
  in
  let count formals =
    List.find_map (function Qec_ast.FFam (_, c, v) when v = data_family -> Some c | _ -> None) formals
  in
  let exact = ref 0 and more = ref [] and unproved = ref [] and cadence = ref 0 and at_point = ref 0 in
  (* a multi-code file (Qec_families.is_multi): each unit's typed data families, from its own
     formals, with the codes the file declares *)
  let families formals =
    if not (Qec_families.is_multi q) then None
    else
      Some
        (List.filter_map
           (function
             | Qec_ast.FFam (ty, c, v) when v <> "LogicalAncilla" -> (
                 match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.Qec_ast.codes with
                 | Some b -> Some (v, b, c)
                 | None -> refusal "the family `%s` has the undeclared code `%s`" v ty)
             | _ -> None)
           formals)
  in
  (* the scheduled span of a round helper of the listing (its gadget's `gspan`, a literal) *)
  let dspan name =
    match List.find_opt (fun (g : S.gadget) -> g.S.gname = name) f.S.gadgets with
    | Some g -> ( match fold g.S.gspan with Lit v -> Some v | _ -> None)
    | None -> None
  in
  let unit_ name formals qbody lbody =
    let e =
      {
        dunit = name;
        dcode = code;
        dfamily = data_family;
        dcount = count formals;
        dsynth = synth;
        dfamilies = families formals;
        dspan;
        dcadence = 0;
        dseam = None;
      }
    in
    (* A gadget names its invented frames; the program's start at its .qec extents. *)
    let invented (reg : S.creg) (base : idx) =
      let syn = match reg with S.CSyn -> true | _ -> false in
      if name = "program" then Sysc_prove.geq base (if syn then fst extent else snd extent)
      else List.mem (if syn then Sysc_alloc.frame_is else Sysc_alloc.frame_ic) (Sysc_ir.expr_vars base)
    in
    (* SYSC_L2_TRACE=FILE: the time of each census too *)
    let unit_timed what f =
      match Sys.getenv_opt "SYSC_L2_TRACE" with
      | None -> f ()
      | Some file ->
          let t0 = Unix.gettimeofday () in
          let r = f () in
          let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
          Printf.fprintf oc "%s %s: %.2f s\n" name what (Unix.gettimeofday () -. t0);
          close_out oc;
          r
    in
    let want =
      at_step (name ^ ": census of the .qec") (fun () ->
          unit_timed "census of the .qec" (fun () -> qec_census e qbody))
    in
    let have =
      at_step (name ^ ": census of the listing") (fun () ->
          unit_timed "census of the listing" (fun () -> listing_census ~invented lbody))
    in
    cadence := !cadence + e.dcadence;
    (* per kind of work and guard depth d: the listing's work under at most d guards covers the
       demand under at most d guards (work the listing does unconditionally covers guarded
       demand; work it moves under a guard does not cover unguarded demand) *)
    let split k =
      let rec go k d =
        if Filename.check_suffix k "@guard" then go (Filename.chop_suffix k "@guard") (d + 1) else (k, d)
      in
      go k 0
    in
    let depth_of l =
      List.map
        (fun (k, x) ->
          let b, d = split k in
          (b, d, x))
        l
    in
    let want = depth_of want and have = depth_of have in
    let bases = List.sort_uniq compare (List.map (fun (b, _, _) -> b) (want @ have)) in
    let upto l b d =
      List.fold_left (fun acc (b', d', x) -> if b' = b && d' <= d then fold (Add (acc, x)) else acc) (Lit 0) l
    in
    let rows =
      List.concat_map
        (fun b ->
          let deepest =
            List.fold_left (fun m (b', d', _) -> if b' = b then max m d' else m) 0 (want @ have)
          in
          List.init (deepest + 1) (fun d ->
              ((if d = 0 then b else Printf.sprintf "%s@guard<=%d" b d), upto have b d, upto want b d)))
        bases
    in
    (* judged under the unit's carried preconditions, as C2 and C6 judge it (every call
       establishes them): a placed block index `rv_database + c - 1376` is a truncated
       subtraction that only the carried `1376 <= rv_database + c` makes exact *)
    let under k =
      match Hashtbl.find_opt Expand_env.unit_requires name with
      | None -> k None
      | Some r ->
          let ge, ne = Linear_bounds.facts_of_requires r in
          let c0 = Sysc_prove.empty () in
          let ctx =
            List.fold_left
              (fun c (x, y) ->
                Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
              c0 (Linear_bounds.ge_pairs r)
          in
          (* the same preconditions for the second proof of a demand split (`Presence_split.split_sums`) *)
          let saved = !Presence_split.split_pre in
          Presence_split.split_pre := Linear_bounds.ge_pairs r;
          Fun.protect
            ~finally:(fun () -> Presence_split.split_pre := saved)
            (fun () -> Linear_bounds.with_facts ~ge ~ne (fun () -> k (Some ctx)))
    in
    under @@ fun ctx ->
    List.iter
      (fun (k, h, w) ->
        (* the presences the preconditions decide (as P2 decides them in the unit's body) *)
        (* then sums of a presence that counts, for c free of the binder v (truncated
         subtractions throughout):
           sum_{v < n} [v >= 1] c             = (n - 1) c
           sum_{v < n} [a - (v + k) >= 1] c   = min(n, a - k) c = (n - (n - (a - k))) c
                                                (Lean ProverFacts.presence_count)
           sum_{v < n} [a - (v + k) = 0] c    = (n - (a - k)) c   (the complement)
         a and k free of v.  A loop cut by `presence-split` leaves the listing the right sides
         and the .qec demand the left ones. *)
        let rec presence_sums (e : idx) : idx =
          match e with
          | Sum (v, n, b) -> (
              let n = presence_sums n and b = presence_sums b in
              let free x = not (Gexpr.mentions v x) in
              (* x = a - (v + k): Some (a - k) *)
              let threshold (x : idx) : idx option =
                match x with
                | Sub (a, Var w) when w = v && free a -> Some a
                | (Sub (a, Add (Var w, k)) | Sub (a, Add (k, Var w))) when w = v && free a && free k ->
                    Some (Sub (a, k))
                | _ -> None
              in
              let count (p : idx) : idx option =
                match p with
                | Sub (Lit 1, Sub (Lit 1, Var w)) when w = v -> Some (Sub (n, Lit 1))
                | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Option.map (fun t -> Sub (n, t)) (threshold x)
                | Sub (Lit 1, Sub (Lit 1, x)) -> Option.map (fun t -> Sub (n, Sub (n, t))) (threshold x)
                | _ -> None
              in
              (* the sum is first split over `+` and binder-free factors (exact over the naturals),
               so `Σ (p·8 + 8)·3` meets the demand's `(Σ p)·8·3 + n·8·3` (stream_z, `cx`) *)
              match fold b with
              | Add (x, y) -> Add (presence_sums (Sum (v, n, x)), presence_sums (Sum (v, n, y)))
              | Mul (x, c) when free c -> Mul (presence_sums (Sum (v, n, x)), c)
              | Mul (c, x) when free c -> Mul (c, presence_sums (Sum (v, n, x)))
              | b' when free b' -> Mul (n, b')
              | b' -> ( match count b' with Some k -> k | None -> Sum (v, n, b)))
          | Add (a, b) -> Add (presence_sums a, presence_sums b)
          | Mul (a, b) -> Mul (presence_sums a, presence_sums b)
          | Sub (a, b) -> Sub (presence_sums a, presence_sums b)
          | e -> e
        in
        let decide e =
          let e = if !census_forms then census_form e else e in
          if ctx = None then e
          else fold (presence_sums (fold (Unit_rewrites.decide_presences ~sums:true (fold e))))
        in
        (* SYSC_L2_TRACE=FILE (development): per entry, the time of each step and both sides in full *)
        let trace = Sys.getenv_opt "SYSC_L2_TRACE" in
        let timed what f =
          match trace with
          | None -> f ()
          | Some file ->
              let t0 = Unix.gettimeofday () in
              let r = f () in
              let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
              Printf.fprintf oc "%s %s %s: %.2f s\n" name k what (Unix.gettimeofday () -. t0);
              close_out oc;
              r
        in
        let h = timed "decide listing" (fun () -> decide h)
        and w = timed "decide demand" (fun () -> decide w) in
        (match trace with
        | Some file ->
            let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
            Printf.fprintf oc "%s %s listing: %s\n%s %s demand: %s\n" name k (pp h) name k (pp w);
            close_out oc
        | None -> ());
        (* the entry is reported with both sides whole; with `census-forms` the proof reads them
         without the summands they share *)
        let full_h = h and full_w = w in
        let h, w = if !census_forms then cancel_common h w else (h, w) in
        (* a loop `presence-split` cut leaves the listing two sums where the demand has one, its
         body holding the presences the cut decided: the demand's sum split there too
         (`Presence_split.split_sums`: an identity, every decision proved twice) *)
        let split_demand () =
          let w' = fold (Presence_split.split_sums w) in
          let ok = w' <> w && Sysc_prove.geq ?ctx h w' in
          if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
            Printf.eprintf "[split] L2 %s %s: the demand split %s: %s (listing %s)\n%!" name k
              (if w' = w then "(none)" else pp w')
              (if ok then "proved" else "not proved")
              (pp h);
          ok
        in
        match zero_demand h w with
        | Some `Equal -> incr exact
        | Some `More -> more := (name, k, pp full_h, pp full_w) :: !more
        | None -> (
            let envs = Option.map (fun f -> f name) !l2_point_envs in
            let symbolic () =
              if Sysc_prove.equal ?ctx h w then `Equal
              else if Sysc_prove.geq ?ctx h w then `More k
              else if split_demand () then `More (k ^ " (the demand split as the loop was)")
              else `Open
            in
            let verdict =
              timed "symbolic" (fun () ->
                  match envs with
                  | None -> symbolic ()
                  | Some _ -> Sysc_prove.with_split_fuel l2_split_fuel symbolic)
            in
            let point =
              timed "at the point" (fun () ->
                  match (verdict, envs) with `Open, Some envs -> Some (holds_at_point envs h w) | _ -> None)
            in
            match point with
            | Some (true, ih, iw) ->
                incr at_point;
                if ih = iw && fst ih = match snd ih with Some x -> x | None -> -1 then incr exact
                else
                  more :=
                    ( name,
                      k ^ " (at the parameter point only, `point-checks`)",
                      Sysc_box.pretty ih ^ " at the point",
                      Sysc_box.pretty iw ^ " at the point" )
                    :: !more
            | _ -> (
                match verdict with
                | `Equal -> incr exact
                | `More k' -> more := (name, k', pp full_h, pp full_w) :: !more
                | `Open -> begin
                    (* not proved: sample valuations, to tell a listing that is short from a goal the
           prover cannot close; SYSC_L2_DUMP=FILE appends every such pair in full *)
                    let verdict =
                      match Sysc_prove.sample_violation h w with
                      | Some m -> "SHORT OF THE DEMAND: " ^ m
                      | None -> "no valuation found where the listing is short"
                    in
                    (match Sys.getenv_opt "SYSC_L2_DUMP" with
                    | Some file ->
                        let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
                        Printf.fprintf oc "unit %s\nentry %s\nverdict %s\nlisting %s\ndemand %s\n\n" name k
                          verdict (pp full_h) (pp full_w);
                        close_out oc
                    | None -> ());
                    unproved := (name, k ^ " [" ^ verdict ^ "]", pp full_h, pp full_w) :: !unproved
                  end)))
      rows
  in
  let unchecked = ref [] in
  List.iter
    (fun (g : S.gadget) ->
      match List.find_opt (fun (x : Qec_ast.gadget) -> x.Qec_ast.gname = g.S.gname) q.Qec_ast.gadgets with
      | Some x ->
          if selected only g.S.gname then
            prof "L2" g.S.gname (fun () -> unit_ g.S.gname x.Qec_ast.gformals x.Qec_ast.gbody g.S.gbody)
      | None ->
          (* a window's round unit is checked by C2 row by row and counted by its caller's demand *)
          if not (Expand_env.is_local_helper g.S.gname || Expand_windows.is_window_unit g.S.gname) then
            unchecked := g.S.gname :: !unchecked)
    f.S.gadgets;
  List.iter
    (fun (x : Qec_ast.gadget) ->
      if not (List.exists (fun (g : S.gadget) -> g.S.gname = x.Qec_ast.gname) f.S.gadgets) then
        refusal "the .qec gadget `%s` has no unit in the listing" x.Qec_ast.gname)
    q.Qec_ast.gadgets;
  if selected only "program" then
    prof "L2" "program" (fun () -> unit_ "program" q.Qec_ast.prog_formals q.Qec_ast.body f.S.body);
  {
    units = List.length q.Qec_ast.gadgets + 1;
    cadence = !cadence;
    exact = !exact;
    more = List.rev !more;
    unproved = List.rev !unproved;
    unchecked = List.rev !unchecked;
    at_point = !at_point;
  }

let reset () =
  l2_point_envs := None;
  census_forms := false
