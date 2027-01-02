(* Surgery windows, loops rewritten before planning: levels unrolled, magic in chunks, guarded fix-ups. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands

(* the products under a selector that are not in a window *)
let rec selected_merges (p : prog) : int =
  match p with
  | Stmt (MergeOp (t, _)) -> if List.exists (fun (f : lfactor) -> f.lsel <> None) t then 1 else 0
  | Seq (a, b) -> selected_merges a + selected_merges b
  | ForRange (_, _, _, b) | Guard (_, b) -> selected_merges b
  | _ -> 0

(* one-trip loops become their body, loops of no trip vanish (a body this pass cannot substitute keeps its loop,
   and so does one with a product under a selector: such a product is measured in a window only, and a window is
   made of a loop's trips, be it one) *)
let rec unloop (p : prog) : prog =
  match p with
  | Seq (a, b) -> seq [ unloop a; unloop b ]
  | Guard (ss, b) -> Guard (ss, unloop b)
  | ForRange (v, lo, hi, b) -> (
      let b = unloop b in
      match (number lo, number hi) with
      | Some l, Some h when h <= l -> Skip
      | Some l, Some h when h = l + 1 && selected_merges b = 0 -> (
          try sprog [ (v, Lit l) ] b with Unsupported -> ForRange (v, lo, hi, b))
      | _ -> ForRange (v, lo, hi, b))
  | p -> p

(* `unroll-levels`: a loop of few literal trips whose index stands in an exponent (of a factor's block or label, or of
   an inner loop's bound), or in the bound of a loop inside it, is written out, one copy of its body a trip.  No
   operand of a level of a copy tree is affine in the level, and a layer of a phase grid runs the rows its number
   selects; written out, the loops inside are loops over their own index alone.  A loop whose body is one loop of
   at most one trip (a presence), taken exactly on an interval of its own trips, becomes the loop over that
   interval.  A body this pass cannot substitute keeps its loop. *)
let unroll_levels_max () =
  match Option.bind (Sys.getenv_opt "FORMALRV_UNROLL_LEVELS_MAX") int_of_string_opt with
  | Some n when n >= 1 -> n
  | _ -> 64

let rec in_exponent v (e : idx) : bool =
  match e with
  | Pow (a, b) -> List.mem v (free_vars b) || in_exponent v a
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> in_exponent v a || in_exponent v b
  | _ -> false

let stmt_factors (s : stmt) : lfactor list =
  match s with
  | MergeOp (t, _) | Frame t | CondFrame (_, t) -> t
  | CondMerge (_, a, b) -> a @ b
  | Extract (_, Some e) -> Option.value ~default:[] e.eparents
  | Split (Some sp) -> sp.yields
  | PrepState (_, PLogical f) | MeasLogical (f, _) -> [ f ]
  | _ -> []

let rec level_indexed v (p : prog) : bool =
  match p with
  | Stmt s ->
      List.exists (fun (f : lfactor) -> in_exponent v f.patch || in_exponent v f.logical) (stmt_factors s)
  | Seq (a, b) -> level_indexed v a || level_indexed v b
  | ForRange (w, lo, hi, b) ->
      List.mem v (free_vars lo) || List.mem v (free_vars hi) || (w <> v && level_indexed v b)
  | Guard (_, b) -> level_indexed v b
  | _ -> false

(* for v in [l, h): (for g < P1(v): body1; for g < P2(v): body2; ..), each P a 0/1 literal at every v and 1 exactly
   on an interval, the intervals one after another in the order of the bodies: the loops over those intervals, one
   after another.  Every trip runs the same statements in the same order as before. *)
let presence_interval v l h (b : prog) : prog option =
  let interval (p : prog) =
    match p with
    | ForRange (g, Lit 0, bound, inner) when number bound = None && h - l <= 4096 -> (
        let values = List.init (h - l) (fun i -> number (subst_idx [ (v, Lit (l + i)) ] bound)) in
        if not (List.for_all (fun x -> x = Some 0 || x = Some 1) values) then None
        else
          let ones =
            List.filteri (fun i _ -> List.nth values i = Some 1) (List.init (h - l) (fun i -> l + i))
          in
          match ones with
          | [] -> Some (l, l, g, inner)
          | a :: _ ->
              let n = List.length ones in
              if ones = List.init n (fun i -> a + i) then Some (a, a + n, g, inner) else None)
    | _ -> None
  in
  let items = List.map interval (flatten b) in
  if items = [] || List.mem None items then None
  else
    let items = List.filter (fun (a, c, _, _) -> c > a) (List.filter_map Fun.id items) in
    let rec ordered = function
      | (_, c, _, _) :: ((a, _, _, _) :: _ as rest) -> c <= a && ordered rest
      | _ -> true
    in
    if not (ordered items) then None
    else
      try
        Some
          (seq
             (List.map (fun (a, c, g, inner) -> ForRange (v, Lit a, Lit c, sprog [ (g, Lit 0) ] inner)) items))
      with Unsupported -> None

let rec unroll_levels (p : prog) : prog =
  match p with
  | Seq (a, b) -> seq [ unroll_levels a; unroll_levels b ]
  | Guard (ss, b) -> Guard (ss, unroll_levels b)
  | ForRange (v, lo, hi, b) -> (
      match (number lo, number hi) with
      | Some l, Some h -> (
          (* the interval of a presence first: its loop stays a loop *)
          match presence_interval v l h b with
          | Some q ->
              unloop
                (seq
                   (List.map
                      (function
                        | ForRange (w, a, c, inner) -> ForRange (w, a, c, unroll_levels inner) | q -> q)
                      (flatten q)))
          | None when h - l >= 1 && h - l <= unroll_levels_max () && level_indexed v b -> (
              try seq (List.init (h - l) (fun i -> unroll_levels (unloop (sprog [ (v, Lit (l + i)) ] b))))
              with Unsupported -> ForRange (v, lo, hi, unroll_levels b))
          | None -> ForRange (v, lo, hi, unroll_levels b))
      | _ -> ForRange (v, lo, hi, unroll_levels b))
  | p -> p

(* `magic-chunks`: a loop of literal bounds whose trips each request magic states (a layer of Toffolis) is cut into
   consecutive loops of at most FORMALRV_MAGIC_CHUNK_SIZE requests: the same trips in the same order.  The
   factories of a machine deliver so many states in one of their periods, and the trips whose states are not yet
   made wait for them whatever the loop; cut, each loop has windows of its own, and the fresh blocks of the later
   trips (their states' blocks, their fix-ups' ancillas) are requested when their loop runs, not held from the
   first.  The size is the machine's, which this stage does not read: the caller states it. *)
let magic_chunk_size () =
  match Option.bind (Sys.getenv_opt "FORMALRV_MAGIC_CHUNK_SIZE") int_of_string_opt with
  | Some n when n >= 1 -> n
  | _ -> failwith "--opt magic-chunks: FORMALRV_MAGIC_CHUNK_SIZE (the machine's factories) is not set"

let rec magic_requests (p : prog) : int =
  match p with
  | Stmt (Magic _) -> 1
  | Seq (a, b) -> magic_requests a + magic_requests b
  | Guard (_, b) -> magic_requests b
  | _ -> 0

let rec magic_chunks size (p : prog) : prog =
  match p with
  | Seq (a, b) -> seq [ magic_chunks size a; magic_chunks size b ]
  | Guard (ss, b) -> Guard (ss, magic_chunks size b)
  | ForRange (v, lo, hi, b) -> (
      match (number lo, number hi, magic_requests b) with
      | Some l, Some h, k when k >= 1 && (h - l) * k > size -> (
          let trips = max 1 (size / k) in
          (* a binder a loop: the unit's plans are found by their loops' binders *)
          try
            seq
              (List.init
                 ((h - l + trips - 1) / trips)
                 (fun i ->
                   let w = Printf.sprintf "%s_m%d" v i in
                   ForRange
                     (w, Lit (l + (i * trips)), Lit (min h (l + ((i + 1) * trips))), sprog [ (v, Var w) ] b)))
          with Unsupported -> ForRange (v, lo, hi, b))
      | _ -> ForRange (v, lo, hi, magic_chunks size b))
  | p -> p

(* `masked-fixups`: a guarded fix-up as products under a selector *)

(* `when S: B` in a loop, where B allocates fresh blocks, prepares them, measures products and updates frames
   (R1's fix-up of a Toffoli, `lower_fused`: a block x in |+>, M(P1 Z_x), M(X_x P2), M(Z_x), frames), becomes
   - the allocations and preparations of the fresh blocks, outside the condition;
   - every product with a factor off the fresh blocks, each factor under the selector S: measured when S is 1,
     the identity when it is 0 (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A), with its
     extraction, decodes and split outside the condition;
   - every product on fresh blocks alone (the readout), outside the condition;
   - the frame updates, under `when S`.
   When S is 1 these are B's statements in B's order.  When S is 0, B does nothing; here the fresh blocks are
   prepared and measured among themselves, no product with another qubit is measured, the rounds of an
   extraction measure checks only, and no frame is updated: nothing else is acted on, and no statement outside
   reads an outcome of B (they are B's own records, which only B's frames read).  None when B holds anything else,
   or S is not one positive band of records that B does not write or one cell of the source register. *)
let spread_guard (sel : csel) (body : prog) : prog option =
  let items = flatten body in
  let covers (b : band) e =
    match (number (folded (Sub (e, b.lo))), number (folded (Sub (b.hi, e)))) with
    | Some d, Some d' -> d' >= 1 && same (folded (Add (b.lo, Lit d))) e
    | _ -> false
  in
  let fresh = List.filter_map (function Stmt (Alloc (ALogical, b)) -> Some b | _ -> None) items in
  let is_fresh (f : lfactor) = f.lfam = "LogicalAncilla" && List.exists (fun b -> covers b f.patch) fresh in
  let written =
    List.concat_map
      (function Stmt (MergeOp (_, Some m)) -> [ m.mout ] | Stmt (MeasLogical (_, b)) -> [ b ] | _ -> [])
      items
  in
  let apart (a : band) (b : band) =
    match (number (folded (Sub (a.lo, b.hi))), number (folded (Sub (b.lo, a.hi)))) with
    | Some d, _ when d > 0 || same a.lo b.hi -> true
    | _, Some d when d > 0 || same b.lo a.hi -> true
    | _ -> false
  in
  let positive =
    match sel with
    | SelBits (CRec, sb_, _) -> List.for_all (apart sb_) written
    | SelSrc _ ->
        true (* a cell of the source register: nothing of B stores into it (a store is refused below) *)
    | _ -> false
  in
  match sel with
  | (SelBits (CRec, _, _) | SelSrc _) when fresh <> [] && positive ->
      let out =
        List.map
          (fun p ->
            match p with
            | Stmt (Alloc _ | PrepPlus _ | Extract _ | Decode _ | Split None) -> Some p
            | Stmt (PrepState (_, PFresh b)) when List.exists (fun f -> same_band f b) fresh -> Some p
            | Stmt (MergeOp (t, (Some m as mm)))
              when m.mfan = None && List.for_all (fun (f : lfactor) -> f.lsel = None) t ->
                if List.for_all is_fresh t then Some p
                else Some (Stmt (MergeOp (List.map (fun (f : lfactor) -> { f with lsel = Some sel }) t, mm)))
            | Stmt (Split (Some sp)) when List.for_all (fun (f : lfactor) -> f.lsel = None) sp.yields ->
                if List.for_all is_fresh sp.yields then Some p
                else
                  Some
                    (Stmt
                       (Split
                          (Some
                             {
                               sp with
                               yields = List.map (fun (f : lfactor) -> { f with lsel = Some sel }) sp.yields;
                             })))
            | Stmt (Frame _ | CondFrame _) -> Some (Guard ([ sel ], p))
            | _ -> None)
          items
      in
      if List.mem None out then None else Some (seq (List.filter_map Fun.id out))
  | _ -> None

(* The guards of loop bodies that [spread_guard] takes, spread: all of them, or those whose numbers (in the
   order they are met) are in [only].  With the result, how many such guards the program has. *)
let masked_fixups ?(only : int list option) (p : prog) : prog * int =
  let met = ref 0 in
  let rec go (p : prog) : prog =
    match p with
    | Seq (a, b) ->
        let a = go a in
        let b = go b in
        seq [ a; b ]
    | ForRange (v, lo, hi, b) ->
        ForRange
          ( v,
            lo,
            hi,
            seq
              (List.map
                 (function
                   | Guard ([ sel ], inner) as g -> (
                       match spread_guard sel inner with
                       | Some q ->
                           let k = !met in
                           incr met;
                           if match only with Some l -> List.mem k l | None -> true then q else g
                       | None -> g)
                   | q -> go q)
                 (flatten b)) )
    | p -> p
  in
  let q = go p in
  (q, !met)
