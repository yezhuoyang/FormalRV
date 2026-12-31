(* A loop of one call printed as ranges of its index (`call-ranges`). *)

open Gexpr
open Sysc_ir
open Presence_split

(* Optimization `call-ranges` (design 4.6a, S5).  A loop whose body is one call

     for lo <= v < hi: call g(args(v))

   with lo the literal 0 is printed as consecutive loops over ranges of its index, at the literals
   0 < b1 < ... < bn:

     for 0 <= v < min(hi, b1) ; for min(hi, b1) <= v < min(hi, b2) ; ... ; for min(hi, bn) <= v < hi

   The ranges are consecutive and end at hi whatever hi is (min(hi, b) is nondecreasing in b and
   at most hi), so the trips and their order are the original's at every valuation: the cut
   points decide only the cost.  They are chosen where the callee changes its form with the
   argument (`distance-loops` gives a callee two outer loops of which one runs, by how far the
   trip is into its window; a wire pair that straddles two code blocks), so that a reader of the
   listing meets, on each printed range, a callee whose loop bounds and block indices have one
   value: the resource VM then walks the callee once per range.  A point chosen badly costs a
   looser bound in that reader, never a different program.

   Checked in the pass: each bound is at most the next (Sysc_prove, a truncated subtraction split
   by cases) and the work census of the ranges equals the loop's. *)
let range_cuts = ref 0
let range_refused = ref 0

let cut_ranges (points : int list) (p : prog) : prog option =
  match p with
  (* a loop from 0: L2 joins the ranges back into the one loop only then
     (`Work_census.range_pair` proves the bounds in order without a context) *)
  | For (v, (Lit 0 as l), hi, (Call _ as body)) when not (List.mem v (expr_vars hi)) ->
      let lo = 0 in
      let points = List.sort_uniq compare (List.filter (fun b -> b > lo) points) in
      if points = [] then None
      else begin
        let clip b = fold (Sub (hi, Sub (hi, Lit b))) in
        (* min hi b *)
        let bounds = (l :: List.map clip points) @ [ hi ] in
        let rec pairs = function a :: (b :: _ as r) -> (a, b) :: pairs r | _ -> [] in
        (* every bound but the first is min(hi, b) or hi: at most hi; the first is the literal lo *)
        let ordered =
          List.for_all (fun (a, b) -> a == l || try Sysc_prove.geq b a with _ -> false) (pairs bounds)
        in
        let cut = seq_all (List.map (fun (a, b) -> For (v, a, b, body)) (pairs bounds)) in
        if ordered && same_census p cut then (
          incr range_cuts;
          Some cut)
        else (
          incr range_refused;
          None)
      end
  | _ -> None

(* Where `call-ranges` cuts: the points, found at the parameter point.

   What a reader of the listing needs on one printed range is a callee that does the same thing at
   every trip, up to what is affine in the index: the same loops running, the same words walked,
   the same code blocks touched.  The values that decide this are few kinds of subterm of the
   callee's indices (`regime_terms`): a quotient by a literal (a block index), a table entry or
   prefix maximum (a word's length, its items), and of every loop whether it runs a trip.
   A unit's `regime` is the list of these values over its formals, each with the loops of the
   unit it is read under; a call's is its callee's at the arguments.

   For a loop of one call the values are evaluated at every value of the loop's index (the
   parameter point gives the numbers; a loop a value is read under is enumerated), and the loop
   is cut where one of the callee's own loops starts or stops running, and at the first and the
   last index of every stretch in which the list of values changes at each index.  Only a value that reads the index counts: one
   that reads it directly, or under a loop of a literal number of trips whose range moves with
   the index.  (A loop whose trip count grows with the index, such as the far loop of
   `distance-loops`, touches the same blocks at the same trips whatever the index; it is not a
   change of form.)  A value that cannot be evaluated, or is read at too many trips, is not a
   reason to refuse: the first is left out, the second makes its trip a range of its own.

   None of this is checked, and none needs to be: `cut_ranges` prints the same program for any
   points.  A point missed or one too many costs the listing's reader a looser bound or a few
   more ranges. *)
type regime_atom = {
  binders : (string * idx * idx) list (* the loops whose index the value reads, outermost first *);
  guards : (idx * idx) list;
      (* the ranges of the other loops it stands in: it is read
                                             only where each of them runs a trip *)
  value : idx;
  count : bool;
}
(* a loop's trip count: read as none or some *)

exception Regime_limit

let regime_limit = 20_000 (* values of one unit *)
let regime_enum = 4096 (* evaluations of one value at one trip *)
let regime_budget = 20_000_000 (* evaluations for one loop *)
let regime_spent = ref 0
let regime_counter = ref 0
let regime_memo : (string, regime_atom list option) Hashtbl.t = Hashtbl.create 64

let regime_terms (e : idx) : idx list =
  let seen = PhysNode.create 16 and out = ref [] in
  let rec go (e : idx) =
    match e with
    | Lit _ | Var _ -> ()
    | _ when PhysNode.mem seen e -> ()
    | _ -> (
        PhysNode.replace seen e ();
        match e with
        | Div (x, Lit g) when g >= 2 ->
            out := e :: !out;
            go x
        | Arr (_, j) ->
            out := e :: !out;
            go j
        | TableMax (_, b) ->
            out := e :: !out;
            go b
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
            go a;
            go b
        | IfLt (a, b, c, d) ->
            go a;
            go b;
            go c;
            go d
        | RecBand (a, b, c) ->
            go a;
            go b;
            go c
        | Sum (_, n, _) -> go n
        | Lit _ | Var _ -> ())
  in
  go e;
  !out

let op_indices (o : op) : idx list =
  let q = function QD e | QG (_, e) | QA e | QP e -> e in
  let b = function BQ (_, lo, n) | BI (_, lo, n) | BA (_, lo, n) -> [ lo; n ] | BS (_, i) -> [ i ] in
  match o with
  | G1 (_, x) -> [ q x ]
  | G2 (_, x, y) -> [ q x; q y ]
  | Meas (_, x, r) -> q x :: b r
  | Decode (r, bs, _) -> r :: List.concat_map b bs
  | Frame (bs, sites) -> List.concat_map b bs @ List.map (fun (x, _) -> q x) sites
  | Parity (_, n, _, _, d, bits) -> n :: bits :: b d
  | Magic (_, out, work) -> List.map q out @ List.map q work
  | Rotate (_, e, mg, r, bits, sites) -> e :: mg :: r :: bits :: List.map (fun (x, _) -> q x) sites
  | Req _ | Rel _ -> []
  | Route qs -> List.map q qs
  | Premise (_, qs, bs) -> List.map q qs @ List.concat_map b bs
  | ReqA (x, n, _) | RelA (x, n, _) -> [ x; n ]

(* the names a value reads that are not its own loops' indices *)
let regime_free (a : regime_atom) : string list =
  let own = List.map (fun (v, _, _) -> v) a.binders in
  List.filter
    (fun x -> not (List.mem x own))
    (List.concat_map expr_vars
       ((a.value :: List.concat_map (fun (_, l, h) -> [ l; h ]) a.binders)
       @ List.concat_map (fun (l, h) -> [ l; h ]) a.guards))

let regime_dedupe (atoms : regime_atom list) : regime_atom list =
  let seen = Hashtbl.create 64 in
  let kept =
    List.filter
      (fun a ->
        if Hashtbl.mem seen a then false
        else (
          Hashtbl.replace seen a ();
          true))
      atoms
  in
  if List.length kept > regime_limit then raise Regime_limit;
  kept

let rec regime_of_prog (callee : string -> (string list * prog) option) (p : prog) : regime_atom list =
  let plain e =
    List.map (fun t -> { binders = []; guards = []; value = t; count = false }) (regime_terms e)
  in
  match p with
  | Skip | Def _ | IDef _ -> []
  | Op o -> List.concat_map plain (op_indices o)
  | Seq _ ->
      (* in constant stack: a sequence can hold hundreds of thousands of statements *)
      regime_dedupe
        (List.fold_left (fun acc it -> List.rev_append (regime_of_prog callee it) acc) [] (items p))
  | Guard (_, b) | GuardNot (_, b) -> regime_of_prog callee b
  | Cases (sel, arms) ->
      regime_dedupe
        (plain sel
        @ (match sel with
          | Sub (Lit 1, Sub (Lit 1, _)) -> [ { binders = []; guards = []; value = sel; count = false } ]
          | _ -> [])
        @ List.concat_map (fun (_, a) -> regime_of_prog callee a) arms)
  | Call (g, args) -> (
      List.concat_map plain args
      @
      match regime_of_unit callee g with
      | Some (formals, atoms) when List.length formals = List.length args ->
          let env = List.combine formals args in
          let s e = fold (subst_idx env e) in
          List.map
            (fun a ->
              {
                a with
                binders = List.map (fun (v, lo, hi) -> (v, s lo, s hi)) a.binders;
                guards = List.map (fun (lo, hi) -> (s lo, s hi)) a.guards;
                value = s a.value;
              })
            atoms
      | _ -> [])
  | For (v, lo, hi, b) ->
      incr regime_counter;
      let v' = Printf.sprintf "rv_rg%d" !regime_counter in
      let s e = if List.mem v (expr_vars e) then fold (subst_idx [ (v, Var v') ] e) else e in
      (* a value inside the loop is read only where the loop runs: under the loop's index when
         it (or a range it stands in) reads the index, else under the loop's range alone *)
      let inner =
        List.map
          (fun a ->
            let a =
              {
                a with
                binders = List.map (fun (w, l, h) -> (w, s l, s h)) a.binders;
                guards = List.map (fun (l, h) -> (s l, s h)) a.guards;
                value = s a.value;
              }
            in
            let reads =
              List.exists
                (fun e -> List.mem v' (expr_vars e))
                ((a.value :: List.concat_map (fun (_, l, h) -> [ l; h ]) a.binders)
                @ List.concat_map (fun (l, h) -> [ l; h ]) a.guards)
            in
            if reads then { a with binders = (v', lo, hi) :: a.binders }
            else { a with guards = (lo, hi) :: a.guards })
          (regime_of_prog callee b)
      in
      regime_dedupe
        ({ binders = []; guards = []; value = fold (Sub (hi, lo)); count = true }
        :: (plain lo @ plain hi @ inner))

(* a unit's values that read a formal (any other is the same at every call) *)
and regime_of_unit callee (g : string) : (string list * regime_atom list) option =
  match callee g with
  | None -> None
  | Some (formals, body) -> (
      match Hashtbl.find_opt regime_memo g with
      | Some (Some atoms) -> Some (formals, atoms)
      | Some None -> None (* a call of the unit inside itself, or a unit over the limit *)
      | None -> (
          Hashtbl.replace regime_memo g None;
          match regime_of_prog callee body with
          | atoms ->
              let atoms =
                List.filter (fun a -> List.exists (fun x -> List.mem x formals) (regime_free a)) atoms
              in
              Hashtbl.replace regime_memo g (Some atoms);
              Some (formals, atoms)
          | exception Regime_limit -> None))

(* The values of one atom at an environment: the loops whose index it reads enumerated, each
   range's trip count first; nothing where a loop it stands in runs no trip (a range is looked at
   as soon as the indices it reads have values, so an empty one costs one evaluation).  None:
   read at more than `regime_enum` trips. *)
let regime_value (env : string -> int) (a : regime_atom) : int list option =
  let out = ref [] and n = ref 0 in
  let exception Many in
  let names = List.map (fun (v, _, _) -> v) a.binders in
  (* a range's level: how many of the leading indices must have a value before it can be read *)
  let level (lo, hi) =
    let vs = expr_vars lo @ expr_vars hi in
    snd (List.fold_left (fun (i, lv) x -> (i + 1, if List.mem x vs then i + 1 else lv)) (0, 0) names)
  in
  let guards = List.map (fun g -> (level g, g)) a.guards in
  let runs env k =
    List.for_all
      (fun (lv, (lo, hi)) -> lv <> k || try idx_eval env hi - idx_eval env lo >= 1 with _ -> true)
      guards
  in
  let rec go env k binders =
    incr regime_spent;
    if !regime_spent > regime_budget then raise Regime_limit;
    if runs env k then
      match binders with
      | [] ->
          let x = try idx_eval env a.value with _ -> -1 in
          out := (if a.count then min x 1 else x) :: !out
      | (v, lo, hi) :: rest -> (
          match try Some (idx_eval env lo, idx_eval env hi) with _ -> None with
          | None -> out := -2 :: !out
          | Some (l, h) ->
              out := max 0 (h - l) :: !out;
              if h - l > regime_enum then raise Many;
              for j = l to h - 1 do
                incr n;
                if !n > regime_enum then raise Many;
                go (fun x -> if x = v then j else env x) (k + 1) rest
              done)
  in
  try
    go env 0 a.binders;
    Some !out
  with Many -> None

(* The points at which `for lo <= v < hi: body` changes its form, hi and every name read at the
   numbers `env` gives.  [] when the loop is too long, a name has no number, or nothing reads v. *)
let regime_points (callee : string -> (string list * prog) option) (env : string -> int) (v : string)
    (lo : int) (hi : idx) (body : prog) : int list =
  match try Some (idx_eval env hi) with _ -> None with
  | Some top when top - lo >= 2 && top - lo <= 200_000 -> (
      let reads_index (a : regime_atom) =
        List.mem v (expr_vars a.value)
        || List.exists
             (fun (w, l, h) ->
               List.mem w (expr_vars a.value)
               && (List.mem v (expr_vars l) || List.mem v (expr_vars h))
               && match fold (Sub (h, l)) with Lit _ -> true | _ -> false)
             a.binders
      in
      match List.filter reads_index (regime_of_prog callee body) with
      | exception Regime_limit -> []
      | [] -> []
      | atoms -> (
          regime_spent := 0;
          let atoms = Array.of_list atoms in
          let at k = Array.map (regime_value (fun x -> if x = v then k else env x)) atoms in
          (* SYSC_SPLIT_TRACE: how often each value changes or is read at too many trips *)
          let tracing = Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None in
          let changes = Array.make (Array.length atoms) 0 and many = Array.make (Array.length atoms) 0 in
          let report (found : int) =
            if tracing then begin
              Printf.eprintf "[ranges]   %d values read the index, %d points, %d evaluations\n"
                (Array.length atoms) found !regime_spent;
              let order =
                List.sort
                  (fun a b -> compare (changes.(b) + many.(b)) (changes.(a) + many.(a)))
                  (List.init (Array.length atoms) (fun j -> j))
              in
              List.iteri
                (fun n j ->
                  if n < 24 && changes.(j) + many.(j) > 0 then
                    Printf.eprintf "[ranges]   changes %d, too many trips %d, under %d loops%s: %s\n"
                      changes.(j) many.(j) (List.length atoms.(j).binders)
                      (if atoms.(j).count then " (a trip count)" else "")
                      (let t = pp atoms.(j).value in
                       if String.length t > 160 then String.sub t 0 160 ^ "..." else t))
                order;
              prerr_string "";
              flush stderr
            end
          in
          try
            (* at index k: `moved`, some value differs from index k - 1 (one read at too many
                 trips counts as differing); `turned`, one of the callee's own loops starts or
                 stops running (a trip count read under no loop) *)
            let moved = Array.make (top + 1) false and turned = Array.make (top + 1) false in
            let prev = ref (at lo) in
            for k = lo + 1 to top - 1 do
              let cur = at k in
              Array.iteri
                (fun j c ->
                  match (c, !prev.(j)) with
                  | None, _ ->
                      many.(j) <- many.(j) + 1;
                      moved.(k) <- true
                  | _, None -> moved.(k) <- true
                  | Some x, Some y ->
                      if x <> y then begin
                        changes.(j) <- changes.(j) + 1;
                        moved.(k) <- true;
                        if atoms.(j).count && atoms.(j).binders = [] then turned.(k) <- true
                      end)
                cur;
              prev := cur
            done;
            (* A stretch of indices at each of which something moves (the first trips of a
                 window, the trips whose wires straddle two blocks) is one range, from its first
                 index to its last: no two of its trips are alike, so a reader walks them one by
                 one whether they are printed as one range or as many, and every printed range is
                 a pair of address frames more for the allocation check to separate (126 ranges of
                 CainXu2026's transform: that check alone runs for over 12 minutes).  A turn is
                 always a cut: on a range across it a reader would charge both of the callee's
                 loops at every trip. *)
            let points = ref [] in
            for k = lo + 1 to top - 1 do
              if turned.(k) || (moved.(k) && not moved.(k - 1)) || (moved.(k) && not moved.(k + 1)) then
                points := k :: !points
            done;
            report (List.length !points);
            if List.length !points > 1024 then [] else List.rev !points
          with Regime_limit ->
            report (-1);
            []))
  | _ -> []

(* Every loop among a unit's statements whose body is one call of a unit in `callees` (the units
   `distance-loops` cut: the ranges separate the forms it gave them), cut at the points
   `points_of` gives it. *)
let call_ranges ~(callees : string list) (points_of : string -> int -> idx -> prog -> int list) (p : prog) :
    prog =
  seq_all
    (List.map
       (fun it ->
         match it with
         | For (v, Lit lo, hi, (Call (g, _) as body)) when List.mem g callees -> (
             match points_of v lo hi body with
             | [] -> it
             | points -> ( match cut_ranges points it with Some q -> q | None -> it))
         | _ -> it)
       (items p))

let reset () =
  range_cuts := 0;
  range_refused := 0;
  regime_counter := 0;
  regime_spent := 0;
  Hashtbl.reset regime_memo
