(* `masked-fixups`: the record bit that the product of a trip is under, as a function of the trip.

   Where that bit is the outcome of a merge of the same loop, and a window measures the merge, it is a bit of
   that window's outcomes.  Any other selector must be one record bit itself: the staged compiler takes one. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_plan

type t = { v : string; lo : int; hi : int; mask : csel option; merge : moved option }

let create v lo hi ~(moved : moved list) (pr : product) (mv : moved) : t =
  let outcome_of (b : band) (m : moved) =
    m.lo = lo && m.hi = hi && m != mv
    && affine ~range:(lo, hi) v b.lo = Some (m.pitch, m.out)
    && affine ~range:(lo, hi) v b.hi = Some (m.pitch, m.out + 2)
  in
  let merge =
    match pr.mask with Some (SelBits (CRec, b, _)) -> List.find_opt (outcome_of b) moved | _ -> None
  in
  { v; lo; hi; mask = pr.mask; merge }

let one_bit (t : t) (mask : csel) : csel =
  let affine = affine ~range:(t.lo, t.hi) t.v in
  match mask with
  | SelSrc _ -> mask
  | SelBits (CRec, b, _) -> (
      match (affine b.lo, affine b.hi) with
      | Some (p, l), Some (p', h) when p = p' && h = l + 1 -> mask
      | _ -> raise Unselectable)
  | _ -> raise Unselectable

(* The bit of trip [e] among the outcomes of a segment of the merge *)
let bit (m : moved) (first, _, base, slope) (e : idx) : csel =
  let at = folded (Add (base, Mul (Lit slope, Sub (e, Lit first)))) in
  SelBits (CRec, { lo = at; hi = folded (Add (at, Lit 1)) }, m.depth)

(* One form for the trips r1 .. r2, when there is one: one window or run of the merge holds them all. *)
let over (t : t) r1 r2 : (idx -> csel) option =
  match (t.mask, t.merge) with
  | None, _ -> None
  | Some mask, None ->
      let mask = one_bit t mask in
      Some (fun e -> ssel [ (t.v, e) ] mask)
  | Some _, Some m ->
      Option.map (bit m) (List.find_opt (fun (first, last, _, _) -> first <= r1 && r2 <= last) m.segs)

let at (t : t) r : csel option =
  match (t.mask, over t r r) with
  | None, _ -> None
  | Some _, Some form -> Some (form (Lit r))
  | Some mask, None -> Some (ssel [ (t.v, Lit r) ] (one_bit t mask))

(* The products of the trips r1 .. r2 can be one family. *)
let uniform (t : t) r1 r2 : bool = t.mask = None || over t r1 r2 <> None

(* The trips cut where the form changes: at the ends of the merge's windows *)
let stretches (t : t) : (int * int * (idx -> csel) option) list =
  match (t.mask, t.merge) with
  | Some _, Some m ->
      let rec go r =
        if r >= t.hi then []
        else
          match List.find_opt (fun (first, last, _, _) -> first <= r && r <= last) m.segs with
          | Some (_, last, _, _) ->
              let last = min last (t.hi - 1) in
              (r, last, over t r last) :: go (last + 1)
          | None -> (r, r, Option.map (fun selector _ -> selector) (at t r)) :: go (r + 1)
      in
      go t.lo
  | _ -> [ (t.lo, t.hi - 1, over t t.lo (t.hi - 1)) ]
