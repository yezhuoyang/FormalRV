(* `frame-loops` (C-frame): a frame carried around a loop or past a join.

   A loop whose body leaves the frame C (its trailing quarters, which do not read the index) of order m (C^m the
   identity, signed; m <= 8, found by composing) carries the frame C^k.F into trip k: the body becomes a choice on
   (v - lo) mod m, arm r the body conjugated by C^r.F, each arm checked to leave C^(r+1).F. The frame after the loop
   is C^(n mod m).F when the trip count n is a number, its quarters' capsules taken at the first trip's private slots
   (free once the loop is over); otherwise it is materialized by a choice on n mod m. A join whose arms leave the same
   frame carries it past the join; arms that differ each materialize their own. *)

open Gexpr
open Qppm_ast
open Frame_quarters
open Frame_scope

(* The loop or the join stays as it is. *)
exception Kept

let largest_order = 8
let same scope a b = is_identity scope (Frame_flush.inverse b @ a)
let power frame k = List.concat (List.init k (fun _ -> frame))

let reads_index v frame =
  List.exists (fun q -> List.exists (fun f -> Prog.mentions_e v f.qubit) q.rotation.raxis) frame

(* The choice of arm r when [selector] is r. *)
let choice selector arms =
  let rec go r = function
    | [] -> Nop
    | [ arm ] -> arm
    | arm :: more -> Ite (PIsZero (if r = 0 then selector else Sub (selector, Lit r)), arm, go (r + 1) more)
  in
  go 0 arms

(* The least m > 1 whose power of [frame] is the identity. *)
let order scope frame =
  let rec go k =
    if k > largest_order then raise Kept else if is_identity scope (power frame k) then k else go (k + 1)
  in
  match go 1 with 1 -> raise Kept | m -> m

(* [region]'s body reads the frame as imported quarters: it must not materialize one. *)
let imported frame = List.map (fun q -> { q with original = import_marker "frame-loop" }) frame

let loop (region : region) scope frame v lo hi body =
  if reads_index v frame then raise Kept;
  let before = scope.pass.report in
  let trip = in_trip scope v lo hi in
  let _, left = traced region trip [] body in
  if left = [] || reads_index v left then raise Kept;
  let m = order scope left in
  (* the reading that found the frame counted nothing that stays *)
  scope.pass.report <- before;
  let arm r =
    let out, after = traced region trip (imported (power left r @ frame)) body in
    if same scope after (power left (r + 1) @ frame) then out else raise Kept
  in
  let loop = ForRange (v, lo, hi, choice (Mod (Sub (Var v, lo), Lit m)) (List.init m arm)) in
  let first_trip = List.map (fun q -> { q with original = Grid_layers.subst_ast v lo q.original }) left in
  boundary scope "loop frame carried";
  match canonical (Sub (hi, lo)) with
  | Lit n -> (loop, power first_trip (n mod m) @ frame)
  | n ->
      let exit r = Frame_flush.flush scope "loop exit" (power first_trip r @ frame) in
      (seq_all [ loop; choice (Mod (n, Lit m)) (List.init m exit) ], [])

let join (region : region) scope frame g a b =
  let before = scope.pass.report in
  let both scope read =
    let a = read (in_arm scope g true) a in
    (a, read (in_arm scope g false) b)
  in
  let (out_a, left_a), (out_b, left_b) =
    both { scope with in_loop = true } (fun scope -> traced region scope frame)
  in
  if left_a = [] && left_b = [] && frame = [] then raise Kept;
  if same scope left_a left_b then (Ite (g, out_a, out_b), left_a)
  else begin
    scope.pass.report <- before;
    let a, b =
      both { scope with in_loop = false } (fun scope ->
          region ~leave:(Frame_flush.flush scope "region exit") scope frame)
    in
    (Ite (g, a, b), [])
  end

let guarded (region : region) scope frame body rebuild =
  let out, left = traced region { scope with in_loop = true } frame body in
  if (left = [] && frame = []) || not (same scope left frame) then raise Kept else (rebuild out, frame)

(** A loop or a join at [head] after [frame]: what it becomes and the frame after it. None, with the report as
    before, when the frame cannot be carried. *)
let carried (region : region) scope frame head =
  let before = scope.pass.report in
  try
    match head with
    | ForRange (v, lo, hi, body) -> Some (loop region scope frame v lo hi body)
    | Ite (g, a, b) -> Some (join region scope frame g a b)
    | Cond (c, b) -> Some (guarded region scope frame b (fun b -> Cond (c, b)))
    | CondNot (c, b) -> Some (guarded region scope frame b (fun b -> CondNot (c, b)))
    | _ -> None
  with Kept | Refused _ | Import_failed _ | Grid_layers.Unsupported _ ->
    scope.pass.report <- before;
    None
