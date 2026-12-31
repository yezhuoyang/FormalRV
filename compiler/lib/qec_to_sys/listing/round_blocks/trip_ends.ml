(* The latest ends of a unit's statements over the trips of the loops around them, for the round-block check (L2b). *)

open Gexpr
open Block_env
open Unit_facts
open Call_scopes
module S = Sys_ast

let reads v e = List.mem v (Sysc_ir.expr_vars e)

(* an upper bound of e over a loop's range, free of its binder (Gexpr.bound_over, as C6's
   span check bounds an end over a loop) *)
let over v lo hi e =
  if not (reads v e) then Some e
  else match Gexpr.bound_over ~v ~lo ~hi e with Some b when not (reads v b) -> Some (fold b) | _ -> None

(* the latest end, over every trip of the scopes [frames] (outermost first; [outer]: the
   facts around them), of an operation that ends at [finish] in its own trip.  A loop of
   period P over [lo, hi): the bound of the end over the range, plus (hi - lo - 1) * P.  A
   declared trip clock: trip v starts at the sum C(v) of the steps before it, so when the
   end fits the trip's own step the loop ends by the sum of all its steps (C6's rule), and
   else by that sum plus the bound of the end. *)
let latest (goals : Block_goals.t) (outer : facts) (frames : frame list) (finish : idx) : idx option =
  let rec go facts = function
    | [] -> Some (fold finish)
    | Arm (_, sel, k) :: rest -> go (arm_facts sel k @ facts) rest
    | Guard _ :: rest -> go facts rest
    | Loop (i, v, lo, hi, per) :: rest -> (
        let facts' = loop_facts v lo hi @ facts in
        match go facts' rest with
        | None -> None
        | Some e ->
            if Sysc_ir.at_most_one lo hi then Some (fold (subst_idx [ (v, lo) ] e))
            else if S.declared_step v per then begin
              (* the binder of a sum, bound there and nowhere free: the same loop summed twice
                  is the same sum; a loop does not nest in itself, and its bounds and step are
                  the listing's, which has no name of this form (B1) *)
              let u = Printf.sprintf "rv_l2bstep%d" i in
              let total = Sum (u, Sub (hi, lo), subst_idx [ (v, Add (lo, Var u)) ] per) in
              if Block_goals.any_geq goals [ (Block_goals.context goals facts', per, e) ] then
                Some (fold total)
              else Option.map (fun b -> fold (Add (b, total))) (over v lo hi e)
            end
            else Option.map (fun b -> fold (Add (b, Mul (Sub (Sub (hi, lo), Lit 1), per)))) (over v lo hi e))
  in
  go outer frames

(* the latest end of a statement over the scopes it does not share with another one ([shared]: how many scopes they
   share), computed once *)
let late (u : t) (key : string) (frames : frame list) (shared : int) (finish : idx) : idx option =
  let key = Printf.sprintf "%s|%d" key shared in
  match Hashtbl.find_opt u.lates key with
  | Some r -> r
  | None ->
      let outer = List.filteri (fun i _ -> i < shared) frames
      and own = List.filteri (fun i _ -> i >= shared) frames in
      let r = latest u.env.goals (facts_of outer @ u.requires) own finish in
      Hashtbl.replace u.lates key r;
      r

(* the facts of a prefix of the call's scopes, as a context *)
let prefix_context (u : t) (frames : frame list) : Sysc_prove.ctx =
  let key = frame_ids frames in
  match Hashtbl.find_opt u.prefix_contexts key with
  | Some c -> c
  | None ->
      let c = Block_goals.context u.env.goals (facts_of frames @ u.requires) in
      Hashtbl.replace u.prefix_contexts key c;
      c

(* a statement as the key of what is proved about it *)
let trip_key (u : t) (key : string) (id : int) (slack : int) : string =
  Printf.sprintf "%s|seq|%s|%d|%d" u.name key id slack

(* an operation ends within the step of its own trip of loop [id] (plus [slack]): every later trip of that loop then
   starts after it.  In the operation's own scopes. *)
let rec within_trip (u : t) (key : string) (frames : frame list) (id : int) (finish : idx) (slack : int) :
    bool =
  (slack <> 0 && within_trip u key frames id finish 0)
  ||
  let goals = u.env.goals and key = trip_key u key id slack in
  match Hashtbl.find_opt u.env.apart key with
  | Some r -> r
  | None ->
      let r =
        match from id frames with
        | (Loop (_, v, lo, hi, per) as l) :: inner ->
            let facts = facts_of (before id frames @ [ l ]) @ u.requires in
            let ctx = Block_goals.context goals (facts_of frames @ u.requires) in
            let step = fold (Add (per, Lit slack)) in
            let plain = [ (ctx, step, fold (Add (finish, offset_max inner))) ] in
            Block_goals.quick goals plain
            || (match latest goals facts inner finish with
               | Some e ->
                   let c = Block_goals.context goals facts in
                   Block_goals.any_geq goals
                     ((c, step, e)
                     ::
                     (if reads v per then []
                      else match over v lo hi e with Some b -> [ (c, step, b) ] | None -> []))
               | None -> false)
            || Block_goals.run goals plain 1 || Block_goals.run goals plain 2
        | _ -> false
      in
      Hashtbl.replace u.env.apart key r;
      r

(* `within_trip` of the statement is already answered, with true, for every slack: its answer without slack is kept and
   is true (the first thing `within_trip` reads).  No goal is put. *)
let within_trip_known (u : t) (key : string) (id : int) : bool =
  Hashtbl.find_opt u.env.apart (trip_key u key id 0) = Some true
