(* L2: the rounds that `--maintenance explicit` demands for the blocks an extraction does not cover (Work_census
   states the counts). *)

open Gexpr
open Listing_walk
open Work_census
open Demand_env

(* What one extraction does: its rounds, its phase, and the slots and the family it runs a round helper for. *)
type extraction = {
  rounds : idx;
  phase : string option;
  slots : (Qec_ast.lfactor * idx * idx) list;
  fan : Qec_ast.fan option;
}

(* ceil(a / p) for a period p *)
let ceil_div (a : idx) (p : idx) : idx =
  match fold p with Lit 1 -> a | p -> fold (Div (Add (a, Sub (p, Lit 1)), p))

(* [idle] blocks of code [c] over an extraction of [base] rounds of its base phase: every check each round, or each
   phase at its period, on [all] blocks where the extraction runs another phase. *)
let maintain (e : t) (x : extraction) (c : Code.block) ~(base : idx) ~(idle : idx) ~(all : idx) : census =
  let covers ph = match x.phase with None -> true | Some q -> q = ph in
  match c.Code.phases with
  | [] ->
      [
        (added_entry e ~port:false c, fold (Mul (base, idle)));
        ("decoded:syndrome+", fold (Mul (Mul (base, idle), Lit (Code.check_count c))));
      ]
  | phases ->
      List.fold_left
        (fun acc (ph : Code.phase) ->
          let trips = ceil_div base ph.Code.period in
          let blocks = if covers ph.Code.pname then idle else all in
          cadd acc
            [
              (added_entry e ~port:false ~phase:ph.Code.pname c, fold (Mul (trips, blocks)));
              ( "decoded:syndrome+",
                fold (Mul (Mul (trips, blocks), Lit (phase_checks c (Some ph.Code.pname)))) );
            ])
        [] phases

(* The number of blocks of family [fam] that the extraction surely covers. *)
let surely_covered (e : t) (x : extraction) (fam : string) : int =
  List.length
    (List.filter
       (fun ((f : Qec_ast.lfactor), first, _) ->
         (not (Expand_operands.is_port f)) && fold first = Lit 1 && ((not (is_multi e)) || f.lfam = fam))
       x.slots)

(* The extraction's wall time per round, as the schedule runs it: every slot's round helper one after another
   (Expand_extract.by_slot). *)
let wall_per_round (e : t) (x : extraction) : idx =
  let helper_span (f : Qec_ast.lfactor) =
    let helper =
      Expand_env.round_helper_name ?code:(tag e (code_of e f)) ~port:(Expand_operands.is_port f) x.phase
    in
    match e.span helper with
    | Some v -> v
    | None ->
        refusal
          "the idle maintenance of an extraction needs the scheduled span of the round helper `%s`, which \
           the listing does not have as a literal"
          helper
  in
  let members =
    match x.fan with
    | Some fn -> Mul (fold (Sub (fn.fhi, fn.flo)), Lit (helper_span fn.ffactor))
    | None -> Lit 0
  in
  fold
    (List.fold_left
       (fun acc (f, first, _) -> if fold first = Lit 0 then acc else Add (acc, Lit (helper_span f)))
       members x.slots)

(* The span of the helper that counts a code's base rounds (Expand_maintenance.maintain_register): its unphased one,
   its period-1 phase's, else the shortest. *)
let base_span (e : t) (c : Code.block) : int option =
  let span phase = e.span (Expand_env.round_helper_name ~code:c.Code.name ~port:false phase) in
  match c.Code.phases with
  | [] -> span None
  | phases -> (
      let spans =
        List.map (fun (ph : Code.phase) -> (fold ph.Code.period, span (Some ph.Code.pname))) phases
      in
      match List.find_opt (fun (p, _) -> p = Lit 1) spans with
      | Some (_, s) -> s
      | None ->
          if List.exists (fun (_, s) -> s = None) spans then None
          else Some (List.fold_left (fun m (_, s) -> min m (Option.get s)) max_int spans))

(* The entry of a code's base rounds: its unphased helper's, or its period-1 phase's. *)
let base_entry (e : t) (c : Code.block) : string option =
  let entry phase = round_key ~port:false ~code:(tag e c) ~phase in
  match c.Code.phases with
  | [] -> Some (entry None)
  | phases ->
      Option.map
        (fun (ph : Code.phase) -> entry (Some ph.Code.pname))
        (List.find_opt (fun (ph : Code.phase) -> fold ph.Code.period = Lit 1) phases)

(* The idle rounds of each data family of a multi-code file, which follow the extraction's wall time. *)
let of_families (e : t) (x : extraction) (families : (string * Code.block * idx) list) : census =
  (* the entries of the round helpers the extraction itself runs (the slots surely present: a slot under a symbolic
     presence, or a family member under its mask, may not run) *)
  let run =
    List.filter_map
      (fun (f, first, _) -> if fold first = Lit 1 then Some (rounds_entry e ?phase:x.phase f) else None)
      x.slots
  in
  let wall = wall_per_round e x in
  let base_rounds c =
    match base_span e c with
    | Some span ->
        (* ceil(rounds * wall / span), written out here, not P2's function *)
        if fold wall = Lit span then x.rounds
        else fold (Div (Add (Mul (x.rounds, wall), Lit (span - 1)), Lit (max 1 span)))
    | None -> (
        match base_entry e c with
        | Some k when List.mem k run -> x.rounds
        | _ ->
            (* one round, when there is one *)
            fold (Sub (Lit 1, Sub (Lit 1, x.rounds))))
  in
  List.fold_left
    (fun acc (fam, c, count) ->
      let idle = fold (Sub (count, Lit (surely_covered e x fam))) in
      let demand = maintain e x c ~base:(base_rounds c) ~idle ~all:count in
      e.cadence <- e.cadence + List.length demand;
      cadd acc demand)
    [] families

let of_extraction (e : t) (x : extraction) : census =
  if not !Expand_maintenance.explicit_maintenance then []
  else
    match (e.families, e.count) with
    | Some families, _ -> of_families e x families
    | None, None -> []
    | None, Some count ->
        let idle = fold (Sub (count, Lit (surely_covered e x e.family))) in
        maintain e x e.code ~base:x.rounds ~idle ~all:count
