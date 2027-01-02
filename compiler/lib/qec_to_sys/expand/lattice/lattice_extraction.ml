(* Lattice surgery: the extraction rounds of merged patches. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
module Rounds = Lattice_rounds

(* A block whose slot is surely present is in one unit of its own checks and faces; another's own checks are under
   its presence, apart from its faces. *)
let own_checks (x : Rounds.t) : prog list =
  let of_unit = function
    | Lattice_records.Own block, unit_ when x.merged block = None ->
        let factor = x.merge.fixed.(block) in
        let presence, before = Lattice_target.slot x.env x.target factor in
        Some
          (when_present x.env presence
             (Lattice_unit.call x.merge (Lazy.force unit_) ~dbase:(block_base x.env factor) ~seg:(Lit block)
                ~cbase:(Rounds.declared x before)))
    | _ -> None
  in
  if x.pair <> None then [] else List.filter_map of_unit x.merge.units.separate

(* The even blocks' faces and then the odd blocks': two neighbours on a bus share a column. *)
let faces (x : Rounds.t) : prog list =
  let factor block = x.merge.fixed.(block) in
  let base block = block_base x.env (factor block) in
  let declared block = Rounds.declared x (snd (Lattice_target.slot x.env x.target (factor block))) in
  let of_block (block, unit_) =
    let invented = Rounds.absolute x (Rounds.offset x (Faces block) unit_) in
    let cbase, more = if x.merged block = None then (invented, []) else (declared block, [ invented ]) in
    Lattice_unit.call x.merge unit_ ~dbase:(base block) ~seg:(Lit block) ~cbase ~more
  in
  match x.pair with
  | Some unit_ ->
      let invented = Rounds.absolute x (Rounds.offset x Pair unit_) in
      [
        Lattice_unit.call x.merge unit_ ~dbase:(base 0) ~dbase2:(base 1) ~seg:(Lit 0) ~cbase:(declared 0)
          ~more:[ declared 1; invented ];
      ]
  | None -> List.map of_block (List.stable_sort (fun (a, _) (b, _) -> compare (a land 1) (b land 1)) x.faces)

let tail (x : Rounds.t) : prog list =
  let segments = fold (Add (Lit x.target.fixed, x.target.members)) in
  let call unit_ =
    Lattice_unit.call x.merge unit_ ~dbase:(Lit 0) ~seg:segments
      ~cbase:(Rounds.absolute x (Rounds.offset x Tail unit_))
  in
  List.map call (Option.to_list x.merge.units.tail)

let expand (e : env) (l : Lattice_records.merge) (rounds : idx) (site : Qec_ast.extract_site option) : prog =
  let target = Lattice_target.read e l rounds site in
  let group = fresh e "s" in
  let cells = fresh e "seamp" in
  let round = fresh e "rv_r" in
  let parities = fresh e "seamm" in
  let x = Rounds.make e l target ~group ~round:(Var round) in
  let own = own_checks x in
  let faces = faces x in
  let tail = tail x in
  let declared_parts = Lattice_product.own_parts x in
  let invented_parts = Lattice_product.invented_parts x in
  let members, member_parts = Lattice_members.expand x ~parities in
  let parts = declared_parts @ invented_parts @ member_parts in
  if parts = [] then refuse "%s: a lattice merge whose product reads no row" e.unit_name;
  let helper =
    match e.seam with Some s -> s.helper | None -> refuse "a lattice extraction with no open merge"
  in
  let outcome k = BQ (Rec, fold (Add (l.outcome.lo, Add (Mul (Var round, Lit 2), Lit k))), Lit 1) in
  (* with held frames that flip the product: the rounds' raw products apart, corrected at the split (where
     reading the frames' conditions holds no round) *)
  let raw = if l.folded = [] then None else Some (fresh e "seamraw") in
  let into = match raw with Some group -> BI (group, Var round, Lit 1) | None -> outcome 0 in
  let product = Lattice_product.combine x ~cells parts ~into in
  l.raw <- Option.map (fun group -> (group, rounds)) raw;
  l.syndrome <- Some (group, rounds, target.band);
  l.decodes <- Lattice_decodes.jobs x;
  (* the coupled blocks are measured by their own units every round: covered, whatever their presence *)
  let covered =
    List.filter_map
      (fun (f : Qec_ast.lfactor) -> if is_port f then None else Some (Lit 1, f.patch))
      (Array.to_list l.fixed)
  in
  let maintenance = Expand_maintenance.idle_maintenance e rounds covered in
  let member_count = fold (Add (Rounds.count x 0, Rounds.count x 1)) in
  (* the tail before the members: its frame is then the round's own, not one past every member's
     presence-dependent width (which P5's facts check has to bound) *)
  let body = own @ faces @ tail @ members @ product @ [ Op (Meas (Sys_ast.BX, helper, outcome 1)) ] in
  seq_all
    ([ IDef (group, x.size, Syn); IDef (cells, fold (Mul (rounds, Lit (List.length parts))), Rec) ]
    @ List.map (fun group -> IDef (group, rounds, Rec)) (Option.to_list raw)
    @ (if l.fan = None then [] else [ IDef (parities, fold (Mul (rounds, member_count)), Rec) ])
    @ [ For (round, Lit 0, rounds, seq_all body); maintenance ])
