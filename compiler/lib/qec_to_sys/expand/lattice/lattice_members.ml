(* The members of a family in a round of a lattice extraction: each member's own checks, then in two loops its
   faces and segment when it is read, its near edge and segment when it is not. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
module Rounds = Lattice_rounds

(* Each loop's trips touch qubits that no other trip of the loop touches (a member's block and its own bus segment
   and columns: the own checks of two members, and the faces of two members two apart, share none), and each trip
   gets a frame of its own (P5): a matching, as a cat layer is. *)
let independent (e : env) fan binder =
  if Expand_checks.members_injective ~unit_name:e.unit_name fan then begin
    Hashtbl.replace Expand_checks.family_binders binder ();
    Hashtbl.replace Expand_checks.independent_binders binder ()
  end

(* [body] when the member at [at] is read, or is not. The presence is `1 - (1 - y)` (the mask is 0 or 1, so the
   same count): P5 reserves a presence's frame at its bound, so the frames of the calls do not depend on the mask
   (as the mask itself, `m/2^v % 2` times a later trip's index is a product P5's facts check cannot bound). *)
let when_read e (fan : Qec_ast.fan) ~read at body =
  let mask = fold (subst_idx [ (fan.fbinder, at) ] fan.fmask) in
  let value = if read then mask else Sub (Lit 1, mask) in
  when_present e (Sub (Lit 1, Sub (Lit 1, value))) body

let block_base (x : Rounds.t) (fan : Qec_ast.fan) at =
  let patch = fold (subst_idx [ (fan.fbinder, at) ] fan.ffactor.patch) in
  block_base x.env { fan.ffactor with patch; logical = Lit 0 }

let own_checks (x : Rounds.t) fan (members : Lattice_records.member_units) =
  let e = x.env in
  let v = fresh e "rv_fan" in
  independent e fan v;
  let member = fold (Sub (Var v, fan.flo)) in
  let call =
    Lattice_unit.call x.merge members.own ~dbase:(block_base x fan (Var v))
      ~seg:(fold (Add (Lit x.target.fixed, member)))
      ~cbase:(Rounds.declared x (fold (Add (x.target.parents, member))))
  in
  For (v, fan.flo, fan.fhi, when_read e fan ~read:true (Var v) call)

(* The members of one parity that are read, or that are not: each writes its rows, and their parity to its cell of
   [parities]. *)
let faces (x : Rounds.t) fan (members : Lattice_records.member_units) ~parities ~read parity =
  let e = x.env in
  let j = fresh e "rv_pair" in
  independent e fan j;
  let member = fold (Add (Mul (Lit 2, Var j), Lit parity)) in
  let at = fold (Add (fan.flo, member)) in
  let region, unit_ =
    if read then (Rounds.Read parity, members.read) else (Rounds.Unread parity, members.unread)
  in
  let first = Rounds.member_offset x region parity unit_ (Var j) in
  let call =
    Lattice_unit.call x.merge unit_
      ~dbase:(if read then block_base x fan at else Lit 0)
      ~seg:(fold (Add (Lit x.target.fixed, member)))
      ~cbase:(Rounds.absolute x first)
  in
  let read_rows = Lit (List.length unit_.product) in
  let count = fold (Add (Rounds.count x 0, Rounds.count x 1)) in
  let cell = BI (parities, fold (Add (Mul (x.round, count), Rounds.rank x parity (Var j))), Lit 1) in
  let bit =
    Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (x.group, first, read_rows) ], cell, read_rows))
  in
  For (j, Lit 0, Rounds.count x parity, when_read e fan ~read at (seq_all [ call; bit ]))

(* The calls of a round, and the part of the product that the members give. *)
let expand (x : Rounds.t) ~parities : prog list * (band -> prog) list =
  match (x.merge.fan, x.merge.units.members) with
  | Some fan, Some members ->
      let leads unit_ =
        let rows = Rounds.invented_product unit_ in
        rows = List.init (List.length rows) Fun.id
      in
      if not (leads members.read && leads members.unread) then
        refuse "%s: a member's lattice units do not lead with the product's rows" x.env.unit_name;
      let own = own_checks x fan members in
      (* the loops are numbered from the last *)
      let loop ~read parity = faces x fan members ~parities ~read parity in
      let unread_odd = loop ~read:false 1 in
      let unread_even = loop ~read:false 0 in
      let read_odd = loop ~read:true 1 in
      let read_even = loop ~read:true 0 in
      let count = fold (Add (Rounds.count x 0, Rounds.count x 1)) in
      let product into =
        let cells = BI (parities, fold (Mul (x.round, count)), x.target.members) in
        Op (Parity (fresh x.env "rv_parity", Lit 1, Lit 1, [ cells ], into, x.target.members))
      in
      ([ own; read_even; read_odd; unread_even; unread_odd ], [ product ])
  | _ -> ([], [])
