(* C2, a family too large to simulate at its own size (`cat-labels`): its emitted rounds are read gate by gate.

   In every round, each member selected by a source cell has the controlled Paulis of its declared row on its
   declared block, each once from a cat qubit and nothing else under its guard, and every member of the range is
   there.  With the same emission simulated at the family's first members (`Family_templates`), what is left
   unchecked of the whole merge is that the cat of its size is prepared and read as the simulated one is.  Only a
   `mask=input` family of one code is read; another is an obligation. *)

open Gexpr
open Sysc_ir
open Fragment_simulation
open Merge_templates

(* the families simulated at their first members only, and the contacts read of their whole emissions *)
let truncated_families = ref 0
let contacts_read = ref 0
let eval scope e = idx_eval (fun v -> Option.value (List.assoc_opt v scope) ~default:0) e

(* the contacts that the declared row of member [v] has: data qubit and gate *)
let declared (code : Code.block) (fn : Qec_ast.fan) v =
  let at e = eval [ (fn.fbinder, v) ] e in
  let row = Expand_operands.factor_row code fn.ffactor.lkind (at fn.ffactor.logical) in
  let contact (q, p) = ((at fn.ffactor.patch * code.n) + q, Expand_operands.ctrl_gate p) in
  List.sort compare (List.map contact row.Code.sites)

(* The contacts of one round, [found] under each source cell, against the members [lo, hi) from cell [base] *)
let check_round unit_name code (fn : Qec_ast.fan) ~lo ~hi ~base found =
  for v = lo to hi - 1 do
    let want = declared code fn v in
    let got =
      match Hashtbl.find_opt found (base + (v - lo)) with Some l -> List.sort compare l | None -> []
    in
    if got <> want then
      mismatch
        "%s: member %d of the family merge has %d contacts under its source cell, not the %d of its declared \
         row"
        unit_name v (List.length got) (List.length want);
    contacts_read := !contacts_read + List.length got
  done;
  if Hashtbl.length found <> hi - lo then
    mismatch "%s: the family merge has contacts under %d source cells for %d members" unit_name
      (Hashtbl.length found) (hi - lo)

(* Each round of the statements: the loop over the rounds is the outermost one. *)
let read_rounds unit_name check emitted =
  let found : (int, (int * string) list) Hashtbl.t = Hashtbl.create 4096 in
  let end_round () =
    if Hashtbl.length found > 0 then check found;
    Hashtbl.reset found
  in
  let contact cell site =
    Hashtbl.replace found cell (site :: Option.value (Hashtbl.find_opt found cell) ~default:[])
  in
  let rec walk ~top scope guard = function
    | Seq _ as p -> List.iter (walk ~top scope guard) (Sysc_ir.items p)
    | For (v, first, last, body) ->
        for i = eval scope first to eval scope last - 1 do
          walk ~top:false ((v, i) :: List.remove_assoc v scope) guard body;
          if top then end_round ()
        done
    | Guard ([ BS (_, cell) ], body) when guard = None -> walk ~top scope (Some (eval scope cell)) body
    | Guard _ | GuardNot _ | Cases _ | Call _ ->
        mismatch "%s: the rounds of the family merge hold a statement the contact reading does not know"
          unit_name
    | Op (G2 (g, QG _, QD d)) -> Option.iter (fun cell -> contact cell (eval scope d, g)) guard
    | Op (G2 (_, _, QD _)) ->
        mismatch "%s: a contact of the family merge is not controlled by a cat qubit" unit_name
    | _ -> ()
  in
  walk ~top:true [] None emitted;
  end_round ()

let check (code : Code.block) (c : Expand_env.merge_cert) (fn : Qec_ast.fan) : unit =
  incr truncated_families;
  match (fn.fsrc, fold fn.flo, fold fn.fhi) with
  | Some source, Lit lo, Lit hi when fn.finput && fn.frec = None && c.mc_multi = None -> (
      let check found = check_round c.mc_unit code fn ~lo ~hi ~base:(eval [] source) found in
      try read_rounds c.mc_unit check c.mc_emitted
      with Gexpr.Refused m | Failure m ->
        mismatch "%s: the family merge's contacts do not evaluate (%s)" c.mc_unit m)
  | _ ->
      obligations :=
        Printf.sprintf
          "%s: a family merge simulated at its first members only; its whole emission is not read (not a \
           `mask=input` family of one code over a literal range)"
          c.mc_unit
        :: !obligations

let reset () =
  truncated_families := 0;
  contacts_read := 0
