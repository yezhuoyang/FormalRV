(* Where the gadgets of a file are called. *)
open Gexpr
open Qppm_ast
module D = Data_footprint

(** One call: the gadget whose body makes it ([None]: the program's body), its actuals and the loops around
    it. *)
type t = { caller : string option; actuals : idx list; loops : (string * idx * idx) list }

(** The bodies that the program reaches, each with its accesses and calls. *)
let contexts (tables : D.table) (file : qppm_file) =
  let events body = D.events (Lower_desugar.desugar body) in
  (match file.prog_body with Some b -> [ (None, events b) ] | None -> [])
  @ List.map (fun (g : gadget) -> (Some g.gname, events g.gbody)) file.gadgets
  |> D.reachable_contexts tables file.prog_body

(** The calls of [contexts] as two multimaps (`Hashtbl.find_all`): the calls of a gadget, and the gadgets that
    a body calls. *)
let index (tables : D.table) contexts =
  let sites = Hashtbl.create 64 and callees = Hashtbl.create 64 in
  List.iter
    (fun (caller, events) ->
      List.iter
        (function
          | D.Site (callee, actuals, _, loops) when Hashtbl.mem tables.gadgets callee ->
              Hashtbl.add sites callee { caller; actuals; loops };
              Hashtbl.add callees caller callee
          | _ -> ())
        events)
    contexts;
  (sites, callees)

(** [gadgets] with every caller before its callees: the reverse postorder of the calls from the program's
    body, then the gadgets that it does not reach. *)
let callers_first callees (gadgets : gadget list) =
  let seen = Hashtbl.create 64 and order = ref [] in
  let rec visit caller =
    List.iter
      (fun callee ->
        if not (Hashtbl.mem seen callee) then begin
          Hashtbl.replace seen callee ();
          visit (Some callee);
          order := callee :: !order
        end)
      (List.rev (Hashtbl.find_all callees caller))
  in
  visit None;
  List.filter_map (fun name -> List.find_opt (fun (g : gadget) -> g.gname = name) gadgets) !order
  @ List.filter (fun (g : gadget) -> not (Hashtbl.mem seen g.gname)) gadgets

(** The actual that [site] passes for the formal [p] of [callee]; none at a call of another arity. *)
let actual (callee : gadget) site p =
  if List.length site.actuals <> List.length callee.gparams then None
  else List.assoc_opt p (List.combine callee.gparams site.actuals)
