(* A round helper compiled alone, with the passes an emitted one gets. *)

open Gexpr
open Sysc_ir
open Compile_job

(* [checked_once table ?arg u check]: what [check] says of [u], asked again only when the unit
   kept under [u]'s name and [arg] is not [u] (compared whole).  For a check that reads its unit,
   what [arg] stands for (anything else it is called with) and nothing a pass changes.  A check
   may prove through Sysc_lin, whose forms read the facts in force: a verdict is kept and taken
   only where there is none (`Linear_bounds.has_facts`); under facts the check is asked every
   time.  A check that refuses (raises) keeps nothing. *)
let checked_once (table : (string * string, unit_ * 'a) Hashtbl.t) ?(arg = "") (u : unit_)
    (check : unit_ -> 'a) : 'a =
  if Linear_bounds.has_facts () then check u
  else
    match Hashtbl.find_opt table (u.uname, arg) with
    | Some (checked, r) when checked = u -> r
    | _ ->
        let r = check u in
        Hashtbl.replace table (u.uname, arg) (u, r);
        r

(* A helper is compiled alone twice in a pass: for `reserve-maintenance` before the scheduler and
   for its maintenance contract after it.  C2 reads the code and the helper; C4 the helper after
   P4 and whether its rounds are local (this pass's options and routed helpers): each
   is asked once per helper of the pass (`checked_once`; Gidney2025's yoked inner round: 20 s and
   3.5 s a time).  The answers are one pass's: a second pass, with other routed helpers,
   starts with none.  P4, P5 and P6 run every time: the last two read the context and the
   reserve, which differ between the two. *)
type answers = {
  c2 : (string * string, unit_ * int) Hashtbl.t (* the checks C2 made *);
  c4 : (string * string, unit_ * unit) Hashtbl.t;
}

let no_answers () : answers = { c2 = Hashtbl.create 4; c4 = Hashtbl.create 4 }

(* the optional loop passes, P4, C4 and P5 on a round helper *)
let placed ({ maintain; _ } as job : t) (answers : answers) (u : unit_) : unit_ =
  let u = if has job "peel-first" then { u with ubody = Sysc_opt.peel_first u.ubody } else u in
  let u = if has job "unroll-small" then { u with ubody = Unit_rewrites.unroll_small u.ubody } else u in
  let u = Syscall_stage.lower job ~one_route:!Expand_checks.route_rounds u in
  let arg = if Syscall_stage.local_rounds job u = None then "" else "local rounds" in
  checked_once answers.c4 ~arg u (fun u ->
      Syscall_stage.check job u;
      Syscall_stage.check_bounds (Sysc_check.group_bounds u));
  (* P5 resets its table of self-recursive units; the program's are kept *)
  let saved = Hashtbl.copy Sysc_alloc.recursions in
  let placed =
    Fun.protect
      ~finally:(fun () ->
        Hashtbl.reset Sysc_alloc.recursions;
        Hashtbl.iter (Hashtbl.replace Sysc_alloc.recursions) saved)
      (fun () -> Sysc_alloc.file ~maintain ~qec_syn:(Lit 0) ~qec_rec:(Lit 0) [ u ])
  in
  List.hd placed.Sysc_alloc.aunits

type scheduled = { checks : int; helper : unit_; body : Sys_ast.prog; span : idx }

(* the helper through C2 to P6, on the given scheduling context *)
let compile ({ code; _ } as job : t) (answers : answers) ~(budget : unit_ -> int option) ctx (name : string) :
    scheduled =
  let u = Round_helpers.round_helper_named code name in
  let checks =
    checked_once answers.c2 u (fun u ->
        try Round_templates.check_helper code u
        with Fragment_simulation.Mismatch m -> refuse "C2 (templates) refused: %s" m)
  in
  let helper = placed job answers u in
  let body, span = Sysc_schedule.unit_ ctx ~budget:(budget helper) helper in
  { checks; helper; body; span }
