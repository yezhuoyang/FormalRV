(* C6, spans: a unit's declared span bounds its execution.

   Every operation of a unit ends by the unit's declared span: an operation at its time plus its duration; a loop's
   operations in its last trip, the trip-0 end plus (trips - 1) periods; a call at its time plus the callee's declared
   span at the arguments (`Statement_ends`).  Inside an arm `n:` of a dispatch `case e:` the fact e = n holds (exactly
   that arm runs).  Proved for every valuation (`Sysc_prove`, the strong attempt second).

   A self-recursive unit declares its span as a formal its callers pass (`spans rv_span ns`, design 4.6).  It is
   checked by induction on a formal its self calls decrease: a closed form S of the formals is read off a self call
   (its span argument, the decreasing formals shifted back), and then
   - every call of the unit, its self calls included, passes S at its arguments;
   - every self call passes a value of the decreasing formal below the unit's own;
   - every end of the body, a self call ending at its time plus S at its arguments, is at most S at the formals.
   So at every rank the execution lasts at most S, which is what each caller passes.  S is a candidate only: the three
   checks decide. *)

open Gexpr
module S = Sys_ast
open Operation_keys
open Presence_bounds
open Span_scope

let span_formal = "rv_span"
let last l = List.nth l (List.length l - 1)

(* ---- Self-recursive units ---- *)

type recursion = { closed_form : idx; decreasing : string list }

let rec self_calls name (p : S.prog) : idx list list =
  match p with
  | S.Call (callee, args, _) when callee = name -> [ args ]
  | S.Seq _ -> List.concat_map (self_calls name) (s_items p)
  | S.ForRange (_, _, _, _, body) | S.Guard (_, body) | S.GuardNot (_, body) -> self_calls name body
  | S.Case (_, arms) -> List.concat_map (fun (_, body) -> self_calls name body) arms
  | _ -> []

(* None when no self call reads as `f - k` for a formal f *)
let recursion_of (g : S.gadget) : recursion option =
  match self_calls g.gname g.gbody with
  | args :: _ when List.length args = List.length g.gformals ->
      let shift (formal, arg) =
        match fold arg with Sub (Var f, Lit k) when f = formal && k > 0 -> Some (formal, k) | _ -> None
      in
      let shifts = List.filter_map shift (List.combine g.gformals args) in
      let back = List.map (fun (f, k) -> (f, Add (Var f, Lit k))) shifts in
      if shifts = [] then None
      else Some { closed_form = fold (subst_idx back (last args)); decreasing = List.map fst shifts }
  | _ -> None

let takes_its_span (g : S.gadget) =
  g.gformals <> [] && last g.gformals = span_formal && g.gspan = Var span_formal

(* ---- The units of a listing ---- *)

type units = {
  by_name : (string, S.gadget) Hashtbl.t;
  recursive : (string, recursion option) Hashtbl.t; (* the units that take their span *)
}

let units_of (gadgets : S.gadget list) : units =
  let units = { by_name = Hashtbl.create 64; recursive = Hashtbl.create 8 } in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace units.by_name g.gname g) gadgets;
  List.iter
    (fun (g : S.gadget) -> if takes_its_span g then Hashtbl.replace units.recursive g.gname (recursion_of g))
    gadgets;
  units

(* [e], over the formals of the unit [name], at the arguments of a call *)
let at_arguments units name args e : idx option =
  match Hashtbl.find_opt units.by_name name with
  | Some g when List.length g.gformals = List.length args ->
      Some (fold (subst_idx (List.combine g.gformals args) e))
  | _ -> None

(* What a call of a self-recursive unit owes *)
let check_call u units (place : place) callee args =
  let ctx = place.known.ctx in
  match Hashtbl.find_opt units.recursive callee with
  | None -> ()
  | Some None -> left_open u "call `%s`: no closed form of its span is read off its self calls" callee
  | Some (Some r) ->
      (match at_arguments units callee args r.closed_form with
      | Some span when holds (fun () -> Sysc_prove.equal ~ctx span (last args)) -> proved u
      | _ ->
          left_open u "call `%s` passes the span %s, not proved equal to the unit's closed form" callee
            (pp (fold (last args))));
      let decreases (formal, arg) =
        if List.mem formal r.decreasing then
          if at_least place (Var formal) (Add (arg, Lit 1)) then proved u
          else left_open u "a self call does not provably decrease `%s` (passes %s)" formal (pp (fold arg))
      in
      if callee = u.name then
        List.iter decreases (List.combine (Hashtbl.find units.by_name callee).gformals args)

let rec check_calls u units place (p : S.prog) =
  match p with
  | S.Call (callee, args, _) -> check_call u units place callee args
  | S.Seq _ -> List.iter (check_calls u units place) (s_items p)
  | S.ForRange (_, _, _, _, body) | S.Guard (_, body) | S.GuardNot (_, body) -> check_calls u units place body
  | S.Case (sel, arms) -> List.iter (fun (n, body) -> check_calls u units (in_arm place sel n) body) arms
  | _ -> ()

(* Every unit of a listing, or those of [only]. *)
let c6_spans ~(dur : S.op -> idx) ?(only : string list option) ?(program : S.prog option) (rep : span_report)
    (gadgets : S.gadget list) : unit =
  let units = units_of gadgets in
  let asked name = match only with None -> true | Some names -> List.mem name names in
  let span_of callee args =
    Option.bind (Hashtbl.find_opt units.by_name callee) (fun (g : S.gadget) ->
        Option.map Table_numbers.settle (at_arguments units callee args g.gspan))
  in
  let check name body span =
    let u = { name; report = rep; duration = dur; span_of; quiet = false } in
    let started = Unix.gettimeofday () in
    check_calls u units (top ()) body;
    Option.iter (fun span -> Scope_ends.check u ~span body) span;
    let seconds = Unix.gettimeofday () -. started in
    if seconds >= 1.0 && Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
      Printf.eprintf "[sysc]   C6 spans %-22s %8.2f s\n%!" name seconds
  in
  List.iter
    (fun (g : S.gadget) ->
      let span =
        match Hashtbl.find_opt units.recursive g.gname with Some (Some r) -> r.closed_form | _ -> g.gspan
      in
      if asked g.gname then check g.gname g.gbody (Some span))
    gadgets;
  (* the program has no declared span: only the span arguments of its calls are checked *)
  Option.iter (fun body -> if asked "program" then check "program" body None) program
