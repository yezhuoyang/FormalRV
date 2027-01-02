(* A frame read on the other side of a call: a callee's frame in the caller's terms, and back. *)

open Gexpr
open Qppm_ast
open Frame_quarters

type call = { formals : string list; actuals : gexpr list; map : map_expr }

let shifted map e = match map with MapId -> e | MapShift d -> Add (e, d)

(** The callee's [frame] as the caller reads it, its quarters marked as imported from [callee]. *)
let to_caller call callee frame =
  let at e = List.fold_left2 (fun e p a -> Grid_layers.subst p a e) e call.formals call.actuals in
  let wire e = shifted call.map (at e) in
  List.map
    (fun q -> { (Frame_idioms.map_quarter ~wire ~index:at q) with original = import_marker callee })
    frame

let same a b =
  try Gexpr.(fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0) with Gexpr.Refused _ -> false

let all options = if List.mem None options then None else Some (List.filter_map Fun.id options)

(* The first formal whose actual, read by [view], is [e]. *)
let formal_for call view e =
  List.combine call.formals call.actuals
  |> List.find_opt (fun (_, actual) -> same e (view actual))
  |> Option.map (fun (formal, _) -> Var formal)

(* An expression of the caller as one of the callee's formals, or a number. *)
let index call e = if Prog.closed_e e then Some e else formal_for call Fun.id e

(* A data wire as the callee names it: one of its arguments, or under the identity map a number, which names the same
   qubit in the callee. A wire of a family over [family] may be a base plus the family's index. *)
let wire call ~family e =
  let is_number e = call.map = MapId && Prog.closed_e e in
  let formal = formal_for call (shifted call.map) in
  match (formal e, family) with
  | Some formal, _ -> Some formal
  | None, _ when is_number e -> Some e
  | None, Some v when Prog.mentions_e v e ->
      let base = canonical (Grid_layers.subst v (Lit 0) e) in
      if not (same e (Add (base, Var v))) then None
      else if is_number base then Some e
      else Option.map (fun formal -> Add (formal, Var v)) (formal base)
  | None, _ -> None

let predicate call = function
  | PIsZero e -> Option.map (fun e -> PIsZero e) (index call e)
  | PNonzero e -> Option.map (fun e -> PNonzero e) (index call e)
  | PTestBit (a, b) -> (
      match (index call a, index call b) with Some a, Some b -> Some (PTestBit (a, b)) | _ -> None)

let context call = function
  | Plain -> Some Plain
  | Fam f -> (
      match (index call f.flo, index call f.fhi) with
      | Some flo, Some fhi -> Some (Fam { f with flo; fhi })
      | _ -> None)
  | Sel ({ sel = Index g; _ } as s) -> Option.map (fun g -> Sel { s with sel = Index g }) (predicate call g)
  | Sel { sel = Record _; _ } -> None

(** The caller's [frame] as [callee] reads it at its entry; none when a wire or an index has no name there. *)
let to_callee call callee frame =
  let quarter q =
    let family = match q.ctx with Fam f -> Some f.fv | _ -> None in
    let factor (f : pfactor) =
      if f.reg <> Q || f.sel <> None then None
      else Option.map (fun qubit -> { f with qubit }) (wire call ~family f.qubit)
    in
    match (all (List.map factor q.rotation.raxis), context call q.ctx) with
    | Some raxis, Some ctx ->
        Some { rotation = { q.rotation with raxis }; original = import_marker ("entry:" ^ callee); ctx }
    | _ -> None
  in
  all (List.map quarter frame)
