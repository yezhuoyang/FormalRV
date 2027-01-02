open Qppm_ast
module Names = Set.Make (String)
module Gadgets = Map.Make (String)

(* Source/QEC execution inherits caller locals; SysProg execution uses global
   witnesses plus explicit actuals. A free callee scalar must therefore never
   rely on an inherited local. Compute a conservative transitive footprint,
   including uncalled gadgets, guarded bodies and zero-trip loops. *)
let rec callees = function
  | Call (name, _, _) -> Names.singleton name
  | App (a, b) | Ite (_, a, b) -> Names.union (callees a) (callees b)
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      callees b
  | _ -> Names.empty

(** Name closure shared by source projection and placement contexts. The caller supplies its edges: source
    projection keeps every syntactic call, whereas placement uses only the events supported by its existing
    analysis. *)
let reachable ~callees roots =
  let rec visit seen pending =
    match Names.choose_opt pending with
    | None -> seen
    | Some name ->
        let pending = Names.remove name pending in
        if Names.mem name seen then visit seen pending
        else visit (Names.add name seen) (Names.union pending (callees name))
  in
  visit Names.empty roots

(** The gadgets that a run of [body] can call, directly or through others. *)
let reached_gadgets (f : qppm_file) (body : ast) : Names.t =
  reachable (callees body) ~callees:(fun name ->
      match find_gadget f name with Some g -> callees g.gbody | None -> Names.empty)

let footprints (f : qppm_file) =
  let rows =
    List.map
      (fun g ->
        let formals = Names.of_list g.gparams in
        let direct = Names.diff (Names.of_list (Qppm_scope.free [] g.gbody)) formals in
        (g.gname, formals, direct, callees g.gbody))
      f.gadgets
  in
  let lookup table name = Option.value ~default:Names.empty (Gadgets.find_opt name table) in
  let initial =
    List.fold_left (fun table (name, _, direct, _) -> Gadgets.add name direct table) Gadgets.empty rows
  in
  let rec close table =
    let next =
      List.fold_left
        (fun out (name, formals, direct, calls) ->
          let inherited =
            Names.fold (fun callee acc -> Names.union acc (lookup table callee)) calls Names.empty
          in
          Gadgets.add name (Names.union direct (Names.diff inherited formals)) out)
        Gadgets.empty rows
    in
    if Gadgets.equal Names.equal table next then table else close next
  in
  (* Monotone iteration over subsets of the finite set of source scalar names.
     No call-depth cutoff can silently omit a dependency, even in a cycle. *)
  close initial

type conflict = { caller : string; callee : string; scalar : string }

let check (f : qppm_file) =
  let needs = footprints f in
  let rec walk caller locals = function
    | Call (callee, _, _) ->
        let implicit = Option.value ~default:Names.empty (Gadgets.find_opt callee needs) in
        Option.map (fun scalar -> { caller; callee; scalar }) (Names.choose_opt (Names.inter locals implicit))
    | App (a, b) | Ite (_, a, b) -> (
        match walk caller locals a with Some _ as conflict -> conflict | None -> walk caller locals b)
    | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) ->
        walk caller (Names.add v locals) b
    | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> walk caller locals b
    | _ -> None
  in
  match List.find_map (fun g -> walk ("gadget " ^ g.gname) (Names.of_list g.gparams) g.gbody) f.gadgets with
  | Some _ as conflict -> conflict
  | None -> Option.bind f.prog_body (walk "program" Names.empty)
