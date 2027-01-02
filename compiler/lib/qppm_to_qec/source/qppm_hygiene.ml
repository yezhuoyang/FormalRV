open Gexpr
open Qppm_ast
module Names = Set.Make (String)

(* Include bound sum variables as well as free scalars. Prog.subst_e already
   shadows sum binders; the globally fresh replacement cannot be captured by one. *)
let rec expr_names = function
  | Var v -> [ v ]
  | Lit _ -> []
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> expr_names a @ expr_names b
  | Arr (name, i) | TableMax (name, i) -> name :: expr_names i
  | IfLt (a, b, c, d) -> List.concat_map expr_names [ a; b; c; d ]
  | RecBand (a, b, c) -> List.concat_map expr_names [ a; b; c ]
  | Sum (v, hi, b) -> v :: (expr_names hi @ expr_names b)

let rec names p =
  List.concat_map expr_names (Qppm_scope.expressions p)
  @
  match p with
  | App (a, b) | Ite (_, a, b) -> names a @ names b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> v :: (expr_names lo @ expr_names hi @ names b)
  | ForRangeDown (v, hi, b) -> v :: (expr_names hi @ names b)
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> names b
  | Call (name, _, _) -> [ name ]
  | ParityC (v, _, read, mask, _) -> (
      (v :: expr_names read.cidx)
      @
      match mask with
      | PIsZero e | PNonzero e -> expr_names e
      | PTestBit (e, k) -> expr_names e @ expr_names k)
  | _ -> []

(* Register dimensions and whole-program resource ceilings live in the global scope. A positional gadget argument must
   not overwrite that scope when the staged compiler emits maintenance. Protect every ambient scalar, including
   implicit reads, before effects, recursion summaries, or allocation expressions are built. *)
let ambient (f : qppm_file) : string list =
  List.sort_uniq String.compare
    (f.params
    @ List.concat_map (Qppm_scope.expr []) (Option.to_list f.prog_qubits @ Option.to_list f.prog_bits)
    @ List.concat_map (fun g -> Qppm_scope.free g.gparams g.gbody) f.gadgets
    @ Option.fold ~none:[] ~some:(Qppm_scope.free []) f.prog_body)

(* names that the program does not have, each with the prefix that is asked for *)
let fresh_names (f : qppm_file) : string -> string =
  let used =
    ref
      (Names.of_list
         (f.params
         @ List.concat_map expr_names (Option.to_list f.prog_qubits @ Option.to_list f.prog_bits)
         @ List.concat_map (fun g -> (g.gname :: g.gparams) @ names g.gbody) f.gadgets
         @ Option.fold ~none:[] ~some:names f.prog_body
         @ Option.fold ~none:[] ~some:(List.map fst) f.witness_decl))
  in
  let cursor = ref 0 in
  let rec fresh prefix =
    let name = prefix ^ string_of_int !cursor in
    incr cursor;
    if Names.mem name !used then fresh prefix
    else (
      used := Names.add name !used;
      name)
  in
  fresh

(* While a program is rewritten, a loop over a name `i` that is already taken is over `i#0`, which no source can name
   (`distinct_variables`). At the end it is over `i` again, or over a new name (`normalize`). *)
let set_apart (v : string) (number : int) : string = Printf.sprintf "%s#%d" v number

let as_written (v : string) : string =
  let digit c = c >= '0' && c <= '9' in
  let without_number part =
    let rec from i = if i < String.length part && digit part.[i] then from (i + 1) else i in
    let i = from 0 in
    String.sub part i (String.length part - i)
  in
  match String.split_on_char '#' v with
  | [] -> v
  | first :: rest -> String.concat "" (first :: List.map without_number rest)

(* [p] with its names by [aliases]; [own scope v] is the name of a loop or a parity over [v] where the names of [scope]
   are taken *)
let rec renamed own scope aliases (p : ast) : ast =
  let e = Prog.subst_e aliases in
  let inside = renamed own scope aliases in
  let site f (s : csite) = { s with cidx = f s.cidx } in
  let bind v =
    let v' = own scope v in
    (v', (v, Var v') :: List.remove_assoc v aliases)
  in
  let under v b =
    let v', aliases = bind v in
    (v', renamed own (Names.add v' scope) aliases b)
  in
  match p with
  | App (a, b) -> App (inside a, inside b)
  | ForRange (v, lo, hi, b) ->
      let v', b = under v b in
      ForRange (v', e lo, e hi, b)
  | ForRangeH (v, lo, hi, b) ->
      let v', b = under v b in
      ForRangeH (v', e lo, e hi, b)
  | ForRangeDown (v, hi, b) ->
      let v', b = under v b in
      ForRangeDown (v', e hi, b)
  | Ite (c, a, b) -> Ite (map_pred e c, inside a, inside b)
  | Cond (s, b) -> Cond (site e s, inside b)
  | CondNot (s, b) -> CondNot (site e s, inside b)
  | Embed (offset, b) -> Embed (e offset, inside b)
  | ParityC (v, n, read, mask, written) ->
      let v', aliases = bind v in
      let under = Prog.subst_e aliases in
      ParityC (v', e n, site under read, map_pred under mask, site e written)
  | Nop | Call _ | MeasP _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _ | Rot _ ->
      map_exprs e p

(* the body [p] of a unit, whose formals are given with their new names *)
let in_unit own ambient (formals : (string * string) list) (p : ast) : ast =
  let old, names = List.split formals in
  let scope = Names.of_list (names @ ambient @ Qppm_scope.free old p) in
  renamed own scope (List.map (fun (v, v') -> (v, Var v')) formals) p

(** [f] where no loop or parity hides a name: one that does has a name of its own, until `normalize`. The
    formals keep theirs. A program with a call that a caller's loop could capture (`Qppm_call_scope`) stays as
    it is: it is refused, and with new names it would not be. *)
let distinct_variables (f : qppm_file) : qppm_file =
  if Qppm_scope.check f = None || Qppm_call_scope.check f <> None then f
  else
    let loops = ref 0 in
    let own scope v =
      if Names.mem v scope then (
        incr loops;
        set_apart v (!loops - 1))
      else v
    in
    let in_unit = in_unit own (ambient f) in
    let body g = in_unit (List.map (fun v -> (v, v)) g.gparams) g.gbody in
    {
      f with
      gadgets = List.map (fun g -> { g with gbody = body g }) f.gadgets;
      prog_body = Option.map (in_unit []) f.prog_body;
    }

(** [f] where no loop or parity hides a name, and no formal a parameter of the program that it does not stand
    for. *)
let normalize (f : qppm_file) : qppm_file =
  let ambient = ambient f in
  (* Identity actuals already preserve a global value. Keep their public spelling
     to avoid changing otherwise safe artifacts; a nonidentity binding anywhere
     requires that name to be separated in every gadget that binds it. *)
  let changed =
    collect (function
      | Call (name, args, _) -> (
          match find_gadget f name with
          | Some g when List.length g.gparams = List.length args ->
              List.combine g.gparams args
              |> List.filter_map (fun (formal, arg) -> if arg = Var formal then None else Some formal)
          | _ -> [])
      | ForRange (v, _, _, _) | ForRangeH (v, _, _, _) | ForRangeDown (v, _, _) -> [ as_written v ]
      | _ -> [])
  in
  let changes =
    List.concat_map (fun g -> changed g.gbody) f.gadgets @ Option.fold ~none:[] ~some:changed f.prog_body
  in
  let conflicts = List.filter (fun name -> List.mem name changes) ambient in
  let conflicting = List.exists (fun name -> List.mem name conflicts) in
  let apart = List.exists (fun v -> as_written v <> v) in
  if
    (not (List.exists (fun g -> conflicting g.gparams || apart (binders g.gbody)) f.gadgets))
    && (not (Option.fold ~none:false ~some:(fun p -> apart (binders p)) f.prog_body))
    && Qppm_scope.check f = None
  then f
  else
    let fresh = fresh_names f in
    let own scope v =
      let v = as_written v in
      if Names.mem v scope then fresh "qecLoop" else v
    in
    let in_unit = in_unit own ambient in
    let gadget g =
      let gparams = List.map (fun v -> if List.mem v conflicts then fresh "qecParam" else v) g.gparams in
      { g with gparams; gbody = in_unit (List.combine g.gparams gparams) g.gbody }
    in
    { f with gadgets = List.map gadget f.gadgets; prog_body = Option.map (in_unit []) f.prog_body }

(* Keep diagnostics in the user's vocabulary. Only complete quoted identifiers
   are translated; neither arbitrary substrings nor emitted syntax are rewritten. *)
let source_diagnostic source normalized message =
  let aliases =
    List.combine source.gadgets normalized.gadgets
    |> List.concat_map (fun (original, renamed) -> List.combine renamed.gparams original.gparams)
    |> List.filter (fun (fresh, old) -> fresh <> old)
  in
  String.split_on_char '`' message
  |> List.mapi (fun i part ->
         if i mod 2 = 1 then Option.value ~default:part (List.assoc_opt part aliases) else part)
  |> String.concat "`"
