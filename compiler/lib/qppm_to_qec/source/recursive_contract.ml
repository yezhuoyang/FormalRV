(** Pure admission and resource contracts for retained self recursion. This module does not emit code, mutate
    lowering state or inspect witness values. A rank guess is validated against every self call before it can
    price a frame. *)
open Gexpr

open Qppm_ast

exception Refused of string

let refuse fmt = Printf.ksprintf (fun message -> raise (Refused message)) fmt

type t = { name : string; formals : string list; rank : string; children : int; actuals : idx list list }

let rank (contract : t) = contract.rank
let name (contract : t) = contract.name
let formals (contract : t) = contract.formals

type resources = { syndrome : idx; physical : idx; logical : idx; records : idx; source : idx }

type report = {
  name : string;
  formals : string list;
  rank : string;
  children : int;
  actuals : idx list list;
  local : resources;
  solved : resources;
}

let map_resources f r =
  {
    syndrome = f r.syndrome;
    physical = f r.physical;
    logical = f r.logical;
    records = f r.records;
    source = f r.source;
  }

let child_count (g : Qppm_ast.gadget) : int =
  (* The supported recurrences have at most two children. Saturation avoids machine
     integer overflow and keeps larger multiplicities on the explicit refusal path. *)
  let add a b = min 3 (a + b) in
  let rec go (a : Qppm_ast.ast) : int =
    match a with
    | Qppm_ast.Call (nm, _, _) when String.equal nm g.Qppm_ast.gname -> 1
    | Qppm_ast.App (x, y) | Qppm_ast.Ite (_, x, y) -> add (go x) (go y)
    | Qppm_ast.ForRange (v, lo, hi, b) | Qppm_ast.ForRangeH (v, lo, hi, b) ->
        loop v (fun () -> fold (Sub (of_gexpr hi, of_gexpr lo))) b
    | Qppm_ast.ForRangeDown (v, hi, b) -> loop v (fun () -> fold (of_gexpr hi)) b
    | Qppm_ast.Embed (_, b) | Qppm_ast.Cond (_, b) | Qppm_ast.CondNot (_, b) -> go b
    | _ -> 0
  and loop binder trips body =
    let children = go body in
    if children = 0 then 0
    else
      match trips () with
      | Lit count -> min 3 (min 3 (max 0 count) * children)
      | _ ->
          refuse
            "gadget `%s`: recursive call multiplicity in loop `%s` is not constant; cannot establish a \
             closed recursive resource frame"
            g.Qppm_ast.gname binder
  in
  go g.Qppm_ast.gbody

let infer_rank (g : Qppm_ast.gadget) : string option =
  let rec scan (a : Qppm_ast.ast) : string option =
    match a with
    | Qppm_ast.Call (nm, args, _) when String.equal nm g.Qppm_ast.gname ->
        (* the formal whose argument is `formal - 1` *)
        let n = min (List.length g.Qppm_ast.gparams) (List.length args) in
        let rec go i =
          if i >= n then None
          else
            let fml = List.nth g.Qppm_ast.gparams i in
            match fold (of_gexpr (List.nth args i)) with
            | Sub (Var v, Lit 1) when String.equal v fml -> Some fml
            | _ -> go (i + 1)
        in
        go 0
    | Qppm_ast.App (x, y) -> ( match scan x with Some r -> Some r | None -> scan y)
    | Qppm_ast.Ite (_, x, y) -> ( match scan x with Some r -> Some r | None -> scan y)
    | Qppm_ast.ForRange (_, _, _, b)
    | Qppm_ast.ForRangeH (_, _, _, b)
    | Qppm_ast.ForRangeDown (_, _, b)
    | Qppm_ast.Embed (_, b)
    | Qppm_ast.Cond (_, b)
    | Qppm_ast.CondNot (_, b) ->
        scan b
    | _ -> None
  in
  scan g.Qppm_ast.gbody

let analyze (g : gadget) : t option =
  match infer_rank g with
  | None -> None
  | Some rank ->
      let rec visit positive = function
        | Call (name, args, _) when name = g.gname ->
            if List.length args <> List.length g.gparams then
              refuse "gadget `%s`: recursive call has wrong arity" g.gname;
            let args = List.map (fun arg -> fold (of_gexpr arg)) args in
            let rank_arg = List.assoc rank (List.combine g.gparams args) in
            if rank_arg <> Sub (Var rank, Lit 1) then
              refuse "gadget `%s`: every recursive call must decrease `%s` by one" g.gname rank;
            if not positive then
              refuse "gadget `%s`: recursive call requires a positive `%s` parameter branch" g.gname rank;
            [ args ]
        | App (a, b) -> visit positive a @ visit positive b
        | Ite (predicate, a, b) ->
            let yes, no =
              match predicate with
              | PNonzero e when fold (of_gexpr e) = Var rank -> (true, positive)
              | PIsZero e when fold (of_gexpr e) = Var rank -> (positive, true)
              | _ -> (positive, positive)
            in
            visit yes a @ visit no b
        | ForRange (binder, _, _, body) | ForRangeH (binder, _, _, body) | ForRangeDown (binder, _, body) ->
            if binder = rank then refuse "gadget `%s`: loop binder shadows recursion rank `%s`" g.gname rank;
            visit positive body
        | Cond (_, body) | CondNot (_, body) | Embed (_, body) -> visit positive body
        | _ -> []
      in
      let actuals = visit false g.gbody in
      Some { name = g.gname; formals = g.gparams; rank; children = max 1 (child_count g); actuals }

(** Solve only a stationary per-level resource recurrence. Parameters affecting the local cost must be
    unchanged by every recursive edge. Other arguments, including data addresses and record destinations, may
    still change. *)
let solve_report (contract : t) (cost : resources) : report =
  let local = [ cost.syndrome; cost.physical; cost.logical; cost.records; cost.source ] in
  if List.exists (mentions contract.rank) local then
    refuse "gadget `%s`: per-level resource consumption depends on recursion rank `%s`" contract.name
      contract.rank;
  List.iter
    (fun args ->
      List.iter2
        (fun formal actual ->
          if List.exists (mentions formal) local && actual <> Var formal then
            refuse
              "gadget `%s` calls itself with another `%s`, and the cost of one level depends on it: only the \
               depth may change from one call to the next"
              contract.name formal)
        contract.formals args)
    contract.actuals;
  let levels =
    match contract.children with
    | 1 -> fold (Add (Var contract.rank, Lit 1))
    | 2 -> fold (Sub (Pow (Lit 2, Add (Var contract.rank, Lit 1)), Lit 1))
    | children ->
        refuse
          "gadget `%s`: at least %d recursive children; only unary and binary resource recurrences are \
           supported"
          contract.name children
  in
  {
    name = contract.name;
    formals = contract.formals;
    rank = contract.rank;
    children = contract.children;
    actuals = contract.actuals;
    local = cost;
    solved = map_resources (fun width -> fold (Mul (levels, width))) cost;
  }

let solve contract cost = (solve_report contract cost).solved

(* Source admission licenses a zero reservation at rank zero. Verify that the
   emitted control flow still makes every self call unreachable at that rank.
   Runtime guards reserve both outcomes and cannot establish this scalar fact. *)
let emitted_guarded (contract : t) body =
  let zero_at_zero e = fold (subst_idx [ (contract.rank, Lit 0) ] e) = Lit 0 in
  let rec check active = function
    | Qec_ast.Skip | Qec_ast.Stmt _ -> true
    | Qec_ast.Seq (a, b) -> check active a && check active b
    | Qec_ast.Guard (_, b) -> check active b
    | Qec_ast.ForRange (v, _, hi, b) -> v <> contract.rank && check (active || zero_at_zero hi) b
    | Qec_ast.Call (name, _) -> name <> contract.name || active
  in
  check false body
