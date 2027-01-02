(* Normalize existing non-affine MGen placements by source inlining. No syntax
   extension and no change to production progc. Affine-only files are returned
   unchanged. Table placements and recursive mapped closures are refused
   explicitly. Production callers must first use Progc.elaborate ~keep_placements:true to
   resolve reversed declarations and gadget-local record bases. An opt-in entry plan
   admits only named, bounded, decreasing literal recursion under retained source
   equalities; generic declarations remain unchanged.

   The normalization keeps every binder's name and substitutes, exactly as the
   Lean elaborator's own `Circ.substE` and `Circ.place` do on a call-free body
   (formals to the actual expressions, wires through the composed placement, a
   loop or parity binder shadowing the formals it rebinds).  A binder of an
   inlined body that an actual expression or the placement mentions would capture
   it; that binder alone is renamed to a fresh `mapLocal` name (Pinnacle2026), and
   every other keeps its name.  The Lean mirror `FormalRV/Descent/Passes/MapInline*`
   refuses a capture instead, so a unit pinned there (Jacinto2026, which has none)
   is exactly the mirror's output and certified by its soundness theorem. *)
open Gexpr
open Prog

let refuse = Entry_plan.refuse

let affine = function
  | MGen (Var v) when v = idx_var -> true
  | MGen (Add (a, b)) ->
      (a = Var idx_var && not (mentions_e idx_var b)) || (b = Var idx_var && not (mentions_e idx_var a))
  | _ -> false

let rec needed = function
  | CCall (_, _, m) -> not (affine m)
  | body ->
      let _, _, bodies = Source_names.parts body in
      List.exists needed bodies

type report = {
  inlined_calls : int;
  visited_nodes : int;
  pruned_guards : int;
  expanded_by_callee : (string * int) list;
  outlined : (string * string * string * int) list;
      (** of each helper: its gadget, its name, the formal that decreases and its value *)
}

type state = {
  file : prog_file;
  plan : Entry_plan.t option;
  outline_ranked : bool;
  node_limit : int;
  names : Source_names.t;
  expanded : (string, int) Hashtbl.t;  (** the expanded calls of each gadget *)
  mutable calls : int;
  mutable nodes : int;
  mutable pruned : int;
  mutable outlined : (string * string * string * int) list;  (** newest first, as [helpers] *)
  mutable helpers : gadget_decl list;
}

(* Where the walk stands: the gadgets being expanded, innermost first, the value of each recursion's rank, the
   entry's parameters with a value, what each name in scope stands for, and where the body's wires go. *)
type scope = {
  stack : string list;
  ranks : (string * int) list;
  globals : (string * gexpr) list;
  aliases : (string * gexpr) list;
  placement : gexpr option;
}

(* The binders of sums get fresh names, left to right, so that a substituted expression captures nothing. *)
let rec alpha_sum names e =
  let both make a b =
    let a = alpha_sum names a in
    make a (alpha_sum names b)
  in
  match e with
  | Var _ | Lit _ -> e
  | Sum (v, n, b) ->
      let w = Source_names.fresh names in
      let n = alpha_sum names n in
      Sum (w, n, alpha_sum names (subst_e [ (v, Var w) ] b))
  | Add (a, b) -> both (fun a b -> Add (a, b)) a b
  | Sub (a, b) -> both (fun a b -> Sub (a, b)) a b
  | Mul (a, b) -> both (fun a b -> Mul (a, b)) a b
  | Div (a, b) -> both (fun a b -> Div (a, b)) a b
  | Mod (a, b) -> both (fun a b -> Mod (a, b)) a b
  | Pow (a, b) -> both (fun a b -> Pow (a, b)) a b
  | Arr (table, e) -> Arr (table, alpha_sum names e)
  | TableMax _ -> refuse "tableMax has no source substitution image"
  | IfLt (x, y, a, b) ->
      let x, y = both (fun x y -> (x, y)) x y in
      both (fun a b -> IfLt (x, y, a, b)) a b
  | RecBand (lo, hi, stride) ->
      let lo = alpha_sum names lo in
      both (fun hi stride -> RecBand (lo, hi, stride)) hi stride

let expr state aliases e = subst_e aliases (alpha_sum state.names e)

let pred state aliases = function
  | PIsZero e -> PIsZero (expr state aliases e)
  | PNonzero e -> PNonzero (expr state aliases e)
  | PTestBit (a, b) ->
      let a = expr state aliases a in
      PTestBit (a, expr state aliases b)

(* Fold only a decision, never an arbitrary emitted source index. This is the same checked natural constant
   recognizer used by Qppm_specialize. *)
let constant e =
  try match Gexpr.fold (Gexpr.of_gexpr e) with Lit n when n >= 0 -> Some n | _ -> None
  with Gexpr.Refused _ -> None

let decision = function
  | PIsZero e -> Option.map (( = ) 0) (constant e)
  | PNonzero e -> Option.map (( <> ) 0) (constant e)
  | PTestBit _ -> None

let placed scope q = match scope.placement with None -> q | Some m -> subst_e [ (idx_var, q) ] m

(* A binder shadows the formal it rebinds; an actual expression or the placement that mentions it would be captured,
   so it alone is renamed, its body reading the fresh name. *)
let bind state scope v =
  let aliases = List.remove_assoc v scope.aliases in
  let captures = List.exists (fun (_, e) -> mentions_e v e) aliases in
  if captures || Option.fold ~none:false ~some:(mentions_e v) scope.placement then
    let w = Source_names.fresh state.names in
    (w, { scope with aliases = (v, Var w) :: aliases })
  else (v, { scope with aliases })

(* The offset of an affine placement. *)
let offset m =
  if m = Var idx_var then Lit 0
  else
    match Ctrl_elim.shift_offset_of (MGen m) with
    | Some e -> e
    | None -> refuse "unsupported affine composition"

(* The placement of a call inside [scope]'s. Under an entry plan nested shifts stay one shift, so that a call kept as
   it is does not expand its callee, and an offset is written before the index: the production map converter
   recognizes offset+#i even when the offset is a variable, while #i+variable is ambiguous with a general
   Add(_,Var _) shift. *)
let composed state scope local =
  match (state.plan, scope.placement) with
  | None, _ -> placed scope local
  | Some _, outer -> (
      let shift =
        match outer with
        | Some outer when affine (MGen outer) && affine (MGen local) -> (
            match (offset outer, offset local) with
            | Lit 0, off | off, Lit 0 -> Some off
            | a, b -> Some (Add (a, b)))
        | _ ->
            let whole = placed scope local in
            if affine (MGen whole) then Some (offset whole) else None
      in
      match shift with
      | Some (Lit 0) -> Var idx_var
      | Some off -> Add (off, Var idx_var)
      | None -> placed scope local)

let ranked_by state name =
  Option.bind state.plan (fun (plan : Entry_plan.t) ->
      List.find_opt (fun (gadget, _, _) -> gadget = name) plan.ranked)

(* Whether the call stays a call. *)
let is_kept state scope name ~local ~composed =
  match state.plan with
  | None -> scope.placement = None && affine (MGen local)
  | Some plan ->
      let selected = List.mem name plan.inline || ranked_by state name <> None in
      if (not selected) && not (affine (MGen composed)) then
        refuse ("unselected non-affine entry call: " ^ name);
      not selected

(* The value of a recursion's rank at a call: a number that decreases along the expansion. *)
let next_rank scope name ~limit actual =
  let rank =
    match constant actual with
    | Some n when n <= limit -> n
    | _ -> refuse ("recursive rank is not a bounded closed natural: " ^ name)
  in
  (match List.assoc_opt name scope.ranks with
  | Some previous when rank >= previous -> refuse ("recursive rank did not decrease: " ^ name)
  | _ -> ());
  (match scope.stack with
  | head :: _ when head <> name && List.mem name scope.stack ->
      refuse ("mutual recursive expansion is unsupported: " ^ name)
  | _ -> ());
  rank

let count_call state name =
  state.calls <- state.calls + 1;
  Hashtbl.replace state.expanded name (1 + Option.value ~default:0 (Hashtbl.find_opt state.expanded name))

let rec walk state scope body =
  state.nodes <- state.nodes + 1;
  if state.nodes > state.node_limit then refuse "explicit node limit exceeded";
  let e = expr state scope.aliases in
  let q x = placed scope (e x) in
  let go = walk state scope in
  (* expressions and bodies in the order of the source, for the numbers of the fresh names *)
  match body with
  | CSkip -> CSkip
  | CX_ x -> CX_ (q x)
  | CH x -> CH (q x)
  | CCXg (a, b) ->
      let a = q a in
      CCXg (a, q b)
  | CCCX (a, b, c) ->
      let a = q a in
      let b = q b in
      CCCX (a, b, q c)
  | CRz (x, k) ->
      let x = q x in
      CRz (x, e k)
  | CMeasure (x, r) ->
      let x = q x in
      CMeasure (x, e r)
  | CCtrl (x, b) ->
      let x = q x in
      CCtrl (x, go b)
  | CSeq (a, b) ->
      let a = go a in
      CSeq (a, go b)
  | CCif (r, b) ->
      let r = e r in
      CCif (r, go b)
  | CCifPar (v, n, s, p, b) ->
      (* The parity binder scopes the selector, the mask and the body, as in `Circ.substE`. *)
      let w, inner = bind state scope v in
      let n = e n in
      let s = expr state inner.aliases s in
      let p = pred state inner.aliases p in
      CCifPar (w, n, s, p, walk state inner b)
  | CForRange (v, lo, hi, b) ->
      let w, inner = bind state scope v in
      let lo = e lo in
      let hi = e hi in
      CForRange (w, lo, hi, walk state inner b)
  | CForRangeH (v, lo, hi, b) ->
      let w, inner = bind state scope v in
      let lo = e lo in
      let hi = e hi in
      CForRangeH (w, lo, hi, walk state inner b)
  | CForRangeDown (v, hi, b) ->
      let w, inner = bind state scope v in
      let hi = e hi in
      CForRangeDown (w, hi, walk state inner b)
  | CIte (p, a, b) -> (
      let p = pred state scope.aliases p in
      match if state.plan = None then None else decision p with
      | Some holds ->
          state.pruned <- state.pruned + 1;
          go (if holds then a else b)
      | None ->
          let a = go a in
          CIte (p, a, go b))
  | CEmbed (off, b) ->
      let off = e off in
      if scope.placement = None then CEmbed (off, go b)
      else walk state { scope with placement = Some (placed scope (Add (off, Var idx_var))) } b
  | CCall (name, actuals, map) -> (
      let actuals = List.map e actuals in
      match map with
      | MTable _ -> refuse "finite table placement is not implemented"
      | MGen local ->
          call state scope name actuals (expr state (List.remove_assoc idx_var scope.aliases) local))

and call state scope name actuals local =
  let composed = composed state scope local in
  if is_kept state scope name ~local ~composed then
    CCall (name, actuals, MGen (if state.plan = None then local else composed))
  else begin
    let gadget =
      match List.find_opt (fun g -> g.dname = name) state.file.fgadgets with
      | Some gadget -> gadget
      | None -> refuse ("unknown mapped callee " ^ name)
    in
    if List.length gadget.dparams <> List.length actuals then refuse ("arity at " ^ name);
    match ranked_by state name with
    | None ->
        if List.mem name scope.stack then refuse ("recursive mapped closure at " ^ name);
        expand state scope gadget actuals composed
    | Some (_, formal, limit) ->
        let rank = next_rank scope name ~limit (List.assoc formal (List.combine gadget.dparams actuals)) in
        if state.outline_ranked && scope.ranks = [] then begin
          if not (affine (MGen composed)) then refuse ("outlined call requires an affine placement: " ^ name);
          CCall (helper state gadget formal rank, actuals, MGen composed)
        end
        else
          (* Only this already recognized closed rank becomes a literal. Quantum indices, record indices and other
             source arguments retain their original expression syntax. *)
          let literal p actual = if p = formal then Lit rank else actual in
          let ranks = (name, rank) :: List.remove_assoc name scope.ranks in
          expand state { scope with ranks } gadget (List.map2 literal gadget.dparams actuals) composed
  end

(* The callee's body in place of the call. `Ambient_reads.check` rules out implicit reads of the caller's binders and
   formals: only explicit actuals cross this boundary. *)
and expand state scope gadget actuals placement =
  let globals = List.filter (fun (n, _) -> not (List.mem n gadget.dparams)) scope.globals in
  count_call state gadget.dname;
  walk state
    {
      scope with
      stack = gadget.dname :: scope.stack;
      aliases = List.combine gadget.dparams actuals @ globals;
      placement = Some placement;
    }
    gadget.dbody

(* The name of the gadget [gadget] becomes at [rank], made at its first call. It retains its original interface and
   ambient reads. Only the already admitted rank is specialized; entry-only global equalities do not enter this
   body. *)
and helper state gadget formal rank =
  let made (original, _, f, n) = original = gadget.dname && f = formal && n = rank in
  match List.find_opt made state.outlined with
  | Some (_, name, _, _) -> name
  | None ->
      let name = Source_names.fresh_gadget state.names (gadget.dname ^ "Outlined" ^ string_of_int rank) in
      let aliases = List.map (fun p -> (p, if p = formal then Lit rank else Var p)) gadget.dparams in
      count_call state gadget.dname;
      let scope =
        {
          stack = [ gadget.dname ];
          ranks = [ (gadget.dname, rank) ];
          globals = [];
          aliases;
          placement = None;
        }
      in
      let dbody = walk state scope gadget.dbody in
      state.helpers <- { gadget with dname = name; dbody } :: state.helpers;
      state.outlined <- (gadget.dname, name, formal, rank) :: state.outlined;
      name

let report_of state =
  {
    inlined_calls = state.calls;
    visited_nodes = state.nodes;
    pruned_guards = state.pruned;
    expanded_by_callee =
      Hashtbl.fold (fun name n acc -> (name, n) :: acc) state.expanded [] |> List.sort compare;
    outlined = List.rev state.outlined;
  }

(** [file] with its calls through non-affine placements expanded. With [entry_plan] only the program it names
    changes, and only the calls it names are expanded; [outline_ranked] then makes each of its recursions a
    gadget of its own. [preconditions]: the `requires` of each program. *)
let apply ?(node_limit = 200000) ?entry_plan ?(outline_ranked = false) ?(preconditions = [])
    (file : prog_file) =
  if outline_ranked && entry_plan = None then refuse "outlining requires an admitted entry plan";
  let globals = Option.fold ~none:[] ~some:(Entry_plan.admitted file preconditions) entry_plan in
  let state =
    {
      file;
      plan = entry_plan;
      outline_ranked;
      node_limit;
      names = Source_names.of_file file;
      expanded = Hashtbl.create 16;
      calls = 0;
      nodes = 0;
      pruned = 0;
      outlined = [];
      helpers = [];
    }
  in
  let some_need =
    List.exists (fun g -> needed g.dbody) file.fgadgets
    || List.exists (fun p -> needed p.pbody) file.fprograms
  in
  if entry_plan = None && not some_need then (file, report_of state)
  else begin
    Ambient_reads.check file;
    let scope = { stack = []; ranks = []; globals; aliases = globals; placement = None } in
    let gadget g = { g with dbody = walk state { scope with stack = [ g.dname ] } g.dbody } in
    let program p =
      match entry_plan with
      | Some plan when p.pname <> plan.entry -> p
      | _ -> { p with pbody = walk state scope p.pbody }
    in
    let fgadgets = if entry_plan = None then List.map gadget file.fgadgets else file.fgadgets in
    let fprograms = List.map program file.fprograms in
    ({ file with fgadgets = fgadgets @ List.rev state.helpers; fprograms }, report_of state)
  end
