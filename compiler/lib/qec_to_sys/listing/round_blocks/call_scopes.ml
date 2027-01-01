(* A unit of the listing as the round-block check (L2b) reads it: its calls, its requests of encoded blocks and the
   operations that may give ancillas back, each with the scopes around it. *)

open Gexpr
open Block_env
open Unit_facts
open Given_back
module S = Sys_ast

(* a scope around a statement: a loop (its node, binder, bounds, period), a dispatch arm (its dispatch's node, selector,
   arm) or a guard; scopes are listed outermost first *)
type frame = Loop of int * string * idx * idx * idx | Arm of int * idx * int | Guard of int
type call = { cid : int; cframes : frame list; callee : string; args : idx list; at : idx }

(* an operation that may give ancillas back: its node, its scopes, its ranges (lo, length; None: anything), its start
   and its duration (None: not known) *)
type event = {
  eid : int;
  eframes : frame list;
  eranges : range list option Lazy.t;
  eat : idx;
  edur : idx option;
  ewhat : string;
}

(* a declared request of [count] ancillas from [first] *)
type block_request = { bframes : frame list; first : idx; count : idx; bat : idx }

(* a batched request: one tagged request per trip, from the first trip (P6's split) *)
type batch = { around : frame list; loop : frame; trips : idx; amount : idx; from : idx; from_at : idx }

(* a unit: its name, its carried facts, its statements, and what was proved about them *)
type t = {
  env : Block_env.t;
  name : string;
  requires : facts;
  quantified : Requires.clause list;
  calls : call list;
  requests : block_request list;
  batches : batch list;
  events : event list;
  rebound : string option (* a name that is rebound in scope or has L2b's reserved form *);
  instances : (string, facts) Hashtbl.t (* `Loop_instances` *);
  lates : (string, idx option) Hashtbl.t (* `Trip_ends` *);
  prefix_contexts : (string, Sysc_prove.ctx) Hashtbl.t;
}

let site_exprs (ss : S.site list) =
  List.concat_map (fun (s : S.site) -> s.S.sidx :: Option.to_list s.S.shi) ss

let read (env : Block_env.t) (name : string) (formals : string list) (body : S.prog) : t =
  let node = ref 0 in
  let calls = ref [] and requests = ref [] and batches = ref [] and events = ref [] in
  let rebound = ref env.reserved_name in
  (* B1: every name L2b makes has the form rv_l2b...; a unit in which any name has that form
     (a formal, a parameter, a binder, a name an expression reads) proves nothing *)
  let reserved (es : idx list) =
    List.iter
      (fun e ->
        List.iter
          (fun v -> if Expand_env.has_prefix "rv_l2b" v && !rebound = None then rebound := Some v)
          (Sysc_ir.expr_vars e))
      es
  in
  reserved (List.map (fun v -> Var v) (formals @ env.f.S.params));
  let rec walk scope frames = function
    | S.Skip -> ()
    | S.Seq (a, b) ->
        walk scope frames a;
        walk scope frames b
    | S.Op o -> (
        reserved
          ((o.S.at :: (match o.S.kind with S.RequestAncilla c | S.ReleaseAncilla c -> [ c ] | _ -> []))
          @ site_exprs (o.S.sites @ o.S.work @ o.S.consumes));
        incr node;
        let fr = List.rev frames in
        (match (o.S.kind, o.S.sites) with
        | S.RequestAncilla count, [ s ] when anc s && tagged o && site_is s count ->
            requests := { bframes = fr; first = s.S.sidx; count; bat = o.S.at } :: !requests
        | _ -> ());
        if gives_anything o then
          events :=
            {
              eid = !node;
              eframes = fr;
              eranges = lazy None;
              eat = o.S.at;
              edur = Some (Lit 0);
              ewhat =
                Printf.sprintf "`%s` without an ancilla site at %s ns" (S.opkind_pretty o.S.kind) (pp o.S.at);
            }
            :: !events;
        match gives_back o with
        | [] -> ()
        | rs ->
            events :=
              {
                eid = !node;
                eframes = fr;
                eranges = lazy (Some rs);
                eat = o.S.at;
                edur = (match o.S.kind with S.ReleaseAncilla _ -> Some (Lit 0) | _ -> None);
                ewhat =
                  Printf.sprintf "`%s` of ancilla[%s] at %s ns" (S.opkind_pretty o.S.kind)
                    (String.concat ", " (List.map (fun (lo, len) -> pp lo ^ " +" ^ pp len) rs))
                    (pp o.S.at);
              }
              :: !events)
    | S.ForRange (v, lo, hi, per, b) ->
        if List.mem v scope && !rebound = None then rebound := Some v;
        reserved [ Var v; lo; hi; per ];
        incr node;
        let fr = Loop (!node, v, lo, hi, per) in
        (match b with
        | S.Op ({ S.kind = S.RequestAncilla amount; S.sites = [ site ]; _ } as o)
          when fold lo = Lit 0 && anc site && tagged o && site_is site amount ->
            batches :=
              {
                around = List.rev frames;
                loop = fr;
                trips = hi;
                amount;
                from = site.S.sidx;
                from_at = o.S.at;
              }
              :: !batches
        | _ -> ());
        walk (v :: scope) (fr :: frames) b
    | S.Guard (_, b) | S.GuardNot (_, b) ->
        incr node;
        walk scope (Guard !node :: frames) b
    | S.Case (sel, arms) ->
        reserved [ sel ];
        incr node;
        let id = !node in
        List.iter (fun (k, b) -> walk scope (Arm (id, sel, k) :: frames) b) arms
    | S.Call (callee, args, at) ->
        reserved (at :: args);
        incr node;
        let fr = List.rev frames in
        calls := { cid = !node; cframes = fr; callee; args; at } :: !calls;
        events :=
          {
            eid = !node;
            eframes = fr;
            eranges =
              lazy
                (Option.map
                   (fun hs ->
                     let on = subst_idx (bind (gadget env callee) args) in
                     List.map
                       (fun (lo, hi) ->
                         let lo = fold (on lo) in
                         (lo, fold (Sub (on hi, lo))))
                       hs)
                   (summary env callee));
            eat = at;
            edur = Some (span_at env callee args);
            ewhat = Printf.sprintf "the call of `%s` at %s ns" callee (pp at);
          }
          :: !events
  in
  walk (formals @ env.f.S.params) [] body;
  {
    env;
    name;
    requires = requires_of env name;
    quantified = quantified_of env name;
    calls = List.rev !calls;
    requests = !requests;
    batches = !batches;
    events = List.rev !events;
    rebound = !rebound;
    instances = Hashtbl.create 16;
    lates = Hashtbl.create 64;
    prefix_contexts = Hashtbl.create 16;
  }

let same_frame a b =
  match (a, b) with
  | Loop (i, _, _, _, _), Loop (j, _, _, _, _) | Guard i, Guard j -> i = j
  | Arm (i, _, k), Arm (j, _, l) -> i = j && k = l
  | _ -> false

(* the scopes two statements share, and what is left of each *)
let rec split xs ys =
  match (xs, ys) with
  | x :: xs', y :: ys' when same_frame x y ->
      let s, a, b = split xs' ys' in
      (x :: s, a, b)
  | _ -> ([], xs, ys)

(* the other statement runs in a dispatch arm the call's own dispatch excludes: in one
   execution of that dispatch only (the same trip of every loop around it) *)
let exclusive xs ys =
  match (xs, ys) with Arm (i, _, k) :: _, Arm (j, _, l) :: _ -> i = j && k <> l | _ -> false

let facts_of (frames : frame list) : facts =
  List.concat_map
    (function
      | Loop (_, v, lo, hi, _) -> loop_facts v lo hi | Arm (_, sel, k) -> arm_facts sel k | Guard _ -> [])
    frames

let is_loop = function Loop _ -> true | _ -> false

let frame_exprs (frames : frame list) : idx list =
  List.concat_map
    (function
      | Loop (_, v, lo, hi, per) -> [ Var v; lo; hi; per ] | Arm (_, sel, _) -> [ sel ] | Guard _ -> [])
    frames

(* the scopes of a statement from loop [id] inwards (the loop first), and those before it *)
let rec from id = function
  | [] -> []
  | Loop (i, _, _, _, _) :: _ as l when i = id -> l
  | _ :: rest -> from id rest

let rec before id = function
  | [] -> []
  | Loop (i, _, _, _, _) :: _ when i = id -> []
  | fr :: rest -> fr :: before id rest

let frame_ids frames =
  String.concat ","
    (List.map
       (function
         | Loop (i, _, _, _, _) | Guard i -> string_of_int i | Arm (i, _, k) -> Printf.sprintf "%d:%d" i k)
       frames)

let is_loop_at id = function Loop (i, _, _, _, _) -> i = id | _ -> false

(* the offset of a trip within its loops, at least 0, and at most this *)
let offset_max frames =
  List.fold_left
    (fun acc fr ->
      match fr with
      | Loop (_, v, lo, hi, per) ->
          if Sysc_ir.at_most_one lo hi then acc
          else if S.declared_step v per then
            Add (acc, Sum ("rv_l2bstep", Sub (hi, lo), subst_idx [ (v, Add (lo, Var "rv_l2bstep")) ] per))
          else Add (acc, Mul (Sub (Var v, lo), per))
      | _ -> acc)
    (Lit 0) frames

(* the offset of a trip within its loops, at least this *)
let offset_min frames =
  List.fold_left
    (fun acc fr ->
      match fr with
      | Loop (_, v, lo, hi, per) ->
          if Sysc_ir.at_most_one lo hi || S.declared_step v per then acc
          else Add (acc, Mul (Sub (Var v, lo), per))
      | _ -> acc)
    (Lit 0) frames

(* A name L2b makes for a loop, new where it is put: [base], or the first of `base_2`, `base_3`,
   ... that no expression of [among] mentions ([not_new] counts the times [base] was taken).  Two
   trips of a loop, or two statements' copies of one loop, under one name would be one variable
   to the prover, which would then prove them apart from nothing: the name is tested, not
   assumed. *)
let made_name (not_new : int ref) (base : string) (among : idx list) : string =
  let mentioned n = List.exists (fun e -> List.mem n (Sysc_ir.expr_vars e)) among in
  if not (mentioned base) then base
  else begin
    incr not_new;
    let rec next k =
      let n = Printf.sprintf "%s_%d" base k in
      if mentioned n then next (k + 1) else n
    in
    next 2
  end

(* The names L2b makes are numbered by the loop they stand for (its node in the unit, `Loop`):
   another statement's binder renamed apart `rv_l2br<node>_<binder>`, a loop's two trips
   `rv_l2bw<node>` and `rv_l2bd<node>`, the binder of the sum of a loop's steps
   `rv_l2bstep<node>`.  A node is a unit's own count, so the names made in a unit do not depend
   on the units read before it (numbered by a counter over the whole listing, an atom's
   number, and with it its place in the prover's order of atoms, would move with the order of
   reading), and the same two statements get the same facts every time they are compared.
   In one attempt a loop is renamed at most once (the call's own copy keeps the listing's
   binder) and has one pair of trips, and the listing has no name of these forms (B1), so the
   names are new where they are put: `made_name` tests that against the facts and scopes they
   join and takes another name if not (`names_taken` counts it, printed with SYSC_L2B_STATS beside
   the names made: 0 on every listing so far).  A count above 0 is not an error: the attempt
   goes on under the other name, and the count shows a loop renamed twice in one attempt.  No
   table here or in the prover is keyed by a made name with a value its facts decide: `apart`,
   `lates`, `prefix_ctxs` and `instance_memo` are keyed by nodes, a context's memo is its own,
   and the prover's atom tables are functions of their keys. *)
let made (env : Block_env.t) base among =
  env.names_made <- env.names_made + 1;
  made_name env.names_taken base among

(* another statement's own scopes, with their binders renamed apart from the call's; [among]:
   the expressions the renamed scopes join *)
let rename (env : Block_env.t) ~(among : idx list) (frames : frame list) : (string * idx) list * frame list =
  let among = among @ frame_exprs frames in
  List.fold_left
    (fun (names, acc) fr ->
      match fr with
      | Loop (i, v, lo, hi, per) ->
          let v' = made env (Printf.sprintf "rv_l2br%d_%s" i v) (List.map snd names @ among) in
          let s e = subst_idx names e in
          ((v, Var v') :: names, acc @ [ Loop (i, v', s lo, s hi, subst_idx ((v, Var v') :: names) per) ])
      | Arm (i, sel, k) -> (names, acc @ [ Arm (i, subst_idx names sel, k) ])
      | Guard _ -> (names, acc @ [ fr ]))
    ([], []) frames
