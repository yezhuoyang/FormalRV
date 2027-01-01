(* Check `cover-overlap`: two covering blocks that face one data qubit are not alive at once.

   A statement `transversal CX F[e] X[G[b][j]] ..` (its mirror with Z rows, its family form) lays the
   block F[e], the cover, over logical rows of the block G[b]: one CNOT between a covering qubit and
   the data qubit it faces (docs/design/COVER_ACCESS_PROPOSAL.md).  On a machine where the qubit that
   faces a data qubit is one fixed qubit (the LDPC-cat chip of arXiv:2610.37839, Sec.
   `sec:ldpc-cat-zaccess` of its source), two covers that face one data qubit hold that same qubit, so
   they cannot be alive together.  The listing gives each cover ancilla qubits of its own, and the
   resource VM keeps two gates on one data qubit apart and no more.  This check reads the schedule P6
   wrote and refuses a compile in which two such covers can be alive at once.  It changes no unit.

   The words, as the compiler holds them:

   - A cover is a group of qubits a unit requests (`alloc LogicalAncilla[..]`, `LogicalAncilla@CODE`)
     that holds a covering block: P2 records the group at the statement (`Expand_env.cover_groups`); a
     copy of the group that a loop pass makes is a cover too (`Sysc_ir.group_origin`).
   - Its support is every qubit of another block that a two-qubit gate couples to one of its qubits,
     anywhere in the unit, taken or not: the pairs of a row that is a number, the pairs of a family
     under its masks, and for a row that is not a number in the unit (a call of
     `coverLayer<K>__<Code>`) the sites of every row of the code.  A gate with a qubit of a plain
     group (a check qubit of a merge) is not a coupling to a block.
   - It is alive from the start of the request of its group (the reset of its qubits) to the end of
     the last readout of its qubits when every one of them is read in the sequence of the request,
     else to the release of the group, which follows every use of its qubits.
   - Time is the printed start of each operation in the schedule of P6: an operation in a loop runs at
     its printed start plus the trips before it times the loop's period, a call's operations at the
     call's start plus their own.

   What is decided, unit by unit, callees first, each unit under its carried precondition as P6
   scheduled it ([check]):

   - in one sequence, two lifetimes in one frame of time: one ends no later than the other starts, or
     their supports share no qubit, or the compile is refused;
   - a loop: the covers of two trips, one period apart or more; then the loop stands in the sequence
     around it for its covers, from the first trip's start to the last trip's end, a time that reads
     the index bounded over the trips (`Gexpr.extremes`);
   - a call: the callee's covers at its arguments, moved to the call's start;
   - the alternatives of a `case` exclude each other and are not compared; a guard's body is taken.

   Two supports share a qubit when two addresses of one register are equal: addresses with one
   symbolic part (`Linear_terms.split`) by their constants, others apart only where one provably lies
   above the other (`Address_separation.geq_by`).  Two times are ordered by their constants when their symbolic
   parts are one, else by `Polynomial_forms.geq`.  An end that reads a count written as a minimum with an arm
   that is a number (a callee's loop of `min(6, m - 6j)` trips, `[x >= 1]*a + [x = 0]*b` with
   `x = b - a`, the identity proved by `Presence_bounds.min_arms`) has a second end with the minimum taken at
   that number, where the end grows with it ([raised]); a refusal that still stands names the bound.

   Refused as undecided, never accepted: times the provers do not order; supports not shown apart
   (a row that is not a number against any row of its block; addresses that read the index of a loop
   whose range is not a number); the trips of a loop with a declared step; a unit that calls itself
   and holds a cover; a cover that is a stored block; a cover handed to a unit other than a round
   helper or a dispatch helper, or to a premise; a cover whose request and release are not in one
   sequence.

   What stands behind an acceptance:
   - P4, P5 and P6 keep each unit's operations in the order of the unit (K4, K5 and K6 check the
     content), so the n-th operation of the unit after P4, where groups have names, is the n-th of its
     schedule, where they have times.  The walk checks it as far as it reads: the kinds agree one by
     one, and every operation of a cover names qubits of that cover's request.
   - One operation of a unit that P6 lists twice is read as the one it is: a decode whose width is not a
     number and may pass the widest band that fits the decoder's latency (`Service_demand.decode_fit`) is
     listed in its plain form and in its form with an input phase, one after the other, each alone under
     its presence.  The pair is that decode only where both read the same records over the same rounds
     from the same start and their two counts are the scheduler's for the width of those records at the
     machine's threshold, computed again here ([split_decode]); the counts exclude each other.  P6 puts
     nothing between the two and reorders nothing around them (the segment before is flushed and the pair
     is one barrier); a pair that is not this one is two operations, and the walk refuses it.
   - A unit's carried precondition holds at its calls, as P5, P6 and C6 take it.
   - The VM runs the printed schedule: no operation before its printed start, a readout for the
     machine's `measure_ns`.

   Entry points: [roles] on the units after P4, [check] on the units P6 scheduled. *)

open Gexpr
open Sysc_ir
module S = Sys_ast

exception Overlap of string

let fail fmt = Printf.ksprintf (fun s -> raise (Overlap s)) fmt
let covers = ref 0
let units_with_covers = ref 0
let together = ref 0

let reset () =
  covers := 0;
  units_with_covers := 0;
  together := 0

(* The operations of a unit that belong to a cover (after P4: groups have names) *)

type role =
  | Request of int
  | Release of int
  | Read of int * int option (* the qubit's index in the group, when a number *)
  | Couple of int * int (* the operand that is the covered qubit: 0 or 1 *)

(* The covers of a unit: [kinds] one letter an operation, in the unit's order; [ops] and [calls] the
   roles of the n-th operation and the cover whose layer the n-th call is; a cover's statements and
   the width of its group. *)
type roles = {
  kinds : Bytes.t;
  ops : (int, role list) Hashtbl.t;
  calls : (int, int) Hashtbl.t;
  stmts : string list array;
  widths : int option array;
}

let kind_of_op : op -> char = function
  | G1 _ -> 'g'
  | G2 _ -> 'G'
  | Meas _ -> 'm'
  | Decode _ -> 'd'
  | Frame _ -> 'f'
  | Parity _ -> 'p'
  | Magic _ -> 'k'
  | Rotate _ -> 'o'
  | Req _ | ReqA _ -> 'q'
  | Rel _ | RelA _ -> 'l'
  | Route _ -> 'r'
  | Premise _ -> 'x'

let kind_of_listed (o : S.op) : char =
  match o.S.kind with
  | S.Gate1q _ -> 'g'
  | S.Gate2q _ -> 'G'
  | S.Measure _ -> 'm'
  | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> 'd'
  | S.PauliFrameUpdate | S.PauliFrameTable -> 'f'
  | S.ParityRecord _ -> 'p'
  | S.RequestMagic _ -> 'k'
  | S.PpmRotate _ -> 'o'
  | S.RequestAncilla _ -> 'q'
  | S.ReleaseAncilla _ -> 'l'
  | S.Route -> 'r'
  | S.Premise _ -> 'x'
  | S.IdleExtract _ -> 'i'

(* the sites of every row a `coverLayer` helper lays a block over, from the helper's alternatives *)
let helper_sites (u : unit_) : int array =
  let at_zero e =
    try Some (idx_eval (fun v -> if v = "dbase" then 0 else raise Not_found) e) with _ -> None
  in
  let sites =
    List.concat_map
      (function
        | G2 (_, a, b) ->
            List.filter_map
              (function
                | (QD e | QP e) when List.mem "dbase" (expr_vars e) -> (
                    match at_zero e with
                    | Some q -> Some q
                    | None ->
                        fail "%s: the site %s of a row is not a number above the block's base" u.uname (pp e))
                | _ -> None)
              [ a; b ]
        | _ -> [])
      (ops_of u.ubody)
  in
  Array.of_list (List.sort_uniq compare sites)

(* [roles units]: the covers of every unit that holds one, by unit, and the sites of the `coverLayer`
   helpers.  [units] are the units after P4. *)
let roles (units : unit_ list) : (string, roles) Hashtbl.t * (string, int array) Hashtbl.t =
  let by_unit = Hashtbl.create 16 and helpers = Hashtbl.create 4 in
  List.iter
    (fun (u : unit_) ->
      if Expand_env.has_prefix Expand_env.cover_prefix u.uname then
        Hashtbl.replace helpers u.uname (helper_sites u))
    units;
  List.iter
    (fun (u : unit_) ->
      let recorded = List.filter (fun (n, _, _) -> n = u.uname) !Expand_env.cover_groups in
      List.iter
        (function
          | _, None, s ->
              fail
                "%s: `%s` lays a stored block over the rows: a cover the check follows is a block its unit \
                 prepares and reads"
                u.uname s
          | _ -> ())
        recorded;
      let statements g =
        List.sort_uniq compare
          (List.filter_map (fun (_, h, s) -> if h = Some g then Some s else None) recorded)
      in
      let is_cover g = List.exists (fun (_, h, _) -> h = Some (group_origin g)) recorded in
      let block g =
        List.mem (u.uname, group_origin g) !Expand_env.port_groups
        || Hashtbl.mem Expand_env.port_group_n (group_origin g)
      in
      (* a call of a `coverLayer` helper names its cover by the group's base: one no statement recorded is a
         cover the table does not hold *)
      let names_base e =
        List.filter_map
          (fun v -> if Expand_env.is_base_var v then Some (Expand_env.group_of_base_var v) else None)
          (expr_vars e)
      in
      if recorded = [] then
        ignore
          (fold_prog
             (fun () -> function
               | Call (name, [ _; cw; _ ]) when Expand_env.has_prefix Expand_env.cover_prefix name ->
                   fail
                     "%s: the call of %s lays the block at %s over a row, and no statement of the unit is \
                      recorded for it"
                     u.uname name (pp cw)
               | _ -> ())
             () u.ubody)
      else begin
        let ids : (string, int) Hashtbl.t = Hashtbl.create 8 and widths = Hashtbl.create 8 in
        let stmts = ref [] and n = ref 0 in
        ignore
          (fold_prog
             (fun () -> function
               | Def (g, w, _) when is_cover g ->
                   Hashtbl.replace widths g (match fold w with Lit k -> Some k | _ -> None)
               | Op (Req g) when is_cover g ->
                   if Hashtbl.mem ids g then fail "%s: the group %s of a cover is requested twice" u.uname g;
                   Hashtbl.replace ids g !n;
                   incr n;
                   stmts := statements (group_origin g) :: !stmts
               | _ -> ())
             () u.ubody);
        let stmts = Array.of_list (List.rev !stmts) in
        let what id = String.concat "` and `" stmts.(id) in
        let cover = function QG (g, _) -> Hashtbl.find_opt ids g | _ -> None in
        let ops = Hashtbl.create 64 and calls = Hashtbl.create 8 in
        let kinds = Buffer.create 1024 in
        let i = ref 0 and j = ref 0 in
        let add r = Hashtbl.replace ops !i (r :: Option.value ~default:[] (Hashtbl.find_opt ops !i)) in
        ignore
          (fold_prog
             (fun () -> function
               | Op o ->
                   Buffer.add_char kinds (kind_of_op o);
                   (match o with
                   | Req g -> Option.iter (fun id -> add (Request id)) (Hashtbl.find_opt ids g)
                   | Rel g -> Option.iter (fun id -> add (Release id)) (Hashtbl.find_opt ids g)
                   | Meas (_, (QG (_, e) as q), _) ->
                       Option.iter
                         (fun id -> add (Read (id, match fold e with Lit k -> Some k | _ -> None)))
                         (cover q)
                   | G2 (_, a, b) ->
                       (* the other operand, when it is a qubit of a block: data, an absolute address, a group
                        that holds encoded blocks *)
                       let covered own = function
                         | QD _ | QP _ | QA _ -> true
                         | QG (h, _) -> (match own with QG (g, _) -> h <> g | _ -> true) && block h
                       in
                       Option.iter (fun id -> if covered a b then add (Couple (id, 1))) (cover a);
                       Option.iter (fun id -> if covered b a then add (Couple (id, 0))) (cover b)
                   | Premise (name, qs, _) ->
                       List.iter
                         (fun q ->
                           Option.iter
                             (fun id ->
                               fail "%s: the premise %s acts on the cover of `%s`" u.uname name (what id))
                             (cover q))
                         qs
                   | _ -> ());
                   incr i
               | Call (name, args) ->
                   let named =
                     List.filter_map (fun g -> Hashtbl.find_opt ids g) (List.concat_map names_base args)
                   in
                   (match args with
                   | [ _; cw; _ ] when Expand_env.has_prefix Expand_env.cover_prefix name -> (
                       match List.filter_map (fun g -> Hashtbl.find_opt ids g) (names_base cw) with
                       | [ id ] -> Hashtbl.replace calls !j id
                       | _ ->
                           fail
                             "%s: the call of %s lays the block at %s over a row, and the block is not one \
                              cover of the unit"
                             u.uname name (pp cw))
                   | [ _; cq; _ ]
                     when (Expand_env.has_prefix Expand_env.ladder_prefix name
                          || Expand_env.has_prefix Expand_env.fan_prefix name)
                          && List.exists (fun g -> Hashtbl.mem ids g) (names_base cq) ->
                       fail "%s: a qubit of the cover of `%s` is the check qubit of %s" u.uname
                         (what (List.hd named))
                         name
                   | _ ->
                       if
                         named <> []
                         && not (Expand_env.is_round_helper name || Expand_env.is_dispatch_helper name)
                       then
                         fail
                           "%s: the cover of `%s` is handed to %s: a cover is followed in the unit that \
                            prepares it"
                           u.uname
                           (what (List.hd named))
                           name);
                   incr j
               | _ -> ())
             () u.ubody);
        Hashtbl.replace by_unit u.uname
          {
            kinds = Buffer.to_bytes kinds;
            ops;
            calls;
            stmts;
            widths =
              Array.of_list
                (List.map
                   (fun (g, _) -> Option.join (Hashtbl.find_opt widths g))
                   (List.sort
                      (fun (_, a) (_, b) -> compare a b)
                      (Hashtbl.fold (fun g id acc -> (g, id) :: acc) ids [])));
          }
      end)
    units;
  (by_unit, helpers)

(* Supports and lifetimes *)

(* the qubits base + o of one register, the offsets in order *)
type chunk = { anc : bool; base : idx; offs : int array }
type support = Qubits of chunk list | Any of string (* why no narrower set is known *)

(* [who] is alive from [from_], and each time of [ends] is at or after its end: the first is the one
   printed, a second one is a bound the provers order where they do not order the first.  Times are in
   the frame of the sequence that holds the life, each with its split into a symbolic part and a
   constant.  [called]: it is a cover of a callee. *)
type life = {
  who : string;
  called : bool;
  supp : support;
  from_ : idx;
  fkey : string * int;
  ends : (idx * (string * int)) list;
  bound : (string * idx) option (* what one of the later ends rests on ([raised]), and that end *);
}

let keyed (e : idx) : idx * (string * int) =
  let e = fold e in
  (e, Linear_terms.split e)

(* An end that reads a count written as a minimum.  `[x >= 1]*a + [x = 0]*b` with `x = b - a` is the
   lesser of a and b (Presence_bounds.min_arms proves the identity, under the facts in force), so it is at most
   an arm that is a number.  [raised e]: [e] with each such minimum taken at that number where [e] grows
   with it (a sum, a product, the left of a truncated subtraction, the dividend of a division by a
   positive number: all over the naturals), and the minima taken; None when [e] holds none.  A minimum
   whose arms are not numbers is left as it is. *)
let raised (e : idx) : (idx * string) option =
  let taken = ref [] in
  let rec up e =
    let minimum =
      match e with
      | Add _ | Mul _ | Sub (Lit 1, _) -> ( try Presence_bounds.min_arms e with _ -> None)
      | _ -> None
    in
    match minimum with
    | Some (a, b) when match (fold a, fold b) with Lit _, _ | _, Lit _ -> true | _ -> false ->
        let k =
          match (fold a, fold b) with Lit x, Lit y -> min x y | Lit x, _ | _, Lit x -> x | _ -> assert false
        in
        taken := Printf.sprintf "`%s` at most %d" (pp (S.fold_pr e)) k :: !taken;
        Lit k
    | _ -> (
        match e with
        | Add (x, y) -> Add (up x, up y)
        | Mul (x, y) -> Mul (up x, up y)
        | Sub (x, y) -> Sub (up x, y)
        | Div (x, (Lit k as d)) when k > 0 -> Div (up x, d)
        | e -> e)
  in
  let e' = up e in
  if !taken = [] then None else Some (fold e', String.concat ", " (List.rev !taken))

(* a life whose printed end holds such a minimum has the raised end as a second one *)
let life ?(called = false) ?bound who supp from_ ends =
  let from_, fkey = keyed from_ in
  let ends = List.map keyed ends in
  let bound = Option.map (fun (what, e) -> (what, fold e)) bound in
  match (bound, ends) with
  | None, (e0, _) :: rest -> (
      match raised e0 with
      | Some (e', what) ->
          { who; called; supp; from_; fkey; ends = List.hd ends :: keyed e' :: rest; bound = Some (what, e') }
      | None -> { who; called; supp; from_; fkey; ends; bound })
  | _ -> { who; called; supp; from_; fkey; ends; bound }

(* the bound a refusal names, where a life has one *)
let bounded (lives : life list) : string =
  String.concat ""
    (List.filter_map
       (fun (l : life) ->
         Option.map
           (fun (what, e) -> Printf.sprintf "; with %s, %s ends by %s ns" what l.who (pp (S.fold_pr e)))
           l.bound)
       lives)

let until (l : life) : idx = fst (List.hd l.ends)
let time (e : idx) : string = pp (S.fold_pr e)

let qubit_text (anc : bool) (e : idx) : string =
  S.site_pretty (S.site_at (if anc then S.RAnc else S.RData) (fold e))

(* a <= b at every valuation: Some true; a > b at every valuation: Some false *)
let no_later ((sa, ca) : string * int) (a : idx) ((sb, cb) : string * int) (b : idx) : bool option =
  if sa = sb then Some (ca <= cb)
  else if Polynomial_forms.geq b a then Some true
  else if Polynomial_forms.geq a (fold (Add (b, Lit 1))) then Some false
  else None

type meet = Apart | Shared of string | Unknown of string

let meet_chunks (a : chunk) (b : chunk) : meet =
  if a.anc <> b.anc || Array.length a.offs = 0 || Array.length b.offs = 0 then Apart
  else
    let sa, ca = Linear_terms.split a.base and sb, cb = Linear_terms.split b.base in
    let na = Array.length a.offs and nb = Array.length b.offs in
    if sa = sb then begin
      (* the two sets of constants, both in order *)
      let rec go i j =
        if i >= na || j >= nb then Apart
        else
          let x = ca + a.offs.(i) and y = cb + b.offs.(j) in
          if x = y then Shared (qubit_text a.anc (Add (a.base, Lit a.offs.(i))))
          else if x < y then go (i + 1) j
          else go i (j + 1)
      in
      go 0 0
    end
    else begin
      let alo = ca + a.offs.(0)
      and ahi = ca + a.offs.(na - 1) + 1
      and blo = cb + b.offs.(0)
      and bhi = cb + b.offs.(nb - 1) + 1 in
      if Address_separation.geq_by sa ahi sb blo || Address_separation.geq_by sb bhi sa alo then Apart
      else
        Unknown
          (Printf.sprintf "%s and %s are not told apart"
             (qubit_text a.anc (Add (a.base, Lit a.offs.(0))))
             (qubit_text b.anc (Add (b.base, Lit b.offs.(0)))))
    end

let meet (a : support) (b : support) : meet =
  match (a, b) with
  | Any why, _ | _, Any why -> Unknown why
  | Qubits xs, Qubits ys -> (
      let unknown = ref None in
      let shared =
        List.find_map
          (fun x ->
            List.find_map
              (fun y ->
                match meet_chunks x y with
                | Shared q -> Some q
                | Unknown why ->
                    if !unknown = None then unknown := Some why;
                    None
                | Apart -> None)
              ys)
          xs
      in
      match (shared, !unknown) with
      | Some q, _ -> Shared q
      | None, Some why -> Unknown why
      | None, None -> Apart)

let facing = function
  | Shared q -> "both face " ^ q
  | Unknown why -> "they are not shown to face different qubits (" ^ why ^ ")"
  | Apart -> ""

(* [l] has ended at the time [start], at every valuation: one of its ends is no later *)
let ended (l : life) ((start, key) : idx * (string * int)) : bool =
  List.exists (fun (e, k) -> no_later k e key start = Some true) l.ends

(* [l] is alive at the time [start], at every valuation, by its printed end *)
let alive_at (l : life) ((start, key) : idx * (string * int)) : bool =
  let e, k = List.hd l.ends in
  no_later k e key start = Some false

(* Two lifetimes of one frame: ordered, or on supports that share no qubit. *)
let compare_lives (unit_name : string) (a : life) (b : life) : unit =
  if not (ended a (b.from_, b.fkey) || ended b (a.from_, a.fkey)) then
    match meet a.supp b.supp with
    | Apart -> incr together
    | m ->
        fail "%s: %s is alive from %s ns to %s ns and %s from %s ns to %s ns%s: %s%s" unit_name a.who
          (time a.from_)
          (time (until a))
          b.who (time b.from_)
          (time (until b))
          (if alive_at a (b.from_, b.fkey) && alive_at b (a.from_, a.fkey) then ""
           else ", times the check does not order")
          (facing m)
          (bounded [ a; b ])

(* addresses of one register as chunks, one for each symbolic part *)
let chunks_of (addresses : (bool * idx) list) : chunk list =
  let table : (bool * string, (int * idx) list) Hashtbl.t = Hashtbl.create 16 in
  let order = ref [] in
  List.iter
    (fun (anc, e) ->
      let e = fold e in
      let s, c = Linear_terms.split e in
      match Hashtbl.find_opt table (anc, s) with
      | Some l -> Hashtbl.replace table (anc, s) ((c, e) :: l)
      | None ->
          order := (anc, s) :: !order;
          Hashtbl.replace table (anc, s) [ (c, e) ])
    addresses;
  List.rev_map
    (fun ((anc, _) as k) ->
      (* the chunk starts at the address of the least constant *)
      let l = List.sort (fun (c, _) (d, _) -> compare c d) (Hashtbl.find table k) in
      let least, base = List.hd l in
      { anc; base; offs = Array.of_list (List.sort_uniq compare (List.map (fun (c, _) -> c - least) l)) })
    !order

let reads (v : string) (e : idx) : bool = List.mem v (expr_vars e)

(* a support over every value of [v] in [lo, hi): each value when the range is a number of at most
   [limit] values, else any qubit *)
let over_trips ?(limit = 256) (v : string) (lo : idx) (hi : idx) (s : support) : support =
  match s with
  | Any _ -> s
  | Qubits cs when not (List.exists (fun c -> reads v c.base) cs) -> s
  | Qubits cs -> (
      match (fold lo, fold hi) with
      | Lit l, Lit h when h - l <= limit ->
          Qubits
            (List.concat_map
               (fun c ->
                 if not (reads v c.base) then [ c ]
                 else
                   List.init
                     (max 0 (h - l))
                     (fun k -> { c with base = fold (subst_idx [ (v, Lit (l + k)) ] c.base) }))
               cs)
      | _ ->
          Any
            (Printf.sprintf "their qubits read the index of the loop over %s, whose range is not a number" v))

let subst_support (env : (string * idx) list) : support -> support = function
  | Any _ as s -> s
  | Qubits cs -> Qubits (List.map (fun c -> { c with base = fold (subst_idx env c.base) }) cs)

(* The schedule of a unit *)

(* a cover while its unit is walked *)
type state = {
  stmt : string;
  width : int option;
  mutable scope : int; (* the sequence of its request *)
  mutable depth : int; (* the loops around that sequence *)
  mutable start : idx option;
  mutable place : string * int (* the address of its first qubit, split *);
  mutable release : idx option;
  mutable read : (int * idx) list (* a qubit read in the sequence, the end of its readout *);
  mutable read_elsewhere : bool;
  mutable faced : (bool * idx) list (* single qubits it is coupled to *);
  mutable blocks : chunk list (* the rows of a `coverLayer` call *);
  mutable anywhere : string option;
  mutable closed : bool;
}

(* [check ~measure_ns roles helpers scheduled]: every unit P6 scheduled, callees before callers, each
   with its formals, its scheduled body and the name the roles were recorded under. *)
let check ~(measure_ns : int) ?(decode_fit : int option)
    ((by_unit, helpers) : (string, roles) Hashtbl.t * (string, int array) Hashtbl.t)
    (scheduled : (string * string list * S.prog) list) : unit =
  (* One decode of the unit in P6's two forms (Sysc_schedule, `Decode` under `present`): a decode whose
     width is not a number and may pass [decode_fit] bits is listed twice, one after the other at one
     start, the plain form under `[bits >= 1]*[bits <= fit]` trips and the form with an input phase under
     `[bits > fit]` trips.  Read here as that one decode only where it is checked to be: the two loops
     follow each other, each holds one decode and nothing else, the two decodes read the same records
     over the same rounds from the same start, and the two counts are P6's for the width of those records,
     computed again here; they exclude each other at every width.  Anything else is two operations. *)
  let split_decode (p : S.prog) (q : S.prog) : S.op option =
    match (decode_fit, p, q) with
    | ( Some fit,
        S.ForRange (_, Lit 0, small, _, S.Op ({ S.kind = S.DecodeSyndrome r; _ } as plain)),
        S.ForRange (_, Lit 0, big, _, S.Op ({ S.kind = S.DecodeSyndromeInput (r', _); _ } as wide)) )
      when fold r = fold r'
           && plain.S.reads <> [] && plain.S.reads = wide.S.reads && plain.S.sites = wide.S.sites
           && plain.S.writes = wide.S.writes
           && fold plain.S.at = fold wide.S.at ->
        let bits =
          List.fold_left (fun a (b : S.rec_band) -> fold (Add (a, b.S.rlen))) (Lit 0) plain.S.reads
        in
        let pres e = Sub (Lit 1, Sub (Lit 1, e)) in
        let present = fold (pres bits) in
        if
          fold small = fold (Mul (present, pres (Sub (Lit (fit + 1), bits))))
          && fold big = fold (pres (Sub (bits, Lit fit)))
        then Some plain
        else None
    | _ -> None
  in
  let summaries : (string, string list * life list) Hashtbl.t = Hashtbl.create 64 in
  List.iter
    (fun (name, formals, body) ->
      (* under the unit's carried precondition, as P6 scheduled it *)
      let facts k =
        match Hashtbl.find_opt Expand_env.unit_requires name with
        | None -> k ()
        | Some r ->
            let ge, ne = Linear_bounds.facts_of_requires r in
            Linear_bounds.with_facts ~ge ~ne k
      in
      facts @@ fun () ->
      let roles = Hashtbl.find_opt by_unit name in
      let states =
        match roles with
        | None -> [||]
        | Some r ->
            Array.mapi
              (fun id stmts ->
                {
                  stmt = String.concat "` and `" stmts;
                  width = r.widths.(id);
                  scope = -1;
                  depth = 0;
                  start = None;
                  place = ("", 0);
                  release = None;
                  read = [];
                  read_elsewhere = false;
                  faced = [];
                  blocks = [];
                  anywhere = None;
                  closed = false;
                })
              r.stmts
      in
      let opi = ref 0 and calli = ref 0 and scopes = ref 0 and self_called = ref false in
      (* the loops around the point, innermost first *)
      let loops : (string * idx * idx) list ref = ref [] in
      (* an address read inside loops that the cover's sequence is not in: every value of their indices *)
      let face (st : state) (anc : bool) (e : idx) (offs : int array option) =
        let inner = List.filteri (fun k _ -> k < List.length !loops - st.depth) !loops in
        let inner = List.filter (fun (v, _, _) -> reads v e) inner in
        let values =
          List.fold_left
            (fun acc (v, lo, hi) ->
              match (acc, fold lo, fold hi) with
              | Some es, Lit l, Lit h when (h - l) * List.length es <= 4096 ->
                  Some
                    (List.concat_map
                       (fun x -> List.init (max 0 (h - l)) (fun k -> fold (subst_idx [ (v, Lit (l + k)) ] x)))
                       es)
              | _ -> None)
            (Some [ e ]) inner
        in
        match (values, offs) with
        | None, _ -> st.anywhere <- Some "its layer is in a loop whose range is not a number"
        | Some es, None -> st.faced <- List.map (fun x -> (anc, x)) es @ st.faced
        | Some es, Some offs -> st.blocks <- List.map (fun x -> { anc; base = x; offs }) es @ st.blocks
      in
      (* The n-th operation of the schedule is the n-th of the unit: the kinds agree one by one, and an
         operation with a role names the qubits of its cover, at the addresses of the cover's request. *)
      let displaced (st : state) what =
        fail
          "%s: the schedule does not list the unit's operations in the unit's order (the %s of the cover of \
           `%s` names other qubits): the check cannot place its covers"
          name what st.stmt
      in
      (* an address of the group: qubit [k] of it when given, else any of its qubits, where the address has
         the request's symbolic part *)
      let of_cover (st : state) ?k (e : idx) : bool =
        let sg, c = Linear_terms.split e and s0, c0 = st.place in
        match k with
        | Some k -> sg = s0 && c = c0 + k
        | None -> ( sg <> s0 || (c >= c0 && match st.width with Some w -> c < c0 + w | None -> true))
      in
      let listed (scope : int) (o : S.op) =
        (match roles with
        | Some r ->
            if !opi >= Bytes.length r.kinds || Bytes.get r.kinds !opi <> kind_of_listed o then
              fail
                "%s: the schedule does not list the unit's operations in the unit's order (operation %d): \
                 the check cannot place its covers"
                name !opi;
            let one what st = match o.S.sites with [ s ] -> s | _ -> displaced st what in
            List.iter
              (fun role ->
                match role with
                | Request id ->
                    let st = states.(id) in
                    st.place <- Linear_terms.split (one "request" st).S.sidx;
                    st.scope <- scope;
                    st.depth <- List.length !loops;
                    st.start <- Some o.S.at
                | Release id ->
                    let st = states.(id) in
                    if not (of_cover st ~k:0 (one "release" st).S.sidx) then displaced st "release";
                    if st.scope = scope then st.release <- Some o.S.at
                | Read (id, k) -> (
                    let st = states.(id) in
                    if not (of_cover st ?k (one "readout" st).S.sidx) then displaced st "readout";
                    match k with
                    | Some k when st.scope = scope ->
                        st.read <- (k, fold (Add (o.S.at, Lit measure_ns))) :: st.read
                    | _ -> st.read_elsewhere <- true)
                | Couple (id, operand) -> (
                    let st = states.(id) in
                    match (List.nth_opt o.S.sites operand, List.nth_opt o.S.sites (1 - operand)) with
                    | Some s, Some own when s.S.shi = None && own.S.shi = None ->
                        if own.S.sreg = S.RData || not (of_cover st own.S.sidx) then displaced st "layer";
                        face st (match s.S.sreg with S.RData -> false | _ -> true) s.S.sidx None
                    | _ -> displaced st "layer"))
              (Option.value ~default:[] (Hashtbl.find_opt r.ops !opi))
        | None -> ());
        incr opi
      in
      (* a cover whose request is in the sequence [scope], once the sequence is walked *)
      let close (scope : int) : life list =
        List.filter_map
          (fun (st : state) ->
            if st.scope <> scope || st.closed then None
            else begin
              st.closed <- true;
              incr covers;
              let who = Printf.sprintf "the cover of `%s`" st.stmt in
              let start = match st.start with Some t -> t | None -> assert false in
              (* the last readout when every qubit of the group is read here: the latest of ends with one
                 symbolic part *)
              let readout =
                match st.width with
                | Some w
                  when (not st.read_elsewhere) && w > 0
                       && List.sort_uniq compare (List.map fst st.read) = List.init w Fun.id ->
                    let ends = List.map (fun (_, e) -> (Linear_terms.split e, e)) st.read in
                    let (s0, _), _ = List.hd ends in
                    if List.for_all (fun ((s, _), _) -> s = s0) ends then
                      Some
                        (snd
                           (List.fold_left
                              (fun ((c0, _) as best) ((_, c), e) -> if c > c0 then (c, e) else best)
                              (min_int, start) ends))
                    else None
                | _ -> None
              in
              let until =
                match (readout, st.release) with
                | Some e, _ -> e
                | None, Some e -> e
                | None, None ->
                    fail "%s: %s is not released in the sequence that requests it: its lifetime is not read"
                      name who
              in
              let supp =
                match st.anywhere with Some why -> Any why | None -> Qubits (st.blocks @ chunks_of st.faced)
              in
              Some (life who supp start [ until ])
            end)
          (Array.to_list states)
      in
      (* the lives of a sequence, in its frame: its own covers and those of the statements in it.  Lives
         of one statement were compared inside it, or exclude each other. *)
      let rec sequence (p : S.prog) : life list =
        let scope = !scopes in
        incr scopes;
        let groups : life list list ref = ref [] in
        let rec flat (p : S.prog) (rest : S.prog list) =
          match p with S.Skip -> rest | S.Seq (a, b) -> flat a (flat b rest) | p -> p :: rest
        in
        let rec items = function
          | p :: q :: rest when split_decode p q <> None ->
              (match split_decode p q with Some o -> listed scope o | None -> ());
              items rest
          | p :: rest ->
              item p;
              items rest
          | [] -> ()
        and item (p : S.prog) =
          match p with
          | S.Skip | S.Seq _ -> () (* [flat] leaves neither *)
          | S.Op o -> listed scope o
          | S.ForRange (_, _, _, _, S.Op o) when Ancilla_prepare.allocation p <> None -> (
              (* one request in batches: the request of the whole range, at its first batch *)
              match Ancilla_prepare.allocation p with
              | Some (_, _, whole) -> listed scope { o with S.sites = [ whole ] }
              | None -> ())
          | S.ForRange (v, lo, hi, per, body) ->
              loops := (v, lo, hi) :: !loops;
              let lives = sequence body in
              loops := List.tl !loops;
              if lives <> [] then groups := trips v lo hi per lives :: !groups
          | S.Guard (_, body) | S.GuardNot (_, body) ->
              let lives = sequence body in
              if lives <> [] then groups := lives :: !groups
          | S.Case (_, arms) ->
              let lives = List.concat_map (fun (_, arm) -> sequence arm) arms in
              if lives <> [] then groups := lives :: !groups
          | S.Call (callee, args, at) -> (
              (match roles with
              | Some r -> (
                  match (Hashtbl.find_opt r.calls !calli, args) with
                  | Some id, _ :: cw :: dbase :: _ ->
                      let sites =
                        match Hashtbl.find_opt helpers callee with
                        | Some s -> s
                        | None -> fail "%s: the rows of %s are not read" name callee
                      in
                      if not (of_cover states.(id) cw) then displaced states.(id) "layer";
                      face states.(id) false dbase (Some sites)
                  | Some _, _ -> fail "%s: a call of %s without its block" name callee
                  | None, _ -> ())
              | None -> ());
              incr calli;
              if callee = name then self_called := true
              else
                match Hashtbl.find_opt summaries callee with
                | None -> fail "%s: it calls %s, whose schedule the check has not read" name callee
                | Some (_, []) -> ()
                | Some (fs, lives) ->
                    if List.length args < List.length fs then
                      fail "%s: the call of %s has %d arguments for %d formals" name callee (List.length args)
                        (List.length fs);
                    let env = List.mapi (fun k f -> (f, List.nth args k)) fs in
                    let s e = subst_idx env e in
                    groups :=
                      List.map
                        (fun (l : life) ->
                          life ~called:true
                            ?bound:(Option.map (fun (what, e) -> (what, Add (at, s e))) l.bound)
                            (if l.called then l.who else Printf.sprintf "%s in %s" l.who callee)
                            (subst_support env l.supp)
                            (Add (at, s l.from_))
                            (List.map (fun (e, _) -> Add (at, s e)) l.ends))
                        lives
                      :: !groups)
        in
        items (flat p []);
        let own = List.map (fun l -> [ l ]) (close scope) in
        let groups = own @ List.rev !groups in
        let rec pairs = function
          | [] -> ()
          | g :: rest ->
              List.iter (fun a -> List.iter (fun h -> List.iter (fun b -> compare_lives name a b) h) rest) g;
              pairs rest
        in
        pairs groups;
        List.concat groups
      (* the covers of a loop's body: two trips against each other, then the loop as the sequence around
         it sees it *)
      and trips (v : string) (lo : idx) (hi : idx) (per : idx) (lives : life list) : life list =
        let count = fold (Sub (hi, lo)) in
        let once = (match count with Lit k -> k <= 1 | _ -> false) || Sysc_ir.at_most_one lo hi in
        if once then
          List.map
            (fun (l : life) ->
              let s e = if reads v e then subst_idx [ (v, lo) ] e else e in
              life ~called:l.called
                ?bound:(Option.map (fun (what, e) -> (what, s e)) l.bound)
                l.who
                (subst_support [ (v, lo) ] l.supp)
                (s l.from_)
                (List.map (fun (e, _) -> s e) l.ends))
            lives
        else begin
          if S.declared_step v per then
            fail
              "%s: the trips of the loop over %s have a declared step, and %s is in it: the covers of two \
               trips are not compared"
              name v (List.hd lives).who;
          (* a lifetime that reads the index (a loop inside whose trips it counts): from its least start
             to its greatest end over the trips *)
          let lives =
            List.map
              (fun (l : life) ->
                if not (reads v l.from_ || List.exists (fun (e, _) -> reads v e) l.ends) then l
                else
                  let bounds e = try Gexpr.extremes ~v ~lo ~hi e with _ -> None in
                  match
                    (bounds l.from_, List.filter_map (fun (e, _) -> Option.map snd (bounds e)) l.ends)
                  with
                  | Some (least, _), (_ :: _ as greatest) ->
                      life ~called:l.called
                        ?bound:
                          (Option.bind l.bound (fun (what, e) ->
                               Option.map (fun (_, g) -> (what, g)) (bounds e)))
                        l.who l.supp least greatest
                  | _ ->
                      fail
                        "%s: in the loop over %s, the lifetime of %s reads the index and has no bound over \
                         the trips"
                        name v l.who)
              lives
          in
          (* a later trip starts a period or more after: [a] of one trip ends before [b] of the next starts *)
          List.iter
            (fun (a : life) ->
              List.iter
                (fun (b : life) ->
                  let next = keyed (Add (b.from_, per)) in
                  if not (ended a next) then begin
                    let across = function
                      | Qubits cs when List.exists (fun c -> reads v c.base) cs ->
                          Any (Printf.sprintf "their qubits read the index of the loop over %s" v)
                      | s -> s
                    in
                    match meet (across a.supp) (across b.supp) with
                    | Apart -> incr together
                    | m ->
                        fail
                          "%s: in the loop over %s, a trip every %s ns, %s is alive from %s ns to %s ns and \
                           %s of the next trip from %s ns%s: %s%s"
                          name v (time per) a.who (time a.from_)
                          (time (until a))
                          b.who
                          (time (fst next))
                          (if alive_at a next then "" else ", times the check does not order")
                          (facing m) (bounded [ a ])
                  end)
                lives)
            lives;
          (* the last trip's end, `end + (count - 1) * per`.  For a count that is not a number the product
             is 0 where the loop has no trip, which leaves an end the provers put after the loop's own.  A
             second bound without the subtraction: with `end <= m + per`, the last trip ends by
             `m + count * per` at every count that has a trip; m is `end - per` between numbers, 0 where the
             period is at least the end, the cover's start where it ends within a period of it. *)
          List.map
            (fun (l : life) ->
              let last = List.map (fun (e, _) -> Add (e, Mul (Sub (count, Lit 1), per))) l.ends in
              let whole =
                match (count, until l, fold per) with
                | Lit _, _, _ -> []
                | _, Lit e, Lit p -> [ Add (Lit (max 0 (e - p)), Mul (count, per)) ]
                | _, e, p when Polynomial_forms.geq p e -> [ Mul (count, per) ]
                | _ ->
                    if ended l (keyed (Add (l.from_, per))) then [ Add (l.from_, Mul (count, per)) ] else []
              in
              let trip e = Add (e, Mul (Sub (count, Lit 1), per)) in
              life ~called:l.called
                ?bound:(Option.map (fun (what, e) -> (what, trip e)) l.bound)
                l.who (over_trips v lo hi l.supp) l.from_
                (List.filteri (fun k _ -> k < 3) ((List.hd last :: whole) @ List.tl last)))
            lives
        end
      in
      let lives = sequence body in
      (match roles with
      | Some r ->
          if !opi <> Bytes.length r.kinds then
            fail "%s: the schedule lists %d operations and the unit has %d: the check cannot place its covers"
              name !opi (Bytes.length r.kinds);
          Array.iter
            (fun (st : state) ->
              if not st.closed then
                fail "%s: the request of the cover of `%s` is not in the schedule" name st.stmt)
            states;
          if Array.length states > 0 then incr units_with_covers
      | None -> ());
      if !self_called && lives <> [] then
        fail "%s: it calls itself and %s is alive in it: the covers of two of its levels are not compared"
          name (List.hd lives).who;
      Hashtbl.replace summaries name (formals, lives))
    scheduled
