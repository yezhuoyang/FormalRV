(* Carry-teleport pipelining, a general `.qec` pass
   (`--opt pipeline-carry` of prepare_qec; log with FORMALRV_PIPELINE_CARRY_LOG=1).

   It applies to every loop `for k in [0, n)`, in any gadget or the program body,
   whose trip calls one gadget B on every trip:
   - a single call `B(regular_k)`, or
   - R1.6's exclusive pair `[k = 0] B(special); [k >= 1] B(regular_k)` or
     `[k = n - 1] B(special); [k < n - 1] B(regular_k)`,
   where exactly one block is carried from each trip to the next: for exactly
   one pair of B's block formals (o, i), the argument trip k passes as o is the
   one trip k + 1 passes as i (and the special trip connects the same way).

   Such a loop runs its trips one after another only because each trip waits
   for the previous one's carry block.  The pass rewrites B into trips
   ([Spacelike_chain.trip]): each trip teleports its incoming block i into a
   fresh Bell half, runs B there, teleports it back, and passes B's frames on
   its outgoing block o to the next trip as record bits.  Consecutive trips then
   wait for each other only through those bits (one reaction time), so the system
   scheduler can overlap them.  The rewrite only reorders by two exact identities (see
   `Spacelike`) and refuses anything else; a loop it refuses is left unchanged.
   It is also left unchanged when a block argument is not linear in the trip
   index: the scheduler could not overlap such trips, and the rewritten trips are
   longer.
   Like B itself, the trips assume B's block arguments are distinct blocks.

   Result: `[k = 0] first(...); [k >= 1] later(...)` over the regular trips, the
   special box as its trip (first-trip special: `first`; last-trip special: peeled
   after the loop, `first` when n = 1 and `later` otherwise), then `last(...)`,
   which applies the final trip's exported frames.  Record layout (stride s = the
   loop's per-trip record stride): the first trip at base 0 with its exports at
   x; a later trip called at the previous trip's base (k - 1)s, reading the
   previous exports at x, writing its own records at [s, 2s) and its exports at
   s + x; `last` at (n - 1)s reads x. *)

open Gexpr
open Qec_ast
open Qec_shift
open Qec_totals

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt
let enabled () = !(Optional_passes.pipeline_carry.cell)

let log fmt =
  Printf.ksprintf
    (fun s -> if Sys.getenv_opt "FORMALRV_PIPELINE_CARRY_LOG" = Some "1" then prerr_endline s)
    fmt

let formal_name = function FIdx v -> v | FFam (_, _, v) -> v

(* The loop's per-trip coefficient of [k] in an argument. *)
let stride_of k e =
  match (fold (subst_idx [ (k, Lit 0) ] e), fold (subst_idx [ (k, Lit 1) ] e)) with
  | Lit a, Lit b when b >= a -> b - a
  | _ -> unsupported "a base that is not affine in the trip index: %s" (Gexpr.pp e)

let synthetic = [ data_base_formal; anc_base_formal; lanc_base_formal; syn_base_formal; rec_base_formal ]

(* Linear forms: variable coefficients in name order, and a constant. Truncated
   subtraction is read as subtraction, as for operand addresses. *)
let merge_terms a b =
  let tbl = Hashtbl.create 8 in
  List.iter
    (fun (v, k) -> Hashtbl.replace tbl v (k + Option.value ~default:0 (Hashtbl.find_opt tbl v)))
    (a @ b);
  Hashtbl.fold (fun v k acc -> if k = 0 then acc else (v, k) :: acc) tbl [] |> List.sort compare

let scale k (terms, c) = (merge_terms [] (List.map (fun (v, a) -> (v, a * k)) terms), c * k)

let linear (e : idx) : ((string * int) list * int) option =
  let rec go = function
    | Lit n -> Some ([], n)
    | Var v -> Some ([ (v, 1) ], 0)
    | Add (a, b) -> (
        match (go a, go b) with Some (t, c), Some (u, d) -> Some (merge_terms t u, c + d) | _ -> None)
    | Sub (a, b) -> (
        match (go a, go b) with
        | Some (t, c), Some (u, d) -> Some (merge_terms t (fst (scale (-1) (u, d))), c - d)
        | _ -> None)
    | Mul (a, b) -> (
        match (go a, go b) with Some ([], k), Some l | Some l, Some ([], k) -> Some (scale k l) | _ -> None)
    | _ -> None
  in
  go (fold e)

let same_linear a b = match (linear a, linear b) with Some x, Some y -> x = y | _ -> false

(* R1.6 brackets over the trip index: [E = 0] is `1 - (1 - (1 - E))`, [E >= 1]
   is `1 - (1 - E)`; E = k - lo selects the first trip, E = (hi - 1) - k the last. *)
type bracket = First | NotFirst | Last | NotLast | Other

let bracket k lo hi b =
  let e_first = Sub (Var k, lo) and e_last = Sub (Sub (hi, Lit 1), Var k) in
  let kind e only =
    if same_linear e e_first then if only then First else NotFirst
    else if same_linear e e_last then if only then Last else NotLast
    else Other
  in
  match fold b with
  | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, e))) -> kind e true
  | Sub (Lit 1, Sub (Lit 1, e)) -> kind e false
  | _ -> Other

let set_at args i v = List.mapi (fun j a -> if j = i then v else a) args

type shape = {
  k : string;
  lo : idx;
  hi : idx;
  box : string;
  regular : idx list; (* arguments of the regular trips, in k *)
  special : (bracket * idx list) option; (* First or Last, and its arguments *)
  binders : string * string;
}

(* The loop shapes the pass accepts. *)
let shape_of (p : prog) : shape option =
  match p with
  | ForRange (k, lo, hi, Call (b, args)) ->
      Some { k; lo; hi; box = b; regular = args; special = None; binders = ("rv_g_pipe", "rv_e_pipe") }
  | ForRange (k, lo, hi, Seq (ForRange (g, Lit 0, gh, Call (n1, a1)), ForRange (e, Lit 0, eh, Call (n2, a2))))
    when n1 = n2 && is_guard_binder g && is_guard_binder e -> (
      let mk regular sp kind binders =
        Some { k; lo; hi; box = n1; regular; special = Some (kind, sp); binders }
      in
      match (bracket k lo hi gh, bracket k lo hi eh) with
      | First, NotFirst -> mk a2 a1 First (g, e)
      | Last, NotLast -> mk a2 a1 Last (g, e)
      | NotFirst, First -> mk a1 a2 First (e, g)
      | NotLast, Last -> mk a1 a2 Last (e, g)
      | _ -> None)
  | _ -> None

(* What a loop's rewrite rests on: the box, its formals, the carried pair and the
   data family.  Independent of the loop's record layout. *)
type plan = {
  pbox : gadget;
  pnames : string list;
  poutgoing : string;
  pincoming : string;
  pdata_fam : string;
  pa : idx;
  pcin : idx;
}

let plan_of (gadgets : gadget list) (sh : shape) : plan =
  let box =
    match List.find_opt (fun (g : gadget) -> g.gname = sh.box) gadgets with
    | Some g -> { g with gbody = expand_negated_frames g.gbody }
    | None -> unsupported "no gadget %s" sh.box
  in
  if fold sh.lo <> Lit 0 then unsupported "the loop does not start at 0";
  let names = List.map formal_name box.gformals in
  if List.length sh.regular <> List.length names then unsupported "argument count";
  let pos nm =
    let rec go i = function
      | [] -> unsupported "the box has no formal %s" nm
      | x :: rest -> if x = nm then i else go (i + 1) rest
    in
    go 0 names
  in
  let k = sh.k and hi = sh.hi in
  let arg args nm = List.nth args (pos nm) in
  let next e = subst_idx [ (k, Add (Var k, Lit 1)) ] e in
  (* The carried block: among B's index formals other than the synthetic bases. *)
  let blocks =
    Qec_blocks.block_formals
      (List.filter_map (function FIdx v when not (List.mem v synthetic) -> Some v | _ -> None) box.gformals)
      box.gbody
  in
  let pairs =
    List.concat_map
      (fun o ->
        List.filter_map
          (fun i ->
            if o <> i && same_linear (arg sh.regular o) (next (arg sh.regular i)) then Some (o, i) else None)
          blocks)
      blocks
  in
  (* Trips overlap only when every block a trip uses can be placed, i.e. each
     block argument is linear in the trip index; otherwise the longer rewritten
     trips would still run one after another. *)
  List.iter
    (fun v ->
      if linear (arg sh.regular v) = None then
        unsupported "block argument %s is not linear in the trip index (its trips could not overlap)" v)
    blocks;
  let outgoing, incoming =
    match pairs with
    | [ p ] -> p
    | [] -> unsupported "no block carried from trip to trip"
    | _ -> unsupported "several blocks carried from trip to trip"
  in
  (match sh.special with
  | Some (First, sp) ->
      if not (same_linear (arg sp outgoing) (subst_idx [ (k, Lit 1) ] (arg sh.regular incoming))) then
        unsupported "the first trip does not hand its block to the second"
  | Some (Last, sp) ->
      if
        not
          (same_linear
             (subst_idx [ (k, Sub (hi, Lit 2)) ] (arg sh.regular outgoing))
             (subst_idx [ (k, Sub (hi, Lit 1)) ] (arg sp incoming)))
      then unsupported "the last regular trip does not hand its block to the special trip"
  | _ -> ());
  (* The data family: B's one family formal other than the logical ancillas. *)
  let data_fam =
    match
      List.filter_map
        (function FFam (_, _, v) when v <> "LogicalAncilla" -> Some v | _ -> None)
        box.gformals
    with
    | [ fam ] -> fam
    | _ -> unsupported "the box has no single data family"
  in
  let patch v = fold (Add (Var data_base_formal, Var v)) in
  {
    pbox = box;
    pnames = names;
    poutgoing = outgoing;
    pincoming = incoming;
    pdata_fam = data_fam;
    pa = patch incoming;
    pcin = patch outgoing;
  }

let gen (pl : plan) ?own_at ?import_at ?export_at imports =
  Spacelike_chain.trip ~box:pl.pbox.gbody ~data_fam:pl.pdata_fam ~a:pl.pa ~cin:pl.pcin ~imports ?own_at
    ?import_at ?export_at ()

(* The records one trip needs: its own (first or later, whichever is wider)
   and its exported bits after them.  A later trip's width does not depend on
   where its records start, provided they start after its imports. *)
let trip_records (pl : plan) =
  let first0 = gen pl [] in
  let e0 = List.fold_left (fun n (b, _) -> n + List.length b) 0 first0.exports in
  let later0 = gen pl ~own_at:(max 1 e0) first0.exports in
  let x = max first0.width later0.width in
  (first0, later0, x, x + e0)

(* The per-trip record stride a loop needs for its rewrite, when the pass applies
   to it: R1 lays the loop out with at least this stride (layout-time half of
   the pass; the loop's own stride may be smaller when its trips' records are
   few).  None when the loop is not a pipelinable shape. *)
let record_need (gadgets : gadget list) (p : prog) : int option =
  match shape_of p with
  | None ->
      (match p with
      | ForRange (k, _, _, _) -> log "PIPELINE layout %s: not a pipelinable loop shape" k
      | _ -> ());
      None
  | Some sh -> (
      try
        let _, _, _, need = trip_records (plan_of gadgets sh) in
        log "PIPELINE layout %s (box %s): a trip needs %d record bits" sh.k sh.box need;
        Some need
      with Unsupported why | Spacelike.Unsupported why | Spacelike_chain.Unsupported why ->
        log "PIPELINE layout %s (box %s): no reservation (%s)" sh.k sh.box why;
        None)

(* Rewrite one loop; the generated gadgets are named after the box (a reversed
   box `!rev!g` after `rev_g`) and numbered when a box is pipelined twice. *)
let transform (f : qec_file) (taken : (string, unit) Hashtbl.t) (sh : shape) : prog * gadget list =
  let pl = plan_of f.gadgets sh in
  let box = pl.pbox
  and names = pl.pnames
  and outgoing = pl.poutgoing
  and incoming = pl.pincoming
  and cin = pl.pcin in
  let pos nm =
    let rec go i = function
      | [] -> unsupported "the box has no formal %s" nm
      | x :: rest -> if x = nm then i else go (i + 1) rest
    in
    go 0 names
  in
  let k = sh.k and hi = sh.hi in
  let s = stride_of k (List.nth sh.regular (pos rec_base_formal)) in
  let gen = gen pl in
  let first0, later0, x, _ = trip_records pl in
  let first = gen ~export_at:x [] in
  let later = gen ~own_at:s ~import_at:x ~export_at:(s + x) first.exports in
  let e = List.fold_left (fun n (b, _) -> n + List.length b) 0 first.exports in
  if x + e > s then
    unsupported
      "a trip needs %d record bits; the loop's stride is %d (box %d, first trip %d, later trip %d, exports \
       %d)"
      (x + e) s (Spacelike_chain.extents box.gbody).Spacelike_chain.bits first0.width later0.width e;
  if List.map fst later.exports <> List.map fst first.exports then
    unsupported "the export layout differs between the first and later trips";
  (* The epilogue: the final trip's exported frames on its outgoing block. *)
  let last_body =
    Spacelike.seq_of
      (List.map
         (fun (offs, tg) ->
           let tg = List.map (fun (fct : lfactor) -> { fct with patch = cin }) tg in
           if offs = [] then Stmt (Frame tg)
           else
             Stmt
               (CondFrame
                  (List.map (fun o -> SelBits (CRec, { lo = Lit (x + o); hi = Lit (x + o + 1) }, 0)) offs, tg)))
         later.exports)
  in
  let stem =
    if String.length sh.box > 5 && String.sub sh.box 0 5 = "!rev!" then
      "rev_" ^ String.sub sh.box 5 (String.length sh.box - 5)
    else sh.box
  in
  let rec fresh i =
    let suffix = if i = 0 then "" else "_" ^ string_of_int (i + 1) in
    if Hashtbl.mem taken ("spacelikeTrip_" ^ stem ^ suffix) then fresh (i + 1) else suffix
  in
  let suffix = fresh 0 in
  let n_first = "spacelikeFirst_" ^ stem ^ suffix
  and n_later = "spacelikeTrip_" ^ stem ^ suffix
  and n_last = "spacelikeLast_" ^ stem ^ suffix in
  List.iter (fun n -> Hashtbl.replace taken n ()) [ n_first; n_later; n_last ];
  let mk name body =
    {
      gname = name;
      gformals = box.gformals;
      gbody = body;
      gtotals = totals_env f.gadgets body;
      grequires = box.grequires;
      gmagic_in = box.gmagic_in;
    }
  in
  let generated = [ mk n_first first.body; mk n_later later.body; mk n_last last_body ] in
  (* Every trip gets the full per-trip region of every base; record bases as above. *)
  let whole args =
    List.mapi
      (fun i a ->
        let nm = List.nth names i in
        if nm = anc_base_formal || nm = lanc_base_formal || nm = syn_base_formal then
          fold (Mul (Var k, Lit (stride_of k a)))
        else a)
      args
  in
  let rec_at args base = set_at (whole args) (pos rec_base_formal) base in
  (* The bases of trip v: per-trip regions first, then k := v. *)
  let at_k v args = List.map (fun a -> fold (subst_idx [ (k, v) ] a)) (whole args) in
  let first_trip = fold (Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, Var k))))
  and later_trips = fold (Sub (Lit 1, Sub (Lit 1, Var k))) in
  let g_bind, e_bind = sh.binders in
  let loop hi' first_args =
    ForRange
      ( k,
        sh.lo,
        hi',
        Seq
          ( ForRange (g_bind, Lit 0, first_trip, Call (n_first, rec_at first_args (fold (Mul (Var k, Lit s))))),
            ForRange
              ( e_bind,
                Lit 0,
                later_trips,
                Call (n_later, rec_at sh.regular (fold (Mul (Sub (Var k, Lit 1), Lit s)))) ) ) )
  in
  (* [n - 1 = 0] and [n - 1 >= 1] *)
  let n1 = fold (Sub (hi, Lit 1)) in
  let only_one = fold (Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, n1))))
  and several = fold (Sub (Lit 1, Sub (Lit 1, n1))) in
  let last_call args =
    Call (n_last, set_at args (pos rec_base_formal) (fold (Mul (Sub (hi, Lit 1), Lit s))))
  in
  let body =
    match sh.special with
    | None -> Seq (loop hi sh.regular, last_call (at_k n1 sh.regular))
    | Some (First, sp) ->
        (* The final trip is the special one when n = 1. *)
        Seq
          ( loop hi sp,
            Seq
              ( ForRange (g_bind, Lit 0, only_one, last_call (at_k (Lit 0) sp)),
                ForRange (e_bind, Lit 0, several, last_call (at_k n1 sh.regular)) ) )
    | Some (Last, sp) ->
        let sp_at = at_k n1 sp in
        let special_first = set_at sp_at (pos rec_base_formal) (Lit 0)
        and special_later = set_at sp_at (pos rec_base_formal) (fold (Mul (Sub (hi, Lit 2), Lit s))) in
        Seq
          ( loop n1 sh.regular,
            Seq
              ( Seq
                  ( ForRange (g_bind, Lit 0, only_one, Call (n_first, special_first)),
                    ForRange (e_bind, Lit 0, several, Call (n_later, special_later)) ),
                last_call sp_at ) )
    | Some _ -> unsupported "special trip"
  in
  log
    "PIPELINE box %s: carry %s -> %s, stride %d, export slot %d, %d exported bits, first %d, later %d record \
     bits; gadgets %s %s %s"
    sh.box outgoing incoming s x e first.width later.width n_first n_later n_last;
  (body, generated)

(* Every loop of every gadget and of the program body. *)
let apply (f : qec_file) : qec_file =
  if not (enabled ()) then f
  else
    (* Frames conditioned on a negated selector are XORs of positive ones; the
     rewrite reasons about positive conditions only. *)
    let f = expand_negated_frames_file f in
    let taken = Hashtbl.create 16 in
    List.iter (fun (g : gadget) -> Hashtbl.replace taken g.gname ()) f.gadgets;
    let added = ref [] in
    let rec walk where (p : prog) : prog =
      match p with
      | ForRange (v, lo, hi, b) -> (
          match shape_of p with
          | Some sh -> (
              try
                let body, gs = transform f taken sh in
                added := !added @ gs;
                log "PIPELINE %s:%s pipelined" where v;
                body
              with Unsupported why ->
                log "PIPELINE %s:%s kept (%s)" where v why;
                ForRange (v, lo, hi, walk where b))
          | None -> ForRange (v, lo, hi, walk where b))
      | Seq (a, b) -> Seq (walk where a, walk where b)
      | Guard (c, b) -> Guard (c, walk where b)
      | p -> p
    in
    (* Generated gadgets go right before the gadget whose loop calls them (callees
     are lowered first); the program body's after every gadget. *)
    let changed = ref [] in
    let gadgets =
      List.concat_map
        (fun (g : gadget) ->
          added := [];
          let body = walk g.gname g.gbody in
          if !added <> [] then changed := g.gname :: !changed;
          !added @ [ { g with gbody = body } ])
        f.gadgets
    in
    added := [];
    let program = walk "program" f.body in
    let gadgets = gadgets @ !added in
    (* A gadget whose loop was rewritten gets its totals from its new body. *)
    let gadgets =
      List.map
        (fun (g : gadget) ->
          if List.mem g.gname !changed then { g with gtotals = totals_env gadgets g.gbody } else g)
        gadgets
    in
    { f with gadgets; body = program }
