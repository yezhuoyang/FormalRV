(* P4, P5 and P6 keep each unit's operations (design 4.8; finding F20).

   C2 validates the gate content of the expanded program (VPC).  The three checks here carry
   that result to the listing: each compares a pass's output with its input, unit by unit,
   symbolically, so the comparison holds at every parameter point.

   K4  P4 only inserts system calls: the VSC without its requests, releases and routes is
       the VPC, statement for statement.
   K5  P5 only chooses addresses: the ASC is the VSC with every group qubit `g[e]` at
       `base(g) + e` and every invented record `g[e]` at `base(g) + e`, for one base per
       group; a `.qec` record stays at its place in the unit's `.qec` frame; a call passes
       the same arguments, with the group bases substituted.
   K6  P6 only chooses times: in every scope the listing holds the ASC's operations and calls
       (as a multiset: a segment is emitted in program order, but the check does not rely on
       it) and its loops, guards and dispatches in order, with equal bounds, conditions and
       selectors.  Three shapes P6 introduces are recognized: a request of `count` qubits at
       `base` split into batches of at most L (trip v requests `min(L, count - v*L)` qubits at
       `base + v*L`, for `[count >= 1] + (count - 1)/L` trips), an operation of symbolic width
       under a 0/1-trip loop, and two exclusive 0/1-trip loops merged into a dispatch.

   Not checked here: that distinct groups get disjoint addresses (C5), and that the times
   respect the dependences (C6). *)

open Gexpr
open Sysc_ir
module S = Sys_ast

exception Changed of string
let changed fmt = Printf.ksprintf (fun s -> raise (Changed s)) fmt

(* SYSC_C6_STATS=1: canonical keys counted and timed (K6 keys every operation by them) *)
let ck_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"
let ck_n = ref 0 and ck_t = ref 0.0 and ck_len = ref 0 and ck_max = ref 0 and ck_last = ref 0.0
(* The checkers' canonical keys, memoised by the folded expression's structure: a lookup's
   dispatch keys the same operands in every arm, and a key costs a normal form (`Sysc_lin.poly`).
   Two structurally equal expressions are equal values, so they may share a key (an expression
   too large for a normal form is otherwise keyed by its physical identity). *)
let ck_memo : (idx, string) Hashtbl.t = Hashtbl.create 4096
let ck (e : idx) : string =
  let t0 = if ck_stats then Unix.gettimeofday () else 0.0 in
  let f = fold e in
  let r = match Hashtbl.find_opt ck_memo f with
    | Some k -> k
    | None ->
        let k = Sysc_lin.canon_key f in
        if Hashtbl.length ck_memo > 200_000 then Hashtbl.reset ck_memo;
        Hashtbl.replace ck_memo f k; k in
  if ck_stats then begin
    let now = Unix.gettimeofday () in
    incr ck_n; ck_t := !ck_t +. (now -. t0);
    ck_len := !ck_len + String.length r; ck_max := max !ck_max (String.length r);
    if now -. !ck_last > 60.0 then begin
      ck_last := now;
      Printf.eprintf "[ck stats] %d keys (%.1f s), memo %d entries, %d chars, longest %d\n%!"
        !ck_n !ck_t (Hashtbl.length ck_memo) !ck_len !ck_max
    end
  end;
  r
(* `Sysc_lin.exact` of a folded expression, memoised by structure like `ck` (C6 reads the cells
   of every operation of a lookup's dispatch arms, the same operands arm after arm) *)
let exact_memo : (idx, (string * int) list * int) Hashtbl.t = Hashtbl.create 4096
let exact_of (e : idx) : (string * int) list * int =
  let f = fold e in
  match Hashtbl.find_opt exact_memo f with
  | Some r -> r
  | None ->
      let r = Sysc_lin.exact f in
      if Hashtbl.length exact_memo > 200_000 then Hashtbl.reset exact_memo;
      Hashtbl.replace exact_memo f r; r
(* where K6 and C6 are (a tool's heartbeat thread prints it) *)
let k6_where = ref "start"
(* SYSC_C6_STATS=1 also times K6 (below): `same` by how it decides *)
let k6_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"
let k6_st = Array.make 8 0.0 and k6_cnt = Array.make 8 0
let k6_last = ref 0.0
let k6_note k t0 =
  let now = Unix.gettimeofday () in
  k6_st.(k) <- k6_st.(k) +. (now -. t0); k6_cnt.(k) <- k6_cnt.(k) + 1;
  if now -. !k6_last > 60.0 then begin
    k6_last := now;
    Printf.eprintf "[k6 stats] same: physical %d, keys %d (%.1f s), prover %d (%.1f s); k6_scope %d (%.1f s); requests %d (%.1f s); c6_order %d (%.1f s); canonical keys %d (%.1f s, %d chars, longest %d)\n%!"
      k6_cnt.(0) k6_cnt.(1) k6_st.(1) k6_cnt.(2) k6_st.(2) k6_cnt.(3) k6_st.(3) k6_cnt.(4) k6_st.(4) k6_cnt.(5) k6_st.(5) !ck_n !ck_t !ck_len !ck_max
  end
let same (a : idx) (b : idx) : bool =
  if not k6_stats then a == b || ck a = ck b || Sysc_prove.equal a b
  else if a == b then (k6_note 0 (Unix.gettimeofday ()); true)
  else begin
    let t0 = Unix.gettimeofday () in
    let r = ck a = ck b in
    k6_note 1 t0;
    r || (let t1 = Unix.gettimeofday () in let r = Sysc_prove.equal a b in k6_note 2 t1; r)
  end

(* ---- K4 ---- *)

let syscall = function Op (Req _ | Rel _ | Route _) -> true | _ -> false

let rec k4 (where : string) (vpc : prog) (vsc : prog) : unit =
  let a = items vpc and b = List.filter (fun it -> not (syscall it)) (items vsc) in
  if List.length a <> List.length b then
    changed "%s: P4 changed the number of statements of a block (%d, was %d)" where (List.length b) (List.length a);
  List.iter2 (fun x y ->
    if x == y then () else
    match x, y with
    | For (v, lo, hi, p), For (v', lo', hi', q) when v = v' && same lo lo' && same hi hi' -> k4 where p q
    | Guard (bs, p), Guard (bs', q) when bs == bs' || bs = bs' -> k4 where p q
    | Cases (s, alts), Cases (s', alts') when same s s' && List.map fst alts = List.map fst alts' ->
        List.iter2 (fun (_, p) (_, q) -> k4 where p q) alts alts'
    | Seq _, Seq _ -> k4 where x y
    | _ -> changed "%s: P4 changed a statement: `%s` became `%s`" where
             (String.concat " " (prog_lines "" x)) (String.concat " " (prog_lines "" y))) a b

(* ---- K5 ---- *)

(* One base per group: the first pair (address, element) seen; every later pair must
   differ from it by the same amount on both sides. *)
type bases = (string, idx * idx) Hashtbl.t

let at_base (t : bases) (where : string) (g : string) (addr : idx) (elem : idx) : unit =
  match Hashtbl.find_opt t g with
  | None -> Hashtbl.replace t g (addr, elem)
  | Some (a0, e0) ->
      if not (same (Add (addr, e0)) (Add (a0, elem))) then
        changed "%s: group `%s` is not laid out at one base: element %s at %s, element %s at %s" where g
          (pp (fold e0)) (pp (fold a0)) (pp (fold elem)) (pp (fold addr))

let k5 (vsc : unit_) (asc : unit_) : unit =
  let where = vsc.uname in
  let groups : bases = Hashtbl.create 64 and records : bases = Hashtbl.create 64 in
  let kinds : (string, ckind) Hashtbl.t = Hashtbl.create 16 in
  let widths : (string, idx) Hashtbl.t = Hashtbl.create 64 in
  let frame k = let f = match k with Syn -> Sysc_expand.qec_syn_frame | Rec -> Sysc_expand.qec_rec_frame in
    if List.mem f vsc.uformals then Var f else Lit 0 in
  let qubit (x : qubit) (y : qubit) = match x, y with
    | QD e, QD e' | QP e, QP e' | QA e, QA e' -> if not (same e e') then changed "%s: P5 moved a qubit: %s became %s" where (qubit_pretty x) (qubit_pretty y)
    | QG (g, e), QA a -> at_base groups where g a e
    | _ -> changed "%s: P5 changed a qubit's register: %s became %s" where (qubit_pretty x) (qubit_pretty y) in
  let band (x : band) (y : band) = match x, y with
    | BQ (k, lo, len), BA (k', a, len') when k = k' ->
        if not (same len len' && same a (Add (frame k, lo))) then
          changed "%s: P5 moved a .qec record: %s became %s" where (band_pretty x) (band_pretty y)
    | BI (g, lo, len), BA (k', a, len') ->
        if Hashtbl.find_opt kinds g <> Some k' || not (same len len') then
          changed "%s: P5 changed an invented record: %s became %s" where (band_pretty x) (band_pretty y);
        at_base records where g a lo
    | BS (r, i), BS (r', i') when r = r' && same i i' -> ()
    | BA _, BA _ when x = y -> ()
    | _ -> changed "%s: P5 changed a record: %s became %s" where (band_pretty x) (band_pretty y) in
  let list2 what f xs ys =
    if List.length xs <> List.length ys then changed "%s: P5 changed the number of %s of an operation" where what;
    List.iter2 f xs ys in
  let op (x : op) (y : op) = match x, y with
    | G1 (g, q), G1 (g', q') when g = g' -> qubit q q'
    | G2 (g, a, b), G2 (g', a', b') when g = g' -> qubit a a'; qubit b b'
    | Meas (k, q, r), Meas (k', q', r') when k = k' -> qubit q q'; band r r'
    | Decode (n, bs), Decode (n', bs') when same n n' -> list2 "bands" band bs bs'
    | Frame (bs, ss), Frame (bs', ss') ->
        list2 "bands" band bs bs';
        list2 "sites" (fun (q, a) (q', a') -> if a <> a' then changed "%s: P5 changed a frame axis" where; qubit q q') ss ss'
    | Parity (v, n, m, bs, d, bits), Parity (v', n', m', bs', d', bits') when v = v' && same n n' && same m m' && same bits bits' ->
        list2 "bands" band bs bs'; band d d'
    | Magic (k, out, work), Magic (k', out', work') when k = k' ->
        list2 "output qubits" qubit out out'; list2 "workspace qubits" qubit work work'
    | Rotate (ng, e, m, r, b, ss), Rotate (ng', e', m', r', b', ss') when ng = ng' && same e e' && same m m' && same r r' && same b b' ->
        list2 "sites" (fun (q, a) (q', a') -> if a <> a' then changed "%s: P5 changed a rotation axis" where; qubit q q') ss ss'
    | Route qs, Route qs' -> list2 "route qubits" qubit qs qs'
    | (Req g, ReqA (base, w, _) | Rel g, RelA (base, w, _)) ->
        at_base groups where g base (Lit 0);
        (match Hashtbl.find_opt widths g with
         | Some w0 when same w w0 -> ()
         | _ -> changed "%s: group `%s` is requested or released with width %s, not its defined width" where g (pp (fold w)))
    | _ -> changed "%s: P5 changed an operation: `%s` became `%s`" where (op_pretty x) (op_pretty y) in
  (* a call argument `rv_base_g + rest` names the group's base *)
  let argument (x : idx) (y : idx) =
    match List.filter Sysc_expand.is_base_var (expr_vars x) with
    | [] -> if not (same x y) then changed "%s: P5 changed a call argument: %s became %s" where (pp (fold x)) (pp (fold y))
    | [ bv ] ->
        let rest = fold (subst_idx [ (bv, Lit 0) ] x) in
        if not (same x (Add (Var bv, rest))) then
          changed "%s: a call argument is not a group base plus an offset: %s" where (pp (fold x));
        let g = Sysc_expand.group_of_base_var bv in
        at_base (if Hashtbl.mem kinds g then records else groups) where g y rest
    | _ -> changed "%s: a call argument names two group bases: %s" where (pp (fold x)) in
  let rec go (p : prog) (q : prog) =
    let a = List.filter (function
      | Def (g, w, _) -> Hashtbl.replace widths g w; false
      | IDef (g, _, k) -> Hashtbl.replace kinds g k; false
      | Skip -> false | _ -> true) (items p)
    and b = items q in
    if List.length a <> List.length b then
      changed "%s: P5 changed the number of statements of a block (%d, was %d)" where (List.length b) (List.length a);
    List.iter2 (fun x y -> match x, y with
      | Op o, Op o' -> op o o'
      | For (v, lo, hi, p), For (v', lo', hi', q) when v = v' && same lo lo' && same hi hi' -> go p q
      | Guard (bs, p), Guard (bs', q) -> list2 "guard bands" band bs bs'; go p q
      | Cases (s, alts), Cases (s', alts') when List.map fst alts = List.map fst alts' ->
          argument s s';
          List.iter2 (fun (_, p) (_, q) -> go p q) alts alts'
      | Call (n, args), Call (n', args') when n = n' ->
          let k = List.length args in
          if List.length args' < k then changed "%s: P5 dropped arguments of a call of `%s`" where n;
          List.iteri (fun i x -> argument x (List.nth args' i)) args
      | _ -> changed "%s: P5 changed a statement: `%s` became `%s`" where
               (String.concat " " (prog_lines "" x)) (String.concat " " (prog_lines "" y))) a b in
  go vsc.ubody asc.ubody

(* ---- K6 ---- *)

let qkey = function
  | QD e -> "data:" ^ ck e
  | QA e | QP e -> "ancilla:" ^ ck e
  | QG (g, _) -> changed "an unallocated qubit of `%s` reached scheduling" g

let bkey = function
  | BA (Syn, b, n) -> "syndrome[" ^ ck b ^ "+" ^ ck n ^ "]"
  | BA (Rec, b, n) -> "c[" ^ ck b ^ "+" ^ ck n ^ "]"
  | BS (r, i) -> "source " ^ Qppm_ast.creg_pretty r ^ "[" ^ ck i ^ "+1]"
  | b -> changed "an unallocated record %s reached scheduling" (band_pretty b)

let axis = S.paxis_pretty
let basis = S.basis_pretty

let request_key (base : idx) (n : idx) : string =
  let s = S.site_block S.RAnc base n in
  "request:ancilla:" ^ ck s.S.sidx ^ ":" ^ (match s.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n

(* The operation as a key; None for a request (P6 may split it into batches). *)
let asc_key (o : op) : string option =
  match o with
  | ReqA _ -> None
  | G1 (g, q) -> Some ("g1:" ^ g ^ ":" ^ qkey q)
  | G2 (g, a, b) -> Some ("g2:" ^ g ^ ":" ^ qkey a ^ "," ^ qkey b)
  | Meas (b, q, r) -> Some ("m:" ^ basis b ^ ":" ^ qkey q ^ "->" ^ bkey r)
  | Route qs -> Some ("route:" ^ String.concat "," (List.map qkey qs))
  | RelA (b, n, _) ->
      (* through the listing's own block operand (its endpoints encode an empty block) *)
      let s = S.site_block S.RAnc b n in
      Some ("release:ancilla:" ^ ck s.S.sidx ^ ":" ^ (match s.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n)
  | Decode (r, bs) -> Some ("decode:" ^ ck r ^ ":" ^ String.concat "," (List.map bkey bs))
  | Frame (bs, ss) ->
      Some ("frame:" ^ String.concat "," (List.map bkey bs) ^ ":"
            ^ String.concat "," (List.map (fun (q, a) -> axis a ^ " " ^ qkey q) ss))
  | Parity (v, n, m, bs, d, bits) ->
      let r e = subst_idx [ (v, Var "#") ] e in
      let b = function BA (k, lo, len) -> BA (k, r lo, r len) | BS (c, i) -> BS (c, r i) | x -> x in
      Some ("parity:" ^ ck n ^ ":" ^ ck (r m) ^ ":" ^ String.concat "," (List.map (fun x -> bkey (b x)) bs)
            ^ "->" ^ bkey d ^ ":" ^ ck bits)
  | Magic (k, out, work) ->
      Some (Printf.sprintf "magic:%d:%s:%d:%d" k (match out with q :: _ -> qkey q | [] -> "") (List.length out) (List.length work))
  | Rotate _ | Req _ | Rel _ -> changed "an operation with no listing form reached scheduling: %s" (op_pretty o)

let site_key (s : S.site) : string =
  (match s.S.sreg with
   | S.RData -> "data:" | S.RAnc | S.RAncPatch | S.RSurg -> "ancilla:"
   | S.RPatch | S.RSyn -> changed "a listing operand in a register that holds no qubit") ^ ck s.S.sidx

let band_key (b : S.rec_band) : string =
  (match b.S.rreg with
   | S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
   | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r) ^ "[" ^ ck b.S.rbase ^ "+" ^ ck b.S.rlen ^ "]"

(* The qubits a listing operand list names, as (first, count) when it is one block. *)
let sites_count (ss : S.site list) : int =
  List.fold_left (fun acc (s : S.site) -> match s.S.shi with
    | None -> acc + 1
    | Some h -> (match Sysc_listing.lit_diff h s.S.sidx with
        | Some d -> acc + d + 1
        | None -> changed "a listing operand range of symbolic width")) 0 ss

let listing_key (o : S.op) : string option =
  match o.S.kind, o.S.sites with
  | S.RequestAncilla _, _ -> None
  | S.Gate1q g, [ q ] -> Some ("g1:" ^ g ^ ":" ^ site_key q)
  | S.Gate2q g, [ a; b ] -> Some ("g2:" ^ g ^ ":" ^ site_key a ^ "," ^ site_key b)
  | S.Measure b, [ q ] ->
      (match o.S.writes with
       | [ w ] -> Some ("m:" ^ basis b ^ ":" ^ site_key q ^ "->" ^ band_key w)
       | _ -> changed "a listing measurement writes %d bands" (List.length o.S.writes))
  | S.Route, qs -> Some ("route:" ^ String.concat "," (List.map site_key qs))
  | S.ReleaseAncilla n, [ s ] ->
      Some ("release:ancilla:" ^ ck s.S.sidx ^ ":" ^ (match s.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n)
  | (S.DecodeSyndrome r | S.DecodeSyndromeInput (r, _)), [] ->
      Some ("decode:" ^ ck r ^ ":" ^ String.concat "," (List.map band_key o.S.reads))
  | S.PauliFrameUpdate, ss ->
      Some ("frame:" ^ String.concat "," (List.map band_key o.S.reads) ^ ":"
            ^ String.concat "," (List.map (fun (s : S.site) ->
                (match s.S.spauli with Some a -> axis a | None -> changed "a listing frame operand without its axis")
                ^ " " ^ site_key s) ss))
  | S.ParityRecord (v, n, m, bd, bits), [] ->
      let r e = subst_idx [ (v, Var "#") ] e in
      (match o.S.writes with
       | [ d ] ->
           Some ("parity:" ^ ck n ^ ":" ^ ck (r m) ^ ":"
                 ^ String.concat "," (List.map (fun (b : S.rec_band) ->
                     band_key { b with S.rbase = r b.S.rbase; rlen = r b.S.rlen }) bd)
                 ^ "->" ^ band_key d ^ ":" ^ ck bits)
       | _ -> changed "a listing record parity writes %d bands" (List.length o.S.writes))
  | S.RequestMagic k, (q :: _ as out) ->
      Some (Printf.sprintf "magic:%d:%s:%d:%d" k (site_key q) (sites_count out) (sites_count o.S.work))
  | k, _ -> changed "a listing operation with an unexpected shape: %s" (S.opkind_pretty k)

(* The statements of a listing sequence, in order (a unit can hold hundreds of thousands). *)
let s_items (p : S.prog) : S.prog list =
  let rec go acc = function
    | S.Skip -> acc
    | S.Seq (a, b) -> go (go acc b) a
    | x -> x :: acc in
  go [] p

(* A batched request: binder, trips, the count and the first qubit of trip v. *)
let batch (p : S.prog) : (string * idx * idx * idx) option = match p with
  | S.ForRange (v, lo, trips, _, S.Op { S.kind = S.RequestAncilla amount; S.sites = [ site ]; _ })
    when fold lo = Lit 0 -> Some (v, trips, amount, site.S.sidx)
  | _ -> None

(* Is the batch loop the request of `count` qubits at `base`? *)
let batch_of (base : idx) (count : idx) ((v, trips, amount, first) : string * idx * idx * idx) : bool =
  let at k e = fold (subst_idx [ (v, Lit k) ] e) in
  match Sysc_listing.lit_diff (at 1 first) (at 0 first) with
  | Some l when l >= 1 ->
      let step = Mul (Var v, Lit l) in
      same first (Add (base, step))
      && same amount (Sub (Lit l, Sub (Lit l, Sub (count, step))))
      && same trips (Add (Sub (Lit 1, Sub (Lit 1, count)), Div (Sub (count, Lit 1), Lit l)))
  | _ -> false

let presence (e : idx) : idx option = match fold e with Sub (Lit 1, Sub (Lit 1, x)) -> Some x | _ -> None

let call_key (n : string) (args : idx list) : string = "call:" ^ n ^ ":" ^ String.concat "," (List.map ck args)

(* ---- C6, dependences within a scope (first part) ----

   P6 places the operations of a segment by a list scheduler; rule 1 of C6 asks that two
   operations that touch a common qubit, or a common record with one of them writing, keep
   program order in time: the later starts no earlier than the earlier ends.  Read from the
   allocated program (program order) and the listing (times), scope by scope; the i-th
   occurrence of an operation in one is the i-th occurrence in the other (K6 matched them).

   Addresses are compared through their exact linear forms: two qubits are the same when the
   forms are equal, two record bands overlap when their forms differ by a constant smaller
   than the lengths.  Accesses whose forms differ in their variable part are not compared
   (P6 separates them by facts this check does not repeat), nor are operations against loops
   and calls of the same scope (barriers, or packed by their footprints); both are counted.
   Times are compared where their difference is a literal (the same segment base). *)

type c6_report = { mutable ordered : int; mutable not_compared : int; mutable c6_open : string list }

let c6_durations : (S.op -> int) option ref = ref None

(* An operation's duration on the machine, as P6 charges it (the resource VM's model). *)
let durations_of (m : Sysc_machine.t) (o : S.op) : int =
  match o.S.kind with
  | S.Gate1q _ -> m.Sysc_machine.gate1q_ns | S.Gate2q _ -> m.Sysc_machine.gate2q_ns
  | S.Measure _ -> m.Sysc_machine.measure_ns | S.Route -> m.Sysc_machine.route_ns
  | S.RequestAncilla _ -> m.Sysc_machine.reset_ns | S.ReleaseAncilla _ -> 0
  | S.PauliFrameUpdate | S.ParityRecord _ -> m.Sysc_machine.frame_ns
  | S.RequestMagic _ -> m.Sysc_machine.magic_ns
  | S.DecodeSyndrome _ -> m.Sysc_machine.decoder_ns
  | S.DecodeSyndromeInput (_, i) -> m.Sysc_machine.decoder_ns + (match fold i with Lit n -> n | _ -> 0)
  | _ -> 0

(* The listing's gadgets, for the footprint of a call (set by the listing checks). *)
let c6_gadgets : S.gadget list ref = ref []
let c6_footprints : (string, (string * string * int * int) list option) Hashtbl.t = Hashtbl.create 32

(* A callee whose body (as printed) names every qubit and record as `formal + literal`, where a
   loop of literal bounds may add a multiple of its index and a call may pass `formal + literal`
   arguments to a callee of the same kind: per (space, formal), the hull of the offsets it
   touches.  None otherwise. *)
let rec footprint_of (g : S.gadget) : (string * string * int * int) list option =
  match Hashtbl.find_opt c6_footprints g.S.gname with
  | Some r -> r
  | None ->
      Hashtbl.replace c6_footprints g.S.gname None;   (* a recursive callee stays None *)
      let t0 = Unix.gettimeofday () in
      let body = S.gadget_body_for_export ~gadgets:!c6_gadgets g in
      if k6_stats then Printf.eprintf "[c6 footprint] %s: body for export %.1f s\n%!" g.S.gname (Unix.gettimeofday () -. t0);
      let hulls : (string * string, int * int) Hashtbl.t = Hashtbl.create 8 in
      let ok = ref true in
      (* the loops around: index -> (lo, hi) literal *)
      let ranges : (string * (int * int)) list ref = ref [] in
      let note sp e len =
        match exact_of e, len with
        | (terms, c), Some n ->
            (match List.partition (fun (v, _) -> List.mem_assoc v !ranges) terms with
             | loops, [ (f, 1) ] when List.mem f g.S.gformals ->
                 (* the offset's least and greatest value over the loops' ranges *)
                 let lo = List.fold_left (fun a (v, k) -> let (l, h) = List.assoc v !ranges in a + (if k >= 0 then k * l else k * (h - 1))) c loops
                 and hi = List.fold_left (fun a (v, k) -> let (l, h) = List.assoc v !ranges in a + (if k >= 0 then k * (h - 1) else k * l)) c loops in
                 if lo < 0 then ok := false else begin
                   let lo0, hi0 = Option.value ~default:(max_int, min_int) (Hashtbl.find_opt hulls (sp, f)) in
                   Hashtbl.replace hulls (sp, f) (min lo0 lo, max hi0 (hi + n))
                 end
             | _ -> ok := false)
        | _ -> ok := false in
      let rec walk (p : S.prog) = match p with
        | S.Skip -> ()
        | S.Seq (a, b) -> walk a; walk b
        | S.ForRange (v, lo, hi, _, b) ->
            (match fold lo, fold hi with
             | Lit l, Lit h when h > l ->
                 let saved = !ranges in
                 ranges := (v, (l, h)) :: saved; walk b; ranges := saved
             | Lit l, Lit h when h <= l -> ()
             | _ -> ok := false)
        | S.Guard (_, b) -> walk b
        | S.Case (_, arms) -> List.iter (fun (_, b) -> walk b) arms
        | S.Call (n, args, _) ->
            (match List.find_opt (fun (c : S.gadget) -> c.S.gname = n) !c6_gadgets with
             | Some c when List.length c.S.gformals = List.length args ->
                 (match footprint_of c with
                  | Some fps ->
                      let bind = List.combine c.S.gformals args in
                      List.iter (fun (sp, f, lo, hi) ->
                        note sp (Add (List.assoc f bind, Lit lo)) (Some (hi - lo))) fps
                  | None -> ok := false)
             | _ -> ok := false)
        | S.Op o ->
            List.iter (fun (st : S.site) ->
              let n = match st.S.shi with
                | Some h -> Option.map (fun d -> d + 1) (Sysc_listing.lit_diff h st.S.sidx)
                | None -> Some 1 in
              note (match st.S.sreg with S.RData -> "data" | _ -> "ancilla") st.S.sidx n) (o.S.sites @ o.S.work);
            List.iter (fun (b : S.rec_band) ->
              let sp = match b.S.rreg with S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
                                       | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r in
              note sp b.S.rbase (match fold b.S.rlen with Lit n -> Some n | _ -> None)) (o.S.writes @ o.S.reads) in
      let t1 = Unix.gettimeofday () in
      walk body;
      if k6_stats then Printf.eprintf "[c6 footprint] %s: walk %.1f s, %s\n%!" g.S.gname (Unix.gettimeofday () -. t1)
          (if !ok then "a footprint" else "none");
      let r = if !ok then Some (Hashtbl.fold (fun (sp, f) (lo, hi) acc -> (sp, f, lo, hi) :: acc) hulls []) else None in
      Hashtbl.replace c6_footprints g.S.gname r; r

(* SYSC_C6_STATS=1: where c6_order's time goes (accumulated over a run, printed every minute
   and at each unit's end): literal differences, prover comparisons (proved / not), cell updates *)
let c6_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"
let c6_st = Array.make 6 0.0 and c6_cnt = Array.make 6 0
let c6_last_print = ref 0.0
let c6_note k t0 =
  if c6_stats then begin
    let now = Unix.gettimeofday () in
    c6_st.(k) <- c6_st.(k) +. (now -. t0); c6_cnt.(k) <- c6_cnt.(k) + 1;
    if now -. !c6_last_print > 60.0 then begin
      c6_last_print := now;
      Printf.eprintf "[c6 stats] lit_diff %d (%.1f s); prover proved %d (%.1f s); prover not %d (%.1f s); record cells %d (%.1f s); add_end %d (%.1f s); check cells %d (%.1f s)\n%!"
        c6_cnt.(0) c6_st.(0) c6_cnt.(1) c6_st.(1) c6_cnt.(2) c6_st.(2) c6_cnt.(3) c6_st.(3) c6_cnt.(4) c6_st.(4) c6_cnt.(5) c6_st.(5)
    end
  end
let c6_order (rep : c6_report) (where : string) (asc : prog) (listing : S.prog) : unit =
  match !c6_durations with
  | None -> ()
  | Some dur ->
      let rec scope (asc : prog) (listing : S.prog) =
        (* the listing's operations by key, in occurrence order *)
        let by_key : (string, S.op Queue.t) Hashtbl.t = Hashtbl.create 64 in
        let lcontrols = ref [] in
        List.iter (fun it -> match it with
          | S.Op ({ S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } as o) ->
              let k = "request:ancilla:" ^ ck site.S.sidx ^ ":"
                      ^ (match site.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n in
              let q = match Hashtbl.find_opt by_key k with
                | Some q -> q | None -> let q = Queue.create () in Hashtbl.replace by_key k q; q in
              Queue.add o q
          | S.Op o -> (match (try listing_key o with Changed _ -> None) with
              | Some k ->
                  let q = match Hashtbl.find_opt by_key k with
                    | Some q -> q | None -> let q = Queue.create () in Hashtbl.replace by_key k q; q in
                  Queue.add o q
              | None -> ())
          | (S.ForRange _ | S.Guard _ | S.Case _) as c -> lcontrols := c :: !lcontrols
          | _ -> ()) (s_items listing);
        (* per cell (signature, offset): the latest ends of earlier writes and of earlier reads,
           kept as the ends no other end provably follows *)
        let cells : (string * int, idx list * idx list) Hashtbl.t = Hashtbl.create 256 in
        let add_end (l : idx list) (e : idx) : idx list =
          if List.exists (fun x -> match Sysc_listing.lit_diff x e with Some d -> d >= 0 | None -> false) l then l
          else e :: List.filter (fun x -> match Sysc_listing.lit_diff e x with Some d -> d < 0 | None -> true) l in
        let access (o : S.op) : (string * int * int * bool) list =
          let form e = exact_of e in
          let key sp (t, c) = sp ^ ":" ^ String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t), c in
          let site (s : S.site) =
            let sp = match s.S.sreg with S.RData -> "data" | _ -> "ancilla" in
            let k, c = key sp (form s.S.sidx) in
            let n = match s.S.shi with
              | Some h -> (match Sysc_listing.lit_diff h s.S.sidx with Some d -> d + 1 | None -> 1)
              | None -> 1 in
            (k, c, c + n, true) in
          let band write (b : S.rec_band) =
            let sp = match b.S.rreg with S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
                                     | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r in
            let k, c = key sp (form b.S.rbase) in
            match fold b.S.rlen with
            | Lit n -> Some (k, c, c + n, write)
            | _ -> None in
          (* a record parity reads its family's bands, member by member (its `reads` is a hull,
             kept for bounds only) *)
          let reads = match o.S.kind with
            | S.ParityRecord (v, n, _, bd, _) ->
                (match fold n with
                 | Lit k when k <= 64 ->
                     List.concat_map (fun i -> List.map (fun (b : S.rec_band) ->
                       let at e = fold (subst_idx [ (v, Lit i) ] e) in
                       { b with S.rbase = at b.S.rbase; rlen = at b.S.rlen }) bd) (List.init k Fun.id)
                 | _ -> rep.not_compared <- rep.not_compared + 1; [])
            | _ -> o.S.reads in
          List.map site (o.S.sites @ o.S.work)
          @ List.filter_map (band true) o.S.writes
          @ List.filter_map (band (match o.S.kind with S.DecodeSyndrome _ | S.DecodeSyndromeInput _ -> true | _ -> false)) reads in
        (* a time no earlier than another: by their literal difference, else by the prover *)
        let after (start : idx) (e : idx) : bool option =
          let t0 = if c6_stats then Unix.gettimeofday () else 0.0 in
          match Sysc_listing.lit_diff start e with
          | Some d -> c6_note 0 t0; Some (d >= 0)
          | None ->
              let t1 = if c6_stats then Unix.gettimeofday () else 0.0 in
              if Sysc_prove.geq start e then (c6_note 1 t1; Some true) else (c6_note 2 t1; None) in
        let skip (why : unit -> string) =
          rep.not_compared <- rep.not_compared + 1;
          if Sys.getenv_opt "SYSC_C6_TRACE" = Some "1" then Printf.eprintf "[c6] %s: not compared: %s\n%!" where (why ()) in
        (* the ends of a call's footprint are approximate (the callee may be done with a cell
           earlier than the call ends), kept apart: a comparison that involves one and fails is
           not a violation *)
        let approx_cells : (string * int, idx list * idx list) Hashtbl.t = Hashtbl.create 64 in
        let check ?(approx = false) (what : string) (starts : idx list) (sig_, lo, hi, write) =
          if hi - lo > 65536 then skip (fun () -> Printf.sprintf "`%s` on a band of %d cells" what (hi - lo)) else
          (* the cells of a band mostly hold the same ends: one comparison per (start, end) *)
          let seen : (idx * idx * bool option) list ref = ref [] in
          let after start e =
            match List.find_opt (fun (s', e', _) -> s' == start && e' == e) !seen with
            | Some (_, _, r) -> r
            | None -> let r = after start e in seen := (start, e, r) :: !seen; r in
          for c = lo to hi - 1 do
            let compare_with exact_end (w, r) =
              List.iter (fun e -> List.iter (fun start ->
                match after start e with
                | Some true -> rep.ordered <- rep.ordered + 1
                | Some false when exact_end && not approx ->
                    rep.c6_open <- Printf.sprintf "%s: `%s` starts before an earlier operation on %s[%d] ends (at %s, end %s)"
                        where what sig_ c (pp (fold start)) (pp (fold e)) :: rep.c6_open
                | Some false -> skip (fun () -> Printf.sprintf "`%s` at %s before an approximate end %s on %s[%d]" what (pp (fold start)) (pp (fold e)) sig_ c)
                | None -> skip (fun () -> Printf.sprintf "`%s` at %s against an end %s on %s[%d]" what (pp (fold start)) (pp (fold e)) sig_ c)) starts) (if write then w @ r else w) in
            compare_with true (Option.value ~default:([], []) (Hashtbl.find_opt cells (sig_, c)));
            compare_with false (Option.value ~default:([], []) (Hashtbl.find_opt approx_cells (sig_, c)))
          done in
        let record ?(approx = false) (ends : idx list) (sig_, lo, hi, write) =
          let tbl = if approx then approx_cells else cells in
          if hi - lo <= 65536 then
            for c = lo to hi - 1 do
              let t0 = if c6_stats then Unix.gettimeofday () else 0.0 in
              Fun.protect ~finally:(fun () -> c6_note 3 t0) @@ fun () ->
              let w, r = Option.value ~default:([], []) (Hashtbl.find_opt tbl (sig_, c)) in
              Hashtbl.replace tbl (sig_, c)
                (if write then (List.fold_left add_end w ends, r) else (w, List.fold_left add_end r ends))
            done in
        (* A control statement of the listing as one item: the qubits and records its body
           names without a binder of its own, from its first start to its last end; None when
           a time inside depends on a binder or a call hides its footprint. *)
        let rec extent (binders : string list) (x : S.prog)
            : (((string * int * int * bool) * idx * idx * bool) list) option =
          let free e = not (List.exists (fun b -> List.mem b binders) (Sysc_ir.expr_vars e)) in
          (* every child is visited (its side effects are kept); one concatenation at the end *)
          let all (parts : 'a list option list) : 'a list option =
            if List.exists (fun p -> p = None) parts then None
            else Some (List.concat_map (function Some l -> l | None -> []) parts) in
          k6_where := (match x with S.Op _ -> "c6 extent op" | S.ForRange _ -> "c6 extent loop"
                                    | S.Case (_, a) -> Printf.sprintf "c6 extent dispatch (%d arms)" (List.length a)
                                    | S.Call (n, _, _) -> "c6 extent call " ^ n | S.Seq _ -> "c6 extent seq" | _ -> "c6 extent");
          match x with
          | S.Skip -> Some []
          | S.Op o ->
              if not (free o.S.at) then None
              else
                let o' = { o with S.sites = List.filter (fun (s : S.site) -> free s.S.sidx) o.S.sites
                                ; work = List.filter (fun (s : S.site) -> free s.S.sidx) o.S.work
                                ; writes = List.filter (fun (b : S.rec_band) -> free b.S.rbase && free b.S.rlen) o.S.writes
                                ; reads = List.filter (fun (b : S.rec_band) -> free b.S.rbase && free b.S.rlen) o.S.reads } in
                let accs = match o.S.kind with
                  | S.ParityRecord _ -> List.filter (fun (_, _, _, w) -> w) (access o')
                  | _ -> access o' in
                let e = fold (Add (o.S.at, Lit (dur o))) in
                Some (List.map (fun a -> (a, o.S.at, e, false)) accs)
          | S.Seq _ -> all (List.map (extent binders) (s_items x))
          | S.ForRange (v, lo, hi, per, b) ->
              if S.declared_step v per || not (free per) then None else
              (match extent (v :: binders) b with
               | Some l ->
                   (* an access of trip 0 at its time; of the last trip, a tail of periods later *)
                   let tail = fold (Mul (Sub (Sub (hi, lo), Lit 1), per)) in
                   Some (List.map (fun (a, st, e, ap) -> (a, st, fold (Add (e, tail)), ap)) l)
               | None -> None)
          | S.Guard (_, b) -> extent binders b
          | S.Case (_, arms) -> all (List.map (fun (_, b) -> extent binders b) arms)
          | S.Call (n, args, at) when free at ->
              (* the callee's footprint (a hull) over the call's whole interval: approximate, so a
                 failed comparison against it is not a violation (counted as not compared) *)
              (match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
               | Some g when List.length g.S.gformals = List.length args ->
                   (match footprint_of g with
                    | Some fps when List.for_all (fun (_, f, _, _) -> List.mem_assoc f (List.combine g.S.gformals args)) fps ->
                        let bind = List.combine g.S.gformals args in
                        let span = fold (subst_idx bind g.S.gspan) in
                        let e = fold (Add (at, span)) in
                        let accs = List.filter_map (fun (sp, f, lo, hi) ->
                          let base = fold (Add (List.assoc f bind, Lit lo)) in
                          if not (free base) then None else
                          let t, c = exact_of base in
                          let k = sp ^ ":" ^ String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t) in
                          Some ((k, c, c + (hi - lo), true), at, e, true)) fps in
                        Some accs
                    | _ -> None)
               | _ -> None)
          | S.Call _ -> None in
        k6_where := "c6 scope setup";
        let lctl = ref (List.rev !lcontrols) in
        (* two exclusive presences `[x >= 1]` and `[x = 0]` of the allocated program that the
           listing merged into one dispatch on `[x >= 1]` (as K6 recognises them): one dispatch
           here too, each arm its loop's body at trip 0 *)
        let merge_pairs (its : prog list) : prog list =
          let listing_dispatch sel = List.exists (function
            | S.Case (sel', arms) -> same sel sel' && List.sort compare (List.map fst arms) = [ 0; 1 ]
            | _ -> false) !lctl in
          let rec go = function
            | (For (v1, l1, p1, b1) as a) :: (For (v2, l2, p2, b2) as b) :: rest
              when fold l1 = Lit 0 && fold l2 = Lit 0 ->
                let at0 v body = Sysc_opt.subst_prog [ (v, Lit 0) ] body in
                (match presence p1, presence p2 with
                 | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) && listing_dispatch p2 ->
                     Cases (p2, [ (1, at0 v2 b2); (0, at0 v1 b1) ]) :: go rest
                 | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) && listing_dispatch p1 ->
                     Cases (p1, [ (1, at0 v1 b1); (0, at0 v2 b2) ]) :: go rest
                 | _ -> a :: go (b :: rest))
            | x :: rest -> x :: go rest
            | [] -> [] in
          go its in
        List.iter (fun it -> match it with
          | Op x ->
              (match (match x with
                      | ReqA (b, n, _) -> Some (request_key b n)
                      | _ -> (try asc_key x with Changed _ -> None)) with
               | None -> ()
               | Some k ->
                   match Hashtbl.find_opt by_key k with
                   | Some q when not (Queue.is_empty q) ->
                       let o = Queue.pop q in
                       let start = o.S.at and finish = fold (Add (o.S.at, Lit (dur o))) in
                       List.iter (fun acc -> check k [ start ] acc; record [ finish ] acc) (access o)
                   | _ -> ())
          | For _ | Guard _ | Cases _ ->
              (* the next control statement of the listing with its shape (P6's own loops, the
                 batches of a request and the 0/1-trip wrappers, are passed over) *)
              let fits (x : S.prog) = match it, x with
                | For (v, lo, hi, _), S.ForRange (v', lo', hi', _, _) -> v = v' && same lo lo' && same hi hi'
                | Guard _, S.Guard _ -> true
                | Cases (_, alts), S.Case (_, arms) -> List.length alts = List.length arms
                | _ -> false in
              let rec find = function
                | [] -> None
                | x :: rest -> if fits x then Some (x, rest) else find rest in
              (match find !lctl with
               | Some (x, rest) ->
                   lctl := rest;
                   k6_where := "c6 extent";
                   (match extent [] x with
                    | Some l ->
                        (* every access first against what came before, then recorded *)
                        List.iter (fun (acc, st, _, approx) -> check ~approx "an operation of a loop or guard" [ st ] acc) l;
                        List.iter (fun (acc, _, e, approx) -> record ~approx [ e ] acc) l
                    | None ->
                        let rec why (x : S.prog) = match x with
                          | S.Call (n, _, _) -> Some ("a call of " ^ n)
                          | S.Op o when List.exists (fun v -> List.mem v (Sysc_ir.expr_vars o.S.at)) (match x with _ -> []) -> None
                          | S.Seq _ -> List.find_map why (s_items x)
                          | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> why b
                          | S.Case (_, arms) -> List.find_map (fun (_, b) -> why b) arms
                          | _ -> None in
                        skip (fun () -> Printf.sprintf "a loop or guard whose extent is not read (%s)"
                                (match why x with Some w -> w | None -> "a time reads a binder")));
                   (match it, x with
                    | For (_, _, _, b), S.ForRange (_, _, _, _, lb) | Guard (_, b), S.Guard (_, lb) -> scope b lb
                    | Cases (_, alts), S.Case (_, arms) ->
                        (* arms by their label (a merged presence pair lists arm 1 first) *)
                        List.iter (fun (j, b) -> match List.assoc_opt j arms with
                          | Some lb -> scope b lb
                          | None -> skip (fun () -> "a dispatch arm the listing does not have")) alts
                    | _ -> ())
               | None -> skip (fun () -> Printf.sprintf "a control statement of the program that the listing does not have in this scope (%s)"
                                 (match it with
                                  | For (v, lo, hi, _) -> Printf.sprintf "for %s <= %s < %s" (pp lo) v (pp hi)
                                  | Guard _ -> "a guard" | Cases _ -> "a dispatch" | _ -> "?")))
          | _ -> ()) (merge_pairs (items asc)) in
      scope asc listing

(* ---- C6, dependences between the trips of a loop (F32) ----

   C6 dependences compare the operations of one scope in program order.  A loop whose trips
   overlap in time (a period below its trip's span: `pipeline-loops`, and the options built on
   it) also needs every operation of trip v to end before a conflicting operation of a later
   trip v + d starts: end_x <= d * per + start_y, for every pair on a common cell with one
   writing.  This check reads the listing alone.  A cell's address is linear in the loop
   index (`exact` form); trip v + d shifts it by d times its coefficient of v.  For a literal
   period and trip span S, the distances d < ceil(S / per) are compared one by one (further
   trips start after trip v ends); otherwise d >= 1 is compared at once, as d = 1 + e.  A
   body with control statements, an address non-linear in the index, a symbolic length:
   not compared (counted). *)
type c6_trips_report = { mutable trip_pairs : int; mutable trip_not_compared : int; mutable trip_open : string list }

let c6_trips ~(dur : S.op -> int) (rep : c6_trips_report) (name : string) (body : S.prog) : unit =
  let rec loops (p : S.prog) = match p with
    | S.Seq _ -> List.iter loops (s_items p)
    | S.ForRange (v, lo, hi, per, b) -> one v lo hi per b; loops b
    | S.Guard (_, b) -> loops b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> loops b) arms
    | _ -> ()
  and one v lo hi per b =
    let items = s_items b in
    k6_where := Printf.sprintf "trips %s: loop over %s, %d items: reading" name v (List.length items);
    if S.declared_step v per then rep.trip_not_compared <- rep.trip_not_compared + 1
    else if List.exists (function S.Op _ | S.Skip -> false | _ -> true) items then
      (if List.exists (function S.Op _ -> true | _ -> false) items then rep.trip_not_compared <- rep.trip_not_compared + 1)
    else begin
      let ops = List.filter_map (function S.Op o -> Some o | _ -> None) items in
      (* each access: space and v-free terms, v's coefficient, constant range, write *)
      let ok = ref true in
      let access (o : S.op) =
        let lin sp e len write =
          let terms, c = exact_of e in
          let kv = Option.value ~default:0 (List.assoc_opt v terms) in
          let rest = List.filter (fun (x, _) -> x <> v) terms in
          if List.exists (fun (x, _) -> String.length x > 1 && String.contains x '*' && Gexpr.mentions v (Var x)) rest then ok := false;
          (sp ^ ":" ^ String.concat "+" (List.map (fun (x, k) -> string_of_int k ^ "*" ^ x) (List.sort compare rest)), kv, c, c + len, write) in
        let site (st : S.site) =
          let sp = match st.S.sreg with S.RData -> "data" | _ -> "ancilla" in
          let n = match st.S.shi with
            | Some h -> (match Sysc_listing.lit_diff h st.S.sidx with Some d -> d + 1 | None -> ok := false; 1)
            | None -> 1 in
          lin sp st.S.sidx n true in
        let band write (bd : S.rec_band) =
          let sp = match bd.S.rreg with S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
                                       | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r in
          match fold bd.S.rlen with
          | Lit n -> lin sp bd.S.rbase n write
          | _ -> ok := false; lin sp bd.S.rbase 0 write in
        List.map site (o.S.sites @ o.S.work) @ List.map (band true) o.S.writes
        @ List.map (band (match o.S.kind with S.DecodeSyndrome _ | S.DecodeSyndromeInput _ -> true | _ -> false)) o.S.reads in
      let t_read = Unix.gettimeofday () in
      let accs = List.map (fun o -> (o, access o)) ops in
      k6_where := Printf.sprintf "trips %s: loop over %s, %d operations: comparing" name v (List.length ops);
      (* an address that reads the index other than linearly (a product, a quotient) *)
      (* an atom of an address that reads the index (a product, a quotient, any other) *)
      let rec reads_v (x : string) =
        x = v
        || (match Hashtbl.find_opt Sysc_lin.prod_atoms x with Some (a, b) -> reads_v a || reads_v b | None -> false)
        || (match Hashtbl.find_opt Sysc_lin.div_atoms x with Some (a, b) -> Gexpr.mentions v a || Gexpr.mentions v b | None -> false)
        || (match Hashtbl.find_opt Sysc_lin.atom_expr x with Some e -> Gexpr.mentions v e | None -> false) in
      let nonlinear = List.exists (fun ((o : S.op), _) ->
        let addrs = List.map (fun (st : S.site) -> st.S.sidx) (o.S.sites @ o.S.work)
                    @ List.map (fun (b : S.rec_band) -> b.S.rbase) (o.S.writes @ o.S.reads) in
        List.exists (fun e -> List.exists (fun (x, _) -> x <> v && reads_v x) (fst (exact_of e))) addrs) accs in
      if not !ok || nonlinear then rep.trip_not_compared <- rep.trip_not_compared + 1
      else begin
        (* times relative to a common symbolic base: every operation's time as the same linear
           terms plus its own constant (None when they differ) *)
        let rel : (S.op -> int) option =
          match ops with
          | [] -> None
          | o0 :: _ ->
              let t0 = List.sort compare (fst (exact_of o0.S.at)) in
              if List.for_all (fun (o : S.op) -> List.sort compare (fst (exact_of o.S.at)) = t0) ops
              then Some (fun (o : S.op) -> snd (exact_of o.S.at)) else None in
        (* a trip's extent: from its earliest start to its latest end *)
        let span_end = Option.map (fun r -> List.fold_left (fun m (o : S.op) -> max m (r o + dur o)) min_int ops) rel
        and span_start = Option.map (fun r -> List.fold_left (fun m (o : S.op) -> min m (r o)) max_int ops) rel in
        let dists = match fold per, span_end, span_start with
          | Lit p, Some e, Some t0 when p > 0 ->
              let sp = max 0 (e - t0) in
              `Lit (List.init (max 0 ((sp + p - 1) / p - 1)) (fun i -> i + 1)), p
          | _ -> `Any, 0 in
        (* cells of x (trip v) and y (trip v + d) meet *)
        (* x's cells c_x * v + [a_x, b_x), y's at trip v + d: c_y * (v + d) + [a_y, b_y); two
           different coefficients may meet at some v (counted as meeting) *)
        let fdiv a b = if a >= 0 then a / b else - ((- a + b - 1) / b) in
        let lo_lit = match fold lo with Lit l -> Some l | _ -> None in
        (* some trip index w >= lo with A < D w < B (no upper bound: a superset of the trips) *)
        let some_index dd a b =
          if dd = 0 then a < 0 && 0 < b
          else match lo_lit with
            | None -> true
            | Some l ->
                if dd > 0 then let w = max l (fdiv a dd + 1) in dd * w < b
                else
                  let c = - dd in
                  (* D w = - c w, decreasing in w: the least w >= l with - c w < b *)
                  let w = max l (fdiv (- b) c + 1) in - c * w > a in
        let meet d ((kx, cx, ax, bx, wx) : string * int * int * int * bool) ((ky, cy, ay, by, wy) : string * int * int * int * bool) =
          kx = ky && (wx || wy)
          && (let at d = some_index (cx - cy) (ay + cy * d - bx) (by + cy * d - ax) in
              match d with
              | Some d -> at d
              | None ->
                  (* some d >= 1 as well: for equal coefficients in closed form, otherwise the
                     distances 1 .. 64 and, beyond them, counted as meeting *)
                  if cx = cy then
                    (if cy = 0 then ax < by && ay < bx
                     else if cy > 0 then let d = max 1 (fdiv (ax - by) cy + 1) in cy * d < bx - ay
                     else let c = - cy in let d = max 1 (fdiv (ay - bx) c + 1) in c * d < by - ax)
                  else true) in
        (* the pairs of operations with an access on a common signature, found by signature *)
        let by_sig = Hashtbl.create 64 in
        let arr = Array.of_list accs in
        Array.iteri (fun i (_, al) -> List.iter (fun ((k, _, _, _, _) as a) ->
          Hashtbl.replace by_sig k ((i, a) :: Option.value ~default:[] (Hashtbl.find_opt by_sig k))) al) arr;
        (* the time an operation ends, and starts in a later trip, as numbers when literal *)
        (* the time an operation ends, relative to the common base when there is one *)
        let rel_end i = Option.map (fun r -> r (fst arr.(i)) + dur (fst arr.(i))) rel in
        let check d =
          let shift = match d with Some d -> fold (Mul (Lit d, per)) | None -> per in
          let violated i j =
            let x = fst arr.(i) and y = fst arr.(j) in
            let ex = fold (Add (x.S.at, Lit (dur x))) and sy = fold (Add (shift, y.S.at)) in
            let ok = match Sysc_listing.lit_diff sy ex with
              | Some k -> k >= 0
              | None -> (try Sysc_prove.geq sy ex with _ -> false) in
            if not ok then
              rep.trip_open <- Printf.sprintf "%s: in the loop over `%s`, trip %s+%s starts %s before trip %s's `%s` ends (at %s), on a common cell"
                  name v v (match d with Some d -> string_of_int d | None -> "d") (pp sy) v (S.op_line x) (pp ex) :: rep.trip_open;
            not ok in
          Hashtbl.iter (fun _ l ->
            rep.trip_pairs <- rep.trip_pairs + 1;
            (* where every time is a number: only an x that ends after the earliest shifted start,
               and a y that starts before the latest end, can be a violation; the others are
               ordered whatever their cells *)
            let sh = match fold shift with Lit k -> Some k | _ -> None in
            let rel_start j = match rel, sh with Some r, Some k -> Some (k + r (fst arr.(j))) | _ -> None in
            let l_x, l_y =
              match rel, sh with
              | Some _, Some _ ->
                  let mn = List.fold_left (fun m (j, _) -> min m (Option.get (rel_start j))) max_int l
                  and mx = List.fold_left (fun m (i, _) -> max m (Option.get (rel_end i))) min_int l in
                  (List.filter (fun (i, _) -> Option.get (rel_end i) > mn) l,
                   List.filter (fun (j, _) -> Option.get (rel_start j) < mx) l)
              | _ -> (l, l) in
            let seen = Hashtbl.create 16 in
            List.iter (fun (i, a) -> List.iter (fun (j, b) ->
              if not (Hashtbl.mem seen (i, j)) && meet d a b then begin
                Hashtbl.replace seen (i, j) ();
                ignore (violated i j)
              end) l_y) l_x) by_sig in
        let t_cmp = Unix.gettimeofday () in
        (* trips that run one after another (the period at least every end in the trip) never
           overlap: one comparison per end, the largest of literal-equivalent ends first *)
        let sequential () =
          (* the largest of each class of literal-equivalent ends, the smallest of the starts *)
          let pick better l =
            let groups = Hashtbl.create 16 in
            List.iter (fun e ->
              let terms, c = exact_of e in
              let k = List.sort compare terms in
              match Hashtbl.find_opt groups k with
              | Some (c0, _) when not (better c c0) -> ()
              | _ -> Hashtbl.replace groups k (c, e)) l;
            Hashtbl.fold (fun _ (_, e) acc -> e :: acc) groups [] in
          let ends = pick ( > ) (List.map (fun (o : S.op) -> fold (Add (o.S.at, Lit (dur o)))) ops)
          and starts = pick ( < ) (List.map (fun (o : S.op) -> fold o.S.at) ops) in
          List.for_all (fun e -> List.for_all (fun t ->
            let nt = fold (Add (per, t)) in
            match Sysc_listing.lit_diff nt e with
            | Some k -> k >= 0
            | None -> (try Sysc_prove.geq nt e with _ -> false)) starts) ends in
        (match dists with
         | `Lit ds, _ -> List.iter (fun d -> check (Some d)) ds
         | `Any, _ -> if sequential () then rep.trip_pairs <- rep.trip_pairs + 1 else check None);
        if k6_stats then
          Printf.eprintf "[trips] %s %s: %d ops, read %.1f s, compare %.1f s over %s\n%!" name v (List.length ops)
            (t_cmp -. t_read) (Unix.gettimeofday () -. t_cmp)
            ((match dists with `Lit ds, _ -> Printf.sprintf "%d distances" (List.length ds) | `Any, _ -> "any distance")
             ^ Printf.sprintf " (per %s, first at %s; %d time bases, rel %b)" (pp (fold per)) (match ops with o :: _ -> pp (fold o.S.at) | [] -> "-")
                 (List.length (List.sort_uniq compare (List.map (fun (o : S.op) -> List.sort compare (fst (exact_of o.S.at))) ops))) (rel <> None))
      end
    end in
  loops body

let c6_report = { ordered = 0; not_compared = 0; c6_open = [] }

let rec k6 ~(recursive : string -> bool) (where : string) (asc : prog) (listing : S.prog) : unit =
  let t0 = Unix.gettimeofday () in
  k6_scope ~recursive where asc listing;
  if k6_stats then k6_note 3 t0;
  let before = List.length c6_report.c6_open in
  let t1 = Unix.gettimeofday () in
  c6_order c6_report where asc listing;
  if k6_stats then begin
    k6_note 5 t1;
    Printf.eprintf "[k6 stats] %s: k6_scope %.1f s, c6_order %.1f s\n%!" where (t1 -. t0) (Unix.gettimeofday () -. t1)
  end;
  match c6_report.c6_open with
  | m :: _ when List.length c6_report.c6_open > before -> changed "%s" m
  | _ -> ()

and k6_scope ~(recursive : string -> bool) (where : string) (asc : prog) (listing : S.prog) : unit =
  let need : (string, int) Hashtbl.t = Hashtbl.create 64 in
  let bump t k d = Hashtbl.replace t k (d + Option.value ~default:0 (Hashtbl.find_opt t k)) in
  (* the ASC's operations and calls, and its control statements in order *)
  let controls = ref [] in
  let requests = ref [] in
  List.iter (fun it -> match it with
    | Skip -> ()
    | Op (ReqA (b, n, _)) -> requests := (b, n) :: !requests
    | Op o -> (match asc_key o with Some k -> bump need k 1 | None -> ())
    | Call (n, args) -> bump need (call_key n args) 1
    | For _ | Guard _ | Cases _ -> controls := it :: !controls
    | Seq _ | Def _ | IDef _ -> changed "%s: an unplaced statement reached scheduling" where) (items asc);
  let controls = ref (List.rev !controls) in
  let have : (string, int) Hashtbl.t = Hashtbl.create 64 in
  (* an operation of symbolic width under a 0/1-trip loop: one occurrence, however many
     exclusive forms it is written in *)
  let wrapped : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let wrapped_op (p : S.prog) : string option = match p with
    | S.ForRange (v, lo, hi, _, S.Op o) when fold lo = Lit 0 && at_most_one lo hi
                                           && not (List.mem v (expr_vars o.S.at)) -> listing_key o
    | _ -> None in
  let plain_requests : (string, int) Hashtbl.t = Hashtbl.create 8 and batches = ref [] in
  let rec take (it : S.prog) =
    k6_where := (match it with S.Op _ -> "k6 take op" | S.ForRange _ -> "k6 take loop" | S.Case _ -> "k6 take dispatch"
                              | S.Guard _ -> "k6 take guard" | S.Call _ -> "k6 take call" | _ -> "k6 take");
    match it with
    | S.Skip -> ()
    | S.Op { S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } ->
        bump plain_requests ("request:ancilla:" ^ ck site.S.sidx ^ ":"
                             ^ (match site.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n) 1
    | S.Op o -> (match listing_key o with Some k -> bump have k 1 | None -> ())
    | S.Call (n, args, _) ->
        (* a recursive unit is passed its span as a last argument *)
        let args = if recursive n then List.filteri (fun i _ -> i < List.length args - 1) args else args in
        bump have (call_key n args) 1
    | S.Seq _ -> List.iter take (s_items it)
    | S.ForRange (v, lo, hi, _, body) ->
        (match !controls with
         | For (v', lo', hi', b) :: rest when v = v' && same lo lo' && same hi hi' ->
             controls := rest; k6_scope ~recursive where b body
         | _ when batch it <> None -> batches := Option.get (batch it) :: !batches
         | _ -> match wrapped_op it with
           | Some k -> Hashtbl.replace wrapped k ()
           | None -> changed "%s: the listing has a loop over `%s` where the allocated program has none" where v)
    | S.Guard (bs, body) ->
        (match !controls with
         | Guard (bs', b) :: rest when List.map band_key bs = List.map bkey bs' ->
             controls := rest; k6_scope ~recursive where b body
         | _ -> changed "%s: the listing has a guard the allocated program does not have there" where)
    | S.Case (sel, arms) ->
        (match !controls with
         | Cases (sel', alts) :: rest when same sel sel' && List.map fst arms = List.map fst alts ->
             controls := rest;
             List.iter2 (fun (_, body) (_, b) -> k6_scope ~recursive where b body) arms alts
         | For (v1, l1, p1, b1) :: For (v2, l2, p2, b2) :: rest when fold l1 = Lit 0 && fold l2 = Lit 0 ->
             (* two exclusive presences `[x >= 1]` and `[x = 0]`, as a dispatch on `[x >= 1]` *)
             let pos, zero = match presence p1, presence p2 with
               | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) -> ((v2, p2, b2), (v1, b1))
               | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) -> ((v1, p1, b1), (v2, b2))
               | _ -> changed "%s: the listing has a dispatch where the allocated program has two loops that are not exclusive presences" where in
             let (vp, pp_, bp) = pos and (vz, bz) = zero in
             if not (same sel pp_) then changed "%s: a dispatch does not select on the presence its loops had" where;
             controls := rest;
             List.iter (fun (j, body) ->
               if j = 1 then k6_scope ~recursive where (Sysc_opt.subst_prog [ (vp, Lit 0) ] bp) body
               else if j = 0 then k6_scope ~recursive where (Sysc_opt.subst_prog [ (vz, Lit 0) ] bz) body
               else changed "%s: a presence dispatch has an arm %d" where j) arms
         | _ -> changed "%s: the listing has a dispatch the allocated program does not have there" where) in
  List.iter take (s_items listing);
  k6_where := "k6 after take";
  if !controls <> [] then
    changed "%s: %d loops, guards or dispatches of the allocated program are missing from the listing" where
      (List.length !controls);
  (* every request of the allocated program: as one operation, or as its batches *)
  let t_req = Unix.gettimeofday () in
  k6_where := "k6 requests";
  Fun.protect ~finally:(fun () -> if k6_stats then k6_note 4 t_req) @@ fun () ->
  List.iter (fun (b, n) ->
    let k = request_key b n in
    match Hashtbl.find_opt plain_requests k with
    | Some c when c > 0 -> Hashtbl.replace plain_requests k (c - 1)
    | _ ->
        match List.partition (batch_of b n) !batches with
        | _ :: more, rest -> batches := more @ rest
        | [], _ -> changed "%s: the request of %s ancillas at %s is not in the listing" where (pp (fold n)) (pp (fold b)))
    (List.rev !requests);
  Hashtbl.iter (fun k c -> if c > 0 then changed "%s: the listing has `%s`, the allocated program does not" where k) plain_requests;
  if !batches <> [] then changed "%s: the listing has a batched request the allocated program does not have" where;
  Hashtbl.iter (fun k () ->
    if Hashtbl.mem have k then changed "%s: `%s` is in the listing both plainly and under a presence loop" where k;
    Hashtbl.replace have k 1) wrapped;
  Hashtbl.iter (fun k n ->
    let h = Option.value ~default:0 (Hashtbl.find_opt have k) in
    if h <> n then changed "%s: the allocated program has `%s` %d time(s), the listing %d" where k n h) need;
  Hashtbl.iter (fun k h ->
    if not (Hashtbl.mem need k) then changed "%s: the listing has `%s` (%d), the allocated program does not" where k h) have

(* ---- C5: the ancilla allocations of a placed unit never overlap ----

   Read from the allocated program alone.  An allocation is a request `[base, base + n)`, the
   workspace of a magic request, the frame a call hands its callee (`[frame, frame + width)`,
   the width the callee declares), or the check ancillas of a round-helper call
   (`[abase, abase + |S|)`).

   Every statement gets an extent: candidate starts and candidate ends, each with a presence
   (0 where the statement allocates nothing there, as an empty loop).  Its allocations lie
   between the least present start and the greatest present end.  The checks, each proved
   for every valuation under the ranges of the enclosing loops (`Sysc_prove`):
   - two statements of one block are separated: every end of one is at most every start of
     the other, or one of the two candidates is absent.  Statements that surely allocate are
     compared in program order (each with the next); otherwise every pair is compared;
   - the trips of a loop are separated: every end of trip v is at most every start of trip
     v + 1; the loop's extent is then from its first trip's starts to its last trip's ends,
     present where the loop has a trip;
   - a unit's extent lies inside the frame it declares: `[rv_anc, rv_anc + width)`.
   The arms of a dispatch share one extent (one arm runs).  A loop of at most one trip has
   its trip's extent, present where it has the trip.

   With K5 (every group at one base) and C4b (every element below its group's width), two
   distinct live ancillas then have distinct addresses. *)

type extent = { starts : (idx * idx) list; ends : (idx * idx) list }   (* (address, presence) *)
let nothing = { starts = []; ends = [] }

type c5_report = { mutable separations : int; mutable c5_open : string list }

let c5_skipped = "C5 was not run (SYSC_C5=off)"

(* Every presence `1 - (1 - x)` of an expression replaced by its bound: 1 where a larger value
   makes the expression larger (`upper`), 0 for the lower bound, the sides swapped under the
   subtracted operand of a truncated subtraction.  An upper (lower) bound of the expression. *)
let rec bound_presences ~(upper : bool) (e : idx) : idx =
  match e with
  | Sub (Lit 1, Sub (Lit 1, _)) -> Lit (if upper then 1 else 0)
  | Add (a, b) -> Add (bound_presences ~upper a, bound_presences ~upper b)
  | Mul (a, b) -> Mul (bound_presences ~upper a, bound_presences ~upper b)
  | Sub (a, b) -> Sub (bound_presences ~upper a, bound_presences ~upper:(not upper) b)
  | e -> e

(* the point of SYSC_C5_SEARCH: a listing's `witness` line, or a file of `name=value` lines (an
   execution-inputs file); values that do not fit a machine integer are left out *)
let c5_witness_cache : (string * int) list option Lazy.t = lazy (
  match Sys.getenv_opt "SYSC_C5_SEARCH" with
  | None -> None
  | Some path ->
      let lines = String.split_on_char (Char.chr 10) (Artifact_io.read_file path) in
      let items = match List.find_opt (fun l -> String.length l > 8 && String.sub l 0 8 = "witness ") lines with
        | Some l -> String.split_on_char ',' (String.sub l 8 (String.length l - 8))
        | None -> lines in
      Some (List.filter_map (fun it -> match String.split_on_char '=' (String.trim it) with
        | [ k; v ] -> Option.map (fun n -> (String.trim k, n)) (int_of_string_opt (String.trim v))
        | _ -> None) items))
let c5_witness () = Lazy.force c5_witness_cache

let c5 ~(helper_width : int) ~(width_of : string -> idx option) ~(formals_of : string -> string list)
    ~(framed : string -> bool) ?(requires : Requires.t = []) (rep : c5_report) (u : unit_) : extent =
  let where = u.uname in
  (* the facts at hand: the unit's carried precondition (its unconditional comparisons), then
     the loop ranges around the statement, lo <= v <= hi - 1 for each binder *)
  let c0 = Sysc_prove.empty () in
  let pre = List.fold_left (fun c (cl : Requires.clause) ->
    match cl with
    | { Requires.qvars = []; premise = []; disj = [ a ] } ->
        let x = Sysc_prove.poly c0 a.Requires.lhs and y = Sysc_prove.poly c0 a.Requires.rhs in
        (match a.Requires.rel with
         | Requires.Lt -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.psub y x) (Sysc_prove.pconst 1))
         | Requires.Le -> Sysc_prove.extend c (Sysc_prove.psub y x)
         | Requires.Eq -> Sysc_prove.extend (Sysc_prove.extend c (Sysc_prove.psub y x)) (Sysc_prove.psub x y)
         | Requires.Ne -> c)
    | _ -> c) c0 requires in
  let ctx = ref pre in
  (* the same facts as expressions, `a >= b`, so that a change of variable can be applied to
     them (the presence attempt below) *)
  let pre_src = List.concat_map (fun (cl : Requires.clause) ->
    match cl with
    | { Requires.qvars = []; premise = []; disj = [ a ] } ->
        let x = a.Requires.lhs and y = a.Requires.rhs in
        (match a.Requires.rel with
         | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
         | Requires.Le -> [ (y, x) ]
         | Requires.Eq -> [ (y, x); (x, y) ]
         | Requires.Ne -> [])
    | _ -> []) requires in
  let src = ref pre_src in
  let inside (type a) (v : string) (lo : idx) (hi : idx) (k : unit -> a) : a =
    let saved = !ctx and saved_src = !src in
    let c0 = Sysc_prove.empty () in
    let pv = Sysc_prove.poly c0 (Var v) in
    ctx := Sysc_prove.extend (Sysc_prove.extend saved (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
        (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1));
    src := (Var v, lo) :: (hi, Add (Var v, Lit 1)) :: saved_src;
    Fun.protect ~finally:(fun () -> ctx := saved; src := saved_src) k in
  (* e <= s, or one of the two candidates is absent *)
  let attempt () =
    fun (e, pe) (s, ps) ->
      (* every truncated subtraction kept as a natural atom first: positivity is then often
         visible monomial by monomial, before exact differences hide it *)
      Sysc_lin.geq s e
      || Sysc_prove.geq ~ctx:!ctx s e
      || (not (fold pe = Lit 1 && fold ps = Lit 1)
          && Sysc_prove.equal ~ctx:!ctx (Mul (Mul (pe, ps), Sub (e, s))) (Lit 0)) in
  (* plainly, then with the costly facts (powers of two, products of facts) *)
  (* SYSC_C5_STATS=1: per unit, the comparisons and the time of each attempt *)
  let stats = Sys.getenv_opt "SYSC_C5_STATS" = Some "1" in
  let st_n = Array.make 5 0 and st_t = Array.make 5 0.0 and st_ok = Array.make 5 0 in
  (* the comparisons by where they are asked: loop trips, a block in order, a block pairwise,
     the frame's start, the frame's end *)
  let site = ref 0 and site_n = Array.make 5 0 and site_t = Array.make 5 0.0 in
  let slow = ref [] in
  let timed_try ?(what = fun () -> "") k f =
    if not stats then f () else begin
      let t0 = Unix.gettimeofday () in
      let r = f () in
      let dt = Unix.gettimeofday () -. t0 in
      if dt >= 0.5 then slow := (dt, k, r, what ()) :: !slow;
      st_n.(k) <- st_n.(k) + 1; st_t.(k) <- st_t.(k) +. (Unix.gettimeofday () -. t0);
      site_n.(!site) <- site_n.(!site) + 1; site_t.(!site) <- site_t.(!site) +. (Unix.gettimeofday () -. t0);
      if r then st_ok.(k) <- st_ok.(k) + 1;
      r
    end in
  let le (e : idx * idx) (s : idx * idx) : bool =
    let what () = String.sub (pp (fold (fst e)) ^ "  <=  " ^ pp (fold (fst s))) 0
        (min 600 (String.length (pp (fold (fst e)) ^ "  <=  " ^ pp (fold (fst s))))) in
    timed_try ~what 0 (fun () -> attempt () e s)
    || timed_try 1 (fun () -> Sys.getenv_opt "SYSC_C5_STRONG" <> Some "off" && (Sysc_prove.strong := true;
        Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> attempt () e s)))
    || timed_try 2 (fun () -> (* only where both allocations are present: the arguments of their presences at least 1
          (a presence `1 - (1 - x)` is x >= 1), as facts *)
       (let (ex, pe) = e and (sx, ps) = s in
        let rec args acc p = match fold p with
          | Mul (a, b) -> args (args acc a) b
          | Sub (Lit 1, Sub (Lit 1, x)) -> x :: acc
          | _ -> acc in
        match args (args [] pe) ps with
        | xs ->
            let saved = !ctx in
            let c0 = Sysc_prove.empty () in
            (* a variable y >= 1 is read as y + 1, in the goal and in every fact of the context
               alike (a change of variable over the naturals, so that `y - 1` is exact and
               2^(y - 1) a power the prover relates to 2^y without the strong facts); any other
               argument is added as a fact *)
            let shift = List.sort_uniq compare (List.filter_map (function Var y -> Some y | _ -> None) xs) in
            (* `1 - y >= 1` for a variable y is y = 0 *)
            let zero = List.sort_uniq compare (List.filter_map (fun x -> match fold x with
              | Sub (Lit 1, Var y) when not (List.mem y shift) -> Some y | _ -> None) xs) in
            let sh = List.map (fun y -> (y, Add (Var y, Lit 1))) shift @ List.map (fun y -> (y, Lit 0)) zero in
            let sub e = if sh = [] then e else fold (subst_idx sh e) in
            let ex = sub ex and sx = sub sx in
            let base = if sh = [] then saved else
              List.fold_left (fun c (a, b) ->
                Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (sub a)) (Sysc_prove.poly c0 (sub b))))
                c0 !src in
            (* every power of two of the goal is at least 1 and at least its exponent plus 1
               (facts the strong section also has, needed here when it is off;
               Lean `ProverFacts.pow_pos'`, `pow_ge_succ`) *)
            let rec pows acc e = match e with
              | Pow (Lit 2, _) -> e :: acc
              | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> pows (pows acc a) b
              | _ -> acc in
            let base = List.fold_left (fun c pw ->
              let c = Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 pw) (Sysc_prove.pconst 1)) in
              match pw with
              | Pow (_, x) ->
                  Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 pw)
                                         (Sysc_prove.padd (Sysc_prove.poly c0 x) (Sysc_prove.pconst 1)))
              | _ -> c)
              base (List.sort_uniq compare (pows (pows [] ex) sx)) in
            ctx := List.fold_left (fun c x -> match fold x with
              | Var y when List.mem y shift -> c
              | Sub (Lit 1, Var y) when List.mem y zero -> c
              | _ -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (sub x)) (Sysc_prove.pconst 1))) base xs;
            Fun.protect ~finally:(fun () -> ctx := saved) (fun () ->
              Sysc_lin.geq sx ex || Sysc_prove.geq ~ctx:!ctx sx ex
              || (Sys.getenv_opt "SYSC_C5_STRONG" <> Some "off" && (Sysc_prove.strong := true;
                  Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> Sysc_prove.geq ~ctx:!ctx sx ex))))))
    || timed_try 3 (fun () -> (* the end with its presences at 1 and the start with its presences at 0: a stronger,
          often linear goal when the presences only make the prover split too deep *)
       (let (ex, pe) = e and (sx, ps) = s in
        let ex' = fold (bound_presences ~upper:true ex) and sx' = fold (bound_presences ~upper:false sx) in
        (ex' <> fold ex || sx' <> fold sx)
        && (Sysc_lin.geq sx' ex' || Sysc_prove.geq ~ctx:!ctx sx' ex'
            || (not (fold pe = Lit 1 && fold ps = Lit 1)
                && Sysc_prove.equal ~ctx:!ctx (Mul (Mul (pe, ps), Sub (ex', sx'))) (Lit 0))))) in
  let before (a : extent) (b : extent) : bool =
    List.for_all (fun e -> List.for_all (fun s -> le e s) b.starts) a.ends in
  (* SYSC_C5_SEARCH=listing.sysprog: for a separation not proved, a search for a valuation that
     breaks it, at the listing's witness: every loop index drawn inside its range (outer loops
     first), the unit's other variables drawn small, and only valuations meeting the carried
     requires and the loop ranges kept; tables read with their listed entries.  A hit is a
     valuation where the two extents (hulls) overlap: a real overlap, or a hull too coarse;
     no hit shows nothing. *)
  let search (holds_at : (string -> int) -> bool option) : string =
    match c5_witness () with
    | None -> ""
    | Some w ->
        let loops = List.rev (List.filter_map (function (Var v, lo) -> Some (v, lo) | _ -> None) !src) in
        let his = List.filter_map (function (hi, Add (Var v, Lit 1)) -> Some (v, hi) | _ -> None) !src in
        let rng = Random.State.make [| Hashtbl.hash where; List.length !src |] in
        let admitted = ref 0 and hit = ref None in
        (* at most 400 valuations and about two seconds per separation *)
        let t0 = Unix.gettimeofday () in
        for trial = 1 to 400 do
          if !hit = None && Unix.gettimeofday () -. t0 < 2.0 then begin
            let memo = Hashtbl.create 16 and visiting = Hashtbl.create 8 in
            let rec env x =
              match Hashtbl.find_opt memo x with
              | Some v -> v
              | None when Hashtbl.mem visiting x ->
                  if Sys.getenv_opt "SYSC_C5_SEARCH_DEBUG" = Some "1" && trial <= 3 then
                    Printf.eprintf "[c5 search] %s: %s's bound reads itself\n%!" where x;
                  raise Exit     (* a bound that reads itself *)
              | None ->
                  Hashtbl.replace visiting x ();
                  let v = match List.assoc_opt x w with
                    | Some v -> v
                    | None ->
                        (match String.index_opt x '[' with
                         | Some i when Hashtbl.mem S.listing_tables (String.sub x 0 i) ->
                             let t = Hashtbl.find S.listing_tables (String.sub x 0 i) in
                             let k = int_of_string (String.sub x (i + 1) (String.length x - i - 2)) in
                             if k < Array.length t then t.(k) else 0
                         | _ ->
                             (match List.assoc_opt x loops, List.assoc_opt x his with
                              | Some lo, Some hi ->
                                  let l = Sysc_prove.eval_bounded env lo and h = Sysc_prove.eval_bounded env hi in
                                  if h <= l then begin
                                    if Sys.getenv_opt "SYSC_C5_SEARCH_DEBUG" = Some "1" && trial <= 3 then
                                      Printf.eprintf "[c5 search] %s: loop %s empty: %s = %d, %s = %d\n%!" where x (pp lo) l (pp hi) h;
                                    raise Exit end
                                  else (match trial mod 4 with
                                        | 0 -> l | 1 -> max l (h - 2) | _ -> l + Random.State.int rng (h - l))
                              | _ ->
                                  (* at least every lower bound a fact gives it, plus a little *)
                                  let lbs = List.filter_map (fun (a, b) -> match a with
                                    | Var y when y = x -> (try Some (Sysc_prove.eval_bounded env b) with _ -> None)
                                    | _ -> None) !src in
                                  List.fold_left max 0 lbs
                                  (* each variable small or large independently: a loop bound
                                     n / 2^s needs n large and s small at once *)
                                  + (match Random.State.int rng 3 with
                                     | 0 -> Random.State.int rng 4
                                     | 1 -> Random.State.int rng 64
                                     | _ -> Random.State.int rng 4096))) in
                  Hashtbl.replace memo x v; v in
            let debug = Sys.getenv_opt "SYSC_C5_SEARCH_DEBUG" = Some "1" && trial <= 3 in
            match (try
                     match List.find_opt (fun (a, b) -> Sysc_prove.eval_bounded env a < Sysc_prove.eval_bounded env b) !src with
                     | None -> Some (holds_at env)
                     | Some (a, b) ->
                         if debug then Printf.eprintf "[c5 search] %s: %s >= %s fails\n%!" where (pp a) (pp b);
                         None
                   with e -> (if debug then Printf.eprintf "[c5 search] %s: %s\n%!" where (Printexc.to_string e)); None) with
            | Some (Some false) ->
                incr admitted;
                hit := Some (String.concat ", " (Hashtbl.fold (fun k v acc ->
                  if List.mem_assoc k w || String.contains k '[' then acc else Printf.sprintf "%s=%d" k v :: acc) memo []))
            | Some (Some true) -> incr admitted
            | _ -> ()
          end
        done;
        (match !hit with
         | Some at -> Printf.sprintf " [SEARCH: violated at the witness with %s]" at
         | None -> Printf.sprintf " [search: not violated in %d admitted valuations at the witness]" !admitted) in
  (* the concrete check of `before`: every present end at most every present start *)
  let before_at (env : string -> int) (a : extent) (b : extent) : bool option =
    let ev = Sysc_prove.eval_bounded env in
    let present l = List.filter_map (fun (x, p) -> if ev p >= 1 then Some (ev x) else None) l in
    let ends = present a.ends and starts = present b.starts in
    if ends = [] || starts = [] then None
    else Some (List.for_all (fun e -> List.for_all (fun s -> e <= s) starts) ends) in
  let sure (x : extent) = List.for_all (fun (_, p) -> fold p = Lit 1) (x.starts @ x.ends) in
  (* the first of each (end, presence) by canonical keys, in order (keys computed once each) *)
  let dedup l =
    let seen = Hashtbl.create 16 in
    List.filter (fun (x, p) ->
      let k = (ck x, ck p) in
      if Hashtbl.mem seen k then false else (Hashtbl.replace seen k (); true)) l in
  let join (a : extent) (b : extent) = { starts = dedup (a.starts @ b.starts); ends = dedup (a.ends @ b.ends) } in
  (* Of the ends that differ by a literal at every valuation and have the same presence, only the
     largest bounds the others (both are present together, the others never later); of such
     starts only the smallest.  A trip comparison of every end with every next start then
     compares the bounding ones only (a loop body of a lookup has hundreds of each). *)
  let prune (x : extent) : extent =
    let pick better l =
      let best = Hashtbl.create 16 and order = ref [] in
      List.iter (fun (e, p) ->
        let terms, c = Sysc_lin.exact (fold e) in
        let k = (ck p, List.sort compare terms) in
        match Hashtbl.find_opt best k with
        | None -> Hashtbl.replace best k (c, (e, p)); order := k :: !order
        | Some (c0, _) -> if better c c0 then Hashtbl.replace best k (c, (e, p))) l;
      List.rev_map (fun k -> snd (Hashtbl.find best k)) !order in
    { starts = pick (fun c c0 -> c < c0) x.starts; ends = pick (fun c c0 -> c > c0) x.ends } in
  let join_all (xs : extent list) =
    { starts = dedup (List.concat_map (fun x -> x.starts) xs); ends = dedup (List.concat_map (fun x -> x.ends) xs) } in
  let band (b : idx) (n : idx) = { starts = [ (fold b, Lit 1) ]; ends = [ (fold (Add (b, n)), Lit 1) ] } in
  let show l = String.concat " | " (List.map (fun (e, _) -> pp (fold e)) l) in
  let rec go (p : prog) : extent = match p with
    | Skip | Def _ | IDef _ -> nothing
    | Op (ReqA (b, n, _)) -> band b n
    | Op (Magic (_, _, (QA first :: _ as work))) -> band first (Lit (List.length work))
    | Op _ -> nothing
    | Call (n, args) ->
        if n = Sysc_expand.round_data || n = Sysc_expand.round_port then
          (match args with
           | [ _; abase; _ ] -> band abase (Lit helper_width)
           | _ -> rep.c5_open <- (where ^ ": a round-helper call without three arguments") :: rep.c5_open; nothing)
        else if framed n then begin
          let k = List.length args in
          match width_of n with
          | Some w when k >= 3 ->
              let frame = List.nth args (k - 3) in
              let fs = formals_of n in
              let w = if List.length fs = k then fold (subst_idx (List.combine fs args) w) else w in
              band frame w
          | _ -> rep.c5_open <- Printf.sprintf "%s: the call of `%s` has no declared ancilla width" where n :: rep.c5_open; nothing
        end else nothing
    | Guard (_, b) -> go b
    | Cases (sel, alts) ->
        (* an arm allocates only where the dispatch selects it: its extent weighted by that
           condition (a recursion's step and base case are told apart) *)
        let arm_presence j = match fold sel, j with
          | Sub (Lit 1, Sub (Lit 1, x)), 1 -> Sub (Lit 1, Sub (Lit 1, x))
          | Sub (Lit 1, Sub (Lit 1, x)), 0 -> Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x)))
          | _ -> Qec_ast.idx_equal sel (Lit j) in
        (* one join of all arms (the same first occurrences, in order, as joining them one by one) *)
        join_all (List.map (fun (j, b) ->
          let x = go b in
          let w = arm_presence j in
          let weigh l = List.map (fun (e, p) -> (e, fold (Mul (w, p)))) l in
          { starts = weigh x.starts; ends = weigh x.ends }) alts)
    | For (v, lo, hi, b) ->
        let x = prune (inside v lo hi (fun () -> go b)) in
        if x.starts = [] then nothing
        else begin
          let at k e = fold (subst_idx [ (v, k) ] e) in
          let count = fold (Sub (hi, lo)) in
          if at_most_one lo hi then
            { starts = List.map (fun (s, p) -> (at lo s, fold (Mul (count, at lo p)))) x.starts
            ; ends = List.map (fun (e, p) -> (at lo e, fold (Mul (count, at lo p)))) x.ends }
          else begin
            let next = Add (Var v, Lit 1) in
            site := 0;
            let ok = inside v lo hi (fun () ->
              List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                le (e, pe) (at next s, at next ps)) x.starts) x.ends)
              (* counted from zero: v = v' + lo with 0 <= v' < hi - lo (a change of variable
                 over the naturals), so that `v - lo` and its kin are exact *)
              || (fold lo <> Lit 0 && not (Gexpr.mentions v lo) &&
                  (let sh e = fold (subst_idx [ (v, Add (Var v, lo)) ] e) in
                   inside v (Lit 0) (fold (Sub (hi, lo))) (fun () ->
                     List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                       le (sh e, sh pe) (sh (at next s), sh (at next ps))) x.starts) x.ends))) in
            if ok then rep.separations <- rep.separations + 1
            else begin
              if Sys.getenv_opt "SYSC_C5_TRACE" = Some "1" then begin
                Sysc_prove.tracing := true;
                ignore (inside v lo hi (fun () ->
                  List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                    le (e, pe) (at next s, at next ps)) x.starts) x.ends));
                Sysc_prove.tracing := false
              end;
              let found = inside v lo hi (fun () ->
                search (fun env ->
                  if Sysc_prove.eval_bounded env (Var v) + 1 >= Sysc_prove.eval_bounded env hi then None
                  else before_at env { x with starts = [] ; ends = x.ends }
                      { starts = List.map (fun (s, p) -> (at next s, at next p)) x.starts; ends = [] })) in
              rep.c5_open <- Printf.sprintf "%s: the trips of the loop over `%s` are not proved separated (ends %s; next starts %s)%s"
                  where v (show x.ends) (show (List.map (fun (s, p) -> (at next s, p)) x.starts)) found :: rep.c5_open
            end;
            (* present where the loop has a trip *)
            let some = fold (Sub (Lit 1, Sub (Lit 1, count))) in
            let last = fold (Sub (hi, Lit 1)) in
            { starts = List.map (fun (s, p) -> (at lo s, fold (Mul (some, at lo p)))) x.starts
            ; ends = List.map (fun (e, p) -> (at last e, fold (Mul (some, at last p)))) x.ends }
          end
        end
    | Seq _ ->
        let xs = List.filter (fun x -> x.starts <> []) (List.map go (items p)) in
        (match xs with
         | [] -> nothing
         | [ x ] -> x
         | first :: _ ->
             let rec chain = function
               | a :: (b :: _ as rest) -> before a b && chain rest
               | _ -> true in
             if (site := 1; List.for_all sure xs && chain xs) then begin
               rep.separations <- rep.separations + List.length xs - 1;
               { starts = first.starts; ends = (List.nth xs (List.length xs - 1)).ends }
             end else begin
               let arr = Array.of_list xs in
               let n = Array.length arr in
               if stats then
                 Printf.eprintf "[c5 block] %s: %d items, %d sure, presences: %s\n%!" where n
                   (List.length (List.filter sure xs))
                   (String.concat " ; " (List.map (fun x -> String.concat "," (List.sort_uniq compare
                      (List.map (fun (_, p) -> pp (fold p)) (x.starts @ x.ends)))) xs));
               if n > 600 then
                 rep.c5_open <- Printf.sprintf "%s: a block of %d allocations is not in increasing order" where n :: rep.c5_open
               else
               begin
                 (* through a hub: an item surely present whose every start is at most its every
                    end.  Item i before hub k and hub k before item j put i before j wherever both
                    are present (E_i <= S_k <= E_k <= S_j); one comparison per neighbour instead of
                    one per pair.  A pair not ordered so is compared directly, both ways, as before. *)
                 let hub = Array.map (fun x -> sure x && List.for_all (fun (s, _) ->
                     List.for_all (fun (e, _) -> le (s, Lit 1) (e, Lit 1)) x.ends) x.starts) arr in
                 let memo = Hashtbl.create 64 in
                 let rec ordered i j =
                   match Hashtbl.find_opt memo (i, j) with
                   | Some r -> r
                   | None ->
                       let rec first_hub k = if k >= j then None else if hub.(k) then Some k else first_hub (k + 1) in
                       let r = match first_hub (i + 1) with
                         | Some k -> (ordered i k && ordered k j) || before arr.(i) arr.(j)
                         | None -> before arr.(i) arr.(j) in
                       Hashtbl.replace memo (i, j) r; r in
                 for i = 0 to n - 1 do for j = i + 1 to n - 1 do
                   if (site := 2; ordered i j || before arr.(j) arr.(i)) then rep.separations <- rep.separations + 1
                   else begin
                     if Sys.getenv_opt "SYSC_C5_TRACE" = Some "1" then begin
                       Sysc_prove.tracing := true;
                       ignore (before arr.(i) arr.(j));
                       Sysc_prove.tracing := false
                     end;
                     let a = arr.(i) and b = arr.(j) in
                     let found = search (fun env ->
                       match before_at env a b, before_at env b a with
                       | Some true, _ | _, Some true -> Some true
                       | None, _ | _, None -> None
                       | _ -> Some false) in
                     rep.c5_open <- Printf.sprintf "%s: two allocations are not proved separated: [%s, %s) and [%s, %s)%s" where
                         (show a.starts) (show a.ends) (show b.starts) (show b.ends) found :: rep.c5_open
                   end
                 done done
               end;
               join_all xs
             end) in
  (* `SYSC_C5=off` (a long paper compile): not run, and said so once *)
  (* SYSC_C5_UNITS=a,b (development): only these units are checked *)
  if (match Sys.getenv_opt "SYSC_C5_UNITS" with
      | Some l -> not (List.mem u.uname (String.split_on_char ',' l)) | None -> false) then nothing else
  if Sys.getenv_opt "SYSC_C5" = Some "off" then begin
    if not (List.mem c5_skipped rep.c5_open) then rep.c5_open <- c5_skipped :: rep.c5_open;
    nothing
  end else
  let x = go u.ubody in
  if stats then
    Printf.eprintf "[c5 stats] %s: plain %d (%d ok, %.1f s); strong %d (%d, %.1f s); presences %d (%d, %.1f s); bounded %d (%d, %.1f s)\n%!" where
      st_n.(0) st_ok.(0) st_t.(0) st_n.(1) st_ok.(1) st_t.(1) st_n.(2) st_ok.(2) st_t.(2) st_n.(3) st_ok.(3) st_t.(3);
  (* inside the frame the unit declares *)
  (match width_of u.uname with
   | Some w when framed u.uname || u.uprogram ->
       let origin = if u.uprogram then Lit 0 else Var Sysc_alloc.frame_anc in
       site := 3;
       List.iter (fun s -> if le (origin, Lit 1) s then rep.separations <- rep.separations + 1 else
         rep.c5_open <- Printf.sprintf "%s: an allocation at %s is not proved at or above the frame of the unit" where
             (pp (fold (fst s))) :: rep.c5_open) x.starts;
       site := 4;
       (* the width's factors (a power of two times a sum of parameters) need a product of a
          fact and an atom: the strong facts, whatever SYSC_C5_STRONG says (few comparisons) *)
       let le_width e s = le e s || (Sysc_prove.strong := true;
         Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> attempt () e s)) in
       List.iter (fun e -> if le_width e (fold (Add (origin, w)), Lit 1) then rep.separations <- rep.separations + 1 else begin
         let found = search (fun env ->
           let ev = Sysc_prove.eval_bounded env in
           if ev (snd e) >= 1 then Some (ev (fst e) <= ev (fold (Add (origin, w)))) else None) in
         rep.c5_open <- Printf.sprintf "%s: an allocation ending at %s is not proved inside the declared width %s%s" where
             (pp (fold (fst e))) (pp (fold w)) found :: rep.c5_open end) x.ends
   | _ -> ());
  if stats then begin
    let l = List.sort (fun (a, _, _, _) (b, _, _, _) -> compare b a) !slow in
    Printf.eprintf "[c5 slow] %s: %d comparisons over 0.5 s, %.1f s in all\n%!" where (List.length l)
      (List.fold_left (fun a (t, _, _, _) -> a +. t) 0.0 l);
    List.iteri (fun i (t, k, r, w) -> if i < 8 then
      Printf.eprintf "[c5 slow]   %.1f s attempt %d %s: %s\n%!" t k (if r then "proved" else "failed") w) l
  end;
  if stats then
    Printf.eprintf "[c5 sites] %s: loop trips %d (%.1f s); block in order %d (%.1f s); block pairwise %d (%.1f s); frame start %d (%.1f s); frame end %d (%.1f s); unit extent %d starts, %d ends\n%!" where
      site_n.(0) site_t.(0) site_n.(1) site_t.(1) site_n.(2) site_t.(2) site_n.(3) site_t.(3) site_n.(4) site_t.(4)
      (List.length x.starts) (List.length x.ends);
  x

(* ---- C6, spans (item 3 of the plan): a unit's declared span bounds its execution ----

   Every operation of a unit ends by the unit's declared span: an operation at its time plus
   its duration; a loop's operations in its last trip, the trip-0 end plus (trips - 1) periods;
   a call at its time plus the callee's declared span at the arguments.  Inside an arm `n:` of
   a dispatch `case e:` the fact e = n holds (exactly that arm runs).  Proved for every
   valuation (`Sysc_prove`, the strong attempt second); a loop with a declared step (a trip
   clock) is not compared.

   A self-recursive unit declares its span as a formal its callers pass (`spans rv_span ns`,
   design 4.6).  It is checked by induction on a formal its self calls decrease: a closed form
   S of the formals is read off a self call (its span argument, the decreasing formals shifted
   back), and then
   - every call of the unit, its self calls included, passes S at its arguments;
   - every self call passes a value of the decreasing formal below the unit's own;
   - every end of the body, a self call ending at its time plus S at its arguments, is at most
     S at the formals.
   So at every rank the execution lasts at most S, which is what each caller passes.  S is a
   candidate only: the three checks decide. *)

type span_report = { mutable span_proved : int; mutable span_not_compared : int; mutable span_open : string list }

(* A bound written as a choice: summands weighted by the presence [X >= 1] (sum A) or by its
   complement [1 - X >= 1] (sum B), with X = B - A, is A when B > A and B otherwise: min(A, B).
   (How the .qec writes `min`; Sysc_lin.choice reads two summands, this any number.) *)
let min_arms (e : idx) : (idx * idx) option =
  let rec summands e = match e with Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let classify t =
    let pres = function
      | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Some (x, false)
      | Sub (Lit 1, Sub (Lit 1, x)) -> Some (x, true)
      | _ -> None in
    match t with
    | Mul (c, p) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
    | Mul (p, c) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
    | p -> Option.map (fun (x, s) -> (x, s, Lit 1)) (pres p) in
  let ts = List.map classify (summands (fold e)) in
  if List.exists Option.is_none ts then None else
  match List.map Option.get ts with
  | [] -> None
  | ((x0, _, _) :: _) as ts ->
      if not (List.for_all (fun (x, _, _) -> ck x = ck x0) ts) then None else
      let sum s = List.fold_left (fun acc (_, s', c) -> if s' = s then fold (Add (acc, c)) else acc) (Lit 0) ts in
      let a = sum true and b = sum false in
      if Sysc_prove.equal x0 (Sub (b, a)) then Some (a, b) else None

(* [nondecreasing v e]: at every valuation of the other variables, `e` does not decrease when `v`
   grows.  Values are naturals: sums, products, the left of a truncated subtraction, a numerator,
   a base under a fixed exponent, an exponent over a literal base >= 1, the bound of a prefix
   maximum, and the bound and the terms of a sum all keep the order. *)
let rec nondecreasing (v : string) (e : Gexpr.expr) : bool =
  let open Gexpr in
  not (mentions v e) ||
  match e with
  | Lit _ | Var _ -> true
  | Add (a, b) | Mul (a, b) -> nondecreasing v a && nondecreasing v b
  | Sub (a, b) | Div (a, b) -> nondecreasing v a && not (mentions v b)
  | Pow (a, b) ->
      (not (mentions v b) && nondecreasing v a)
      || (match a with Lit k -> k >= 1 && nondecreasing v b | _ -> false)
  | TableMax (_, x) -> nondecreasing v x
  | Sum (w, n, b) -> nondecreasing v n && (w = v || nondecreasing v b)
  | Mod _ | Arr _ | IfLt _ | RecBand _ -> false

(* The end and the step as one template T at two arguments: the end reads the loop index only
   through one subterm J (end = T(J)), the step is T(K) for the K found where the step differs
   from T's argument, T never decreases in its argument (`nondecreasing`), and J <= K is proved;
   then end = T(J) <= T(K) = step (Lean `Monotone.nondecreasing_sound`, T's argument as the
   variable).  J is tried among the subterms of the end that read the index, largest first. *)
(* 0 / x and 0 mod x are 0 for every natural x (`NExpr.eval`: a / 0 = 0, a % 0 = a) *)
let rec zero_quotients (a : idx) : idx = match a with
  | Div (Lit 0, _) | Mod (Lit 0, _) -> Lit 0
  | Add (a1, a2) -> fold (Add (zero_quotients a1, zero_quotients a2))
  | Sub (a1, a2) -> fold (Sub (zero_quotients a1, zero_quotients a2))
  | Mul (a1, a2) -> fold (Mul (zero_quotients a1, zero_quotients a2))
  | Div (a1, a2) -> fold (Div (zero_quotients a1, zero_quotients a2))
  | Mod (a1, a2) -> fold (Mod (zero_quotients a1, zero_quotients a2))
  | _ -> a

let template_fit (v : string) (e : idx) (per : idx) (le_ : idx -> idx -> bool) : bool =
  let x = "rv_tmpl" in
  let rec subterms acc a =
    let acc = if Gexpr.mentions v a then a :: acc else acc in
    match a with
    | Add (a1, a2) | Sub (a1, a2) | Mul (a1, a2) | Div (a1, a2) | Mod (a1, a2) | Pow (a1, a2) ->
        subterms (subterms acc a1) a2
    | TableMax (_, a1) -> subterms acc a1
    | Sum (_, n1, b1) -> subterms (subterms acc n1) b1
    | _ -> acc in
  let rec size a = match a with
    | Add (a1, a2) | Sub (a1, a2) | Mul (a1, a2) | Div (a1, a2) | Mod (a1, a2) | Pow (a1, a2) -> 1 + size a1 + size a2
    | TableMax (_, a1) -> 1 + size a1
    | Sum (_, n1, b1) -> 1 + size n1 + size b1
    | _ -> 1 in
  let cands = List.sort_uniq (fun a b -> compare (size b, ck a) (size a, ck b))
      (List.filter (fun a -> not (a == e) && (match a with Var _ -> false | _ -> true)) (subterms [] e)) in
  List.exists (fun j ->
    let rec put a = if Gexpr.equal_shared a j then Var x else match a with
      | Add (a1, a2) -> Add (put a1, put a2) | Sub (a1, a2) -> Sub (put a1, put a2)
      | Mul (a1, a2) -> Mul (put a1, put a2) | Div (a1, a2) -> Div (put a1, put a2)
      | Mod (a1, a2) -> Mod (put a1, put a2) | Pow (a1, a2) -> Pow (put a1, put a2)
      | TableMax (n, a1) -> TableMax (n, put a1)
      | Sum (w, n1, b1) -> Sum (w, put n1, put b1)
      | _ -> a in
    let t = put e in
    let tr = Sys.getenv_opt "SYSC_TEMPLATE_TRACE" = Some "1" in
    if tr then Printf.eprintf "[tmpl] J=%s: T reads v %b, nondecreasing %b\n%!" (pp j) (Gexpr.mentions v t) (nondecreasing x t);
    not (Gexpr.mentions v t) && nondecreasing x t &&
    (* K: what the step has where T has its argument, the same at every place *)
    (let k = ref None and ok = ref true in
     let rec walk a b =
       if !ok then match a, b with
         | Var y, _ when y = x ->
             (match !k with
              | None -> k := Some b
              | Some k0 -> if not (Gexpr.equal_shared k0 b) then ok := false)
         | Add (a1, a2), Add (b1, b2) | Sub (a1, a2), Sub (b1, b2) | Mul (a1, a2), Mul (b1, b2)
         | Div (a1, a2), Div (b1, b2) | Mod (a1, a2), Mod (b1, b2) | Pow (a1, a2), Pow (b1, b2) ->
             walk a1 b1; walk a2 b2
         | TableMax (n, a1), TableMax (m, b1) when n = m -> walk a1 b1
         | Sum (w, n1, b1), Sum (w', n2, b2) when w = w' -> walk n1 n2; walk b1 b2
         | _ -> if not (Gexpr.equal_shared a b) then ok := false in
     walk t per;
     if tr then Printf.eprintf "[tmpl]   step matches %b, K=%s\n%!" !ok (match !k with Some k -> pp k | None -> "-");
     !ok && (match !k with
             | Some k -> not (Gexpr.mentions v k) && (let r = le_ j (zero_quotients k) in if tr then Printf.eprintf "[tmpl]   J <= K %b\n%!" r; r)
             | None -> false))) (List.filteri (fun i _ -> i < 24) cands)

let span_formal = "rv_span"

(* SYSC_SPAN_TRACE=<unit> (or `*`): each obligation of that unit and why a scope is not compared *)
let span_tracing (name : string) =
  match Sys.getenv_opt "SYSC_SPAN_TRACE" with Some u -> u = name || u = "*" | None -> false

let c6_span ~(dur : S.op -> int) ~(span_of : string -> idx list -> idx option)
    ?(at_call : string -> idx list -> Sysc_prove.ctx -> unit = fun _ _ _ -> ())
    ?(check_ends = true) (rep : span_report) (name : string) (span : idx) (body : S.prog) : unit =
  let c0 = Sysc_prove.empty () in
  let ctx = ref c0 in
  (* inside an arm where a variable x >= 1, x is read as x + 1 over the naturals (the same
     valuations), so that `x - 1` is exact and `2^(x - 1)` a power the prover relates to 2^x;
     where x <= 0, x is 0 *)
  let shifted : (string * idx) list ref = ref [] in
  let holds (k : unit -> bool) =
    k () || (Sysc_prove.strong := true; Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) k) in
  let with_arm (sel : idx) (n : int) (k : unit -> 'a) : 'a =
    let saved = !ctx in
    let p = Sysc_prove.psub (Sysc_prove.poly c0 sel) (Sysc_prove.pconst n) in
    let c = Sysc_prove.extend (Sysc_prove.extend saved p) (Sysc_prove.pneg p) in
    (* a presence `1 - (1 - x)` (how the `.qec` writes x >= 1): arm 1 gives x >= 1, arm 0 x <= 0 *)
    let c = match fold sel, n with
      | Sub (Lit 1, Sub (Lit 1, x)), 1 ->
          Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.pconst 1))
      | Sub (Lit 1, Sub (Lit 1, x)), 0 -> Sysc_prove.extend c (Sysc_prove.pneg (Sysc_prove.poly c0 x))
      | _ -> c in
    let saved_shift = !shifted in
    (match fold sel, n with
     | Sub (Lit 1, Sub (Lit 1, Var x)), 1 when not (List.mem_assoc x !shifted) ->
         shifted := (x, Add (Var x, Lit 1)) :: !shifted
     | Sub (Lit 1, Sub (Lit 1, Var x)), 0 when not (List.mem_assoc x !shifted) ->
         shifted := (x, Lit 0) :: !shifted
     | _ -> ());
    ctx := c;
    Fun.protect ~finally:(fun () -> ctx := saved; shifted := saved_shift) k in
  let trace m = if span_tracing name then Printf.eprintf "[span] %s: %s\n%!" name m in
  (* the trip clocks met while the ends of a scope are taken: each trip must fit its step *)
  let fits : (string * idx * idx * idx * idx * S.prog * idx list * string list) list ref = ref [] in
  let rec ends (binders : string list) (p : S.prog) : idx list option =
    let free e = not (List.exists (fun b -> List.mem b binders) (Sysc_ir.expr_vars e)) in
    let join a b = match a, b with Some x, Some y -> Some (x @ y) | _ -> None in
    match p with
    | S.Skip -> Some []
    (* a time that reads an enclosing loop's index (a trip whose statements follow a variable
       length one) is bounded by that loop, over its range, with every other end *)
    | S.Op o -> Some [ fold (Add (o.S.at, Lit (dur o))) ]
    | S.Seq _ -> List.fold_left (fun acc it -> join acc (ends binders it)) (Some []) (s_items p)
    | S.ForRange (v, lo, hi, per, b) ->
        (* one trip at most: the period plays no part *)
        let per = if Sysc_ir.at_most_one lo hi then Lit 0 else per in
        if S.declared_step v per && free lo && free hi then
          (* a declared trip clock: trip v's times are offset by the sum C(v) of the steps before
             it.  With every trip ending by B + its step, for a base B free of v, trip v ends by
             B + C(v + 1), so the loop ends by B + the sum of all its steps; B is the time its
             body starts at (a loop after other work starts there), any B being sound.  A trip's
             times may depend on v (they follow the trip's own variable-length statements): only
             the fit, which holds lo <= v <= hi - 1, reads them *)
          (match ends binders b with
           | Some l ->
               let rec first_start (p : S.prog) : idx option = match p with
                 | S.Op o -> Some o.S.at
                 | S.Call (_, _, at) -> Some at
                 | S.Seq _ -> (match List.filter (fun x -> x <> S.Skip) (s_items p) with
                     | x :: _ -> first_start x | [] -> None)
                 | S.ForRange (_, _, _, _, x) | S.Guard (_, x) -> first_start x
                 | _ -> None in
               let base = match first_start b with
                 | Some t when free t && not (List.mem v (Sysc_ir.expr_vars t)) -> fold t
                 | _ -> Lit 0 in
               fits := (v, lo, hi, per, base, b, l, binders) :: !fits;
               let u = Printf.sprintf "rv_spanstep%d" (List.length binders) in
               Some [ fold (Add (base, Sum (u, Sub (hi, lo), Gexpr.subst_idx [ (v, Add (lo, Var u)) ] per))) ]
           | None -> None)
        else
        if S.declared_step v per || not (free per) then (trace ("a loop over " ^ v ^ " with a moving period"); None) else
        (match ends (v :: binders) b with
         | Some l ->
             (* the trip count, or an upper bound of it: a minimum in the bound is at most its
                shorter arm (as P6 bounds a period), so a count like min(g, u + 1) stays
                bounded by g when an enclosing loop over u is bounded *)
             let count = match min_arms hi with
               | Some (a, b) ->
                   (* an arm free of the enclosing indices, so that their loops bound it *)
                   let free_of e = not (List.exists (fun x -> List.mem x binders) (Sysc_ir.expr_vars e)) in
                   if free_of a then fold (Sub (a, lo)) else if free_of b then fold (Sub (b, lo))
                   else Sysc_schedule.count_bound lo hi
               | None -> Sysc_schedule.count_bound lo hi in
             let some = Sub (Lit 1, Sub (Lit 1, count)) in
             let tail = Mul (Sub (count, Lit 1), per) in
             (* an end that still depends on the index (an inner loop's trip count) is bounded
                over the range, as P5 bounds a trip's width; an empty loop ends nothing *)
             let bounded e =
               if not (List.mem v (Sysc_ir.expr_vars e)) then Some e
               else
               (* a presence `1 - (1 - x)` or a remainder `x % k` of the index, where a larger
                  value only makes the end later (not under the subtracted side of a truncated
                  subtraction), is at most 1 or k - 1; on the subtracted side, at least 0 *)
               let mentions_v e = List.mem v (Sysc_ir.expr_vars e) in
               let rec up pos e = match e with
                 (* a minimum written with presences is at most an arm free of the index *)
                 | Add _ when pos && mentions_v e
                              && (match min_arms e with Some (a, b) -> not (mentions_v a) || not (mentions_v b) | None -> false) ->
                     (match min_arms e with
                      | Some (a, b) -> if not (mentions_v a) then a else b
                      | None -> e)
                 | Sub (Lit 1, Sub (Lit 1, x)) when List.mem v (Sysc_ir.expr_vars x) ->
                     (* at most the presence of x's largest value over the range (an inner loop
                        empty at every trip stays empty), else 1 *)
                     if not pos then Lit 0
                     else (match Gexpr.bound_over ~v ~lo ~hi x with
                       | Some b when not (List.mem v (Sysc_ir.expr_vars b)) -> Sub (Lit 1, Sub (Lit 1, b))
                       | _ -> Lit 1)
                 | Mod (x, Lit k) when k > 0 && List.mem v (Sysc_ir.expr_vars x) -> Lit (if pos then k - 1 else 0)
                 | Add (a, b) -> Add (up pos a, up pos b)
                 | Mul (a, b) -> Mul (up pos a, up pos b)
                 | Sub (a, b) -> Sub (up pos a, up (not pos) b)
                 | e -> e in
               let e = fold (up true e) in
               if not (List.mem v (Sysc_ir.expr_vars e)) then Some e
               else match Gexpr.bound_over ~v ~lo ~hi e with
                 | Some b when not (List.mem v (Sysc_ir.expr_vars b)) -> Some (fold b)
                 | _ ->
                     if span_tracing name then
                       Printf.eprintf "[span] %s: an end not bounded over %s: %s\n%!" name v (pp e);
                     None in
             let l = List.map bounded l in
             if List.exists (fun x -> x = None) l then None
             else Some (List.map (fun e -> fold (Mul (some, Add (Option.get e, tail)))) l)
         | None -> None)
    | S.Guard (_, b) -> ends binders b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> join acc (ends binders b)) (Some []) arms
    | S.Call (n, args, at) ->
        (match span_of n args with Some s -> Some [ fold (Add (at, s)) ] | None -> trace ("a call of " ^ n ^ " without a span"); None) in
  let rec calls (p : S.prog) = match p with
    | S.Call (n, args, _) -> at_call n args !ctx
    | S.Seq _ -> List.iter calls (s_items p)
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> calls b
    | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> calls b)) arms
    | _ -> () in
  calls body;
  if check_ends then begin
  (* scope by scope, so that one loop that is not compared leaves the rest compared; a
     dispatch arm by arm, under its fact *)
  let rec go (binders : string list) (p : S.prog) =
    match p with
    | S.Seq _ -> List.iter (go binders) (s_items p)
    | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> go binders b)) arms
    | _ ->
        fits := [];
        match ends binders p with
        | Some l ->
            (* every trip of a clocked loop within its step: by the listing tables when the
               body dispatches on a table read at the step's own position (each arm's end
               literal), else by the prover with lo <= v <= hi - 1 *)
            List.iter (fun (v, lo, hi, per, base, b, l, bs) ->
              let table_rule = match fold per, List.filter (fun x -> x <> S.Skip) (s_items b), fold base with
                | Arr (t, pos), [ S.Case (Arr (c, pos'), arms) ], Lit b0
                  when fold pos = fold pos' && Hashtbl.mem S.listing_tables t && Hashtbl.mem S.listing_tables c ->
                    let arm_end (_, ab) = match ends (v :: bs) ab with
                      | Some es -> List.fold_left (fun acc e -> match acc, fold e with
                          | Some m, Lit k -> Some (max m k) | _ -> None) (Some 0) es
                      | None -> None in
                    let ae = List.map (fun (n, ab) -> (n, arm_end (n, ab))) arms in
                    if List.exists (fun (_, x) -> x = None) ae then None
                    else begin
                      let steps = Hashtbl.find S.listing_tables t and codes = Hashtbl.find S.listing_tables c in
                      let bad = ref None in
                      Array.iteri (fun i code ->
                        let need = match List.assoc_opt code ae with Some (Some k) -> k | _ -> 0 in
                        if !bad = None && (i >= Array.length steps || b0 + steps.(i) < need) then bad := Some i) codes;
                      Some !bad
                    end
                | _ -> None in
              if span_tracing name then
                Printf.eprintf "[span] %s: trip clock over %s: %s\n%!" name v
                  (match table_rule with Some None -> "fits by the tables" | Some (Some i) -> Printf.sprintf "table position %d too short" i
                                       | None -> Printf.sprintf "%d trip ends against the step" (List.length l));
              match table_rule with
              | Some None -> rep.span_proved <- rep.span_proved + 1
              | Some (Some i) ->
                  rep.span_open <- Printf.sprintf "%s: the trip clock of the loop over `%s` is below a trip's end at table position %d"
                      name v i :: rep.span_open
              | None ->
                  let saved = !ctx in
                  let pv = Sysc_prove.poly c0 (Var v) in
                  ctx := Sysc_prove.extend (Sysc_prove.extend saved (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
                      (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1));
                  Fun.protect ~finally:(fun () -> ctx := saved) (fun () ->
                    let per = fold (Add (base, per)) in
                    List.iter (fun e ->
                      k6_where := Printf.sprintf "spans %s: a trip of the loop over %s" name v;
                      let ok = holds (fun () -> Sysc_prove.geq ~ctx:!ctx per e)
                        (* an end that never decreases in the loop index is at most its value at
                           the last trip, `hi - 1` (the context holds `lo <= v < hi`) *)
                        || (nondecreasing v e && not (Gexpr.mentions v hi)
                            && holds (fun () -> Sysc_prove.geq ~ctx:!ctx per
                                         (fold (Gexpr.subst_idx [ (v, Sub (hi, Lit 1)) ] e))))
                        || template_fit v (fold e) per (fun j k -> holds (fun () -> Sysc_prove.geq ~ctx:!ctx k j)) in
                      if span_tracing name then
                        Printf.eprintf "[span] %s: trip of %s: %s <= step %s: %b\n%!" name v (pp (fold e)) (pp (fold per)) ok;
                      if ok then rep.span_proved <- rep.span_proved + 1
                      else rep.span_open <- Printf.sprintf "%s: a trip of the loop over `%s` ends at %s, not proved within its step %s"
                          name v (pp (fold e)) (pp (fold per)) :: rep.span_open) l)) !fits;
            let read e = if !shifted = [] then e else fold (Gexpr.subst_idx !shifted e) in
            let span = read span in
            let check_end e =
              let c = if !shifted = [] then !ctx else c0 in
              let attempt c e = (c == c0 && Sysc_lin.geq span e)
                       || holds (fun () -> if c == c0 then Sysc_prove.geq span e else Sysc_prove.geq ~ctx:c span e) in
              (* p * x with p = [y >= 1] is 0 where y = 0 and x elsewhere: x within the span under
                 the fact y >= 1, when the prover splits too deep with the presence inside *)
              let rec strip facts e = match e with
                | Mul (Sub (Lit 1, Sub (Lit 1, y)), x) | Mul (x, Sub (Lit 1, Sub (Lit 1, y))) -> strip (y :: facts) x
                | e -> (facts, e) in
              let ok = attempt c e
                       || (match strip [] (fold e) with
                           | [], _ -> false
                           | ys, x ->
                               attempt c x
                               || (let vars = List.filter_map (function Var y -> Some y | _ -> None) ys in
                                   (* y >= 1 for a variable y: y read as y + 1 (the same valuations) *)
                                   let sh = List.map (fun y -> (y, Add (Var y, Lit 1))) vars in
                                   let x' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sh x))
                                   and span' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sh span)) in
                                   let c' = List.fold_left (fun c y -> match y with
                                     | Var _ -> c
                                     | y -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 y) (Sysc_prove.pconst 1))) c ys in
                                   (c' == c0 && Sysc_lin.geq span' x')
                                   || holds (fun () -> Sysc_prove.geq ~ctx:c' span' x')))
                       || (* a case split on the variables under presences, y = 0 or y >= 1 (read as
                             y + 1): exhaustive over the naturals, and each `y - 1` exact in its case *)
                          (let rec pvars acc e = match e with
                             | Sub (Lit 1, Sub (Lit 1, Var y)) -> if List.mem y acc then acc else y :: acc
                             | Add (a, b) | Mul (a, b) | Sub (a, b) -> pvars (pvars acc a) b
                             | _ -> acc in
                           let ys = List.filteri (fun i _ -> i < 3) (List.rev (pvars [] (fold e))) in
                           ys <> [] &&
                           let rec cases sub = function
                             | [] ->
                                 let e' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sub e))
                                 and span' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sub span)) in
                                 (c == c0 && Sysc_lin.geq span' e')
                                 || holds (fun () -> if c == c0 then Sysc_prove.geq span' e' else Sysc_prove.geq ~ctx:c span' e')
                             | y :: rest ->
                                 cases ((y, Lit 0) :: sub) rest && cases ((y, Add (Var y, Lit 1)) :: sub) rest in
                           cases [] ys) in
              if span_tracing name then
                Printf.eprintf "[span] %s: %s <= %s: %b\n%!" name (pp (fold e)) (pp (fold span)) ok;
              ok in
            (* ends that differ by a literal at every valuation: the largest within the span puts
               every other within it; an end of a group whose largest is not proved is compared
               on its own, as before *)
            let ends = List.map read l in
            k6_where := Printf.sprintf "spans %s: %d ends against the span" name (List.length ends);
            let groups = Hashtbl.create 16 and order = ref [] in
            List.iter (fun e ->
              let terms, c = exact_of e in
              let k = List.sort compare terms in
              match Hashtbl.find_opt groups k with
              | None -> Hashtbl.replace groups k (c, e, [ e ]); order := k :: !order
              | Some (c0, e0, members) ->
                  Hashtbl.replace groups k (if c > c0 then (c, e, e :: members) else (c0, e0, e :: members))) ends;
            List.iter (fun k ->
              let _, top, members = Hashtbl.find groups k in
              let members = List.rev members in
              if List.length members > 1 && check_end top then
                rep.span_proved <- rep.span_proved + List.length members
              else
                List.iter (fun e ->
                  if check_end e then rep.span_proved <- rep.span_proved + 1
                  else rep.span_open <- Printf.sprintf "%s: an operation ending at %s is not proved within the declared span %s"
                      name (pp (fold e)) (pp (fold span)) :: rep.span_open) members) (List.rev !order)
        | None ->
            if span_tracing name then
              Printf.eprintf "[span] %s: not compared: %s\n%!" name (match p with
                | S.ForRange (v, lo, hi, per, _) -> Printf.sprintf "for %s <= %s < %s every %s" (pp lo) v (pp hi) (pp per)
                | S.Op o -> "operation at " ^ pp o.S.at
                | S.Call (n, _, at) -> Printf.sprintf "call %s at %s" n (pp at)
                | _ -> "a guard or dispatch");
            rep.span_not_compared <- rep.span_not_compared + 1 in
  go [] body
  end

(* Every unit of a listing.  For a self-recursive unit (its last formal its span), the
   closed form of the comment above. *)
let c6_spans ~(dur : S.op -> int) ?(only : string list option) ?(program : S.prog option)
    (rep : span_report) (gadgets : S.gadget list) : unit =
  let by_name = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace by_name g.S.gname g) gadgets;
  let rec self_calls name (p : S.prog) = match p with
    | S.Call (n, args, _) when n = name -> [ args ]
    | S.Seq _ -> List.concat_map (self_calls name) (s_items p)
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> self_calls name b
    | S.Case (_, arms) -> List.concat_map (fun (_, b) -> self_calls name b) arms
    | _ -> [] in
  let last l = List.nth l (List.length l - 1) in
  (* the closed form and the decreasing formals of a recursive unit; None when no self call
     reads as `f - k` for a formal f, or when the unit declares its span otherwise *)
  let closed : (string, (idx * string list) option) Hashtbl.t = Hashtbl.create 8 in
  List.iter (fun (g : S.gadget) ->
    let fs = g.S.gformals in
    if fs <> [] && last fs = span_formal && g.S.gspan = Var span_formal then
      Hashtbl.replace closed g.S.gname
        (match self_calls g.S.gname g.S.gbody with
         | args :: _ when List.length args = List.length fs ->
             let shifts = List.filter_map (fun (f, a) -> match fold a with
               | Sub (Var f', Lit k) when f' = f && k > 0 -> Some (f, k)
               | _ -> None) (List.combine fs args) in
             if shifts = [] then None
             else
               let back = List.map (fun (f, k) -> (f, Add (Var f, Lit k))) shifts in
               Some (fold (Gexpr.subst_idx back (last args)), List.map fst shifts)
         | _ -> None)) gadgets;
  let s_at name args = match Hashtbl.find_opt closed name, Hashtbl.find_opt by_name name with
    | Some (Some (s, _)), Some g when List.length g.S.gformals = List.length args ->
        Some (fold (Gexpr.subst_idx (List.combine g.S.gformals args) s))
    | _ -> None in
  let holds (k : unit -> bool) =
    k () || (Sysc_prove.strong := true; Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) k) in
  (* the program has no declared span: only the span arguments of its calls are checked *)
  let program_unit = match program with
    | Some body when (match only with None -> true | Some l -> List.mem "program" l) -> [ ("program", body) ]
    | _ -> [] in
  let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1" in
  List.iter (fun (gname, gspan, gbody) ->
    let t0 = Unix.gettimeofday () in
    Fun.protect ~finally:(fun () ->
      let dt = Unix.gettimeofday () -. t0 in
      if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   C6 spans %-22s %8.2f s\n%!" gname dt) @@ fun () ->
    let span_of n args = match Hashtbl.find_opt by_name n with
      | Some c when List.length c.S.gformals = List.length args ->
          Some (fold (Gexpr.subst_idx (List.combine c.S.gformals args) c.S.gspan))
      | _ -> None in
    let at_call n args ctx =
      match Hashtbl.find_opt closed n with
      | None -> ()
      | Some None ->
          rep.span_open <- Printf.sprintf "%s: call `%s`: no closed form of its span is read off its self calls" gname n
                           :: rep.span_open
      | Some (Some (_, dec)) ->
          let callee = Hashtbl.find by_name n in
          (match s_at n args with
           | Some s when holds (fun () -> Sysc_prove.equal ~ctx s (last args)) ->
               rep.span_proved <- rep.span_proved + 1
           | _ -> rep.span_open <- Printf.sprintf "%s: call `%s` passes the span %s, not proved equal to the unit's closed form"
                      gname n (pp (fold (last args))) :: rep.span_open);
          if n = gname then
            List.iter (fun (f, a) ->
              if List.mem f dec then
                if holds (fun () -> Sysc_prove.geq ~ctx (Var f) (Add (a, Lit 1))) then rep.span_proved <- rep.span_proved + 1
                else rep.span_open <- Printf.sprintf "%s: a self call does not provably decrease `%s` (passes %s)"
                         gname f (pp (fold a)) :: rep.span_open)
              (List.combine callee.S.gformals args) in
    let span = match Hashtbl.find_opt closed gname with
      | Some (Some (s, _)) -> s
      | _ -> gspan in
    if gname = "program" then
      c6_span ~dur ~span_of ~at_call ~check_ends:false rep gname span gbody
    else if match only with None -> true | Some l -> List.mem gname l then
      c6_span ~dur ~span_of ~at_call rep gname span gbody) (List.map (fun (g : S.gadget) -> (g.S.gname, g.S.gspan, g.S.gbody)) gadgets
     @ List.map (fun (n, b) -> (n, Lit 0, b)) program_unit)
