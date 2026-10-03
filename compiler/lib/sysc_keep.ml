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

let ck (e : idx) : string = Sysc_lin.canon_key (fold e)
let same (a : idx) (b : idx) : bool = a == b || ck a = ck b || Sysc_prove.equal a b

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
          let form e = Sysc_lin.exact (fold e) in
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
          match Sysc_listing.lit_diff start e with
          | Some d -> Some (d >= 0)
          | None -> if Sysc_prove.geq start e then Some true else None in
        let check (what : string) (starts : idx list) (sig_, lo, hi, write) =
          if hi - lo > 65536 then rep.not_compared <- rep.not_compared + 1 else
          for c = lo to hi - 1 do
            let w, r = Option.value ~default:([], []) (Hashtbl.find_opt cells (sig_, c)) in
            List.iter (fun e -> List.iter (fun start ->
              match after start e with
              | Some true -> rep.ordered <- rep.ordered + 1
              | Some false ->
                  rep.c6_open <- Printf.sprintf "%s: `%s` starts before an earlier operation on %s[%d] ends (at %s, end %s)"
                      where what sig_ c (pp (fold start)) (pp (fold e)) :: rep.c6_open
              | None -> rep.not_compared <- rep.not_compared + 1) starts) (if write then w @ r else w)
          done in
        let record (ends : idx list) (sig_, lo, hi, write) =
          if hi - lo <= 65536 then
            for c = lo to hi - 1 do
              let w, r = Option.value ~default:([], []) (Hashtbl.find_opt cells (sig_, c)) in
              Hashtbl.replace cells (sig_, c)
                (if write then (List.fold_left add_end w ends, r) else (w, List.fold_left add_end r ends))
            done in
        (* A control statement of the listing as one item: the qubits and records its body
           names without a binder of its own, from its first start to its last end; None when
           a time inside depends on a binder or a call hides its footprint. *)
        let rec extent (binders : string list) (x : S.prog)
            : (((string * int * int * bool) * idx * idx) list) option =
          let free e = not (List.exists (fun b -> List.mem b binders) (Sysc_ir.expr_vars e)) in
          let join a b = match a, b with
            | Some x, Some y -> Some (x @ y)
            | _ -> None in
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
                Some (List.map (fun a -> (a, o.S.at, e)) accs)
          | S.Seq _ -> List.fold_left (fun acc it -> join acc (extent binders it)) (Some []) (s_items x)
          | S.ForRange (v, lo, hi, per, b) ->
              if S.declared_step v per || not (free per) then None else
              (match extent (v :: binders) b with
               | Some l ->
                   (* an access of trip 0 at its time; of the last trip, a tail of periods later *)
                   let tail = fold (Mul (Sub (Sub (hi, lo), Lit 1), per)) in
                   Some (List.map (fun (a, st, e) -> (a, st, fold (Add (e, tail)))) l)
               | None -> None)
          | S.Guard (_, b) -> extent binders b
          | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> join acc (extent binders b)) (Some []) arms
          | S.Call _ -> None in
        let lctl = ref (List.rev !lcontrols) in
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
                   (match extent [] x with
                    | Some l ->
                        (* every access first against what came before, then recorded *)
                        List.iter (fun (acc, st, _) -> check "an operation of a loop or guard" [ st ] acc) l;
                        List.iter (fun (acc, _, e) -> record [ e ] acc) l
                    | None -> rep.not_compared <- rep.not_compared + 1);
                   (match it, x with
                    | For (_, _, _, b), S.ForRange (_, _, _, _, lb) | Guard (_, b), S.Guard (_, lb) -> scope b lb
                    | Cases (_, alts), S.Case (_, arms) -> List.iter2 (fun (_, b) (_, lb) -> scope b lb) alts arms
                    | _ -> ())
               | None -> rep.not_compared <- rep.not_compared + 1)
          | _ -> ()) (items asc) in
      scope asc listing

let c6_report = { ordered = 0; not_compared = 0; c6_open = [] }

let rec k6 ~(recursive : string -> bool) (where : string) (asc : prog) (listing : S.prog) : unit =
  k6_scope ~recursive where asc listing;
  let before = List.length c6_report.c6_open in
  c6_order c6_report where asc listing;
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
  let rec take (it : S.prog) = match it with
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
  if !controls <> [] then
    changed "%s: %d loops, guards or dispatches of the allocated program are missing from the listing" where
      (List.length !controls);
  (* every request of the allocated program: as one operation, or as its batches *)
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
  let inside (type a) (v : string) (lo : idx) (hi : idx) (k : unit -> a) : a =
    let saved = !ctx in
    let c0 = Sysc_prove.empty () in
    let pv = Sysc_prove.poly c0 (Var v) in
    ctx := Sysc_prove.extend (Sysc_prove.extend saved (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
        (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1));
    Fun.protect ~finally:(fun () -> ctx := saved) k in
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
  let le (e : idx * idx) (s : idx * idx) : bool =
    attempt () e s
    || (Sysc_prove.strong := true;
        Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> attempt () e s)) in
  let before (a : extent) (b : extent) : bool =
    List.for_all (fun e -> List.for_all (fun s -> le e s) b.starts) a.ends in
  let sure (x : extent) = List.for_all (fun (_, p) -> fold p = Lit 1) (x.starts @ x.ends) in
  let dedup l = List.fold_left (fun acc (x, p) ->
    if List.exists (fun (y, q) -> ck y = ck x && ck p = ck q) acc then acc else acc @ [ (x, p) ]) [] l in
  let join (a : extent) (b : extent) = { starts = dedup (a.starts @ b.starts); ends = dedup (a.ends @ b.ends) } in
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
    | Cases (_, alts) -> List.fold_left (fun acc (_, b) -> join acc (go b)) nothing alts
    | For (v, lo, hi, b) ->
        let x = inside v lo hi (fun () -> go b) in
        if x.starts = [] then nothing
        else begin
          let at k e = fold (subst_idx [ (v, k) ] e) in
          let count = fold (Sub (hi, lo)) in
          if at_most_one lo hi then
            { starts = List.map (fun (s, p) -> (at lo s, fold (Mul (count, at lo p)))) x.starts
            ; ends = List.map (fun (e, p) -> (at lo e, fold (Mul (count, at lo p)))) x.ends }
          else begin
            let next = Add (Var v, Lit 1) in
            let ok = inside v lo hi (fun () ->
              List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                le (e, pe) (at next s, at next ps)) x.starts) x.ends) in
            if ok then rep.separations <- rep.separations + 1
            else
              rep.c5_open <- Printf.sprintf "%s: the trips of the loop over `%s` are not proved separated (ends %s; next starts %s)"
                  where v (show x.ends) (show (List.map (fun (s, p) -> (at next s, p)) x.starts)) :: rep.c5_open;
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
             if List.for_all sure xs && chain xs then begin
               rep.separations <- rep.separations + List.length xs - 1;
               { starts = first.starts; ends = (List.nth xs (List.length xs - 1)).ends }
             end else begin
               let arr = Array.of_list xs in
               let n = Array.length arr in
               if n > 600 then
                 rep.c5_open <- Printf.sprintf "%s: a block of %d allocations is not in increasing order" where n :: rep.c5_open
               else
                 for i = 0 to n - 1 do for j = i + 1 to n - 1 do
                   if before arr.(i) arr.(j) || before arr.(j) arr.(i) then rep.separations <- rep.separations + 1
                   else begin
                     if Sys.getenv_opt "SYSC_C5_TRACE" = Some "1" then begin
                       Sysc_prove.tracing := true;
                       ignore (before arr.(i) arr.(j));
                       Sysc_prove.tracing := false
                     end;
                     rep.c5_open <- Printf.sprintf "%s: two allocations are not proved separated: [%s, %s) and [%s, %s)" where
                         (show arr.(i).starts) (show arr.(i).ends) (show arr.(j).starts) (show arr.(j).ends) :: rep.c5_open
                   end
                 done done;
               List.fold_left join nothing xs
             end) in
  let x = go u.ubody in
  (* inside the frame the unit declares *)
  (match width_of u.uname with
   | Some w when framed u.uname || u.uprogram ->
       let origin = if u.uprogram then Lit 0 else Var Sysc_alloc.frame_anc in
       List.iter (fun s -> if le (origin, Lit 1) s then rep.separations <- rep.separations + 1 else
         rep.c5_open <- Printf.sprintf "%s: an allocation at %s is not proved at or above the frame of the unit" where
             (pp (fold (fst s))) :: rep.c5_open) x.starts;
       List.iter (fun e -> if le e (fold (Add (origin, w)), Lit 1) then rep.separations <- rep.separations + 1 else
         rep.c5_open <- Printf.sprintf "%s: an allocation ending at %s is not proved inside the declared width %s" where
             (pp (fold (fst e))) (pp (fold w)) :: rep.c5_open) x.ends
   | _ -> ());
  x
