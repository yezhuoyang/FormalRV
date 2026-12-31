(* The qubits of a schedule: contexts, numbers under a scope, the sweep over events, and what is unread. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module B = Sysc_box

exception Unknown of string

(* what one call of a gadget, its formals in a box, holds *)
type held = {
  peak : int;
  net : int;
  calls : (string * B.itv list) list (* the calls it makes, each callee box once *);
  lends : (string * int) list (* callee -> the most it holds when it calls it *);
}

(* a loop of a listing, by the node *)
module Loop = Hashtbl.Make (struct
  type t = S.prog

  let equal = ( == )
  let hash = Hashtbl.hash
end)

type ctx = {
  gadgets : (string, S.gadget) Hashtbl.t;
  params : B.env;
      (* background maintenance: a maintained patch of this many qubits per block is charged this
     many measure qubits per block while it is held *)
  patch : (int * int) option; (* how long an operation lasts (None: not known) *)
  hold : S.op -> idx option;
      (* the footprint rule.  false: per instance, the footprint of one called instance (the
     meaning of a gadget's `qubits`).  true: per summarised region, for a VM that measures a
     callee once for a whole loop of calls and adds the lent sites of several trips: a call in
     a loop is also taken over the loop's whole index range, and a lent site whose address
     moves over that range is counted on top of the others *)
  region : bool;
  memo : (string * B.itv list, (held, string) result) Hashtbl.t;
      (* the instances of a gadget that differ only in addresses share one walk (`shared_key`): per
     gadget, which formals are addresses (None: not shared), and what a walk found per box of
     the others *)
  addresses : (string, bool list option) Hashtbl.t;
  shared : (string * B.itv list, held) Hashtbl.t;
      (* per loop walked trip by trip, whether its trips are alike (`trips_alike`): one is walked *)
  alike : bool Loop.t;
      (* SYSC_QUBITS_CHECK=1: an instance that would share a walk is walked too, and so is every trip
     of a loop whose trips are alike; each is compared with the walk it would share *)
  check_shared : bool;
  mutable depth : int;
  mutable order : int;
  (* the statements met, in listing order *)
  (* the loops the walk is inside, each index over its whole range: an inner loop of zero or one trip
     over these is charged its trip, as the VM's compressed walk of a loop body (one trip with the
     index abstract) charges it *)
  mutable ranges : B.env;
      (* the qubits a premise operation holds live beside its sites while it lasts (`spec premise.NAME`'s
     `workspace_qubits`), as the VM's premise rule charges them *)
  premise_workspace : string -> int;
  weights : (string, int) Hashtbl.t (* the statements of a gadget and of all it calls *);
}

let make ?(region = false) ?(premise_workspace = fun (_ : string) -> 0) ~(params : B.env)
    ~(patch : (int * int) option) ~(hold : S.op -> idx option) (gadgets : S.gadget list) : ctx =
  let t = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace t g.S.gname g) gadgets;
  {
    gadgets = t;
    params;
    patch;
    hold;
    region;
    memo = Hashtbl.create 256;
    addresses = Hashtbl.create 64;
    shared = Hashtbl.create 64;
    alike = Loop.create 64;
    check_shared = Sys.getenv_opt "SYSC_QUBITS_CHECK" = Some "1";
    depth = 0;
    order = 0;
    ranges = [];
    premise_workspace;
    weights = Hashtbl.create 64;
  }

(* The statements a body runs through, its callees' included (a unit that calls itself: once). *)
let rec weight (c : ctx) (p : S.prog) : int =
  let total = ref 0 in
  let rec go (work : S.prog list) =
    match work with
    | [] -> ()
    | (S.Skip | S.Op _) :: rest ->
        incr total;
        go rest
    | S.Seq (a, b) :: rest -> go (a :: b :: rest)
    | (S.Guard (_, b) | S.GuardNot (_, b) | S.ForRange (_, _, _, _, b)) :: rest ->
        incr total;
        go (b :: rest)
    | S.Case (_, arms) :: rest ->
        incr total;
        go (List.map snd arms @ rest)
    | S.Call (name, _, _) :: rest ->
        (total :=
           !total + 1
           +
           match (Hashtbl.find_opt c.weights name, Hashtbl.find_opt c.gadgets name) with
           | Some w, _ -> w
           | None, Some g ->
               Hashtbl.replace c.weights name 0;
               let w = weight c g.S.gbody in
               Hashtbl.replace c.weights name w;
               w
           | None, None -> 0);
        go rest
  in
  go [ p ];
  !total

(* An environment with the values already found under it: the times of a body are sums over
   one shared base, evaluated once. *)
type scope = { env : B.env; seen : B.itv PhysNode.t }

let scope (env : B.env) : scope = { env; seen = PhysNode.create 256 }
let value (sc : scope) (e : idx) : B.itv = B.eval_memo sc.seen sc.env e
let upper what sc e = match snd (value sc e) with Some h -> h | None -> raise (Unknown what)
let lower sc e = fst (value sc e)

(* The interval of [e] over [sc], value by value over one variable: interval arithmetic takes
   every occurrence of a variable independently, which loses a count like `f(k) - k`.  When [e]
   reads exactly one variable that is not a point there, of at most `split_limit` values, the
   interval is the hull of [e] at each of them. *)
let split_limit = 4096

let pointwise (sc : scope) (e : idx) : B.itv =
  let ((lo, hi) as whole) = value sc e in
  if hi = Some lo then whole
  else
    let open_vars =
      List.sort_uniq compare
        (List.filter
           (fun x ->
             match List.assoc_opt x sc.env with
             | Some (a, Some b) -> a <> b
             | Some (_, None) -> true
             | None -> false)
           (expr_vars e))
    in
    match open_vars with
    | [ x ] -> (
        match List.assoc x sc.env with
        | a, Some b when b - a < split_limit -> (
            let seen = PhysNode.create 64 in
            let l = ref max_int and h = ref (Some min_int) in
            for v = a to b do
              PhysNode.reset seen;
              let l1, h1 = B.eval_memo seen ((x, B.point v) :: sc.env) e in
              l := min !l l1;
              h := match (!h, h1) with Some p, Some q -> Some (max p q) | _ -> None
            done;
            ( max lo !l,
              match (hi, !h) with
              | Some p, Some q -> Some (min p q)
              | Some p, None | None, Some p -> Some p
              | None, None -> None ))
        | _ -> whole)
    | _ -> whole

(* the qubits of a site list, at most *)
let site_count sc (sites : S.site list) : int =
  List.fold_left
    (fun acc (s : S.site) ->
      match s.S.shi with
      | None -> acc + 1
      | Some hi -> acc + upper "a site range" sc (fold (Add (Sub (hi, s.S.sidx), Lit 1))))
    0 sites

(* An event: its time, the change of the live count, and for a call (or a statement holding
   calls) each callee with what the statement itself holds beside the scope when it calls it. *)
type event = { at : int; order : int; change : int; notes : (string * int) list }

let never = max_int

(* a loop of at most `trip_limit` trips at known positions is laid out trip by trip when that
   walks at most `trip_work` statements *)
let trip_limit = 64
let trip_work = 100_000

(* (peak, net, callee -> the most held when it is called) of events.  Events at one time count
   in the order of their statements in the listing, a statement's releases before its requests:
   the order in which the VM applies them. *)
let sweep (evs : event list) : int * int * (string * int) list =
  let evs =
    List.stable_sort
      (fun a b ->
        if a.at <> b.at then compare a.at b.at
        else if a.order <> b.order then compare a.order b.order
        else compare a.change b.change)
      evs
  in
  let lends = Hashtbl.create 8 in
  let net, peak =
    List.fold_left
      (fun (l, m) e ->
        List.iter
          (fun (name, h) ->
            Hashtbl.replace lends name (max (l + h) (Option.value ~default:0 (Hashtbl.find_opt lends name))))
          e.notes;
        let l = l + e.change in
        (l, max m l))
      (0, 0) evs
  in
  (peak, net, Hashtbl.fold (fun k v acc -> (k, v) :: acc) lends [])

(* What the walk does not read *)

(* The walk below (`events`) reads when a statement runs and how long, how many qubits it
   requests or releases, how wide a workspace is, how many trips a loop makes and which arm a
   selection takes.  It does not read where a site or a record lies.

   [unread c ~terms names body ~also]: per name, whether the walk of [body] reads nothing of it.
   Every occurrence of an unread name is in an address: a site's index, or the base of a record
   band an operation reads or writes, and the width of a site range as the walk evaluates it does
   not mention it.  Any other occurrence makes the name read: a time, a duration (`c.hold`, taken
   here as the walk takes it), a count, a length, a loop's bounds or step, a selector, a guard, an
   argument, an expression of [also].  Every expression `events` evaluates is one of those, so the
   events of [body] are a function of the names that are read.  A change of what `events` reads
   of a statement is a change here.

   [terms]: the stricter reading used across the instances of a gadget.  A name is unread only as
   a term, by itself, of the sum an address is, and at both ends of a range alike; under a
   product, a difference, a quotient, a power or a table index it is read. *)
let unread (c : ctx) ~(terms : bool) ?(also : idx list = []) (names : string list) (body : S.prog) : bool list
    =
  let read = Hashtbl.create 16 in
  let note e = List.iter (fun v -> Hashtbl.replace read v ()) (expr_vars e) in
  let rec summands acc = function Add (a, b) -> summands (summands acc b) a | e -> e :: acc in
  let named = function Var v -> List.mem v names | _ -> false in
  (* an address.  With [terms]: the names that are terms of it, its other terms read *)
  let address e =
    if not terms then []
    else
      let ns, rest = List.partition named (summands [] e) in
      List.iter note rest;
      ns
  in
  let site (s : S.site) =
    match s.S.shi with
    | None -> ignore (address s.S.sidx)
    | Some hi ->
        (* a name the two ends do not carry alike is read; so is the width, as the walk folds it *)
        let low = address s.S.sidx and high = address hi in
        let times f l = List.length (List.filter (( = ) f) l) in
        List.iter (fun f -> if times f low <> times f high then note f) (low @ high);
        note (fold (Add (Sub (hi, s.S.sidx), Lit 1)))
  in
  let band (b : S.rec_band) =
    ignore (address b.S.rbase);
    note b.S.rlen
  in
  let kind = function
    | S.Gate1q _ | S.Gate2q _ | S.Measure _ | S.Route | S.RequestMagic _ | S.PauliFrameUpdate
    | S.PauliFrameTable | S.Premise _ ->
        ()
    | S.DecodeSyndrome n | S.RequestAncilla n | S.ReleaseAncilla n -> note n
    | S.DecodeSyndromeInput (a, b) | S.IdleExtract (a, b) ->
        note a;
        note b
    | S.DecodeSyndromeStreamed (a, b, w) ->
        note a;
        note b;
        note w
    | S.ParityRecord (_, n, mask, bands, bits) ->
        note n;
        note mask;
        note bits;
        List.iter band bands
    | S.PpmRotate { pneg = _; pexp; pmagic; prounds; pbits } ->
        note pexp;
        note pmagic;
        note prounds;
        note pbits
  in
  let rec go (work : S.prog list) =
    match work with
    | [] -> ()
    | S.Skip :: rest -> go rest
    | S.Seq (a, b) :: rest -> go (a :: b :: rest)
    | S.Op o :: rest ->
        note o.S.at;
        Option.iter note (c.hold o);
        kind o.S.kind;
        List.iter site o.S.sites;
        List.iter site o.S.consumes;
        List.iter site o.S.work;
        List.iter band o.S.writes;
        List.iter band o.S.reads;
        go rest
    | (S.Guard (bands, body) | S.GuardNot (bands, body)) :: rest ->
        List.iter
          (fun (b : S.rec_band) ->
            note b.S.rbase;
            note b.S.rlen)
          bands;
        go (body :: rest)
    | S.ForRange (v, lo, hi, per, body) :: rest ->
        (* a name a loop binds again counts as read *)
        note (Var v);
        note lo;
        note hi;
        note per;
        go (body :: rest)
    | S.Case (sel, arms) :: rest ->
        note sel;
        go (List.map snd arms @ rest)
    | S.Call (_, args, at) :: rest ->
        List.iter note args;
        note at;
        go rest
  in
  List.iter note also;
  go [ body ];
  List.map (fun f -> not (Hashtbl.mem read f)) names

(* Instances that differ only in addresses *)

(* A round helper is called at thousands of addresses (GidneyEkera2021: its two at 59,824 boxes,
   5,360 statements each), and every walk of it finds the same numbers.

   Per formal of [g], whether it is an address: the walk of the body does not read it, by the
   stricter reading, and the span does not mention it.  The events of a body with no call at a
   box are then a function of the box's formals that are not addresses, and so are their peak and
   net; its `calls` and `lends` are empty. *)
let address_formals (c : ctx) (g : S.gadget) : bool list =
  unread c ~terms:true ~also:[ g.S.gspan ] g.S.gformals g.S.gbody

(* Trips that differ only in addresses *)

(* A loop of few trips is walked trip by trip, and most such loops repeat one body at a stride of
   addresses (GidneyEkera2021's unary lookup: 27 trips of 90 statements, twenty times, at each of
   its 4,094 instances).  When the walk reads nothing of the binder in the body or in the step,
   every trip has the events of the first, the trips' scopes differing in the binder alone: the
   first is walked, and its region is laid again for the others.  A call in the body is fine: an
   argument that mentions the binder is a read. *)
let trips_alike (c : ctx) (loop : S.prog) (v : string) (per : idx) (body : S.prog) : bool =
  match Loop.find_opt c.alike loop with
  | Some r -> r
  | None ->
      let r = unread c ~terms:false ~also:[ per ] [ v ] body = [ true ] in
      Loop.replace c.alike loop r;
      r

(* The box of the formals of [g] that are not addresses, when the instances of [g] share a walk:
   [g] calls nothing (a caller's `calls` are its callees' boxes, which carry the addresses) and
   has an address among its formals. *)
let shared_key (c : ctx) (g : S.gadget) (box : B.itv list) : (string * B.itv list) option =
  let flags =
    match Hashtbl.find_opt c.addresses g.S.gname with
    | Some f -> f
    | None ->
        let f =
          if S.has_call g.S.gbody then None
          else
            let a = address_formals c g in
            if List.exists Fun.id a then Some a else None
        in
        Hashtbl.replace c.addresses g.S.gname f;
        f
  in
  let rec others flags box =
    match (flags, box) with a :: fl, x :: bl -> if a then others fl bl else x :: others fl bl | _ -> []
  in
  Option.map (fun flags -> (g.S.gname, others flags box)) flags

(* The events of a scheduled body over [sc], each holder from the earliest it can start to the
   latest it can end (`never`: no bound of its end), and the body's extent: the earliest start
   and the latest end of any of its statements.  The calls made are added to [calls].

   A guarded block and a selection are closed regions to the VM, which reserves the region's
   peak over its whole extent (the block either runs or does not; no record value is
   guessed): each is one holder of its peak from its first statement's start to its last
   statement's end. *)
(* [sc] with the enclosing loops' indices over their whole ranges ([c.ranges]) *)
let over_ranges (c : ctx) (sc : scope) : scope = if c.ranges = [] then sc else scope (c.ranges @ sc.env)

(* [f] walked inside the loop over [v], its index over [range] *)
let inside (c : ctx) (v : string) (range : B.itv) (f : unit -> 'a) : 'a =
  let saved = c.ranges in
  c.ranges <- (v, range) :: saved;
  Fun.protect ~finally:(fun () -> c.ranges <- saved) f
