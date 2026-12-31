(* The `qubits` of a derived contract (optimization `derive-contracts`).

   The VM compares a gadget's `qubits` with the footprint of its body at each called instance:
   the most qubits the body holds live at once (its own requests, the workspace of its magic
   requests, the peaks of the calls that run then, and for a maintained patch its blocks'
   measure qubits) plus the sites it touches that its caller lends (data qubits, and ancillas
   an ancestor opened).  This module bounds the same two numbers from what the compiler emits:

   * live: the peak of the scheduled body, read from the listing.  Every request, release and
     call is an event at its printed time, evaluated over an environment of intervals (an
     instance of the unit); a holder is taken from the earliest time it can start to the latest
     it can end; a loop of few trips at known positions is laid out trip by trip, any other
     loop holds its overlapping trips, `min(trips, ceil(extent / period))`, each at one trip's
     peak; a callee is charged its own live peak at the call's arguments.  The instances are
     the listing's own: the walk starts at the program and follows every call, a recursion
     down its rank;
   * lent: the quantum sites of the unit's footprint (Footprints.summarize) that lie
     outside its own ancilla frame and that it does not open, per register, as the measure of
     the union of their address ranges at the instance (or the sum of their lengths, when that
     is smaller), and never more than the register can lend: the program's data register for
     data sites; for ancilla sites what the callers of the unit hold when they call it.

   A call's footprint is part of its caller's: the value of a unit at an instance is at least
   the value of every call it makes there, so a caller is never printed below a callee that
   only it calls (`check` states that for printed numbers).

   Nothing here is read by a scheduling decision. *)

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
  lends : (string * int) list;
}
(* callee -> the most it holds when it calls it *)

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
  weights : (string, int) Hashtbl.t;
}
(* the statements of a gadget and of all it calls *)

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

let rec events (c : ctx) (calls : (string * B.itv list, unit) Hashtbl.t) (sc : scope) (p : S.prog) :
    event list * (int * int) =
  let out = ref [] in
  let here = ref 0 in
  let first = ref max_int and last = ref 0 in
  let spans lo hi =
    first := min !first lo;
    last := if hi = never || !last = never then never else max !last hi
  in
  let emit ?(notes = []) t d =
    if d <> 0 || notes <> [] then out := { at = t; order = !here; change = d; notes } :: !out
  in
  let late e = match snd (value sc e) with Some h -> h | None -> never in
  let after t d = if t = never || d = never then never else t + d in
  let next () =
    c.order <- c.order + 1;
    here := c.order
  in
  (* a closed region: its peak from [lo] to [hi]; [held]: its events swept (none: no event) *)
  let closed held lo hi =
    if lo <= hi then spans lo hi;
    match held with
    | Some (peak, net, lends) when lo <= hi ->
        emit ~notes:lends lo peak;
        if hi <> never then emit hi (net - peak)
    | _ -> ()
  in
  let swept evs = if evs = [] then None else Some (sweep evs) in
  let region (evs, (lo, hi)) = closed (swept evs) lo hi in
  let rec go (work : S.prog list) =
    match work with
    | [] -> ()
    | S.Skip :: rest -> go rest
    | S.Seq (a, b) :: rest -> go (a :: b :: rest)
    | S.Op o :: rest ->
        next ();
        let maintained = List.exists (fun (s : S.site) -> s.S.spauli <> None) o.S.sites in
        spans (lower sc o.S.at) (after (late o.S.at) (match c.hold o with Some d -> late d | None -> never));
        (match o.S.kind with
        | S.RequestAncilla n ->
            let k = upper "a request's size" sc n in
            let k =
              match c.patch with
              | Some (block, measure) when maintained && block > 0 -> k + ((k + block - 1) / block * measure)
              | _ -> k
            in
            emit (lower sc o.S.at) k
        | S.ReleaseAncilla n ->
            let k = lower sc n in
            let k =
              match c.patch with
              | Some (block, measure) when maintained && block > 0 -> k + (k / block * measure)
              | _ -> k
            in
            let t = late o.S.at in
            if t <> never then emit t (-k)
        | S.RequestMagic _ -> emit (lower sc o.S.at) (site_count sc o.S.work)
        | S.Premise n ->
            (* its declared workspace, from its start to its end *)
            let w = c.premise_workspace n in
            if w > 0 then begin
              emit (lower sc o.S.at) w;
              match c.hold o with
              | Some d ->
                  let t = after (late o.S.at) (late d) in
                  if t <> never then emit t (-w)
              | None -> ()
            end
        | _ -> ());
        go rest
    | (S.Guard (_, body) | S.GuardNot (_, body)) :: rest ->
        next ();
        let mine = !here in
        let inner = events c calls sc body in
        here := mine;
        region inner;
        go rest
    | S.Call (name, args, at) :: rest ->
        next ();
        let callee =
          match Hashtbl.find_opt c.gadgets name with
          | Some g -> g
          | None -> raise (Unknown ("a call of " ^ name))
        in
        if List.length args <> List.length callee.S.gformals then raise (Unknown ("the arity of " ^ name));
        let box = List.map (value sc) args in
        Hashtbl.replace calls (name, box) ();
        let h = held_at c callee box in
        let cenv = List.combine callee.S.gformals box @ c.params in
        let stop =
          match (snd (value sc at), B.upper cenv (fold callee.S.gspan)) with
          | Some t, Some s -> t + s
          | _ -> never
        in
        spans (lower sc at) stop;
        emit ~notes:[ (name, 0) ] (lower sc at) h.peak;
        if stop <> never then emit stop (h.net - h.peak);
        go rest
    | (S.ForRange (v, lo, hi, per, body) as loop) :: rest ->
        next ();
        let mine = !here in
        (* the trips: the bounds' difference simplified exactly, so that a base both share cancels *)
        let count_lo, count_hi = pointwise sc (Span_bounds.clean (Sub (hi, lo))) in
        (* a loop of zero or one trip over the enclosing loops' ranges (a presence loop, `x/2^k%2` of an
           enclosing index k) is one trip, as the VM's compressed walk charges it (its optional loop): a
           trip walked at its own index may read the bit 0 there *)
        let count_lo, count_hi =
          match count_hi with
          | Some 0
            when c.ranges <> []
                 && pointwise (over_ranges c sc) (Span_bounds.clean (Sub (hi, lo))) = (0, Some 1) ->
              (0, Some 1)
          | _ -> (count_lo, count_hi)
        in
        let first_lo, first_hi = value sc lo in
        let serial = S.declared_step v per in
        (match count_hi with
        | Some 0 -> ()
        | Some n
          when n = count_lo && first_hi = Some first_lo && n <= trip_limit && n * weight c body <= trip_work
          ->
            (* few trips at known positions: each at its own index, after the trips before it,
                a closed region like any trip (its peak from its first statement's start to
                its last statement's end); a trip starts no earlier than [early] and no later
                than [late] *)
            let early = ref 0 and late = ref (Some 0) in
            (* trips that are alike (`trips_alike`): the first is walked *)
            let alike = n > 1 && trips_alike c loop v per body in
            let first = ref None in
            for k = first_lo to first_lo + n - 1 do
              let trip () =
                let inner = scope ((v, B.point k) :: sc.env) in
                let evs, (lo, hi) =
                  inside c v (first_lo, Some (first_lo + n - 1)) (fun () -> events c calls inner body)
                in
                here := mine;
                (swept evs, lo, hi, value inner per)
              in
              let held, lo, hi, (p_lo, p_hi) =
                match !first with
                | Some t when not c.check_shared -> t
                | known ->
                    let t = trip () in
                    (match known with
                    | Some t0 when t0 <> t ->
                        failwith
                          (Printf.sprintf
                             "Sysc_qubits (SYSC_QUBITS_CHECK): trip %d of the loop over %s is not its first \
                              trip"
                             k v)
                    | _ -> ());
                    if alike then first := Some t;
                    t
              in
              closed held (lo + !early) (match !late with Some s when hi <> never -> hi + s | _ -> never);
              early := !early + p_lo;
              late := match (!late, p_hi) with Some s, Some p -> Some (s + p) | _ -> None
            done;
            (* per region: the calls of the body also over the loop's whole range *)
            if c.region && n > 1 then begin
              ignore (events c calls (scope ((v, (first_lo, Some (first_lo + n - 1))) :: sc.env)) body);
              here := mine
            end
        | _ ->
            let inner =
              scope ((v, (first_lo, Option.map (fun h -> max first_lo (h - 1)) (snd (value sc hi)))) :: sc.env)
            in
            let evs, (lo, hi) = inside c v (List.assoc v inner.env) (fun () -> events c calls inner body) in
            here := mine;
            if lo <= hi then begin
              let trips =
                match count_hi with
                | Some n -> n
                | None -> raise (Unknown ("the trips of the loop over " ^ v))
              in
              let stop =
                if hi = never then never
                else match snd (value inner per) with Some p -> hi + ((trips - 1) * p) | None -> never
              in
              spans lo stop;
              if evs <> [] then begin
                let peak, net, lends = sweep evs in
                (* a declared step: each trip lasts its own step, so the trips are serial *)
                let pitch = lower inner per in
                let overlap =
                  if serial then 1
                  else if hi = never || pitch <= 0 then trips
                  else min trips (max 1 ((hi - lo + pitch - 1) / pitch))
                in
                let kept = max 0 net in
                let others = ((overlap - 1) * peak) + ((trips - 1) * kept) in
                let total = if net >= 0 then trips * net else count_lo * net in
                emit ~notes:(List.map (fun (name, h) -> (name, h + others)) lends) lo (peak + others);
                if stop <> never then emit stop (total - (peak + others))
              end
            end);
        go rest
    | S.Case (sel, arms) :: rest ->
        next ();
        let mine = !here in
        let takes = B.selects sc.env sel in
        let blocks =
          List.filter_map
            (fun (j, body) ->
              if not (takes j) then None
              else
                match events c calls sc body with
                | evs, (lo, hi) when lo <= hi ->
                    let peak, net, lends = sweep evs in
                    Some (peak, net, lends, (lo, hi))
                | _ -> None)
            arms
        in
        here := mine;
        if blocks <> [] then begin
          let peak = List.fold_left (fun m (p, _, _, _) -> max m p) 0 blocks
          and net = List.fold_left (fun m (_, n, _, _) -> max m n) min_int blocks
          and lo = List.fold_left (fun m (_, _, _, (f, _)) -> min m f) max_int blocks
          and hi =
            List.fold_left
              (fun m (_, _, _, (_, l)) -> if m = never || l = never then never else max m l)
              0 blocks
          in
          spans lo hi;
          emit ~notes:(List.concat_map (fun (_, _, l, _) -> l) blocks) lo peak;
          if hi <> never then emit hi (net - peak)
        end;
        go rest
  in
  go [ p ];
  (!out, (!first, !last))

(* what one call of [g] whose formals lie in [box] holds *)
and held_at (c : ctx) (g : S.gadget) (box : B.itv list) : held =
  match Hashtbl.find_opt c.memo (g.S.gname, box) with
  | Some (Ok r) -> r
  | Some (Error m) -> raise (Unknown m)
  | None -> (
      if c.depth > 512 then raise (Unknown ("the depth of the calls under " ^ g.S.gname));
      let key = shared_key c g box in
      match Option.bind key (Hashtbl.find_opt c.shared) with
      | Some r when not c.check_shared ->
          Hashtbl.replace c.memo (g.S.gname, box) (Ok r);
          r
      | known -> (
          c.depth <- c.depth + 1;
          let r =
            try
              let calls = Hashtbl.create 8 in
              let saved = c.ranges in
              c.ranges <- [];
              let walked =
                Fun.protect
                  ~finally:(fun () -> c.ranges <- saved)
                  (fun () -> events c calls (scope (List.combine g.S.gformals box @ c.params)) g.S.gbody)
              in
              let peak, net, lends = sweep (fst walked) in
              Ok { peak; net; lends; calls = Hashtbl.fold (fun k () acc -> k :: acc) calls [] }
            with Unknown m -> Error m
          in
          c.depth <- c.depth - 1;
          Hashtbl.replace c.memo (g.S.gname, box) r;
          (match (known, r) with
          | Some k, Ok w when k = w -> ()
          | Some k, _ ->
              failwith
                (Printf.sprintf
                   "Sysc_qubits (SYSC_QUBITS_CHECK): %s at (%s) holds %s, and the walk it shares held peak \
                    %d, net %d"
                   g.S.gname
                   (String.concat ", " (List.map B.pretty box))
                   (match r with
                   | Ok w -> Printf.sprintf "peak %d, net %d" w.peak w.net
                   | Error m -> "no bound of " ^ m)
                   k.peak k.net)
          | None, _ -> ());
          (* a walk with no bound is not shared: each such instance is walked *)
          (match (key, r) with Some k, Ok r -> Hashtbl.replace c.shared k r | _ -> ());
          match r with Ok r -> r | Error m -> raise (Unknown m)))

(* Lent sites *)

(* The measure of a union of ranges [lo, hi). *)
let union (ranges : (int * int) list) : int =
  let total, _ =
    List.fold_left
      (fun (sum, reach) (lo, hi) -> if hi <= reach then (sum, reach) else (sum + hi - max lo reach, hi))
      (0, min_int) (List.sort compare ranges)
  in
  total

(* The sites of one register among [fps], at most: the sum of the entries' lengths or the
   union of their address ranges over [sc], whichever is smaller (None: an entry with no bound). *)
let sites sc (fps : Footprints.fp list) : int option =
  let sum =
    List.fold_left
      (fun acc (x : Footprints.fp) ->
        match (acc, snd (value sc (fold x.Footprints.flen))) with Some s, Some k -> Some (s + k) | _ -> None)
      (Some 0) fps
  in
  let ranges =
    List.fold_left
      (fun acc (x : Footprints.fp) ->
        match (acc, value sc (fold x.Footprints.fbase), snd (value sc (fold x.Footprints.flen))) with
        | Some l, (lo, Some hi), Some k -> Some ((lo, hi + k) :: l)
        | _ -> None)
      (Some []) fps
  in
  match (sum, Option.map union ranges) with
  | Some a, Some b -> Some (min a b)
  | Some a, None | None, Some a -> Some a
  | None, None -> None

(* The lent entries of a footprint: (data, ancilla).  An ancilla entry inside the unit's own
   frame (its address reads the frame formal) or inside a band the unit opens is private: it
   is counted live.  A data site is always lent. *)
let lent_entries (fps : Footprints.fp list) : Footprints.fp list * Footprints.fp list =
  let opened =
    List.filter (fun (x : Footprints.fp) -> x.Footprints.fspace = "ancilla" && x.Footprints.fopen) fps
  in
  let within (x : Footprints.fp) =
    List.exists
      (fun (o : Footprints.fp) ->
        let a = Linear_terms.span_of x.Footprints.fbase x.Footprints.flen
        and b = Linear_terms.span_of o.Footprints.fbase o.Footprints.flen in
        a.Linear_terms.sig_ = b.Linear_terms.sig_
        &&
        match (a.Linear_terms.len, b.Linear_terms.len) with
        | Some la, Some lb ->
            b.Linear_terms.lo <= a.Linear_terms.lo && a.Linear_terms.lo + la <= b.Linear_terms.lo + lb
        | _ ->
            a.Linear_terms.lo = b.Linear_terms.lo
            && Gexpr.equal_shared (fold x.Footprints.flen) (fold o.Footprints.flen))
      opened
  in
  let own (x : Footprints.fp) = List.mem Sysc_alloc.frame_anc (expr_vars x.Footprints.fbase) in
  ( List.filter (fun (x : Footprints.fp) -> x.Footprints.fspace = "data") fps,
    List.filter
      (fun (x : Footprints.fp) ->
        x.Footprints.fspace = "ancilla" && (not x.Footprints.fopen) && (not (own x)) && not (within x))
      fps )

(* The contracts *)

type bound = {
  qubits : (int, string) result (* the bound, or why there is none *);
  instances : int; (* the instances of the unit in the listing *)
  live : int option;
  data : int option;
  ancilla : int option (* its parts at the largest instance *);
  lendable : int option;
}
(* the ancilla sites its callers can lend it *)

type derived = {
  bounds : (string * bound) list (* per gadget the walk reached *);
  program_live : (int, string) result;
  called : (string * string) list (* caller, callee: every call the walk met *);
  from_program : string list;
}
(* the gadgets the program calls itself *)

(* The bound of every gadget the listing calls and the program's live peak.  [roots]: gadgets
   called outside the program (a maintenance contract's round), at zero arguments;
   [footprint name]: its footprint, when known; [fixed name]: a bound of a gadget's
   footprint known by its construction, at every instance; [data_register]: the program's
   data qubits. *)
let derive (c : ctx) ~(roots : string list) ~(footprint : string -> Footprints.fp list option)
    ~(fixed : string -> int option) ~(data_register : int option) (gadgets : S.gadget list) (program : S.prog)
    : derived =
  (* 1. what every instance holds, from the program down (fills the memo) *)
  let program_lends = ref [] and program_calls = Hashtbl.create 8 in
  let program_live =
    try
      let peak, _, lends = sweep (fst (events c program_calls (scope c.params) program)) in
      program_lends := lends;
      Ok peak
    with Unknown m -> Error ("no bound of " ^ m)
  in
  List.iter
    (fun name ->
      match Hashtbl.find_opt c.gadgets name with
      | Some g -> (
          try ignore (held_at c g (List.map (fun _ -> B.point 0) g.S.gformals)) with Unknown _ -> ())
      | None -> ())
    roots;
  let boxes : (string, B.itv list list) Hashtbl.t = Hashtbl.create 64 in
  Hashtbl.iter
    (fun (name, box) _ ->
      Hashtbl.replace boxes name (box :: Option.value ~default:[] (Hashtbl.find_opt boxes name)))
    c.memo;
  (* 2. what the callers of a unit can lend it, callers first: what a caller holds when it
        calls, and what was lent to the caller.  A unit that calls itself lends each level
        what the levels above hold: its instances times what one level holds at the call. *)
  let from_caller : (string, (string * int) list) Hashtbl.t = Hashtbl.create 64 in
  (* an instance with no bound of what it holds lends no bound to anything called after it *)
  let unbounded = ref (match program_live with Error _ -> true | Ok _ -> false) in
  Hashtbl.iter
    (fun (name, _) r ->
      match r with
      | Ok h ->
          List.iter
            (fun (callee, k) ->
              let l = Option.value ~default:[] (Hashtbl.find_opt from_caller callee) in
              let k = max k (Option.value ~default:0 (List.assoc_opt name l)) in
              Hashtbl.replace from_caller callee ((name, k) :: List.remove_assoc name l))
            h.lends
      | Error _ -> ())
    c.memo;
  let lendable : (string, int option) Hashtbl.t = Hashtbl.create 64 in
  List.iter
    (fun (g : S.gadget) ->
      let name = g.S.gname in
      if Hashtbl.mem boxes name then begin
        let callers = Option.value ~default:[] (Hashtbl.find_opt from_caller name) in
        let outside =
          List.fold_left
            (fun acc (caller, k) ->
              if caller = name then acc
              else
                match (acc, Option.join (Hashtbl.find_opt lendable caller)) with
                | Some a, Some l -> Some (max a (k + l))
                | _ -> None)
            (Some (Option.value ~default:0 (List.assoc_opt name !program_lends)))
            callers
        in
        let own =
          match List.assoc_opt name callers with
          | Some k -> k * List.length (Hashtbl.find boxes name)
          | None -> 0
        in
        Hashtbl.replace lendable name (if !unbounded then None else Option.map (fun a -> a + own) outside);
        if
          List.exists
            (fun box -> match Hashtbl.find_opt c.memo (name, box) with Some (Error _) -> true | _ -> false)
            (Hashtbl.find boxes name)
        then unbounded := true
      end)
    (List.rev gadgets);
  (* 3. the value at an instance, callees first: live + lent, and at least every call's *)
  let values : (string * B.itv list, (int * int * int * int, string) result) Hashtbl.t = Hashtbl.create 256 in
  let rec at (g : S.gadget) (box : B.itv list) : (int * int * int * int, string) result =
    match Hashtbl.find_opt values (g.S.gname, box) with
    | Some r -> r
    | None ->
        let name = g.S.gname in
        let r =
          match Hashtbl.find_opt c.memo (name, box) with
          | None -> Error "an instance the walk did not reach"
          | Some (Error m) -> Error ("no bound of " ^ m)
          | Some (Ok h) -> (
              let sc = scope (List.combine g.S.gformals box @ c.params) in
              let data_fps, anc_fps =
                match footprint name with
                | Some fps ->
                    let d, a = lent_entries fps in
                    (Some d, Some a)
                | None -> (None, None)
              in
              let cap a b =
                match (a, b) with
                | Some x, Some y -> Some (min x y)
                | Some x, None | None, Some x -> Some x
                | None, None -> None
              in
              (* a gadget called outside the program is lent what that caller has: no cap *)
              let outside = List.mem name roots in
              (* per instance: the lent sites of the register (the smaller of the bound of all
                 entries together and the sum of the bounds of the two groups below), at most
                 what the register can lend.
                 Per region: an entry whose address moves over the box (the index of a loop
                 the call is in) is counted on top, at its full length: a VM that measures the
                 callee once for the loop adds such a site to the others without merging it,
                 beyond the register's size when the others already fill it *)
              let lent fps limit =
                match fps with
                | None -> if outside then None else limit
                | Some l ->
                    (* the entries at one address over the box, and those whose address moves *)
                    let still, moving =
                      List.partition
                        (fun (x : Footprints.fp) ->
                          match value sc (fold x.Footprints.fbase) with lo, Some hi -> lo = hi | _ -> false)
                        l
                    in
                    if c.region then begin
                      let extra =
                        List.fold_left
                          (fun acc (x : Footprints.fp) ->
                            match (acc, snd (value sc (fold x.Footprints.flen))) with
                            | Some a, Some k -> Some (a + k)
                            | _ -> None)
                          (Some 0) moving
                      in
                      match ((if outside then sites sc still else cap (sites sc still) limit), extra) with
                      | Some a, Some b -> Some (a + b)
                      | _ -> None
                    end
                    else begin
                      (* each group is bounded on its own; the two bounds add *)
                      let split =
                        match (sites sc still, sites sc moving) with
                        | Some a, Some b -> Some (a + b)
                        | _ -> None
                      in
                      let whole = cap (sites sc l) split in
                      if outside then whole else cap whole limit
                    end
              in
              let data = lent data_fps data_register in
              let ancilla = lent anc_fps (Option.join (Hashtbl.find_opt lendable name)) in
              match (data, ancilla) with
              | None, _ ->
                  Error "data sites with no bound (no footprint, and the data register does not evaluate)"
              | _, None ->
                  Error "lent ancilla sites with no bound (no footprint, and a caller's holdings have none)"
              | Some d, Some a ->
                  List.fold_left
                    (fun acc (callee, cbox) ->
                      match (acc, Hashtbl.find_opt c.gadgets callee) with
                      | Ok (q, lv, d, a), Some cg -> (
                          match at cg cbox with
                          | Ok (cq, _, _, _) -> Ok (max q cq, lv, d, a)
                          | Error m -> Error ("a call of " ^ callee ^ ": " ^ m))
                      | acc, _ -> acc)
                    (Ok (h.peak + d + a, h.peak, d, a))
                    h.calls)
        in
        let r =
          match (fixed name, r) with
          | Some q, Ok (v, lv, d, a) -> Ok (min v q, lv, d, a)
          | Some q, Error _ -> Ok (q, 0, 0, 0)
          | None, r -> r
        in
        Hashtbl.replace values (name, box) r;
        r
  in
  let bounds =
    List.filter_map
      (fun (g : S.gadget) ->
        let name = g.S.gname in
        match Hashtbl.find_opt boxes name with
        | None -> None
        | Some l ->
            let lendable = Option.join (Hashtbl.find_opt lendable name) in
            Some
              ( name,
                List.fold_left
                  (fun acc box ->
                    match (acc.qubits, at g box) with
                    | Error _, _ -> acc
                    | Ok _, Error m -> { acc with qubits = Error m }
                    | Ok q, Ok (v, lv, d, a) ->
                        if v > q || acc.live = None then
                          { acc with qubits = Ok (max q v); live = Some lv; data = Some d; ancilla = Some a }
                        else acc)
                  {
                    qubits = Ok 0;
                    instances = List.length l;
                    live = None;
                    data = None;
                    ancilla = None;
                    lendable;
                  }
                  l ))
      gadgets
  in
  let called =
    Hashtbl.fold
      (fun (name, _) r acc ->
        match r with Ok h -> List.map (fun (callee, _) -> (name, callee)) h.calls @ acc | Error _ -> acc)
      c.memo []
  in
  {
    bounds;
    program_live;
    called = List.sort_uniq compare called;
    from_program =
      List.sort_uniq compare (Hashtbl.fold (fun (name, _) () acc -> name :: acc) program_calls []);
  }

(* The stated invariant on printed numbers: a gadget's `qubits` is at most the largest
   `qubits` of the gadgets that call it (a printed value is the largest over the unit's
   instances, and each instance's footprint is part of its caller's).  Gadgets the program
   calls directly have no printed caller and are not compared.  The pairs that violate it:
   (the largest caller, its qubits, the callee, its qubits). *)
let check ~(called : (string * string) list) ~(from_program : string list) (printed : (string * int) list) :
    (string * int * string * int) list =
  List.filter_map
    (fun (callee, q) ->
      if List.mem callee from_program then None
      else
        let callers =
          List.sort_uniq compare
            (List.filter_map (fun (a, b) -> if b = callee && a <> callee then Some a else None) called)
        in
        let known =
          List.filter_map (fun a -> Option.map (fun v -> (a, v)) (List.assoc_opt a printed)) callers
        in
        if callers = [] || List.length known < List.length callers then None
        else
          let best, bq =
            List.fold_left (fun (n, m) (a, v) -> if v > m then (a, v) else (n, m)) ("", -1) known
          in
          if bq < q then Some (best, bq, callee, q) else None)
    printed

(* The root's services *)

(* The most of each service the program's own statements hold at once, as the VM charges
   them: a call holds its callee's printed services over the callee's printed window, an
   operation of the program its own load while it lasts ([own]: the load and the hold, None
   when it is not known here).  With each peak, the callees that hold a share of it.  Error:
   a statement this reading does not cover (a loop or a selection at the program's level, a
   call at no bounded time). *)
let root_peaks (c : ctx) ~(services : int) ~(callee : string -> (int array * int * int) option)
    ~(own : (idx -> int option) -> guard:S.rec_band list -> S.op -> (int array * int) option)
    (program : S.prog) : (int array * string list array, string) result =
  let sc = scope c.params in
  let held = ref [] in
  let hold who lo hi v =
    if hi > lo && Array.exists (fun x -> x <> 0) v then held := (who, lo, hi, v) :: !held
  in
  (* the work list: a statement and the record bands that guard it *)
  let rec go (work : (S.rec_band list * S.prog) list) =
    match work with
    | [] -> ()
    | (_, S.Skip) :: rest -> go rest
    | (g, S.Seq (a, b)) :: rest -> go ((g, a) :: (g, b) :: rest)
    | (g, (S.Guard (bands, body) | S.GuardNot (bands, body))) :: rest -> go ((g @ bands, body) :: rest)
    | (_, S.Call (name, _, at)) :: rest ->
        (match callee name with
        | None -> raise (Unknown ("the contract of " ^ name))
        | Some (v, lo, hi) ->
            hold name (lower sc at + lo) (upper ("the time of a call of " ^ name) sc at + hi) v);
        go rest
    | (g, S.Op o) :: rest ->
        (match own (fun e -> snd (value sc e)) ~guard:g o with
        | None -> raise (Unknown ("the load of the program's own " ^ S.opkind_pretty o.S.kind))
        | Some (v, dur) ->
            hold "program" (lower sc o.S.at) (upper "the time of an operation" sc o.S.at + dur) v);
        go rest
    | (_, (S.ForRange _ | S.Case _)) :: _ -> raise (Unknown "a loop or a selection at the program's level")
  in
  try
    go [ ([], program) ];
    let peaks = Array.make services 0 and at_peak = Array.make services [] in
    for i = 0 to services - 1 do
      (* a hold is the half-open [lo, hi): at one time the ends count first *)
      let evs =
        List.sort compare
          (List.concat_map
             (fun (who, lo, hi, (v : int array)) ->
               if v.(i) = 0 then [] else [ (lo, 1, who, v.(i)); (hi, 0, who, -v.(i)) ])
             !held)
      in
      ignore
        (List.fold_left
           (fun (sum, active) (_, start, who, d) ->
             let sum = sum + d in
             let active =
               if start = 1 then who :: active
               else
                 let rec drop = function [] -> [] | x :: l -> if x = who then l else x :: drop l in
                 drop active
             in
             if sum > peaks.(i) then (
               peaks.(i) <- sum;
               at_peak.(i) <- List.sort_uniq compare active);
             (sum, active))
           (0, []) evs)
    done;
    Ok (peaks, at_peak)
  with Unknown m -> Error m
