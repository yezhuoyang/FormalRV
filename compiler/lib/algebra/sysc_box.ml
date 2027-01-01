(* Instance boxes (optimization `derive-contracts`, docs/design/QEC_TO_SYS_PASSES.md).

   A derived contract is one block of literals per gadget: each value bounds every instance
   the program calls at the parameter point.  This module supplies the two facts that needs:

   * `eval`: an interval of a natural expression under an interval per name (plain interval
     arithmetic; truncated subtraction as the VM evaluates it; a table read is its table's
     range over the index interval);
   * `compute`: per unit, the interval of every formal over all its call sites (the hull of the
     arguments under the caller's box and the enclosing loop ranges), top-down from the program,
     and the set of units a counted call site reaches.

   Nothing here changes a schedule: the boxes are read only where a contract is printed. *)

open Gexpr
open Sysc_ir

(* [lo, hi]; `None`: no upper bound *)
type itv = int * int option

let point (n : int) : itv = (n, Some n)
let top : itv = (0, None)

let hull ((a, b) : itv) ((c, d) : itv) : itv =
  (min a c, match (b, d) with Some x, Some y -> Some (max x y) | _ -> None)

let pretty ((a, b) : itv) : string =
  match b with
  | Some h when h = a -> string_of_int a
  | Some h -> Printf.sprintf "%d..%d" a h
  | None -> Printf.sprintf "%d.." a

(* natural arithmetic that gives up (no bound) instead of wrapping *)
let add_s a b = if a > max_int - b then None else Some (a + b)
let mul_s a b = if a = 0 || b = 0 then Some 0 else if a > max_int / b then None else Some (a * b)

let pow_s a b =
  if b = 0 then Some 1
  else if a = 0 then Some 0
  else if a = 1 then Some 1
  else
    let rec go acc k =
      if k = 0 then Some acc else match mul_s acc a with Some x -> go x (k - 1) | None -> None
    in
    if b > 126 then None else go 1 b

let lift2 f a b = match (a, b) with Some x, Some y -> f x y | _ -> None

(* a lower end that overflows is replaced by the largest natural: still a lower bound of nothing
   representable, and never printed (every printed value is an upper end) *)
let lo_of = function Some x -> x | None -> max_int

(* the most trips of a sum evaluated term by term *)
let sum_limit = 65536

type env = (string * itv) list

(* A sum met again

   A sum of a known trip count is evaluated term by term, and a span or a time of a listing nests
   them.  GidneyEkera2021's inverse QFT runs for a sum of 2.5 million terms, each two sums over the
   steps of a word; one evaluation takes 33 s, and the contract derivation makes eight (the span at
   the call, the times of the statements after it, the gadget's runtime and window, the program's
   runtime, the root's services).

   The interval of such a sum is a function of its trip count and of the intervals of its inputs:
   the subterms of its body that mention no binder, the sum's own or one bound inside it
   (`inputs`).  They are every place where the body reads the environment; every other node of
   the body is built from them, from the binders and from the listing's tables (`node` below gives
   a node's interval from its children's alone).  So inside `with_sums` a sum met again at the same
   count and the same inputs has the interval found the first time: the QFT's inner sums are
   evaluated at 2,027 word depths and not at 2.5 million pairs of trips, and its span once.

   The memo is open only where the listing's tables no longer change (a term reads them): the
   contract derivation.  Two sums alike in syntax are one.  A sum keeps at most `sum_memo_limit`
   values; past that it is evaluated anew.  SYSC_BOX_CHECK=1: a sum met again is evaluated
   again and the two compared. *)
let sum_memo_limit = 65536

(* A shared node is entered once under one set of binders (a body is a DAG whose tree can be
   exponential); under an inner sum's binder it is read again: what was closed outside may
   mention that binder. *)
let inputs (w : string) (body : idx) : idx list =
  let acc = ref [] in
  let rec go bound entered (e : idx) =
    match e with
    | Lit _ | RecBand _ -> ()
    | _ when not (List.exists (fun v -> List.mem v bound) (expr_vars e)) ->
        if not (List.memq e !acc) then acc := e :: !acc
    | Var _ -> ()
    | _ when PhysNode.mem entered e -> ()
    | _ -> (
        PhysNode.replace entered e ();
        match e with
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
            go bound entered a;
            go bound entered b
        | Arr (_, a) | TableMax (_, a) -> go bound entered a
        | IfLt (a, b, c, d) ->
            go bound entered a;
            go bound entered b;
            go bound entered c;
            go bound entered d
        | Sum (v, n, b) ->
            go bound entered n;
            go (v :: bound) (PhysNode.create 16) b
        | Lit _ | Var _ | RecBand _ -> ())
  in
  go [ w ] (PhysNode.create 16) body;
  List.rev !acc

module SumNode = Hashtbl.Make (struct
  type t = idx

  let equal a b = a == b || Gexpr.equal_shared a b
  let hash = Hashtbl.hash
end)

type sums = {
  met : (idx list * (int * itv list, itv) Hashtbl.t) SumNode.t (* a sum: its inputs, its values *);
  again : bool; (* SYSC_BOX_CHECK *)
}

let sums : sums option ref = ref None

let with_sums (f : unit -> 'a) : 'a =
  match !sums with
  | Some _ -> f ()
  | None ->
      sums := Some { met = SumNode.create 64; again = Sys.getenv_opt "SYSC_BOX_CHECK" = Some "1" };
      Fun.protect ~finally:(fun () -> sums := None) f

let reset () = sums := None

(* The interval of a compound node from its children's ([ev], under [env]); [sub] evaluates under
   another environment (a sum's body at one value of its binder, or over the binder's range). *)
let node (ev : idx -> itv) (sub : env -> idx -> itv) (env : env) (e : idx) : itv =
  match e with
  | Lit _ | Var _ -> assert false
  | Add (a, b) ->
      let la, ha = ev a and lb, hb = ev b in
      (lo_of (add_s la lb), lift2 add_s ha hb)
  (* a presence [x >= 1] *)
  | Sub (Lit 1, Sub (Lit 1, x)) ->
      let lx, hx = ev x in
      ((if lx >= 1 then 1 else 0), Some (if hx = Some 0 then 0 else 1))
  (* min(x, k), as the compiler writes it *)
  | Sub (x, Sub (x', Lit k)) when x == x' || Gexpr.equal_shared x x' ->
      let lx, hx = ev x in
      (min lx k, Some (match hx with Some h -> min h k | None -> k))
  | Sub (a, b) ->
      let la, ha = ev a and lb, hb = ev b in
      ((match hb with Some h -> max 0 (la - h) | None -> 0), Option.map (fun h -> max 0 (h - lb)) ha)
  | Mul (a, b) ->
      let la, ha = ev a and lb, hb = ev b in
      (lo_of (mul_s la lb), if ha = Some 0 || hb = Some 0 then Some 0 else lift2 mul_s ha hb)
  | Pow (a, b) -> (
      let la, ha = ev a and lb, hb = ev b in
      (* monotone in both arguments from base 1 up; a base that may be 0 gives 0 or 1 *)
      ( (if la = 0 then 0 else lo_of (pow_s la lb)),
        match (ha, hb) with
        | Some x, Some y -> ( match pow_s (max 1 x) y with Some p -> Some (max 1 p) | None -> None)
        | _ -> None ))
  | Div (a, b) ->
      let la, ha = ev a and lb, hb = ev b in
      ( (match hb with Some h when h > 0 -> la / h | _ -> 0),
        if hb = Some 0 then Some 0 else Option.map (fun h -> h / max 1 lb) ha )
  | Mod (a, b) -> (
      (* x % 0 = x, as the VM evaluates it: the bound y - 1 holds only where the divisor
         is at least 1 over the whole box; two numbers are evaluated exactly *)
      let la, ha = ev a
      and lb, hb = ev b in
      match (ha, hb) with
      | Some x, Some y when x = la && y = lb -> point (if y = 0 then x else x mod y)
      | Some x, Some y when lb >= 1 -> (0, Some (min x (y - 1)))
      | None, Some y when lb >= 1 -> (0, Some (y - 1))
      | Some x, _ -> (0, Some x)
      | None, _ -> (0, None))
  | Arr (t, i) -> (
      match Hashtbl.find_opt Sys_ast.listing_tables t with
      | Some entries when Array.length entries > 0 ->
          let li, hi = ev i in
          let n = Array.length entries in
          let last = match hi with Some h -> min h (n - 1) | None -> n - 1 in
          let first = min li last in
          let mn = ref max_int and mx = ref 0 in
          for k = first to last do
            mn := min !mn entries.(k);
            mx := max !mx entries.(k)
          done;
          (!mn, Some !mx)
      | _ -> top)
  | TableMax (t, b) -> (
      match Hashtbl.find_opt Sys_ast.listing_tables t with
      | Some entries ->
          let _, hb = ev b in
          let n = Array.length entries in
          let upto = match hb with Some h -> min h n | None -> n in
          let mx = ref 0 in
          for k = 0 to upto - 1 do
            mx := max !mx entries.(k)
          done;
          (0, Some !mx)
      | None -> top)
  | Sum (w, n, body) -> (
      let ln, hn = ev n in
      match hn with
      | Some 0 -> point 0
      | Some h when h = ln && h <= sum_limit -> (
          (* a known trip count: term by term *)
          let terms () =
            let lo = ref (Some 0) and hi = ref (Some 0) in
            for k = 0 to h - 1 do
              let lb, hb = sub ((w, point k) :: env) body in
              lo := lift2 add_s !lo (Some lb);
              hi := lift2 add_s !hi hb
            done;
            (lo_of !lo, !hi)
          in
          match !sums with
          | None -> terms ()
          | Some m -> (
              let ins, values =
                match SumNode.find_opt m.met e with
                | Some x -> x
                | None ->
                    let x = (inputs w body, Hashtbl.create 16) in
                    SumNode.replace m.met e x;
                    x
              in
              let key = (h, List.map (sub env) ins) in
              match Hashtbl.find_opt values key with
              | Some r ->
                  if m.again && terms () <> r then
                    failwith ("Sysc_box (SYSC_BOX_CHECK): a sum met again has another value: " ^ pp e);
                  r
              | None ->
                  let r = terms () in
                  if Hashtbl.length values < sum_memo_limit then Hashtbl.replace values key r;
                  r))
      | _ ->
          let wi = (0, Option.map (fun h -> max 0 (h - 1)) hn) in
          let lb, hb = sub ((w, wi) :: env) body in
          (lo_of (mul_s ln lb), if hb = Some 0 then Some 0 else lift2 mul_s hn hb))
  | IfLt (x, y, a, b) ->
      let lx, hx = ev x and ly, hy = ev y in
      if match hx with Some h -> h < ly | None -> false then ev a
      else if match hy with Some h -> lx >= h | None -> false then ev b
      else hull (ev a) (ev b)
  | RecBand _ -> top

(* An index of at most `eval_budget` nodes (most are: a time, an address, a trip count) is evaluated
   directly.  A larger one is evaluated with a memo by node, so a shared subterm is read once (the
   tree of a clock can be exponential in its DAG).  The interval is a function of the environment and
   the expression, so both give the same answer.  A memo for every evaluation, and one more for
   every term of a sum, would be most of C1's time on GidneyEkera2021 (402 GB allocated by `C1 qubits`). *)
exception Too_large

let eval_budget = 128

let rec eval (env : env) (e : idx) : itv =
  let budget = ref eval_budget in
  let rec direct (e : idx) : itv =
    match e with
    | Lit n -> point n
    | Var v -> ( match List.assoc_opt v env with Some i -> i | None -> top)
    | _ ->
        decr budget;
        if !budget < 0 then raise_notrace Too_large;
        node direct eval env e
  in
  match direct e with r -> r | exception Too_large -> eval_memo (PhysNode.create 64) env e

and eval_memo (memo : itv PhysNode.t) (env : env) (e : idx) : itv =
  match e with
  | Lit n -> point n
  | Var v -> ( match List.assoc_opt v env with Some i -> i | None -> top)
  | _ -> (
      match PhysNode.find_opt memo e with
      | Some r -> r
      | None ->
          let r = node (eval_memo memo env) eval env e in
          PhysNode.replace memo e r;
          r)

(* [eval] with a memo kept by the caller for one environment: a unit's walk keeps one per
   environment, and the frame cursors P5 gives consecutive calls share their terms (IonQ's C1
   evaluated each call's cursors with a fresh memo, every node of every base hashed again).  The
   memo is by identity with bounded chains; an interval is a function of the environment and the
   expression, so the answers are [eval]'s. *)
type shared = itv Gexpr.BoundedIndexMemo.t

let shared () : shared = Gexpr.BoundedIndexMemo.create 64

let eval_in (memo : shared) (env : env) (e : idx) : itv =
  let budget = ref eval_budget in
  let rec direct (e : idx) : itv =
    match e with
    | Lit n -> point n
    | Var v -> ( match List.assoc_opt v env with Some i -> i | None -> top)
    | _ ->
        decr budget;
        if !budget < 0 then raise_notrace Too_large;
        node direct eval env e
  in
  match direct e with
  | r -> r
  | exception Too_large ->
      let rec go (e : idx) : itv =
        match e with
        | Lit n -> point n
        | Var v -> ( match List.assoc_opt v env with Some i -> i | None -> top)
        | _ -> (
            match Gexpr.BoundedIndexMemo.find_opt memo e with
            | Some r -> r
            | None ->
                let r = node go eval env e in
                if Hashtbl.length memo >= 1 lsl 18 then Hashtbl.reset memo;
                Gexpr.BoundedIndexMemo.add memo e r;
                r)
      in
      go e

(* the upper end, when there is one *)
let upper (env : env) (e : idx) : int option = snd (eval env e)

(* The boxes *)

(* A unit called at few distinct argument tuples keeps each of them (an instance: an interval
   per formal, a point when the argument is a number); a bound of an expression of the formals
   is then the largest bound over the instances, which interval arithmetic over their hull
   would lose (two call sites of different arguments, a span that is not monotone).  A unit
   with more instances than `instance_limit`, or one that calls itself, keeps the hull only. *)
let instance_limit = 1024

(* A loop of at most `trip_limit` trips at known positions is walked trip by trip (each trip's
   calls at that trip's arguments), at most `trip_fuel` trips per walk of a unit; any other
   loop is walked once over the interval of its index. *)
let trip_limit = 64
let trip_fuel = 1024

type t = {
  boxes : (string, itv array) Hashtbl.t (* unit -> an interval per formal (the hull) *);
  instances : (string, itv array list option) Hashtbl.t;
  formals : (string, string list) Hashtbl.t;
  params : env; (* the parameter point *)
}

let reached (b : t) (name : string) : bool = Hashtbl.mem b.boxes name

(* The interval of every formal of [name] (a unit no counted site reaches: no bound). *)
let env_of (b : t) (name : string) : env =
  match (Hashtbl.find_opt b.boxes name, Hashtbl.find_opt b.formals name) with
  | Some box, Some fs when List.length fs = Array.length box ->
      List.mapi (fun i f -> (f, box.(i))) fs @ b.params
  | _ -> b.params

(* One environment per kept instance of [name]; the hull's alone when they are not kept. *)
let envs_of (b : t) (name : string) : env list =
  match (Hashtbl.find_opt b.instances name, Hashtbl.find_opt b.formals name) with
  | Some (Some (_ :: _ as l)), Some fs ->
      List.map (fun box -> List.mapi (fun i f -> (f, box.(i))) fs @ b.params) l
  | _ -> [ env_of b name ]

(* The largest upper end of [e] over the environments (none: no bound). *)
let upper_over (envs : env list) (e : idx) : int option =
  List.fold_left
    (fun acc env -> match (acc, upper env e) with Some a, Some x -> Some (max a x) | _ -> None)
    (Some 0) envs

(* The selector values a `case` can take: an interval, and for a read of a listing table at a
   bounded position the entries it can read. *)
let selects (env : env) (sel : idx) : int -> bool =
  let lo, hi = eval env sel in
  let within j = j >= lo && match hi with Some h -> j <= h | None -> true in
  match sel with
  | Arr (t, i) -> (
      match Hashtbl.find_opt Sys_ast.listing_tables t with
      | Some entries when Array.length entries > 0 ->
          let li, hi = eval env i in
          let n = Array.length entries in
          let last = match hi with Some h -> min h (n - 1) | None -> n - 1 in
          let seen = Hashtbl.create 16 in
          for k = min li last to last do
            Hashtbl.replace seen entries.(k) ()
          done;
          fun j -> Hashtbl.mem seen j
      | _ -> within)
  | _ -> within

(* [units]: callees before callers (the scheduler's order).  [roots]: units called outside the
   program (a maintenance contract's round), at zero arguments.  A call site counts unless
   it stands in a loop that provably runs no trip or in a `case` arm its selector cannot take;
   a unit with no counted site is not in the result. *)
let compute ~(params : (string * int) list) ~(roots : string list) (units : unit_ list) : t =
  let b =
    {
      boxes = Hashtbl.create 64;
      instances = Hashtbl.create 64;
      formals = Hashtbl.create 64;
      params = List.map (fun (k, v) -> (k, point v)) params;
    }
  in
  List.iter (fun (u : unit_) -> Hashtbl.replace b.formals u.uname u.uformals) units;
  let rec calls_self (self : string) (p : prog) : bool =
    match p with
    | Call (n, _) -> n = self
    | Seq _ -> List.exists (calls_self self) (items p)
    | For (_, _, _, q) | Guard (_, q) | GuardNot (_, q) -> calls_self self q
    | Cases (_, arms) -> List.exists (fun (_, q) -> calls_self self q) arms
    | _ -> false
  in
  List.iter
    (fun (u : unit_) -> if calls_self u.uname u.ubody then Hashtbl.replace b.instances u.uname None)
    units;
  let note (name : string) (args : itv array) =
    match Hashtbl.find_opt b.instances name with
    | Some None -> ()
    | None -> Hashtbl.replace b.instances name (Some [ args ])
    | Some (Some l) ->
        if not (List.mem args l) then
          Hashtbl.replace b.instances name
            (if List.length l >= instance_limit then None else Some (l @ [ args ]))
  in
  (* joins the arguments into the callee's box; true when the box grew *)
  let join ?(widen = false) (name : string) (args : itv list) : bool =
    match Hashtbl.find_opt b.formals name with
    | Some fs when List.length fs = List.length args -> (
        let args = Array.of_list args in
        note name args;
        match Hashtbl.find_opt b.boxes name with
        | None ->
            Hashtbl.replace b.boxes name args;
            true
        | Some old ->
            let grew = ref false in
            let next =
              Array.mapi
                (fun i o ->
                  let h = hull o args.(i) in
                  if h = o then o
                  else begin
                    grew := true;
                    if not widen then h
                    else
                      ( (if fst h < fst o then 0 else fst h),
                        match (snd o, snd h) with Some x, Some y when y > x -> None | _, s -> s )
                  end)
                old
            in
            if !grew then Hashtbl.replace b.boxes name next;
            !grew)
    | _ -> false
  in
  List.iter
    (fun name ->
      match Hashtbl.find_opt b.formals name with
      | Some fs -> ignore (join name (List.map (fun _ -> point 0) fs))
      | None -> ())
    roots;
  let rec has_call (p : prog) : bool =
    match p with
    | Call _ -> true
    | Seq _ -> List.exists has_call (items p)
    | For (_, _, _, q) | Guard (_, q) | GuardNot (_, q) -> has_call q
    | Cases (_, arms) -> List.exists (fun (_, q) -> has_call q) arms
    | _ -> false
  in
  (* the trips walked one by one, per walk of a unit *)
  let fuel = ref 0 in
  let rec walk (self : string) ~(widen : bool) ?(memo = shared ()) (env : env) (p : prog) : bool =
    match p with
    | Skip | Op _ | Def _ | IDef _ -> false
    | Seq _ -> List.fold_left (fun g q -> walk self ~widen ~memo env q || g) false (items p)
    | Guard (_, body) | GuardNot (_, body) -> walk self ~widen ~memo env body
    | For (v, lo, hi, body) -> (
        let llo, hlo = eval_in memo env lo and lhi, hhi = eval_in memo env hi in
        match hhi with
        | Some h when h <= llo -> false (* no trip at any instance *)
        | Some h
          when hlo = Some llo && lhi = h
               && h - llo <= trip_limit
               && h - llo <= !fuel
               && (not widen) && has_call body ->
            (* few trips of known positions: each trip is its own instance of the calls in it *)
            fuel := !fuel - (h - llo);
            let grew = ref false in
            for k = llo to h - 1 do
              if walk self ~widen ((v, point k) :: env) body then grew := true
            done;
            !grew
        | _ -> walk self ~widen ((v, (llo, Option.map (fun h -> h - 1) hhi)) :: env) body)
    | Cases (sel, arms) ->
        let takes = selects env sel in
        List.fold_left
          (fun g (j, body) -> if takes j then walk self ~widen ~memo env body || g else g)
          false arms
    | Call (name, args) ->
        let grew = join ~widen:(widen && name = self) name (List.map (eval_in memo env) args) in
        grew && name = self
  in
  (* callers first: when a unit is walked every instance of it is known (its own calls of
     itself excepted: such a unit is walked over its hull until that is stable) *)
  (* SYSC_C1_STATS=1: each unit's walks and time, the units in the order they are walked *)
  let stats = Sys.getenv_opt "SYSC_C1_STATS" = Some "1" in
  List.iter
    (fun (u : unit_) ->
      if u.uprogram || Hashtbl.mem b.boxes u.uname then begin
        let t0 = Unix.gettimeofday () and walks = ref 0 in
        if Hashtbl.find_opt b.instances u.uname = Some None || u.uprogram then begin
          let rec settle round =
            fuel := trip_fuel;
            incr walks;
            let grew = walk u.uname ~widen:(round >= 64) (env_of b u.uname) u.ubody in
            if grew then settle (round + 1)
          in
          settle 0
        end
        else
          List.iter
            (fun env ->
              fuel := trip_fuel;
              incr walks;
              ignore (walk u.uname ~widen:false env u.ubody))
            (envs_of b u.uname);
        if stats then
          Printf.eprintf "[c1 unit] %s: %d walks, %.1f s, heap %d MB\n%!" u.uname !walks
            (Unix.gettimeofday () -. t0)
            ((Gc.quick_stat ()).Gc.heap_words * 8 / 1048576)
      end)
    (List.rev units);
  b
