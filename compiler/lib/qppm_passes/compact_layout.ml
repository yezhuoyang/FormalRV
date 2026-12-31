(* `compact-layout` (.qppm -> .qppm, optional, with --point): the program's registers at their smallest placement.

   The data wires of a program are named by base parameters (`pBase`, `addrZone`, `expWire`, `ctrl`: a name that ends
   in `Base`, `Zone` or `Wire`, or is `ctrl`), and each base starts a register that runs to the next base.  At the
   parameter point this pass reads which wires each top-level statement of the program touches (`footprint`, an
   interval over-approximation; a loop or a call is one statement) and places the registers again, as literals:

   - holes.  A register takes only the wires some statement touches, so a point's slack between two bases goes.
   - live ranges.  Two registers whose statements do not overlap in program order share wires.

   Sound because
   - a register moves rigidly with every parameter that names it, and an access that spans two registers merges them,
     so a difference of bases keeps its value.  `moved_as_planned` re-reads every footprint after the move, and when
     any wire did not move with its register (an address that does not go through a base) the program stays as it was;
   - a wire dead after its register's last statement is measured in Z and flipped back to |0> before the next
     register's first statement, the outcome read by nothing else.  By no-signalling that leaves the state of
     everything still in use as it was, however the wire was entangled, and the new register finds |0>.
   Test: compiler/test/qec_to_sys/compact_layout_tests.ml.  A `prepare` ancilla is not a data wire.  A hot register that a loop holds
   stays held: a loop body is one statement here, so G25 F29's per-subroutine temporaries are not reached. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.compact_layout.cell)
let point : (string * int) list ref = ref []

exception Opaque of string

(* intervals, inclusive; every term is a natural *)
let rec ev (env : (string * (int * int)) list) (e : gexpr) : int * int =
  match e with
  | Lit n -> (n, n)
  | Var v -> ( match List.assoc_opt v env with Some i -> i | None -> raise (Opaque ("no value of " ^ v)))
  | Add (a, b) ->
      let l1, h1 = ev env a and l2, h2 = ev env b in
      (l1 + l2, h1 + h2)
  | Sub (a, b) ->
      let l1, h1 = ev env a and l2, h2 = ev env b in
      (max 0 (l1 - h2), max 0 (h1 - l2))
  | Mul (a, b) ->
      let l1, h1 = ev env a and l2, h2 = ev env b in
      (l1 * l2, h1 * h2)
  | Pow (a, b) ->
      let l1, h1 = ev env a and l2, h2 = ev env b in
      if h2 > 62 || (h1 > 1 && float_of_int h2 *. log (float_of_int h1) > 42.) then
        raise (Opaque "a large power");
      let pw x n =
        let rec go acc i = if i = 0 then acc else go (acc * x) (i - 1) in
        go 1 n
      in
      (pw l1 l2, pw h1 h2)
  | Div (a, b) ->
      let l1, h1 = ev env a and l2, h2 = ev env b in
      if l2 <= 0 then (0, h1) else (l1 / h2, h1 / l2)
  | Mod (a, b) ->
      let l1, h1 = ev env a and l2, h2 = ev env b in
      if l2 = h2 && l2 > 0 && l1 / l2 = h1 / l2 then (l1 mod l2, h1 mod l2) else (0, max 0 (min h1 (h2 - 1)))
  | IfLt (_, _, x, y) ->
      let l1, h1 = ev env x and l2, h2 = ev env y in
      (min l1 l2, max h1 h2)
  | Arr _ | TableMax _ | RecBand _ | Sum _ -> raise (Opaque "a table read or a sum in an address")

let merge_ivs (l : (int * int) list) : (int * int) list =
  let rec go = function
    | (a, b) :: (c, d) :: r when c <= b + 1 -> go ((a, max b d) :: r)
    | x :: r -> x :: go r
    | [] -> []
  in
  go (List.sort_uniq compare l)

(* The data wires a statement touches.  Arguments that have no value (a big modulus) stay out of a callee's values:
   an address that reads one is `Opaque`. *)
let footprint ?(leaf : string -> gexpr -> int * int -> unit = fun _ _ _ -> ()) ?(unroll = 0) (f : qppm_file)
    (globals : (string * (int * int)) list) (body : ast) : (int * int) list =
  let memo = Hashtbl.create 256 and walks = ref 0 and inside = ref "program" in
  let rec walk env depth (p : ast) : (int * int) list =
    let at q =
      let i = ev env q in
      leaf !inside q i;
      i
    in
    let factors fs =
      List.filter_map (fun (x : pfactor) -> if x.reg = Q then Some (at x.qubit) else None) fs
    in
    match p with
    | Nop | PrepMagic _ | ParityC _ -> []
    | App (a, b) -> merge_ivs (walk env depth a @ walk env depth b)
    | Ite (g, a, b) -> (
        (* a guard with a known value takes its arm, which ends a recursion on its rank *)
        let known =
          try
            match g with
            | PIsZero e ->
                let l, h = ev env e in
                if h = 0 then Some true else if l > 0 then Some false else None
            | PNonzero e ->
                let l, h = ev env e in
                if l > 0 then Some true else if h = 0 then Some false else None
            | PTestBit _ -> None
          with Opaque _ -> None
        in
        match known with
        | Some true -> walk env depth a
        | Some false -> walk env depth b
        | None -> merge_ivs (walk env depth a @ walk env depth b))
    | Cond (_, a) | CondNot (_, a) -> walk env depth a
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        let l, l' = ev env lo and h', h = ev env hi in
        if h <= l then []
        else if l = l' && h = h' && h - l <= unroll then trips env depth v l (h - 1) b
        else walk ((v, (l, h - 1)) :: env) depth b
    | ForRangeDown (v, n, b) ->
        let h', h = ev env n in
        if h <= 0 then []
        else if h = h' && h <= unroll then trips env depth v 0 (h - 1) b
        else walk ((v, (0, h - 1)) :: env) depth b
    | MeasP (fs, _) | FrameP fs | FrameC fs -> factors fs
    | Meas (q, _) -> [ at q ]
    | PpmRot { paxis; _ } -> factors paxis
    | Call (name, args, MapShift sh) -> shifted env sh (walk env depth (Call (name, args, MapId)))
    | Embed (sh, b) -> shifted env sh (walk env depth b)
    | Call (name, args, MapId) -> (
        incr walks;
        if !walks > 2_000_000 then raise (Opaque "the footprint walk ran out of budget");
        if depth > 64 then raise (Opaque "a deep recursion");
        match find_gadget f name with
        | None -> raise (Opaque ("a call of no gadget: " ^ name))
        | Some g when List.length g.gparams <> List.length args -> raise (Opaque ("the arity of " ^ name))
        | Some g -> (
            let values = List.map (fun a -> try Some (ev env a) with Opaque _ -> None) args in
            let key =
              String.concat ","
                (name :: List.map (function Some (a, b) -> Printf.sprintf "%d:%d" a b | None -> "?") values)
            in
            match Hashtbl.find_opt memo key with
            | Some r -> r
            | None ->
                let inner =
                  List.concat
                    (List.map2 (fun x v -> match v with Some i -> [ (x, i) ] | None -> []) g.gparams values)
                in
                let local = List.filter (fun (n, _) -> not (List.mem n g.gparams)) globals in
                let outer = !inside in
                inside := name;
                let r = walk (inner @ local) (depth + 1) g.gbody in
                inside := outer;
                Hashtbl.replace memo key r;
                r))
    | Gate _ | Rot _ -> raise (Opaque "a circuit leaf")
  (* `unroll`: a loop of at most that many trips, at bounds that are numbers, walked trip by trip, so a level index
     is a number where its inner range reads it (`r*2^s` with `r < n/2^s`) *)
  and trips env depth v a b body =
    let rec go i acc = if i > b then acc else go (i + 1) (walk ((v, (i, i)) :: env) depth body @ acc) in
    merge_ivs (go a [])
  (* `@ shift(e)`: the callee's wire w is the caller's w + e *)
  and shifted env sh ivs =
    let l, h = ev env sh in
    merge_ivs (List.map (fun (a, b) -> (a + l, b + h)) ivs)
  in
  walk globals 0 body

let rec items = function App (a, b) -> items a @ items b | Nop -> [] | p -> [ p ]

let is_base (n : string) =
  n = "ctrl" || List.exists (fun s -> String.ends_with ~suffix:s n) [ "Base"; "Zone"; "Wire" ]

(* A register group: base-free placement data. *)
type group = {
  mutable lo : int;
  mutable hi : int;
  mutable first : int;
  mutable last : int;
  mutable bases : string list;
  mutable new_lo : int;
}

type report = { mutable before : int; mutable after : int; mutable resets : int; mutable notes : string list }

let binder = "rvCompact"

let reset_loop ~(wire : int) ~(count : int) ~(record : gexpr) : ast =
  let at e = Add (e, Var binder) in
  let site = { cidx = at record; creg = C } in
  ForRange
    ( binder,
      Lit 0,
      Lit count,
      seq_all
        [
          MeasP ([ { qubit = at (Lit wire); kind = Z; reg = Q; sel = None } ], site);
          Cond (site, FrameP [ { qubit = at (Lit wire); kind = X; reg = Q; sel = None } ]);
        ] )

(* Per subroutine (G25 F29: temporaries freed between subroutines).  A program whose body is one call (Gidney2025's
   `gOnePrime(0, cb)`) has one statement, so no two registers could share.  Its callee's body, the call's arguments
   in place of its formals, is the same program, and its statements are the subroutines: the pass reads and places
   that body.  Not when an argument names a binder of the callee's body (it would be captured). *)
let rec binders = function
  | App (a, b) | Ite (_, a, b) -> binders a @ binders b
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> v :: binders b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> binders b
  | _ -> []

let rec free_vars = function
  | Var v -> [ v ]
  | Lit _ -> []
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> free_vars a @ free_vars b
  | IfLt (a, b, c, d) -> free_vars a @ free_vars b @ free_vars c @ free_vars d
  | _ -> [ "" ]

let subroutines (f : qppm_file) (body : ast) : ast option =
  match items body with
  | [ Call (name, args, MapId) ] ->
      Option.bind (find_gadget f name) (fun (g : gadget) ->
          let bound = binders g.gbody in
          if
            List.length g.gparams <> List.length args
            || List.exists (fun a -> List.exists (fun v -> v = "" || List.mem v bound) (free_vars a)) args
          then None
          else
            let inlined = map_exprs (Prog.subst_e (List.combine g.gparams args)) g.gbody in
            if List.length (items inlined) > 1 then Some inlined else None)
  | _ -> None

(* The gadgets with the moved bases' new values as literals, but where a gadget formal of the same name shadows
   the base (also `zone-to-use`). *)
let moved_gadgets (f : qppm_file) (moved : (string * int) list) : gadget list =
  let sub = List.map (fun (n, v) -> (n, Lit v)) moved in
  List.map
    (fun (g : gadget) ->
      let env = List.filter (fun (n, _) -> not (List.mem n g.gparams)) sub in
      { g with gbody = map_exprs (Prog.subst_e env) g.gbody })
    f.gadgets

let apply (f : qppm_file) : qppm_file * report =
  let rep = { before = 0; after = 0; resets = 0; notes = [] } in
  let note m =
    rep.notes <- m :: rep.notes;
    (f, rep)
  in
  let values = List.map (fun (n, v) -> (n, (v, v))) !point in
  let body = Option.map (fun b -> Option.value ~default:b (subroutines f b)) f.prog_body in
  match (body, f.prog_qubits, f.prog_bits) with
  | Some body, Some nq, Some nc -> (
      try
        let stmts = Array.of_list (items body) in
        let prints = Array.map (footprint f values) stmts in
        (* the register's size, when the point names it; else what the footprints reach *)
        let reach =
          Array.fold_left (fun m ivs -> List.fold_left (fun m (_, b) -> max m (b + 1)) m ivs) 0 prints
        in
        let top = match ev values nq with a, b when a = b -> a | _ -> reach | exception Opaque _ -> reach in
        (* an interval's hull past the register's end touches nothing there *)
        let prints =
          Array.map
            (fun ivs ->
              merge_ivs
                (List.filter_map (fun (a, b) -> if a >= top then None else Some (a, min b (top - 1))) ivs))
            prints
        in
        rep.before <- top;
        rep.after <- top;
        let bases =
          List.filter_map
            (fun n -> if is_base n then Option.map (fun v -> (n, v)) (List.assoc_opt n !point) else None)
            f.params
        in
        let bases = List.filter (fun (_, v) -> v < top) bases in
        if bases = [] then note "no base parameters at the point"
        else begin
          (* registers: one per distinct base value, and the wires below the lowest base stay put *)
          let starts = Array.of_list (0 :: List.sort_uniq compare (List.map snd bases)) in
          let starts = Array.of_list (List.sort_uniq compare (Array.to_list starts)) in
          let n = Array.length starts in
          let region w =
            let rec go i = if i + 1 < n && starts.(i + 1) <= w then go (i + 1) else i in
            go 0
          in
          let parent = Array.init n Fun.id in
          let rec find i =
            if parent.(i) = i then i
            else (
              parent.(i) <- find parent.(i);
              parent.(i))
          in
          let union a b =
            let a = find a and b = find b in
            if a <> b then parent.(max a b) <- min a b
          in
          Array.iter
            (List.iter (fun (a, b) ->
                 for i = region a to region b - 1 do
                   union i (i + 1)
                 done))
            prints;
          (* groups over what is touched *)
          let groups = Hashtbl.create 16 in
          let group i =
            match Hashtbl.find_opt groups i with
            | Some g -> g
            | None ->
                let g = { lo = max_int; hi = -1; first = max_int; last = -1; bases = []; new_lo = 0 } in
                Hashtbl.replace groups i g;
                g
          in
          Array.iteri
            (fun s ivs ->
              List.iter
                (fun (a, b) ->
                  let g = group (find (region a)) in
                  g.lo <- min g.lo a;
                  g.hi <- max g.hi b;
                  g.first <- min g.first s;
                  g.last <- max g.last s)
                ivs)
            prints;
          List.iter
            (fun (name, v) ->
              let g = group (find (region v)) in
              g.bases <- name :: g.bases)
            bases;
          let lowest (g : group) =
            List.fold_left (fun m (x, v) -> if List.mem x g.bases then min m v else m) max_int bases
          in
          let touched = Hashtbl.fold (fun _ g acc -> if g.hi >= 0 then g :: acc else acc) groups [] in
          (* in the registers' own order: a gadget's carried precondition orders its bases (`addrBase + a <= ppBase`),
            and a register placed below an earlier one would make it false at the calls, a contradiction every
            later proof would read *)
          let touched = List.sort (fun a b -> compare (a.lo, a.first) (b.lo, b.first)) touched in
          (* the group of the wires under the lowest base has no parameter to move it *)
          let pinned (g : group) = g.bases = [] || g.lo < lowest g in
          let placed = ref [] and resets = Hashtbl.create 16 in
          let overlaps (a, b) (c, d) = a <= d && c <= b in
          let place (g : group) =
            let width = g.hi - g.lo in
            let holders = List.filter (fun h -> h.first <= g.last && g.first <= h.last) !placed in
            let rec fit a =
              match
                List.find_opt (fun h -> overlaps (a, a + width) (h.new_lo, h.new_lo + (h.hi - h.lo))) holders
              with
              | Some h -> fit (h.new_lo + (h.hi - h.lo) + 1)
              | None -> a
            in
            (* no base goes below zero *)
            let least = if pinned g then g.lo else g.lo - lowest g in
            g.new_lo <- (if pinned g then g.lo else fit least);
            if
              pinned g
              && List.exists (fun h -> overlaps (g.lo, g.hi) (h.new_lo, h.new_lo + (h.hi - h.lo))) holders
            then raise (Opaque "a register with no base parameter is in the way");
            (* the wires an earlier register held *)
            List.iter
              (fun h ->
                if h.last < g.first then begin
                  let hl = h.new_lo and hh = h.new_lo + (h.hi - h.lo) in
                  let a = max g.new_lo hl and b = min (g.new_lo + width) hh in
                  if a <= b then
                    Hashtbl.replace resets g.first
                      ((a, b) :: Option.value ~default:[] (Hashtbl.find_opt resets g.first))
                end)
              !placed;
            placed := g :: !placed
          in
          (* pinned registers first, so nothing lands on them *)
          List.iter place (List.filter pinned touched);
          List.iter place (List.filter (fun g -> not (pinned g)) touched);
          let new_top = List.fold_left (fun m g -> max m (g.new_lo + (g.hi - g.lo) + 1)) 0 touched in
          let delta (g : group) = g.new_lo - g.lo in
          let moved =
            List.concat_map
              (fun (name, v) ->
                let g = group (find (region v)) in
                if g.hi < 0 then [ (name, new_top) ] else [ (name, v + delta g) ])
              bases
          in
          (* every wire moved with its register *)
          let new_values =
            List.map
              (fun (n, i) -> match List.assoc_opt n moved with Some v -> (n, (v, v)) | None -> (n, i))
              values
          in
          let expected =
            Array.map
              (fun ivs ->
                merge_ivs
                  (List.map
                     (fun (a, b) ->
                       let d = delta (group (find (region a))) in
                       (a + d, b + d))
                     ivs))
              prints
          in
          let again =
            Array.map
              (fun s ->
                merge_ivs
                  (List.filter_map
                     (fun (a, b) -> if a >= new_top then None else Some (a, min b (new_top - 1)))
                     (footprint f new_values s)))
              stmts
          in
          if expected <> again then note "an address does not move with its base: left as it was"
          else if new_top >= top && Hashtbl.length resets = 0 then note "no wire to save"
          else begin
            let sub = List.map (fun (n, v) -> (n, Lit v)) moved in
            let total = ref 0 in
            let top_item s p =
              let ahead =
                List.map
                  (fun (a, b) ->
                    let count = b - a + 1 in
                    let loop = reset_loop ~wire:a ~count ~record:(Add (nc, Lit !total)) in
                    total := !total + count;
                    rep.resets <- rep.resets + count;
                    loop)
                  (merge_ivs (Option.value ~default:[] (Hashtbl.find_opt resets s)))
              in
              ahead @ [ map_exprs (Prog.subst_e sub) p ]
            in
            let body = List.concat (List.mapi top_item (Array.to_list stmts)) in
            (* a record index with a moved base can only have moved within what the header holds when it moved down;
              one that moved up takes the header with it *)
            let up = List.fold_left (fun m (n, v) -> max m (v - List.assoc n !point)) 0 moved in
            rep.after <- new_top;
            ( {
                f with
                gadgets = moved_gadgets f moved;
                prog_body = Some (seq_all body);
                prog_qubits = Some (Lit new_top);
                prog_bits = Some (Add (nc, Lit (!total + up)));
              },
              rep )
          end
        end
      with Opaque m -> note ("left as it was: " ^ m))
  | _ -> note "no program header"
