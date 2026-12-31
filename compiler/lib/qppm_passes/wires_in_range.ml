(* `wires-in-range`: a wire that stays inside the register on every trip that runs is written so that
   its own range shows it.

   In `for 0 <= i < 4: if i < 3: ... q[i+1]` the wire is at most 3.  A listing keeps the loop and the
   condition apart, and the resource VM bounds an operand over all trips of the loop, where `i + 1`
   reaches 4 and leaves a register of four wires.  The pass writes the wire `(i + 1) mod 4`: 4 is one
   more than its greatest value on the trips that run, so it names the same wire on each of them.

   Only such a wire is rewritten: one whose range, read with every loop variable on its own and without
   the conditions, leaves the program's register.  Its greatest value is found by running the loops and
   the conditions that decide it.  A program whose width or loops are not numbers is left as it is, and
   so is a wire that needs more than [budget] trips.  A loop or an arm that never runs is dropped, and so
   is a gadget that is called only there. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.wires_in_range.cell)

let budget = 200_000

(* what surrounds a statement, outermost first *)
type scope =
  | Trips of string * gexpr * gexpr       (* `for lo <= v < hi` *)
  | Where of gpred * bool                 (* an arm of an `if`: the condition, and whether it holds *)

(* the values of a formal, or of a shift, over the calls: on the trips that run, and with every loop
   variable on its own *)
type span = { runs : Index_range.t; shown : Index_range.t }

let join a b = { runs = Index_range.join a.runs b.runs; shown = Index_range.join a.shown b.shown }

let read_by = function
  | PIsZero e | PNonzero e -> Qppm_hygiene.expr_names e
  | PTestBit (e, k) -> Qppm_hygiene.expr_names e @ Qppm_hygiene.expr_names k

let holds env = function
  | PIsZero e -> Index_range.value env e = 0
  | PNonzero e -> Index_range.value env e <> 0
  | PTestBit (e, k) ->
      let k = Index_range.value env k in
      k < 62 && (Index_range.value env e lsr k) land 1 = 1

(* the variables that decide the value of [e], through the loops and the conditions around it *)
let deciding scopes e =
  let grow known = List.fold_left (fun known scope ->
    let read = match scope with
      | Trips (v, lo, hi) when List.mem v known -> Qppm_hygiene.expr_names lo @ Qppm_hygiene.expr_names hi
      | Where (p, _) when List.exists (fun v -> List.mem v known) (read_by p) -> read_by p
      | _ -> [] in
    List.sort_uniq compare (read @ known)) known scopes in
  let rec closed known = match grow known with
    | more when more = known -> known
    | more -> closed more in
  closed (List.sort_uniq compare (Qppm_hygiene.expr_names e))

(* the least and the greatest value of [e] over the trips that run; (0, 0) when none does *)
let over_runs (formals : (string * span) list) scopes e : Index_range.t =
  let deciding = deciding scopes e and left = ref budget and found = ref None in
  let rec run env = function
    | _ when decr left; !left < 0 -> raise Index_range.Unknown
    | [] ->
        let n = Index_range.value env e in
        found := Some (match !found with None -> (n, n) | Some (a, b) -> (min a n, max b n))
    | Trips (v, lo, hi) :: inner when List.mem v deciding ->
        for n = Index_range.value env lo to Index_range.value env hi - 1 do run ((v, n) :: env) inner done
    | Where (p, wanted) :: inner when List.for_all (fun v -> List.mem v deciding) (read_by p) ->
        if holds env p = wanted then run env inner
    | _ :: inner -> run env inner in
  let rec over_formals env = function
    | [] -> run env scopes
    | (v, span) :: more when List.mem v deciding ->
        (match span.runs with
         | Some (first, last) -> for n = first to last do over_formals ((v, n) :: env) more done
         | None -> raise Index_range.Unknown)
    | _ :: more -> over_formals env more in
  match over_formals [] formals with
  | () -> Some (Option.value !found ~default:(0, 0))
  | exception (Index_range.Unknown | Refused _) -> None

(* whether the block inside [scopes] runs at all; true when that is not known *)
let ever_runs (formals : (string * span) list) scopes : bool =
  let exception Runs in
  let left = ref budget in
  let read = List.concat_map (function
    | Trips (_, lo, hi) -> Qppm_hygiene.expr_names lo @ Qppm_hygiene.expr_names hi
    | Where (p, _) -> read_by p) scopes in
  let rec run env = function
    | _ when decr left; !left < 0 -> raise Runs
    | [] -> raise Runs
    | Trips (v, lo, hi) :: inner ->
        let first = Index_range.value env lo and last = Index_range.value env hi - 1 in
        for n = first to (if List.mem v read then last else min first last) do run ((v, n) :: env) inner done
    | Where (p, wanted) :: inner -> if holds env p = wanted then run env inner in
  let rec over_formals env = function
    | [] -> run env scopes
    | (v, span) :: more when List.mem v read ->
        (match span.runs with
         | Some (first, last) -> for n = first to last do over_formals ((v, n) :: env) more done
         | None -> raise Runs)
    | _ :: more -> over_formals env more in
  match over_formals [] formals with
  | () -> false
  | exception (Runs | Index_range.Unknown | Refused _) -> true

let as_shown (formals : (string * span) list) scopes e : Index_range.t =
  let known = List.fold_left (fun known -> function
    | Trips (v, lo, hi) ->
        let read = Index_range.range (fun v -> Option.join (List.assoc_opt v known)) in
        (v, Index_range.trips (read lo) (read hi)) :: known
    | Where _ -> known) (List.map (fun (v, span) -> (v, span.shown)) formals) scopes in
  Index_range.range (fun v -> Option.join (List.assoc_opt v known)) e

let span_of formals scopes e = { runs = over_runs formals scopes e; shown = as_shown formals scopes e }

let sum a b =
  let add a b = match a, b with
    | Some (a, a'), Some (b, b') -> Some (a + b, a' + b')
    | _ -> None in
  { runs = add a.runs b.runs; shown = add a.shown b.shown }

let zero = { runs = Some (0, 0); shown = Some (0, 0) }

(* the gadgets, each after its callers; None when one calls itself *)
let callers_first (file : qppm_file) body : gadget list option =
  let state = Hashtbl.create 16 and order = ref [] in
  let exception Recursive in
  let rec visit = function
    | App (a, b) | Ite (_, a, b) -> visit a; visit b
    | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b)
    | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> visit b
    | Call (name, _, _) ->
        (match Hashtbl.find_opt state name, find_gadget file name with
         | Some `Open, _ -> raise Recursive
         | None, Some g ->
             Hashtbl.replace state name `Open;
             visit g.gbody;
             Hashtbl.replace state name `Done;
             order := g :: !order
         | _ -> ())
    | Nop | MeasP _ | ParityC _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _ | Rot _ -> () in
  match visit body with () -> Some !order | exception Recursive -> None

(** The program with every such wire rewritten and every such block dropped, and how many there were. *)
let apply (file : qppm_file) : qppm_file * int =
  let rewritten = ref 0 in
  let through width body gadgets =
    let calls : (string, (string * span) list * span) Hashtbl.t = Hashtbl.create 16 in
    let called name formals base =
      Hashtbl.replace calls name (match Hashtbl.find_opt calls name with
        | None -> (formals, base)
        | Some (known, base') -> (List.map2 (fun (v, a) (_, b) -> (v, join a b)) known formals, join base base')) in
    (* [base]: the wire of the program that is wire 0 here *)
    let rec walk formals base scopes p =
      let wire e = match over_runs formals scopes e, as_shown formals scopes e, base.shown with
        | Some (_, last), Some (_, shown), Some (_, base) when last < shown && base + shown >= width ->
            incr rewritten;
            Mod (e, Lit (last + 1))
        | _ -> e in
      let factors = List.map (fun f -> if f.reg = Q then { f with qubit = wire f.qubit } else f) in
      let inside scope b =
        let scopes = scopes @ [ scope ] in
        if b = Nop || ever_runs formals scopes then walk formals base scopes b else (incr rewritten; Nop) in
      let loop again = function Nop -> Nop | b -> again b in
      match p with
      | App (a, b) -> let a = walk formals base scopes a in App (a, walk formals base scopes b)
      | ForRange (v, lo, hi, b) -> loop (fun b -> ForRange (v, lo, hi, b)) (inside (Trips (v, lo, hi)) b)
      | ForRangeH (v, lo, hi, b) -> loop (fun b -> ForRangeH (v, lo, hi, b)) (inside (Trips (v, lo, hi)) b)
      | ForRangeDown (v, hi, b) -> loop (fun b -> ForRangeDown (v, hi, b)) (inside (Trips (v, Lit 0, hi)) b)
      | Ite (c, a, b) -> let a = inside (Where (c, true)) a in Ite (c, a, inside (Where (c, false)) b)
      | Cond (site, b) -> Cond (site, walk formals base scopes b)
      | CondNot (site, b) -> CondNot (site, walk formals base scopes b)
      | Embed (shift, b) -> Embed (shift, walk formals (sum base (span_of formals scopes shift)) scopes b)
      | Call (name, args, at) ->
          (match find_gadget file name with
           | Some g when List.length g.gparams = List.length args ->
               let shift = match at with MapId -> zero | MapShift e -> span_of formals scopes e in
               called name (List.map2 (fun v e -> (v, span_of formals scopes e)) g.gparams args) (sum base shift)
           | _ -> ());
          p
      | MeasP (axis, site) -> MeasP (factors axis, site)
      | Meas (q, c) -> Meas (wire q, c)
      | PpmRot r -> PpmRot { r with paxis = factors r.paxis }
      | FrameP axis -> FrameP (factors axis)
      | FrameC axis -> FrameC (factors axis)
      | Nop | ParityC _ | PrepMagic _ | Gate _ | Rot _ -> p in
    let body = walk [] zero [] body in
    let bodies = List.filter_map (fun g ->
      Option.map (fun (formals, base) -> (g.gname, walk formals base [] g.gbody)) (Hashtbl.find_opt calls g.gname)) gadgets in
    { file with prog_body = Some body
    ; gadgets = List.filter_map (fun g -> match List.assoc_opt g.gname bodies with
        | Some gbody -> Some { g with gbody }
        (* its every call was in a dropped block *)
        | None when List.memq g gadgets -> None
        | None -> Some g) file.gadgets } in
  match Option.map fold file.prog_qubits, file.prog_body with
  | Some (Lit width), Some body ->
      (match callers_first file body with
       | Some gadgets -> let file = through width body gadgets in (file, !rewritten)
       | None -> (file, 0))
  | _ -> (file, 0)
