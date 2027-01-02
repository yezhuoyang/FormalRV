(* `walk one-record <root>`: every source cell named inside the call subtree
   of the gadget [root] is one record (Event_index.ppm_one_record). *)
open Formalrv_compile
open Qppm_ast
module Names = Walk_costs.Names

let refuse root fmt = Printf.ksprintf (fun s -> invalid_arg ("qppm plan: one-record " ^ root ^ ": " ^ s)) fmt
let callees p = Formal_roles.callees (Qppm_exprs.calls p)

(* The gadgets [root] reaches by its calls, named statically. A source-record
   site in their bodies names the one record, and their formals place no
   record. A merge of record identities adds dependencies and never removes one
   (FormalRV.Resource.Runtime.valid_of_rename) as long as it is a renaming:
   every access to a merged cell must use the one record. That holds when no
   cell named inside the subtree is also named outside it, which [check]
   establishes before planning, and when no gadget of the subtree but [root] is
   called from outside it, which is established here: an access then uses the
   one record exactly when it lies under a call of [root]. *)
let gadgets (file : qppm_file) root =
  let body name =
    match List.find_opt (fun (g : gadget) -> g.gname = name) file.gadgets with
    | Some g -> g.gbody
    | None -> invalid_arg ("qppm plan: one-record: unknown gadget " ^ name)
  in
  let rec close seen = function
    | [] -> seen
    | n :: rest when Names.mem n seen -> close seen rest
    | n :: rest -> close (Names.add n seen) (Names.elements (callees (body n)) @ rest)
  in
  let inside = close Names.empty [ root ] in
  (* the runs of the program's own statements are labelled "program#k" *)
  if Names.mem Unit_keys.program_name inside then refuse root "a gadget of the subtree is named program";
  let check where p =
    match Names.choose_opt (Names.inter (callees p) (Names.remove root inside)) with
    | None -> ()
    | Some n -> refuse root "%s calls %s, a gadget of the subtree, from outside it" where n
  in
  Option.iter (check "the program") file.prog_body;
  List.iter (fun (g : gadget) -> if not (Names.mem g.gname inside) then check g.gname g.gbody) file.gadgets;
  inside

(* A body without the statements that name no source record and make no call. *)
let rec prune p =
  let names_cell fs =
    List.exists (fun (f : pfactor) -> match f.sel with Some { creg = C; _ } -> true | _ -> false) fs
  in
  let keep_if test = if test then p else Nop in
  let around b rebuild = match prune b with Nop -> Nop | b -> rebuild b in
  match p with
  | App (a, b) -> ( match (prune a, prune b) with Nop, x | x, Nop -> x | a, b -> App (a, b))
  | Ite (c, a, b) -> ( match (prune a, prune b) with Nop, Nop -> Nop | a, b -> Ite (c, a, b))
  | ForRange (v, lo, hi, b) -> around b (fun b -> ForRange (v, lo, hi, b))
  | ForRangeH (v, lo, hi, b) -> around b (fun b -> ForRangeH (v, lo, hi, b))
  | ForRangeDown (v, hi, b) -> around b (fun b -> ForRangeDown (v, hi, b))
  | Embed (o, b) -> around b (fun b -> Embed (o, b))
  | Cond (({ creg = C; _ } as s), b) -> Cond (s, prune b)
  | CondNot (({ creg = C; _ } as s), b) -> CondNot (s, prune b)
  | Cond (s, b) -> around b (fun b -> Cond (s, b))
  | CondNot (s, b) -> around b (fun b -> CondNot (s, b))
  | Call _ | Meas _ -> p
  | MeasP (fs, s) -> keep_if (s.creg = C || names_cell fs)
  | ParityC (_, _, src, _, dst) -> keep_if (src.creg = C || dst.creg = C)
  | PpmRot r -> keep_if (names_cell r.paxis)
  | FrameP fs | FrameC fs -> keep_if (names_cell fs)
  | Nop | PrepMagic _ | Gate _ | Rot _ -> Nop

(* One run of the program. [on_cell inside span] for each cell named; [on_root]
   around each call of [root] from outside. *)
type visitor = { on_cell : bool -> int * int -> unit; on_root : (unit -> unit) -> unit }

type walker = {
  root : string;
  bodies : (string, string list * ast) Hashtbl.t;
  globals : (string * (int * int) option) list;
  eval : (string * (int * int) option) list -> Gexpr.expr -> (int * int) option;
  trips : int;
  depth : int;
  budget : int;
  mutable steps : int;
}

(* Where a walk is: inside a call of [root] or not, how many calls deeper it may
   go, and the gadget it is in. *)
type place = { inside : bool; fuel : int; where : string }

let rec walk w visit place env p =
  w.steps <- w.steps + 1;
  if w.steps > w.budget then refuse w.root "more than %d steps" w.budget;
  let go = walk w visit place in
  let need what env e =
    match w.eval env e with
    | Some span -> span
    | None -> refuse w.root "%s %s in %s is not given by the inputs" what (Gexpr.pp e) place.where
  in
  let bound = need "the loop bound" env in
  let site (s : csite) =
    if s.creg = C then visit.on_cell place.inside (need "the source record index" env s.cidx)
  in
  let selectors = List.iter (fun (f : pfactor) -> Option.iter site f.sel) in
  let loop v (lo1, lo2) (hi1, hi2) b =
    if lo1 = lo2 && hi1 = hi2 && ((not place.inside) || hi1 - lo1 <= w.trips) then
      for i = lo1 to hi1 - 1 do
        go ((v, Some (i, i)) :: env) b
      done
    else if not place.inside then refuse w.root "a loop of %s with bounds the inputs do not fix" place.where
    else if lo1 <= hi2 - 1 then go ((v, Some (lo1, hi2 - 1)) :: env) b
  in
  match p with
  | Nop | PrepMagic _ | Gate _ | Rot _ -> ()
  | App (a, b) ->
      go env a;
      go env b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
      let hi = bound hi in
      loop v (bound lo) hi b
  | ForRangeDown (v, hi, b) -> loop v (0, 0) (bound hi) b
  | Ite (c, a, b) ->
      let taken = Index_spans.decide (w.eval env) c in
      if taken <> Some false then go env a;
      if taken <> Some true then go env b
  | Cond (s, b) | CondNot (s, b) ->
      site s;
      go env b
  | Embed (_, b) -> go env b
  | MeasP (fs, s) ->
      selectors fs;
      site s
  | Meas (_, d) -> site { cidx = d; creg = C }
  | ParityC (v, n, src, _, dst) ->
      (if src.creg = C then
         let _, most = need "the parity count" env n in
         if most > 0 then
           visit.on_cell place.inside
             (need "the parity source index" ((v, Some (0, most - 1)) :: env) src.cidx));
      site dst
  | PpmRot r -> selectors r.paxis
  | FrameP fs | FrameC fs -> selectors fs
  | Call (raw, args, _) -> call w visit place env (Prog.callee_of raw) args

and call w visit place env n args =
  if place.fuel <= 0 then refuse w.root "calls deeper than %d" w.depth;
  let params, b =
    match Hashtbl.find_opt w.bodies n with Some g -> g | None -> refuse w.root "unknown gadget %s" n
  in
  if List.length params <> List.length args then refuse w.root "call arity of %s" n;
  let env = List.combine params (List.map (w.eval env) args) @ w.globals in
  let callee inside = walk w visit { inside; fuel = place.fuel - 1; where = n } env b in
  if (not place.inside) && n = w.root then visit.on_root (fun () -> callee true) else callee place.inside

(* No source cell named inside a call of [root] (from outside the subtree) is
   named anywhere else. The program is run from its body at the inputs, every
   call followed: outside the subtree every loop trip and every branch a
   predicate leaves open is taken with its values, so each cell named outside is
   its exact index; inside a call of [root] a loop of more than [trips] trips
   binds its variable to the span of its trips, and an undecided branch takes
   both, so the span of the indices named under each call holds every cell the
   call names. Every source-record site is counted (guards, measurement
   selectors and results, `measure ... -> c[..]`, parity sources over the whole
   count and parity results, frame and rotation selectors), whether or not a
   later extraction reads it. A cell index or loop bound the inputs do not give,
   a call depth past [depth], or more than [budget] steps is refused; so is an
   outside cell at or past Event_index.ppm_one_record. A first pass finds the
   spans under the calls of [root]; a second compares every cell named outside
   with them. Returns the number of calls of [root] and of outside cell indices
   compared. *)
let check ?(trips = 64) ?(depth = 256) ?(budget = 2_000_000_000) ~point ~arrays ~unknown_tables
    (file : qppm_file) root =
  let bodies = Hashtbl.create 64 in
  List.iter (fun (g : gadget) -> Hashtbl.replace bodies g.gname (g.gparams, prune g.gbody)) file.gadgets;
  let main =
    match file.prog_body with Some b -> prune b | None -> refuse root "the program body is absent"
  in
  let globals = List.map (fun (v, n) -> (v, Some (n, n))) point in
  let eval = Index_spans.eval ~arrays ~unknown:unknown_tables in
  let w = { root; bodies; globals; eval; trips; depth; budget; steps = 0 } in
  let run visit = walk w visit { inside = false; fuel = depth; where = "the program" } globals main in
  let spans = ref [] and current = ref None and calls = ref 0 in
  run
    {
      on_cell =
        (fun inside (lo, hi) ->
          if inside then
            current := Some (match !current with None -> (lo, hi) | Some (a, b) -> (min a lo, max b hi)));
      on_root =
        (fun callee ->
          incr calls;
          current := None;
          callee ();
          Option.iter (fun s -> spans := s :: !spans) !current);
    };
  if !calls = 0 then refuse root "the program never calls it";
  let merged = Index_spans.merge !spans and compared = ref 0 in
  run
    {
      on_cell =
        (fun inside (lo, hi) ->
          if not inside then begin
            incr compared;
            if hi >= Event_index.ppm_one_record then
              refuse root "a source record index %d at or past the one record's" hi;
            if Index_spans.meets merged (lo, hi) then
              refuse root "a source record named outside its calls (index %d to %d) is also named inside one"
                lo hi
          end);
      on_root = ignore;
    };
  (!calls, !compared)
