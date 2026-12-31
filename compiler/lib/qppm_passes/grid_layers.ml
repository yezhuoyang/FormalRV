(* The grid-layers pass (`--opt grid-layers`), a .qppm -> .qppm rewrite before R1
   (docs/design/QPPM_TO_QEC_PASSES.md §8.5).

   A nest `for a < A: for b < B: body` whose trips are diagonal on the data register runs its
   trips one after another: the scheduler gives each trip its own period.  When every data-qubit index of the
   body names exactly one of the two binders (a "row" qubit or a "column" qubit), the trips of one
   diagonal of the grid touch pairwise different data qubits.  The pass enumerates the same pairs
   diagonal by diagonal: with R = rows <= S = columns, layer l < S pairs row r with column
   (r + l) mod S, written as a test on the binders (column r + l, or r + l - S past the last
   column), so no index carries a remainder and every trip count is a constant.  The layer loop is
   serial; the row loop's binder ends in `__par`, the mark of trips that may run at once.  A grid of
   R x S trips then takes about S trip periods instead of R*S.

   Soundness (the rewrite changes the order of the trips, never the set):
   - every quantum operation of a trip on the data register is diagonal (a Z factor of a
     measurement or frame), so trips commute on the data register;
   - every ancilla a trip prepares or measures, and every record it writes, is indexed by both
     binders, so trips use disjoint ancillas and records (the original program's own indices,
     enumerated over the same pairs);
   - a trip reads only records it wrote itself, or records of a register the nest never writes;
   - the map (l, r) -> (r, (r + l) mod S) is a bijection from [0, S) x [0, R) onto the grid when
     R <= S, and the two orientations are chosen by `if R - S = 0` (truncated) at run time when the
     sizes are symbolic.
   Parallel trips must also touch different physical qubits (rows and columns in disjoint
   registers); the system VM checks exclusive use, so a program violating it is refused there,
   never mis-scheduled.

   A nest that does not match is left unchanged; nothing here reads a gadget's name. *)

open Gexpr
open Qppm_ast

exception Unsupported of string

let enabled () = !(Optional_passes.grid_layers.cell)

(* Expressions. *)

let rec mentions v = function
  | Var x -> String.equal x v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      mentions v a || mentions v b
  | Arr (_, e) | TableMax (_, e) -> mentions v e
  | IfLt (a, b, c, d) -> mentions v a || mentions v b || mentions v c || mentions v d
  | RecBand (a, b, c) -> mentions v a || mentions v b || mentions v c
  | Sum (x, n, e) -> mentions v n || ((not (String.equal x v)) && mentions v e)

let rec subst v r e =
  let s = subst v r in
  match e with
  | Var x when String.equal x v -> r
  | Var _ | Lit _ -> e
  | Add (a, b) -> Add (s a, s b)
  | Sub (a, b) -> Sub (s a, s b)
  | Mul (a, b) -> Mul (s a, s b)
  | Pow (a, b) -> Pow (s a, s b)
  | Div (a, b) -> Div (s a, s b)
  | Mod (a, b) -> Mod (s a, s b)
  | Arr (n, x) -> Arr (n, s x)
  | TableMax (n, x) -> TableMax (n, s x)
  | IfLt (a, b, c, d) -> IfLt (s a, s b, s c, s d)
  | RecBand (a, b, c) -> RecBand (s a, s b, s c)
  | Sum (x, n, body) -> Sum (x, s n, if String.equal x v then body else s body)

let subst_pred v r = function
  | PIsZero e -> PIsZero (subst v r e)
  | PNonzero e -> PNonzero (subst v r e)
  | PTestBit (a, b) -> PTestBit (subst v r a, subst v r b)

let subst_site v r (c : csite) = { c with cidx = subst v r c.cidx }

let subst_factor v r (f : pfactor) =
  { f with qubit = subst v r f.qubit; sel = Option.map (subst_site v r) f.sel }

let rec subst_ast v r p =
  let s = subst v r and sa = subst_ast v r in
  let under x body = if String.equal x v then body else sa body in
  match p with
  | Nop -> Nop
  | App (a, b) -> App (sa a, sa b)
  | ForRange (x, lo, hi, b) -> ForRange (x, s lo, s hi, under x b)
  | ForRangeH (x, lo, hi, b) -> ForRangeH (x, s lo, s hi, under x b)
  | ForRangeDown (x, hi, b) -> ForRangeDown (x, s hi, under x b)
  | Ite (pr, a, b) -> Ite (subst_pred v r pr, sa a, sa b)
  | Cond (c, b) -> Cond (subst_site v r c, sa b)
  | CondNot (c, b) -> CondNot (subst_site v r c, sa b)
  | Embed (e, b) -> Embed (s e, sa b)
  | Call (n, args, m) ->
      Call (n, List.map s args, match m with MapId -> MapId | MapShift e -> MapShift (s e))
  | MeasP (fs, c) -> MeasP (List.map (subst_factor v r) fs, subst_site v r c)
  | ParityC (x, n, src, mask, dst) ->
      if String.equal x v then ParityC (x, s n, src, mask, subst_site v r dst)
      else ParityC (x, s n, subst_site v r src, subst_pred v r mask, subst_site v r dst)
  | Meas (q, d) -> Meas (s q, s d)
  | PrepMagic (sp, e) -> PrepMagic (sp, s e)
  | PpmRot x ->
      PpmRot
        {
          x with
          paxis = List.map (subst_factor v r) x.paxis;
          pexp = s x.pexp;
          pmagic = s x.pmagic;
          anc_lo = s x.anc_lo;
          anc_hi = s x.anc_hi;
          c_lo = s x.c_lo;
          c_hi = s x.c_hi;
        }
  | FrameP fs -> FrameP (List.map (subst_factor v r) fs)
  | FrameC fs -> FrameC (List.map (subst_factor v r) fs)
  | Gate _ | Rot _ -> raise (Unsupported "a circuit leaf inside a grid")

(* The trip body: diagonal on the data register, own ancillas and records. *)

(* The records and ancillas one trip writes, as (register, index); reads are checked against them. *)
type trip = { mutable written : (creg * expr) list; mutable anc : expr list; mutable foreign : creg list }

let fail fmt = Printf.ksprintf (fun m -> raise (Unsupported m)) fmt

let check_trip a b body =
  let t = { written = []; anc = []; foreign = [] } in
  let both e = mentions a e && mentions b e in
  let data e =
    match (mentions a e, mentions b e) with
    | true, false | false, true -> ()
    | _ -> fail "a data index names both or neither of the grid's binders"
  in
  (* A read of a record the trip wrote before it, or of a register the nest never writes
     (checked once the whole trip is known). *)
  let own_read (c : csite) =
    if not (List.exists (fun (r, i) -> r = c.creg && i = c.cidx) t.written) then
      t.foreign <- c.creg :: t.foreign
  in
  let write (c : csite) =
    if not (both c.cidx) then fail "a trip writes a record not indexed by both binders";
    t.written <- (c.creg, c.cidx) :: t.written
  in
  let factor ~frame (f : pfactor) =
    Option.iter own_read f.sel;
    match f.reg with
    | Q ->
        if f.kind <> Z then
          fail "a %s on the data register is not diagonal"
            (if frame then "frame factor" else "measured factor");
        data f.qubit
    | Anc -> if not (both f.qubit) then fail "an ancilla not indexed by both binders"
  in
  let rec go = function
    | Nop -> ()
    | App (x, y) ->
        go x;
        go y
    | Ite (_, x, y) ->
        go x;
        go y
    | Cond (c, x) ->
        own_read c;
        go x
    | CondNot (c, x) ->
        own_read c;
        go x
    | MeasP (fs, dst) ->
        List.iter (factor ~frame:false) fs;
        write dst
    | Meas (q, d) ->
        data q;
        write { creg = C; cidx = d }
    | ParityC (_, _, _, _, dst) -> write dst
    | PrepMagic (YPlus, e) ->
        if not (both e) then fail "an ancilla not indexed by both binders";
        t.anc <- e :: t.anc
    | PrepMagic _ -> fail "a magic state inside a grid"
    | FrameP fs | FrameC fs -> List.iter (factor ~frame:true) fs
    | ForRange _ | ForRangeH _ | ForRangeDown _ -> fail "a loop inside a grid trip"
    | Embed _ -> fail "an embedding inside a grid trip"
    | Call _ -> fail "a call inside a grid trip"
    | PpmRot _ -> fail "a rotation inside a grid trip"
    | Gate _ | Rot _ -> fail "a circuit leaf inside a grid trip"
  in
  go body;
  if List.exists (fun r -> List.exists (fun (w, _) -> w = r) t.written) t.foreign then
    fail "a trip reads a record of a register the grid writes, not its own";
  (* A parity step's family is read from a register the nest must not write. *)
  let rec families = function
    | App (x, y) | Ite (_, x, y) ->
        families x;
        families y
    | Cond (_, x) -> families x
    | ParityC (_, _, src, _, _) ->
        if List.exists (fun (r, _) -> r = src.creg) t.written then
          fail "a record parity reads a register the grid writes"
    | _ -> ()
  in
  families body

(* The rewrite. *)

let counter = ref 0

(* Rows r < R, columns s < S, R <= S assumed by the caller's orientation.  Layer l < S runs every
   row r in parallel with column r + l, or r + l - S once that passes the last column: both trip
   counts are constants (S layers, R rows), and the column choice is a test on the two binders
   (R1 lowers it to 0/1 guard loops), so no index carries a remainder. *)
let layers ~row ~col ~rows ~cols body =
  incr counter;
  let n = !counter in
  let l = Printf.sprintf "gridpass_layer%d" n and r = Printf.sprintf "gridpass_row%d__par" n in
  let inst cv = subst_ast col cv (subst_ast row (Var r) body) in
  let sum = Add (Var r, Var l) in
  let fits = PIsZero (Sub (sum, Sub (cols, Lit 1))) in
  (* r + l <= S - 1 *)
  ForRange (l, Lit 0, cols, ForRange (r, Lit 0, rows, Ite (fits, inst sum, inst (Sub (sum, cols)))))

let rewrite_nest a lo_a hi_a b lo_b hi_b body =
  if lo_a <> Lit 0 || lo_b <> Lit 0 then fail "a grid whose loops do not start at 0";
  if mentions a hi_b || mentions b hi_a then fail "a grid that is not rectangular";
  check_trip a b body;
  let ab = layers ~row:a ~col:b ~rows:hi_a ~cols:hi_b body
  and ba = layers ~row:b ~col:a ~rows:hi_b ~cols:hi_a body in
  match (hi_a, hi_b) with
  | Lit x, Lit y -> if x <= y then ab else ba
  | _ -> Ite (PIsZero (Sub (hi_a, hi_b)), ab, ba)

type report = { mutable grids : int; mutable skipped : (string * string) list }

let rec walk rep gname p =
  let w = walk rep gname in
  match p with
  | ForRange (a, lo_a, hi_a, ForRange (b, lo_b, hi_b, body)) -> (
      match rewrite_nest a lo_a hi_a b lo_b hi_b body with
      | q ->
          rep.grids <- rep.grids + 1;
          q
      | exception Unsupported why ->
          rep.skipped <- (gname, why) :: rep.skipped;
          ForRange (a, lo_a, hi_a, ForRange (b, lo_b, hi_b, w body)))
  | App (x, y) -> App (w x, w y)
  | ForRange (v, lo, hi, x) -> ForRange (v, lo, hi, w x)
  | ForRangeH (v, lo, hi, x) -> ForRangeH (v, lo, hi, w x)
  | ForRangeDown (v, hi, x) -> ForRangeDown (v, hi, w x)
  | Ite (pr, x, y) -> Ite (pr, w x, w y)
  | Cond (c, x) -> Cond (c, w x)
  | Embed (e, x) -> Embed (e, w x)
  | _ -> p

let apply (f : qppm_file) : qppm_file * report =
  let rep = { grids = 0; skipped = [] } in
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = walk rep g.gname g.gbody }) f.gadgets in
  let prog_body = Option.map (walk rep "program") f.prog_body in
  ({ f with gadgets; prog_body }, rep)
