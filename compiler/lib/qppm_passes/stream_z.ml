(* The streaming pass (`--opt stream-z`), a .qppm -> .qppm rewrite before the lowering
   (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3 P4 and §5).

   What it does.  A logical qubit c in a cold family is read only as a Z-type control or factor
   by a run of leaves, or by a gadget call, that also touches hot wires.  It is rewritten to

       split_z c -> h ;  the read with Z_c replaced by Z_h ;  erase_z_branch c <- h

   where h is a wire of the cold family's scratch range.  The cold qubit is then touched by two
   joint measurements, never by the read's own operations, and the read executes on the hot scratch
   copy.  The two compositions are `Ppm_transfer.split_z_at` and `erase_z_branch_at`: only existing
   PPM statements, no new language constructor.

   Which wires.  A layout line may end with `stream-to=T` (`Code_layout.streams`), repeated for
   several hot families: its family is cold storage, and each T names a scratch range: a family
   (`stream-to=Scr`: all its wires), or a range of wires of one family (`stream-to=Hot2[LO, HI)`,
   endpoints expressions over the program's parameters).  A call is streamed through the range in
   the family of its hot wires; a window of leaves through the first range.  Nothing else marks a family cold, so the pass is general in the codes:
   a phased yoked code, a Steane memory beside a surface processor, anything the layout can place.
   Without the attribute the pass has nothing to stream and says so.  The scratch range must be
   untouched by the source (`scratch_untouched`: every data access of the program, its calls
   expanded through the callees' own accesses, is provably outside it).

   Two kinds of read.

   1. A WINDOW of leaves.  Within one statement sequence (a loop body, a branch, a conditional
      body, a body), never across control flow, a window is a maximal run of consecutive leaves
        - each a measurement (`MeasP`, `Meas`), a frame (`FrameP`), a rotation (`PpmRot`), a magic
          preparation (`PrepMagic`) or a `when` of such leaves,
        - touching every cold wire only as Z, and exactly one cold wire expression c in the run,
        - with at least one leaf touching a non-cold family,
      trimmed to start and end at a leaf that touches c.  The leaves between split and erase use
      the scratch wire slo, the first wire of the scratch range.

   2. A CALL `g(args) @ id()` whose data wires straddle a cold family and one hot family, where
      every cold wire is used only as Z, from one access pattern (one wire expression, at most one
      loop binder, strictly increasing in it), and every access of the callee is `base + offset`
      for exactly one of g's base formals: a formal that occurs in g's body only as the additive
      base of data wires, directly or as the argument of a nested call's base formal.  The call
      becomes
          for each cold wire c of the pattern:  split_z c -> c - c0 + slo
          g(args') @ shift(F.lo)
          for each cold wire c of the pattern:  erase_z_branch c <- c - c0 + slo
      with F the hot family, c0 the pattern's first wire, args' = args with every base formal b
      replaced by b - F.lo, and the cold base formal by (b + slo) - (c0 + F.lo).  The shifted call
      places the callee in one family, which the layout needs (`Data_footprint`: an unshifted call
      keeps absolute wires, and a callee whose wires depend on its formals cannot be placed).  The
      scratch range lies in F, so every wire of the shifted call lies in F.  Several accesses to
      different cold patterns, an X or Y read, a write (any non-Z factor, a circuit gate), a base
      formal that also occurs elsewhere (a loop bound, a record index), or a hot wire that depends
      on the cold base formal keep the call as it is: the layout then refuses it, as before.

   Why it is sound (FormalRV/Compile/Passes/StreamZ.lean, `stream_sound`, `stream_sound_call`).
   After `split_z` the state is supported on Z_c Z_h = +1, where Z_c and Z_h are the same
   operator; every leaf of the read commutes with Z_c Z_h, so it acts the same through either
   wire; `erase_z_branch` measures X_h, fixes the phase with Z_c Z_h, and leaves h in |+>.  The
   scratch wire must be untouched by the source otherwise, and the fresh records are read by
   nothing but the pair.  The relocation of a call moves no wire except the cold ones, because
   every wire of the callee is `base + offset` in one base formal (the truncated subtractions are
   carried as `requires` facts when the compiler cannot prove them).

   Records.  Each cold wire takes three fresh `c` slots, two for `split_z`, one for
   `erase_z_branch`.  Records of the program are one global register (`Instrument.eval`), so a
   gadget body takes slots from the same register as the program body: above the program
   header's count, which grows.  Inside loops the slot is `base + 3 * trip`, with trip the
   row-major index of the enclosing loops' binders (and the pattern's), whose bounds must mention
   no enclosing binder.  A read in a loop whose binder ends in `__par` is kept: its trips are
   scheduled in parallel and would share the scratch wire.

   The log.  `report.log` has one line per candidate, rewritten or kept, with the reason; the
   driver prints it on stderr.  Nothing is written into an artifact.  A fact the compiler cannot
   prove (the scratch range fits, a base is at least F.lo) is carried through
   `Code_layout.carry` as a `requires` conjunct of the program or the gadget, listed in
   `report.obligations`. *)

open Gexpr
open Qppm_ast

type report =
  { mutable rewritten : int
  ; mutable calls : int                 (* of which call windows *)
  ; mutable kept : int
  ; mutable records : gexpr list        (* the record count each rewritten read added *)
  ; mutable obligations : string list   (* facts carried as requires, reversed *)
  ; mutable log : string list }         (* reversed while running *)

let enabled () = !(Optional_passes.stream_z.cell)

let fail fmt = Printf.ksprintf (fun m -> failwith ("stream-z: " ^ m)) fmt

(* Substitution over the whole expression language (`subst_g` is the index sublanguage and
   refuses a conditional or a bounded sum: a call argument may be either), and a fold that keeps
   what the index language cannot read. *)
let rec subst_g (env : (string * gexpr) list) (e : gexpr) : gexpr =
  let s = subst_g env in
  match e with
  | Var x -> (match List.assoc_opt x env with Some r -> r | None -> e)
  | Lit _ -> e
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
  | Sum (x, n, body) -> Sum (x, s n, subst_g (List.remove_assoc x env) body)

let fold e = try Gexpr.fold e with Refused _ -> e

(* Free variables, over the whole expression language (`Gexpr.mentions` and `Code_layout.free_vars`
   do not read inside a conditional). *)
let rec free_vars_g (acc : string list) (e : gexpr) : string list =
  match e with
  | Var x -> if List.mem x acc then acc else acc @ [ x ]
  | Lit _ -> acc
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      free_vars_g (free_vars_g acc a) b
  | Arr (_, x) | TableMax (_, x) -> free_vars_g acc x
  | IfLt (a, b, c, d) -> List.fold_left free_vars_g acc [ a; b; c; d ]
  | RecBand (a, b, c) -> List.fold_left free_vars_g acc [ a; b; c ]
  | Sum (x, n, body) ->
      let inner = List.filter (fun v -> v <> x) (free_vars_g [] body) in
      List.fold_left (fun acc v -> if List.mem v acc then acc else acc @ [ v ]) (free_vars_g acc n) inner

let mentions v e = List.mem v (free_vars_g [] e)

(* A sound upper bound of an expression without conditionals, for the bound of a loop: a
   conditional is at most the larger of its two values, and `if a < b then a else b` (a minimum)
   is at most a. *)
let rec upper (e : gexpr) : gexpr =
  match e with
  | IfLt (a, b, x, y) when x = a && y = b -> upper a
  | IfLt (_, _, x, y) -> Add (upper x, upper y)
  | Add (a, b) -> Add (upper a, upper b)
  | Mul (a, b) -> Mul (upper a, upper b)
  | Div (a, b) -> Div (upper a, b)
  | Sub (a, b) -> Sub (upper a, b)
  | e -> e

let rec has_cond (e : gexpr) = match e with
  | IfLt _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> has_cond a || has_cond b
  | Arr (_, x) | TableMax (_, x) -> has_cond x
  | _ -> false

(* The index-language image of an expression: a conditional becomes its Iverson bracket form.  The
   record indices and the header's record count are index expressions. *)
let idx (e : gexpr) : gexpr =
  try Gexpr.fold (Gexpr.of_gexpr e) with Refused _ -> e

(* `pp` does not print a conditional (it has no index image); the log does. *)
let rec pp (e : gexpr) : string =
  match Gexpr.pp e with
  | text -> text
  | exception _ ->
      (match e with
       | IfLt (a, b, x, y) -> Printf.sprintf "(if %s < %s then %s else %s)" (pp a) (pp b) (pp x) (pp y)
       | Add (a, b) -> Printf.sprintf "(%s + %s)" (pp a) (pp b)
       | Sub (a, b) -> Printf.sprintf "(%s - %s)" (pp a) (pp b)
       | Mul (a, b) -> Printf.sprintf "(%s * %s)" (pp a) (pp b)
       | Div (a, b) -> Printf.sprintf "(%s / %s)" (pp a) (pp b)
       | Mod (a, b) -> Printf.sprintf "(%s %% %s)" (pp a) (pp b)
       | Pow (a, b) -> Printf.sprintf "(%s ^ %s)" (pp a) (pp b)
       | RecBand _ -> "<record band>"
       | Sum _ -> "<sum>"
       | _ -> "<expression>")

(* ── Statements and their data factors. ──────────────────────────────────── *)

let rec pure = function
  | Nop | MeasP _ | Meas _ | FrameP _ | PpmRot _ | PrepMagic _ -> true
  | App (a, b) -> pure a && pure b
  | Cond (_, b) -> pure b
  | _ -> false

(* The data-register factors of a pure statement; a `Meas q` reads `Z q`. *)
let rec factors = function
  | MeasP (fs, _) | FrameP fs -> List.filter (fun f -> f.reg = Q) fs
  | PpmRot r -> List.filter (fun f -> f.reg = Q) r.paxis
  | Meas (q, _) -> [ { reg = Q; kind = Z; qubit = q; sel = None } ]
  | App (a, b) -> factors a @ factors b
  | Cond (_, b) -> factors b
  | _ -> []

let rec flatten = function
  | Nop -> []
  | App (a, b) -> flatten a @ flatten b
  | p -> [ p ]

(* Every expression position of a statement tree, once each. *)
let rec iter_exprs (f : gexpr -> unit) (p : ast) : unit =
  let factor (x : pfactor) = f x.qubit; Option.iter (fun (s : csite) -> f s.cidx) x.sel in
  let pred = function PIsZero e | PNonzero e -> f e | PTestBit (a, b) -> f a; f b in
  match p with
  | Nop -> ()
  | App (a, b) -> iter_exprs f a; iter_exprs f b
  | ForRange (_, lo, hi, b) | ForRangeH (_, lo, hi, b) -> f lo; f hi; iter_exprs f b
  | ForRangeDown (_, hi, b) -> f hi; iter_exprs f b
  | Ite (q, a, b) -> pred q; iter_exprs f a; iter_exprs f b
  | Cond (c, b) -> f c.cidx; iter_exprs f b
  | CondNot (c, b) -> f c.cidx; iter_exprs f b
  | Embed (e, b) -> f e; iter_exprs f b
  | Call (_, args, m) -> List.iter f args; (match m with MapId -> () | MapShift e -> f e)
  | MeasP (fs, d) -> List.iter factor fs; f d.cidx
  | ParityC (_, n, src, q, dst) -> f n; f src.cidx; pred q; f dst.cidx
  | Meas (q, c) -> f q; f c
  | PrepMagic (_, e) -> f e
  | PpmRot r -> List.iter factor r.paxis; List.iter f [ r.pexp; r.pmagic; r.anc_lo; r.anc_hi; r.c_lo; r.c_hi ]
  | FrameP fs | FrameC fs -> List.iter factor fs
  | Gate (GateX a) -> f a
  | Gate (GateCX (a, b)) -> f a; f b
  | Gate (GateCCX (a, b, c)) -> f a; f b; f c
  | Rot r -> f r.rexp; List.iter factor r.raxis

(* ── Accesses: what a body does to the data wires. ───────────────────────── *)

type access = { wire : gexpr; binders : (string * gexpr * gexpr) list; kind : pkind }

exception Unsummarizable of string
let unsum fmt = Printf.ksprintf (fun m -> raise (Unsummarizable m)) fmt

type sums =
  { table : (string, gadget) Hashtbl.t
  ; memo : (string, (access list, string) result) Hashtbl.t
  ; bases : (string * string, bool) Hashtbl.t
  ; mutable gensym : int }

let sums_of (gs : gadget list) =
  let table = Hashtbl.create 16 in
  List.iter (fun g -> if not (Hashtbl.mem table g.gname) then Hashtbl.replace table g.gname g) gs;
  { table; memo = Hashtbl.create 16; bases = Hashtbl.create 16; gensym = 0 }

let shift_by off e = if fold off = Lit 0 then fold e else fold (Add (off, e))

(* Rename the binders of an access to fresh names (outermost first; inner ranges may mention
   outer binders). *)
let rename_binders sm (a : access) : access =
  let outer = List.rev a.binders in
  let env = ref [] and renamed = ref [] in
  List.iter (fun (v, lo, hi) ->
    sm.gensym <- sm.gensym + 1;
    let v' = Printf.sprintf "%s__%d" v sm.gensym in
    renamed := (v', fold (subst_g !env lo), fold (subst_g !env hi)) :: !renamed;
    env := (v, Var v') :: !env) outer;
  { a with wire = fold (subst_g !env a.wire); binders = !renamed }

(* The accesses of a body, in the body's own formals, its loops' binders innermost first. *)
let rec collect sm stack off binders (p : ast) (out : access list ref) : unit =
  let go b q = collect sm stack off b q out in
  let add k (q : gexpr) = out := { wire = shift_by off q; binders; kind = k } :: !out in
  let factor (f : pfactor) = if f.reg = Q then add f.kind f.qubit in
  match p with
  | Nop | PrepMagic _ | ParityC _ -> ()
  | App (a, b) -> go binders a; go binders b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> go ((v, lo, hi) :: binders) b
  | ForRangeDown (v, hi, b) -> go ((v, Lit 0, hi) :: binders) b
  | Ite (_, a, b) -> go binders a; go binders b
  | Cond (_, b) -> go binders b
  | CondNot (_, b) -> go binders b
  | Embed (e, b) -> collect sm stack (shift_by off e) binders b out
  | MeasP (fs, _) | FrameP fs -> List.iter factor fs
  | FrameC fs -> List.iter (fun (f : pfactor) -> if f.reg = Q then add X f.qubit) fs
  | PpmRot r -> List.iter factor r.paxis
  | Rot r -> List.iter factor r.raxis
  | Meas (q, _) -> add Z q
  | Gate (GateX a) -> add X a
  | Gate (GateCX (a, b)) -> add X a; add X b
  | Gate (GateCCX (a, b, c)) -> add X a; add X b; add X c
  | Call (h, args, m) ->
      let off' = match m with MapId -> off | MapShift e -> shift_by off e in
      let callee = match Hashtbl.find_opt sm.table h with
        | Some g -> g | None -> unsum "gadget `%s` is not declared" h in
      if List.length callee.gparams <> List.length args then unsum "call `%s` has the wrong arity" h;
      let accs = summary sm stack h in
      let env = List.combine callee.gparams args in
      List.iter (fun a ->
        let a = rename_binders sm a in
        out := { wire = shift_by off' (subst_g env a.wire)
               ; binders = List.map (fun (v, lo, hi) ->
                   (v, fold (subst_g env lo), fold (subst_g env hi))) a.binders @ binders
               ; kind = a.kind } :: !out) accs

and summary sm stack name : access list =
  match Hashtbl.find_opt sm.memo name with
  | Some (Ok l) -> l
  | Some (Error m) -> raise (Unsummarizable m)
  | None ->
      if List.mem name stack then unsum "gadget `%s` is recursive" name;
      let g = Hashtbl.find sm.table name in
      let out = ref [] in
      (match collect sm (name :: stack) (Lit 0) [] g.gbody out with
       | () -> let l = List.rev !out in Hashtbl.replace sm.memo name (Ok l); l
       | exception Unsummarizable m -> Hashtbl.replace sm.memo name (Error m); raise (Unsummarizable m))

(* [p] occurs in e as an additive base: e[p := p + t] = e + t. *)
let additive p e =
  let t = "rv_sz_t" in
  mentions p e &&
  (try Code_layout.same (fold (subst_g [ p, Add (Var p, Var t) ] e)) (fold (Add (e, Var t)))
   with _ -> false)

(* A formal that occurs in g's body only as the additive base of data wires (directly, or as the
   argument of a nested call's base formal). *)
let rec base_only sm stack name p : bool =
  match Hashtbl.find_opt sm.bases (name, p) with
  | Some r -> r
  | None ->
      if List.mem (name, p) stack then false else begin
        let g = Hashtbl.find sm.table name in
        let total = ref 0 and good = ref 0 in
        iter_exprs (fun e -> if mentions p e then incr total) g.gbody;
        let factor (f : pfactor) = if f.reg = Q && additive p f.qubit then incr good in
        let rec walk = function
          | Nop | PrepMagic _ | ParityC _ | FrameC _ | Gate _ -> ()
          | App (a, b) -> walk a; walk b
          | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) -> walk b
          | Ite (_, a, b) -> walk a; walk b
          | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> walk b
          | MeasP (fs, _) | FrameP fs -> List.iter factor fs
          | PpmRot r -> List.iter factor r.paxis
          | Rot r -> List.iter factor r.raxis
          | Meas (q, _) -> if additive p q then incr good
          | Call (h, args, MapId) ->
              (match Hashtbl.find_opt sm.table h with
               | Some callee when List.length callee.gparams = List.length args ->
                   List.iter2 (fun q a ->
                     if mentions p a && additive p a && base_only sm ((name, p) :: stack) h q then incr good)
                     callee.gparams args
               | _ -> ())
          | Call (_, _, MapShift _) -> () in
        walk g.gbody;
        let r = !total > 0 && !total = !good in
        if stack = [] then Hashtbl.replace sm.bases (name, p) r;
        r
      end

(* ── The scratch range and the pass state. ───────────────────────────────── *)

type scratch = { sfam : Code_layout.family; slo : gexpr; shi : gexpr; mutable checked : bool }

type setup =
  { fs : Code_layout.t
  ; scratch : (string * scratch list) list  (* cold family name -> its scratch ranges, one per hot family *)
  ; sm : sums
  ; report : report
  ; mutable next : gexpr                    (* the next free record slot *)
  ; mutable added : gexpr                   (* records added so far *)
  ; mutable fresh : int
  ; file : qppm_file
  ; mutable generated : ast list            (* the transfer statements the pass wrote: never candidates *)
  ; noted : (string, unit) Hashtbl.t
  ; memo : ((string * gexpr * gexpr) list * gexpr, (string, string) result) Hashtbl.t }

let is_cold st name = List.mem_assoc name st.scratch

type loop = { v : string; lo : gexpr; hi : gexpr; par : bool }

let note st fmt = Printf.ksprintf (fun s -> st.report.log <- s :: st.report.log) fmt

let pp_loops loops =
  if loops = [] then "" else
  " in " ^ String.concat ", " (List.rev_map (fun l ->
    Printf.sprintf "for %s in [%s, %s)" l.v (pp l.lo) (pp l.hi)) loops)

let binders_of loops = List.map (fun l -> (l.v, l.lo, l.hi)) loops

(* The family of a data wire expression under the loop binders (innermost first), if the layout
   places it in exactly one. *)
let family_of st binders wire =
  let key = (binders, wire) in
  match Hashtbl.find_opt st.memo key with
  | Some r -> r
  | None ->
      let r = match Code_layout.resolve st.fs ~binders wire with
        | name, _, _ -> Ok name
        | exception Code_layout.Invalid m -> Error m
        | exception Refused m -> Error m in
      Hashtbl.add st.memo key r; r

(* ── Facts the compiler cannot prove are carried as `requires`. ──────────── *)

(* The clause "for every trip of the enclosing loops, a <= b". *)
let le_clause (loops : loop list) a b =
  let outer = List.rev loops in
  { Requires.qvars = List.map (fun l -> (l.v, l.hi)) outer
  ; premise = List.filter_map (fun l -> if fold l.lo = Lit 0 then None
      else Some { Requires.rel = Requires.Le; lhs = l.lo; rhs = Var l.v }) outer
  ; disj = [ { Requires.rel = Requires.Le; lhs = fold a; rhs = fold b } ] }

(* [need st ~home loops a b] : a <= b, proved or carried. *)
let need st ~home loops a b =
  (* a conditional on the small side is replaced by an upper bound (a minimum by its first
     argument): proving the bound proves the fact *)
  let a = if has_cond a then fold (upper a) else a in
  if (try Code_layout.le_facts a b with _ -> false) then ()
  else begin
    let text = Printf.sprintf "%s <= %s" (pp (fold a)) (pp (fold b)) in
    if not (List.mem text st.report.obligations) then begin
      st.report.obligations <- text :: st.report.obligations;
      (* a fact with a conditional cannot be printed as a requires clause: it stays a listed
         obligation of the log *)
      (try Code_layout.carry home (le_clause loops a b)
       with _ -> if not (List.mem text !Code_layout.unreadable) then
         Code_layout.unreadable := !Code_layout.unreadable @ [ text ])
    end
  end

(* The scratch range is inside its family, and nonempty: proved, or carried once. *)
let check_scratch st ~home (s : scratch) =
  if not s.checked then begin
    s.checked <- true;
    need st ~home [] s.sfam.Code_layout.lo s.slo;
    need st ~home [] s.shi s.sfam.Code_layout.hi;
    need st ~home [] (Add (s.slo, Lit 1)) s.shi
  end

(* ── Windows of leaves. ──────────────────────────────────────────────────── *)

type touch =
  { cold : (string * gexpr) list     (* cold family, wire expression: the distinct ones *)
  ; cold_not_z : bool
  ; hot : bool
  ; unplaced : string option }

let touch st loops stmt =
  let binders = binders_of loops in
  let t = ref { cold = []; cold_not_z = false; hot = false; unplaced = None } in
  List.iter (fun (f : pfactor) ->
    match family_of st binders f.qubit with
    | Error m -> t := { !t with unplaced = Some m }
    | Ok name when is_cold st name ->
        let w = fold f.qubit in
        if f.kind <> Z then t := { !t with cold_not_z = true };
        if not (List.mem (name, w) !t.cold) then t := { !t with cold = !t.cold @ [ (name, w) ] }
    | Ok _ -> t := { !t with hot = true }) (factors stmt);
  !t

let rec map_stmt (f : pfactor -> pfactor) (g : gexpr -> gexpr) = function
  | MeasP (fs, d) -> MeasP (List.map f fs, d)
  | FrameP fs -> FrameP (List.map f fs)
  | PpmRot r -> PpmRot { r with paxis = List.map f r.paxis }
  | Meas (q, d) -> Meas (g q, d)
  | App (a, b) -> App (map_stmt f g a, map_stmt f g b)
  | Cond (s, b) -> Cond (s, map_stmt f g b)
  | p -> p

let reroute ~cold ~scratch p =
  let same e = fold e = cold in
  map_stmt (fun (f : pfactor) -> if f.reg = Q && same f.qubit then { f with qubit = scratch } else f)
    (fun q -> if same q then scratch else q) p

(* The slots a read takes: the trip index of the enclosing loops, row-major. *)
let trips (loops : loop list) =
  let outer_first = List.rev loops in
  let extents = List.map (fun l -> fold (Sub (l.hi, l.lo))) outer_first in
  let count = List.fold_left (fun a e -> fold (Mul (a, e))) (Lit 1) extents in
  let rec index = function
    | l :: ls, _ :: es ->
        let stride = List.fold_left (fun a e -> fold (Mul (a, e))) (Lit 1) es in
        fold (Add (fold (Mul (Sub (Var l.v, l.lo), stride)), index (ls, es)))
    | _ -> Lit 0 in
  count, index (outer_first, extents)

(* Why a read may not be rewritten inside these loops, if so. *)
let loop_problem (loops : loop list) =
  let outer_first = List.rev loops in
  let rec go seen = function
    | [] -> None
    | l :: rest ->
        let used = free_vars_g (free_vars_g [] l.lo) l.hi in
        if l.par then Some (Printf.sprintf "loop `%s` runs its trips in parallel (`__par`), they would share the scratch wire" l.v)
        else match List.find_opt (fun v -> List.mem v seen) used with
          | Some v -> Some (Printf.sprintf "the bounds of loop `%s` mention the enclosing binder `%s`" l.v v)
          | None -> go (l.v :: seen) rest in
  go [] outer_first

(* ── Calls. ──────────────────────────────────────────────────────────────── *)

type call_result =
  | Not_a_candidate
  | Kept of string                      (* the log line *)
  | Rewritten of ast list * string      (* statements, the log line *)

exception Stop of string
let stop fmt = Printf.ksprintf (fun m -> raise (Stop m)) fmt

let fresh_name st base = st.fresh <- st.fresh + 1; Printf.sprintf "%s_sz%d" base st.fresh

(* The family of an access: provably; else by its first wire; else by the family whose first wire
   is the last one provably at or below the access's first wire (a floor).  The two fallbacks only
   choose which accesses are cold; the upper end of the window is left to the layout, which checks
   every wire of the printed program again. *)
let classify st (a : access) loops =
  let binders = a.binders @ binders_of loops in
  match family_of st binders a.wire with
  | Ok n -> Ok n
  | Error m ->
      let first = List.fold_left (fun w (v, lo, _) -> fold (subst_g [ v, lo ] w)) a.wire (List.rev a.binders) in
      let outer = binders_of loops in
      match family_of st outer first with
      | Ok n -> Ok n
      | Error _ ->
          (match (try Code_layout.term_of ~binders:outer first with _ -> None) with
           | None -> Error m
           | Some t ->
               let floor = List.fold_left (fun acc (f : Code_layout.family) ->
                 if (try Code_layout.le_facts_monus f.Code_layout.lo t.Code_layout.tlo with _ -> false)
                 then Some f.Code_layout.name else acc) None st.fs in
               (match floor with Some n -> Ok n | None -> Error m))

let call_window st ~home ~mode where loops (g : gadget) args : call_result =
  (* the callee's precondition at the actuals; an actual with a conditional cannot be substituted
     into a precondition (the index language has no conditional): no callee facts then *)
  let callee_facts = try Code_layout.callee_facts ~callee:g.gname ~formals:g.gparams ~actuals:args with _ -> [] in
  Code_layout.with_facts callee_facts @@ fun () ->
  Hashtbl.reset st.memo;   (* the memo holds decisions made under other facts *)
  match summary st.sm [] g.gname with
  | exception Unsummarizable m ->
      if not (Hashtbl.mem st.noted g.gname) then begin
        Hashtbl.add st.noted g.gname ();
        note st "callee `%s` is not analysed: %s" g.gname m
      end;
      Not_a_candidate
  | accs ->
  let env = List.combine g.gparams args in
  let inst (a : access) =
    { a with wire = fold (subst_g env a.wire)
    ; binders = List.map (fun (v, lo, hi) -> (v, fold (subst_g env lo), fold (subst_g env hi))) a.binders } in
  let acts = List.map inst accs in
  let cls = List.map2 (fun a act -> (a, act, classify st act loops)) accs acts in
  let cold_res = function Ok n -> is_cold st n | Error _ -> false in
  let cold = List.filter (fun (_, _, c) -> cold_res c) cls
  and others = List.filter (fun (_, _, c) -> not (cold_res c)) cls in
  (* a callee whose cold wires depend on none of its formals has absolute wires: its own body is
     scanned for windows, there is nothing to relocate at the call *)
  let uses_formal (a, _, _) = List.exists (fun p -> mentions p a.wire) g.gparams in
  if cold = [] || others = [] || not (List.exists uses_formal cold) then Not_a_candidate
  else
  let what = Printf.sprintf "%s%s: call `%s`" where (pp_loops loops) g.gname in
  match
    (* ---- the checks; each failure keeps the call ---- *)
    let hot_fams = List.sort_uniq compare (List.map (fun (_, _, c) -> match c with
      | Ok n -> n | Error m -> stop "a wire of the callee is not placed in one family: %s" m) others) in
    let hot_fam = match hot_fams with [ f ] -> f
      | l -> stop "the hot wires lie in several families (%s)" (String.concat ", " l) in
    let cold_fams = List.sort_uniq compare (List.map (fun (_, _, c) -> match c with Ok n -> n | Error _ -> "") cold) in
    let cold_fam = match cold_fams with [ f ] -> f
      | l -> stop "the cold wires lie in several cold families (%s)" (String.concat ", " l) in
    let sc = match List.find_opt (fun (x : scratch) -> x.sfam.Code_layout.name = hot_fam) (List.assoc cold_fam st.scratch) with
      | Some x -> x
      | None -> stop "no scratch range of %s lies in %s, the family of the call's hot wires (scratch ranges: %s)"
          cold_fam hot_fam (String.concat ", " (List.map (fun (x : scratch) -> x.sfam.Code_layout.name) (List.assoc cold_fam st.scratch))) in
    List.iter (fun (a, _, _) -> if a.kind <> Z then
      stop "the callee uses a cold wire as %s, not only as Z" (match a.kind with X -> "X" | Y -> "Y" | Z -> "Z")) cold;
    (match loop_problem loops with Some why -> stop "%s" why | None -> ());
    let delta = fold (List.find (fun f -> f.Code_layout.name = hot_fam) st.fs).Code_layout.lo in
    if delta = Lit 0 then
      stop "the hot family %s starts at wire 0: a shift by 0 is an unshifted call, whose callee stays Global" hot_fam;
    (* the base formals: occur in an access wire, and nowhere but as additive bases *)
    let bases = List.filter (fun p ->
      List.exists (fun (a : access) -> mentions p a.wire) accs && base_only st.sm [] g.gname p) g.gparams in
    let base_of (a : access) = match List.filter (fun p -> mentions p a.wire) bases with
      | [ p ] -> p
      | [] -> stop "a wire of the callee (%s) is not relative to a base parameter" (pp a.wire)
      | l -> stop "a wire of the callee (%s) is relative to several base parameters (%s)" (pp a.wire) (String.concat ", " l) in
    List.iter (fun (a, _, _) -> ignore (base_of a)) cls;
    let pc = match List.sort_uniq compare (List.map (fun (a, _, _) -> base_of a) cold) with
      | [ p ] -> p
      | l -> stop "the cold wires are relative to several base parameters (%s)" (String.concat ", " l) in
    if List.exists (fun (a, _, _) -> base_of a = pc) others then
      stop "a hot wire of the callee depends on the cold base parameter `%s`" pc;
    (* one cold access pattern *)
    let pattern (_, (act : access), _) =
      let dep = List.filter (fun (v, _, _) -> mentions v act.wire) act.binders in
      match dep with
      | [] -> (act.wire, None)
      | [ (v, lo, hi) ] ->
          if List.exists (fun (u, _, _) -> u <> v && (mentions u lo || mentions u hi)) act.binders then
            stop "the loop over the cold wires has bounds that mention an enclosing loop of the callee";
          (act.wire, Some (v, lo, hi))
      | _ -> stop "two loop binders of the callee index the cold wires" in
    let canon (w, b) = match b with
      | None -> (w, None)
      | Some (v, lo, hi) -> (fold (subst_g [ v, Var "rv_pat" ] w), Some (lo, hi)) in
    let pats = List.map pattern cold in
    (match List.sort_uniq compare (List.map canon pats) with
     | [ _ ] -> ()
     | _ -> stop "the callee reads several different cold wire patterns");
    let w, binder = List.hd pats in
    let c0, cmax, pcount = match binder with
      | None -> (w, w, Lit 1)
      | Some (v, lo, hi) ->
          if not (try Nat_inequality.le (Add (w, Lit 1)) (fold (subst_g [ v, Add (Var v, Lit 1) ] w)) with _ -> false) then
            stop "the cold wires are not provably strictly increasing in the loop binder `%s` (a stride of 0 would split a wire twice)" v;
          (fold (subst_g [ v, lo ] w), fold (subst_g [ v, Sub (hi, Lit 1) ] w), fold (Sub (hi, lo))) in
    (* the slots of one trip are 3 * pcount; pcount may depend on the enclosing loops (a
       conditional bound), so the stride is an upper bound of it over their ranges *)
    let pbound =
      let binder_names = List.map (fun l -> l.v) loops in
      let depends e = List.exists (fun v -> mentions v e) binder_names in
      if not (depends pcount) then pcount else
      let u = fold (upper pcount) in
      if not (depends u) then u else
      match (try Code_layout.term_of ~binders:(binders_of loops) u with _ -> None) with
      | Some t -> fold (Code_layout.plain t)
      | None -> stop "the number of cold wires of the call depends on a loop binder and has no bound" in
    (c0, cmax, pcount, pbound, binder, w, pc, bases, delta, sc, hot_fam)
  with
  | exception Stop why -> Kept (Printf.sprintf "candidate %s: kept: %s" what why)
  | (c0, cmax, pcount, pbound, binder, w, pc, bases, delta, sc, hot_fam) ->
      match mode with
      | Some why -> Kept (Printf.sprintf "candidate %s: kept: %s" what why)
      | None ->
          check_scratch st ~home sc;
          (* the facts the relocation and the scratch window rest on *)
          need st ~home loops (Add (Add (cmax, sc.slo), Lit 1)) (Add (c0, sc.shi));
          let actual p = List.assoc p env in
          List.iter (fun b ->
            if b = pc then need st ~home loops (Add (c0, delta)) (Add (actual b, sc.slo))
            else need st ~home loops delta (actual b)) bases;
          let args' = List.map (fun p ->
            if p = pc then fold (Sub (Add (actual p, sc.slo), Add (c0, delta)))
            else if List.mem p bases then fold (Sub (actual p, delta))
            else actual p) g.gparams in
          let count, trip = trips loops in
          let base_call = idx (Add (st.next, Mul (Lit 3, Mul (trip, pbound)))) in
          let nest make =
            match binder with
            | None -> make w (Lit 0)
            | Some (v, lo, hi) ->
                let vv = fresh_name st "z" in
                ForRange (vv, lo, hi, make (fold (subst_g [ v, Var vv ] w)) (Sub (Var vv, lo))) in
          let dst point = fold (Add (Sub (point, c0), sc.slo)) in
          let record at = idx (Add (base_call, Mul (Lit 3, at))) in
          let splits = nest (fun point at ->
            Ppm_transfer.split_z_at ~source:point ~destination:(dst point) ~record:(record at)) in
          let erases = nest (fun point at ->
            Ppm_transfer.erase_z_branch_at ~source:point ~destination:(dst point)
              ~record:(idx (Add (record at, Lit 2)))) in
          let added = idx (Mul (Lit 3, Mul (count, pbound))) in
          st.next <- idx (Add (st.next, added));
          st.added <- idx (Add (st.added, added));
          st.report.records <- st.report.records @ [ added ];
          let line = Printf.sprintf
            "candidate %s: rewritten: cold wires %s (%s each), scratch from %s, shifted call at %s, records c[%s .. +%s)"
            what (pp w) (match binder with None -> "1 wire" | Some (_, lo, hi) -> pp (fold (Sub (hi, lo))) ^ " wires")
            (pp sc.slo) (pp delta) (pp base_call) (pp (fold (Mul (Lit 3, pcount)))) in
          ignore hot_fam;
          Rewritten ([ splits; Call (g.gname, args', MapShift delta); erases ], line)

(* ── General-basis move (extends P4; docs/design/YOKED_COLD_STORAGE_PROPOSAL.md section 5). ───────────

   A cold logical c that is used in arbitrary bases (X, Y, Z, a rotation, a measurement) by a span of
   statements of one sequence is moved to a hot scratch wire h, the span runs on h, and c comes back
   unless it is consumed:

       move_out c -> h ;  SPAN with c replaced by h ;  [ move_back h -> c ]

   move_out c -> h  =  split_z c -> h ; erase_z_branch (measure X_c, correct Z_h)        3 records
   move_back h -> c =  split_z h -> c ; erase_z_branch (measure X_h, correct Z_c)        3 records

   The teleport is the two existing compositions of `Ppm_transfer`, no new statement: the ZZ merge of
   c and h, the X measurement of c, and the frame correction on h.  A call of the span that touches c
   is relocated into h's family (its base formal is shifted, as for a call window), so it stays
   family-monomorphic.  The span is the first to the last statement of the sequence that touches c;
   statements inside it that do not touch c are left as they are.

   Consumed.  c is consumed by the span when (a) the span's last statement ends with a Z measurement
   of c, (b) no later statement of the sequence may touch c, and (c) c is strictly monotone in every
   enclosing loop (no later trip reaches it).  A consumed c is not moved back: after the span it is
   the dead wire of a measured qubit.  The compiler does not see the callers of the unit: that no
   caller reads c again is logged as the obligation of the move.  Otherwise c is moved back, and the
   span is exactly the original (the move pair preserves the state of c).

   Soundness: `FormalRV/Compile/Passes/StreamZ.lean`, `move_sound` and `move_sound_consumed`. *)

(* how an access relates to the cold wire [c]: provably the same wire, provably another, or unknown *)
let rel_wire st loops (binders : (string * gexpr * gexpr) list) a c =
  let all = binders @ binders_of loops in
  let eq = Code_layout.by_trip_facts_rn ~binders:all (fun ~hyps ~rn ->
    let a' = rn a and c' = rn c in
    Nat_inequality.le ~hyps ~monus:true a' c' && Nat_inequality.le ~hyps ~monus:true c' a') in
  if eq then `Same else
  let diff = Code_layout.by_trip_facts_rn ~binders:all (fun ~hyps ~rn ->
    let a' = rn a and c' = rn c in
    Nat_inequality.le ~hyps ~monus:true (Add (a', Lit 1)) c' || Nat_inequality.le ~hyps ~monus:true (Add (c', Lit 1)) a') in
  if diff then `Diff else `Unk

(* c strictly monotone in the loop variable of [l] (every trip another wire) *)
let monotone_in (l : loop) c =
  mentions l.v c &&
  (let c2 = fold (subst_g [ l.v, Add (Var l.v, Lit 1) ] c) in
   let hyps = [ l.lo, Var l.v; Add (Var l.v, Lit 2), l.hi ] @ !Code_layout.facts in
   try Nat_inequality.le ~hyps ~monus:true (Add (c, Lit 1)) c2 || Nat_inequality.le ~hyps ~monus:true (Add (c2, Lit 1)) c
   with _ -> false)

let rec last_stmt = function
  | App (_, b) -> last_stmt b
  | p -> p

type move_plan = { mfirst : int; mlast : int; mfam : string; mwire : gexpr }

(* Rewrite one statement of the span: every access to c goes to [h]; a call that touches c is
   relocated into h's family.  [Stop] when something touching c cannot be rewritten. *)
let rewrite_span st ~home loops ~(cold : gexpr) ~(scratch : scratch) (s : ast) : ast =
  let mentions_any_binder _ = false in
  let same_wire binders w = rel_wire st loops binders w cold = `Same in
  let slo = fold scratch.slo in
  let rec rw binders p = match p with
    | App (a, b) -> App (rw binders a, rw binders b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, rw ((v, fold lo, fold hi) :: binders) b)
    | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, rw ((v, Lit 0, fold hi) :: binders) b)
    | ForRangeH _ -> stop "a headfirst loop in the span"
    | Ite (c, a, b) -> Ite (c, rw binders a, rw binders b)
    | Cond (c, b) -> Cond (c, rw binders b)
    | Embed _ -> stop "an embedding in the span"
    | Call (h, args, MapId) ->
        (match Hashtbl.find_opt st.sm.table h with
         | Some g when List.length g.gparams = List.length args ->
             let accs = (try summary st.sm [] h with Unsummarizable m -> stop "the callee `%s` is not analysed: %s" h m) in
             let env = List.combine g.gparams args in
             let inst (a : access) =
               { a with wire = fold (subst_g env a.wire)
               ; binders = List.map (fun (v, lo, hi) -> (v, fold (subst_g env lo), fold (subst_g env hi))) a.binders } in
             let rels = List.map (fun a ->
               let ia = inst a in (a, ia, rel_wire st loops (binders @ ia.binders) ia.wire cold)) accs in
             if List.exists (fun (_, _, r) -> r = `Unk) rels then
               stop "the call `%s` has a wire that may or may not be the moved cold wire" h;
             let touching = List.filter (fun (_, _, r) -> r = `Same) rels in
             if touching = [] then p
             else if List.length touching <> List.length rels then
               stop "the call `%s` touches the moved cold wire and other wires" h
             else begin
               (* every access of the call is the moved wire: the formals that are only additive bases of
                  its wires are set to 0 and the call is shifted to the scratch wire, so the callee's
                  wire is the scratch wire whatever the cold wire was (no natural subtraction of a
                  base) *)
               let bases = List.filter (fun q ->
                   List.exists (fun (a, _, _) -> mentions q a.wire) touching && base_only st.sm [] h q) g.gparams in
               if bases = [] then stop "no base formal of `%s` carries its cold wire" h;
               let zero = List.map (fun q -> (q, Lit 0)) bases in
               let w0s = List.sort_uniq compare (List.map (fun (a, _, _) -> fold (subst_g zero a.wire)) touching) in
               let w0 = match w0s with [ w ] -> w | _ -> stop "the call `%s` reads the moved wire through several forms" h in
               if mentions_any_binder w0 then stop "the moved wire of `%s` depends on a loop of the callee" h;
               need st ~home loops w0 slo;
               let args' = List.map (fun q -> if List.mem_assoc q zero then Lit 0 else List.assoc q env) g.gparams in
               Call (h, args', MapShift (fold (Sub (slo, w0))))
             end
         | _ -> p)
    | Call (_, _, MapShift _) -> p
    | _ ->
        (* a leaf: its factors on c go to h *)
        let touched = ref false in
        let f (x : pfactor) =
          if x.reg = Q && same_wire binders x.qubit then (touched := true; { x with qubit = scratch.slo })
          else x in
        let r = match p with
          | MeasP (fs, d) -> MeasP (List.map f fs, d)
          | FrameP fs -> FrameP (List.map f fs)
          | PpmRot r -> PpmRot { r with paxis = List.map f r.paxis }
          | Meas (q, d) -> if same_wire binders q then (touched := true; Meas (scratch.slo, d)) else p
          | FrameC fs -> if List.exists (fun (x : pfactor) -> x.reg = Q && same_wire binders x.qubit) fs
              then stop "a FrameC on the moved wire" else p
          | Gate _ | Rot _ -> p
          | _ -> p in
        (match p with
         | Gate (GateX a) when same_wire binders a -> stop "a gate on the moved wire"
         | Gate (GateCX (a, b)) when same_wire binders a || same_wire binders b -> stop "a gate on the moved wire"
         | Gate (GateCCX (a, b, c)) when same_wire binders a || same_wire binders b || same_wire binders c ->
             stop "a gate on the moved wire"
         | Rot r when List.exists (fun (x : pfactor) -> x.reg = Q && same_wire binders x.qubit) r.raxis ->
             stop "a rotation on the moved wire"
         | _ -> ());
        ignore !touched; r in
  rw [] s

(* Plan and rewrite the moves of one statement sequence.  Returns the new statements. *)
let move_sequence ~mode st ~home where loops (stmts : ast array) : ast array * bool =
  let n = Array.length stmts in
  let accs = Array.map (fun s ->
    if List.memq s st.generated then Some [] else
    if pure s || (match s with Call _ | ForRange _ | ForRangeDown _ | Cond _ | Ite _ | App _ -> true | _ -> false)
    then (try Some (let out = ref [] in collect st.sm [] (Lit 0) [] s out; List.rev !out)
          with Unsummarizable _ -> None)
    else Some []) stmts in
  let cold_of (a : access) =
    match family_of st (a.binders @ binders_of loops) (fold a.wire) with
    | Ok name when is_cold st name -> `Cold name
    | Ok _ -> `Hot
    | Error _ -> `Unknown in
  (* the candidate cold wires: a non-Z use of a binder-free cold wire *)
  (* only a CALL that uses the wire in a non-Z basis starts a move: a leaf reading it as X or Y beside
     hot operands keeps its own handling (the window pass, which refuses it) *)
  let rec has_call = function
    | Call _ -> true
    | App (a, b) | Ite (_, a, b) -> has_call a || has_call b
    | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | Embed (_, b) -> has_call b
    | _ -> false in
  let keys = ref [] in
  Array.iteri (fun i -> function
    | None -> ()
    | Some _ when not (has_call stmts.(i)) -> ()
    | Some l -> List.iter (fun (a : access) ->
        match cold_of a with
        | `Cold name when a.kind <> Z && not (List.exists (fun (v, _, _) -> mentions v a.wire) a.binders) ->
            let k = (name, fold a.wire) in
            if not (List.exists (fun (n', w') -> n' = name && rel_wire st loops [] w' (snd k) = `Same) !keys)
            then keys := !keys @ [ k ]
        | _ -> ()) l) accs;
  let result = ref stmts in
  let progressed = List.exists (fun (fam, cold) ->
    let what = Printf.sprintf "%s%s: cold %s wire %s" where (pp_loops loops) fam (pp cold) in
    let keep why =
      let line = Printf.sprintf "candidate %s: kept: %s" what why in
      if not (List.mem line st.report.log) then begin st.report.kept <- st.report.kept + 1; note st "%s" line end;
      false in
    (* which statements touch c, and does anything else touch it unseen *)
    let touching = Array.make n false and unclear = ref None in
    Array.iteri (fun i -> function
      | None -> unclear := Some "a statement is not analysed (an unsummarisable call)"
      | Some l -> List.iter (fun (a : access) ->
          match cold_of a with
          | `Hot -> ()
          | `Cold _ | `Unknown ->
              (match rel_wire st loops a.binders (fold a.wire) cold with
               | `Same -> touching.(i) <- true
               | `Diff -> ()
               | `Unk -> unclear := Some (Printf.sprintf "a wire (%s) may or may not be %s" (pp a.wire) (pp cold)))) l) accs;
    let first = ref (-1) and last = ref (-1) in
    Array.iteri (fun i t -> if t then (if !first < 0 then first := i; last := i)) touching;
    let hot_in_span = ref false in
    if !first >= 0 then
      for i = !first to !last do
        match accs.(i) with
        | Some l -> List.iter (fun (a : access) -> if cold_of a = `Hot then hot_in_span := true) l
        | None -> ()
      done;
    if !first < 0 then false
    else if not !hot_in_span then false      (* cold only: the layout places it in the cold family *)
    else match !unclear, mode with
      | Some why, _ -> keep why
      | None, Some why -> keep why
      | None, None ->
          match loop_problem loops with
          | Some why -> keep why
          | None ->
              (match st.scratch |> List.assoc_opt fam with
               | None | Some [] -> keep "no scratch range"
               | Some (sc :: _) ->
                  let delta = fold (List.find (fun f -> f.Code_layout.name = sc.sfam.Code_layout.name) st.fs).Code_layout.lo in
                  (try
                     if delta = Lit 0 then stop "the scratch family starts at wire 0";
                     check_scratch st ~home sc;
                     let span = Array.sub stmts !first (!last - !first + 1) in
                     let span' = Array.map (fun s -> rewrite_span st ~home loops ~cold ~scratch:sc s) span in
                     (* consumed? *)
                     let ends_with_measure =
                       let final = last_stmt stmts.(!last) in
                       let z_of_cold binders (x : pfactor) = x.reg = Q && x.kind = Z && rel_wire st loops binders x.qubit cold = `Same in
                       match final with
                       | MeasP ([ f ], _) -> z_of_cold [] f
                       | Meas (q, _) -> rel_wire st loops [] q cold = `Same
                       | Call (h, args, MapId) ->
                           (match Hashtbl.find_opt st.sm.table h with
                            | Some g when List.length g.gparams = List.length args ->
                                let env = List.combine g.gparams args in
                                (match last_stmt g.gbody with
                                 | MeasP ([ f ], _) -> z_of_cold [] { f with qubit = fold (subst_g env f.qubit) }
                                 | Meas (q, _) -> rel_wire st loops [] (fold (subst_g env q)) cold = `Same
                                 | _ -> false)
                            | _ -> false)
                       | _ -> false in
                     let later_clear =
                       let ok = ref true in
                       for i = !last + 1 to n - 1 do
                         match accs.(i) with
                         | Some l -> List.iter (fun (a : access) ->
                             match cold_of a with
                             | `Hot -> ()
                             | _ -> if rel_wire st loops a.binders (fold a.wire) cold <> `Diff then ok := false) l
                         | None -> ok := false
                       done; !ok in
                     let monotone = List.for_all (fun l -> monotone_in l cold) loops in
                     let consumed = ends_with_measure && later_clear && monotone in
                     let per = if consumed then 3 else 6 in
                     let count, trip = trips loops in
                     let base = idx (Add (st.next, Mul (Lit per, trip))) in
                     let scratch = fold sc.slo in
                     let move_out = seq_all [
                       Ppm_transfer.split_z_at ~source:cold ~destination:scratch ~record:base;
                       Ppm_transfer.erase_z_branch_at ~source:scratch ~destination:cold ~record:(idx (Add (base, Lit 2))) ] in
                     let move_back = seq_all [
                       Ppm_transfer.split_z_at ~source:scratch ~destination:cold ~record:(idx (Add (base, Lit 3)));
                       Ppm_transfer.erase_z_branch_at ~source:cold ~destination:scratch ~record:(idx (Add (base, Lit 5))) ] in
                     let replacement =
                       flatten move_out @ Array.to_list span' @ (if consumed then [] else flatten move_back) in
                     st.generated <- flatten move_out @ (if consumed then [] else flatten move_back) @ st.generated;
                     let added = idx (Mul (Lit per, count)) in
                     (* the program's record count cannot name a gadget's formal: bound it by the
                        largest closed actual over the call sites *)
                     let added = match home with
                       | None -> added
                       | Some g ->
                           let formals = (Hashtbl.find st.sm.table g).gparams in
                           let env = List.filter_map (fun p ->
                             if mentions p added then Some (p, Site_facts.formal_max st.file g p) else None) formals in
                           if List.exists (fun (_, v) -> v = None) env then
                             stop "the record count mentions a formal of `%s` with no closed actual at its call sites" g
                           else idx (subst_g (List.map (fun (p, v) -> (p, Lit (Option.get v))) env) added) in
                     st.next <- idx (Add (st.next, added));
                     st.added <- idx (Add (st.added, added));
                     st.report.rewritten <- st.report.rewritten + 1;
                     st.report.records <- st.report.records @ [ added ];
                     note st "candidate %s: moved to scratch wire %s, %d statements, %s, records c[%s .. +%d)%s" what (pp scratch)
                       (!last - !first + 1) (if consumed then "consumed (no move back)" else "moved back")
                       (pp base) per (if loops = [] then "" else " per trip");
                     if consumed then
                       st.report.obligations <- st.report.obligations
                         @ [ Printf.sprintf "cold wire %s is not read after its consumption in %s (callers are not checked)" (pp cold) where ];
                     (* splice: the span is replaced; later keys see the new statements as untouched *)
                     let before = Array.sub stmts 0 !first and after = Array.sub stmts (!last + 1) (n - !last - 1) in
                     result := Array.concat [ before; Array.of_list replacement; after ];
                     true
                   with Stop why -> keep why))) !keys in
  (!result, progressed)

(* ── The scan. ───────────────────────────────────────────────────────────── *)

(* [scan ~mode st home where loops body] returns the body with its reads rewritten when [mode] is
   [None]; with [Some reason] every candidate is reported and kept, for that reason. *)
let rec scan ~mode st ~home where loops (body : ast) : ast =
  match body with
  | App _ | Nop -> sequence ~mode st ~home where loops body
  | ForRange (v, lo, hi, b) ->
      let b' = scan ~mode st ~home where ({ v; lo; hi; par = Qppm_parse.ends_with "__par" v } :: loops) b in
      if b' == b then body else ForRange (v, lo, hi, b')
  | ForRangeDown (v, hi, b) ->
      let b' = scan ~mode st ~home where ({ v; lo = Lit 0; hi; par = Qppm_parse.ends_with "__par" v } :: loops) b in
      if b' == b then body else ForRangeDown (v, hi, b')
  | ForRangeH _ -> note st "%s%s: a headfirst loop is not scanned" where (pp_loops loops); body
  | Ite (p, x, y) ->
      let x' = scan ~mode st ~home where loops x and y' = scan ~mode st ~home where loops y in
      if x' == x && y' == y then body else Ite (p, x', y')
  | Embed _ -> note st "%s%s: an embedding is not scanned: its wires are relative" where (pp_loops loops); body
  | _ -> sequence ~mode st ~home where loops body

and sequence ~mode st ~home where loops body : ast =
  let stmts = Array.of_list (flatten body) in
  (* general-basis moves first: a cold wire used in arbitrary bases by a span of this sequence *)
  let moved = ref false in
  let stmts =
    let rec go a k =
      if k = 0 then a else
      let a', progressed = move_sequence ~mode st ~home where loops a in
      if progressed then (moved := true; go a' (k - 1)) else a in
    go stmts 20 in
  let out = ref [] and changed = ref !moved in
  let emit p = out := p :: !out in
  (* the open run: its first and last cold-touching leaf, its cold wire, whether a hot leaf is in it *)
  let run = ref None in
  (* the neutral leaves after the run's last cold-touching leaf: they join the run if another
     cold-touching leaf follows, else they come after it *)
  let pending = ref [] and pending_hot = ref false in
  let flush () = List.iter emit (List.rev !pending); pending := []; pending_hot := false in
  let close () =
    (match !run with
     | None -> ()
     | Some (first, last, (fam, cold), hot) ->
         let leaves = last - first + 1 in
         let what = Printf.sprintf "%s%s: cold %s wire %s, %d leaves" where (pp_loops loops) fam (pp cold) leaves in
         let keep why =
           st.report.kept <- st.report.kept + 1;
           note st "candidate %s: kept: %s" what why;
           for i = first to last do emit stmts.(i) done in
         (* A cold wire that depends on a formal of the gadget is its calls' matter, as in
            call_window: the call that streams it is relocated into the hot family, which would
            move this window's cold wire into the scratch range. *)
         let of_formal = match home with
           | Some h -> (match Hashtbl.find_opt st.sm.table h with
               | Some (g : gadget) -> List.exists (fun p -> mentions p cold) g.gparams
               | None -> false)
           | None -> false in
         if of_formal then begin
           note st "%s: not a candidate: the cold wire depends on a formal of the gadget; its calls stream it" what;
           for i = first to last do emit stmts.(i) done end
         else if not hot then keep "no hot operand in the run"
         else match mode, loop_problem loops with
           | Some why, _ -> keep why
           | None, Some why -> keep why
           | None, None ->
               let sc = List.hd (List.assoc fam st.scratch) in
               check_scratch st ~home sc;
               let scratch = fold sc.slo in
               let count, trip = trips loops in
               let base = idx (Add (st.next, Mul (Lit 3, trip))) in
               let window = seq_all (Array.to_list (Array.sub stmts first leaves)) in
               emit (Ppm_transfer.split_z_at ~source:cold ~destination:scratch ~record:base);
               emit (reroute ~cold ~scratch window);
               emit (Ppm_transfer.erase_z_branch_at ~source:cold ~destination:scratch
                       ~record:(idx (Add (base, Lit 2))));
               let added = idx (Mul (Lit 3, count)) in
               st.next <- idx (Add (st.next, added));
               st.added <- idx (Add (st.added, added));
               st.report.rewritten <- st.report.rewritten + 1;
               st.report.records <- st.report.records @ [ added ];
               changed := true;
               note st "candidate %s: rewritten: scratch wire %s, records c[%s .. +3)%s" what (pp scratch)
                 (pp base) (if loops = [] then "" else " per trip"));
    run := None;
    flush () in
  Array.iteri (fun i s ->
    if List.memq s st.generated then begin close (); emit s end
    else if not (pure s) then begin
      close ();
      let s' = match s with
        | ForRange _ | ForRangeDown _ | ForRangeH _ | Ite _ | Embed _ -> [ scan ~mode st ~home where loops s ]
        | Cond (c, b) -> let b' = scan ~mode st ~home where loops b in [ if b' == b then s else Cond (c, b') ]
        | Call (h, args, MapId) ->
            (match Hashtbl.find_opt st.sm.table h with
             | Some g when List.length g.gparams = List.length args ->
                 (match call_window st ~home ~mode where loops g args with
                  | Not_a_candidate -> [ s ]
                  | Kept line -> st.report.kept <- st.report.kept + 1; note st "%s" line; [ s ]
                  | Rewritten (stmts, line) ->
                      st.report.rewritten <- st.report.rewritten + 1;
                      st.report.calls <- st.report.calls + 1;
                      note st "%s" line; stmts)
             | _ -> [ s ])
        | _ -> [ s ] in
      (match s' with [ x ] when x == s -> () | _ -> changed := true);
      List.iter emit s'
    end else begin
      let t = touch st loops s in
      if t.cold = [] then begin
        match !run, t.unplaced with
        | _, Some _ -> close (); emit s          (* a wire the layout cannot place: not a candidate *)
        | Some _, None -> pending := s :: !pending; if t.hot then pending_hot := true
        | None, None -> emit s
      end else begin
        let bad = match t.cold, t.cold_not_z, t.unplaced with
          | [ _ ], false, None -> None
          | _, true, _ -> Some "a cold wire is read as X or Y, not only as Z"
          | _ :: _ :: _, _, _ -> Some "the leaf reads two cold wires"
          | _, _, Some m -> Some ("a wire is not placed in one family: " ^ m)
          | _ -> Some "unclassified" in
        match bad with
        | Some why ->
            close ();
            st.report.kept <- st.report.kept + 1;
            note st "candidate %s%s: cold wire %s: kept: %s" where (pp_loops loops)
              (String.concat ", " (List.map (fun (_, w) -> pp w) t.cold)) why;
            emit s
        | None ->
            let key = List.hd t.cold in
            (match !run with
             | Some (first, _, k, hot) when k = key ->
                 pending := [];             (* inside the window now: it is sliced from [stmts] *)
                 run := Some (first, i, k, hot || !pending_hot || t.hot);
                 pending_hot := false
             | Some _ -> close (); run := Some (i, i, key, t.hot)
             | None -> run := Some (i, i, key, t.hot))
      end
    end) stmts;
  close ();
  if not !changed then body else seq_all (List.rev !out)

(* ── The scratch range must be untouched by the source. ──────────────────── *)

(* Disjointness of a wire term from a scratch range: the term lies wholly below or above it. *)
let disjoint (s : scratch) (t : Code_layout.term) =
  (try Code_layout.discharge t.Code_layout.eqs (Add (t.thi, Lit 1)) s.slo with _ -> false)
  || (try Code_layout.le_facts s.shi t.tlo with _ -> false)

(* Whether the program may touch scratch range [s]: a data access, the calls of the program
   expanded through the callees' own accesses, that the layout cannot show disjoint from it. *)
let scratch_untouched sm (file : qppm_file) (s : scratch) : (unit, string) result =
  Code_layout.with_facts (Code_layout.facts_of_unit None) @@ fun () ->
  match file.prog_body with
  | None -> Ok ()
  | Some body ->
      let out = ref [] in
      (match collect sm [] (Lit 0) [] body out with
       | exception Unsummarizable m -> Error ("an access cannot be summarised: " ^ m)
       | () ->
           (* many accesses repeat (a gadget called from several sites): decide each once *)
           let seen = Hashtbl.create 1024 in
           match List.find_map (fun (a : access) ->
             let key = (a.wire, a.binders) in
             match Hashtbl.find_opt seen key with
             | Some r -> r
             | None ->
             let r =
             (* a loop bound with a conditional is replaced by an upper bound: the range of the
                wire only grows, so a disjointness proved for it holds for the loop *)
             let binders = List.map (fun (v, lo, hi) ->
               ((v, (if has_cond lo then Lit 0 else lo), (if has_cond hi then fold (upper hi) else hi)))) a.binders in
             (* path-sensitive: the binders kept as variables under their trip facts, a conditional
                split into its branches (`Code_layout.outside_by_facts`) *)
             let by_facts () = Code_layout.outside_by_facts ~binders:a.binders a.wire ~lo:s.slo ~hi:s.shi in
             if has_cond a.wire then
               (if (try by_facts () with _ -> false) then None
                else Some (Printf.sprintf "the wire %s has a conditional" (pp a.wire)))
             else
             match Code_layout.term_of ~binders a.wire with
             | Some t when disjoint s t -> None
             | Some t ->
                 if (try by_facts () with _ -> false) then None
                 else Some (Printf.sprintf "the wires %s may lie in the scratch range" (Code_layout.pp_term t))
             | None ->
                 if (try by_facts () with _ -> false) then None
                 else Some (Printf.sprintf "the wire %s has no bound over its loop binders" (pp a.wire)) in
             Hashtbl.add seen key r; r) !out with
           | None -> Ok ()
           | Some why -> Error why)

(* ── The pass. ───────────────────────────────────────────────────────────── *)

let empty_report () =
  { rewritten = 0; calls = 0; kept = 0; records = []; obligations = []; log = [] }

(* The gadgets a nonzero shift or an embedding places. *)
let shifted_targets (file : qppm_file) : string list =
  let out = ref [] in
  let rec walk shifted = function
    | App (a, b) -> walk shifted a; walk shifted b
    | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) -> walk shifted b
    | Ite (_, a, b) -> walk shifted a; walk shifted b
    | Embed (e, b) -> walk (shifted || fold e <> Lit 0) b
    | Call (g, _, m) ->
        let by_map = match m with MapId -> false | MapShift e -> fold e <> Lit 0 in
        if (shifted || by_map) && not (List.mem g !out) then out := g :: !out
    | _ -> () in
  List.iter (fun g -> walk false g.gbody) file.gadgets;
  Option.iter (walk false) file.prog_body;
  !out

(* `stream-to=` T: a family name, or `FAM[LO, HI)`. *)
let parse_target fs target =
  let target = String.trim target in
  let family name = match List.find_opt (fun f -> f.Code_layout.name = name) fs with
    | Some f -> f | None -> fail "the layout has no family `%s`" name in
  match String.index_opt target '[' with
  | None -> let f = family target in (f, f.Code_layout.lo, f.Code_layout.hi)
  | Some i ->
      let f = family (String.trim (String.sub target 0 i)) in
      let span = String.sub target (i + 1) (String.length target - i - 1) in
      if not (Qppm_parse.ends_with ")" span) then fail "expected stream-to=FAM[LO, HI): `%s`" target;
      (match Code_layout.split_endpoints (String.sub span 0 (String.length span - 1)) with
       | Some (a, b) -> (f, Code_layout.endpoint a, Code_layout.endpoint b)
       | None -> fail "expected two endpoints in `%s`" target)

(** [apply ?bindings ~layout ~streams file]: [layout] is the parsed layout, [streams] the `stream-to=`
    attributes of its text (`Code_layout.streams`), [bindings] the `--specialize` scalars the scratch
    endpoints follow.  Returns the rewritten file and the report.
    A layout error (a named family that does not exist, a family streaming to itself) is a
    failure; a scratch range the source may touch, or a missing record count, keeps every
    candidate and says why. *)
let apply ?(bindings = []) ~(layout : Code_layout.t option) ~(streams : (string * string) list) (file : qppm_file)
  : qppm_file * report =
  let report = empty_report () in
  let say fmt = Printf.ksprintf (fun s -> report.log <- s :: report.log) fmt in
  let finish file = (file, { report with log = List.rev report.log; obligations = List.rev report.obligations }) in
  match layout with
  | None -> say "no layout: nothing to stream"; finish file
  | Some fs when streams = [] ->
      ignore fs; say "no family declares `stream-to=`: nothing to stream"; finish file
  | Some fs ->
      let family name = match List.find_opt (fun f -> f.Code_layout.name = name) fs with
        | Some f -> f | None -> fail "the layout has no family `%s`" name in
      let scratch_pairs = List.map (fun (cold, target) ->
        let c = family cold in
        let sfam, slo, shi = parse_target fs target in
        if c.Code_layout.name = sfam.Code_layout.name then fail "family `%s` streams to itself" cold;
        if List.mem_assoc sfam.name streams then
          fail "scratch family `%s` is itself cold (stream-to=%s)" sfam.name (List.assoc sfam.name streams);
        (* the scratch endpoints follow `--specialize` like the layout's *)
        let env = List.map (fun (n, v) -> n, Lit v) bindings in
        let bound e = if env = [] then fold e else fold (subst_idx env e) in
        (cold, { sfam; slo = bound slo; shi = bound shi; checked = false })) streams in
      let scratch = List.fold_left (fun acc (cold, sc) ->
        match List.assoc_opt cold acc with
        | Some l -> (cold, l @ [ sc ]) :: List.remove_assoc cold acc
        | None -> acc @ [ (cold, [ sc ]) ]) [] scratch_pairs in
      let sm = sums_of file.gadgets in
      Site_facts.compute fs file;
      let untouched = List.map (fun (cold, s) -> cold, scratch_untouched sm file s) scratch_pairs in
      (match List.find_opt (fun (_, r) -> Result.is_error r) untouched with
       | Some (cold, Error why) ->
           say "a scratch range of cold family %s may be touched by the source (%s): every candidate is kept"
             cold why
       | _ -> ());
      let usable = List.for_all (fun (_, r) -> Result.is_ok r) untouched in
      let st = { fs; scratch; sm; report; next = Lit 0; added = Lit 0; fresh = 0; file; generated = []; noted = Hashtbl.create 8; memo = Hashtbl.create 1024 } in
      let bits = match file.prog_bits with
        | Some b -> st.next <- fold b; Some b
        | None -> None in
      if usable && bits = None then
        say "the program declares no record count: reads are reported, not rewritten";
      let mode =
        if not usable then Some "the scratch range may be touched by the source"
        else if bits = None then Some "the program declares no record count" else None in
      (* Gadget placement: a gadget called at a nonzero shift (or under an embedding) is placed in
         one family by the layout and its wires are relative to its database: it has no
         cold-and-hot read.  Every other gadget keeps absolute wires. *)
      let placed = shifted_targets file in
      let gadgets = List.map (fun g ->
        if List.mem g.gname placed then begin
          note st "gadget %s is called at a shift: its wires are relative, not scanned" g.gname; g end
        else begin
          let t0 = Sys.time () in
          let b = Code_layout.with_facts (Code_layout.facts_of_unit (Some g.gname)) (fun () ->
            Hashtbl.reset st.memo;
            scan ~mode st ~home:(Some g.gname) ("gadget " ^ g.gname) [] g.gbody) in
          if Sys.getenv_opt "FORMALRV_STREAM_Z_TIMING" = Some "1" then
            Printf.eprintf "stream-z: gadget %s scanned in %.1f s\n%!" g.gname (Sys.time () -. t0);
          if b == g.gbody then g else { g with gbody = b } end) file.gadgets in
      let body = Option.map (fun b -> Code_layout.with_facts (Code_layout.facts_of_unit None) (fun () ->
        Hashtbl.reset st.memo;
        scan ~mode st ~home:None "program body" [] b)) file.prog_body in
      let prog_bits = match bits with
        | Some b when report.rewritten > 0 -> Some (idx (Add (b, st.added)))
        | b -> b in
      finish { file with gadgets; prog_body = body; prog_bits }
