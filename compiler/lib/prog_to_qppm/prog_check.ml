(* ────────────────────────────────────────────────────────────────────────────
   prog_check.ml — P1, WELL-FORMEDNESS OF A PARSED `.prog`.

   Nothing downstream re-establishes these facts, and several are silently
   ASSUMED by later passes:
     • an unbound scalar evaluates to 0 (`Prog.eval_e`), so a typo compiles;
     • a call to an undefined gadget, or with the wrong arity, is priced ZERO by
       the resource count (`Ppmc.counts_with`, miss arm);
     • `CX a b` is read by the Clifford merge as the FACT `a ≠ b`
       (`Ppmc.run_distinct`), so `CX(i, i)` would authorise reorderings the gate
       does not justify.

   Judgement  Γ; Δ ⊢ c ok, with Γ the gadget signatures and Δ the scalars in scope
   (formals, file `params`, enclosing loop binders).  Rules
   (docs/design/PROG_TO_QPPM_PASSES.md §P1):

     [W-Expr]   fv(e) ⊆ Δ, every array read names a declared array
     [W-Gate]   operands well-formed and PAIRWISE SYNTACTICALLY DISTINCT;
                symbolic distinctness is recorded as an OBLIGATION the unit's
                `requires` must imply, never assumed silently
     [W-Loop]   v ∉ fv(lo);  Δ, v ⊢ body ok          (shadowing is a warning)
     [W-Call]   g ∈ Γ (after `uncompute`),  |args| = arity(g)
     [W-Ctrl]   the control is not an operand of the body; the body is coherent
     [W-Unit]   gadget names unique, formals unique, no reserved spelling
     [R-Use/One/All]  the sort `rec` of record-base formals (see `rec_sorts`)
     [R-First]  the first record slot in time is the unit's record base (see `first_diags`)
     [C-Slot/Outer/Gate]  the control slots of P2b (see `slot_diags`, `check_elaborated`)

   The result is a list of diagnostics.  `errors` are refusals; `obligations`
   are side conditions a later proof must discharge (they are not defects).
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Prog

type severity = Error | Warning | Obligation

type diag = { sev : severity; unit_ : string; msg : string }

let sev_string = function Error -> "error" | Warning -> "warning" | Obligation -> "obligation"

let diag_string (d : diag) = sev_string d.sev ^ " [" ^ d.unit_ ^ "] " ^ d.msg

(** Names no author may write: the compiler's own markers and binders. *)
let reserved (s : string) : bool =
  String.length s > 0
  && (s.[0] = '!' || s.[0] = '#' || starts_with "rv_" s || starts_with "__" s)

(** Free scalar variables and array names of an expression. *)
let rec fv (bound : string list) (e : gexpr) (vars : string list ref) (arrs : string list ref) =
  let go x = fv bound x vars arrs in
  match e with
  | Lit _ -> ()
  | Var v -> if not (List.mem v bound) && not (List.mem v !vars) then vars := !vars @ [ v ]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Pow (a, b) | Mod (a, b) -> go a; go b
  | Arr (n, i) ->
      if not (List.mem n !arrs) then arrs := !arrs @ [ n ];
      go i
  | TableMax (n, i) ->
      if not (List.mem n !arrs) then arrs := !arrs @ [ n ];
      go i
  | IfLt (x, y, a, b) -> go x; go y; go a; go b
  | RecBand (lo, hi, st) -> go lo; go hi; go st
  | Sum (v, bd, b) -> go bd; fv (v :: bound) b vars arrs

let pred_exprs = function PIsZero e | PNonzero e -> [ e ] | PTestBit (a, b) -> [ a; b ]

let map_exprs = function MGen e -> [ e ] | MTable es -> es

(** The operands a gate leaf touches, for distinctness and control checks. *)
let operands = function
  | CX_ q | CH q -> [ q ]
  | CRz (q, _) -> [ q ]
  | CCXg (a, b) -> [ a; b ]
  | CCCX (a, b, c) -> [ a; b; c ]
  | _ -> []

let rec gate_operands (c : circ) : gexpr list =
  match c with
  | CX_ _ | CH _ | CRz _ | CCXg _ | CCCX _ -> operands c
  | CCtrl (q, b) -> q :: gate_operands b
  | CSeq (a, b) | CIte (_, a, b) -> gate_operands a @ gate_operands b
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CEmbed (_, b)
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) ->
      gate_operands b
  | CSkip | CMeasure _ | CCall _ -> []

let rec incoherent (c : circ) : string option =
  match c with
  | CMeasure _ -> Some "a measurement"
  | CCif _ | CCifPar _ -> Some "a classically guarded block"
  | CSeq (a, b) | CIte (_, a, b) -> ( match incoherent a with Some s -> Some s | None -> incoherent b)
  | CCtrl (_, b) | CEmbed (_, b) | CForRange (_, _, _, b) | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      incoherent b
  | _ -> None

type env =
  { sigs : (string * int) list      (* gadget name -> arity *)
  ; arrays : string list
  ; globals : string list }         (* file `params` *)

(** The `arrays` header is not kept by `Prog.parse_file`; read it off the text. *)
let arrays_of_source (src : string) : string list =
  List.concat_map
    (fun l ->
      let t = trim (List.hd (split_on "#" l)) in
      if starts_with "arrays " t then
        List.filter (fun s -> s <> "") (List.map trim (split_on "," (drp 7 t)))
      else [])
    (split_on "\n" src)

let check_unit ?(elaborated = false) (env : env) (unit_ : string) (formals : string list)
    (widths : gexpr list) (body : circ) : diag list =
  let out = ref [] in
  let add sev fmt = Printf.ksprintf (fun msg -> out := !out @ [ { sev; unit_; msg } ]) fmt in
  (* After P2 the compiler's own names (`!ctl!g`, `__cw`, …) are present by construction. *)
  let reserved s = (not elaborated) && reserved s in
  (* [W-Unit] *)
  List.iter (fun p -> if reserved p then add Error "formal `%s` uses a reserved spelling" p) formals;
  let rec dups = function
    | [] -> ()
    | x :: rest -> if List.mem x rest then add Error "formal `%s` is declared twice" x; dups rest
  in
  dups formals;
  (* implicit binders: the record base every `c[k]` carries, and a map's index *)
  let base_scope = (rec_base_var :: idx_var :: formals) @ env.globals in
  let expr (scope : string list) (where : string) (e : gexpr) =
    let vars = ref [] and arrs = ref [] in
    fv scope e vars arrs;
    List.iter (fun v -> add Error "unbound variable `%s` in %s (it would evaluate to 0)" v where) !vars;
    List.iter
      (fun a -> if not (List.mem a env.arrays) then add Error "undeclared array `%s` in %s" a where)
      !arrs
  in
  List.iter (expr ("dim" :: base_scope) "the width declaration") widths;
  let distinct (scope : string list) (what : string) (ops : gexpr list) =
    let ops = List.map fold_e ops in
    let rec pairs = function
      | [] -> ()
      | a :: rest ->
          List.iter
            (fun b ->
              if a = b then add Error "%s has two identical operands `%s`" what (pretty a)
              else if closed_e a && closed_e b then
                (if eval0 a = eval0 b then add Error "%s operands `%s` and `%s` are the same wire" what (pretty a) (pretty b))
              else add Obligation "%s requires `%s != %s`" what (pretty a) (pretty b))
            rest;
          pairs rest
    in
    ignore scope;
    pairs ops
  in
  let rec go (scope : string list) (c : circ) =
    let e = expr scope in
    match c with
    | CSkip -> ()
    | CX_ q -> e "`X`" q
    | CH q -> e "`H`" q
    | CRz (q, k) -> e "`Rz`" q; e "`Rz` depth" k
    | CCXg (a, b) -> e "`CX`" a; e "`CX`" b; distinct scope "`CX`" [ a; b ]
    | CCCX (a, b, t) -> e "`CCX`" a; e "`CCX`" b; e "`CCX`" t; distinct scope "`CCX`" [ a; b; t ]
    | CCtrl (q, b) ->
        e "a control" q;
        (match incoherent b with
         | Some what -> add Error "a quantum control over %s" what
         | None -> ());
        List.iter
          (fun o ->
            let q' = fold_e q and o' = fold_e o in
            if q' = o' then add Error "control `%s` is also an operand of its body" (pretty q)
            else if not (closed_e q' && closed_e o') then
              add Obligation "control requires `%s != %s`" (pretty q') (pretty o'))
          (gate_operands b);
        go scope b
    | CSeq (a, b) -> go scope a; go scope b
    | CMeasure (q, k) -> e "a measured wire" q; e "a record index" k
    | CCif (k, b) -> e "a record guard" k; go scope b
    | CCifPar (v, n, k, p, b) ->
        e "a parity count" n;
        let inner = v :: scope in
        expr inner "a parity site" k;
        List.iter (expr inner "a parity mask") (pred_exprs p);
        go scope b
    | CEmbed (o, b) -> e "a placement offset" o; go scope b
    | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
        loop scope v lo hi b
    | CForRangeDown (v, hi, b) -> loop scope v (Lit 0) hi b
    | CIte (p, x, y) ->
        List.iter (e "a branch predicate") (pred_exprs p);
        go scope x; go scope y
    | CCall (nm, args, m) ->
        let callee = callee_of nm in
        (match List.assoc_opt callee env.sigs with
         | None -> add Error "call to undefined gadget `%s`" callee
         | Some n ->
             if n <> List.length args then
               add Error "`%s` takes %d argument(s), called with %d" callee n (List.length args));
        List.iter (e ("an argument of `" ^ callee ^ "`")) args;
        List.iter (e ("the placement of `" ^ callee ^ "`")) (map_exprs m)
  and loop scope v lo hi b =
    expr scope "a loop bound" lo;
    expr scope "a loop bound" hi;
    if mentions_e v lo then add Error "loop binder `%s` occurs in its own lower bound" v;
    if reserved v then add Error "loop binder `%s` uses a reserved spelling" v;
    if List.mem v scope && v <> rec_base_var && v <> idx_var then
      add Warning "loop binder `%s` shadows a name already in scope" v;
    go (v :: scope) b
  in
  go base_scope body;
  !out

(* ── The sort `rec`: which formal of a gadget is its record base. ─────────────

   A gadget addresses its records relative to ONE formal (`c[r + k]`), and the
   program passes the base of its own record register there (P2a, the rule
   `Progc.resolve_rec_args`).  Which formal that is, is a SORT, inferred here:

     [R-Use]    a record write, a record read, or an argument at a `rec` position
                of a callee, whose index is `v + …` with `v` a formal:  v : rec
     [R-One]    a gadget has at most one formal of sort `rec`
     [R-All]    if a gadget has a `rec` formal, every record index it writes,
                reads or passes on is relative to it

   `R-Use` is a least fixpoint over the call graph (monotone: positions are only
   added), so recursion and forward references need no ordering.  A violation of
   `R-One` or `R-All` is an ERROR: the old compiler silently treated such a gadget
   as having no record base, and its records were then not rebased.
   ──────────────────────────────────────────────────────────────────────────── *)

let rec base_var_of : gexpr -> string option = function
  | Var v -> Some v
  | Add (a, _) | Sub (a, _) -> base_var_of a
  | _ -> None

let rec rec_writes : circ -> gexpr list = function
  | CMeasure (_, c) -> [ c ]
  | CSeq (a, b) | CIte (_, a, b) -> rec_writes a @ rec_writes b
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CCtrl (_, b) | CEmbed (_, b) -> rec_writes b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> rec_writes b
  | _ -> []

let rec rec_reads : circ -> gexpr list = function
  | CCif (c, b) | CCifPar (_, _, c, _, b) -> c :: rec_reads b
  | CSeq (a, b) | CIte (_, a, b) -> rec_reads a @ rec_reads b
  | CCtrl (_, b) | CEmbed (_, b) -> rec_reads b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> rec_reads b
  | _ -> []

let rec call_arg_sites : circ -> (string * gexpr list) list = function
  | CCall (n, args, _) -> [ (n, args) ]
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CCtrl (_, b) | CEmbed (_, b) -> call_arg_sites b
  | CSeq (a, b) | CIte (_, a, b) -> call_arg_sites a @ call_arg_sites b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> call_arg_sites b
  | _ -> []

let index_of (x : string) (l : string list) : int option =
  let rec go i = function [] -> None | y :: t -> if y = x then Some i else go (i + 1) t in
  go 0 l

(** A gadget's own record index is parsed as `#recBase + e`; the sort reads `e`. *)
let strip_rec_base (e : gexpr) : gexpr =
  match e with Add (Var v, x) when v = rec_base_var -> x | _ -> e

(** Every record-position expression of a gadget, given the `rec` positions known so far. *)
let rec_uses (pos : string -> int list) (d : gadget_decl) : gexpr list =
  List.map strip_rec_base (rec_writes d.dbody @ rec_reads d.dbody)
  @ List.concat_map
      (fun (n, args) -> List.filter_map (fun p -> List.nth_opt args p) (pos (callee_of n)))
      (call_arg_sites d.dbody)

(** [R-Use] to its least fixpoint: gadget name -> formal positions of sort `rec`. *)
let rec_positions (gs : gadget_decl list) : (string * int list) list =
  let step tbl =
    let pos nm = match List.assoc_opt nm tbl with Some l -> l | None -> [] in
    List.map
      (fun (d : gadget_decl) ->
        ( d.dname
        , List.sort_uniq compare
            (List.filter_map
               (fun e -> match base_var_of e with Some v -> index_of v d.dparams | None -> None)
               (rec_uses pos d)) ))
      gs
  in
  let rec go tbl =
    let tbl' = step tbl in
    if tbl' = tbl then tbl else go tbl'
  in
  go (List.map (fun (d : gadget_decl) -> (d.dname, [])) gs)

(** The sort table (gadget -> the position of its `rec` formal) and the [R-One]/[R-All]
    diagnostics. *)
let rec_sorts (gs : gadget_decl list) : (string * int) list * diag list =
  let tbl = rec_positions gs in
  let pos nm = match List.assoc_opt nm tbl with Some l -> l | None -> [] in
  let out = ref [] in
  let add unit_ fmt = Printf.ksprintf (fun msg -> out := !out @ [ { sev = Error; unit_; msg } ]) fmt in
  let sorts =
    List.filter_map
      (fun (d : gadget_decl) ->
        match pos d.dname with
        | [] -> None
        | [ p ] ->
            let v = List.nth d.dparams p in
            List.iter
              (fun e ->
                if base_var_of e <> Some v then
                  add d.dname "record index `%s` is not relative to the record base `%s`" (pretty e) v)
              (rec_uses pos d);
            Some (d.dname, p)
        | ps ->
            add d.dname "two record-base formals: %s"
              (String.concat ", " (List.map (fun p -> "`" ^ List.nth d.dparams p ^ "`") ps));
            None)
      gs
  in
  (sorts, !out)

(* ── [R-First]: a unit's record register opens at its base. ───────────────────

   The slot a unit writes FIRST IN TIME is its record base: the `rec` formal itself in a gadget
   that has one, slot 0 in a program and in a gadget that has none.  A record origin is a
   `measure`, or a call that hands a callee its record base.  Loop binders stand at their
   first-trip value (`lo` ascending, `hi - 1` descending); the arms of a compile-time `if` are
   alternatives and each is judged; a `seq` looks past its left half only when that half may
   write no record.

   This is clause (1d-iii) of the Lean reader (`FormalRV/QParamSpec/Parser.lean`,
   `recBaseDoesNotStartAtBase`, with its `firstOriginsX` and `surelyOrigin`), and the comparison
   is that reader's: syntactic equality after `normE`, which `reader_norm_e` below states rule
   for rule.  Before this rule a gadget whose first write landed above its base compiled, and
   the Lean reader of the same file refused it.
   ────────────────────────────────────────────────────────────────────────── *)

(** The Lean reader's `normE` (`FormalRV/QParamSpec/Core/Normalise.lean`): constant folding and
    the unit and zero laws that hold in the naturals, in that definition's order of rules.
    `Prog.fold_e` has only some of the `+`, `-` and `·` rules: it leaves `2^0` unfolded, and the
    first slot of a doubling ladder, `cb + (2^0 - 1)·2^k`, is `cb` only after that fold.  A literal
    result an OCaml integer cannot hold is left unfolded, which can only refuse. *)
let rec reader_norm_e (e : gexpr) : gexpr =
  let lit f m n unfolded = match f m n with v -> Lit v | exception Refused _ -> unfolded in
  match e with
  | Var _ | Lit _ | Sum _ -> e
  | Add (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit 0, y -> y
      | x, Lit 0 -> x
      | Lit m, Lit n -> lit checked_add m n (Add (Lit m, Lit n))
      | x, y -> Add (x, y))
  | Sub (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit 0, _ -> Lit 0
      | x, Lit 0 -> x
      | Lit m, Lit n -> Lit (max 0 (m - n))
      | x, y -> Sub (x, y))
  | Mul (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit 0, _ | _, Lit 0 -> Lit 0
      | Lit 1, y -> y
      | x, Lit 1 -> x
      | Lit m, Lit n -> lit checked_mul m n (Mul (Lit m, Lit n))
      | x, y -> Mul (x, y))
  | Div (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | x, Lit 1 -> x
      | Lit m, Lit n -> Lit (if n = 0 then 0 else m / n)
      | x, y -> Div (x, y))
  | Pow (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | _, Lit 0 -> Lit 1
      | x, Lit 1 -> x
      | Lit m, Lit n -> lit checked_pow m n (Pow (Lit m, Lit n))
      | x, y -> Pow (x, y))
  | Mod (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit m, Lit n -> Lit (if n = 0 then m else m mod n)
      | x, y -> Mod (x, y))
  | Arr (n, i) -> Arr (n, reader_norm_e i)
  | TableMax (n, b) -> TableMax (n, reader_norm_e b)
  | IfLt (x, y, a, b) -> (
      match (reader_norm_e x, reader_norm_e y) with
      | Lit p, Lit q -> if p < q then reader_norm_e a else reader_norm_e b
      | x', y' -> IfLt (x', y', reader_norm_e a, reader_norm_e b))
  | RecBand (lo, hi, st) -> RecBand (reader_norm_e lo, reader_norm_e hi, reader_norm_e st)

(** Does this term write a record on every path through it?  A runtime guard, a control and a
    loop (which may run no trip) do not count. *)
let rec surely_origin (pos : string -> int option) : circ -> bool = function
  | CMeasure _ -> true
  | CCall (n, args, _) -> (
      match pos (callee_of n) with Some p -> List.nth_opt args p <> None | None -> false)
  | CSeq (a, b) -> surely_origin pos a || surely_origin pos b
  | CIte (_, a, b) -> surely_origin pos a && surely_origin pos b
  | CEmbed (_, b) -> surely_origin pos b
  | _ -> false

(** The record origins that can be first in time, one per executable branch, with the enclosing
    loop binders [bs] at their first-trip value. *)
let rec first_origins (pos : string -> int option) (bs : (string * gexpr) list) : circ -> gexpr list
    = function
  | CMeasure (_, c) -> [ subst_e bs (strip_rec_base c) ]
  | CCall (n, args, _) -> (
      match pos (callee_of n) with
      | Some p -> ( match List.nth_opt args p with Some a -> [ subst_e bs a ] | None -> [])
      | None -> [])
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CCtrl (_, b) | CEmbed (_, b) -> first_origins pos bs b
  | CSeq (a, b) ->
      let fa = first_origins pos bs a in
      if surely_origin pos a then fa else fa @ first_origins pos bs b
  | CIte (_, a, b) -> first_origins pos bs a @ first_origins pos bs b
  | CForRange (v, lo, _, b) | CForRangeH (v, lo, _, b) -> first_origins pos ((v, lo) :: bs) b
  | CForRangeDown (v, hi, b) -> first_origins pos ((v, Sub (hi, Lit 1)) :: bs) b
  | _ -> []

(** [R-First], on the source file: a program's `c[k]` and the record-base arguments of its calls
    are still relative to the program's own base there (P2a adds it). *)
let first_diags (f : prog_file) : diag list =
  let sorts = fst (rec_sorts f.fgadgets) in
  let pos nm = List.assoc_opt nm sorts in
  let out = ref [] in
  let judge unit_ (base : gexpr) (what : string) (body : circ) =
    List.iter
      (fun e ->
        let first = reader_norm_e e in
        if first <> base then
          out :=
            !out
            @ [ { sev = Error
                ; unit_
                ; msg = Printf.sprintf "the first record slot in time, `%s`, is not %s" (pretty first) what
                } ])
      (first_origins pos [] body)
  in
  List.iter
    (fun (d : gadget_decl) ->
      match pos d.dname with
      | Some p ->
          let v = List.nth d.dparams p in
          judge d.dname (Var v) (Printf.sprintf "the record base `%s`" v) d.dbody
      | None -> judge d.dname (Lit 0) "slot 0 (the gadget has no record-base formal)" d.dbody)
    f.fgadgets;
  List.iter
    (fun (p : prog_decl) -> judge p.pname (Lit 0) "slot 0 of the program's records" p.pbody)
    f.fprograms;
  !out

(* ── The control slots (P2b, `Ctrl_elim`). ────────────────────────────────────

   Control elimination gives every controlled gadget `g` a control-copy wire and a scratch wire,
   `Ctrl_elim.slots g`, and the program one outer scratch wire.  The compiler chooses them; P1
   checks them:

     [C-Slot]   the control-copy and the scratch wire of a slot are not the same expression
     [C-Outer]  a program whose elimination needs the OUTER scratch wire is refused: the wire the
                table names is not inside the program's declared register
     [C-Gate]   after P2, [W-Gate] on the twins and on the rewritten program: each use of a slot
                beside a body wire is an error if the two are the same expression, and an
                obligation `slot != wire` otherwise (`check_elaborated`)
   ──────────────────────────────────────────────────────────────────────────── *)

let rec circ_mentions (v : string) (c : circ) : bool =
  let e = mentions_e v in
  match c with
  | CSkip -> false
  | CX_ q | CH q -> e q
  | CRz (q, k) -> e q || e k
  | CCXg (a, b) -> e a || e b
  | CCCX (a, b, t) -> e a || e b || e t
  | CCtrl (q, b) -> e q || circ_mentions v b
  | CSeq (a, b) -> circ_mentions v a || circ_mentions v b
  | CIte (p, a, b) -> List.exists e (pred_exprs p) || circ_mentions v a || circ_mentions v b
  | CMeasure (q, k) -> e q || e k
  | CCif (k, b) -> e k || circ_mentions v b
  | CCifPar (_, n, k, p, b) -> e n || e k || List.exists e (pred_exprs p) || circ_mentions v b
  | CEmbed (o, b) -> e o || circ_mentions v b
  | CForRange (_, lo, hi, b) | CForRangeH (_, lo, hi, b) -> e lo || e hi || circ_mentions v b
  | CForRangeDown (_, hi, b) -> e hi || circ_mentions v b
  | CCall (_, args, m) -> List.exists e args || List.exists e (map_exprs m)

(** [C-Slot] and [C-Outer], on the source file. *)
let slot_diags (f : prog_file) : diag list =
  let out = ref [] in
  let add unit_ fmt = Printf.ksprintf (fun msg -> out := !out @ [ { sev = Error; unit_; msg } ]) fmt in
  List.iter
    (fun (d : prog_decl) ->
      if Ctrl_elim.has_ctrl d.pbody then begin
        (* every gadget reached from under a control gets a twin, hence a slot *)
        let rec closure seen = function
          | [] -> seen
          | n :: rest ->
              if List.mem n seen then closure seen rest
              else
                let callees =
                  match List.find_opt (fun (g : gadget_decl) -> g.dname = n) f.fgadgets with
                  | Some g -> Ctrl_elim.called_names g.dbody
                  | None -> []
                in
                closure (seen @ [ n ]) (callees @ rest)
        in
        List.iter
          (fun n ->
            let s = Ctrl_elim.slots n in
            if fold_e s.Ctrl_elim.cw = fold_e s.Ctrl_elim.anc then
              add d.pname "the control slot of `%s` names one wire `%s` for both the control copy and the scratch"
                n (pretty s.Ctrl_elim.cw))
          (closure [] (Ctrl_elim.ctrl_callees d.pbody));
        (* [C-Outer]: eliminate with a marker in place of the outer scratch wire *)
        let marker = "__outer_anc" in
        match Ctrl_elim.elim_ctrl_g (Var marker) d.pbody with
        | Some b when circ_mentions marker b ->
            add d.pname
              "a control directly over a Toffoli needs an outer scratch wire, and the wire the slot table names (`%s`) is not inside the program's declared register; put the Toffoli in a gadget"
              (pretty Ctrl_elim.outer_anc)
        | _ -> ()
      end)
    f.fprograms;
  !out

let check_file ?(source = "") ?(elaborated = false) (f : prog_file) : diag list =
  let env =
    { sigs = List.map (fun (g : gadget_decl) -> (g.dname, List.length g.dparams)) f.fgadgets
    ; arrays = arrays_of_source source
    ; globals = f.fparams }
  in
  let dup_units =
    let rec go seen acc = function
      | [] -> acc
      | (g : gadget_decl) :: rest ->
          if List.mem g.dname seen then
            go seen (acc @ [ { sev = Error; unit_ = g.dname; msg = "gadget declared twice" } ]) rest
          else go (g.dname :: seen) acc rest
    in
    go [] [] f.fgadgets
  in
  let reserved_units =
    List.filter_map
      (fun (g : gadget_decl) ->
        if (not elaborated) && reserved g.dname then
          Some { sev = Error; unit_ = g.dname; msg = "gadget name uses a reserved spelling" }
        else None)
      f.fgadgets
  in
  dup_units @ reserved_units @ snd (rec_sorts f.fgadgets)
  @ (if elaborated then [] else first_diags f @ slot_diags f)
  @ List.concat_map
      (fun (g : gadget_decl) ->
        check_unit ~elaborated env g.dname g.dparams [ g.dwidth; g.dcwidth ] g.dbody)
      f.fgadgets
  @ List.concat_map
      (fun (p : prog_decl) -> check_unit ~elaborated env p.pname [] [ p.pqubits; p.precords ] p.pbody)
      f.fprograms

(** [C-Gate]: P1 on the output of P2.  Its errors are refusals like the source's; its obligations
    include every `slot != body wire` the control twins rely on. *)
let check_elaborated ?(source = "") (f : prog_file) : diag list = check_file ~source ~elaborated:true f

let errors (ds : diag list) = List.filter (fun d -> d.sev = Error) ds
let obligations (ds : diag list) = List.filter (fun d -> d.sev = Obligation) ds
