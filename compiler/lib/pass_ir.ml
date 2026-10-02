(* ────────────────────────────────────────────────────────────────────────────
   pass_ir.ml — THE CONTROL SKELETON SHARED BY EVERY FRONT-END INTERMEDIATE IR.

   The `.prog` -> `.qppm` front end is a chain of passes
   (docs/design/PROG_TO_QPPM_PASSES.md):

       P3 dictionary  : Prog.circ              -> run   prog     (Pass_dict)
       P4 merge       : run prog               -> run   prog     (Pass_merge)
       P5 selection   : run prog               -> block prog     (Pass_select)
       P6 allocation  : block prog             -> Qppm_ast.ast   (Pass_alloc)

   Between P3 and P6 the CONTROL STRUCTURE never changes; only the straight-line
   leaves do.  So every intermediate IR is ONE skeleton, parameterised by its leaf
   type, and a pass that rewrites leaves is `map_leaves`.  That is the whole reason
   P4 and P5 have no structural rules of their own: their structural rules are the
   congruence of this skeleton, stated once.

   A `prog` is a LIST of items, and in a well-formed IR no two `Leaf`s are adjacent
   (`run_maximal`).  The retired fused compiler (`Ppmc.to_ppm_pending`) merged across
   arbitrary `seq`/`skip` nesting; the list form makes that maximality a property
   of the data rather than of a traversal.

   ⚠ `Cond` carries a `Qppm_ast.csite` and `Call` a `Qppm_ast.map_expr`: the
   source-to-target translation of classical sites and placement maps happens in P3,
   which is the pass that owns the source syntax.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr

type loop_kind =
  | Asc   (* for lo <= v < hi *)
  | Head  (* for lo <= v < hi headfirst *)
  | Desc  (* for hi > v >= 0 ; lo is always Lit 0 *)

type 'l item =
  | Leaf of 'l
  | Meas of gexpr * gexpr                               (* measure Z q[q] -> c[c] *)
  | Cond of Qppm_ast.csite * 'l prog                    (* when c[k]: body *)
  | CondPar of string * gexpr * Qppm_ast.csite * gpred * 'l prog
      (* record-parity guard: binder, count, family site, mask; the destination
         record is chosen by the allocator (P6), not here *)
  | Embed of gexpr * 'l prog
  | Loop of loop_kind * string * gexpr * gexpr * 'l prog
  | Ite of gpred * 'l prog * 'l prog
  | Call of string * gexpr list * Qppm_ast.map_expr

and 'l prog = 'l item list

(** Leaf rewriting under the skeleton's congruence. *)
let rec map_leaves (f : 'a -> 'b) (p : 'a prog) : 'b prog = List.map (map_item f) p

and map_item (f : 'a -> 'b) (i : 'a item) : 'b item =
  match i with
  | Leaf l -> Leaf (f l)
  | Meas (q, c) -> Meas (q, c)
  | Cond (c, b) -> Cond (c, map_leaves f b)
  | CondPar (v, n, c, p, b) -> CondPar (v, n, c, p, map_leaves f b)
  | Embed (o, b) -> Embed (o, map_leaves f b)
  | Loop (k, v, lo, hi, b) -> Loop (k, v, lo, hi, map_leaves f b)
  | Ite (p, x, y) -> Ite (p, map_leaves f x, map_leaves f y)
  | Call (n, a, m) -> Call (n, a, m)

(** No two adjacent leaves, at any depth. *)
let rec run_maximal (p : 'a prog) : bool =
  let rec adjacent = function
    | Leaf _ :: Leaf _ :: _ -> true
    | _ :: rest -> adjacent rest
    | [] -> false
  in
  (not (adjacent p))
  && List.for_all
       (function
         | Cond (_, b) | CondPar (_, _, _, _, b) | Embed (_, b) | Loop (_, _, _, _, b) ->
             run_maximal b
         | Ite (_, x, y) -> run_maximal x && run_maximal y
         | Leaf _ | Meas _ | Call _ -> true)
       p

(* ── Printing, for `prog_passes dump`.  Human-readable; not a proof input. ── *)

let ind n = String.make n ' '

let pretty_pred = Prog.pred_of

let loop_head (k : loop_kind) (v : string) (lo : gexpr) (hi : gexpr) : string =
  match k with
  | Asc -> "for " ^ Prog.pretty lo ^ " <= " ^ v ^ " < " ^ Prog.pretty hi ^ ":"
  | Head -> "for " ^ Prog.pretty lo ^ " <= " ^ v ^ " < " ^ Prog.pretty hi ^ " headfirst:"
  | Desc -> "for " ^ Prog.pretty hi ^ " > " ^ v ^ " >= 0:"

let rec render (leaf : int -> 'l -> string list) (i : int) (p : 'l prog) : string list =
  List.concat_map (render_item leaf i) p

and render_item (leaf : int -> 'l -> string list) (i : int) (it : 'l item) : string list =
  match it with
  | Leaf l -> leaf i l
  | Meas (q, c) -> [ ind i ^ "measure Z q[" ^ Prog.pretty q ^ "] -> c[" ^ Prog.pretty c ^ "]" ]
  | Cond (c, b) -> (ind i ^ "when " ^ Ppmc.csite_pretty c ^ ":") :: render leaf (i + 2) b
  | CondPar (v, n, c, p, b) ->
      (ind i ^ "when parity " ^ v ^ " < " ^ Prog.pretty n ^ " . (" ^ Ppmc.csite_pretty c
       ^ " and " ^ pretty_pred p ^ "):")
      :: render leaf (i + 2) b
  | Embed (o, b) -> (ind i ^ "embed " ^ Prog.pretty o ^ ":") :: render leaf (i + 2) b
  | Loop (k, v, lo, hi, b) -> (ind i ^ loop_head k v lo hi) :: render leaf (i + 2) b
  | Ite (p, x, y) ->
      ((ind i ^ "if " ^ pretty_pred p ^ ":") :: render leaf (i + 2) x)
      @ ((ind i ^ "else:") :: render leaf (i + 2) y)
  | Call (n, a, m) ->
      [ ind i ^ n ^ "(" ^ String.concat ", " (List.map Prog.pretty a) ^ ") " ^ Ppmc.map_of m ]
