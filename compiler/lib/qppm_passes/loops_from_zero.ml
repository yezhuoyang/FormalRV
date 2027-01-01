(* `loops-from-zero`: every loop counts up from zero.

   `for i <= j < n: B(j)` is `for 0 <= j < n - i: B(i + j)`, and `for n > j >= 0: B(j)` is
   `for 0 <= j < n: B(n - 1 - j)`: the same trips in the same order.  A trip's private addresses are its
   number times their count, so with a loop from zero they are a multiple of its index, also where the
   loop starts at the index of another one. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.loops_from_zero.cell)

(* the index form of [e], in which `if a < b then x else y` is a sum of products *)
let index e = fold (of_gexpr e)

(** The program with its loops so, and how many were rewritten. *)
let apply (file : qppm_file) : qppm_file * int =
  (* no binder is bound twice, so that a substitution captures nothing *)
  let file = Qppm_hygiene.normalize file and rewritten = ref 0 in
  let shifted v by b =
    incr rewritten;
    map_exprs
      (fun e ->
        if Qppm_hygiene.(List.mem v (expr_names e)) then fold (subst_idx [ (v, by) ] (of_gexpr e)) else e)
      b
  in
  let rec go = function
    | ForRange (v, lo, hi, b) when Qppm_hygiene.expr_names lo <> [] ->
        ForRange (v, Lit 0, index (Sub (hi, lo)), go (shifted v (Add (index lo, Var v)) b))
    | ForRangeH (v, lo, hi, b) when Qppm_hygiene.expr_names lo <> [] ->
        ForRangeH (v, Lit 0, index (Sub (hi, lo)), go (shifted v (Add (index lo, Var v)) b))
    | ForRangeDown (v, hi, b) ->
        ForRange (v, Lit 0, index hi, go (shifted v (Sub (index hi, Add (Var v, Lit 1))) b))
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
    | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, go b)
    | App (a, b) ->
        let a = go a in
        App (a, go b)
    | Ite (p, a, b) ->
        let a = go a in
        Ite (p, a, go b)
    | Cond (site, b) -> Cond (site, go b)
    | CondNot (site, b) -> CondNot (site, go b)
    | Embed (shift, b) -> Embed (shift, go b)
    | ( Nop | Call _ | MeasP _ | ParityC _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _
      | Rot _ ) as p ->
        p
  in
  let file =
    {
      file with
      prog_body = Option.map go file.prog_body;
      gadgets = List.map (fun g -> { g with gbody = go g.gbody }) file.gadgets;
    }
  in
  (file, !rewritten)
