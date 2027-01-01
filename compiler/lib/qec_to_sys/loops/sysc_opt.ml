(* Optional program transformations between C2 and P4 (docs/design/QEC_TO_SYS_PASSES.md
   §4.6a).  Each is selected by name and changes only cost, never semantics.

   `unroll-small`: a loop whose trip count is a literal n is replaced by its n bodies with
   the index substituted, when n = 1 (always: one copy, nothing grows), or when 1 < n <= 8,
   the body is at most 64 statements and defines no group (so no group is defined twice).
   A loop of more trips stays a loop even when its copies would be few statements: unrolled,
   its trips join their segment, and a segment over the pipeliner's item limit is not
   pipelined (GE2021's phase-up).  A loop of 0 trips is dropped.  P6 schedules every loop as a barrier; an
   unrolled body joins its segment, where the list scheduler overlaps independent work.
   C2 has already checked the templates; substitution does not change a template. *)

open Gexpr
open Sysc_ir
open Unit_rewrites
open Presence_split

let rec peel_first (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map peel_first (items p)))
  | For (v, lo, hi, body) ->
      let body = peel_first body in
      let inner = symbolic_loops body in
      let first = monus_bounds (subst_prog [ (v, lo) ] body) in
      let rest = monus_bounds (subst_prog [ (v, fold (Add (Var v, Add (lo, Lit 1)))) ] body) in
      if inner > 0 && symbolic_loops first < inner && symbolic_loops rest < inner then begin
        incr peel_counter;
        let tag = Printf.sprintf "#peel%d" !peel_counter in
        let first = rename_groups (fun g -> if defines_group g body then g ^ tag else g) first in
        let g = Printf.sprintf "rv_peel%d" !peel_counter in
        seq_all
          [
            For (g, Lit 0, fold (Sub (Lit 1, Sub (Lit 1, Sub (hi, lo)))), first);
            For (v, Lit 0, fold (Sub (hi, Add (lo, Lit 1))), rest);
          ]
      end
      else For (v, lo, hi, body)
  | Guard (bs, body) -> Guard (bs, peel_first body)
  | GuardNot (bs, body) -> GuardNot (bs, peel_first body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, peel_first a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Distance_split.reset ();
  Presence_split.reset ();
  Range_split.reset ();
  Unit_rewrites.reset ()
