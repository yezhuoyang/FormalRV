(* `merge-grids` (.qppm -> .qppm, optional): two phase grids in a row on the same pairs of wires become one, its
   guards the XOR of both tables (G25 F12: 76 grids, not 151).

     grid over (a, b) guarded by T1 ; grid over (a, b) guarded by T2
       becomes
     grid over (a, b) guarded by T1 xor T2

   Sound because each cell is one CZ, proved so by the lowering's own matcher (`Fused_two_qubit.match_fused`):
   CZ^x CZ^y = CZ^(x xor y).  Nothing else in the two grids is kept apart: the second grid's ancillas and
   records go with its gates, and a later read of one of those records is refused by the lowering.
   Test: compiler/test/qppm_to_qec/phase_tables.ml. *)
open Qppm_ast

let enabled () = !(Optional_passes.merge_grids.cell)
let count = ref 0

let merged (g1 : Phase_grid.t) (g2 : Phase_grid.t) =
  let open Phase_grid in
  let rename e = Stream_accesses.subst_g [ (g2.row, Gexpr.Var g1.row); (g2.col, Gexpr.Var g1.col) ] e in
  let same_wire (x : pfactor) (y : pfactor) = same_expr x.qubit (rename y.qubit) in
  if
    same_expr g1.row_lo g2.row_lo && same_expr g1.row_hi g2.row_hi && same_expr g1.col_lo g2.col_lo
    && same_expr g1.col_hi g2.col_hi && same_wire g1.a g2.a && same_wire g1.b g2.b
  then
    let source = { g2.source with cidx = rename g2.source.cidx } in
    let mask =
      match g2.mask with
      | Gexpr.PNonzero e -> Gexpr.PNonzero (rename e)
      | Gexpr.PIsZero e -> Gexpr.PIsZero (rename e)
      | Gexpr.PTestBit (e, k) -> Gexpr.PTestBit (rename e, rename k)
    in
    widen g1 ~binder:g2.binder ~count:(rename g2.count) ~source ~mask
  else None

let rec block = function
  | x :: y :: rest as items -> (
      match (Phase_grid.of_ast x, Phase_grid.of_ast y) with
      | Some g1, Some g2 -> (
          match merged g1 g2 with
          | Some g ->
              incr count;
              block (Phase_grid.to_ast g :: rest)
          | None -> inner x :: block (List.tl items))
      | _ -> inner x :: block (y :: rest))
  | l -> List.map inner l

and rewrite p = seq_all (block (Phase_grid.list_of p))

and inner = function
  | ForRange (v, a, b, p) -> ForRange (v, a, b, rewrite p)
  | ForRangeH (v, a, b, p) -> ForRangeH (v, a, b, rewrite p)
  | ForRangeDown (v, a, p) -> ForRangeDown (v, a, rewrite p)
  | Ite (g, a, b) -> Ite (g, rewrite a, rewrite b)
  | Cond (s, p) -> Cond (s, rewrite p)
  | CondNot (s, p) -> CondNot (s, rewrite p)
  | Embed (e, p) -> Embed (e, rewrite p)
  | x -> x

(* The program with every such pair merged, and how many merges. *)
let apply (f : qppm_file) : qppm_file * int =
  count := 0;
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = rewrite g.gbody }) f.gadgets in
  let prog_body = Option.map rewrite f.prog_body in
  ({ f with gadgets; prog_body }, !count)
