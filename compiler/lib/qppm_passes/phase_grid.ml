(* A phase grid, as the half-split power products use it (shared by `merge-grids` and `pending-release`):

     for mL: for mH:
       parity r <- XOR i < n . (c[e(i)] AND mask(i))
       when r: CZ(q[row(mL)], q[col(mH)])

   The guard of a cell is a parity of records, so a further table joins a grid by widening the parity's family:
   `XOR i < n + n2` reads the first family for i < n and the second after it, into the same record, with no
   new record and no new gate.  Since CZ^a CZ^b = CZ^(a xor b), this is the whole of merging phase tables. *)
open Gexpr
open Qppm_ast

let key e = norm (fold (of_gexpr e))
let same_expr a b = try key a = key b with Refused _ -> false
let rec list_of = function App (a, b) -> list_of a @ list_of b | Nop -> [] | x -> [ x ]

type t = {
  row : string;
  row_lo : gexpr;
  row_hi : gexpr;
  col : string;
  col_lo : gexpr;
  col_hi : gexpr;
  binder : string;
  count : gexpr;
  source : csite;
  mask : gpred;
  dest : csite;
  body : ast list;
  a : pfactor;
  b : pfactor;
}

let of_ast = function
  | ForRange (row, row_lo, row_hi, ForRange (col, col_lo, col_hi, inner)) -> (
      match list_of inner with
      | [ ParityC (binder, count, source, mask, dest); Cond (s, body) ]
        when s.creg = dest.creg && same_expr s.cidx dest.cidx -> (
          let body = list_of body in
          match Fused_two_qubit.match_fused body with
          | Some (Fused_two_qubit.FusedCZ, a, b) when a.reg = Q && b.reg = Q ->
              Some { row; row_lo; row_hi; col; col_lo; col_hi; binder; count; source; mask; dest; body; a; b }
          | _ -> None)
      | _ -> None)
  | _ -> None

let to_ast g =
  ForRange
    ( g.row,
      g.row_lo,
      g.row_hi,
      ForRange
        ( g.col,
          g.col_lo,
          g.col_hi,
          seq_all [ ParityC (g.binder, g.count, g.source, g.mask, g.dest); Cond (g.dest, seq_all g.body) ] )
    )

let mask_value = function
  | PNonzero e -> IfLt (Lit 0, e, Lit 1, Lit 0)
  | PIsZero e -> IfLt (e, Lit 1, Lit 1, Lit 0)
  | PTestBit (e, k) -> Mod (Div (e, Pow (Lit 2, k)), Lit 2)

(* The grid with a further family of records in its guards.  [count], [source] and [mask] read the binder
   [binder]; both families must sit in one record register. *)
let widen g ~binder ~count ~(source : csite) ~mask =
  if g.source.creg <> source.creg then None
  else begin
    let here = Var g.binder in
    let second = [ (binder, Sub (here, g.count)) ] in
    let pick first next = IfLt (here, g.count, first, Stream_accesses.subst_g second next) in
    Some
      {
        g with
        count = Add (g.count, count);
        source = { g.source with cidx = pick g.source.cidx source.cidx };
        mask = PNonzero (pick (mask_value g.mask) (mask_value mask));
      }
  end
