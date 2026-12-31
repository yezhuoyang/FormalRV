(* `split-parities`: a parity that reads more records than the machine's classical link carries during one
   operation is taken in steps that it does carry.

       c[b] <- ⊕ v < n . (bands(v) ∧ mask(v))

   becomes `n` operations that write one record for each term, `s[j]`, and `n - 1` that take two of them,
   `s[n + j] <- s[2j] ⊕ s[2j + 1]`: every record of `s` but the last is read once and after it was written, so
   the last, `s[2n - 2]`, is the parity.  `n >= 1`, which `Record_parities` provides. *)
open Gexpr
open Sysc_ir

let count = ref 0

(** The records that one operation reads beside the one that it writes. *)
let reads (m : Sysc_machine.t) : int = Sysc_machine.(m.classical_bw * m.frame_ns / 1000) - 1

let width = function BQ (_, _, len) | BI (_, _, len) | BA (_, _, len) -> fold len | BS _ -> Lit 1

let steps (v, n, mask, bands, written) ~term : prog =
  incr count;
  let group = Printf.sprintf "paritySteps%d" !count and j = Printf.sprintf "rv_step_of_parity%d" !count in
  let at i = BI (group, fold i, Lit 1) and twice e = Mul (Lit 2, e) and before_last = fold (Sub (n, Lit 1)) in
  let put e = fold (subst_idx [ (v, Var j) ] e) in
  let band = function
    | BQ (k, lo, len) -> BQ (k, put lo, put len)
    | BI (g, lo, len) -> BI (g, put lo, put len)
    | BA (k, lo, len) -> BA (k, put lo, put len)
    | BS (r, i) -> BS (r, put i)
  in
  let one_term mask bands written bits = Op (Parity (v, Lit 1, mask, bands, written, bits)) in
  seq_all
    [
      IDef (group, fold (Sub (twice n, Lit 1)), Rec);
      For (j, Lit 0, n, one_term (put mask) (List.map band bands) (at (Var j)) (Lit term));
      For
        ( j,
          Lit 0,
          before_last,
          Op (Parity (v, Lit 2, Lit 1, [ at (Add (twice (Var j), Var v)) ], at (Add (n, Var j)), Lit 2)) );
      one_term (Lit 1) [ at (twice before_last) ] written (Lit 1);
    ]

let rec apply ~reads (p : prog) : prog =
  let go = apply ~reads in
  match p with
  | Op (Parity (v, n, mask, bands, written, bits)) -> (
      let fits = match fold bits with Lit bits -> bits <= reads | _ -> false in
      let term =
        List.fold_left
          (fun sum b -> match (sum, width b) with Some sum, Lit w -> Some (sum + w) | _ -> None)
          (Some 0) bands
      in
      match term with
      | Some term when (not fits) && term <= reads && reads >= 2 -> steps (v, n, mask, bands, written) ~term
      | _ -> p)
  | Seq _ -> seq_all (List.map go (items p))
  | For (v, lo, hi, b) -> For (v, lo, hi, go b)
  | Guard (bands, b) -> Guard (bands, go b)
  | GuardNot (bands, b) -> GuardNot (bands, go b)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (k, b) -> (k, go b)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p
