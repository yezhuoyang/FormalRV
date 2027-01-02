(* The data register a `.qec` declares, as the round-block check (L2b) reads it: the program's data families in their
   declaration order, contiguous from 0 (the layout of `Qec_families.admit`). *)

open Gexpr
open Listing_walk
module S = Sys_ast

type family = { ty : string; size : int; base : idx; count : idx } (* its code, the code's size, its place *)

let families (q : Qec_ast.qec_file) : family list =
  let place (base, placed) = function
    | Qec_ast.FFam (ty, count, name) when name <> "LogicalAncilla" -> (
        match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.Qec_ast.codes with
        | Some { Code.n = size; _ } ->
            (fold (Add (base, Mul (count, Lit size))), { ty; size; base; count } :: placed)
        | None -> refusal "the program family `%s` has the undeclared code `%s`" name ty)
    | _ -> (base, placed)
  in
  List.rev (snd (List.fold_left place (Lit 0, []) q.Qec_ast.prog_formals))

(* its width: the sum over the families of the count times the size of the code *)
let width (q : Qec_ast.qec_file) : idx =
  List.fold_left (fun w { size; count; _ } -> fold (Add (w, Mul (count, Lit size)))) (Lit 0) (families q)

(* The listing's program header prints exactly that width (equal at every valuation). *)
let header_prints_width (q : Qec_ast.qec_file) (f : S.sys_file) : bool =
  let w = fold f.S.ftotals.S.t_data and total = width q in
  (match Exact_forms.lit_diff w total with Some d -> d = 0 | None -> false) || Sysc_prove.equal w total

(* `div-blocks`: a block argument (x / m) * n, in a family of [count] blocks of size n at base 0, is
   one of its blocks when x < count * m: x / m < count, so its window [(x / m) * n, (x / m + 1) * n)
   is block-aligned and inside the family.  The prover cannot reach this through the quotient.
   A logical index read through the logicals per block (a yoked stream-in: the logical at `base + k`
   of a block of 194, Gidney2025 F30). *)
let div_blocks = ref false

let divided_block ~(geq : idx -> idx -> bool) ~(n : int) (b : idx) (base : idx) (count : idx) : bool =
  !div_blocks
  && fold base = Lit 0
  &&
  match fold b with
  | (Mul (Div (x, Lit m), Lit k) | Mul (Lit k, Div (x, Lit m))) when k = n && m > 0 ->
      geq (Mul (count, Lit m)) (Add (x, Lit 1))
  | _ -> false

let reset () = div_blocks := false
