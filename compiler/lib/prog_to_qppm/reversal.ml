(* reversal.ml — P2c: `uncompute g` becomes a call of `!rev!g`, whose body is the inverse of the body of `g`.

   The inverse is exact up to a global phase.  That is enough because no control is left around it: P2b has already
   turned the body of every control into controlled gates (`Gadget_copy`), and it cites a controlled gadget that is
   uncomputed as the inverse of the controlled gadget. *)

open Gexpr
open Prog
open Circ_subst

(** `Rz(q, k)` is the phase `-π/2^k` on `|1⟩`; between two `X` it is `-π/2^k` on `|0⟩`, which is `+π/2^k` on
    `|1⟩` up to a global phase. `Rz(q, 0)` is `Z`. *)
let reverse_rz q = function Lit 0 -> CRz (q, Lit 0) | k -> CSeq (CX_ q, CSeq (CRz (q, k), CX_ q))

(** `ctrl a: Rz(b, k)` between two `X(b)` is the phase `-π/2^k` on `a = 1, b = 0`. With the phase `+π/2^k` on
    `a = 1` it is the phase `+π/2^k` on `a = b = 1`. *)
let reverse_controlled_rz a b = function
  | Lit 0 -> CCtrl (a, CRz (b, Lit 0))
  | k -> CSeq (CX_ b, CSeq (CCtrl (a, CRz (b, k)), CSeq (CX_ b, reverse_rz a k)))

let rec reverse_circ = function
  | CSeq (a, b) -> CSeq (reverse_circ b, reverse_circ a)
  | CRz (q, k) -> reverse_rz q k
  | CCtrl (a, CRz (b, k)) -> reverse_controlled_rz a b k
  | CCall (name, args, m) -> CCall ((if is_reversed name then callee_of name else rev_prefix ^ name), args, m)
  | CCif (k, b) -> CCif (k, reverse_circ b)
  | CCifPar (v, n, k, p, b) -> CCifPar (v, n, k, p, reverse_circ b)
  | CCtrl (q, b) -> CCtrl (q, reverse_circ b)
  | CEmbed (o, b) -> CEmbed (o, reverse_circ b)
  | CIte (p, a, b) -> CIte (p, reverse_circ a, reverse_circ b)
  | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
      (* `lo` and `hi` move into the loop, where they must not read its own binder *)
      let w = if mentions_e v lo || mentions_e v hi then fresh v [ lo; hi ] b else v in
      let mirrored = Sub (Sub (Add (lo, hi), Lit 1), Var w) in
      CForRange (w, lo, hi, subst_circ [ (v, mirrored) ] (reverse_circ b))
  | CForRangeDown (v, hi, b) -> CForRange (v, Lit 0, hi, reverse_circ b)
  | (CSkip | CX_ _ | CCXg _ | CCCX _ | CH _ | CMeasure _) as c -> c

let rec measures = function
  | CMeasure _ -> true
  | CCif (_, b)
  | CCifPar (_, _, _, _, b)
  | CCtrl (_, b)
  | CEmbed (_, b)
  | CForRange (_, _, _, b)
  | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      measures b
  | CSeq (a, b) | CIte (_, a, b) -> measures a || measures b
  | CSkip | CX_ _ | CCXg _ | CCCX _ | CH _ | CRz _ | CCall _ -> false

(** The gadgets that calls lead to from [names], each once, in the order in which they are met. *)
let reached (gadgets : gadget_decl list) (names : string list) : gadget_decl list =
  let rec go seen = function
    | [] -> List.rev seen
    | name :: rest when List.exists (fun (g : gadget_decl) -> g.dname = name) seen -> go seen rest
    | name :: rest -> (
        match List.find_opt (fun (g : gadget_decl) -> g.dname = name) gadgets with
        | None -> err "`%s` is called, and no gadget has this name" name
        | Some g ->
            let called = List.map (fun (n, _) -> callee_of n) (Prog_check.call_arg_sites g.dbody) in
            go (g :: seen) (called @ rest))
  in
  go [] names

(** The file with a gadget `!rev!g` for every gadget `g` that is uncomputed, directly or inside another
    inverse. *)
let materialize (f : prog_file) : prog_file =
  if List.exists (fun (g : gadget_decl) -> is_reversed g.dname) f.fgadgets then
    err "a gadget name must not begin with `%s`" rev_prefix;
  let uncomputed bodies =
    List.concat_map Prog_check.call_arg_sites bodies
    |> List.map fst |> List.filter is_reversed |> List.map callee_of
  in
  let inverse (g : gadget_decl) = { g with dname = rev_prefix ^ g.dname; dbody = reverse_circ g.dbody } in
  let rec close names =
    let inverses =
      List.map inverse (List.filter (fun (g : gadget_decl) -> List.mem g.dname names) f.fgadgets)
    in
    let missing =
      uncomputed (List.map (fun (g : gadget_decl) -> g.dbody) inverses)
      |> List.filter (fun n -> not (List.mem n names))
    in
    if missing = [] then inverses else close (missing @ names)
  in
  let roots =
    uncomputed
      (List.map (fun p -> p.pbody) f.fprograms @ List.map (fun (g : gadget_decl) -> g.dbody) f.fgadgets)
  in
  List.iter
    (fun name ->
      match List.find_opt (fun (g : gadget_decl) -> measures g.dbody) (reached f.fgadgets [ name ]) with
      | None -> ()
      | Some g when g.dname = name -> err "in `%s`: it measures, so it has no inverse to `uncompute`" name
      | Some g ->
          err "in `%s`: it calls `%s`, which measures, so it has no inverse to `uncompute`" name g.dname)
    roots;
  { f with fgadgets = f.fgadgets @ close roots }
