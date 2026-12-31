(* Small analyses of `.qec` bodies shared by optimization passes. *)

open Gexpr
open Qec_ast

let formal_name = function FIdx v -> v | FFam (_, _, v) -> v
let depends v e = fold (subst_idx [ (v, Lit 0) ] e) <> fold e

(* The formals among [formals] that a body uses in a patch address (the blocks
   it operates on), directly or by passing them to a callee's block formal.
   [lookup] gives a callee's formals and body; calls it cannot resolve, and
   recursive calls still being analysed, contribute nothing. *)
let block_formals ?(lookup : string -> (formal list * prog) option = fun _ -> None) (formals : string list)
    (body : prog) : string list =
  let memo : (string, string list) Hashtbl.t = Hashtbl.create 8 in
  let rec blocks_of (formals : string list) (body : prog) : string list =
    let used = Hashtbl.create 8 in
    let mark e = List.iter (fun v -> if depends v e then Hashtbl.replace used v ()) formals in
    let see (f : lfactor) = mark f.patch in
    let rec go = function
      | Skip -> ()
      | Call (nm, args) -> (
          match callee nm with
          | Some (cformals, cblocks) when List.length cformals = List.length args ->
              List.iter2 (fun f a -> if List.mem (formal_name f) cblocks then mark a) cformals args
          | _ -> ())
      | Seq (x, y) ->
          go x;
          go y
      | ForRange (_, _, _, b) | Guard (_, b) -> go b
      | Stmt s -> (
          match s with
          | MergeOp (t, Some { mfan = Some fn; _ }) -> List.iter see (t @ [ fn.ffactor ])
          | MergeOp (t, _) | Frame t | CondFrame (_, t) -> List.iter see t
          | MergeBatch (ts, _) -> List.iter (List.iter see) ts
          | Extract (_, Some si) -> Option.iter (List.iter see) si.eparents
          | Split (Some s) -> List.iter see s.yields
          | MeasLogical (f, _) | PrepState (_, PLogical f) -> see f
          | Transversal x -> List.iter see x.tblocks
          | TransversalFan x -> see x.ucover
          | _ -> ())
    in
    go body;
    List.filter (Hashtbl.mem used) formals
  and callee nm =
    match Hashtbl.find_opt memo nm with
    | Some bs -> Option.map (fun (fs, _) -> (fs, bs)) (lookup nm)
    | None -> (
        match lookup nm with
        | None -> None
        | Some (fs, b) ->
            Hashtbl.replace memo nm [];
            let bs = blocks_of (List.map formal_name fs) b in
            Hashtbl.replace memo nm bs;
            Some (fs, bs))
  in
  blocks_of formals body

(* The literal coefficient of [v] in [e] when [e] is exactly [e(v:=0) + c·v]
   (c may be negative), or None. *)
let coefficient v e =
  let e0 = fold (subst_idx [ (v, Lit 0) ] e) and e1 = fold (subst_idx [ (v, Lit 1) ] e) in
  let c =
    match (fold (Sub (e1, e0)), fold (Sub (e0, e1))) with
    | Lit a, Lit 0 -> Some a
    | Lit 0, Lit a -> Some (-a)
    | _ -> None
  in
  match c with
  | None -> None
  | Some c ->
      let same a b = fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0 in
      let exact =
        if c >= 0 then same (fold e) (fold (Add (e0, Mul (Lit c, Var v))))
        else same (fold (Add (e, Mul (Lit (-c), Var v)))) e0
      in
      if exact then Some c else None
