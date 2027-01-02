(* The qubits that a cover faces, and whether two covers face one qubit. *)

open Gexpr
module S = Sys_ast

(* the qubits base + o of one register, the offsets in order *)
type chunk = { anc : bool; base : idx; offs : int array }
type t = Qubits of chunk list | Any of string (* why no narrower set is known *)

let qubit_text (anc : bool) (e : idx) : string =
  S.site_pretty (S.site_at (if anc then S.RAnc else S.RData) (fold e))

type meet = Apart | Shared of string | Unknown of string

let meet_chunks (a : chunk) (b : chunk) : meet =
  if a.anc <> b.anc || Array.length a.offs = 0 || Array.length b.offs = 0 then Apart
  else
    let sa, ca = Linear_terms.split a.base and sb, cb = Linear_terms.split b.base in
    let na = Array.length a.offs and nb = Array.length b.offs in
    if sa = sb then begin
      (* the two sets of constants, both in order *)
      let rec go i j =
        if i >= na || j >= nb then Apart
        else
          let x = ca + a.offs.(i) and y = cb + b.offs.(j) in
          if x = y then Shared (qubit_text a.anc (Add (a.base, Lit a.offs.(i))))
          else if x < y then go (i + 1) j
          else go i (j + 1)
      in
      go 0 0
    end
    else begin
      let alo = ca + a.offs.(0)
      and ahi = ca + a.offs.(na - 1) + 1
      and blo = cb + b.offs.(0)
      and bhi = cb + b.offs.(nb - 1) + 1 in
      if Address_separation.geq_by sa ahi sb blo || Address_separation.geq_by sb bhi sa alo then Apart
      else
        Unknown
          (Printf.sprintf "%s and %s are not told apart"
             (qubit_text a.anc (Add (a.base, Lit a.offs.(0))))
             (qubit_text b.anc (Add (b.base, Lit b.offs.(0)))))
    end

let meet (a : t) (b : t) : meet =
  match (a, b) with
  | Any why, _ | _, Any why -> Unknown why
  | Qubits xs, Qubits ys -> (
      let unknown = ref None in
      let shared =
        List.find_map
          (fun x ->
            List.find_map
              (fun y ->
                match meet_chunks x y with
                | Shared q -> Some q
                | Unknown why ->
                    if !unknown = None then unknown := Some why;
                    None
                | Apart -> None)
              ys)
          xs
      in
      match (shared, !unknown) with
      | Some q, _ -> Shared q
      | None, Some why -> Unknown why
      | None, None -> Apart)

let facing = function
  | Shared q -> "both face " ^ q
  | Unknown why -> "they are not shown to face different qubits (" ^ why ^ ")"
  | Apart -> ""

(* addresses of one register as chunks, one for each symbolic part *)
let chunks_of (addresses : (bool * idx) list) : chunk list =
  let table : (bool * string, (int * idx) list) Hashtbl.t = Hashtbl.create 16 in
  let order = ref [] in
  List.iter
    (fun (anc, e) ->
      let e = fold e in
      let s, c = Linear_terms.split e in
      match Hashtbl.find_opt table (anc, s) with
      | Some l -> Hashtbl.replace table (anc, s) ((c, e) :: l)
      | None ->
          order := (anc, s) :: !order;
          Hashtbl.replace table (anc, s) [ (c, e) ])
    addresses;
  List.rev_map
    (fun ((anc, _) as k) ->
      (* the chunk starts at the address of the least constant *)
      let l = List.sort (fun (c, _) (d, _) -> compare c d) (Hashtbl.find table k) in
      let least, base = List.hd l in
      { anc; base; offs = Array.of_list (List.sort_uniq compare (List.map (fun (c, _) -> c - least) l)) })
    !order

let reads (v : string) (e : idx) : bool = List.mem v (Sysc_ir.expr_vars e)

(* a support over every value of [v] in [lo, hi): each value when the range is a number of at most
   [limit] values, else any qubit *)
let over_trips ?(limit = 256) (v : string) (lo : idx) (hi : idx) (s : t) : t =
  match s with
  | Any _ -> s
  | Qubits cs when not (List.exists (fun c -> reads v c.base) cs) -> s
  | Qubits cs -> (
      match (fold lo, fold hi) with
      | Lit l, Lit h when h - l <= limit ->
          Qubits
            (List.concat_map
               (fun c ->
                 if not (reads v c.base) then [ c ]
                 else
                   List.init
                     (max 0 (h - l))
                     (fun k -> { c with base = fold (subst_idx [ (v, Lit (l + k)) ] c.base) }))
               cs)
      | _ ->
          Any
            (Printf.sprintf "their qubits read the index of the loop over %s, whose range is not a number" v))

let subst (env : (string * idx) list) : t -> t = function
  | Any _ as s -> s
  | Qubits cs -> Qubits (List.map (fun c -> { c with base = fold (subst_idx env c.base) }) cs)
