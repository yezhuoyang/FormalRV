(* A gate is recognised where the program spells it as measurements of Pauli products and frames (`Fused_two_qubit`,
   `Fused_ccz`, `Fused_toffoli`, `Measurement_lowering.match_reset_read`, `Transversal_rules`; on operands,
   `Lower_fuse`). This is when two of its factors, ports or records are the same. *)

open Gexpr
open Qppm_ast

let key (e : Gexpr.expr) : idx = norm (fold (of_gexpr e))

(** The same letter on the same qubit, both on every shot: a factor that a record selects (`Z data[0]^c[1]`)
    is a part of no gate. *)
let same (f : pfactor) (g : pfactor) : bool =
  f.sel = None && g.sel = None && f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit

let same_product (a : pfactor list) (b : pfactor list) : bool =
  List.compare_lengths a b = 0 && List.for_all2 same a b

(** [f] is the letter [kind] on the port [slot]. *)
let port (kind : pkind) (slot : Gexpr.expr) (f : pfactor) : bool =
  same f { reg = Anc; kind; qubit = slot; sel = None }

let same_record (r : csite) (r' : csite) : bool = r.creg = r'.creg && key r.cidx = key r'.cidx

(* A sum of products of atoms: each product is the sorted list of its atoms. *)
let add_terms (a : (string list * int) list) (b : (string list * int) list) : (string list * int) list =
  List.fold_left
    (fun acc (m, c) ->
      let c0 = try List.assoc m acc with Not_found -> 0 in
      (m, c0 + c) :: List.remove_assoc m acc)
    a b
  |> List.filter (fun (_, c) -> c <> 0)

let rec terms_of : Gexpr.expr -> (string list * int) list = function
  | Lit 0 -> []
  | Lit n -> [ ([], n) ]
  | Var v -> [ ([ v ], 1) ]
  | Add (a, b) -> add_terms (terms_of a) (terms_of b)
  | Mul (a, b) ->
      let b = terms_of b in
      let times (ma, ca) = List.map (fun (mb, cb) -> (List.sort compare (ma @ mb), ca * cb)) b in
      List.fold_left (fun sum term -> add_terms sum (times term)) [] (terms_of a)
  | other -> [ ([ "#" ^ Gexpr.pp (norm (fold other)) ], 1) ]

(** The difference of two indices, when it is one number. *)
let const_diff (a : Gexpr.expr) (b : Gexpr.expr) : int option =
  match add_terms (terms_of a) (List.map (fun (m, c) -> (m, -c)) (terms_of b)) with
  | [] -> Some 0
  | [ ([], c) ] -> Some c
  | _ -> None

(** Records that are different cells: of two registers, or with indices whose difference folds to a positive
    number. [linear]: or whose difference as polynomials is a number other than 0. *)
let separated ~(linear : bool) (x : csite) (y : csite) : bool =
  let positive e = match fold e with Lit n -> n > 0 | _ -> false in
  let kx = key x.cidx and ky = key y.cidx in
  x.creg <> y.creg
  || (linear && match const_diff kx ky with Some c -> c <> 0 | None -> false)
  || positive (Sub (kx, ky))
  || positive (Sub (ky, kx))

let rec distinct ~(linear : bool) : csite list -> bool = function
  | [] -> true
  | r :: rest -> List.for_all (separated ~linear r) rest && distinct ~linear rest
