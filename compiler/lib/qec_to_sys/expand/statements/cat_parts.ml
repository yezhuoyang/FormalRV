(* P2 expand, a cat-state measurement: its blocks, each with the cat that is declared for it, and the part of each
   product on each block.

   A factor with a symbolic logical qubit is dispatched as `factor_cases` dispatches a merge's: one alternative a
   case, each under its 0/1 presence, and the declaration must give a representative of every case. The certificate
   is run here on every case (A-C1 and A-C2 for the declaration, A-C3 for every two alternatives of two products
   that the presences do not exclude). *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

(** A measured block: a factor that names it, the cat that couples to it and its code. *)
type side = {
  block : string * idx;  (** family and index *)
  anchor : Qec_ast.lfactor;
  decl : Qec_ast.cat_decl;
  code : Code.block;
}

(** The part of a product on one block: the representatives it may be measured through, each with its
    presence. *)
type part = { side : side; cases : (idx * Qec_ast.cat_row) list }

let declarations () : Qec_ast.cat_decl list =
  List.filter_map (function Qec_ast.SCat d -> Some d | _ -> None) !Window_slots.file_surgery

let on ((fam, patch) : string * idx) (f : Qec_ast.lfactor) : bool =
  String.equal f.Qec_ast.lfam fam && lit_eq f.Qec_ast.patch patch

let check_blocks (e : env) ~(where : string) : (string * idx) list -> unit = function
  | [ _ ] -> ()
  | [ (fa, pa); (fb, pb) ] ->
      if String.equal fa fb && not (Distinct_blocks.shown e pa pb) then
        refuse "%s: its two blocks are not shown to be different" where
  | _ -> refuse "%s measures on one block or on two" where

let side (e : env) ~(where : string) (products : Qec_ast.ltarget list) (cat : string)
    ((fam, patch) as block : string * idx) : side =
  let anchor =
    match List.find_opt (on block) (List.concat products) with
    | Some f -> f
    | None -> refuse "%s: no product has a factor on %s[%s]" where fam (pp (fold patch))
  in
  let decl =
    match List.find_opt (fun (d : Qec_ast.cat_decl) -> d.Qec_ast.cname = cat) (declarations ()) with
    | Some d -> d
    | None -> refuse "%s names the cat `%s`, which the file does not declare" where cat
  in
  let code = factor_code e anchor in
  (try ignore (Qec_cat_measure_certificate.check_decl [ code ] decl)
   with Qec_cat_measure_certificate.Invalid m -> refuse "%s: %s" where m);
  { block; anchor; decl; code }

(** The blocks of the statement, in its order, each with the cat named for it. *)
let sides (e : env) ~(where : string) ~(cats : string list) ~(blocks : (string * idx) list)
    (products : Qec_ast.ltarget list) : side list =
  if products = [] then refuse "%s measures no product" where;
  check_blocks e ~where blocks;
  if List.length cats <> List.length blocks then
    refuse "%s names %d cats for %d blocks" where (List.length cats) (List.length blocks);
  List.iter
    (List.iter (fun (f : Qec_ast.lfactor) ->
         if f.Qec_ast.lsel <> None then refuse "%s: a factor under a record selector" where;
         if not (List.exists (fun b -> on b f) blocks) then
           refuse "%s: a factor outside the measured blocks" where))
    products;
  List.map2 (side e ~where products) cats blocks

(** The rounds of verification of a cat, which the declarations agree on. *)
let verification ~(where : string) (sides : side list) : int =
  match List.sort_uniq compare (List.map (fun s -> s.decl.Qec_ast.cverify) sides) with
  | [ v ] -> v
  | _ -> refuse "%s: its cats declare different numbers of verification rounds" where

(* The cases of a part: every assignment of literal logical qubits to its factors. *)
let cases (e : env) ~(where : string) (d : Qec_ast.cat_decl) (t : Qec_ast.ltarget) :
    (idx * Qec_ast.cat_row) list =
  let rec go : Qec_ast.lfactor list -> (idx * (Qppm_ast.pkind * int) list) list = function
    | [] -> [ (Lit 1, []) ]
    | f :: rest ->
        let tails = go rest in
        List.concat_map
          (fun (present, j) ->
            List.map (fun (p, ops) -> (fold (Mul (present, p)), (f.Qec_ast.lkind, j) :: ops)) tails)
          (factor_cases e f)
  in
  let all =
    List.filter
      (fun (p, ops) ->
        fold p <> Lit 0 && List.length (List.sort_uniq compare (List.map snd ops)) = List.length ops)
      (go t)
  in
  if List.length all > 4096 then
    refuse "%s: a product has %d cases of its logical qubits" where (List.length all);
  List.map
    (fun (present, ops) ->
      match Qec_cat_measure_certificate.row_of d ops with
      | Some r -> (present, r)
      | None ->
          refuse "%s: the cat `%s` gives no representative of `%s`" where d.Qec_ast.cname
            (Cat_measure_certificate.product_pretty ops))
    all

(** The parts of a product, in the blocks' order. *)
let of_product (e : env) ~(where : string) (sides : side list) (t : Qec_ast.ltarget) : part list =
  List.filter_map
    (fun side ->
      match List.filter (on side.block) t with
      | [] -> None
      | factors -> Some { side; cases = cases e ~where side.decl factors })
    sides

(* A-C3 on every two alternatives of two parts on one block *)
let check_pair ~(where : string) (a : part) (b : part) : unit =
  if a.side.block = b.side.block then
    List.iter
      (fun (pa, ra) ->
        List.iter
          (fun (pb, rb) ->
            if fold (Mul (pa, pb)) <> Lit 0 then
              try Qec_cat_measure_certificate.check_together ~where [ ra; rb ]
              with Qec_cat_measure_certificate.Invalid m -> refuse "%s" m)
          b.cases)
      a.cases

(** A-C3 on every two products. *)
let rec check_together ~(where : string) : part list list -> unit = function
  | [] -> ()
  | a :: rest ->
      List.iter (fun b -> List.iter (fun pa -> List.iter (check_pair ~where pa) b) a) rest;
      check_together ~where rest
