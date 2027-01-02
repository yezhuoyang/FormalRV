(* What a part measures: its `gives` rows are right (A-S3), its declared sizes are (A-S5), and it measures its
   products and nothing else (A-S4). *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal
open Part_rows

type given = {
  index : int;
  checks : int list; (* the new checks whose outcomes give it *)
  string : ps; (* the declared logical string *)
  labels : Bytes.t; (* the declared rows that the string anticommutes with *)
}

(* The named checks multiply to the declared string, sign included. *)
let given (rows : t) : part_row -> given option = function
  | PrGives (index, negative, ops, checks, base) ->
      let refuse fmt = Printf.ksprintf (refuse_part rows.part "gives[%d]%s" index) fmt in
      let product = mk rows.width in
      let news = Array.length rows.news and stabs = Array.length rows.base in
      List.iter
        (fun i ->
          if i < 0 || i >= news then refuse " names new[%d] of %d" i news;
          mul_into product rows.new_strings.(i))
        checks;
      List.iter
        (fun i ->
          if i < 0 || i >= stabs then refuse " names base %d of %d" i stabs;
          if not (kept rows i) then refuse " names deformed base check %d (a kept check is required)" i;
          mul_into product rows.base.(i))
        base;
      if not (zero_on product rows.code.n rows.width) then refuse " has ancilla support";
      let string = product_of_rows rows.width rows.code ops in
      if negative then string.e <- (string.e + 2) land 3;
      if not (Bytes.equal product.x string.x && Bytes.equal product.z string.z) then
        refuse ": the product of the named checks is not the declared logical string";
      if product.e <> string.e then
        refuse ": right string, wrong sign (phase i^%d, declared i^%d)" product.e string.e;
      Some { index; checks; string; labels = Declared_rows.class_of rows.code ops }
  | _ -> None

let gives (rows : t) : given list =
  let gives = List.filter_map (given rows) rows.part.prows in
  let rec distinct = function
    | [] -> ()
    | g :: rest ->
        if List.exists (fun g' -> g.index = g'.index) rest then
          refuse_part rows.part "gives[%d] twice" g.index;
        distinct rest
  in
  distinct gives;
  gives

let check_sizes (rows : t) =
  let part = rows.part in
  let sites =
    Array.to_list rows.news
    |> List.filter_map (fun { site; _ } -> Option.map snd site)
    |> List.sort_uniq compare |> List.length
  in
  if sites <> part.psites then refuse_part part "sites=%d, recomputed %d" part.psites sites;
  let cokernel = part.pancilla - rank (Array.to_list rows.incidence) part.pancilla in
  if cokernel <> part.pcokernel then refuse_part part "cokernel=%d, recomputed %d" part.pcokernel cokernel

(* The kernel of the ancilla incidence, over the new checks: the products of new checks that are on data alone,
   each with its class over the declared rows. [declared_flips]: the new checks that each declared row flips. *)
let kernel (rows : t) (declared_flips : Bytes.t array) : (Bytes.t * Bytes.t) list =
  let news = Array.length rows.news and labels = Array.length declared_flips in
  let on_ancilla k =
    bits_of news (List.filter (fun i -> List.mem k rows.news.(i).anc) (List.init news Fun.id))
  in
  let of_new = columns news declared_flips in
  List.map
    (fun u ->
      let sum = bv labels in
      List.iter (fun i -> xor_into sum of_new.(i)) (ones news u);
      (u, sum))
    (null_space news (List.init rows.part.pancilla on_ancilla))

(* A-S4: the data-only part of the merged group, with the base checks, spans exactly the base checks and the
   products. By the row shapes (a new check is one data letter times X on ancilla, a deformed check is a base
   check times one Z on ancilla) the data-only part is the kept checks times { L(u) : u in the kernel of the
   ancilla incidence }, and after A-S2 every L(u) commutes with every base check. So the statement holds on
   logical classes: the classes of the L(u) (anticommutation with the 2k declared rows) span exactly the
   products' classes. Same verdict as the rank over 2 (n + a) columns, at the size of the incidence. *)
let check_exact (rows : t) (gives : given list) (kernel : (Bytes.t * Bytes.t) list) =
  let labels = 2 * rows.code.k in
  let measured = List.map snd kernel and declared = List.map (fun g -> g.labels) gives in
  let r1 = rank measured labels and r2 = rank declared labels in
  let r12 = rank (measured @ declared) labels in
  if r1 <> r12 || r2 <> r12 then
    refuse_part rows.part
      "not exact: the merged code measures %s than the declared products (ranks %d, %d, %d)"
      (if r1 > r2 then "more" else "less")
      r1 r2 r12
