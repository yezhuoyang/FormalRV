(* Products under selectors (`Z[..]^c[..]`, one record bit on every factor of a product): the product is measured when its
   record is 1 and left out when it is 0.  Left out, the new checks at the information vertices of its factors are not
   measured (Qec_surgery_certificate A-T7): in the round units their gates run under the record.  Such a vertex is the one
   a bridge of the product joins, so a unit takes one record per bridge site.  Every product of the window is then under a
   selector, and the window is unthickened. *)

open Gexpr
open Sysc_ir
open Expand_env

(* The selectors of a window are all record bits, or all cells of one source register: a round unit's formal `gq<j>` is then
   a record's address (unit `.._m`) or a cell's index (unit `.._ms<register>`). *)
type t = {
  source : Qppm_ast.creg option;  (** None: record bits *)
  of_product : idx list;  (** the address or the index, product by product *)
}

type selector = Record of idx | Cell of Qppm_ast.creg * idx

let of_product (e : env) ~(wname : string) (product : Qec_ast.ltarget) : selector option =
  let selector (f : Qec_ast.lfactor) = f.lsel in
  let first = Option.bind (List.nth_opt product 0) selector in
  if List.exists (fun f -> selector f <> first) product then
    refuse "%s: window `%s`: a product with factors under different selectors" e.unit_name wname;
  match first with
  | None -> None
  | Some (Qec_ast.SelBits (Qec_ast.CRec, b, _)) when lit_eq (width_of b) (Lit 1) ->
      Some (Record (fold (Add (qframe e Rec, b.lo))))
  | Some (Qec_ast.SelSrc (register, i)) -> Some (Cell (register, fold i))
  | Some _ ->
      refuse "%s: window `%s`: a product's selector is not one record bit or one cell of the source register"
        e.unit_name wname

(* None: no product is under a selector *)
let read (e : env) ~(wname : string) (products : Qec_ast.ltarget list) : t option =
  let selectors = List.map (of_product e ~wname) products in
  let given = List.filter_map Fun.id selectors in
  if given = [] then None
  else begin
    if List.mem None selectors then
      refuse "%s: window `%s`: products under selectors beside products under none" e.unit_name wname;
    let source = List.find_map (function Cell (register, _) -> Some register | Record _ -> None) given in
    let other = function Record _ -> source <> None | Cell (register, _) -> Some register <> source in
    if List.exists other given then
      refuse "%s: window `%s`: products under record bits beside products under source cells" e.unit_name
        wname;
    Some { source; of_product = List.map (function Record a | Cell (_, a) -> a) given }
  end

(* In the name of the round unit *)
let mark : t option -> string = function
  | None -> ""
  | Some { source = None; _ } -> "_m"
  | Some { source = Some register; _ } -> "_ms" ^ Qppm_ast.creg_pretty register

(* The qubit of the code where the declared X and Z rows of a label meet *)
let information_qubit (e : env) ~(wname : string) (code : Code.block) (label : int) : int =
  let on_x = Code.support (List.nth code.log_x label) in
  match List.filter (fun q -> List.mem q on_x) (Code.support (List.nth code.log_z label)) with
  | [ q ] -> q
  | _ ->
      refuse "%s: window `%s`: the declared X and Z rows of label %d of `%s` do not meet on one qubit"
        e.unit_name wname label code.name

(* The selector of each bridge site of the slot on block [block]: that of the product with a factor on the block whose
   information qubit is the data site of the new check that holds the bridge. *)
let on_bridges (e : env) ~(wname : string) (products : Qec_ast.ltarget list) (selectors : t)
    (block : Qec_ast.lfactor) (code : Code.block) (part : Qec_ast.surgery_part) (bridges : Slot_bridges.t) :
    idx array =
  let of_site = Hashtbl.create 64 in
  let note selector (f : Qec_ast.lfactor) =
    if f.lfam = block.lfam && lit_eq f.patch block.patch then
      match fold f.logical with
      | Lit label -> Hashtbl.replace of_site (information_qubit e ~wname code label) selector
      | _ -> refuse "%s: window `%s`: a symbolic label under a selector" e.unit_name wname
  in
  List.iter2 (fun product selector -> List.iter (note selector) product) products selectors.of_product;
  let selected = Array.make (Array.length bridges.sites) None in
  let check (_, site, _) numbers =
    let select j =
      match Option.bind site (fun (_, q) -> Hashtbl.find_opt of_site q) with
      | Some selector -> selected.(j) <- Some selector
      | None ->
          refuse "%s: window `%s`: a bridge site on a new check that is no information vertex of a product"
            e.unit_name wname
    in
    List.iter select numbers
  in
  List.iter2 check (Window_parts.new_checks part) bridges.on_new;
  Array.map
    (function
      | Some selector -> selector
      | None -> refuse "%s: window `%s`: a bridge site of no new check" e.unit_name wname)
    selected
