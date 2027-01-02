(* The bridge qubits that one slot of a window touches, numbered inside the slot: slots of one shape share a round unit. *)

type t = {
  sites : int array;  (** the window's bridge of each number *)
  on_new : int list list;  (** the numbers on each new check of the part *)
}

(* A thickened slot takes its bridges in increasing order, so that bridges that are one run of the window's are named by one
   base. *)
let increasing (system : Qec_ast.surgery_system) (slot : int) : int list =
  let on_row = function
    | Qec_ast.SrBridge (b, checks) when List.exists (fun (s, _) -> s = slot) checks -> [ b ]
    | Qec_ast.SrFlux (s, _, bridges) when s = slot -> bridges
    | _ -> []
  in
  List.sort_uniq compare (List.concat_map on_row system.srows)

(* Numbers in the order of first use, new check by new check (two checks on one bridge share its number) *)
let number (w : Window_parts.t) (slot : int) : t =
  let numbers = Hashtbl.create 64 and sites = ref [] in
  let number b =
    match Hashtbl.find_opt numbers b with
    | Some j -> j
    | None ->
        let j = Hashtbl.length numbers in
        Hashtbl.replace numbers b j;
        sites := b :: !sites;
        j
  in
  if Window_parts.thickened w.system then List.iter (fun b -> ignore (number b)) (increasing w.system slot);
  let on_check i _ =
    let bridges = Option.value ~default:[] (Hashtbl.find_opt w.bridges (slot, i)) in
    List.map number (List.sort_uniq compare bridges)
  in
  let on_new = List.mapi on_check (Window_parts.new_checks w.parts.(slot)) in
  { sites = Array.of_list (List.rev !sites); on_new }

(* The bridges as offsets from the first *)
let offsets (b : t) : int array = Array.map (fun site -> site - b.sites.(0)) b.sites
