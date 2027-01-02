(* The plan `export_hierarchy` keeps beside a certificate (CERT.plan), and what its figures share. *)

(** The units of a cached plan and the plan; the key it was stored under is not asked for. *)
let read path : Longest_path.snapshot * Layer_runtime.planned =
  In_channel.with_open_bin path (fun channel ->
      let (_ : string) = Marshal.from_channel channel in
      let (units : Longest_path.snapshot) = Marshal.from_channel channel in
      let (planned : Layer_runtime.planned) = Marshal.from_channel channel in
      (units, planned))

(** The units a leaf of the plan applies. *)
let units_of_leaf charges =
  List.filter_map (fun (tag, unit) -> if tag = Unit_keys.id_tag then Some (Z.to_int unit) else None) charges

let sum rows = List.fold_left (fun total (_, n) -> Z.add total n) Z.zero rows

(** The rows of a table of counts, the largest first. *)
let largest_first table =
  List.sort (fun (_, a) (_, b) -> Z.compare b a) (Hashtbl.fold (fun k n rows -> (k, n) :: rows) table [])

let print_first count print rows = List.iteri (fun i row -> if i < count then print row) rows
