(* The window that measures, for each j, the product of a factor on a data block and a factor on a port block. A
   port block may hold the factors of several products, on different labels.

   Each slot's part is the window of its own block for its factors alone (Lp_block_window); the two information
   vertices of a product are joined by bridge qubits, which the system holds (Port_bridges). Two port blocks with
   the same factors in the same order have one part. *)

open Qec_ast
module Block = Lp_block_window
module Products = Measured_products

type t = {
  parts : surgery_part list;  (** the data part, then one part per distinct list of port factors *)
  system : surgery_system;  (** slot 0 the data block, slot p + 1 the port block p *)
  bridges : int;
  extra : (int * Products.factor) list;
      (** declared rows that a slot's window measures beside the products, in the order of the system's
          products after the bridged ones *)
}

(* The factors of each port block, in the order of the products. *)
let factors_by_port ~(name : string) (products : Port_bridges.product array) : Products.factor list array =
  let ports = 1 + Array.fold_left (fun last (p : Port_bridges.product) -> max last p.port) (-1) products in
  let factors = Array.make ports [] in
  Array.iteri
    (fun j (p : Port_bridges.product) ->
      if p.port < 0 then Products.refuse "%s: product %d names port block %d" name j p.port;
      factors.(p.port) <- p.on_port :: factors.(p.port))
    products;
  let factors = Array.map List.rev factors in
  Array.iteri
    (fun port l -> if l = [] then Products.refuse "%s: port block %d has no product" name port)
    factors;
  factors

(* The declared rows that a slot's own window measures beside its factors (the pivot-only codewords of a seed
   whose pivot block is not invertible), as (slot, place among the part's gives rows, row): products of the
   system on that slot alone. A part's gives rows are its factors, then these. *)
let extra_rows ~(name : string) ~(slot : int) ~(after : int) (what : string) (block : Block.t) :
    (int * int * Products.factor) list =
  List.mapi
    (fun e -> function
      | [ row ] -> (slot, after + e, row)
      | _ -> Products.refuse "%s: %s also measures a product of declared rows (internal)" name what)
    block.extra

(* The slots: the data part, then runs of port blocks with one part. *)
let slot_rows (data : Block.t) (part_name : int -> string) ~(ports : int) : system_row list =
  let rec runs port =
    if port >= ports then []
    else
      let name = part_name port in
      let rec past next = if next < ports && part_name next = name then past (next + 1) else next in
      let next = past port in
      SrSlot (port + 1, next + 1, name) :: runs next
  in
  SrSlot (0, 1, data.part.pname) :: runs 0

(* [kc], [port_kc]: the number of canonical labels of the data and the port code. *)
let build ?kc ?port_kc ~(name : string) ~(layers : int) ~(copies : int) (data : Code.block)
    (port : Code.block) (products : (Products.factor * (int * Products.factor)) list) : t =
  if products = [] then Products.refuse "%s: no product" name;
  let window ?kc ~name code factors =
    let external_ = List.map snd factors in
    Block.build ?kc ~external_ ~name ~layers ~copies code (List.map (fun f -> [ f ]) factors)
  in
  let data_block = window ?kc ~name:(name ^ "D") data (List.map fst products) in
  let products =
    Array.of_list (List.map (fun (data, (port, on_port)) -> { Port_bridges.data; port; on_port }) products)
  in
  let factors = factors_by_port ~name products in
  let ports = Array.length factors in
  let port_windows =
    List.mapi
      (fun i factors -> (factors, window ?kc:port_kc ~name:(Printf.sprintf "%sP%d" name i) port factors))
      (List.sort_uniq compare (Array.to_list factors))
  in
  let port_block port = List.assoc factors.(port) port_windows in
  let bridges = { Port_bridges.products; data_block; port_block; layers; copies } in
  let bridged = Array.length products in
  let extras =
    extra_rows ~name ~slot:0 ~after:bridged "the data block's window" data_block
    @ List.concat
        (List.init ports (fun port ->
             let after = List.length factors.(port) in
             extra_rows ~name ~slot:(port + 1) ~after "a port block's window" (port_block port)))
  in
  (* product j is its data factor and its place among its port block's factors *)
  let product j (p : Port_bridges.product) =
    let place = Option.get (List.find_index (( = ) p.on_port) factors.(p.port)) in
    SrProduct (j, [ (0, j); (p.port + 1, place) ])
  in
  let srows =
    slot_rows data_block (fun port -> (port_block port).part.pname) ~ports
    @ List.mapi product (Array.to_list products)
    @ List.mapi (fun i (slot, given, _) -> SrProduct (bridged + i, [ (slot, given) ])) extras
    @ Port_bridges.rows bridges
    @ Port_bridges.flux_rows bridges ~ports
    @ Port_bridges.frame_rows bridges
  in
  let sbridges = Port_bridges.count bridges in
  {
    parts = data_block.part :: List.map (fun (_, (block : Block.t)) -> block.part) port_windows;
    system =
      { sname = name ^ "Sys"; smeasures = bridged + List.length extras; sbridges; srows; sfamily = None };
    bridges = sbridges;
    extra = List.map (fun (slot, _, row) -> (slot, row)) extras;
  }

(* A port block per product. *)
let build_star ?kc ?port_kc ~(name : string) ~(layers : int) ~(copies : int) (data : Code.block)
    (port : Code.block) (products : (Products.factor * Products.factor) list) : t =
  build ?kc ?port_kc ~name ~layers ~copies data port
    (List.mapi (fun j (on_data, on_port) -> (on_data, (j, on_port))) products)
