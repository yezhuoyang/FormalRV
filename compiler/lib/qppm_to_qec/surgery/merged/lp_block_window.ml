(* The window that measures products of logical operators on one block of a lifted-product code: its surgery part,
   and the system of that part alone. *)

open Qec_ast

type t = {
  part : surgery_part;
  system : surgery_system;
  vertices : int;  (** of the skeleton *)
  core : int;  (** core hyperedges *)
  aug : int;  (** edges between the labels of a product, copies counted *)
  layers : int;
  copies : int;
  extra : Measured_products.factor list list;
      (** declared rows that the window measures beside the products *)
  info_vertex : (int * int) list;  (** a measured label and its information vertex *)
  ext_faces : (int list * (int * int) list) list;
      (** with external labels: the faces that hold an external information vertex, as part ancilla and the
          (label, layer) vertical qubits that a system supplies as bridges *)
}

(* [kc]: the number of canonical labels. *)
let build ?kc ?(external_ : int list = []) ~(name : string) ~(layers : int) ~(copies : int)
    (code : Code.block) (products : Measured_products.factor list list) : t =
  if layers < 1 then Measured_products.refuse "%s: %d layers" name layers;
  if copies < 1 then Measured_products.refuse "%s: %d copies" name copies;
  let measured = Measured_products.create ?canonical:kc ~window:name code products in
  let skeleton = Code_skeleton.of_products measured in
  let ancilla = Thickened_ancilla.thicken ~layers ~copies ~external_ skeleton in
  let faces, ext_faces = List.partition (fun (_, outer) -> outer = []) (Thickened_ancilla.faces ancilla) in
  let incidence = Block_frame_rows.incidence ancilla in
  let frames = Block_frame_rows.rows ancilla incidence in
  let qubits = ancilla.qubits in
  let part =
    {
      pname = name;
      pcode = code.Code.name;
      psites = Thickened_ancilla.vertices ancilla;
      pancilla = qubits;
      pcokernel = qubits - Lp_canonical.rank_of qubits incidence;
      prows =
        (PrInit (0, qubits) :: Thickened_ancilla.new_checks ancilla)
        @ Thickened_ancilla.deformed_checks ancilla
        @ List.map (fun (face, _) -> PrFlux face) faces
        @ Thickened_ancilla.cycles ancilla
        @ Thickened_ancilla.given_operators ancilla
        @ frames
        @ [ PrRead (0, qubits) ];
      pfamily = None;
    }
  in
  let measures = List.length skeleton.operators in
  let system =
    {
      sname = name ^ "Sys";
      smeasures = measures;
      sbridges = 0;
      srows = SrSlot (0, 1, name) :: List.init measures (fun j -> SrProduct (j, [ (0, j) ]));
      sfamily = None;
    }
  in
  {
    part;
    system;
    vertices = Thickened_ancilla.vertices ancilla;
    core = Thickened_ancilla.core_edges ancilla;
    aug = Thickened_ancilla.pair_edges ancilla;
    layers;
    copies;
    extra = skeleton.extra;
    info_vertex =
      Hashtbl.fold (fun label q found -> (label, skeleton.vertex.(q)) :: found) measured.information [];
    ext_faces;
  }
