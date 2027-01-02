(* Thickened hypergraph surgery for a code with a canonical logical basis: parallel measurement of logically
   disjoint Pauli products on one block (Zheng, Zheng, Jiang and Xu, arXiv:2607.28605v2: Definition
   main-LP-intracolumn-hyerpgraph-surgery, Definition bridging-hypergraph-surgery, Definition
   length-m-thickening, Theorem formal-surgery-distance-preserving).

   A window (Lp_block_window) reads everything from the declared code. A product is a list of X or Z logicals on distinct labels, no
   label in two products. The skeleton hypergraph has
   - a vertex per data qubit in the support of a measured logical row, with that row's letter;
   - a core hyperedge per check that anticommutes with a vertex's letter (the classical code of the column or row,
     punctured to the measured supports);
   - for a product of several labels, augmentation edges of weight 2 between the information vertices (the one
     qubit where a label's X and Z rows meet) of consecutive labels, each in [copies] parallel copies.
   The skeleton is thickened to [layers] layers: a vertex and an edge per layer, a vertical qubit between a
   vertex's consecutive copies, a face per edge and pair of consecutive layers, and a cycle per pair of
   neighbouring parallel copies in each layer. Layer 0 carries the data sites and deforms the code's checks.
   The result is a `part` in the form of Surgery_generator (new checks carry X on ancilla, deformed checks and
   flux rows Z), with its one-slot system; Qec_surgery_certificate checks every row of it.

   [certify] is the list of fault-distance obligations, each computed from the declared part and code: the
   structure (a length-m thickening of its layer-0 skeleton, an elementary connectivity), the absence of
   logical operators on the ancilla (a rank), and the hypotheses of the paper's distance-preservation theorem
   (soundness (t, 1/gamma_A) of the skeleton with m t >= d and m >= gamma_A, or least syndrome weight 2 with
   2 m >= d). The theorem itself and the input distance d are cited, not proved here; nothing about circuit
   noise is claimed.

   Entry points: `Lp_block_window.build`, `Lp_port_window.build` (the windows), [certify]. *)

open Qec_ast
module Layers = Part_layers
module Faces = Part_faces
module Skeleton = Skeleton_edges

(* The obligations of one part *)
type obligation = { oname : string; holds : bool; detail : string }

type report = {
  obligations : obligation list;
  vertex_checks : int;
  ancilla_qubits : int;
  flux_checks : int; (* the thickened chain: |V~|, |E~|, |C~| *)
  check_weight : int;
  qubit_degree : int; (* of the merged code *)
  base_check_weight : int;
  base_qubit_degree : int; (* of the data code *)
  merged_logicals : int;
  r_layers : int;
  r_copies : int;
  r_gamma : int option;
  r_lambda : int;
}

let all_hold (r : report) = List.for_all (fun o -> o.holds) r.obligations
let obligation oname holds detail = { oname; holds; detail }

(* One new check per data qubit, one deformation per ancilla qubit and per check. *)
let connectivity (layers : Layers.t) (deformed : (int * int) list) : obligation =
  let distinct l = List.compare_lengths (List.sort_uniq compare l) l = 0 in
  let sites = List.map (fun vertex -> snd (Layers.site layers vertex)) layers.vertices in
  obligation "elementary connectivity (Phi_1, Phi_0 of row and column weight 1)"
    (distinct sites && distinct (List.map fst deformed) && distinct (List.map snd deformed))
    (Printf.sprintf "%d data sites, %d deformed checks" (List.length sites) (List.length deformed))

let thickening (layers : Layers.t) (faces : Faces.t) : obligation =
  obligation "length-m thickening of the layer-0 skeleton (every vertex and edge in each layer, every face)"
    (Faces.thickens faces layers)
    (Printf.sprintf "m = %d layers of %d vertices and %d edges, %d faces, %d cycles" layers.layers
       (List.length layers.vertices)
       (List.length (Layers.edges_of_layer layers 0))
       (Hashtbl.length faces.copy_above) (List.length faces.cycles))

let core (layers : Layers.t) (skeleton : Skeleton.t) (code : Code.block) (deformed : (int * int) list) :
    obligation =
  obligation "core hyperedges are the checks that anticommute with a vertex, each attached to its check"
    (Skeleton.core_is_anticommuting skeleton layers code deformed)
    (Printf.sprintf "%d core edges" (List.length skeleton.core))

let augmentation (layers : Layers.t) (faces : Faces.t) (skeleton : Skeleton.t) (information : int list list) :
    obligation =
  obligation
    "augmentation edges of weight 2 on information vertices, joining each product, in parallel copies with \
     their cycles"
    (Skeleton.augments skeleton layers faces information)
    (match Skeleton.least_copies skeleton with
    | None -> "no augmentation edge"
    | Some copies -> Printf.sprintf "%d pairs, least multiplicity t = %d" (List.length skeleton.pairs) copies)

(* With the code's checks those of the seed, the core edges restricted to the vertices that are not information
   vertices are columns of copies of B(A'). *)
let classical_skeleton ~(blocks : int) (canonical : Lp_canonical.canonical) (code : Code.block)
    (layers : Layers.t) (information : int list list) : obligation =
  let seed = canonical.cseed and information = List.concat information in
  let on_pivot_fibre = Seed_match.on_pivot_fibre canonical layers ~qubits:(code.Code.n / blocks) in
  obligation
    "the declared code is the seed's code and the other vertices lie on pivot fibres (the skeleton is the \
     punctured classical code)"
    (Seed_match.same_code ~blocks seed code
    && List.for_all (fun v -> List.mem v information || on_pivot_fibre v) layers.vertices)
    (Printf.sprintf "seed %s, pivots {%s}" seed.sname
       (String.concat "," (List.map string_of_int canonical.pivots)))

(* The merged code keeps k - (measured operators) logical qubits. *)
let free_ancilla (code : Code.block) (merged : Merged_checks.t) ~(measured : int) : obligation =
  obligation "no logical operator on the ancilla (merged logical qubits = k - measured operators)"
    (merged.consistent && merged.logicals = code.Code.k - measured)
    (Printf.sprintf "merged code [[%d, %d]], data code k = %d, %d operators measured" merged.qubits
       merged.logicals code.Code.k measured)

(* The numeric hypotheses of the distance theorem; [classical]: the skeleton is the punctured classical code. *)
let distance_theorem ~(d : int) ~(classical : bool) ~(layers : int) ~(copies : int option)
    ~(gamma : int option) ~(lambda : int) (seed : Lp_canonical.seed) : obligation =
  match gamma with
  | Some gamma ->
      let enough = match copies with None -> true | Some t -> layers * t >= d in
      obligation
        "Theorem formal-surgery-distance-preserving (ii): soundness (t, 1/gamma_A), m t >= d and m >= gamma_A"
        (classical && layers >= gamma && enough)
        (Printf.sprintf "gamma_A = %d, m = %d, t = %s, d = %d" gamma layers
           (Option.fold ~none:"unbounded (no augmentation)" ~some:string_of_int copies)
           d)
  | None ->
      obligation
        "Theorem formal-surgery-distance-preserving (iii): least syndrome weight lambda with m lambda >= d"
        (classical && layers * lambda >= d)
        (Printf.sprintf "lambda >= %d (monomial seed: %b), m = %d, d = %d" lambda (Seed_match.monomial seed)
           layers d)

(* The fault-distance obligations of [part] on [code] at the assumed data-code distance [d]. [canonical] is the
   canonical structure the code was declared from: it supplies gamma_A (when the pivot block is invertible) and
   the monomial bound on the least syndrome weight. Everything else is read from the part's rows. [blocks]: the
   code is that many blocks of the seed's code side by side (the joint part of a window over several blocks). *)
let certify ?(blocks = 1) ~(d : int) (canonical : Lp_canonical.canonical) (code : Code.block)
    (part : surgery_part) : report =
  let rows kind = List.filter_map kind part.prows in
  let deformed = rows (function PrDeform (check, qubit) -> Some (check, qubit) | _ -> None) in
  let flux = rows (function PrFlux qubits -> Some qubits | _ -> None) in
  let measured = rows (function PrGives (_, _, operator, _, _) -> Some operator | _ -> None) in
  let layers = Layers.of_part part in
  let faces = Faces.of_rows layers flux in
  let skeleton = Skeleton.of_part layers deformed in
  let copies = Skeleton.least_copies skeleton in
  let information =
    let per_block = code.Code.k / blocks and canonical = Lp_canonical.canonical_count canonical in
    Skeleton.information layers code ~per_block ~canonical measured
  in
  let gamma = (Lp_canonical.soundness canonical).gamma in
  let lambda = Seed_match.least_syndrome_weight canonical.cseed ~least_copies:copies in
  let merged = Merged_checks.of_part code layers ~ancilla:part.pancilla ~deformed ~flux in
  let classical = classical_skeleton ~blocks canonical code layers information in
  {
    obligations =
      [
        connectivity layers deformed;
        thickening layers faces;
        core layers skeleton code deformed;
        augmentation layers faces skeleton information;
        classical;
        free_ancilla code merged ~measured:(List.length measured);
        distance_theorem ~d ~classical:classical.holds ~layers:layers.layers ~copies ~gamma ~lambda
          canonical.cseed;
      ];
    vertex_checks = Array.length layers.checks;
    ancilla_qubits = part.pancilla;
    flux_checks = List.length flux;
    check_weight = Merged_checks.weight merged.checks;
    qubit_degree = Merged_checks.degree ~qubits:merged.qubits merged.checks;
    base_check_weight = Merged_checks.weight code.Code.stabs;
    base_qubit_degree = Merged_checks.degree ~qubits:code.Code.n code.Code.stabs;
    merged_logicals = merged.logicals;
    r_layers = layers.layers;
    r_copies = Option.value ~default:0 copies;
    r_gamma = gamma;
    r_lambda = lambda;
  }
