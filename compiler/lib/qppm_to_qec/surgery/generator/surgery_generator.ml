(* Generator of high-rate surgery windows.

   Given a declared code and a set of commuting products of its declared logical rows, all on one block, it
   builds the `part` (and a one-slot `system`) of the support construction, one layer:
   - Q: the union of the products' supports; each qubit of Q must carry one Pauli letter L_q in every product
     that touches it (letter consistency), else the set is refused;
   - E: the base checks that anticommute with L_q at some q of Q; one ancilla qubit a_s for each;
   - new check N_q = L_q at q, times X on {a_s : s anticommutes with L_q at q}, times X on the logical-check
     qubits whose row contains q;
   - deformed check s x Z(a_s) for s in E; every other base check kept;
   - logical checks (Logical_checks) and frame rows (Part_frame_rows).
   Not trusted: Qec_surgery_certificate re-derives and checks every row it prints.  Weights are a cost, never
   a refusal (revision 4); fault tolerance is out of scope. *)

open Qec_ast
open Surgery_algebra
open Part_support

exception Refused = Part_support.Refused

type window = { part : surgery_part; system : surgery_system }

(* What the system generator needs from one slot's part, beyond its text. Positions are positions of Q, which
   are also the indices of the part's new checks. *)
type built = {
  window : window;
  support : Part_support.t;
  a : int; (* ancilla qubits of the part *)
  kfull : Bytes.t list; (* a basis of the kernel of the part's whole incidence *)
  fsolver : solver; (* z . d(q) = f(q) over the part ancilla *)
  ksolver : solver; (* rho . u = value(u) over the kernel basis *)
}

(* The symmetry as it acts on one generated part: positions of Q, part ancilla, base checks. *)
type part_symmetry = { pos : int array; anc_perm : int array; checks : int array }

(* The part ancilla of each new check: first those of E, then the logical checks. *)
let ancilla_of_checks (s : Part_support.t) (logical : Logical_checks.t) =
  let anc = Array.make (size s) [] in
  let add k = List.iter (fun i -> anc.(i) <- k :: anc.(i)) in
  List.iteri (fun k (_, positions) -> add k positions) s.touched;
  Array.iteri (fun k row -> add (List.length s.touched + k) (ones (size s) row)) logical.rows;
  Array.map (List.sort compare) anc

(* Each product as the new checks that give it, up to a sign. *)
let gives (s : Part_support.t) products =
  List.mapi
    (fun j (ops, (p : ps)) ->
      let on = List.filter (fun q -> letter_at p q <> None) (Array.to_list s.qubits) in
      let given = mk s.code.n in
      List.iter (fun q -> add_letter given q (code_pauli (letter s q))) on;
      let negative =
        if equal given p then false
        else if Bytes.equal given.x p.x && Bytes.equal given.z p.z && (given.e - p.e) land 3 = 2 then true
        else refuse "product %d: the new checks give it up to a phase i (Y factors); not supported" j
      in
      PrGives (j, negative, ops, List.map (fun q -> s.position.(q)) on, []))
    (List.combine products s.products)

(* The symmetry on the part ancilla: E by the check permutation, a logical check of a label orbit to the next. *)
let ancilla_permutation (s : Part_support.t) (logical : Logical_checks.t) (action : Part_shift.action) =
  let touched = List.length s.touched in
  let ancilla = Hashtbl.create touched in
  List.iteri (fun k (check, _) -> Hashtbl.add ancilla check k) s.touched;
  let of_touched (check, _) =
    match Hashtbl.find_opt ancilla action.checks.(check) with
    | Some k -> k
    | None -> refuse "the window is not invariant under the shift (check %d leaves E)" check
  in
  let rows = Hashtbl.create (Array.length logical.orbit) in
  Array.iteri (fun r at -> Hashtbl.replace rows at (touched + r)) logical.orbit;
  let of_logical r (first, place) =
    match Hashtbl.find_opt rows (first, place + 1) with
    | Some r' -> r'
    | None -> Option.value ~default:(touched + r) (Hashtbl.find_opt rows (first, 0))
  in
  Array.append (Array.of_list (List.map of_touched s.touched)) (Array.mapi of_logical logical.orbit)

(* The cyclic bounds of the layout. Ancilla: E and the logical checks of label orbits. Gives: the leading run of
   products that the shift maps to the product m places on, in blocks of the order m. *)
let family (s : Part_support.t) (logical : Logical_checks.t) ({ shift; plabel; _ } : Part_shift.action) =
  let in_orbit (first, _) = Array.exists (fun (j, place) -> j = first && place > 0) logical.orbit in
  let rows = List.length (List.filter in_orbit (Array.to_list logical.orbit)) in
  let m = shift.order and labels = Array.of_list plabel in
  let rec shifted label times = if times = 0 then label else shifted shift.label.(label) (times - 1) in
  let rec run block =
    let at = block * m in
    if
      at + m <= Array.length labels
      && List.for_all (fun place -> labels.(at + place) = shifted labels.(at) place) (List.init m Fun.id)
      && shift.label.(labels.(at)) <> labels.(at)
    then run (block + 1)
    else at
  in
  (shift.sym_name, List.length s.touched + rows, run 0)

let build_sym ?shift ~(name : string) (code : Code.block) (products : (Qppm_ast.pkind * int) list list) :
    built * part_symmetry option =
  let s = Part_support.of_products code products in
  let size = size s in
  let action = Option.map (fun shift -> Part_shift.act shift s products) shift in
  let logical = Logical_checks.of_kernel s action (null_space size (incidence s)) in
  let a = List.length s.touched + Array.length logical.rows in
  let anc = ancilla_of_checks s logical in
  let gives = gives s products in
  (* one elimination of the incidence for all frame rows *)
  let fsolver = solver a (Array.to_list (Array.map (bits_of a) anc)) in
  let symmetry =
    Option.map
      (fun (action : Part_shift.action) ->
        { pos = action.pos; anc_perm = ancilla_permutation s logical action; checks = action.checks })
      action
  in
  let frames =
    match (shift, symmetry) with
    | Some shift, Some { anc_perm; _ } -> Part_frame_rows.equivariant s shift ~anc_perm fsolver
    | _ -> Part_frame_rows.independent s ~ancilla:a fsolver
  in
  let family = Option.map (family s logical) action in
  let news = List.mapi (fun i q -> PrNew (false, Some (letter s q, q), anc.(i))) (Array.to_list s.qubits) in
  let deforms = List.mapi (fun k (check, _) -> PrDeform (check, k)) s.touched in
  let part =
    {
      pname = name;
      pcode = code.name;
      psites = size;
      pancilla = a;
      pcokernel = a - fsolver.rank;
      prows = (PrInit (0, a) :: news) @ deforms @ gives @ frames @ [ PrRead (0, a) ];
      pfamily = family;
    }
  in
  let system =
    {
      sname = name ^ "Sys";
      smeasures = List.length products;
      sbridges = 0;
      srows = SrSlot (0, 1, name) :: List.mapi (fun j _ -> SrProduct (j, [ (0, j) ])) products;
      sfamily = Option.map (fun (y, _, g) -> (y, g)) family;
    }
  in
  (* the kernel of the whole incidence (E and the logical checks) and its solver, for bridges *)
  let kfull = null_space size (incidence s @ Array.to_list logical.rows) in
  ({ window = { part; system }; support = s; a; kfull; fsolver; ksolver = solver size kfull }, symmetry)

let build ?shift ~name code products : built = fst (build_sym ?shift ~name code products)
let generate ~name code products = (build ~name code products).window
