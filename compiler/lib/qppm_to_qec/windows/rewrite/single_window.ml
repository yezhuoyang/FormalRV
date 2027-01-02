(* A surgery window written alone: the products of its trips on one data block. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_shapes
open Window_plan
open Window_context

(* One family over the trips.  The label a v + b - k B is not negative over them: a monus when b < k B. *)
let family (c : t) (w : win) : Window_statements.members =
  let offset = data_label c ~block:w.wblk 0 and trips = Mul (Lit c.mv.a, Var c.v) in
  let logical = fold_ (if offset >= 0 then Add (trips, Lit offset) else Sub (trips, Lit (-offset))) in
  let selector = Option.map (fun form -> form (Var c.v)) (Window_selectors.over c.selectors w.wr1 w.wr2) in
  let data = placed c.pr.dfac ?selector ~patch:(Lit w.wblk) ~logical () in
  let port =
    Option.map (fun (p : lfactor) -> placed p ?selector ~patch:p.patch ~logical:p.logical ()) c.pr.pfac
  in
  let lo = Lit w.wr1 and hi = Lit (w.wr2 + 1) in
  {
    products = [];
    blocks = [ (c.env.data, Lit w.wblk) ];
    fam = Some (c.v, lo, hi, data :: Option.to_list port);
    bfam = Option.map (fun (p : lfactor) -> (c.v, lo, hi, p.lfam, p.patch)) c.pr.pfac;
  }

let data_factor (c : t) (w : win) ?selector (label : int) : lfactor =
  placed c.pr.dfac ?selector ~patch:(Lit w.wblk) ~logical:(Lit label) ()

(* Every product listed, each trip's with its own selector; then one product for each residual row that the
   shape measures too, on the block of its slot.  The outcomes of those follow the trips', and no one reads
   them. *)
let listed (c : t) (w : win) labels residuals : Window_statements.members =
  let port r =
    let at (p : lfactor) =
      let patch = fold_ (subst_idx [ (c.v, Lit r) ] p.patch) in
      placed p ?selector:(Window_selectors.at c.selectors r) ~patch ~logical:p.logical ()
    in
    Option.map at c.pr.pfac
  in
  let trip i label =
    let r = w.wr1 + i in
    data_factor c w ?selector:(Window_selectors.at c.selectors r) label :: Option.to_list (port r)
  in
  let residual (slot, (letter, label)) =
    if slot = 0 then [ { (data_factor c w label) with lkind = letter } ]
    else
      match port (w.wr1 + slot - 1) with
      | Some p -> [ { p with logical = Lit label; lkind = letter; lsel = None } ]
      | None -> failwith "surgery-windows: a residual row on a port slot of a window without ports"
  in
  let trips = List.mapi trip labels in
  let ports = List.filter_map port (List.init (List.length labels) (fun i -> w.wr1 + i)) in
  Window_statements.listed
    (trips @ List.map residual residuals)
    ((c.env.data, Lit w.wblk) :: List.map (fun (p : lfactor) -> (p.lfam, p.patch)) ports)

(* Every label over the orbits in order, a trip's with its port and another with a dummy *)
let completed (c : t) (w : win) (ports : Dummy_ports.t) ~labels ~order : Window_statements.members =
  let index labels = List.mapi (fun i label -> (label, i)) labels in
  let trips = index labels and dummies = index w.dummies in
  let product label =
    let port =
      match List.assoc_opt label trips with
      | Some i -> Dummy_ports.real c ports w (w.wr1 + i)
      | None -> Dummy_ports.dummy ports (List.assoc label dummies)
    in
    (data_factor c w label, port)
  in
  let products = List.map product order in
  Window_statements.listed
    (List.map (fun (data, port) -> [ data; port ]) products)
    ((c.env.data, Lit w.wblk) :: List.map (fun (_, (p : lfactor)) -> ("LogicalAncilla", p.patch)) products)

let write (c : t) (w : win) : prog =
  let n = w.wr2 - w.wr1 + 1 and dummies = List.length w.dummies in
  let labels = List.init n (fun i -> data_label c ~block:w.wblk (w.wr1 + i)) in
  let order = if dummies = 0 then labels else List.sort compare (labels @ w.dummies) in
  let port =
    match c.pr.pfac with
    | Some p -> Some (p.lkind, Option.get (lit p.logical))
    | None -> if dummies = 0 then None else Some (Qppm_ast.Z, 0)
  in
  let shape = shape_of c.env c.pr.dfac.lkind order port in
  let name = Window_statements.new_name c.env shape ~windows:1 in
  let ports = if dummies = 0 then None else Some (Dummy_ports.take c w) in
  let residuals = Option.value ~default:[] (Hashtbl.find_opt shape_extras shape.sys) in
  let bands =
    Window_statements.take_bands c.cur ~nrounds:c.nrounds shape
      ~outcomes:(outcomes c ~extra:(dummies + List.length residuals) w.wr1 w.wr2)
  in
  record_segment c ~slope:w.slope w.wr1 w.wr2 (fold_ (Add (bands.sout.lo, Lit w.pos0)));
  let uniform = Window_selectors.uniform c.selectors w.wr1 w.wr2 in
  let members =
    match ports with
    | Some ports -> completed c w ports ~labels ~order
    | None when residuals = [] && uniform -> family c w
    | None -> listed c w labels residuals
  in
  let before = match ports with Some ports -> Dummy_ports.prepare c ports | None -> [] in
  let after =
    match ports with
    | Some ports -> Dummy_ports.read_out c ports w name ~data:(fun label -> data_factor c w label)
    | None -> []
  in
  Window_statements.log c.env "window %s: %d products of block %d, trips %d .. %d%s%s" name n w.wblk w.wr1
    w.wr2
    (if c.pr.pfac = None then "" else ", each with its port")
    (if dummies = 0 then "" else Printf.sprintf ", completed by %d dummy products" dummies);
  seq (before @ Window_context.write c shape name members bands @ after)
