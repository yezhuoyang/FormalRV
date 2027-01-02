(* Opening a window: each block bound to its part, and the rows that its slot will measure in every round. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Window_slots

(* The slot of the window on block [factor], its ancilla after [ancilla] others and its rows after [rows] *)
let slot (e : env) ~(wname : string) (w : Window_parts.t) (selectors : Product_selectors.t option)
    (products : Qec_ast.ltarget list) ~(ancilla : int) ~(rows : int) (i : int) (factor : Qec_ast.lfactor) :
    window_slot =
  let part = w.parts.(i) in
  check_family e factor;
  let code = factor_code e factor in
  if code.name <> part.pcode then
    refuse "%s: window `%s`: slot %d is bound to a `%s` block, its part `%s` is on `%s`" e.unit_name wname i
      code.name part.pname part.pcode;
  let bridges = Slot_bridges.number w i in
  let slot_rows = Slot_rows.of_slot e ~wname w i code bridges in
  let port = is_port factor in
  let unit =
    Printf.sprintf "surgeryRound_%s%s%s%s" part.pname
      (if port then "_port" else "")
      (Slot_rows.shape slot_rows bridges) (Product_selectors.mark selectors)
  in
  let masks =
    match selectors with
    | None -> [||]
    | Some selectors -> Product_selectors.on_bridges e ~wname products selectors factor code part bridges
  in
  let bqbase =
    if Window_parts.thickened w.system && bridges.sites <> [||] then Some (Slot_bridges.offsets bridges)
    else None
  in
  register_window_unit ?bqbase e wname part ~n:code.n ~base:slot_rows.base ~news:slot_rows.news ~unit
    ~nb:(Array.length bridges.sites) ~port;
  {
    ws_part = part;
    ws_factor = factor;
    ws_n = code.n;
    ws_checks = List.length code.stabs;
    ws_aoff = ancilla;
    ws_roff = rows;
    ws_bsites = bridges.sites;
    ws_masks = masks;
    ws_source = Option.bind selectors (fun (s : Product_selectors.t) -> s.source);
    ws_unit = unit;
    ws_base = slot_rows.base;
    ws_news = slot_rows.news;
  }

let open_window (e : env) ~(sys : string) ~(wname : string) ~(products : Qec_ast.ltarget list)
    ~(blocks : (string * idx) list) ~(sanc : Qec_ast.band) ~(sout : Qec_ast.band) : prog =
  if Hashtbl.mem windows (e.unit_name, wname) then
    refuse "%s: surgery window `%s` opened twice" e.unit_name wname;
  let w = Window_parts.bind e ~wname ~system:sys ~slots:(List.length blocks) in
  let first =
    match products with
    | (f :: _) :: _ -> f
    | _ -> refuse "%s: window `%s` measures no product" e.unit_name wname
  in
  let selectors = Product_selectors.read e ~wname products in
  if selectors <> None && Window_parts.thickened w.system then
    refuse "%s: window `%s`: products under selectors in a thickened window" e.unit_name wname;
  (* the block [family[patch]], at its logical 0 *)
  let block (family, patch) : Qec_ast.lfactor =
    { first with lsel = None; lfam = family; patch; logical = Lit 0; lkind = Qppm_ast.Z }
  in
  let add ((i, ancilla, rows), slots) bound =
    let x = slot e ~wname w selectors products ~ancilla ~rows i (block bound) in
    let next = (i + 1, ancilla + x.ws_part.pancilla, rows + window_slot_rows x) in
    (next, x :: slots)
  in
  let (_, w_parts, w_rows), slots = List.fold_left add ((0, 0, 0), []) blocks in
  let w_anc = w_parts + w.system.sbridges in
  require_width "surgery window ancilla band" sanc (Lit w_anc);
  require_width "surgery window outcome band" sout (Lit w.system.smeasures);
  let w_group, w_off = anc_group e sanc in
  Hashtbl.replace windows (e.unit_name, wname)
    {
      w_sys = w.system;
      w_slots = Array.of_list (List.rev slots);
      w_group;
      w_off;
      w_parts;
      w_anc;
      w_rows;
      w_out = sout;
      w_targets = products;
      w_graph = None;
      w_syn = None;
      w_decoded = false;
    };
  Skip
