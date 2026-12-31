(* The memory experiment of a round gadget (docs/design/STIM_LER_EXPORT.md, section 6): the data block
   of a declared code is prepared in a basis, the gadget is called a number of rounds at the program's
   cadence, and every data qubit is measured in the same basis. The observables are the code's logical
   representatives of that basis, one per logical qubit (a high-rate code's block fails when any of them
   does), read from the final measurements, each against its own injected conjugate. A check's role is its ancilla's
   offset in the call, which is what pairs its measurements across rounds into detectors.

   Data qubit i of the block is `data[i]` (the gadget is called with `dbase = 0`). For the extraction
   signature (dbase, abase, cbase), round k uses `abase = k * ancilla width` and
   `cbase = k * syndrome width`, the widths read from the gadget's declared totals, so every round's
   ancillas and syndrome bits are fresh, as in the listing's own calls.

   Entry point: [build]. *)

module A = Sys_ast
module E = Sys_expand

type basis = Z | X

type spec = {
  gadget : string;
  rounds : int;
  period_ns : int option; (* the cadence; default: the gadget's span *)
  code : Code.block;
  basis : basis;
}

type built = {
  expanded : E.result;
  observables : Noisy_circuit.observable list;
  role_of : site:string -> string * int -> int option;
      (* the check an ancilla stands for: its offset in the call *)
  span_ns : int;
  period_ns : int;
}

let build (file : A.sys_file) ~machine ~tables ~bindings (s : spec) : built =
  let g =
    match List.find_opt (fun (g : A.gadget) -> g.gname = s.gadget) file.gadgets with
    | Some g -> g
    | None -> E.unsupported "the listing has no gadget %s" s.gadget
  in
  let ctx0 = E.make_ctx file ~machine ~tables ~bindings in
  let zero = List.map (fun f -> (f, 0)) g.gformals in
  let span = E.eval ctx0 zero g.gspan in
  let period = Option.value ~default:span s.period_ns in
  if period < span then E.unsupported "the cadence %d ns is shorter than the gadget's span %d ns" period span;
  let anc_width = E.eval ctx0 zero g.gtotals.t_anc in
  let args =
    match g.gformals with
    | [ "dbase"; "abase"; "cbase" ] ->
        let syn = E.eval ctx0 zero g.gtotals.t_syn in
        fun k -> [ 0; k * anc_width; k * syn ]
    | fs ->
        E.unsupported "gadget %s has formals (%s); the memory harness needs (dbase, abase, cbase)" s.gadget
          (String.concat ", " fs)
  in
  let reset_ns = ctx0.latency "reset_ns"
  and g1 = ctx0.latency "gate1q_ns"
  and meas = ctx0.latency "measure_ns" in
  let prep_end = reset_ns + if s.basis = X then g1 else 0 in
  let n = s.code.n in
  (* per logical qubit, the logical an observable reads and the one that flips it (injected after
     preparation, under its own hidden bit) *)
  let read_letter, flip_letter = if s.basis = X then (Code.PX, Code.PZ) else (Code.PZ, Code.PX) in
  let logicals =
    List.init s.code.k (fun i ->
        (i, Code.logical_support s.code read_letter i, Code.logical_support s.code flip_letter i))
  in
  if logicals = [] || List.exists (fun (_, support, flip) -> support = [] || flip = []) logicals then
    E.unsupported "code %s declares no logical representatives for this basis" s.code.name;
  let prelude (ctx : E.ctx) =
    for i = 0 to n - 1 do
      let q = E.new_slot ctx ("data", i) in
      E.emit ctx (E.Reset q) 0 reset_ns;
      if s.basis = X then E.emit ctx (E.Gate1 ("H", q)) reset_ns g1
    done;
    List.iter
      (fun (k, _, flip) ->
        E.emit ctx (E.Inject (k, List.map (fun i -> (E.slot ctx ("data", i), flip_letter)) flip)) prep_end 0)
      logicals
  in
  let t_end = prep_end + (s.rounds * period) in
  let epilogue (ctx : E.ctx) =
    for i = 0 to n - 1 do
      let q = E.slot ctx ("data", i) and c = E.cell ctx ("final", i) in
      E.emit ctx (E.Measure ((if s.basis = X then A.BX else A.BZ), q, c, ("data", i))) t_end meas
    done
  in
  let calls = List.init s.rounds (fun k -> (prep_end + (k * period), args k)) in
  let expanded = E.expand_calls file ~machine ~tables ~bindings ~name:s.gadget ~calls ~prelude ~epilogue in
  let observables =
    List.map
      (fun (k, support, _) ->
        {
          Noisy_circuit.cells = List.map (fun i -> Hashtbl.find expanded.cells ("final", i)) support;
          reads = Some [ k ];
        })
      logicals
  in
  let role_of ~site:_ = function "ancilla", j when anc_width > 0 -> Some (j mod anc_width) | _ -> None in
  { expanded; observables; role_of; span_ns = span; period_ns = period }
