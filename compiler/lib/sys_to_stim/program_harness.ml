(* The experiment of a whole program body (docs/design/STIM_LER_EXPORT.md, section 6): a lattice-surgery
   merge, a product measurement through a cat state, or any listing whose quantum part the exporter
   supports.

   Each listed block of a declared code is prepared in a basis and its conjugate logical flipped by a
   hidden bit; the program body (or one call of a named gadget) runs under the listing's witness and
   the bindings, after the preparation; then every listed block's data is measured in its basis. Observables: each block's
   logical (the listing's frame updates applied) and each named outcome (a product measurement's record
   cells). Each must be constant up to the hidden bits, or the export fails; which bits it reads is the
   program's logical action (a ZZ merge's frame makes block b read block a's bit), and the summary
   reports it. Roles are sites (Sys_expand): the same instruction on the same block, as a repeated
   check or a repeated product measurement is. The preparation and the final readout have none.

   Data qubit i of a block at base b is `data[b + i]`, the listing's own address.

   Entry point: [build]. *)

module A = Sys_ast
module E = Sys_expand

type block = { base : int; code : Code.block; basis : Memory_harness.basis }

type spec = {
  call : (string * int list) option;     (* a gadget call to run instead of the program body *)
  blocks : block list;
  logicals : int list list;              (* each: blocks whose logicals' product is one observable; [] = each block *)
  outcomes : (string * int) list list;   (* each: record cells (register, index) whose parity is one outcome *)
}

type built = {
  expanded : E.result;
  observables : Noisy_circuit.observable list;
  role_of : site:string -> string * int -> int option;
  span_ns : int;                          (* preparation to the end of the final readout *)
}

let harness_site = "harness"

let build (file : A.sys_file) ~machine ~tables ~bindings (s : spec) : built =
  if s.blocks = [] then E.unsupported "the program harness needs at least one block";
  let ctx0 = E.make_ctx file ~machine ~tables ~bindings in
  let reset_ns = ctx0.latency "reset_ns" and g1 = ctx0.latency "gate1q_ns" and meas = ctx0.latency "measure_ns" in
  let any_x = List.exists (fun b -> b.basis = Memory_harness.X) s.blocks in
  let prep_end = reset_ns + (if any_x then g1 else 0) in
  let letters b = if b.basis = Memory_harness.X then (Code.PX, Code.PZ) else (Code.PZ, Code.PX) in
  List.iter (fun b ->
    let read, flip = letters b in
    if Code.logical_support b.code read 0 = [] || Code.logical_support b.code flip 0 = [] then
      E.unsupported "code %s declares no logical representatives for this basis" b.code.Code.name) s.blocks;
  let t_end = ref 0 in
  let prelude (ctx : E.ctx) =
    ctx.here <- harness_site;
    List.iteri (fun k b ->
      for i = 0 to b.code.Code.n - 1 do
        let q = E.new_slot ctx ("data", b.base + i) in
        E.emit ctx (E.Reset q) 0 reset_ns;
        if b.basis = Memory_harness.X then E.emit ctx (E.Gate1 ("H", q)) reset_ns g1
      done;
      let _, flip = letters b in
      E.emit ctx (E.Inject (k, List.map (fun i -> (E.slot ctx ("data", b.base + i), flip))
                                (Code.logical_support b.code flip 0))) prep_end 0) s.blocks in
  let epilogue (ctx : E.ctx) =
    ctx.here <- harness_site;
    let last = List.fold_left (fun m (o : E.op) -> max m (o.start + o.dur)) prep_end ctx.out in
    t_end := last + meas;
    List.iter (fun b ->
      for i = 0 to b.code.Code.n - 1 do
        let q = E.slot ctx ("data", b.base + i) and c = E.cell ctx ("final", b.base + i) in
        E.emit ctx (E.Measure ((if b.basis = Memory_harness.X then A.BX else A.BZ), q, c, ("data", b.base + i))) last meas
      done) s.blocks in
  let expanded = match s.call with
    | None -> E.expand_program file ~machine ~tables ~bindings ~offset:prep_end ~prelude ~epilogue
    | Some (name, args) -> E.expand_calls file ~machine ~tables ~bindings ~name ~calls:[ (prep_end, args) ] ~prelude ~epilogue in
  let cell key = match Hashtbl.find_opt expanded.cells key with
    | Some c -> c
    | None -> E.unsupported "the program writes no record %s[%d]" (fst key) (snd key) in
  let block_cells b =
    let read, _ = letters b in
    List.map (fun i -> cell ("final", b.base + i)) (Code.logical_support b.code read 0) in
  let groups = if s.logicals = [] then List.mapi (fun k _ -> [ k ]) s.blocks else s.logicals in
  let block_obs = List.map (fun ks ->
      { Noisy_circuit.cells = List.concat_map (fun k ->
            match List.nth_opt s.blocks k with
            | Some b -> block_cells b
            | None -> E.unsupported "--logical names block %d of %d" k (List.length s.blocks)) ks;
        reads = None }) groups in
  let outcome_obs = List.map (fun keys -> { Noisy_circuit.cells = List.map cell keys; reads = None }) s.outcomes in
  let ids = Hashtbl.create 256 in
  let role_of ~site _ =
    if site = harness_site then None
    else match Hashtbl.find_opt ids site with
      | Some i -> Some i
      | None -> let i = Hashtbl.length ids in Hashtbl.replace ids site i; Some i in
  { expanded; observables = block_obs @ outcome_obs; role_of; span_ns = !t_end }
