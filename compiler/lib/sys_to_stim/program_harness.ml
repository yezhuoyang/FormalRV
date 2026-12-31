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

   Background maintenance ([maintain]; a listing that declares `maintenance background`): the VM keeps
   every live block alive by a reservation whose round body the listing need not print, so the
   harness runs it. A block is each listed block, with the listing's round helper of the data register
   of its size, and each block of the ancilla register a round helper was called on (a port), with that
   helper. Its idle time is its life (a listed block from its preparation to the final readout, a port
   from its first operation to its readout's first measurement) less every operation on its qubits and less each merge it is
   in (from the first to the last call of a window unit on it with one strip, `pbase`: between a merge's
   round units the block is part of the merged patch); every idle interval of at least one round runs
   the helper back to back, on fresh check qubits and records. A round helper's site is its own, so these
   rounds and the listing's calls of the helper on the block are one role.

   Entry point: [build]. *)

module A = Sys_ast
module E = Sys_expand

type block = { base : int; code : Code.block; basis : Memory_harness.basis }

type spec = {
  call : (string * int list) option; (* a gadget call to run instead of the program body *)
  blocks : block list;
  logicals : int list list; (* each: blocks whose logicals' product is one observable; [] = each block *)
  outcomes : (string * int) list list; (* each: record cells (register, index) whose parity is one outcome *)
  maintain : bool; (* background maintenance: a block's idle time runs its round helper *)
}

type built = {
  expanded : E.result;
  observables : Noisy_circuit.observable list;
  role_of : site:string -> string * int -> int option;
  span_ns : int; (* preparation to the end of the final readout *)
  maintained : (string * int) list; (* each maintained block and the rounds it ran *)
}

let harness_site = "harness"

let build (file : A.sys_file) ~machine ~tables ~bindings (s : spec) : built =
  if s.blocks = [] then E.unsupported "the program harness needs at least one block";
  let ctx0 = E.make_ctx file ~machine ~tables ~bindings in
  let reset_ns = ctx0.latency "reset_ns"
  and g1 = ctx0.latency "gate1q_ns"
  and meas = ctx0.latency "measure_ns" in
  let any_x = List.exists (fun b -> b.basis = Memory_harness.X) s.blocks in
  let prep_end = reset_ns + if any_x then g1 else 0 in
  let letters b = if b.basis = Memory_harness.X then (Code.PX, Code.PZ) else (Code.PZ, Code.PX) in
  List.iter
    (fun b ->
      let read, flip = letters b in
      if Code.logical_support b.code read 0 = [] || Code.logical_support b.code flip 0 = [] then
        E.unsupported "code %s declares no logical representatives for this basis" b.code.Code.name)
    s.blocks;
  let t_end = ref 0 in
  let maintained = ref [] in
  let maintain (ctx : E.ctx) ~last =
    let helpers =
      List.filter (fun (g : A.gadget) -> g.gformals = [ "dbase"; "abase"; "cbase" ]) file.gadgets
    in
    let at0 (g : A.gadget) e = E.eval ctx (List.map (fun f -> (f, 0)) g.gformals) e in
    let n0 = (List.hd s.blocks).code.Code.n in
    let listed =
      List.filter_map
        (fun b ->
          match List.find_opt (fun (g : A.gadget) -> at0 g g.gtotals.t_data = b.code.Code.n) helpers with
          | Some g ->
              Some
                ( Printf.sprintf "data[%d]" b.base,
                  g,
                  b.base,
                  List.init b.code.Code.n (fun i -> E.slot ctx ("data", b.base + i)),
                  Some prep_end )
          | None -> None)
        s.blocks
    in
    let ports =
      List.fold_left
        (fun acc (c : E.round_call) ->
          match (List.find_opt (fun (g : A.gadget) -> g.gname = c.rc_name) helpers, c.rc_args) with
          | Some g, base :: _ when (not c.rc_window) && at0 g g.gtotals.t_data = 0 ->
              let insts =
                List.filter
                  (fun i ->
                    match Hashtbl.find_opt ctx.inst_name i with
                    | Some ("ancilla", k) -> k >= base && k < base + n0
                    | _ -> false)
                  c.rc_insts
              in
              if insts = [] || List.exists (fun (_, _, _, is, _) -> is = insts) acc then acc
              else (Printf.sprintf "ancilla[%d]" base, g, base, insts, None) :: acc
          | _ -> acc)
        [] (List.rev ctx.round_calls)
    in
    let quantum (o : E.op) =
      match o.ev with
      | E.Gate1 (_, a) | E.Measure (_, a, _, _) | E.Reset a | E.Release a | E.Guarded (_, a, _, _) -> [ a ]
      | E.Gate2 (_, a, b) -> [ a; b ]
      | E.Route l -> l
      | _ -> []
    in
    let ops = ctx.out in
    let fresh = ref (1 lsl 40) and fresh_syn = ref (1 lsl 40) in
    List.iter
      (fun (label, (g : A.gadget), base, insts, from) ->
        let mine = Hashtbl.create 64 in
        List.iter (fun i -> Hashtbl.replace mine i ()) insts;
        let busy =
          List.filter_map
            (fun (o : E.op) ->
              if List.exists (Hashtbl.mem mine) (quantum o) then Some (o.start, o.start + o.dur) else None)
            ops
        in
        let merges = Hashtbl.create 4 in
        List.iter
          (fun (c : E.round_call) ->
            if c.rc_window && List.exists (Hashtbl.mem mine) c.rc_insts then begin
              let strip = match c.rc_args with _ :: p :: _ -> p | _ -> -1 in
              let lo, hi = Option.value ~default:(max_int, min_int) (Hashtbl.find_opt merges strip) in
              Hashtbl.replace merges strip (min lo c.rc_lo, max hi c.rc_hi)
            end)
          ctx.round_calls;
        let held = List.sort compare (busy @ Hashtbl.fold (fun _ iv acc -> iv :: acc) merges []) in
        if held <> [] then begin
          (* a port lives until its readout begins: the first measurement of one of its data qubits *)
          let read =
            List.fold_left
              (fun m (o : E.op) ->
                match o.ev with E.Measure (_, a, _, _) when Hashtbl.mem mine a -> min m o.start | _ -> m)
              max_int ops
          in
          let lo =
            match from with Some t -> t | None -> List.fold_left (fun m (a, _) -> min m a) max_int held
          in
          let hi =
            match from with
            | Some _ -> last
            | None -> min read (List.fold_left (fun m (_, b) -> max m b) min_int held)
          in
          let span = at0 g g.gspan and anc = at0 g g.gtotals.t_anc and syn = at0 g g.gtotals.t_syn in
          let names =
            List.filter_map (fun i -> Option.map (fun nm -> (nm, i)) (Hashtbl.find_opt ctx.inst_name i)) insts
          in
          let count = ref 0 in
          let fill a b =
            let t = ref a in
            while span > 0 && !t + span <= b do
              (* the call is expanded after the program, when a name may stand for a later qubit: the
               block's names stand for its own qubits during it *)
              let saved = List.map (fun (nm, _) -> (nm, Hashtbl.find_opt ctx.names nm)) names in
              List.iter (fun (nm, i) -> Hashtbl.replace ctx.names nm i) names;
              E.call ctx !t g.gname [ base; !fresh; !fresh_syn ];
              List.iter
                (fun (nm, old) ->
                  match old with
                  | Some i -> Hashtbl.replace ctx.names nm i
                  | None -> Hashtbl.remove ctx.names nm)
                saved;
              fresh := !fresh + anc;
              fresh_syn := !fresh_syn + syn;
              t := !t + span;
              incr count
            done
          in
          let cursor =
            List.fold_left
              (fun cur (a, b) ->
                if a > cur then fill cur (min a hi);
                max cur b)
              lo held
          in
          if cursor < hi then fill cursor hi;
          maintained := (label, !count) :: !maintained
        end)
      (listed @ List.rev ports)
  in
  let prelude (ctx : E.ctx) =
    ctx.here <- harness_site;
    List.iteri
      (fun k b ->
        for i = 0 to b.code.Code.n - 1 do
          let q = E.new_slot ctx ("data", b.base + i) in
          E.emit ctx (E.Reset q) 0 reset_ns;
          if b.basis = Memory_harness.X then E.emit ctx (E.Gate1 ("H", q)) reset_ns g1
        done;
        let _, flip = letters b in
        E.emit ctx
          (E.Inject
             ( k,
               List.map
                 (fun i -> (E.slot ctx ("data", b.base + i), flip))
                 (Code.logical_support b.code flip 0) ))
          prep_end 0)
      s.blocks
  in
  let epilogue (ctx : E.ctx) =
    ctx.here <- harness_site;
    (* after the last operation on the blocks' data: the data does not wait for a decode, a record parity,
       a release or an operation on other qubits *)
    let data = Hashtbl.create 256 in
    List.iter
      (fun b ->
        for i = 0 to b.code.Code.n - 1 do
          Hashtbl.replace data (E.slot ctx ("data", b.base + i)) ()
        done)
      s.blocks;
    let last =
      List.fold_left
        (fun m (o : E.op) ->
          match o.ev with
          | (E.Gate1 (_, a) | E.Measure (_, a, _, _) | E.Reset a | E.Guarded (_, a, _, _))
            when Hashtbl.mem data a ->
              max m (o.start + o.dur)
          | E.Gate2 (_, a, b) when Hashtbl.mem data a || Hashtbl.mem data b -> max m (o.start + o.dur)
          | E.Route l when List.exists (Hashtbl.mem data) l -> max m (o.start + o.dur)
          | _ -> m)
        prep_end ctx.out
    in
    (* the readout stands for the end of the program, after every statement: a frame update placed
       later (it waits for its decode) takes effect at the readout, before it; nothing quantum is
       between *)
    ctx.out <-
      List.map
        (fun (o : E.op) ->
          match o.ev with E.Frame _ when o.start > last -> { o with start = last; dur = 0 } | _ -> o)
        ctx.out;
    if s.maintain then maintain ctx ~last;
    ctx.here <- harness_site;
    t_end := last + meas;
    List.iter
      (fun b ->
        for i = 0 to b.code.Code.n - 1 do
          let q = E.slot ctx ("data", b.base + i) and c = E.cell ctx ("final", b.base + i) in
          E.emit ctx
            (E.Measure ((if b.basis = Memory_harness.X then A.BX else A.BZ), q, c, ("data", b.base + i)))
            last meas
        done)
      s.blocks
  in
  let expanded =
    match s.call with
    | None -> E.expand_program file ~machine ~tables ~bindings ~offset:prep_end ~prelude ~epilogue
    | Some (name, args) ->
        E.expand_calls file ~machine ~tables ~bindings ~name ~calls:[ (prep_end, args) ] ~prelude ~epilogue
  in
  let cell key =
    match Hashtbl.find_opt expanded.cells key with
    | Some c -> c
    | None -> E.unsupported "the program writes no record %s[%d]" (fst key) (snd key)
  in
  let block_cells b =
    let read, _ = letters b in
    List.map (fun i -> cell ("final", b.base + i)) (Code.logical_support b.code read 0)
  in
  let groups = if s.logicals = [] then List.mapi (fun k _ -> [ k ]) s.blocks else s.logicals in
  let block_obs =
    List.map
      (fun ks ->
        {
          Noisy_circuit.cells =
            List.concat_map
              (fun k ->
                match List.nth_opt s.blocks k with
                | Some b -> block_cells b
                | None -> E.unsupported "--logical names block %d of %d" k (List.length s.blocks))
              ks;
          reads = None;
        })
      groups
  in
  let outcome_obs =
    List.map (fun keys -> { Noisy_circuit.cells = List.map cell keys; reads = None }) s.outcomes
  in
  let ids = Hashtbl.create 256 in
  let role_of ~site _ =
    if site = harness_site then None
    else
      match Hashtbl.find_opt ids site with
      | Some i -> Some i
      | None ->
          let i = Hashtbl.length ids in
          Hashtbl.replace ids site i;
          Some i
  in
  {
    expanded;
    observables = block_obs @ outcome_obs;
    role_of;
    span_ns = !t_end;
    maintained = List.rev !maintained;
  }
