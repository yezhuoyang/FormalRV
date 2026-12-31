open Gexpr
open Qec_ast
open Qec_totals

let band lo width = { lo; hi = fold (Add (lo, width)) }

type measurement_protocol = {
  target : ltarget;
  rounds : idx;
  parent_width : idx;
  reserved : idx;
  outcome_width : idx;
  commuting : bool;
  merged_type : string;
  phase : string option;
  codes : (string * Code.block) list;
}
(* the check phase the merge's extraction selects (`merge-phase`) *)

let measurement_protocol ~code ~commuting target =
  let k = List.length target in
  let rounds = Lit (Code.rounds code) in
  let _, parents = distinct_block_slots ~separate_logical_scopes:true target in
  let parent_width = Code.syndrome_width code in
  let width = fold (Mul (parents, Lit parent_width)) in
  (* Actual bands deduplicate parent blocks; reservation remains operand-independent
     when aliasing is symbolic. Unused reserved gaps are not allocations. Check the
     literal product too: a wrapped upper bound can be smaller than the actual band. *)
  let reserved = match fold parents with Lit _ -> width | _ -> Lit (checked_mul k parent_width) in
  let outcome_width = Lit (checked_mul 2 (Code.rounds code)) in
  {
    target;
    rounds;
    parent_width = width;
    reserved;
    outcome_width;
    commuting;
    merged_type = Code.merged_type_name code k;
    phase = None;
    codes = List.map (fun f -> (f.lfam, code)) target;
  }

let measurement_protocol_for_families ~code_of ~commuting target =
  let rounds = Lit (Qec_families.rounds code_of target) in
  (* `merge-phase`: where the phased codes among the parents agree on their phase of period one,
     the extraction selects it (`extract ... phase=NAME`): that phase of every phased parent,
     every check of a parent whose code declares no phase.  The other phases of a phased
     block stay on their own period (the maintenance service runs them). *)
  let phase =
    if not !(Optional_passes.merge_phase.cell) then None
    else
      let phased = List.filter (fun (f : lfactor) -> (code_of f.lfam).Code.phases <> []) target in
      match
        List.sort_uniq compare (List.map (fun (f : lfactor) -> Code.round_phase (code_of f.lfam)) phased)
      with
      | [ Some p ] -> Some p
      | _ -> None
  in
  let per (c : Code.block) = List.length (Code.phase_checks c (Code.parent_phase c phase)) in
  (* Local indices, before relocation, as in [measurement_protocol]: a loop trip's fresh logical
     ancilla at local index 0 is not the enclosing scope's block 0. *)
  let _, checks = Qec_families.weighted_slots ~per ~separate_logical_scopes:true code_of target in
  let width = fold (Mul (rounds, checks)) in
  let reserved =
    match fold checks with
    | Lit _ -> width
    | _ ->
        Lit
          (checked_mul
             (match rounds with Lit n -> n | _ -> assert false)
             (List.fold_left (fun n f -> checked_add n (per (code_of f.lfam))) 0 target))
  in
  {
    target;
    rounds;
    parent_width = width;
    reserved;
    outcome_width = fold (Mul (Lit 2, rounds));
    commuting;
    merged_type = Qec_families.merged_name (List.length target);
    phase;
    codes = List.map (fun f -> (f.lfam, code_of f.lfam)) target;
  }

let measurement_resources p : Resource_frame.t =
  {
    syndrome = p.reserved;
    physical = fold (Add (Add (Lit 1, p.outcome_width), p.reserved));
    logical = Lit 0;
    records = p.outcome_width;
    source = Lit 0;
  }

(* A checked provider selects the actual body and source-cell interface before
   loop pitches and exported definitions are formed. No serialized QEC interval
   is interpreted as permission to enlarge an allocation. *)
type measurement_implementation = {
  resources : Resource_frame.t;
  body : start:Resource_frame.t -> depth:int -> prog;
  binding : start:Resource_frame.t -> depth:int -> csel;
}

let measurement_provider :
    (measurement_protocol ->
    string ->
    Qppm_ast.csite ->
    source_store:bool ->
    measurement_implementation option)
    ref =
  ref (fun _ _ _ ~source_store:_ -> None)

let source_bindings = ref false

(* The provider of the compiler's own measurements (those inside a fused gate, which no source slot
   receives): none unless a pass that replaces every measurement gives one (`Cat_measure_pass`). *)
let internal_provider : (measurement_protocol -> string -> measurement_implementation option) ref =
  ref (fun _ _ -> None)

let with_measurement_provider ?(internal = fun _ _ -> None) provider run =
  let saved = !measurement_provider
  and saved_source = !source_bindings
  and saved_internal = !internal_provider in
  measurement_provider := provider;
  source_bindings := true;
  internal_provider := internal;
  Fun.protect
    ~finally:(fun () ->
      measurement_provider := saved;
      source_bindings := saved_source;
      internal_provider := saved_internal)
    run

let uses_source_bindings () = !source_bindings
let loops_around : (string * idx * idx) list ref = ref []

type measurement = {
  protocol : measurement_protocol;
  finish : Resource_frame.t;
  merged : merged_blk;
  syndrome : band;
  parent : band;
  destination : Qppm_ast.csite;
  start : Resource_frame.t;
  implementation : measurement_implementation option;
}

let place_measurement ?source_store ~(start : Resource_frame.t) ~block_name ~destination protocol =
  (* An absent flag denotes an anonymous compiler-internal measurement. An
     explicit false is a real source leaf whose result stays in private records. *)
  let implementation =
    match source_store with
    | Some source_store -> !measurement_provider protocol block_name destination ~source_store
    | None -> !internal_provider protocol block_name
  in
  let widths =
    match implementation with
    | None -> measurement_resources protocol
    | Some { resources = requested; _ } ->
        let serial = measurement_resources protocol in
        {
          Recursive_contract.syndrome = max_idx serial.syndrome requested.syndrome;
          physical = max_idx serial.physical requested.physical;
          logical = max_idx serial.logical requested.logical;
          records = max_idx serial.records requested.records;
          source = max_idx serial.source requested.source;
        }
  in
  let helper = band start.physical (Lit 1) in
  let checks = band helper.hi protocol.outcome_width in
  let outcome = band start.records protocol.outcome_width in
  let finish = Resource_frame.advance ~start widths in
  {
    protocol;
    finish;
    destination;
    start;
    implementation;
    syndrome = band start.syndrome protocol.parent_width;
    parent = band checks.hi protocol.parent_width;
    merged =
      {
        mty = protocol.merged_type;
        mname = block_name;
        manc = helper;
        mcheck_anc = checks;
        mout = outcome;
        mcommuting = protocol.commuting;
        mfan = None;
      };
  }

let measurement_finish p = p.finish

let measurement_binding ~depth p =
  ( p.destination,
    match p.implementation with
    | Some implementation -> implementation.binding ~start:p.start ~depth
    | None -> SelBits (CRec, { lo = fold (Sub (p.merged.mout.hi, Lit 2)); hi = p.merged.mout.hi }, depth) )

let measurement_body ?(depth = 0) p =
  match p.implementation with
  | Some implementation -> implementation.body ~start:p.start ~depth
  | None ->
      let m = p.merged in
      let target = p.protocol.target and rounds = p.protocol.rounds in
      let extraction =
        {
          eblk = { fam = m.mname; blk = Lit 0; log = Lit 0 };
          edst = p.syndrome;
          eblocks = List.length target;
          eanc = Some p.parent;
          eparents = Some target;
          ephase = p.protocol.phase;
          erange = None;
        }
      in
      let inner =
        seq_all
          [
            Stmt (MergeOp (target, Some m));
            Stmt (Extract (rounds, Some extraction));
            Stmt (Decode (rounds, Some (CSyn, p.syndrome)));
            Stmt (Decode (rounds, Some (CRec, m.mout)));
            Stmt (Split (Some { sblk = m.mname; yields = target }));
          ]
      in
      seq_all
        [ Stmt (Alloc (APhys, m.manc)); Stmt (PrepPlus m.manc); Stmt (Alloc (APhys, m.mcheck_anc)); inner ]

type preparation = {
  start : Resource_frame.t;
  species : Qppm_ast.magic_species;
  destination : band;
  bindings : (idx * idx) list;
}

let preparation ~(start : Resource_frame.t) ~source species =
  let width = match species with Qppm_ast.CczState -> 3 | AutoCczState -> 9 | TState | YPlus -> 1 in
  (* Advance one block at a time, preserving the compiler's existing expression
     shape as well as CCZ's ordered, individually addressable logical ports. *)
  let rec ports i next =
    if i = width then ([], next)
    else
      let src = if i = 0 then fold source else fold (Add (source, Lit i)) in
      let rest, finish = ports (i + 1) (fold (Add (next, Lit 1))) in
      ((src, next) :: rest, finish)
  in
  let bindings, finish = ports 0 start.logical in
  { start; species; bindings; destination = { lo = start.logical; hi = finish } }

let preparation_finish p : Resource_frame.t = { p.start with logical = p.destination.hi }
let preparation_bindings p = p.bindings

let preparation_body p =
  let state =
    match p.species with
    | Qppm_ast.TState -> Magic (MTState, Lit 1, Some p.destination)
    | CczState -> Magic (MCczState, Lit 1, Some p.destination)
    | AutoCczState -> Magic (MAutoCczState, Lit 1, Some p.destination)
    | YPlus -> PrepState (PSYPlus, PFresh p.destination)
  in
  seq_all [ Stmt (Alloc (ALogical, p.destination)); Stmt state ]

(* docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B: commuting products measured in
   one shared set of rounds.  Product i owns helper slot i, check slice [i*2d, (i+1)*2d) and outcome slice
   [i*2d, (i+1)*2d); the parents are the union of every product's blocks. *)
type batch = {
  bproducts : ltarget list;
  bprotocol : measurement_protocol;
  bfinish : Resource_frame.t;
  bmerged : merged_blk;
  bsyndrome : band;
  bparent : band;
}

let place_batch ~(start : Resource_frame.t) ~block_name ~code ~commuting (products : ltarget list) =
  let t = List.length products in
  if t = 0 then invalid_arg "place_batch: no products";
  let all = List.concat products in
  let p = measurement_protocol ~code ~commuting all in
  let per = checked_mul 2 (Code.rounds code) in
  let outcome_width = Lit (checked_mul t per) in
  let p = { p with outcome_width; merged_type = Printf.sprintf "batch%d" t } in
  let helper = band start.physical (Lit t) in
  let checks = band helper.hi outcome_width in
  let outcome = band start.records outcome_width in
  let widths : Resource_frame.t =
    {
      syndrome = p.reserved;
      physical = fold (Add (Add (Lit t, outcome_width), p.reserved));
      logical = Lit 0;
      records = outcome_width;
      source = Lit 0;
    }
  in
  let finish = Resource_frame.advance ~start widths in
  {
    bproducts = products;
    bprotocol = p;
    bfinish = finish;
    bsyndrome = band start.syndrome p.parent_width;
    bparent = band checks.hi p.parent_width;
    bmerged =
      {
        mty = p.merged_type;
        mname = block_name;
        manc = helper;
        mcheck_anc = checks;
        mout = outcome;
        mcommuting = commuting;
        mfan = None;
      };
  }

let batch_finish b = b.bfinish

(* Product i's outcome: the final round's pair of its own slice, as for a single merge. *)
let batch_binding ~depth b i =
  let per = checked_mul 2 (match b.bprotocol.rounds with Lit n -> n | _ -> invalid_arg "batch rounds") in
  let hi = fold (Add (b.bmerged.mout.lo, Lit ((i + 1) * per))) in
  SelBits (CRec, { lo = fold (Sub (hi, Lit 2)); hi }, depth)

let batch_body b =
  let m = b.bmerged and rounds = b.bprotocol.rounds in
  let all = List.concat b.bproducts in
  let extraction =
    {
      eblk = { fam = m.mname; blk = Lit 0; log = Lit 0 };
      edst = b.bsyndrome;
      eblocks = List.length all;
      eanc = Some b.bparent;
      eparents = Some all;
      ephase = None;
      erange = None;
    }
  in
  seq_all
    [
      Stmt (Alloc (APhys, m.manc));
      Stmt (PrepPlus m.manc);
      Stmt (Alloc (APhys, m.mcheck_anc));
      Stmt (MergeBatch (b.bproducts, Some m));
      Stmt (Extract (rounds, Some extraction));
      Stmt (Decode (rounds, Some (CSyn, b.bsyndrome)));
      Stmt (Decode (rounds, Some (CRec, m.mout)));
      Stmt (Split (Some { sblk = m.mname; yields = all }));
    ]
