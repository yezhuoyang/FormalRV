(* Cloning by family (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md section 5).

   A gadget placed in a family is family-monomorphic (`Data_footprint`): its operands name that
   family.  A gadget that two families need (a shared adder called on a register in Hot1 and on one
   in Hot2, with the cold family between them) is refused.  This QPPM -> QPPM pass makes one copy of
   the gadget per family that needs it, and sends each call site to the copy of its own family:

     gadget g(ps): body      ==>      gadget g__F1(ps): body    gadget g__F2(ps): body
     g(args) @ ...  in F1    ==>      g__F1(args) @ ...

   Copies of copies follow: a clone placed in F calls its callees in F, so a callee needed in two
   families is cloned in turn (a fixed point, each round placing the gadgets by `Data_footprint.assign`).

   When.  Only a gadget `assign` refuses, or leaves Global although its operands cannot place themselves,
   and whose call sites lie in two or more families, is cloned.
   A gadget with one family, or whose operands each place themselves (a Global gadget), is untouched,
   and a program without such a gadget comes back physically unchanged: the output is byte-identical
   to what it was.  A call site whose footprint straddles two families has no family; it keeps the
   source gadget, which the layout still refuses.

   What a copy is.  The same parameters and the same body under a new name `NAME__FAMILY` (letters,
   digits and `_`, a legal `.qec` identifier; a clash with an existing name gets a numeric suffix).
   The gadget's spec is its source's: `Code_layout.clone_origin` maps a copy to its source, and the
   `requires` facts and the carried `requires` of a copy are the source's.  A source no call refers to
   after the rewrite is dropped.  The rewrite is a renaming of the gadget library; its semantics
   preservation is `FormalRV/Compile/Passes/ClonePass.lean`. *)
open Gexpr
open Qppm_ast
module D = Data_footprint

let last_log : string list ref = ref []
let max_rounds = 12

(* The family a call site needs of [callee]: its context's own family when the context is placed,
   else the family its instantiated footprint lies in. *)
let site_family_of fs (tb : D.table) (placements : string -> D.placement) ctx ~callee ~actuals ~off ~binders =
  let ctx_mode = match ctx with None -> D.Global | Some g -> placements g in
  match ctx_mode with
  | D.Placed fc -> Some fc
  | _ -> (
      match Hashtbl.find_opt tb.D.gadgets callee with
      | None -> None
      | Some g -> (
          if List.length g.gparams <> List.length actuals then None
          else
            match D.footprint tb callee with
            | D.Known (_ :: _ as ts) -> (
                match
                  Code_layout.with_facts (D.site_facts ctx ~callee ~formals:g.gparams ~actuals) (fun () ->
                      D.site_family fs ~callee ~formals:g.gparams ts ~actuals ~off ~binders)
                with
                | Ok f -> Some f
                | Error _ -> None)
            | _ -> None))

(* Rewrite the calls of a (desugared) body: [pick callee actuals off binders] is the new name. *)
let rewrite_body pick (body : ast) : ast =
  let rec walk off binders p =
    match p with
    | App (a, b) -> App (walk off binders a, walk off binders b)
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> (
        match (of_gexpr lo, of_gexpr hi) with
        | lo', hi' -> ForRange (v, lo, hi, walk off ((v, lo', hi') :: binders) b)
        | exception Refused _ -> p)
    | ForRangeDown (v, hi, b) -> (
        match of_gexpr hi with
        | hi' -> ForRangeDown (v, hi, walk off ((v, Lit 0, hi') :: binders) b)
        | exception Refused _ -> p)
    | Ite (c, a, b) -> Ite (c, walk off binders a, walk off binders b)
    | Cond (c, b) -> Cond (c, walk off binders b)
    | CondNot (c, b) -> CondNot (c, walk off binders b)
    | Embed (e, b) -> (
        match of_gexpr e with
        | e' -> Embed (e, walk (fold (Add (off, e'))) binders b)
        | exception Refused _ -> p)
    | Call (g, args, MapId) -> (
        match List.map of_gexpr args with
        | actuals -> ( match pick g actuals off binders with Some g' -> Call (g', args, MapId) | None -> p)
        | exception Refused _ -> p)
    | _ -> p
  in
  walk (Lit 0) [] body

(* Synthesized rotations under a layout

   `--opt synth-rotations` adds one item gadget per (axis shape, item code) (`Rotation_synthesis`),
   whose wire formals w0.. are the axis' wires.  Nothing in the program calls an item: the staged
   compiler calls them from the word walk it builds for each rotation (`Expand_rotations`).  Under a
   layout an item has no call site to place it, so its wire `w0` belongs to no family and the item
   cannot be lowered.  The items are implicit callees of every unit that holds a synthesized `ppmrot`,
   so they are cloned here per family of the rotation axes that use them:

     synthItemS<c>(w0..)  ==>  synthItemS<c>__F(w0..)   for each family F of an axis of shape S

   The copy has its source's parameters and body (a renaming of the library: ClonePass.eval_rename),
   and is lowered family-locally (`family_local`, read by `Lower_gadget.select_gadget`): its wire w
   is block w / k, logical w mod k, of F, with no data base.  The staged compiler calls the copy of
   the axis' family with each factor's family-local flat wire (`Expand_rotations.expand_synth_rotation`).
   The source items are never called and are dropped.  A rotation whose axis lies in two families
   is refused (`Refused`): its word's items address one family's wires, and no family is defaulted.
   A file without item gadgets comes back physically unchanged. *)
exception Refused of string

(** The item copies to lower family-locally: (copy, family). *)
let family_local : (string * Code_layout.family) list ref = ref []

(* Every synthesized rotation of a (desugared) body with its wire offset and loop binders, as
   `Data_footprint.events` walks it. *)
let rotations (body : ast) : (bool * pfactor list * idx * (string * idx * idx) list) list =
  let out = ref [] in
  let rec walk off binders p =
    match p with
    | App (a, b) ->
        walk off binders a;
        walk off binders b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> (
        match (of_gexpr lo, of_gexpr hi) with
        | lo, hi -> walk off ((v, lo, hi) :: binders) b
        | exception Gexpr.Refused _ -> ())
    | ForRangeDown (v, hi, b) -> (
        match of_gexpr hi with
        | hi -> walk off ((v, Lit 0, hi) :: binders) b
        | exception Gexpr.Refused _ -> ())
    | Ite (pred, x, y) -> (
        match fold (of_gpred pred) with
        | Lit 0 -> walk off binders y
        | Lit 1 -> walk off binders x
        | _ ->
            walk off binders x;
            walk off binders y
        | exception Gexpr.Refused _ -> ())
    | Cond (_, b) | CondNot (_, b) -> walk off binders b
    | Embed (e, b) -> (
        match of_gexpr e with e -> walk (fold (Add (off, e))) binders b | exception Gexpr.Refused _ -> ())
    | PpmRot r when r.paxis <> [] -> out := (r.pneg, r.paxis, off, binders) :: !out
    | _ -> ()
  in
  walk (Lit 0) [] body;
  List.rev !out

(* The family of one axis factor, as `Lower_select.operand` maps it: a placed unit's family, else
   the family its wire resolves to; [None] when it does not resolve (the unit's lowering refuses). *)
let factor_family (fs : Code_layout.t) (placement : D.placement) ~off ~binders (f : pfactor) =
  match f.reg with
  | Anc -> None
  | Q -> (
      match placement with
      | D.Placed fam -> Some fam
      | _ -> (
          match of_gexpr f.qubit with
          | e -> (
              try
                let name, _, _ = Code_layout.resolve fs ~binders (fold (Add (off, e))) in
                List.find_opt (fun (x : Code_layout.family) -> x.Code_layout.name = name) fs
              with Code_layout.Invalid _ | Gexpr.Refused _ -> None)
          | exception Gexpr.Refused _ -> None))

(* Only a successfully completed terminal cloning round supplies this handoff.
   Identity checks keep it local to the same immutable source/layout and fact
   context; round exhaustion or rollback never supplies a prepared result. *)
type prepared_assignment = {
  source : qppm_file;
  layout : Code_layout.t;
  facts : (idx * idx) list;
  requires_source : string option -> Requires.t;
  site_facts : string -> (idx * idx) list;
  clone_origin : (string * string) list;
  placements : string -> D.placement;
}

let synth_items ?prepared (fs : Code_layout.t) (file : qppm_file) : qppm_file * string list =
  (* without `synth-rotations` no item gadget exists to copy; a request then stays a retained
     rotation, and its axis need not be a data wire (Beverland2022's ancilla kickback) *)
  if
    (not (Rotation_synthesis.enabled ()))
    && not (List.exists (fun g -> String.starts_with ~prefix:"synthItem" g.gname) file.gadgets)
  then (file, [])
  else
    let gs = file.gadgets in
    let declared = List.map (fun g -> g.gname) gs in
    let found =
      List.concat_map (fun g -> Rotation_synthesis.requests [] g.gbody) gs
      @ Option.fold ~none:[] ~some:(Rotation_synthesis.requests []) file.prog_body
    in
    (* the item gadgets the file carries: the items of the requests' shapes and signs *)
    let items =
      List.sort_uniq compare
        (List.concat_map
           (fun (neg, kinds) ->
             if kinds = [] then []
             else
               let shape = Rotation_synthesis.shape kinds in
               List.filter_map
                 (fun code ->
                   let n = Rotation_synthesis.item_name shape code in
                   if List.mem n declared then Some n else None)
                 (Rotation_synthesis.codes neg))
           found)
    in
    if items = [] then (file, [])
    else begin
      let placements =
        match prepared with
        | Some p
          when p.source == file && p.layout == fs && p.facts == !Code_layout.facts
               && p.requires_source == !Code_layout.requires_source
               && p.site_facts == !Code_layout.site_facts
               && p.clone_origin == !Code_layout.clone_origin ->
            Compile_profile.stage "clone-synth-assign-reuse" (fun () -> p.placements)
        | _ -> Compile_profile.stage "clone-synth-assign" (fun () -> D.assign fs gs file.prog_body)
      in
      let tb = D.table gs in
      let bodies =
        (match file.prog_body with Some b -> [ (None, Lower_desugar.desugar b) ] | None -> [])
        @ List.map (fun g -> (Some g.gname, Lower_desugar.desugar g.gbody)) gs
      in
      let reached =
        D.reachable_contexts tb file.prog_body (List.map (fun (ctx, b) -> (ctx, D.events b)) bodies)
      in
      let bodies = List.filter (fun (ctx, _) -> List.mem_assoc ctx reached) bodies in
      (* (shape, family) -> the family and the item codes its rotations' signs use, in order of first need *)
      let need : ((string * string) * (Code_layout.family * int list)) list ref = ref [] in
      List.iter
        (fun (ctx, body) ->
          let placement = match ctx with None -> D.Global | Some g -> placements g in
          Code_layout.with_facts (Code_layout.facts_of_unit ctx) (fun () ->
              List.iter
                (fun (neg, axis, off, binders) ->
                  let fams = List.map (factor_family fs placement ~off ~binders) axis in
                  if List.for_all Option.is_some fams then begin
                    let fams = List.map Option.get fams in
                    let names =
                      List.sort_uniq compare
                        (List.map (fun (f : Code_layout.family) -> f.Code_layout.name) fams)
                    in
                    match names with
                    | [ _ ] -> (
                        let fam = List.hd fams in
                        let shape = Rotation_synthesis.shape (List.map (fun (f : pfactor) -> f.kind) axis) in
                        let codes = Rotation_synthesis.codes neg in
                        let k = (shape, fam.Code_layout.name) in
                        match List.assoc_opt k !need with
                        | Some (_, old) ->
                            need :=
                              List.map
                                (fun (k', v) ->
                                  if k' = k then (k', (fam, List.sort_uniq compare (old @ codes))) else (k', v))
                                !need
                        | None -> need := !need @ [ (k, (fam, codes)) ])
                    | _ ->
                        raise
                          (Refused
                             (Printf.sprintf
                                "rotation synthesis under a layout: a synthesized rotation in %s has its \
                                 axis over the families %s; %s"
                                (D.describe_context ctx) (String.concat ", " names)
                                "the items of its word address the wires of one family, so the axis must lie \
                                 in one family"))
                  end)
                (rotations body)))
        bodies;
      let log = ref [] in
      let say fmt = Printf.ksprintf (fun s -> log := s :: !log) fmt in
      let copies_of (g : gadget) =
        List.concat_map
          (fun ((shape, fname), ((fam : Code_layout.family), codes)) ->
            List.filter_map
              (fun code ->
                if Rotation_synthesis.item_name shape code <> g.gname then None
                else begin
                  let name = Rotation_synthesis.family_item_name shape code fname in
                  if List.mem name declared then
                    raise
                      (Refused
                         (Printf.sprintf
                            "rotation synthesis under a layout: the source already declares a gadget named \
                             `%s`"
                            name));
                  family_local := (name, fam) :: !family_local;
                  Code_layout.clone_origin :=
                    (name, Code_layout.origin_of g.gname) :: !Code_layout.clone_origin;
                  say "synthesis item %s is needed in %s: copy %s (its wires local to %s)" g.gname fname name
                    fname;
                  Some { g with gname = name }
                end)
              codes)
          !need
      in
      let gadgets =
        List.concat_map
          (fun g ->
            if List.mem g.gname items then begin
              let copies = copies_of g in
              say "synthesis item %s is called only through its copies and is dropped" g.gname;
              copies
            end
            else [ g ])
          gs
      in
      ({ file with gadgets }, List.rev !log)
    end

let apply (fs : Code_layout.t) (file : qppm_file) : qppm_file * string list =
  Code_layout.clone_origin := !Code_layout.pre_clone_origin;
  family_local := [];
  last_log := [];
  let log = ref [] in
  let say fmt = Printf.ksprintf (fun s -> log := s :: !log) fmt in
  let rec round n (file : qppm_file) =
    if n = 0 then (file, None)
    else
      let gs = file.gadgets in
      let facts = !Code_layout.facts
      and requires_source = !Code_layout.requires_source
      and site_facts = !Code_layout.site_facts
      and clone_origin = !Code_layout.clone_origin in
      let placements = Compile_profile.stage "clone-round-assign" (fun () -> D.assign fs gs file.prog_body) in
      let prepared =
        { source = file; layout = fs; facts; requires_source; site_facts; clone_origin; placements }
      in
      let tb = D.table gs in
      let contexts =
        (match file.prog_body with Some b -> [ (None, D.events (Lower_desugar.desugar b)) ] | None -> [])
        @ List.map (fun g -> (Some g.gname, D.events (Lower_desugar.desugar g.gbody))) gs
      in
      let contexts = D.reachable_contexts tb file.prog_body contexts in
      (* the families each gadget is needed in, in order of first need *)
      let demand : (string, Code_layout.family list) Hashtbl.t = Hashtbl.create 16 in
      Compile_profile.stage "clone-round-demand" (fun () ->
          List.iter
            (fun (ctx, evs) ->
              List.iter
                (function
                  | D.Site (h, actuals, off, binders)
                    when Hashtbl.mem tb.D.gadgets h
                         &&
                         match placements h with
                         | D.Global | D.Refused _ -> true
                         | D.Placed _ | D.Free -> false -> (
                      (* Only these callee modes can enter [to_clone] below. Placements
               stay fixed during this scan; retain their sites in source order. *)
                      match
                        Compile_profile.stage
                          (Printf.sprintf "clone-demand %s -> %s" (D.describe_context ctx) h)
                          (fun () -> site_family_of fs tb placements ctx ~callee:h ~actuals ~off ~binders)
                      with
                      | Some f ->
                          let old = Option.value ~default:[] (Hashtbl.find_opt demand h) in
                          if
                            not
                              (List.exists (fun (g : Code_layout.family) -> g.name = f.Code_layout.name) old)
                          then Hashtbl.replace demand h (old @ [ f ])
                      | None -> ())
                  | _ -> ())
                evs)
            contexts);
      let to_clone =
        List.filter_map
          (fun g ->
            match (placements g.gname, Hashtbl.find_opt demand g.gname) with
            | D.Refused _, Some (_ :: _ :: _ as fams) -> Some (g, fams)
            | D.Global, Some (_ :: _ :: _ as fams) when not (D.resolves_by_itself fs tb g.gname) ->
                Some (g, fams)
            | _ -> None)
          gs
      in
      if to_clone = [] then (file, Some prepared)
      else begin
        let names = ref (List.map (fun g -> g.gname) gs) in
        let fresh base =
          let rec go k =
            let c = if k = 0 then base else Printf.sprintf "%s_%d" base k in
            if List.mem c !names then go (k + 1) else c
          in
          go 0
        in
        (* (source, family) -> copy: a copy of the same source for the same family is reused *)
        let clones : (string * string, string) Hashtbl.t = Hashtbl.create 16 in
        let made = ref [] in
        List.iter
          (fun (g, fams) ->
            List.iter
              (fun (f : Code_layout.family) ->
                let wanted = g.gname ^ "__" ^ f.name in
                let reusable =
                  List.exists
                    (fun (h : gadget) ->
                      h.gname = wanted && Code_layout.origin_of h.gname = Code_layout.origin_of g.gname)
                    gs
                in
                if reusable then Hashtbl.replace clones (g.gname, f.name) wanted
                else begin
                  let name = fresh wanted in
                  names := name :: !names;
                  Hashtbl.replace clones (g.gname, f.name) name;
                  made := { g with gname = name } :: !made;
                  Code_layout.clone_origin :=
                    (name, Code_layout.origin_of g.gname) :: !Code_layout.clone_origin;
                  say "gadget %s is needed in %s: copy %s" g.gname
                    (String.concat ", " (List.map (fun (f : Code_layout.family) -> f.name) fams))
                    name
                end)
              fams)
          to_clone;
        let cloned_sources = List.map (fun (g, _) -> g.gname) to_clone in
        let pick ctx callee actuals off binders =
          if not (List.mem callee cloned_sources) then None
          else
            match site_family_of fs tb placements ctx ~callee ~actuals ~off ~binders with
            | Some f -> Hashtbl.find_opt clones (callee, f.Code_layout.name)
            | None -> None
        in
        (* the existing bodies are rewritten under the placements they have now; the fresh copies are
         rewritten in the next round, under their own *)
        let rewrite_unit ctx body =
          let d = Lower_desugar.desugar body in
          let r = rewrite_body (pick ctx) d in
          if r = d then body else r
        in
        let gadgets = List.map (fun g -> { g with gbody = rewrite_unit (Some g.gname) g.gbody }) gs in
        let prog_body = Option.map (rewrite_unit None) file.prog_body in
        let file' = { file with gadgets = gadgets @ List.rev !made; prog_body } in
        (* a source no call refers to any more is dropped *)
        let used = Hashtbl.create 16 in
        let rec calls p =
          match p with
          | App (a, b) | Ite (_, a, b) ->
              calls a;
              calls b
          | ForRange (_, _, _, b)
          | ForRangeH (_, _, _, b)
          | ForRangeDown (_, _, b)
          | Cond (_, b)
          | CondNot (_, b)
          | Embed (_, b) ->
              calls b
          | Call (g, _, _) -> Hashtbl.replace used g ()
          | _ -> ()
        in
        List.iter (fun g -> calls g.gbody) file'.gadgets;
        Option.iter calls file'.prog_body;
        let dropped = List.filter (fun n -> not (Hashtbl.mem used n)) cloned_sources in
        List.iter (fun n -> say "source %s is no longer called and is dropped" n) dropped;
        let file' =
          { file' with gadgets = List.filter (fun g -> not (List.mem g.gname dropped)) file'.gadgets }
        in
        round (n - 1) file'
      end
  in
  let file', prepared =
    try round max_rounds file
    with _ ->
      Code_layout.clone_origin := !Code_layout.pre_clone_origin;
      log := [];
      (file, None)
  in
  (* the synthesis items, after the call sites have their copies (a `Refused` propagates) *)
  let file', synth_log = synth_items ?prepared fs file' in
  last_log := List.rev !log @ synth_log;
  (file', !last_log)
