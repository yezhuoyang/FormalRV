(* Cloning by family (owner decision 2026-10-04; docs/design/YOKED_COLD_STORAGE_PROPOSAL.md section 5).

   A gadget placed in a family is family-monomorphic (`Data_footprint`): its operands name that
   family.  A gadget that two families need (a shared adder called on a register in Hot1 and on one
   in Hot2, with the cold family between them) is refused.  This QPPM -> QPPM pass makes one copy of
   the gadget per family that needs it, and sends each call site to the copy of its own family:

     gadget g(ps): body      ==>      gadget g__F1(ps): body    gadget g__F2(ps): body
     g(args) @ ...  in F1    ==>      g__F1(args) @ ...

   Copies of copies follow: a clone placed in F calls its callees in F, so a callee needed in two
   families is cloned in turn (a fixed point, each round placing the gadgets by `Data_footprint.assign`).

   WHEN.  Only a gadget `assign` refuses, or leaves Global although its operands cannot place themselves,
   AND whose call sites lie in two or more families, is cloned.
   A gadget with one family, or whose operands each place themselves (a Global gadget), is untouched,
   and a program without such a gadget comes back physically unchanged: the output is byte-identical
   to what it was.  A call site whose footprint straddles two families has no family; it keeps the
   source gadget, which the layout still refuses.

   WHAT A COPY IS.  The same parameters and the same body under a new name `NAME__FAMILY` (letters,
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
  | _ ->
      match Hashtbl.find_opt tb.D.gadgets callee with
      | None -> None
      | Some g ->
          if List.length g.gparams <> List.length actuals then None else
          match D.footprint tb callee with
          | D.Known (_ :: _ as ts) ->
              (match Code_layout.with_facts
                       (D.site_facts ctx ~callee ~formals:g.gparams ~actuals)
                       (fun () -> D.site_family fs ~callee ~formals:g.gparams ts ~actuals ~off ~binders) with
               | Ok f -> Some f
               | Error _ -> None)
          | _ -> None

(* Rewrite the calls of a (desugared) body: [pick callee actuals off binders] is the new name. *)
let rewrite_body pick (body : ast) : ast =
  let rec walk off binders p = match p with
    | App (a, b) -> App (walk off binders a, walk off binders b)
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        (match of_gexpr lo, of_gexpr hi with
         | lo', hi' -> ForRange (v, lo, hi, walk off ((v, lo', hi') :: binders) b)
         | exception Refused _ -> p)
    | ForRangeDown (v, hi, b) ->
        (match of_gexpr hi with
         | hi' -> ForRangeDown (v, hi, walk off ((v, Lit 0, hi') :: binders) b)
         | exception Refused _ -> p)
    | Ite (c, a, b) -> Ite (c, walk off binders a, walk off binders b)
    | Cond (c, b) -> Cond (c, walk off binders b)
    | Embed (e, b) ->
        (match of_gexpr e with
         | e' -> Embed (e, walk (fold (Add (off, e'))) binders b)
         | exception Refused _ -> p)
    | Call (g, args, MapId) ->
        (match List.map of_gexpr args with
         | actuals -> (match pick g actuals off binders with Some g' -> Call (g', args, MapId) | None -> p)
         | exception Refused _ -> p)
    | _ -> p in
  walk (Lit 0) [] body

let apply (fs : Code_layout.t) (file : qppm_file) : qppm_file * string list =
  Code_layout.clone_origin := [];
  last_log := [];
  let log = ref [] in
  let say fmt = Printf.ksprintf (fun s -> log := s :: !log) fmt in
  let rec round n (file : qppm_file) =
    if n = 0 then file else
    let gs = file.gadgets in
    let placements = D.assign fs gs file.prog_body in
    let tb = D.table gs in
    let contexts =
      (match file.prog_body with Some b -> [ (None, D.events (Lower_desugar.desugar b)) ] | None -> []) @
      List.map (fun g -> (Some g.gname, D.events (Lower_desugar.desugar g.gbody))) gs in
    let contexts = D.reachable_contexts tb file.prog_body contexts in
    (* the families each gadget is needed in, in order of first need *)
    let demand : (string, Code_layout.family list) Hashtbl.t = Hashtbl.create 16 in
    List.iter (fun (ctx, evs) ->
      List.iter (function
        | D.Site (h, actuals, off, binders) when Hashtbl.mem tb.D.gadgets h ->
            (match site_family_of fs tb placements ctx ~callee:h ~actuals ~off ~binders with
             | Some f ->
                 let old = Option.value ~default:[] (Hashtbl.find_opt demand h) in
                 if not (List.exists (fun (g : Code_layout.family) -> g.name = f.Code_layout.name) old) then
                   Hashtbl.replace demand h (old @ [ f ])
             | None -> ())
        | _ -> ()) evs) contexts;
    let to_clone = List.filter_map (fun g ->
      match placements g.gname, Hashtbl.find_opt demand g.gname with
      | D.Refused _, Some (_ :: _ :: _ as fams) -> Some (g, fams)
      | D.Global, Some (_ :: _ :: _ as fams) when not (D.resolves_by_itself fs tb g.gname) -> Some (g, fams)
      | _ -> None) gs in
    if to_clone = [] then file else begin
      let names = ref (List.map (fun g -> g.gname) gs) in
      let fresh base =
        let rec go k = let c = if k = 0 then base else Printf.sprintf "%s_%d" base k in
          if List.mem c !names then go (k + 1) else c in
        go 0 in
      (* (source, family) -> copy: a copy of the same source for the same family is reused *)
      let clones : (string * string, string) Hashtbl.t = Hashtbl.create 16 in
      let made = ref [] in
      List.iter (fun (g, fams) ->
        List.iter (fun (f : Code_layout.family) ->
          let wanted = g.gname ^ "__" ^ f.name in
          let reusable = List.exists (fun (h : gadget) ->
            h.gname = wanted && Code_layout.origin_of h.gname = Code_layout.origin_of g.gname) gs in
          if reusable then Hashtbl.replace clones (g.gname, f.name) wanted
          else begin
            let name = fresh wanted in
            names := name :: !names;
            Hashtbl.replace clones (g.gname, f.name) name;
            made := { g with gname = name } :: !made;
            Code_layout.clone_origin := (name, Code_layout.origin_of g.gname) :: !Code_layout.clone_origin;
            say "gadget %s is needed in %s: copy %s" g.gname
              (String.concat ", " (List.map (fun (f : Code_layout.family) -> f.name) fams)) name
          end) fams) to_clone;
      let cloned_sources = List.map (fun (g, _) -> g.gname) to_clone in
      let pick ctx callee actuals off binders =
        if not (List.mem callee cloned_sources) then None else
        match site_family_of fs tb placements ctx ~callee ~actuals ~off ~binders with
        | Some f -> Hashtbl.find_opt clones (callee, f.Code_layout.name)
        | None -> None in
      (* the existing bodies are rewritten under the placements they have now; the fresh copies are
         rewritten in the next round, under their own *)
      let rewrite_unit ctx body =
        let d = Lower_desugar.desugar body in
        let r = rewrite_body (pick ctx) d in
        if r = d then body else r in
      let gadgets = List.map (fun g -> { g with gbody = rewrite_unit (Some g.gname) g.gbody }) gs in
      let prog_body = Option.map (rewrite_unit None) file.prog_body in
      let file' = { file with gadgets = gadgets @ List.rev !made; prog_body } in
      (* a source no call refers to any more is dropped *)
      let used = Hashtbl.create 16 in
      let rec calls p = match p with
        | App (a, b) | Ite (_, a, b) -> calls a; calls b
        | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | Embed (_, b) -> calls b
        | Call (g, _, _) -> Hashtbl.replace used g ()
        | _ -> () in
      List.iter (fun g -> calls g.gbody) file'.gadgets;
      Option.iter calls file'.prog_body;
      let dropped = List.filter (fun n -> not (Hashtbl.mem used n)) cloned_sources in
      List.iter (fun n -> say "source %s is no longer called and is dropped" n) dropped;
      let file' = { file' with gadgets = List.filter (fun g -> not (List.mem g.gname dropped)) file'.gadgets } in
      round (n - 1) file' end in
  let file' = try round max_rounds file with _ -> Code_layout.clone_origin := []; log := []; file in
  last_log := List.rev !log;
  (file', !last_log)
