(* The .sysprog tree, a whole listing as text. *)

open Gexpr
open Sys_ast
open Sys_lines
open Sys_census

(* Rendering owns the normalization cache. Scope exit, including a refused
   arithmetic expression, restores the caller's previous cache setting. *)
let with_render_cache run =
  let previous = !render_normalizer in
  let previous_printer = !render_printer in
  (* An installed normaliser (the canonical pass, `Canon_emit.enable`) is kept: it memoises
     on its own, and replacing it here would silently print the default spelling for every
     .sysprog while the flag claims otherwise.  Only the absent case gets the cached `norm`. *)
  render_normalizer := Some (match previous with Some f -> f | None -> shared_normalizer ());
  render_printer := Some (shared_printer ());
  Fun.protect
    ~finally:(fun () ->
      render_normalizer := previous;
      render_printer := previous_printer)
    (fun () -> with_fold_cache (fun () -> with_physical_fold_cache (fun () -> run ())))

let render_with_current_cache ?entrypoint ?(relative_gadgets = []) ?layout (f : sys_file) : string =
  let b = Buffer.create 65536 in
  let add s =
    Buffer.add_string b s;
    Buffer.add_char b '\n'
  in
  (* a layout: the machine input before everything else *)
  (match layout with Some l -> List.iter add l.machine_input | None -> ());
  (* the machine header first - `isBodyLine` skips `#` lines, so it sits outside the
     round-trip text comparison and inside every check that reads a machine parameter *)
  List.iter add f.mhdr;
  add (counts_pretty (count_file f));
  (* after `resource`, before `params` -- the position primer.sysprog already uses *)
  if layout = None then List.iter add f.mblock;
  (* The machine, then the claim.  `ParallelExtraction_d3.sysprog` (hand-written)
     happens to carry the two the other way round; `QParamSpecSys.Check` finds each by
     `parseBlockKV "machine"` / `parseBlockKV "spec"`, which scans for the line and does
     not care about order, so this fixes one order for everything the compiler emits:
     what the hardware is, then what the listing claims of it. *)
  if layout = None then List.iter add f.sblock;
  (* **The listing declares every name it uses, not just the ones the source
     declared.**  `f.params` is the `.qppm`'s own `params` line, carried down
     verbatim — and it is incomplete.  `dim`, the program's data width, appears
     throughout the body of `GE2021.sysprog` and of `CainXu2026`
     (`idle_extract patches=dim + 2 - 3`, every syndrome-band index) and is on
     neither `params` line.

     That is not cosmetic: `QParamSys/Parser.lean` refuses a `witness` that binds
     a name no `params` line declares, so `dim` could not be bound at all — and
     `SysFile.env` sends an unbound name to 0, which silently prices every
     `idle_extract` at a width of `0 + 2 - 3 = 0` patches and every syndrome band at
     the wrong offset.  A parameter the artifact uses and does not declare is a
     parameter no reader can supply and every reader silently gets wrong.

     So the line is derived from the emitted text: declared names first, in the
     source's order, then every other free name in first-appearance order.  A gadget's
     formals and a loop's binder are bound and are excluded; what is left is exactly
     what a `witness` must supply. *)
  let free_names (f : sys_file) : string list * (string, unit) Hashtbl.t * (string, unit) Hashtbl.t =
    let seen = Hashtbl.create 64 and order = ref [] in
    let tables : (string, unit) Hashtbl.t = Hashtbl.create 8 in
    let binders : (string, unit) Hashtbl.t = Hashtbl.create 32 in
    let note bound v =
      if (not (List.mem v bound)) && not (Hashtbl.mem seen v) then begin
        Hashtbl.replace seen v ();
        order := v :: !order
      end
    in
    (* Cache names required by the immutable expression, then apply lexical
       binding at each use. Shared clocks can occur under many different loop
       scopes; revisiting their entire DAG for every scope is unnecessary. *)
    (* Pure ordered-name summaries can be recomputed after eviction. Retaining
       a bounded collision chain avoids rescanning many related clock nodes. *)
    let module NameNodes = Gexpr.BoundedIndexMemo in
    let visited = NameNodes.create 128 in
    let ordered_union left right = left @ List.filter (fun name -> not (List.mem name left)) right in
    let rec required expression =
      match NameNodes.find_opt visited expression with
      | Some names -> names
      | None ->
          let names =
            match expression with
            | Lit _ -> ([], [])
            | Var v -> ([ v ], [])
            (* A table name is not a scalar parameter.  `idx_eval` resolves `Arr (nm, e)`
         through `env "nm[k]"`, so binding `nm` itself in a `witness` would do
         nothing at all.  Recorded separately, never emitted as a param. *)
            | Arr (nm, e) | TableMax (nm, e) ->
                let scalars, references = required e in
                (scalars, ordered_union [ nm ] references)
            | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
                let av, at = required a and bv, bt = required b in
                (ordered_union av bv, ordered_union at bt)
            (* A sum's binder is bound in its body only. *)
            | Sum (w, n, b) ->
                let nv, nt = required n and bv, bt = required b in
                (ordered_union nv (List.filter (fun x -> x <> w) bv), ordered_union nt bt)
            | IfLt _ | RecBand _ -> Gexpr.no_index_image expression
          in
          NameNodes.add visited expression names;
          names
    in
    let ge bound expression =
      let scalars, references = required expression in
      List.iter (note bound) scalars;
      List.iter (fun name -> Hashtbl.replace tables name ()) references
    in
    let gk bound = function
      | Gate1q _ | Gate2q _ | Measure _ | Route | RequestMagic _ | PauliFrameUpdate | PauliFrameTable
      | Premise _ ->
          ()
      | DecodeSyndrome r -> ge bound r
      | DecodeSyndromeInput (r, input) ->
          ge bound r;
          ge bound input
      | DecodeSyndromeStreamed (r, bits, window) ->
          ge bound r;
          ge bound bits;
          ge bound window
      | IdleExtract (a, b) ->
          ge bound a;
          ge bound b
      | RequestAncilla n | ReleaseAncilla n -> ge bound n
      | PpmRotate r ->
          ge bound r.pexp;
          ge bound r.pmagic;
          ge bound r.prounds;
          ge bound r.pbits
      | ParityRecord (v, n, m, bd, bits) ->
          ge bound n;
          ge bound bits;
          List.iter (ge (v :: bound)) (m :: List.concat_map (fun b -> [ b.rbase; b.rlen ]) bd)
    in
    let gop bound (o : op) =
      gk bound o.kind;
      ge bound o.at;
      List.iter
        (fun (x : site) ->
          ge bound x.sidx;
          Option.iter (ge bound) x.shi)
        (o.sites @ o.work @ o.consumes);
      List.iter
        (fun (b : rec_band) ->
          ge bound b.rbase;
          ge bound b.rlen)
        (o.writes @ o.reads)
    in
    let rec gp bound = function
      | Skip -> ()
      | Op o -> gop bound o
      | Seq (a, b) ->
          gp bound a;
          gp bound b
      | ForRange (v, lo, hi, per, b) ->
          (* The bounds and the period are in the enclosing scope; only the body
             sees the binder. *)
          Hashtbl.replace binders v ();
          ge bound lo;
          ge bound hi;
          ge (v :: bound) per;
          gp (v :: bound) b
      | Guard (bs, b) | GuardNot (bs, b) ->
          List.iter
            (fun (x : rec_band) ->
              ge bound x.rbase;
              ge bound x.rlen)
            bs;
          gp bound b
      | Case (sel, arms) ->
          ge bound sel;
          List.iter (fun (_, b) -> gp bound b) arms
      | Call (_, args, at) ->
          List.iter (ge bound) args;
          ge bound at
    in
    let gt bound (t : totals) =
      ge bound t.t_data;
      ge bound t.t_anc;
      ge bound t.t_c;
      ge bound t.t_syn
    in
    List.iter
      (fun (g : gadget) ->
        NameNodes.clear visited;
        let b = g.gformals in
        Compile_profile.stage ("SysProg free names " ^ g.gname) (fun () ->
            gt b g.gtotals;
            ge b g.gspan;
            gp b g.gbody))
      f.gadgets;
    NameNodes.clear visited;
    gt [] f.ftotals;
    gp [] f.body;
    (List.rev !order, tables, binders)
  in
  let free, tables, binders = Compile_profile.stage "SysProg free names" (fun () -> free_names f) in
  let extra = List.filter (fun v -> not (List.mem v f.params)) free in
  (* **A name that is a loop binder somewhere and free somewhere else has
     escaped its loop, and it is a defect, not a parameter.**  Putting
     such a name on the `params` line would let a `witness` bind it, papering over
     the escape with a number nobody derived.  They are reported instead. *)
  let escaped = List.filter (fun v -> Hashtbl.mem binders v) extra in
  let extra = List.filter (fun v -> not (Hashtbl.mem binders v)) extra in
  (* **A `rv_`-prefixed name is a compiler sentinel, not a parameter, and putting
     it on the `params` line would invite exactly the claim it exists to refuse.**
     `rv_datawidth` means "the ambient data width, which this file does not state":
     a library declares no `program[q: ...]`, so the width its gadgets run on is not
     in the file, and a reserved symbol lets the bound check skip it rather than
     pretend to verify it.  An artifact that did
     witness it would ground the compiler's sentinel at its own number and turn
     "unstated" into a claim.  Listing it as a parameter is how a `witness` would
     come to do that.
     `Qec_shift.reserved_prefix` is refused in source by `Qppm_parse`, so no genuine
     artifact parameter can ever be caught by this filter. *)
  let is_reserved v =
    String.length v >= String.length Qec_shift.reserved_prefix
    && String.sub v 0 (String.length Qec_shift.reserved_prefix) = Qec_shift.reserved_prefix
  in
  let sentinels = List.filter is_reserved extra in
  let extra = List.filter (fun v -> not (is_reserved v)) extra in
  if extra <> [] then invalid_arg ("undeclared system parameters: " ^ String.concat ", " extra);
  if escaped <> [] then invalid_arg ("escaped system loop binders: " ^ String.concat ", " escaped);
  let all_params = f.params in
  if all_params <> [] then add ("params  " ^ String.concat ", " all_params);
  (* The two kinds of name no `witness` can supply, carried in the artifact.
     An absent obligation and a satisfied one must not look the same, and a reader
     who prices this listing needs to know which of its numbers cannot be grounded. *)
  let tbl = Hashtbl.fold (fun k () acc -> k :: acc) tables [] |> List.sort compare in
  let listed, tbl = List.partition (Hashtbl.mem listing_tables) tbl in
  List.iter
    (fun name ->
      add
        (Printf.sprintf "table %s = [%s]" name
           (String.concat ", " (List.map string_of_int (Array.to_list (Hashtbl.find listing_tables name))))))
    listed;
  List.iter
    (fun line ->
      match String.split_on_char ' ' line with
      | _ :: _ :: pop :: _
        when String.length pop > 4 && List.mem (String.sub pop 4 (String.length pop - 4)) listed ->
          add line
      | _ -> ())
    !certificates;
  if tbl <> [] then
    Printf.eprintf "System artifact contains unbindable table reads: %s\n" (String.concat ", " tbl);
  if escaped <> [] then
    Printf.eprintf "System artifact contains loop binders outside their loop: %s\n"
      (String.concat ", " escaped);
  if sentinels <> [] then
    Printf.eprintf "System artifact contains unresolved compiler quantities: %s\n"
      (String.concat ", " sentinels);
  if f.witness <> [] then
    add ("witness " ^ String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) f.witness));
  (* a layout: the specs of no gadget, each its own block *)
  (match layout with
  | Some l ->
      List.iter
        (fun spec ->
          add "";
          add spec)
        l.before
  | None -> ());
  List.iter
    (* Similar clocks from earlier gadgets otherwise remain in physical-key
       caches and create long collision chains. Each definition owns its cache;
       the exact normalization and printed expressions are unchanged. *)
    (fun (g : gadget) ->
      with_render_cache (fun () ->
          Compile_profile.stage ("SysProg render " ^ g.gname) (fun () ->
              (* a layout: the gadget's spec stands just before it, as its own block *)
              (match layout with
              | Some l -> (
                  match List.assoc_opt g.gname l.gadget_spec with
                  | Some spec ->
                      add "";
                      add spec
                  | None -> ())
              | None -> ());
              add "";
              (* The `.prog` shape: `gadget NAME[bounds](formals):`.  The bracket comes
         before the formals, as `Grover.prog` writes
         `gadget groverIterate[q: anc + n - 2](n, s, anc):`.  A suffix
         (`gadget f(x) uses c: 8, ...:`) is a different language and is also
         what every reader that inspects the end of a header line trips over. *)
              add
                (Printf.sprintf "gadget %s%s(%s) spans %s ns:" g.gname
                   (totals_pretty (gadget_totals_for_export g))
                   (String.concat ", " g.gformals)
                   (pp (fold_pr g.gspan)));
              List.iter add
                (prog_lines
                   ?relative:(List.assoc_opt g.gname relative_gadgets)
                   1
                   (gadget_body_for_export ~gadgets:f.gadgets g));
              if Sys.getenv_opt "FORMALRV_PROFILE" = Some "1" then
                Printf.eprintf "SysProg bytes through %s: %d\n%!" g.gname (Buffer.length b))))
    f.gadgets;
  (match layout with
  | Some l ->
      List.iter
        (fun spec ->
          add "";
          add spec)
        l.program_spec
  | None -> ());
  add "";
  (match entrypoint with
  | Some false ->
      add "# [rv] LIBRARY: source has no program entry point; skip is intentional.";
      add "# [rv] The program budget covers this empty body, not execution of the gadgets."
  | Some true -> add "# [rv] PROGRAM: lowered from the source program entry point."
  | None -> ());
  with_render_cache (fun () ->
      Compile_profile.stage "SysProg render program" (fun () ->
          add (Printf.sprintf "program%s:" (totals_pretty f.ftotals));
          List.iter add (prog_lines 1 f.body)));
  Artifact_io.without_comments (Buffer.contents b)

let render ?entrypoint ?(relative_gadgets = []) ?layout f =
  with_render_cache (fun () -> render_with_current_cache ?entrypoint ~relative_gadgets ?layout f)
