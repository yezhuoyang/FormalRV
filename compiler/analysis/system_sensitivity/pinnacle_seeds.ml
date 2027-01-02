(* Pinnacle: the seeds declared by a code, as providers of its logical operators. *)

open Formalrv_compile
module A = Surgery_algebra
module C = Pinnacle_code
open Pinnacle_pauli

(* Serialize a checked sparse seed through the production surgery declarations.
   Only an exact positive declared X/Z row is admitted here: a representative
   equal merely modulo parent stabilizers needs a different gives certificate. *)
let declared_seed_provider ~name family ~axis ~logical =
  let open Qec_ast in
  if axis = Qppm_ast.Y then invalid_arg "Pinnacle seed provider requires one X/Z row";
  let t = make family (Code.uniform (A.code_pauli axis) [ logical ]) in
  check t;
  let g = t.gadget and code = t.gadget.code in
  if
    List.length t.components <> 1
    || g.seed.negative
    || not (A.equal (A.of_oper code.n g.seed) (A.product_of_rows code.n code [ (axis, logical) ]))
  then invalid_arg "Pinnacle seed provider requires an exact positive declared row";
  let edges = List.length g.edges in
  let news =
    List.map
      (fun (op : Code.oper) ->
        let data, anc = List.partition (fun (q, _) -> q < code.n) op.sites in
        let site =
          match data with
          | [ (q, p) ] ->
              Some ((match p with Code.PX -> Qppm_ast.X | Code.PY -> Qppm_ast.Y | Code.PZ -> Qppm_ast.Z), q)
          | _ -> invalid_arg "Pinnacle seed provider needs one data letter per vertex"
        in
        let anc =
          List.map
            (fun (q, p) ->
              if p <> Code.PX then invalid_arg "Pinnacle seed vertex has a non-X edge";
              q - code.n)
            anc
        in
        PrNew (op.negative, site, anc))
      g.vertex_checks
  in
  let deforms =
    List.mapi
      (fun i (op : Code.oper) ->
        List.filter_map
          (fun (q, p) ->
            if q < code.n then None
            else begin
              if p <> Code.PZ then invalid_arg "Pinnacle parent deformation has a non-Z edge";
              Some (PrDeform (i, q - code.n))
            end)
          op.sites)
      g.parent_checks
    |> List.concat
  in
  let frame = C.split_frame g in
  let bys =
    List.map2
      (fun row mask ->
        let coordinates = C.logical_coordinates code (oper_of_pauli code.n row) in
        let ops =
          List.init (2 * code.k) Fun.id
          |> List.filter_map (fun j ->
                 if coordinates land (1 lsl j) = 0 then None
                 else Some ((if j < code.k then Qppm_ast.X else Qppm_ast.Z), j mod code.k))
        in
        PrBy (ops, mask))
      frame.preserved frame.readout_masks
  in
  let part =
    {
      pname = name;
      pcode = code.name;
      psites = Array.length g.vertices;
      pancilla = edges;
      pcokernel = List.length g.gauge_checks;
      pfamily = None;
      prows =
        [ PrInit (0, edges) ]
        @ news @ deforms
        @ [ PrGives (0, false, [ (axis, logical) ], List.init (List.length news) Fun.id, []) ]
        @ bys
        @ [ PrRead (0, edges) ];
    }
  in
  let system =
    {
      sname = name ^ "Sys";
      smeasures = 1;
      sbridges = 0;
      sfamily = None;
      srows = [ SrSlot (0, 1, name); SrProduct (0, [ (0, 0) ]) ];
    }
  in
  ignore (Surgery_parts.check_part [ code ] part);
  ({ Surgery_generator.part; system }, g)

let declared_seed_catalog ?blocks family =
  let code = packed_code ~blocks:1 family in
  let blocks =
    match blocks with
    | None -> [ code ]
    | Some blocks when List.exists (( = ) code) blocks -> blocks
    | Some _ -> invalid_arg "Pinnacle provider catalog omits its exact code"
  in
  let providers =
    List.concat_map
      (fun axis ->
        List.init code.k (fun logical ->
            let name = Printf.sprintf "%sSeed%s%d" code.name (Qppm_ast.pkind_pretty axis) logical in
            fst (declared_seed_provider ~name family ~axis ~logical)))
      [ Qppm_ast.X; Qppm_ast.Z ]
  in
  let declarations =
    List.concat_map
      (fun (w : Surgery_generator.window) -> [ Qec_ast.SPart w.part; Qec_ast.SSystem w.system ])
      providers
  in
  let text = C.checked_catalog ~surgery:declarations blocks in
  (text, providers)

(* Two distinct slots of the same published code, each carrying one exact
   positive seed row. The packed graph is only an algebra view: the serialized
   catalog keeps the two original code slots and does not supply placement or
   adjacency. Its matching edges are the existing paper construction, not the
   generic system generator's choice of bridges. The multi-slot cycle protocol
   still needs separate production admission and lowering support. These SrBy
   witnesses span the full packed centralizer and overlap the parts' PrBy rows;
   executing both collections in the legacy split path is not evidence for the
   graph recovery. This builder is not added to the ordinary provider catalog. *)
let declared_seed_pair_provider ~name family ~left:(la, li) ~right:(ra, ri) =
  let open Qec_ast in
  let lw, lg = declared_seed_provider ~name:(name ^ "Slot0") family ~axis:la ~logical:li
  and rw, rg = declared_seed_provider ~name:(name ^ "Slot1") family ~axis:ra ~logical:ri in
  let code = lg.code and width = Array.length lg.vertices in
  if rg.code <> code || Array.length rg.vertices <> width then
    invalid_arg "Pinnacle seed pair needs equal-width parts of the same code";
  let t =
    make_packed ~blocks:2 family
      { Code.negative = false; sites = [ (li, A.code_pauli la); (code.k + ri, A.code_pauli ra) ] }
  in
  check t;
  let g = t.gadget and le = List.length lg.edges and re = List.length rg.edges in
  let matching = List.init width (fun v -> (v, width + v)) in
  if
    List.length t.components <> 2
    || g.vertices <> Array.append lg.vertices (Array.map (( + ) code.n) rg.vertices)
    || g.edges <> lg.edges @ List.map (fun (a, b) -> (width + a, width + b)) rg.edges @ matching
  then invalid_arg "Pinnacle seed pair differs from the checked two-component matching";
  let frame = C.split_frame g in
  C.check_split_frame g frame;
  let bys =
    List.map2
      (fun row mask ->
        let physical = oper_of_pauli g.code.n row in
        let ops =
          List.init 2 (fun slot ->
              let local =
                {
                  physical with
                  sites =
                    List.filter_map
                      (fun (q, p) -> if q / code.n = slot then Some (q mod code.n, p) else None)
                      physical.sites;
                }
              in
              let coordinates = C.logical_coordinates code local in
              List.init (2 * code.k) Fun.id
              |> List.filter_map (fun j ->
                     if coordinates land (1 lsl j) = 0 then None
                     else Some (slot, (if j < code.k then Qppm_ast.X else Qppm_ast.Z), j mod code.k)))
          |> List.concat
        in
        let bits =
          List.map
            (fun edge ->
              if edge < le then SbAnc (0, edge)
              else if edge < le + re then SbAnc (1, edge - le)
              else SbBridge (edge - le - re))
            mask
        in
        SrBy (ops, bits))
      frame.preserved frame.readout_masks
  in
  let parts = [ lw.part; rw.part ] in
  let bsystem =
    {
      sname = name ^ "Sys";
      smeasures = 1;
      sbridges = width;
      sfamily = None;
      srows =
        [ SrSlot (0, 1, lw.part.pname); SrSlot (1, 2, rw.part.pname); SrProduct (0, [ (0, 0); (1, 0) ]) ]
        @ List.init width (fun v -> SrBridge (v, [ (0, v); (1, v) ]))
        @ bys;
    }
  in
  let views = List.map (fun p -> (p.pname, Surgery_parts.check_part [ code ] p)) parts in
  ignore (Surgery_system.check_system views bsystem);
  (* Reuse the ordinary serializer and declarations reader; never publish the
     packed algebra code as a replacement for the two participating slots. *)
  ignore (C.checked_catalog ~surgery:(List.map (fun p -> SPart p) parts @ [ SSystem bsystem ]) [ code ]);
  ({ Surgery_system_generator.parts; bsystem }, g)
