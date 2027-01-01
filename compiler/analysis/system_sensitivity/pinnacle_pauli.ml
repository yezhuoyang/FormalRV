(* Webster--Smith--Cohen (2511.15989v1), II.2.2: bridge the cyclic
   seed gadgets first, then merge same-site X pairs, Z pairs, and the
   remaining X/Z pair. Parallel edges and loops remain physical edges.
   The resulting ideal instrument is checked separately from distance,
   circuit fault tolerance, decoding, and the paper's timing claims. *)
open Formalrv_compile
module A = Surgery_algebra
module C = Pinnacle_code

type component = { sector : string; shift : int; gadget : C.seed_gadget }

type t = {
  family : Pinnacle.code;
  logical : Code.oper;
  components : component list;
  contraction : int array;
  gadget : C.seed_gadget;
}

let oper_of_pauli = A.oper_of_ps

let logical_target (code : Code.block) (logical : Code.oper) =
  let ops =
    List.map
      (fun (q, p) ->
        ((match p with Code.PX -> Qppm_ast.X | Code.PY -> Qppm_ast.Y | Code.PZ -> Qppm_ast.Z), q))
      logical.sites
  in
  let target = A.product_of_rows code.n code ops in
  if logical.negative then target.A.e <- (target.A.e + 2) land 3;
  target

let same_on_codespace (code : Code.block) left right =
  let delta = A.copy left in
  A.mul_into delta right;
  let row = oper_of_pauli code.n delta in
  let rank, positive = Code.symplectic_analysis code.n (row :: code.stabs) in
  positive && rank = code.n - code.k

(* Expensive expansion search is per published seed, not per logical
   product. A cyclic permutation transports the checked graph exactly. *)
let cache : (int * string, C.seed_gadget) Hashtbl.t = Hashtbl.create 12
let codes : (int, Code.block) Hashtbl.t = Hashtbl.create 3

let packed_code ~blocks c =
  if c <> Pinnacle.code c.Pinnacle.distance then invalid_arg "Pinnacle family differs from Table I";
  let base =
    match Hashtbl.find_opt codes c.distance with
    | Some b -> b
    | None ->
        let b = C.make c in
        Hashtbl.add codes c.distance b;
        b
  in
  let lift rows = List.init blocks (fun i -> List.map (C.shifted_operator (i * c.n)) rows) |> List.concat in
  if blocks = 1 then base
  else
    {
      base with
      name = base.name ^ "Packed" ^ string_of_int blocks;
      n = blocks * c.n;
      k = blocks * c.k;
      stabs = lift base.stabs;
      log_x = lift base.log_x;
      log_z = lift base.log_z;
    }

let shifted_gadget c code sector seed shift =
  let base =
    match Hashtbl.find_opt cache (c.Pinnacle.distance, sector) with
    | Some g -> g
    | None ->
        let g = C.make_seed_gadget c code seed in
        C.check_seed_gadget g;
        Hashtbl.add cache (c.distance, sector) g;
        g
  in
  let shifted = C.cyclic_shift c shift seed in
  let vertices, base_edges = C.seed_graph code shifted in
  let index = Hashtbl.create (Array.length vertices) in
  Array.iteri (fun v q -> Hashtbl.add index q v) vertices;
  let perm v =
    let q = base.vertices.(v) in
    Hashtbl.find index ((c.lift * (q / c.lift)) + (((q mod c.lift) + shift) mod c.lift))
  in
  let extra =
    List.map
      (fun (a, b) ->
        let a = perm a and b = perm b in
        (min a b, max a b))
      base.extra_edges
  in
  let g = C.gadget_from_edges code shifted vertices base_edges extra in
  C.check_gadget_algebra g;
  g

let select c (code : Code.block) logical =
  if List.exists (fun (q, _) -> q < 0 || q >= code.k) logical.Code.sites then
    invalid_arg "logical Pauli outside block";
  let canonical = A.of_oper code.Code.k logical in
  let seeds = Option.get (C.sparse_seeds c) and half = code.k / 2 in
  [
    ("XL", true, false, seeds.xl);
    ("ZL", false, false, seeds.zl);
    ("XR", true, true, seeds.xr);
    ("ZR", false, true, seeds.zr);
  ]
  |> List.filter_map (fun (sector, x_axis, right, seed) ->
         let bits = if x_axis then canonical.A.x else canonical.A.z in
         let mask =
           List.fold_left
             (fun m i -> if A.get bits (i + if right then half else 0) then m lor (1 lsl i) else m)
             0 (List.init half Fun.id)
         in
         match C.sector_representative c code ~x_axis ~right ~mask with
         | None -> None
         | Some (shift, _) -> Some { sector; shift; gadget = shifted_gadget c code sector seed shift })

let construct family (code : Code.block) logical (components : component list) =
  if components = [] then invalid_arg "identity Pauli needs no measurement gadget";
  let width = Array.length (List.hd components).gadget.vertices in
  let total = width * List.length components in
  let original =
    Array.of_list (List.concat_map (fun (c : component) -> Array.to_list c.gadget.vertex_data) components)
  in
  let origins = Array.map (fun (op : Code.oper) -> fst (List.hd op.sites)) original in
  let parents = Array.init total Fun.id in
  let rec root v = if parents.(v) = v then v else root parents.(v) in
  let join a b = parents.(root b) <- root a in
  (* Pair same-axis occurrences before merging the remaining X and Z. *)
  for q = 0 to code.n - 1 do
    let occurrences p =
      List.init total Fun.id |> List.filter (fun v -> Code.letter_at original.(v) q = Some p)
    in
    let rec pairs = function
      | a :: b :: rest ->
          join a b;
          pairs rest
      | rest -> rest
    in
    match (pairs (occurrences Code.PX), pairs (occurrences Code.PZ)) with [ a ], [ b ] -> join a b | _ -> ()
  done;
  let roots = List.init total Fun.id |> List.map root |> List.sort_uniq compare in
  let indices = Hashtbl.create (List.length roots) in
  List.iteri (fun i r -> Hashtbl.add indices r i) roots;
  let contraction = Array.init total (fun v -> Hashtbl.find indices (root v)) in
  let vertices = Array.of_list (List.map (fun r -> origins.(r)) roots) in
  let vertex_data =
    Array.init (Array.length vertices) (fun v ->
        let p = A.mk code.n in
        Array.iteri (fun j op -> if contraction.(j) = v then A.mul_into p (A.of_oper code.n op)) original;
        p.A.e <- A.popcount_and p.A.x p.A.z land 3;
        oper_of_pauli code.n p)
  in
  let uncontracted =
    List.mapi
      (fun i (c : component) -> List.map (fun (a, b) -> (a + (i * width), b + (i * width))) c.gadget.edges)
      components
    |> List.concat
  in
  let bridges =
    List.init
      (List.length components - 1)
      (fun i -> List.init width (fun v -> ((i * width) + v, ((i + 1) * width) + v)))
    |> List.concat
  in
  let edges = List.map (fun (a, b) -> (contraction.(a), contraction.(b))) (uncontracted @ bridges) in
  let edge_count = List.length edges in
  let base_edges =
    List.mapi
      (fun i (c : component) ->
        List.map
          (fun (j, (a, b)) -> (j, (contraction.((i * width) + a), contraction.((i * width) + b))))
          c.gadget.base_edges)
      components
    |> List.concat
  in
  let parent_checks =
    List.mapi
      (fun j (op : Code.oper) ->
        let offset = ref 0 in
        let added =
          List.concat_map
            (fun (c : component) ->
              let here = !offset in
              offset := here + List.length c.gadget.edges;
              List.mapi (fun e (check, _) -> (e, check)) c.gadget.base_edges
              |> List.filter_map (fun (e, check) ->
                     if j = check then Some (code.n + here + e, Code.PZ) else None))
            components
        in
        { op with sites = op.sites @ added })
      code.stabs
  in
  let incidence =
    List.init (Array.length vertices) (fun v ->
        A.bits_of edge_count
          (List.mapi (fun e (a, b) -> (e, a = v <> (b = v))) edges
          |> List.filter_map (fun (e, yes) -> if yes then Some e else None)))
  in
  let seed_product = A.mk code.n in
  Array.iter (fun op -> A.mul_into seed_product (A.of_oper code.n op)) vertex_data;
  let target = logical_target code logical in
  if not (same_on_codespace code seed_product target) then begin
    seed_product.A.e <- (seed_product.A.e + 2) land 3;
    if not (same_on_codespace code seed_product target) then failwith "cyclic seeds have wrong logical class";
    vertex_data.(0) <- { (vertex_data.(0)) with negative = not vertex_data.(0).negative }
  end;
  let seed = oper_of_pauli code.n seed_product in
  let vertex_checks =
    List.mapi
      (fun v row ->
        let op = vertex_data.(v) in
        { op with sites = op.sites @ List.map (fun e -> (code.n + e, Code.PX)) (A.ones edge_count row) })
      incidence
  in
  let gauge_checks =
    List.map
      (fun row -> Code.uniform Code.PZ (List.map (( + ) code.n) (A.ones edge_count row)))
      (A.null_space edge_count incidence)
  in
  let gadget =
    {
      C.code;
      seed;
      vertices;
      vertex_data;
      base_edges;
      extra_edges = [];
      edges;
      parent_checks;
      vertex_checks;
      gauge_checks;
      data_qubits = code.n + edge_count;
      physical_qubits =
        code.n + edge_count + List.length parent_checks + Array.length vertices + List.length gauge_checks;
    }
  in
  { family; logical; components; contraction; gadget }

(* Contiguous active blocks are packed in the paper's L-then-R basis.
   No undeclared cross-gap memory transport is synthesized. *)
let make_packed ~blocks c (logical : Code.oper) =
  if blocks < 1 then invalid_arg "Pinnacle needs a positive processing block count";
  ignore (packed_code ~blocks:1 c);
  if List.exists (fun (q, _) -> q < 0 || q >= blocks * c.Pinnacle.k) logical.sites then
    invalid_arg "Pinnacle packed logical index out of range";
  let sites = List.map fst logical.sites in
  if List.length sites <> List.length (List.sort_uniq compare sites) then
    invalid_arg "Pinnacle logical Pauli repeats a site";
  let base = packed_code ~blocks:1 c and code = packed_code ~blocks c in
  let components =
    List.init blocks (fun i ->
        let local =
          {
            Code.negative = false;
            sites =
              List.filter_map (fun (q, p) -> if q / c.k = i then Some (q mod c.k, p) else None) logical.sites;
          }
        in
        if local.sites = [] then
          invalid_arg "Pinnacle packed bridge requires each intervening block to be active";
        select c base local
        |> List.map (fun (component : component) ->
               if blocks = 1 then component
               else
                 let seed = C.shifted_operator (i * c.n) component.gadget.seed in
                 let vertices, base_edges = C.seed_graph code seed in
                 let gadget =
                   C.gadget_from_edges code seed vertices base_edges component.gadget.extra_edges
                 in
                 { component with sector = Printf.sprintf "B%d%s" i component.sector; gadget }))
    |> List.concat
  in
  construct c code logical components

let make c logical = make_packed ~blocks:1 c logical

(* Exact finite lower bound for cuts in a chain of h>=1 components.
   A perfect matching contributes at least |a-b| crossing edges when
   adjacent components contain a and b cut vertices. Dynamic programming
   minimizes this lower bound for each total cut size, without sampling. *)
let chain_cut_bounds ~width ~components =
  if width < 1 || components < 1 then invalid_arg "Pinnacle cut dimensions";
  let infinity = max_int / 4 in
  let dp = ref (Array.make_matrix (width + 1) (width + 1) infinity) in
  for a = 0 to width do
    !dp.(a).(a) <- min a (width - a)
  done;
  for count = 2 to components do
    let next = Array.make_matrix ((count * width) + 1) (width + 1) infinity in
    Array.iteri
      (fun total endings ->
        Array.iteri
          (fun last cost ->
            if cost < infinity then
              for a = 0 to width do
                let candidate = cost + min a (width - a) + abs (last - a) in
                next.(total + a).(a) <- min next.(total + a).(a) candidate
              done)
          endings)
      !dp;
    dp := next
  done;
  Array.map (Array.fold_left min infinity) !dp

let check_component_expansion family (component : component) =
  let g = component.gadget in
  let offset = (List.hd g.seed.sites |> fst) / family.Pinnacle.n * family.n in
  let local_seed = C.shifted_operator (-offset) g.seed in
  if List.exists (fun (q, _) -> q < 0 || q >= family.n) local_seed.sites then
    invalid_arg "Pinnacle seed crosses its processing block";
  let seeds = Option.get (C.sparse_seeds family) in
  let name, seed =
    match
      List.find_opt
        (fun (_, seed) -> C.cyclic_shift family component.shift seed = local_seed)
        [ ("XL", seeds.xl); ("ZL", seeds.zl); ("XR", seeds.xr); ("ZR", seeds.zr) ]
    with
    | Some x -> x
    | None -> invalid_arg "Pinnacle component is not its declared cyclic seed"
  in
  let base =
    match Hashtbl.find_opt cache (family.distance, name) with
    | Some g -> g
    | None -> shifted_gadget family (packed_code ~blocks:1 family) name seed 0
  in
  let indices = Hashtbl.create (Array.length base.vertices) in
  Array.iteri (fun i q -> Hashtbl.add indices q i) base.vertices;
  let inverse q =
    let q = q - offset in
    (family.lift * (q / family.lift)) + (((q mod family.lift) + family.lift - component.shift) mod family.lift)
  in
  let permutation =
    Array.map
      (fun q ->
        match Hashtbl.find_opt indices (inverse q) with
        | Some v -> v
        | None -> invalid_arg "Pinnacle expansion transport has a missing vertex")
      g.vertices
  in
  if List.length (List.sort_uniq compare (Array.to_list permutation)) <> Array.length base.vertices then
    invalid_arg "Pinnacle expansion transport is not bijective";
  let normalize (a, b) = (min a b, max a b) in
  let transported =
    List.map (fun (a, b) -> normalize (permutation.(a), permutation.(b))) g.edges |> List.sort compare
  in
  if transported <> List.sort compare (List.map normalize base.edges) then
    invalid_arg "Pinnacle expansion transport changed graph edges"

let check t =
  let g = t.gadget in
  ignore (packed_code ~blocks:1 t.family);
  if g.code.n mod t.family.n <> 0 || g.code <> packed_code ~blocks:(g.code.n / t.family.n) t.family then
    invalid_arg "Pinnacle measurement uses a different parent code or logical packing";
  if List.length t.components > 4 * (g.code.n / t.family.n) || t.components = [] then
    invalid_arg "Pinnacle Pauli component count";
  List.iter
    (fun (c : component) ->
      C.check_gadget_algebra c.gadget;
      if c.gadget.code <> g.code then invalid_arg "Pinnacle Pauli component code mismatch";
      check_component_expansion t.family c)
    t.components;
  let expected = construct t.family g.code t.logical t.components in
  if expected <> t then invalid_arg "Pinnacle Pauli contraction descriptor mismatch";
  if not (same_on_codespace g.code (A.of_oper g.code.n g.seed) (logical_target g.code t.logical)) then
    invalid_arg "Pinnacle Pauli logical parity mismatch";
  C.check_measurement_algebra g;
  C.check_split_frame g (C.split_frame g);
  let width = Array.length (List.hd t.components).gadget.vertices in
  let total = width * List.length t.components in
  Array.iteri
    (fun size lower ->
      if lower < min t.family.distance (min size (total - size)) then
        invalid_arg "Pinnacle chain fails distance-thresholded expansion")
    (chain_cut_bounds ~width ~components:(List.length t.components))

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
  ignore (Qec_surgery_certificate.check_part [ code ] part);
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
  let views = List.map (fun p -> (p.pname, Qec_surgery_certificate.check_part [ code ] p)) parts in
  ignore (Qec_surgery_certificate.check_system views bsystem);
  (* Reuse the ordinary serializer and declarations reader; never publish the
     packed algebra code as a replacement for the two participating slots. *)
  ignore (C.checked_catalog ~surgery:(List.map (fun p -> SPart p) parts @ [ SSystem bsystem ]) [ code ]);
  ({ Surgery_generator.parts; bsystem }, g)

let measurement ~name ~rounds t =
  check t;
  let unit_ = C.seed_measurement ~name ~rounds t.gadget in
  let checked_rows = C.check_seed_measurement ~rounds t.gadget unit_ in
  (unit_, checked_rows)

(* A supplied allocation binds distinct source-register cells to distinct
   logical labels of the packed GB blocks. This checks the allocation, not
   whether its codespace/state preparation is provided by the paper's engine. *)
type operand_placement = { register : Qppm_ast.preg; index : int; logical : int }

let literal_operand e =
  match Gexpr.fold (Gexpr.of_gexpr e) with
  | Gexpr.Lit n when n >= 0 -> n
  | _ -> invalid_arg "Pinnacle physical operation requires grounded natural operands"

let check_placement ~physical_base ~blocks ~placement family =
  if physical_base < 0 || blocks < 1 then invalid_arg "invalid Pinnacle physical allocation";
  let logical_width = Gexpr.checked_mul blocks family.Pinnacle.k in
  ignore (Gexpr.checked_add physical_base (Gexpr.checked_mul blocks family.n));
  let keys = List.map (fun p -> (p.register, p.index)) placement
  and labels = List.map (fun p -> p.logical) placement in
  if List.length keys <> List.length (List.sort_uniq compare keys) then
    invalid_arg "Pinnacle placement repeats a source register cell";
  if List.length labels <> List.length (List.sort_uniq compare labels) then
    invalid_arg "Pinnacle placement aliases distinct source register cells";
  if List.exists (fun p -> p.index < 0 || p.logical < 0 || p.logical >= logical_width) placement then
    invalid_arg "Pinnacle placement is outside its declared logical allocation"

let placed_logical placement (factor : Qppm_ast.pfactor) =
  if factor.sel <> None then invalid_arg "Pinnacle record-selected operand is not lowered";
  let index = literal_operand factor.qubit in
  match List.find_opt (fun p -> p.register = factor.reg && p.index = index) placement with
  | Some p -> p.logical
  | None -> invalid_arg "Pinnacle operand has no explicit placement"

(* Unused allocated blocks outside the measured interval are spectators.
   An inactive block strictly inside the interval is still refused by
   make_packed: cropping never invents a bridge across that gap. *)
let active_measurement ~physical_base family logical =
  let sites = List.map fst logical.Code.sites in
  if sites = [] then invalid_arg "Pinnacle identity measurement is not lowered";
  let first = List.fold_left min max_int sites / family.Pinnacle.k
  and last = List.fold_left max 0 sites / family.k in
  let local = { logical with sites = List.map (fun (q, p) -> (q - (first * family.k), p)) logical.sites } in
  (make_packed ~blocks:(last - first + 1) family local, physical_base + (first * family.n))

let relocate_measurement_idx ~physical_base ?destination unit_ =
  let open Sysc_ir in
  let q = function QD (Gexpr.Lit i) -> QD (Gexpr.fold (Gexpr.Add (physical_base, Gexpr.Lit i))) | x -> x in
  let rec relocate = function
    | Seq (a, b) -> Seq (relocate a, relocate b)
    | For (v, lo, hi, p) -> For (v, lo, hi, relocate p)
    | IDef ("pinnacle_result", _, _) when destination <> None -> Skip
    | Op (G1 (g, a)) -> Op (G1 (g, q a))
    | Op (G2 (g, a, b)) -> Op (G2 (g, q a, q b))
    | Op (Meas (b, a, d)) -> Op (Meas (b, q a, d))
    | Op (Frame (bs, sites)) -> Op (Frame (bs, List.map (fun (a, p) -> (q a, p)) sites))
    | Op (Parity (v, n, m, bs, (BI ("pinnacle_result", Gexpr.Lit 0, Gexpr.Lit 1) as d), bits)) ->
        Op (Parity (v, n, m, bs, Option.value ~default:d destination, bits))
    | (Skip | Def _ | IDef _ | Op (Decode _)) as p -> p
    | _ -> invalid_arg "unexpected operation in checked Pinnacle unit relocation"
  in
  { unit_ with ubody = relocate unit_.ubody }

let relocate_measurement ~physical_base ?destination unit_ =
  relocate_measurement_idx ~physical_base:(Gexpr.Lit physical_base) ?destination unit_

let measure_placed ~name ~rounds ~physical_base ~blocks ~placement ~destination family factors =
  check_placement ~physical_base ~blocks ~placement family;
  let logical =
    {
      Code.negative = false;
      sites =
        List.map
          (fun (factor : Qppm_ast.pfactor) -> (placed_logical placement factor, A.code_pauli factor.kind))
          factors;
    }
  in
  let t, physical_base = active_measurement ~physical_base family logical in
  let unit_, checked = measurement ~name ~rounds t in
  (t, relocate_measurement ~physical_base ~destination unit_, checked)

let lower_measp_placed ~name ~rounds ~physical_base ~blocks ~placement family ast =
  let factors, destination =
    match ast with
    | Qppm_ast.MeasP (factors, destination) -> (factors, destination)
    | _ -> invalid_arg "Pinnacle lower_measp requires an existing MeasP AST node"
  in
  let result_index = Gexpr.fold (Gexpr.of_gexpr destination.cidx) in
  (match result_index with
  | Gexpr.Lit n when n < 0 -> invalid_arg "negative Pinnacle source record index"
  | _ -> ());
  let t, unit_, checked =
    measure_placed ~name ~rounds ~physical_base ~blocks ~placement
      ~destination:(Sysc_ir.BS (destination.creg, result_index))
      family factors
  in
  (t, { unit_ with uformals = List.sort_uniq compare (Sysc_ir.expr_vars result_index) }, checked)

let physical_sites ~physical_base (op : Code.oper) =
  List.map (fun (q, p) -> (Sysc_ir.QD (Gexpr.Lit (physical_base + q)), Expand_operands.paxis_of p)) op.sites

(* Logical Pauli frames act on their declared normalizer representatives;
   distinct source register identities are resolved before physical expansion. *)
let lower_frame_placed ~physical_base ~blocks ~placement ~reads family factors =
  check_placement ~physical_base ~blocks ~placement family;
  let code = packed_code ~blocks family in
  let logical =
    {
      Code.negative = false;
      sites =
        List.map (fun (f : Qppm_ast.pfactor) -> (placed_logical placement f, A.code_pauli f.kind)) factors;
    }
  in
  let target = logical_target code logical in
  let op = oper_of_pauli code.n target in
  if not (List.for_all (Code.commutes op) code.stabs) then
    invalid_arg "Pinnacle physical frame leaves the parent codespace";
  Sysc_ir.Op (Sysc_ir.Frame (reads, physical_sites ~physical_base op))

(* A Y measurement followed by a conditional logical X resets only the
   selected encoded qubit. The complete logical centralizer check rules out
   changing any other encoded qubit; its prior state may be entangled. *)
let check_yplus_correction (code : Code.block) ~logical correction =
  if logical < 0 || logical >= code.k then invalid_arg "Pinnacle Y preparation logical index";
  let y = logical_target code (Code.uniform Code.PY [ logical ]) in
  let x = A.of_oper code.n correction in
  if A.commute x y then invalid_arg "Pinnacle Y preparation correction does not flip its outcome";
  if not (List.for_all (Code.commutes correction) code.stabs) then
    invalid_arg "Pinnacle Y preparation correction changes the codespace";
  List.iteri
    (fun j row ->
      if j <> logical && not (Code.commutes correction row) then
        invalid_arg "Pinnacle Y preparation correction changes a spectator")
    code.log_x;
  List.iteri
    (fun j row ->
      if j <> logical && not (Code.commutes correction row) then
        invalid_arg "Pinnacle Y preparation correction changes a spectator")
    code.log_z

let lower_yplus_placed ~name ~rounds ~physical_base ~blocks ~placement family ast =
  let index =
    match ast with
    | Qppm_ast.PrepMagic (Qppm_ast.YPlus, e) -> e
    | _ -> invalid_arg "Pinnacle Y preparation requires the existing PrepMagic(YPlus) node"
  in
  check_placement ~physical_base ~blocks ~placement family;
  let logical =
    placed_logical placement { Qppm_ast.qubit = index; kind = Qppm_ast.Y; reg = Qppm_ast.Anc; sel = None }
  in
  let t, physical_base = active_measurement ~physical_base family (Code.uniform Code.PY [ logical ]) in
  let local = logical mod family.Pinnacle.k in
  let correction = List.nth t.gadget.code.log_x local in
  check_yplus_correction t.gadget.code ~logical:local correction;
  let unit_, checked = measurement ~name ~rounds t in
  let unit_ = relocate_measurement ~physical_base unit_ in
  let open Sysc_ir in
  let frame =
    Op
      (Frame ([ BI ("pinnacle_result", Gexpr.Lit 0, Gexpr.Lit 1) ], physical_sites ~physical_base correction))
  in
  (t, { unit_ with ubody = seq unit_.ubody frame }, checked)

type jones_contract = {
  t_inputs : int list;
  y_preparations : int;
  source_measurements : int;
  source_frames : int;
  source_guards : int;
  private_record_width : int;
}

(* Check the actual source body before any physical expansion. Every T
   preparation must be unconditional and the first use of its distinct cell.
   Only then may an explicit independent preloaded-T entry state discharge
   that reset. This supplies no distillation, idle-maintenance or delivery cost. *)
let jones_preloaded_contract (g : Qppm_ast.gadget) =
  let open Qppm_ast in
  if g.gname <> Jones_toffoli.helper_name || g.gparams <> Jones_toffoli.params then
    invalid_arg "Pinnacle Jones source helper signature differs";
  let t_inputs = ref [] and touched = Hashtbl.create 40 and written = Hashtbl.create 80 in
  let y = ref 0 and measurements = ref 0 and frames = ref 0 and guards = ref 0 in
  let record (s : csite) =
    if s.creg <> M then invalid_arg "Pinnacle Jones helper may not capture source C records";
    literal_operand s.cidx
  in
  let read available s =
    let r = record s in
    if not (List.mem r available) then invalid_arg "Pinnacle Jones record is not dominated by its measurement"
  in
  let use prepared (f : pfactor) =
    if f.sel <> None then invalid_arg "Pinnacle Jones selected operand is unsupported";
    if f.reg = Anc then begin
      let i = literal_operand f.qubit in
      Hashtbl.replace touched i ();
      if not (List.mem i prepared) then
        invalid_arg "Pinnacle Jones ancilla use is not dominated by preparation"
    end
  in
  let rec walk guarded available prepared = function
    | Nop -> (available, prepared)
    | App (a, b) ->
        let available, prepared = walk guarded available prepared a in
        walk guarded available prepared b
    | Cond (s, b) ->
        incr guards;
        read available s;
        ignore (walk true available prepared b);
        (available, prepared)
    | MeasP (fs, d) ->
        incr measurements;
        List.iter (use prepared) fs;
        let r = record d in
        if Hashtbl.mem written r then invalid_arg "Pinnacle Jones source record is written more than once";
        Hashtbl.add written r ();
        (r :: available, prepared)
    | FrameP fs ->
        incr frames;
        List.iter (use prepared) fs;
        (available, prepared)
    | PrepMagic (YPlus, e) ->
        incr y;
        let i = literal_operand e in
        Hashtbl.replace touched i ();
        (available, i :: prepared)
    | PrepMagic (TState, e) ->
        let i = literal_operand e in
        if guarded || Hashtbl.mem touched i || List.mem i !t_inputs then
          invalid_arg "Pinnacle preloaded T requires an unconditional first-use preparation";
        t_inputs := i :: !t_inputs;
        Hashtbl.replace touched i ();
        (available, i :: prepared)
    | PrepMagic _ -> invalid_arg "Pinnacle Jones non-T resource species is unsupported"
    | CondNot _ | FrameC _ | PpmRot _ | Gate _ | Rot _ | Meas _ | ParityC _ | ForRange _ | ForRangeH _
    | ForRangeDown _ | Ite _ | Embed _ | Call _ ->
        invalid_arg "Pinnacle Jones source body has an unsupported control or operation"
  in
  ignore (walk false [] [] g.gbody);
  {
    t_inputs = List.sort compare !t_inputs;
    y_preparations = !y;
    source_measurements = !measurements;
    source_frames = !frames;
    source_guards = !guards;
    private_record_width = Hashtbl.fold (fun i () n -> max n (i + 1)) written 0;
  }

type jones_physical = {
  source_contract : jones_contract;
  physical_unit : Sysc_ir.unit_;
  checked_physical_rows : int;
  measurement_protocols : int;
}

(* Ground one actual call, retaining its data map and privately scoped M
   register. Input processing blocks start in their codespaces; the supplied
   T cells are independent logical |T> states. Other logicals are arbitrary.
   This is a callable physical component, not a complete Pinnacle workload. *)
let lower_jones_call ~name ~rounds ~physical_base ~blocks ~placement ~preloaded_t family
    (file : Qppm_ast.qppm_file) call =
  let open Qppm_ast in
  let args, shift =
    match call with
    | Call (n, args, map) when n = Jones_toffoli.helper_name ->
        (args, match map with MapId -> 0 | MapShift e -> literal_operand e)
    | _ -> invalid_arg "Pinnacle Jones lowering requires the actual helper call"
  in
  let g =
    match find_gadget file Jones_toffoli.helper_name with
    | Some g -> g
    | None -> invalid_arg "Pinnacle source has no Jones helper"
  in
  let source_contract = jones_preloaded_contract g in
  if
    List.sort_uniq compare preloaded_t <> List.sort compare preloaded_t
    || List.sort compare preloaded_t <> source_contract.t_inputs
  then invalid_arg "Pinnacle preloaded-T declaration does not match every source preparation";
  if List.length args <> List.length g.gparams then invalid_arg "Pinnacle Jones call arity";
  let values = List.map (fun e -> Gexpr.checked_add shift (literal_operand e)) args in
  if List.length (List.sort_uniq compare values) <> 3 then invalid_arg "Pinnacle Jones data operands alias";
  check_placement ~physical_base ~blocks ~placement family;
  let body =
    List.fold_left2
      (fun body formal value -> Grid_layers.subst_ast formal (Gexpr.Lit value) body)
      g.gbody g.gparams values
  in
  let serial = ref 0 and rows = ref 0 and protocols = ref 0 in
  let records = "pinnacle_jones_records" in
  let band (s : csite) =
    if s.creg <> M then invalid_arg "Pinnacle Jones source C record";
    Sysc_ir.BI (records, Gexpr.Lit (literal_operand s.cidx), Gexpr.Lit 1)
  in
  let take unit_ checked =
    incr serial;
    rows := !rows + checked;
    incr protocols;
    Unit_rewrites.rename_groups
      (fun group -> if group = records then group else group ^ "#pinnacle" ^ string_of_int !serial)
      unit_.Sysc_ir.ubody
  in
  let rec lower = function
    | Nop -> Sysc_ir.Skip
    | App (a, b) ->
        let a = lower a in
        let b = lower b in
        Sysc_ir.seq a b
    | Cond (s, b) -> Sysc_ir.Guard ([ band s ], lower b)
    | MeasP (fs, d) ->
        let _, unit_, checked =
          measure_placed ~name ~rounds ~physical_base ~blocks ~placement ~destination:(band d) family fs
        in
        take unit_ checked
    | FrameP fs -> lower_frame_placed ~physical_base ~blocks ~placement ~reads:[] family fs
    | PrepMagic (YPlus, _) as p ->
        let _, unit_, checked = lower_yplus_placed ~name ~rounds ~physical_base ~blocks ~placement family p in
        take unit_ checked
    | PrepMagic (TState, e) ->
        ignore (placed_logical placement { qubit = e; kind = Z; reg = Anc; sel = None });
        Sysc_ir.Skip
    | _ -> invalid_arg "Pinnacle Jones source changed after contract admission"
  in
  let body = lower body in
  let physical_unit =
    {
      Sysc_ir.uname = name;
      uformals = [];
      uprogram = false;
      ubody =
        Sysc_ir.seq (Sysc_ir.IDef (records, Gexpr.Lit source_contract.private_record_width, Sysc_ir.Rec)) body;
    }
  in
  { source_contract; physical_unit; checked_physical_rows = !rows; measurement_protocols = !protocols }

(* Compatibility adapter: data cells in one contiguous allocation only.
   Symbolic destination indices retain their exact C/M register and become
   explicit helper formals; they are not grounded at an arbitrary record. *)
let lower_measp ~name ~rounds ~logical_base ~physical_base ~blocks family ast =
  if logical_base < 0 then invalid_arg "negative Pinnacle logical allocation base";
  let placement =
    List.init (Gexpr.checked_mul blocks family.Pinnacle.k) (fun logical ->
        { register = Qppm_ast.Q; index = Gexpr.checked_add logical_base logical; logical })
  in
  lower_measp_placed ~name ~rounds ~physical_base ~blocks ~placement family ast

(* A supplied physical-family binding is a caller contract, not a paper layout.
   L4 owns logical-family admission. All k residues receive checked templates;
   physical block addresses, source loops and measured controls stay symbolic. *)
type symbolic_family = { layout : Code_layout.family; physical_base : Gexpr.idx; family : Pinnacle.code }

type symbolic_physical = {
  units : Sysc_ir.unit_ list;
  required : Requires.t;
  checked_template_rows : int;
  measurement_templates : int;
  layout_obligations : string list;
}

let bind_symbolic_call (file : Qppm_ast.qppm_file) = function
  | Qppm_ast.Call (name, args, Qppm_ast.MapId) ->
      let g =
        match Qppm_ast.find_gadget file name with
        | Some g -> g
        | None -> invalid_arg "Pinnacle symbolic call has no source definition"
      in
      if
        List.length args <> List.length g.gparams
        || List.length (List.sort_uniq compare g.gparams) <> List.length g.gparams
      then invalid_arg "Pinnacle symbolic call arity or duplicate parameters";
      let scope = g.gparams @ List.concat_map (Qppm_scope.expr []) args in
      (match Qppm_scope.body scope g.gbody with
      | Some _ -> invalid_arg "Pinnacle symbolic call substitution would capture a source loop binder"
      | None -> ());
      Qppm_ast.map_exprs (Prog.subst_e (List.combine g.gparams args)) g.gbody
  | _ -> invalid_arg "Pinnacle symbolic call requires an explicit identity data map"

let lower_symbolic_data ~name ~rounds ~families ~requires body =
  let open Gexpr in
  let module V = Lower_ir in
  let module S = Sysc_ir in
  if families = [] then invalid_arg "Pinnacle symbolic lowering needs an explicit family binding";
  let layout = List.map (fun f -> f.layout) families in
  let facts = Code_layout.facts_of_requires requires in
  let le a b = Nat_inequality.le ~hyps:facts ~monus:true a b in
  let ambient =
    List.concat_map
      (fun f -> List.concat_map S.expr_vars [ f.layout.lo; f.layout.hi; f.physical_base ])
      families
    @ List.concat_map (fun (a, b) -> S.expr_vars a @ S.expr_vars b) facts
  in
  (match Qppm_scope.body ambient body with
  | Some _ -> invalid_arg "Pinnacle symbolic placement contract would capture a source loop binder"
  | None -> ());
  List.iter
    (fun f ->
      if f.layout.code <> packed_code ~blocks:1 f.family then
        invalid_arg "Pinnacle symbolic family does not match the published checked GB basis";
      if not (le (Lit 0) f.physical_base) then
        invalid_arg "Pinnacle symbolic physical base is not nonnegative";
      if not (le (Add (f.layout.lo, Lit 1)) f.layout.hi) then
        invalid_arg "Pinnacle symbolic requires do not establish a nonempty family")
    families;
  let finish f = Add (f.physical_base, Mul (Lit f.family.n, Code_layout.blocks f.layout)) in
  List.iteri
    (fun i a ->
      List.iteri
        (fun j b ->
          if i < j && not (le (finish a) b.physical_base || le (finish b) a.physical_base) then
            invalid_arg "Pinnacle symbolic physical families may overlap")
        families)
    families;
  (* The library's obligation state is process-global. Keep this component's
     obligations and facts separate from any surrounding compiler invocation. *)
  let saved = (!Code_layout.obligations, !Code_layout.carried, !Code_layout.unreadable, !Code_layout.facts) in
  let selected, layout_obligations =
    Fun.protect
      ~finally:(fun () ->
        let o, c, u, f = saved in
        Code_layout.obligations := o;
        Code_layout.carried := c;
        Code_layout.unreadable := u;
        Code_layout.facts := f)
      (fun () ->
        Code_layout.reset_obligations ();
        Code_layout.facts := [];
        Code_layout.with_facts facts (fun () ->
            Code_layout.validate layout;
            let first = List.hd layout in
            let context =
              {
                (Lowering_context.ctx_of_code ~fam:first.name first.code) with
                q_band = { Lowering_context.fam = first.name; base = first.lo; per_block = first.code.k };
                layout = Some layout;
              }
            in
            let env = Lower_passes.selection_env context ~gadget:false in
            (Lower_select.select env (Lower_desugar.desugar body), !Code_layout.obligations)))
  in
  let helpers = ref [] and rows = ref 0 and templates = ref 0 in
  let cache = Hashtbl.create 8 in
  let source_band (s : Qppm_ast.csite) =
    if s.creg <> Qppm_ast.C then invalid_arg "Pinnacle symbolic data route needs scoped private M placement";
    S.BS (s.creg, of_gexpr s.cidx)
  in
  let operand = function
    | V.Data (f, None) when f.Qec_ast.lsel = None ->
        let family =
          match List.find_opt (fun b -> b.layout.name = f.lfam) families with
          | Some b -> b
          | None -> invalid_arg "Pinnacle symbolic L4 family is absent"
        in
        (family, f, fold (Add (family.physical_base, Mul (Lit family.family.n, f.patch))))
    | V.Unmapped (message, _) | V.Bad message -> invalid_arg ("Pinnacle symbolic placement: " ^ message)
    | V.Port _ -> invalid_arg "Pinnacle symbolic Anc/engine placement is not supplied"
    | V.Data _ -> invalid_arg "Pinnacle symbolic record-selected factor is not supplied"
  in
  let helper family kind measure =
    let key = (family.layout.name, kind, measure) in
    match Hashtbl.find_opt cache key with
    | Some n -> n
    | None ->
        let n =
          name ^ "_" ^ family.layout.name ^ "_"
          ^ (if measure then "measure" else "frame")
          ^ Qppm_ast.pkind_pretty kind
        in
        let u =
          if not measure then
            { (Expand_ladders.frame_helper family.layout.code kind ~port:false []) with S.uname = n }
          else begin
            let arms =
              List.init family.family.k (fun j ->
                  let arm = n ^ "_" ^ string_of_int j in
                  let t = make family.family (Code.uniform (A.code_pauli kind) [ j ]) in
                  let unit_, checked = measurement ~name:arm ~rounds t in
                  rows := !rows + checked;
                  incr templates;
                  let unit_ =
                    relocate_measurement_idx ~physical_base:(Var "pinnacle_dbase")
                      ~destination:(S.BS (Qppm_ast.C, Var "pinnacle_destination"))
                      unit_
                  in
                  helpers :=
                    !helpers @ [ { unit_ with S.uformals = [ "pinnacle_dbase"; "pinnacle_destination" ] } ];
                  (j, S.Call (arm, [ Var "dbase"; Var "destination" ])))
            in
            {
              S.uname = n;
              uformals = [ "sel"; "dbase"; "destination" ];
              uprogram = false;
              ubody = S.Cases (Var "sel", arms);
            }
          end
        in
        helpers := !helpers @ [ u ];
        Hashtbl.add cache key n;
        n
  in
  let frame fs =
    match fs with
    | [ f ] ->
        let family, f, base = operand f in
        S.Call (helper family f.lkind false, [ f.logical; base ])
    | _ -> invalid_arg "Pinnacle symbolic frame needs one data factor"
  in
  let rec lower = function
    | V.Skip | V.Dead -> S.Skip
    | V.Seq (a, b) ->
        let a = lower a in
        let b = lower b in
        S.seq a b
    | V.For (v, lo, hi, b, _) -> S.For (v, lo, hi, lower b)
    | V.If (e, a, b) ->
        let a = lower a in
        let b = lower b in
        S.Cases (e, [ (0, b); (1, a) ])
    | V.When (s, b) -> S.Guard ([ source_band s ], lower b)
    | V.Leaf (V.Measure { operands = [ f ]; dst; _ }) ->
        let family, f, base = operand f in
        ignore (source_band dst);
        S.Call (helper family f.lkind true, [ f.logical; base; of_gexpr dst.cidx ])
    | V.Leaf (V.Frame fs) -> frame fs
    | V.Leaf (V.CondFrame (s, fs)) -> S.Guard ([ source_band s ], frame fs)
    | V.Stop m | V.Leaf (V.Refused { message = m; _ }) -> invalid_arg ("Pinnacle symbolic source: " ^ m)
    | _ ->
        invalid_arg
          "Pinnacle symbolic route requires single-data Pauli measurements/frames and supported source \
           controls"
  in
  let ubody = lower selected in
  let formals = List.sort_uniq compare (ambient @ Qppm_scope.free [] body) in
  {
    units = !helpers @ [ { S.uname = name; uformals = formals; uprogram = false; ubody } ];
    required = requires;
    checked_template_rows = !rows;
    measurement_templates = !templates;
    layout_obligations;
  }

(* A structural inventory of the entire parsed stage. Each source node is
   visited once, including unreachable declarations and both parameter arms.
   It is not an execution count or a physical compilation. Calls retain their
   actual arguments/maps; no representative trip substitutes for a loop. *)
type measurement_site = {
  owner : string;
  ordinal : int;
  context : string list;
  factors : Qppm_ast.pfactor list;
  destination : Qppm_ast.csite;
  requirements : string list;
}

type call_site = {
  caller : string;
  call_ordinal : int;
  call_context : string list;
  callee : string;
  arguments : Gexpr.gexpr list;
  map : Qppm_ast.map_expr;
}

type measurement_frontier = {
  measurements : measurement_site list;
  calls : call_site list;
  nodes : (string * int) list;
  reachable_units : string list;
  missing_callees : string list;
}

let measurement_frontier (file : Qppm_ast.qppm_file) =
  let open Qppm_ast in
  (match duplicate_gadget file.gadgets with
  | Some name -> invalid_arg ("Pinnacle frontier has duplicate gadget " ^ name)
  | None -> ());
  if List.exists (fun g -> g.gname = "program") file.gadgets then
    invalid_arg "Pinnacle frontier gadget uses reserved report unit name program";
  let measurements = ref [] and calls = ref [] and counts = Hashtbl.create 24 in
  let bump kind = Hashtbl.replace counts kind (1 + Option.value ~default:0 (Hashtbl.find_opt counts kind)) in
  let record s = creg_pretty s.creg ^ "[" ^ Prog.pretty s.cidx ^ "]" in
  let literal e =
    try match Gexpr.fold (Gexpr.of_gexpr e) with Gexpr.Lit n when n >= 0 -> true | _ -> false
    with Gexpr.Refused _ -> false
  in
  let walk owner body =
    let rec go ordinal = function
      | [] -> ()
      | (p, context) :: rest -> (
          let next children = go (ordinal + 1) (children @ rest) in
          let under text child = (child, context @ [ text ]) in
          match p with
          | Nop ->
              bump "Nop";
              next []
          | App (a, b) ->
              bump "App";
              next [ (a, context); (b, context) ]
          | ForRange (v, lo, hi, b) ->
              bump "ForRange";
              next [ under (Pass_ir.loop_head Pass_ir.Asc v lo hi) b ]
          | ForRangeH (v, lo, hi, b) ->
              bump "ForRangeH";
              next [ under (Pass_ir.loop_head Pass_ir.Head v lo hi) b ]
          | ForRangeDown (v, hi, b) ->
              bump "ForRangeDown";
              next [ under (Pass_ir.loop_head Pass_ir.Desc v (Gexpr.Lit 0) hi) b ]
          | Ite (pred, a, b) ->
              bump "Ite";
              next [ under ("if " ^ Prog.pred_of pred) a; under ("else " ^ Prog.pred_of pred) b ]
          | Cond (s, b) ->
              bump "Cond";
              next [ under ("when " ^ record s) b ]
          | CondNot (s, b) ->
              bump "CondNot";
              next [ under ("when !" ^ record s) b ]
          | Embed (e, b) ->
              bump "Embed";
              next [ under ("embed " ^ Prog.pretty e) b ]
          | Call (callee, arguments, map) ->
              bump "Call";
              calls :=
                { caller = owner; call_ordinal = ordinal; call_context = context; callee; arguments; map }
                :: !calls;
              next []
          | MeasP (factors, destination) ->
              bump "MeasP";
              let requirement yes text = if yes then [ text ] else [] in
              let cells =
                List.map
                  (fun f ->
                    (f.reg, try Gexpr.fold (Gexpr.of_gexpr f.qubit) with Gexpr.Refused _ -> f.qubit))
                  factors
              in
              let requirements =
                requirement (List.exists (fun f -> not (literal f.qubit)) factors) "symbolic-logical-operands"
                @ requirement (List.exists (fun f -> f.sel <> None) factors) "record-selected-factors"
                @ requirement
                    (List.length cells <> List.length (List.sort_uniq compare cells))
                    "repeated-source-operand"
                @ requirement (List.exists (fun f -> f.reg = Q) factors) "data-placement-not-supplied"
                @ requirement
                    (List.exists (fun f -> f.reg = Anc) factors)
                    "ancilla-engine-placement-not-supplied"
                @ (try
                     ignore (Gexpr.of_gexpr destination.cidx);
                     []
                   with Gexpr.Refused _ -> [ "record-destination-has-no-index-image" ])
                @ requirement (factors = []) "identity-measurement-not-lowered"
              in
              measurements := { owner; ordinal; context; factors; destination; requirements } :: !measurements;
              next []
          | ParityC _ ->
              bump "ParityC";
              next []
          | Meas _ ->
              bump "Meas";
              next []
          | PrepMagic (YPlus, _) ->
              bump "PrepYPlus";
              next []
          | PrepMagic (TState, _) ->
              bump "PrepT";
              next []
          | PrepMagic (CczState, _) ->
              bump "PrepCCZ";
              next []
          | PrepMagic (AutoCczState, _) ->
              bump "PrepAutoCCZ";
              next []
          | PpmRot _ ->
              bump "PpmRot";
              next []
          | FrameP _ ->
              bump "FrameP";
              next []
          | FrameC _ ->
              bump "FrameC";
              next []
          | Gate _ ->
              bump "Gate";
              next []
          | Rot _ ->
              bump "Rot";
              next [])
    in
    go 0 [ (body, []) ]
  in
  List.iter (fun g -> walk g.gname g.gbody) file.gadgets;
  Option.iter (walk "program") file.prog_body;
  let calls = List.rev !calls in
  let rec closure seen = function
    | [] -> List.sort_uniq compare seen
    | name :: rest when List.mem name seen -> closure seen rest
    | name :: rest ->
        let children = List.filter_map (fun c -> if c.caller = name then Some c.callee else None) calls in
        closure (name :: seen) (children @ rest)
  in
  let reachable_units = closure [] (if file.prog_body = None then [] else [ "program" ]) in
  let missing_callees =
    List.filter (fun name -> name <> "program" && find_gadget file name = None) reachable_units
  in
  {
    measurements = List.rev !measurements;
    calls;
    nodes = Hashtbl.fold (fun k n acc -> (k, n) :: acc) counts [] |> List.sort compare;
    reachable_units;
    missing_callees;
  }
