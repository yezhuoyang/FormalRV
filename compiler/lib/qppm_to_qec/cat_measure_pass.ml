(* `cat-measure` (.qppm -> .qec, optional; docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, "Lowering"):
   every logical product measurement is a cat-state measurement (`catmeasure`), not a merge.

   The lowering asks a provider for the body of each measurement (`Local_plan`), the compiler's own
   included (the measurements inside a fused gate). For a product whose factors lie on one block or
   two, the provider writes

       CAT[+CAT] NAME = catmeasure P on F[e][, G[e']] [stitch=K] with ancilla[..) rounds=R -> c[..) ..
       decode rounds=R c[..)
       frame on c[bit] <the part of P on the first block>     (two blocks: the stitches' flip)

   with the cat declaration that a `--codes-from` catalog gives for each block's code. The outcome
   is the statement's first bit.

   A data factor whose logical qubit is `e mod k` on block `e / k` (a wire of a family of blocks of
   k logical qubits) is written out as k arms, one a residue of e, each a loop of zero or one trip:
   in an arm every factor names a literal logical qubit, so its row is in the declaration, and two
   wires `e` and `e + c` are known to share a block or not. The output declares, for each catalog
   declaration, the rows its statements use.

   Refused, by name: a product on more than two blocks, a factor under a record selector, a logical
   qubit that is neither a literal nor `e mod k` of its block `e / k`, data factors that are not one
   wire plus numbers, a product without a declared representative, a code without a cat declaration
   in the catalogs.

   Cycles: the measurement protocol's rounds (the code's, the larger of two blocks'). Stitch:
   FORMALRV_CAT_STITCH Bell pairs (default 4, the Walking Cat architecture's, arXiv:2604.19481).
   Not proved in Lean.

   Entry points: [enabled], [lowerer]. *)
open Gexpr
open Qec_ast

let enabled () = !(Optional_passes.cat_measure.cell)

let stitch_pairs () =
  match Option.bind (Sys.getenv_opt "FORMALRV_CAT_STITCH") int_of_string_opt with
  | Some k when k > 0 -> k
  | _ -> 4

let refuse fmt = Printf.ksprintf (fun s -> failwith ("cat-measure: " ^ s)) fmt
let fold_ e = try fold e with Refused _ -> e
let same_name a b = String.lowercase_ascii a = String.lowercase_ascii b
let key (product : (Qppm_ast.pkind * int) list) = List.sort compare product
let band lo width = Local_plan.band lo (Lit width)

(* A factor as an arm sees it: its block and its literal logical qubit. *)
type placed = { factor : lfactor; block : string * idx; at : int }

(* How a product's logical qubits depend on the point: not at all, or through the residue of one
   wire [base] modulo [k]. *)
type shape = Fixed of placed list | Residues of idx * int * (int -> placed list)

let floor_div a k = if a >= 0 then a / k else - ((- a + k - 1) / k)

let shape_of ~(where : string) ~(k_of : string -> int) (target : ltarget) : shape =
  let literal (f : lfactor) = match fold_ f.logical with Lit j -> Some j | _ -> None in
  let wire (f : lfactor) =
    match fold_ f.logical, fold_ f.patch with
    | Mod (e, Lit k), Div (e', Lit k') when k = k' && k = k_of f.lfam && fold_ e = fold_ e' -> fold_ e
    | _ -> refuse "%s: the logical qubit `%s` of block %s[%s] is neither a number nor `e mod k` on block `e / k`"
             where (pp (fold_ f.logical)) f.lfam (pp (fold_ f.patch)) in
  List.iter (fun (f : lfactor) -> if f.lsel <> None then refuse "%s: a factor under a record selector" where) target;
  match List.find_opt (fun f -> literal f = None) target with
  | None ->
      Fixed (List.map (fun f -> { factor = f; block = (f.lfam, fold_ f.patch); at = Option.get (literal f) }) target)
  | Some first ->
      let base = wire first and k = k_of first.lfam in
      (* the other wires, as the base plus a number *)
      let offsets = List.map (fun (f : lfactor) ->
          match literal f with
          | Some j -> (f, `At j)
          | None ->
              if f.lfam <> first.lfam then
                refuse "%s: data factors of two families (%s, %s) with logical qubits that depend on the point" where first.lfam f.lfam;
              (match fold_ (Sub (wire f, base)), fold_ (Sub (base, wire f)) with
               | Lit c, Lit 0 -> (f, `Off c)
               | Lit 0, Lit c -> (f, `Off (- c))
               | _ -> refuse "%s: the wires `%s` and `%s` do not differ by a number" where (pp base) (pp (wire f)))) target in
      Residues (base, k, fun j ->
          List.map (fun ((f : lfactor), o) ->
              match o with
              | `At at -> { factor = f; block = (f.lfam, fold_ f.patch); at }
              | `Off c ->
                  let q = floor_div (j + c) k in
                  let at = j + c - q * k in
                  let patch = fold_ (if q >= 0 then Add (Div (base, Lit k), Lit q) else Sub (Div (base, Lit k), Lit (- q))) in
                  { factor = { f with patch; logical = Lit at }; block = (f.lfam, patch); at }) offsets)

(** The lowering under the provider. [catalog]: the codes and declarations of the `--codes-from`
    files. Returns the lowered file, with the rows it uses declared, and a log. *)
let lowerer ~catalog:((_ : Code.block list), (declarations : surgery_decl list)) (lower : quiet:bool -> Rules1.result) =
  let cats = List.filter_map (function SCat d -> Some d | _ -> None) declarations in
  let index = Hashtbl.create 4 in
  let row (d : cat_decl) (product : (Qppm_ast.pkind * int) list) : cat_row option =
    let t = match Hashtbl.find_opt index d.cname with
      | Some t -> t
      | None ->
          let t = Hashtbl.create (2 * List.length d.crows + 1) in
          List.iter (fun r -> Hashtbl.replace t (key r.cglogical) r) d.crows;
          Hashtbl.replace index d.cname t; t in
    Hashtbl.find_opt t (key product) in
  fun ~quiet ->
    let made = Hashtbl.create 64 and next = ref 0 in
    let stitch = stitch_pairs () in
    let provide (p : Local_plan.measurement_protocol) (block_name : string) (store : Qppm_ast.csite option)
        : Local_plan.measurement_implementation =
      let where = block_name in
      let code_of fam = match List.assoc_opt fam p.Local_plan.codes with
        | Some c -> c | None -> refuse "%s: no code for the family %s" where fam in
      let cat_of fam =
        let code = code_of fam in
        match List.find_opt (fun d -> same_name d.ccode code.Code.name) cats with
        | Some d -> d
        | None -> refuse "%s: no cat declaration on the code `%s` in the --codes-from catalogs" where code.Code.name in
      incr next;
      let id = !next in
      (* one arm: the statement of its placed factors, from the bands at [start] *)
      let plan (placed : placed list) =
        let blocks = List.fold_left (fun acc x -> if List.mem x.block acc then acc else acc @ [ x.block ]) [] placed in
        if List.length blocks > 2 then
          refuse "%s: the product `%s` is on %d blocks; a cat-state measurement is on one block or two" where
            (String.concat " " (List.map (fun x -> Printf.sprintf "%s[%s[%s][%d]]" (Qppm_ast.pkind_pretty x.factor.lkind)
                                               (fst x.block) (pp (snd x.block)) x.at) placed)) (List.length blocks);
        let sides = List.map (fun ((fam, _) as b) ->
            let d = cat_of fam in
            let product = List.filter_map (fun x -> if x.block = b then Some (x.factor.lkind, x.at) else None) placed in
            (match row d product with
             | Some _ -> ()
             | None -> refuse "%s: the cat `%s` gives no representative of `%s`" where d.cname
                         (Cat_measure_certificate.product_pretty product));
            (b, d, product)) blocks in
        let two = List.length blocks = 2 in
        let room = List.fold_left (fun n (_, (d : cat_decl), _) -> n + 2 * d.cweight) 0 sides + (if two then 2 * stitch else 0) in
        (blocks, sides, two, room) in
      let shape = shape_of ~where ~k_of:(fun fam -> (code_of fam).Code.k) p.Local_plan.target in
      let arms = match shape with
        | Fixed placed -> [ (None, placed) ]
        | Residues (base, k, at) -> List.init k (fun j -> (Some (base, k, j), at j)) in
      let plans = List.map (fun (guard, placed) -> (guard, placed, plan placed)) arms in
      let widest = List.fold_left (fun n (_, _, (_, _, _, room)) -> max n room) 0 plans in
      let bits = if List.exists (fun (_, _, (_, _, two, _)) -> two) plans then 2 else 1 in
      let resources : Resource_frame.t =
        { syndrome = Lit 0; physical = Lit widest; logical = Lit 0; records = Lit bits; source = Lit 0 } in
      let outcome (start : Resource_frame.t) = band start.records 1 in
      let binding ~(start : Resource_frame.t) ~depth =
        match store with
        | Some dst -> SelSrc (dst.Qppm_ast.creg, fold_ (of_gexpr dst.Qppm_ast.cidx))
        | None -> SelBits (CRec, outcome start, depth) in
      let body ~(start : Resource_frame.t) ~depth =
        let arm (guard, placed, (blocks, sides, two, room)) =
          let name = Printf.sprintf "%sCat%d%s" block_name id
              (match guard with Some (_, _, j) -> Printf.sprintf "Arm%d" j | None -> "") in
          Hashtbl.replace made name (guard <> None);
          let out = band start.records (if two then 2 else 1) in
          let factors = List.map (fun x -> { x.factor with lsel = None }) placed in
          let statement = CatMeasure
              { cmcats = List.map (fun (_, (d : cat_decl), _) -> d.cname) sides; cmname = name; cmproducts = [ factors ]
              ; cmblocks = blocks; cmstitch = (if two then stitch else 0)
              ; cmanc = band start.physical room; cmrounds = p.Local_plan.rounds; cmout = out
              ; cmcommuting = true; cmdisjoint = true } in
          let flip = if not two then [] else
              let first = List.hd blocks in
              [ Stmt (CondFrame ([ SelBits (CRec, band (fold_ (Add (start.records, Lit 1))) 1, depth) ],
                                 List.filter_map (fun x -> if x.block = first then Some { x.factor with lsel = None } else None) placed)) ] in
          let keep = match store with
            | Some dst -> [ Stmt (StoreSrc (dst.Qppm_ast.creg, fold_ (of_gexpr dst.Qppm_ast.cidx), SelBits (CRec, outcome start, depth))) ]
            | None -> [] in
          let body = seq_all ([ Stmt statement; Stmt (Decode (p.Local_plan.rounds, Some (CRec, out))) ] @ flip @ keep) in
          match guard with
          | None -> body
          | Some (base, k, j) ->
              (* source names cannot begin with rv_: the binder captures nothing *)
              ForRange (Printf.sprintf "rv_catChoice%d_%d" id j, Lit 0, fold_ (idx_equal (Mod (base, Lit k)) (Lit j)), body) in
        seq_all (List.map arm plans) in
      { Local_plan.resources; body; binding } in
    let source p block_name (dst : Qppm_ast.csite) ~source_store =
      Some (provide p block_name (if source_store then Some dst else None)) in
    let internal p block_name = Some (provide p block_name None) in
    let lowered = Local_plan.with_measurement_provider ~internal source (fun () -> lower ~quiet) in
    (* what it wrote, what is left of the statements it replaces, and the rows the statements name *)
    let used : (string * (Qppm_ast.pkind * int) list, unit) Hashtbl.t = Hashtbl.create 256 in
    let sites = ref 0 and arms = ref 0 and merges = ref 0 in
    let rec count = function
      | Stmt (CatMeasure c) ->
          (match Hashtbl.find_opt made c.cmname with
           | Some true -> incr arms
           | Some false -> incr sites
           | None -> ());
          List.iter2 (fun cat (fam, patch) ->
              List.iter (fun (t : ltarget) ->
                  let part = List.filter (fun (f : lfactor) -> f.lfam = fam && fold_ f.patch = fold_ patch) t in
                  let product = List.filter_map (fun (f : lfactor) ->
                      match fold_ f.logical with Lit j -> Some (f.lkind, j) | _ -> None) part in
                  if part <> [] && List.length product = List.length part then Hashtbl.replace used (cat, key product) ())
                c.cmproducts) c.cmcats c.cmblocks
      | Stmt (MergeOp _ | MergeBatch _ | CondMerge _ | Surgery _) -> incr merges
      | Seq (a, b) -> count a; count b
      | ForRange (_, _, _, b) | Guard (_, b) -> count b
      | _ -> () in
    count lowered.Rules1.file.body;
    List.iter (fun (g : gadget) -> count g.gbody) lowered.Rules1.file.gadgets;
    (* the declarations: of each catalog declaration, the rows used *)
    let declared = List.filter_map (function
        | SCat d ->
            (match List.filter (fun r -> Hashtbl.mem used (d.cname, key r.cglogical)) d.crows with
             | [] -> None
             | rows -> Some (SCat { d with crows = List.mapi (fun i r -> { r with cgindex = i }) rows }))
        | other -> Some other) lowered.Rules1.file.fsurgery in
    ( { lowered with Rules1.file = { lowered.Rules1.file with fsurgery = declared } }
    , [ Printf.sprintf "cat-measure: %d cat-state measurements of literal products, %d residue arms, %d declared rows; %d merges or surgeries left as they are"
          !sites !arms (Hashtbl.length used) !merges ] )
