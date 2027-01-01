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

   A data factor whose logical qubit is `s + e mod n` on block `e / n` (a wire of a family of n wires
   a block from its slot s, `Code_layout.place`) is written out as n arms, one a residue of e, each a
   loop of zero or one trip:
   in an arm every factor names a literal logical qubit, so its row is in the declaration, and two
   wires `e` and `e + c` are known to share a block or not. A product whose wires are not one wire
   plus numbers (two wires that move apart with a loop index, a wire chosen by a condition) is
   written out trip by trip instead: one arm for each assignment of the binders of the loops around
   it that its factors name (`Local_plan.loops_around`), when their bounds are numbers and they have
   at most [trip_arms] trips together. The output declares, for each catalog declaration, the rows
   its statements use.

   Relays (decision D1 B): a product on two data blocks and a third is measured
   through a hole of one data block (`Code_layout.holes`, given as [holes]): the single factor P (X or
   Z) of the other data block is copied into the hole by a two-block measurement `P P_h`, the product
   is measured with `P_h` in P's place, and the hole is measured in the other letter, with the frame
   updates that make the copy exact and restore P and the hole. An X factor uses the block's first
   hole, at rest in |0>; a Z factor the second, prepared in |+> by its own measurement first. The
   outcome is the product's statement's first record (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md,
   "Lanes and relays").

   Refused, by name: a product on more than three blocks, or on three without a factor to relay, a
   factor under a record selector, a logical qubit that is neither a literal nor `s + e mod n` of its
   block `e / n`, data factors that are not one wire plus numbers and not placed trip by trip, a
   product without a declared representative, a code without a cat declaration in the catalogs.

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

(* How a product's logical qubits depend on the point: not at all, through the residue of one
   wire [base] modulo the wires a block [n] of its family, through the trips of the loops around
   it (a placement for each assignment of the binders its factors name), or through the residues
   of several independent wires together (a placement for each, with the equations that select it). *)
type shape =
  | Fixed of placed list
  | Residues of idx * int * (int -> placed list)
  | Trips of ((string * int) list * placed list) list
  | Cases of ((idx * int) list * placed list) list

(* At most this many arms for a product placed trip by trip. *)
let trip_arms = 64

(* The product placed at each trip of the loops around it (`Local_plan.loops_around`) whose binders
   its factors name, when those loops have literal bounds, at most [trip_arms] trips together, and
   every factor's block and logical qubit is a number at each; [None] otherwise. *)
let by_trips (target : ltarget) : ((string * int) list * placed list) list option =
  try
    let named =
      List.filter
        (fun (v, _, _) ->
          List.exists (fun (f : lfactor) -> mentions v f.patch || mentions v f.logical) target)
        !Local_plan.loops_around
    in
    let ranges =
      List.map
        (fun (v, lo, hi) ->
          match (fold_ lo, fold_ hi) with Lit a, Lit b when a < b -> Some (v, a, b) | _ -> None)
        named
    in
    if named = [] || List.mem None ranges then None
    else
      let ranges = List.filter_map Fun.id ranges in
      if List.fold_left (fun n (_, a, b) -> n * (b - a)) 1 ranges > trip_arms then None
      else
        let rec assignments = function
          | [] -> [ [] ]
          | (v, a, b) :: rest ->
              List.concat_map (fun env -> List.init (b - a) (fun i -> (v, a + i) :: env)) (assignments rest)
        in
        let place env (f : lfactor) =
          let sub e = fold_ (subst_idx (List.map (fun (v, k) -> (v, Lit k)) env) e) in
          match (sub f.patch, sub f.logical) with
          | (Lit _ as patch), Lit at ->
              Some { factor = { f with patch; logical = Lit at }; block = (f.lfam, patch); at }
          | _ -> None
        in
        let cases = List.map (fun env -> (env, List.map (place env) target)) (assignments ranges) in
        if List.exists (fun (_, ps) -> List.mem None ps) cases then None
        else Some (List.map (fun (env, ps) -> (env, List.filter_map Fun.id ps)) cases)
  with Refused _ -> None

let floor_div a k = if a >= 0 then a / k else -((-a + k - 1) / k)

(* An index as an affine form: its constant and the coefficients of its names, subtraction read as
   exact, a product with a constant form, and a quotient or remainder by k of a form whose
   coefficients k divides (`(k·m + c) / k = m + ⌊c / k⌋`, `(k·m + c) mod k = c mod k`, for an
   integer m); [None] for anything else. *)
let rec affine (e : idx) : (int * (string * int) list) option =
  let merge sign (c, xs) (d, ys) =
    let add acc (v, k) =
      match List.assoc_opt v acc with
      | Some k' -> List.filter (fun (_, k) -> k <> 0) ((v, k' + (sign * k)) :: List.remove_assoc v acc)
      | None -> if k = 0 then acc else (v, sign * k) :: acc
    in
    (c + (sign * d), List.fold_left add xs ys)
  in
  match e with
  | Lit n -> Some (n, [])
  | Var v -> Some (0, [ (v, 1) ])
  | Add (a, b) -> Option.bind (affine a) (fun x -> Option.map (merge 1 x) (affine b))
  | Sub (a, b) -> Option.bind (affine a) (fun x -> Option.map (merge (-1) x) (affine b))
  | Mul (a, b) -> (
      match (affine a, affine b) with
      | Some (k, []), Some (c, xs) | Some (c, xs), Some (k, []) ->
          Some (k * c, List.map (fun (v, x) -> (v, k * x)) xs)
      | _ -> None)
  | (Div (a, Lit k) | Mod (a, Lit k)) when k > 0 ->
      Option.bind (affine a) (fun (c, xs) ->
          if List.exists (fun (_, x) -> x mod k <> 0) xs then None
          else
            match e with
            | Div _ -> Some (floor_div c k, List.map (fun (v, x) -> (v, x / k)) xs)
            | _ -> Some (c - (k * floor_div c k), []))
  | _ -> None

(* [a - b] as a number: by folding, else by the two affine forms, which is exact when neither
   expression's subtractions truncate (the layout placed both wires in their families' ranges at every
   trip, Code_layout.resolve). *)
let difference (a : idx) (b : idx) : int option =
  match (fold_ (Sub (a, b)), fold_ (Sub (b, a))) with
  | Lit c, Lit 0 -> Some c
  | Lit 0, Lit c -> Some (-c)
  | _ -> (
      match (affine (fold_ a), affine (fold_ b)) with
      | Some (c, xs), Some (d, ys) when List.sort compare xs = List.sort compare ys -> Some (c - d)
      | _ -> None)

(* the blocks of placed factors, in the order of their first factors *)
let blocks_of placed =
  List.fold_left (fun acc x -> if List.mem x.block acc then acc else acc @ [ x.block ]) [] placed

let shape_of ~(where : string) ~(k_of : string -> int) (target : ltarget) : shape =
  let literal (f : lfactor) = match fold_ f.logical with Lit j -> Some j | _ -> None in
  (* a data wire's place (`Code_layout.place`): logical qubit `s + e mod n` of block `e / n`, n the
     family's wires a block and s its slot in its lane *)
  let wire (f : lfactor) =
    let m, s = match fold_ f.logical with Add (Lit s, m) | Add (m, Lit s) -> (m, s) | m -> (m, 0) in
    match (m, fold_ f.patch) with
    | Mod (e, Lit n), Div (e', Lit n') when n = n' && s + n <= k_of f.lfam && fold_ e = fold_ e' ->
        (fold_ e, n, s)
    | _ ->
        refuse
          "%s: the logical qubit `%s` of block %s[%s] is neither a number nor `s + e mod n` on block `e / n`"
          where
          (pp (fold_ f.logical))
          f.lfam
          (pp (fold_ f.patch))
  in
  List.iter
    (fun (f : lfactor) -> if f.lsel <> None then refuse "%s: a factor under a record selector" where)
    target;
  let by_residues (first : lfactor) =
    let base, n, _ = wire first in
    (* the other wires, as the base plus a number, each with its slot *)
    let offsets =
      List.map
        (fun (f : lfactor) ->
          match literal f with
          | Some j -> (f, `At j)
          | None -> (
              if f.lfam <> first.lfam then
                refuse
                  "%s: data factors of two families (%s, %s) with logical qubits that depend on the point"
                  where first.lfam f.lfam;
              let e, n', s = wire f in
              if n' <> n then refuse "%s: data factors of %d and %d wires a block in one product" where n n';
              match difference e base with
              | Some c -> (f, `Off (c, s))
              | None -> refuse "%s: the wires `%s` and `%s` do not differ by a number" where (pp base) (pp e)))
        target
    in
    Residues
      ( base,
        n,
        fun j ->
          List.map
            (fun ((f : lfactor), o) ->
              match o with
              | `At at -> { factor = f; block = (f.lfam, fold_ f.patch); at }
              | `Off (c, s) ->
                  let q = floor_div (j + c) n in
                  let at = s + j + c - (q * n) in
                  let patch =
                    fold_
                      (if q >= 0 then Add (Div (base, Lit n), Lit q) else Sub (Div (base, Lit n), Lit (-q)))
                  in
                  { factor = { f with patch; logical = Lit at }; block = (f.lfam, patch); at })
            offsets )
  in
  (* by the residues of independent wires together: the factors whose wires differ by a number are a
     class, placed by the residue of its first wire; at most [trip_arms] combinations *)
  let by_classes () =
    try
      let classes =
        List.fold_left
          (fun classes (f : lfactor) ->
            if literal f <> None then classes
            else
              let e, n, s = wire f in
              match
                List.find_index
                  (fun (base, n', fam, _) -> n' = n && fam = f.lfam && difference e base <> None)
                  classes
              with
              | Some i ->
                  List.mapi
                    (fun k ((base, n', fam, ms) as c) ->
                      if k = i then (base, n', fam, ms @ [ (f, Option.get (difference e base), s) ]) else c)
                    classes
              | None -> classes @ [ (e, n, f.lfam, [ (f, 0, s) ]) ])
          [] target
      in
      if List.length classes < 2 || List.fold_left (fun m (_, n, _, _) -> m * n) 1 classes > trip_arms then
        None
      else
        let rec assignments = function
          | [] -> [ [] ]
          | (_, n, _, _) :: rest ->
              List.concat_map (fun js -> List.init n (fun j -> j :: js)) (assignments rest)
        in
        Some
          (List.concat_map
             (fun js ->
               let chosen = List.combine classes js in
               let place (f : lfactor) =
                 match literal f with
                 | Some at -> { factor = f; block = (f.lfam, fold_ f.patch); at }
                 | None ->
                     let (base, n, _, members), j =
                       List.find (fun ((_, _, _, ms), _) -> List.exists (fun (g, _, _) -> g == f) ms) chosen
                     in
                     let _, c, s = List.find (fun (g, _, _) -> g == f) members in
                     let q = floor_div (j + c) n in
                     let at = s + j + c - (q * n) in
                     let patch =
                       fold_
                         (if q >= 0 then Add (Div (base, Lit n), Lit q) else Sub (Div (base, Lit n), Lit (-q)))
                     in
                     { factor = { f with patch; logical = Lit at }; block = (f.lfam, patch); at }
               in
               let equations = List.map (fun ((base, n, _, _), j) -> (Mod (base, Lit n), j)) chosen in
               let placed = List.map place target in
               (* two blocks of one family over independent wires may be one block at some trips (the
               square step's operands at si and 2·si, apart only for si >= 4): unless the facts
               order them, the case is split, one arm where they are one block (the factors of the
               second on the first's, one statement) and one where they differ *)
               let rec ambiguous = function
                 | [] -> None
                 | (fa, pa) :: rest -> (
                     let before x y =
                       try
                         Code_layout.prove_le ~hyps:!Code_layout.facts ~monus:true ~finite:true
                           ~quotients:true
                           (Add (x, Lit 1))
                           y
                       with Refused _ -> false
                     in
                     match
                       List.find_opt
                         (fun (fb, pb) -> fa = fb && pa <> pb && not (before pa pb || before pb pa))
                         rest
                     with
                     | Some (_, pb) -> Some (fa, pa, pb)
                     | None -> ambiguous rest)
               in
               match ambiguous (blocks_of placed) with
               | None -> [ (equations, placed) ]
               | Some (fam, pa, pb) ->
                   let same = idx_equal pa pb in
                   let one =
                     List.map
                       (fun x ->
                         if x.block = (fam, pb) then
                           { x with factor = { x.factor with patch = pa }; block = (fam, pa) }
                         else x)
                       placed
                   in
                   (* one block with two factors on one qubit is two equal wires, which a product's distinct
                   factors exclude: that assignment has no such trip *)
                   let collides =
                     List.exists
                       (fun x -> List.exists (fun y -> x != y && x.block = y.block && x.at = y.at) one)
                       one
                   in
                   (if collides then [] else [ (equations @ [ (same, 1) ], one) ])
                   @ [ (equations @ [ (same, 0) ], placed) ])
             (assignments classes))
    with Failure _ -> None
  in
  match List.find_opt (fun f -> literal f = None) target with
  | None ->
      Fixed
        (List.map
           (fun f -> { factor = f; block = (f.lfam, fold_ f.patch); at = Option.get (literal f) })
           target)
  | Some first -> (
      (* by residues of one wire where the others are that wire plus numbers; else trip by trip; else
         by the residues of the independent wires together *)
      try by_residues first
      with Failure _ as refusal -> (
        match by_trips target with
        | Some cases -> Trips cases
        | None -> ( match by_classes () with Some cases -> Cases cases | None -> raise refusal)))

(* One statement of an arm: its placed factors, their blocks, the declarations of the blocks' codes,
   whether stitched, and the room it declares. *)
type stmt_plan = {
  placed : placed list;
  blocks : (string * idx) list;
  cats : string list;
  two : bool;
  room : int;
}

(* An arm: one statement, or a relay of factor [src] through the hole [hole] of the other data block
   (the module header): the hole's preparation for a Z factor, the copy, the product with the hole
   in the factor's place, and the hole's readout in the conjugate letter [conj]. *)
type arm =
  | Direct of stmt_plan
  | Relay of {
      prep : stmt_plan option;
      copy : stmt_plan;
      main : stmt_plan;
      mbu : stmt_plan;
      src : lfactor;
      hole : lfactor;
      letter : Qppm_ast.pkind;
      conj : Qppm_ast.pkind;
    }

(* What a statement the pass wrote is: a product's own, an arm of one, or a relay's. *)
type role = Site | Arm | Relayed

(** The lowering under the provider. [catalog]: the codes and declarations of the `--codes-from` files.
    Returns the lowered file, with the rows it uses declared, and a log. *)
let lowerer ?(holes = fun (_ : string) -> ([] : int list))
    ~catalog:((_ : Code.block list), (declarations : surgery_decl list)) (lower : quiet:bool -> Rules1.result)
    =
  let cats = List.filter_map (function SCat d -> Some d | _ -> None) declarations in
  let index = Hashtbl.create 4 in
  let row (d : cat_decl) (product : (Qppm_ast.pkind * int) list) : cat_row option =
    let t =
      match Hashtbl.find_opt index d.cname with
      | Some t -> t
      | None ->
          let t = Hashtbl.create ((2 * List.length d.crows) + 1) in
          List.iter (fun r -> Hashtbl.replace t (key r.cglogical) r) d.crows;
          Hashtbl.replace index d.cname t;
          t
    in
    Hashtbl.find_opt t (key product)
  in
  fun ~quiet ->
    let made = Hashtbl.create 64 and next = ref 0 in
    let stitch = stitch_pairs () in
    let provide (p : Local_plan.measurement_protocol) (block_name : string) (store : Qppm_ast.csite option) :
        Local_plan.measurement_implementation =
      let where = block_name in
      let code_of fam =
        match List.assoc_opt fam p.Local_plan.codes with
        | Some c -> c
        | None -> refuse "%s: no code for the family %s" where fam
      in
      let cat_of fam =
        let code = code_of fam in
        match List.find_opt (fun d -> same_name d.ccode code.Code.name) cats with
        | Some d -> d
        | None ->
            refuse "%s: no cat declaration on the code `%s` in the --codes-from catalogs" where code.Code.name
      in
      incr next;
      let id = !next in
      let pretty placed =
        String.concat " "
          (List.map
             (fun x ->
               Printf.sprintf "%s[%s[%s][%d]]"
                 (Qppm_ast.pkind_pretty x.factor.lkind)
                 (fst x.block)
                 (pp (snd x.block))
                 x.at)
             placed)
      in
      (* one statement on its placed factors: its blocks, sides and room *)
      let plan (placed : placed list) : stmt_plan =
        let blocks = blocks_of placed in
        let sides =
          List.map
            (fun ((fam, _) as b) ->
              let d = cat_of fam in
              let product =
                List.filter_map (fun x -> if x.block = b then Some (x.factor.lkind, x.at) else None) placed
              in
              (match row d product with
              | Some _ -> ()
              | None ->
                  refuse "%s: the cat `%s` gives no representative of `%s`" where d.cname
                    (Cat_measure_certificate.product_pretty product));
              (b, d))
            blocks
        in
        let two = List.length blocks = 2 in
        let room =
          List.fold_left (fun n (_, (d : cat_decl)) -> n + (2 * d.cweight)) 0 sides
          + if two then 2 * stitch else 0
        in
        { placed; blocks; cats = List.map (fun (_, (d : cat_decl)) -> d.cname) sides; two; room }
      in
      (* one arm: a statement, or a relay through a hole when the product is on three blocks *)
      let arm_of (placed : placed list) : arm =
        let blocks = blocks_of placed in
        if List.length blocks <= 2 then Direct (plan placed)
        else
          let data (fam, _) = fam <> "LogicalAncilla" in
          let candidates =
            if List.length blocks > 3 then []
            else
              List.concat_map
                (fun src ->
                  match List.filter (fun x -> x.block = src) placed with
                  | [ x ] when data src && (x.factor.lkind = Qppm_ast.X || x.factor.lkind = Qppm_ast.Z) ->
                      List.filter_map
                        (fun dst ->
                          if dst = src || not (data dst) then None
                          else
                            match (x.factor.lkind, holes (fst dst)) with
                            | Qppm_ast.X, h :: _ | Qppm_ast.Z, _ :: h :: _ -> Some (x, dst, h)
                            | _ -> None)
                        blocks
                  | _ -> [])
                blocks
          in
          (* an X factor first: its hole rests in |0>; a Z factor's hole is prepared in |+> *)
          match
            List.stable_sort
              (fun (a, _, _) (b, _, _) ->
                compare (a.factor.lkind <> Qppm_ast.X) (b.factor.lkind <> Qppm_ast.X))
              candidates
          with
          | [] ->
              refuse
                "%s: the product `%s` is on %d blocks; a cat-state measurement is on one block or two, and \
                 no single-qubit X or Z factor of a data block can be relayed through a hole of another"
                where (pretty placed) (List.length blocks)
          | (x, ((dfam, dpatch) as dst), h) :: _ ->
              let letter = x.factor.lkind in
              let conj = if letter = Qppm_ast.X then Qppm_ast.Z else Qppm_ast.X in
              let on_hole kind =
                {
                  factor =
                    { x.factor with lfam = dfam; patch = dpatch; logical = Lit h; lkind = kind; lsel = None };
                  block = dst;
                  at = h;
                }
              in
              let hole = on_hole letter in
              Relay
                {
                  prep = (if letter = Qppm_ast.Z then Some (plan [ on_hole Qppm_ast.X ]) else None);
                  copy = plan [ x; hole ];
                  main = plan (List.map (fun y -> if y == x then hole else y) placed);
                  mbu = plan [ on_hole conj ];
                  src = { x.factor with lsel = None };
                  hole = hole.factor;
                  letter;
                  conj;
                }
      in
      let shape = shape_of ~where ~k_of:(fun fam -> (code_of fam).Code.k) p.Local_plan.target in
      (* an arm's guard: its number and the equations that select it, each a loop of zero or one trip *)
      let arms =
        match shape with
        | Fixed placed -> [ (None, arm_of placed) ]
        | Residues (base, n, at) ->
            List.init n (fun j -> (Some (j, [ (Mod (base, Lit n), j) ]), arm_of (at j)))
        | Trips cases ->
            List.mapi
              (fun j (env, placed) -> (Some (j, List.map (fun (v, k) -> (Var v, k)) env), arm_of placed))
              cases
        | Cases cases -> List.mapi (fun j (equations, placed) -> (Some (j, equations), arm_of placed)) cases
      in
      (* the records of an arm: the outcome's statement first, then a relay's copy, preparation and
         readout of the hole *)
      let stmt_bits (sp : stmt_plan) = if sp.two then 2 else 1 in
      let statements = function
        | Direct sp -> [ sp ]
        | Relay r -> [ r.main; r.copy; r.mbu ] @ Option.to_list r.prep
      in
      let widest =
        List.fold_left (fun n (_, a) -> List.fold_left (fun n sp -> max n sp.room) n (statements a)) 0 arms
      in
      let bits =
        List.fold_left
          (fun n (_, a) -> max n (List.fold_left (fun n sp -> n + stmt_bits sp) 0 (statements a)))
          0 arms
      in
      let resources : Resource_frame.t =
        { syndrome = Lit 0; physical = Lit widest; logical = Lit 0; records = Lit bits; source = Lit 0 }
      in
      let outcome (start : Resource_frame.t) = band start.records 1 in
      let binding ~(start : Resource_frame.t) ~depth =
        match store with
        | Some dst -> SelSrc (dst.Qppm_ast.creg, fold_ (of_gexpr dst.Qppm_ast.cidx))
        | None -> SelBits (CRec, outcome start, depth)
      in
      let body ~(start : Resource_frame.t) ~depth =
        let bit off = SelBits (CRec, band (fold_ (Add (start.records, Lit off))) 1, depth) in
        (* one statement with its records at [off], its decode and the frame update of its stitch *)
        let emit name role (sp : stmt_plan) off =
          Hashtbl.replace made name role;
          let out = band (fold_ (Add (start.records, Lit off))) (stmt_bits sp) in
          let factors = List.map (fun x -> { x.factor with lsel = None }) sp.placed in
          let statement =
            CatMeasure
              {
                cmcats = sp.cats;
                cmname = name;
                cmproducts = [ factors ];
                cmblocks = sp.blocks;
                cmstitch = (if sp.two then stitch else 0);
                cmanc = band start.physical sp.room;
                cmrounds = p.Local_plan.rounds;
                cmout = out;
                cmcommuting = true;
                cmdisjoint = true;
                cmvia = !(Optional_passes.block_frames.cell);
              }
          in
          let flip =
            if not sp.two then []
            else
              let first = List.hd sp.blocks in
              [
                Stmt
                  (CondFrame
                     ( [ bit (off + 1) ],
                       List.filter_map
                         (fun x -> if x.block = first then Some { x.factor with lsel = None } else None)
                         sp.placed ));
              ]
          in
          [ Stmt statement; Stmt (Decode (p.Local_plan.rounds, Some (CRec, out))) ] @ flip
        in
        let frame off kind (f : lfactor) = Stmt (CondFrame ([ bit off ], [ { f with lkind = kind } ])) in
        let one (guard, a) =
          let name =
            Printf.sprintf "%sCat%d%s" block_name id
              (match guard with Some (j, _) -> Printf.sprintf "Arm%d" j | None -> "")
          in
          let role = if guard <> None then Arm else Site in
          let keep =
            match store with
            | Some dst ->
                [
                  Stmt
                    (StoreSrc
                       ( dst.Qppm_ast.creg,
                         fold_ (of_gexpr dst.Qppm_ast.cidx),
                         SelBits (CRec, outcome start, depth) ));
                ]
            | None -> []
          in
          let stmts =
            match a with
            | Direct sp -> emit name role sp 0
            | Relay r ->
                (* the hole takes the factor (module header, "Relays"): copied into it, read in its place,
                   then measured out with the frame updates that restore the factor and the hole *)
                let c0 = stmt_bits r.main in
                let m0 = c0 + stmt_bits r.copy in
                let p0 = m0 + stmt_bits r.mbu in
                (match r.prep with
                | Some sp -> emit (name ^ "Prep") Relayed sp p0 @ [ frame p0 r.letter r.hole ]
                | None -> [])
                @ emit (name ^ "Copy") Relayed r.copy c0
                @ [ frame c0 r.conj r.hole ]
                @ emit name role r.main 0
                @ emit (name ^ "Out") Relayed r.mbu m0
                @ [ frame m0 r.letter r.src; frame m0 r.letter r.hole ]
          in
          let body = seq_all (stmts @ keep) in
          match guard with
          | None -> body
          | Some (j, equations) ->
              (* source names cannot begin with rv_: the binders capture nothing *)
              List.fold_right
                (fun (i, (e, k)) body ->
                  let binder =
                    if i = 0 then Printf.sprintf "rv_catChoice%d_%d" id j
                    else Printf.sprintf "rv_catChoice%d_%d_%d" id j i
                  in
                  ForRange (binder, Lit 0, fold_ (idx_equal e (Lit k)), body))
                (List.mapi (fun i x -> (i, x)) equations)
                body
        in
        seq_all (List.map one arms)
      in
      { Local_plan.resources; body; binding }
    in
    let source p block_name (dst : Qppm_ast.csite) ~source_store =
      Some (provide p block_name (if source_store then Some dst else None))
    in
    let internal p block_name = Some (provide p block_name None) in
    let lowered = Local_plan.with_measurement_provider ~internal source (fun () -> lower ~quiet) in
    (* what it wrote, what is left of the statements it replaces, and the rows the statements name *)
    let used : (string * (Qppm_ast.pkind * int) list, unit) Hashtbl.t = Hashtbl.create 256 in
    let sites = ref 0 and arms = ref 0 and relayed = ref 0 and merges = ref 0 in
    let rec count = function
      | Stmt (CatMeasure c) ->
          (match Hashtbl.find_opt made c.cmname with
          | Some Arm -> incr arms
          | Some Site -> incr sites
          | Some Relayed -> incr relayed
          | None -> ());
          List.iter2
            (fun cat (fam, patch) ->
              List.iter
                (fun (t : ltarget) ->
                  let part =
                    List.filter (fun (f : lfactor) -> f.lfam = fam && fold_ f.patch = fold_ patch) t
                  in
                  let product =
                    List.filter_map
                      (fun (f : lfactor) ->
                        match fold_ f.logical with Lit j -> Some (f.lkind, j) | _ -> None)
                      part
                  in
                  if part <> [] && List.length product = List.length part then
                    Hashtbl.replace used (cat, key product) ())
                c.cmproducts)
            c.cmcats c.cmblocks
      | Stmt (MergeOp _ | MergeBatch _ | CondMerge _ | Surgery _) -> incr merges
      | Seq (a, b) ->
          count a;
          count b
      | ForRange (_, _, _, b) | Guard (_, b) -> count b
      | _ -> ()
    in
    count lowered.Rules1.file.body;
    List.iter (fun (g : gadget) -> count g.gbody) lowered.Rules1.file.gadgets;
    (* the declarations: of each catalog declaration, the rows used *)
    let declared =
      List.filter_map
        (function
          | SCat d -> (
              match List.filter (fun r -> Hashtbl.mem used (d.cname, key r.cglogical)) d.crows with
              | [] -> None
              | rows -> Some (SCat { d with crows = List.mapi (fun i r -> { r with cgindex = i }) rows }))
          | other -> Some other)
        lowered.Rules1.file.fsurgery
    in
    ( { lowered with Rules1.file = { lowered.Rules1.file with fsurgery = declared } },
      [
        Printf.sprintf
          "cat-measure: %d cat-state measurements of literal products, %d residue arms, %d statements of \
           relays, %d declared rows; %d merges or surgeries left as they are"
          !sites !arms !relayed (Hashtbl.length used) !merges;
      ] )
