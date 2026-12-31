(* Validate the original scalar syntax before folding, family erasure or zero-trip removal.
   Tables are separate inputs: this checks their scalar indices, not table availability. *)
open Qec_ast
open Gexpr

let band b = [ b.lo; b.hi ]

let rec selectors s =
  List.concat_map
    (function
      | SelBits (_, b, _) -> band b | SelSeam -> [] | SelSrc (_, i) -> [ i ] | SelNot x -> selectors [ x ])
    s

let factor f = [ f.patch; f.logical ] @ match f.lsel with Some s -> selectors [ s ] | None -> []
let target t = List.concat_map factor t
let optional f = function None -> [] | Some x -> f x

let statement = function
  | Alloc (_, b) | PrepPlus b | PrepState (_, (PFresh b | PFreshOf (_, b))) -> band b
  | PrepState (_, PLogical f) -> factor f
  | Request (RCells sites) -> List.concat_map (fun (a, b) -> [ a; b ]) sites
  | Request (RRect (a, b, c)) -> [ a; b; c ]
  | MergeOp (t, m) ->
      target t
      @ optional
          (fun m ->
            band m.manc @ band m.mcheck_anc @ band m.mout
            @ match m.mfan with Some fn -> [ fn.flo; fn.fhi ] | None -> [])
          m
  | CondMerge (s, a, b) -> selectors s @ target a @ target b
  | MergeBatch (ts, m) ->
      List.concat_map target ts @ optional (fun m -> band m.manc @ band m.mcheck_anc @ band m.mout) m
  | Extract (r, s) ->
      r
      :: optional
           (fun s ->
             [ s.eblk.blk; s.eblk.log ] @ band s.edst @ optional band s.eanc @ optional target s.eparents)
           s
  | Split s -> optional (fun s -> target s.yields) s
  | Release -> []
  | Decode (r, b) -> r :: optional (fun (_, b) -> band b) b
  | Magic (_, n, b) -> n :: optional band b
  | Frame t | CliffordFrame { cfaxis = t; _ } -> target t
  | CondFrame (s, t) -> selectors s @ target t
  | MeasLogical (f, b) -> factor f @ band b
  | ParityRec (_, n, _, _, b) -> n :: band b
  | StoreSrc (_, i, s) -> i :: selectors [ s ]
  | PpmRot r -> [ r.rexp; r.rmagic; r.rrounds ] @ target r.raxis @ band r.ranc @ band r.rbits
  | Surgery x ->
      List.concat_map target (surgery_products ~products:x.products ~pfam:x.pfam)
      @ List.map snd (surgery_blocks ~blocks:x.blocks ~bfam:x.bfam)
      @ band x.sanc @ band x.sout
  | ExtractSurgery (_, r, u, s) -> (r :: band u) @ band s
  | SplitSurgery (ts, f, _, b) -> List.concat_map target (surgery_products ~products:ts ~pfam:f) @ band b
  | Transversal x -> List.concat_map factor x.tblocks
  | TransversalFan x -> factor x.ucover @ [ x.ufan.flo; x.ufan.fhi ]
  | CatMeasure x ->
      List.concat_map target x.cmproducts @ List.map snd x.cmblocks @ [ x.cmrounds ] @ band x.cmanc
      @ band x.cmout

let totals t = [ t.t_bits; t.t_anc; t.t_qubits ]

let validate (file : qec_file) =
  let exception Invalid of string in
  let reject where text = raise (Invalid (where ^ ": " ^ text)) in
  let unique where names =
    try Sys_scope.unique where names with Sys_scope.Invalid message -> raise (Invalid message)
  in
  let rec expressions where scope es =
    let rec walk = function
      | [] -> ()
      | Lit n :: rest ->
          if n < 0 then reject where "negative scalar literal";
          walk rest
      | Var n :: rest ->
          if not (List.mem n scope) then reject where ("unbound source scalar `" ^ n ^ "`");
          walk rest
      | (Arr (_, i) | TableMax (_, i)) :: rest -> walk (i :: rest)
      | (Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b)) :: rest ->
          walk (a :: b :: rest)
      | IfLt (a, b, c, d) :: rest -> walk (a :: b :: c :: d :: rest)
      | RecBand (a, b, c) :: rest -> walk (a :: b :: c :: rest)
      (* the binder of a sum is in scope in its body only *)
      | Sum (v, hi, body) :: rest ->
          walk [ hi ];
          expressions where (v :: scope) [ body ];
          walk rest
    in
    walk es
  in
  try
    unique "QEC parameters" file.params;
    unique "QEC witness" (List.map fst file.witness);
    List.iter
      (fun (name, value) ->
        if not (List.mem name file.params) then reject "QEC witness" ("undeclared scalar `" ^ name ^ "`");
        if value < 0 then reject "QEC witness" "negative scalar value")
      file.witness;
    let declarations = Hashtbl.create 32 in
    List.iter
      (fun g ->
        if Hashtbl.mem declarations g.gname then reject "QEC gadgets" ("duplicate `" ^ g.gname ^ "`");
        Hashtbl.add declarations g.gname g.gformals)
      file.gadgets;
    let formals where scope fs =
      unique where (List.map (function FIdx n | FFam (_, _, n) -> n) fs);
      expressions where scope (List.filter_map (function FFam (_, n, _) -> Some n | FIdx _ -> None) fs)
    in
    let program where scope p =
      let rec walk = function
        | [] -> ()
        | (_, Skip) :: rest -> walk rest
        | (scope, Stmt (ParityRec (v, _, m, s, _) as st)) :: rest ->
            expressions where scope (statement st);
            if List.mem v scope then reject where ("parity binder `" ^ v ^ "` shadows an active scalar");
            expressions where (v :: scope) (m :: selectors s);
            walk rest
        | (scope, Stmt (MergeOp (_, Some { mfan = Some fn; _ }) as st)) :: rest ->
            expressions where scope (statement st);
            if List.mem fn.fbinder scope then
              reject where ("fan binder `" ^ fn.fbinder ^ "` shadows an active scalar");
            expressions where (fn.fbinder :: scope) ((fn.fmask :: Option.to_list fn.frec) @ factor fn.ffactor);
            walk rest
        | (scope, Stmt s) :: rest ->
            expressions where scope (statement s);
            walk rest
        | (scope, Seq (a, b)) :: rest -> walk ((scope, a) :: (scope, b) :: rest)
        | (scope, Guard (s, b)) :: rest ->
            expressions where scope (selectors s);
            walk ((scope, b) :: rest)
        | (scope, ForRange (v, lo, hi, b)) :: rest ->
            expressions (where ^ "/loop bounds") scope [ lo; hi ];
            if List.mem v scope then reject where ("loop binder `" ^ v ^ "` shadows an active scalar");
            walk ((v :: scope, b) :: rest)
        | (scope, Call (name, args)) :: rest ->
            let fs =
              match Hashtbl.find_opt declarations name with
              | Some fs -> fs
              | None -> reject where ("unknown QEC gadget `" ^ name ^ "`")
            in
            let bindings =
              match Qec_call_arguments.project_identity fs args with
              | Ok bs -> bs
              | Error msg -> reject (where ^ "/call " ^ name) msg
            in
            expressions (where ^ "/call " ^ name) scope (List.map snd bindings);
            walk rest
      in
      walk [ (scope, p) ]
    in
    List.iter
      (fun g ->
        let scope = Qec_call_arguments.scalar_names g.gformals @ file.params in
        let where = "QEC gadget " ^ g.gname in
        formals where scope g.gformals;
        expressions where scope (totals g.gtotals);
        program where scope g.gbody)
      file.gadgets;
    formals "QEC program signature" file.params file.prog_formals;
    List.iter
      (function
        | FIdx name when not (List.mem name file.params) ->
            reject "QEC program signature" ("scalar `" ^ name ^ "` needs a global parameter declaration")
        | _ -> ())
      file.prog_formals;
    expressions "QEC program bounds" file.params
      (totals file.ftotals
      @ optional (fun x -> [ x ]) file.prog_q
      @ optional (fun x -> [ x ]) file.prog_c
      @ optional (fun x -> [ x ]) file.prog_anc);
    program "QEC program" file.params file.body;
    Ok ()
  with Invalid message -> Error message
