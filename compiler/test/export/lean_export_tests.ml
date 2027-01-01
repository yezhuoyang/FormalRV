(* Translation-validation fixtures are serialized from the actual Rules1 result.
   Mutations change that result after compilation; no duplicate lowering is used
   to manufacture a supposedly correct target. The Lean checker decides which
   exported programs its currently formalized acceptance predicate supports. *)
open Formalrv_compile
open Gexpr

let fail fmt = Printf.ksprintf failwith fmt
let surface = Code.of_name "surface" 3
let factor ?(reg = Qppm_ast.Q) qubit kind : Qppm_ast.pfactor = { qubit; kind; reg; sel = None }
let slot ?(reg = Qppm_ast.C) cidx : Qppm_ast.csite = { cidx; creg = reg }

let file ?(params = []) ?(gadgets = []) ?(width = Lit 3) ?(bits = Lit 8) body : Qppm_ast.qppm_file =
  {
    params;
    gadgets;
    prog_qubits = Some width;
    prog_bits = Some bits;
    prog_body = Some body;
    code_decl = Some ("surface", 3);
    codes_decl = [];
    witness_decl = None;
  }

let measure axis dst = Qppm_ast.MeasP (axis, dst)
let frame dst wire = Qppm_ast.Cond (dst, Qppm_ast.FrameP [ factor wire Qppm_ast.X ])
let z wire = factor wire Qppm_ast.Z

let joint_source =
  file (Qppm_ast.seq_all [ measure [ z (Lit 0); z (Lit 1) ] (slot (Lit 0)); frame (slot (Lit 0)) (Lit 0) ])

let ordinary_source = file (Qppm_ast.seq_all [ Qppm_ast.Meas (Lit 1, Lit 7); frame (slot (Lit 7)) (Lit 1) ])

let mixed_source =
  file
    (measure
       [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.Y; z (Lit 2) ]
       (slot ~reg:Qppm_ast.M (Lit 0)))

let duplicate_source = file (measure [ z (Lit 0); z (Lit 0) ] (slot (Lit 0)))

let two_source =
  file
    (Qppm_ast.seq_all
       [
         measure [ z (Lit 0); z (Lit 1) ] (slot (Lit 0));
         measure [ z (Lit 1); z (Lit 2) ] (slot (Lit 1));
         frame (slot (Lit 1)) (Lit 2);
       ])

let two_adaptive_source =
  file ~bits:(Lit 1)
    (Qppm_ast.seq_all
       [
         measure [ z (Lit 0); z (Lit 1) ] (slot (Lit 0));
         frame (slot (Lit 0)) (Lit 0);
         measure [ z (Lit 1); z (Lit 2) ] (slot (Lit 0));
         frame (slot (Lit 0)) (Lit 2);
       ])

let two_calls_source =
  let g : Qppm_ast.gadget =
    { gname = "jointZZ"; gparams = [ "a"; "b" ]; gbody = measure [ z (Var "a"); z (Var "b") ] (slot (Lit 0)) }
  in
  file ~gadgets:[ g ] ~bits:(Lit 1)
    (Qppm_ast.seq_all
       [
         Qppm_ast.Call ("jointZZ", [ Lit 0; Lit 1 ], Qppm_ast.MapId);
         Qppm_ast.Call ("jointZZ", [ Lit 1; Lit 2 ], Qppm_ast.MapId);
         frame (slot (Lit 0)) (Lit 2);
       ])

let reverse_call_source =
  let forward : Qppm_ast.gadget = { gname = "leaf"; gparams = []; gbody = Qppm_ast.Meas (Lit 0, Lit 0) } in
  let reverse : Qppm_ast.gadget =
    {
      gname = "!rev!leaf";
      gparams = [];
      gbody = Qppm_ast.seq_all [ Qppm_ast.Meas (Lit 1, Lit 2); Qppm_ast.Meas (Lit 2, Lit 3) ];
    }
  in
  file ~gadgets:[ forward; reverse ]
    (Qppm_ast.seq_all [ Qppm_ast.Call ("!rev!leaf", [], Qppm_ast.MapId); frame (slot (Lit 3)) (Lit 2) ])

let loop_source =
  let g : Qppm_ast.gadget =
    {
      gname = "resetWire";
      gparams = [ "wire"; "record" ];
      gbody =
        Qppm_ast.seq_all
          [ Qppm_ast.Meas (Var "wire", Var "record"); frame (slot (Var "record")) (Var "wire") ];
    }
  in
  file ~params:[ "n" ] ~gadgets:[ g ] ~width:(Var "n") ~bits:(Var "n")
    (Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Call ("resetWire", [ Var "i"; Var "i" ], Qppm_ast.MapId)))

let nested_loop_source =
  let wire = Add (Mul (Var "m", Var "i"), Var "j") in
  {
    loop_source with
    params = [ "n"; "m" ];
    prog_qubits = Some (Mul (Var "n", Var "m"));
    prog_bits = Some (Mul (Var "n", Var "m"));
    prog_body =
      Some
        (Qppm_ast.ForRange
           ( "i",
             Lit 0,
             Var "n",
             Qppm_ast.ForRange
               ("j", Lit 0, Var "m", Qppm_ast.Call ("resetWire", [ wire; wire ], Qppm_ast.MapId)) ));
  }

let direct_loop_source =
  file ~params:[ "n" ] ~width:(Var "n") ~bits:(Var "n")
    (Qppm_ast.ForRange
       ( "i",
         Lit 0,
         Var "n",
         Qppm_ast.seq_all [ Qppm_ast.Meas (Var "i", Var "i"); frame (slot (Var "i")) (Var "i") ] ))

let descending_loop_source =
  {
    direct_loop_source with
    prog_body =
      Some
        (Qppm_ast.ForRangeDown
           ( "i",
             Var "n",
             Qppm_ast.seq_all [ Qppm_ast.Meas (Var "i", Var "i"); frame (slot (Var "i")) (Var "i") ] ));
  }

let parameter_branch_source pred =
  file ~params:[ "n" ] ~width:(Lit 2) ~bits:(Lit 1)
    (Qppm_ast.Ite
       ( pred,
         Qppm_ast.seq_all [ Qppm_ast.Meas (Lit 0, Lit 0); frame (slot (Lit 0)) (Lit 0) ],
         Qppm_ast.seq_all
           [ measure [ factor (Lit 1) Qppm_ast.X ] (slot (Lit 0)); frame (slot (Lit 0)) (Lit 1) ] ))

let parameter_source = parameter_branch_source (PNonzero (Var "n"))

let registers_source =
  let write : Qppm_ast.gadget = { gname = "writeC"; gparams = []; gbody = Qppm_ast.Meas (Lit 0, Lit 0) } in
  file ~gadgets:[ write ]
    (Qppm_ast.seq_all
       [
         Qppm_ast.Meas (Lit 1, Lit 0);
         measure [ z (Lit 1) ] (slot ~reg:Qppm_ast.M (Lit 0));
         Qppm_ast.Call ("writeC", [], Qppm_ast.MapId);
         frame (slot (Lit 0)) (Lit 0);
         frame (slot ~reg:Qppm_ast.M (Lit 0)) (Lit 1);
       ])

let injection_axis_source negative axis =
  let rotation : Qppm_ast.rot_sym = { rneg = negative; rexp = Lit 3; raxis = axis } in
  file (Ppmc.inject_t_rot (Lit 0) (Lit 1) (Lit 2) (Lit 0) rotation)

let injection_source negative = injection_axis_source negative [ z (Lit 0) ]

let y_source =
  file
    (Qppm_ast.seq_all
       [
         Qppm_ast.PrepMagic (Qppm_ast.YPlus, Lit 7);
         measure [ z (Lit 0); factor ~reg:Qppm_ast.Anc (Lit 7) Qppm_ast.Z ] (slot (Lit 0));
       ])

let magic_port_source =
  file
    (Qppm_ast.seq_all
       [
         Qppm_ast.PrepMagic (Qppm_ast.TState, Lit 7);
         measure [ z (Lit 0); factor ~reg:Qppm_ast.Anc (Lit 7) Qppm_ast.Z ] (slot (Lit 0));
         frame (slot (Lit 0)) (Lit 0);
       ])

let lp2_source =
  {
    (file
       (Qppm_ast.seq_all
          [
            measure [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.X ] (slot (Lit 0));
            frame (slot (Lit 0)) (Lit 0);
          ]))
    with
    code_decl = Some ("lp2", 3);
  }

let steane_two_block_source =
  {
    (file
       (Qppm_ast.seq_all
          [ measure [ factor (Lit 0) Qppm_ast.Y; z (Lit 1) ] (slot (Lit 0)); frame (slot (Lit 0)) (Lit 1) ]))
    with
    code_decl = Some ("steane", 3);
  }

let lp2_three_logical_source =
  {
    (file
       (Qppm_ast.seq_all
          [
            measure [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.Y; z (Lit 2) ] (slot (Lit 0));
            frame (slot (Lit 0)) (Lit 2);
          ]))
    with
    code_decl = Some ("lp2", 3);
  }

let ccz_port_source =
  file
    (Qppm_ast.seq_all
       [
         Qppm_ast.PrepMagic (Qppm_ast.CczState, Lit 7);
         measure [ z (Lit 0); factor ~reg:Qppm_ast.Anc (Lit 9) Qppm_ast.Z ] (slot (Lit 0));
       ])

let rotation_source =
  file ~params:[ "e"; "cost"; "a"; "c" ]
    (Qppm_ast.PpmRot
       {
         pneg = true;
         paxis = [ z (Lit 0) ];
         pexp = Var "e";
         pmagic = Var "cost";
         anc_lo = Lit 0;
         anc_hi = Var "a";
         c_lo = Lit 0;
         c_hi = Var "c";
       })

let compile source =
  let name, d = Option.value source.Qppm_ast.code_decl ~default:("surface", 3) in
  let result = Rules1.compile (Code.resolve ~declared:source.Qppm_ast.codes_decl name d) source in
  if result.Rules1.refusals <> [] then fail "fixture has a refused gadget";
  result.Rules1.file

(* Change exactly one matching node, including nodes in retained gadget bodies. *)
let change_first change (target : Qec_ast.qec_file) =
  let changed = ref false in
  let rec walk p =
    if !changed then p
    else
      match change p with
      | Some q ->
          changed := true;
          q
      | None -> (
          match p with
          | Qec_ast.Seq (a, b) ->
              let a = walk a in
              let b = walk b in
              Qec_ast.Seq (a, b)
          | Qec_ast.ForRange (v, lo, hi, b) -> Qec_ast.ForRange (v, lo, hi, walk b)
          | Qec_ast.Guard (sels, b) -> Qec_ast.Guard (sels, walk b)
          | _ -> p)
  in
  let body = walk target.body in
  let gadgets = List.map (fun (g : Qec_ast.gadget) -> { g with gbody = walk g.gbody }) target.gadgets in
  if not !changed then fail "mutation did not find its intended target node";
  { target with body; gadgets }

let change_stmt change =
  change_first (function
    | Qec_ast.Stmt stmt -> Option.map (fun s -> Qec_ast.Stmt s) (change stmt)
    | _ -> None)

let drop_plus = change_first (function Qec_ast.Stmt (Qec_ast.PrepPlus _) -> Some Qec_ast.Skip | _ -> None)

let wrong_plus =
  change_stmt (function
    | Qec_ast.PrepPlus b -> Some (Qec_ast.PrepPlus { lo = Add (b.lo, Lit 1); hi = Add (b.hi, Lit 1) })
    | _ -> None)

let first_pair =
  change_stmt (function
    | Qec_ast.CondFrame (Qec_ast.SelBits (reg, b, depth) :: rest, t) ->
        let lo = Sub (b.hi, Lit (2 * Code.rounds surface)) in
        Some (Qec_ast.CondFrame (Qec_ast.SelBits (reg, { lo; hi = Add (lo, Lit 2) }, depth) :: rest, t))
    | _ -> None)

let wrong_frame =
  change_stmt (function
    | Qec_ast.CondFrame (sels, f :: fs) ->
        let lkind = if f.Qec_ast.lkind = Qppm_ast.X then Qppm_ast.Z else Qppm_ast.X in
        Some (Qec_ast.CondFrame (sels, { f with lkind } :: fs))
    | _ -> None)

let wrong_axis =
  change_stmt (function
    | Qec_ast.MergeOp (f :: fs, m) ->
        let kind = if f.Qec_ast.lkind = Qppm_ast.X then Qppm_ast.Z else Qppm_ast.X in
        Some (Qec_ast.MergeOp ({ f with lkind = kind } :: fs, m))
    | _ -> None)

let consistent_wrong_target (target : Qec_ast.qec_file) =
  let factors t =
    List.map
      (fun (f : Qec_ast.lfactor) ->
        if f.lkind = Qppm_ast.Z && f.patch = Lit 0 then { f with lkind = Qppm_ast.X } else f)
      t
  in
  let rec walk = function
    | Qec_ast.Seq (a, b) -> Qec_ast.Seq (walk a, walk b)
    | Qec_ast.Stmt (Qec_ast.MergeOp (t, m)) -> Qec_ast.Stmt (Qec_ast.MergeOp (factors t, m))
    | Qec_ast.Stmt (Qec_ast.Extract (r, Some e)) ->
        Qec_ast.Stmt (Qec_ast.Extract (r, Some { e with eparents = Option.map factors e.eparents }))
    | Qec_ast.Stmt (Qec_ast.Split (Some s)) ->
        Qec_ast.Stmt (Qec_ast.Split (Some { s with yields = factors s.yields }))
    | p -> p
  in
  { target with body = walk target.body }

(* Change every reference to the measured product, keeping its local descriptor,
   bands, parent list, and split mutually consistent. Source-address matching
   must still reject a different block, logical index, or register family. *)
let map_protocol_addresses change (target : Qec_ast.qec_file) =
  let factors = List.map change in
  let rec walk = function
    | Qec_ast.Seq (a, b) -> Qec_ast.Seq (walk a, walk b)
    | Qec_ast.Stmt (Qec_ast.MergeOp (t, m)) -> Qec_ast.Stmt (Qec_ast.MergeOp (factors t, m))
    | Qec_ast.Stmt (Qec_ast.Extract (r, Some e)) ->
        Qec_ast.Stmt (Qec_ast.Extract (r, Some { e with eparents = Option.map factors e.eparents }))
    | Qec_ast.Stmt (Qec_ast.Split (Some s)) ->
        Qec_ast.Stmt (Qec_ast.Split (Some { s with yields = factors s.yields }))
    | p -> p
  in
  { target with body = walk target.body }

let wrong_addressed_block =
  map_protocol_addresses (fun (f : Qec_ast.lfactor) ->
      { f with patch = (if f.patch = Lit 0 then Lit 1 else if f.patch = Lit 1 then Lit 0 else f.patch) })

let wrong_address_family =
  map_protocol_addresses (fun (f : Qec_ast.lfactor) -> { f with lfam = "UnrelatedData" })

let wrong_address_logical =
  map_protocol_addresses (fun (f : Qec_ast.lfactor) ->
      { f with logical = (if f.logical = Lit 0 then Lit 1 else Lit 0) })

let wrong_split =
  change_stmt (function
    | Qec_ast.Split (Some s) -> Some (Qec_ast.Split (Some { s with sblk = s.sblk ^ "Wrong" }))
    | _ -> None)

let wrong_yields =
  change_stmt (function
    | Qec_ast.Split (Some s) -> Some (Qec_ast.Split (Some { s with yields = [] }))
    | _ -> None)

let overlap_check =
  change_stmt (function
    | Qec_ast.MergeOp (t, Some m) ->
        let width = Sub (m.mcheck_anc.hi, m.mcheck_anc.lo) in
        Some
          (Qec_ast.MergeOp (t, Some { m with mcheck_anc = { lo = m.manc.lo; hi = Add (m.manc.lo, width) } }))
    | _ -> None)

let overlap_parent =
  change_stmt (function
    | Qec_ast.Extract (r, Some e) -> (
        match e.eanc with
        | Some b ->
            Some (Qec_ast.Extract (r, Some { e with eanc = Some { lo = Lit 0; hi = Sub (b.hi, b.lo) } }))
        | None -> None)
    | _ -> None)

let lose_loop = change_first (function Qec_ast.ForRange (_, _, _, b) -> Some b | _ -> None)
let lose_call = change_first (function Qec_ast.Call _ -> Some Qec_ast.Skip | _ -> None)

let change_call_arg index change =
  change_first (function
    | Qec_ast.Call (name, args) ->
        if index >= List.length args then fail "call mutation argument is absent";
        Some (Qec_ast.Call (name, List.mapi (fun i a -> if i = index then change a else a) args))
    | _ -> None)

let wrong_call_actual = change_call_arg 0 (fun x -> Add (x, Lit 1))
let wrong_call_database = change_call_arg 2 (fun x -> Add (x, Lit 1))
let wrong_call_family = change_call_arg 7 (fun _ -> Var "WrongDataFamily")

let alias_nested_call_bases =
  change_first (function
    | Qec_ast.Call (name, args) ->
        Some
          (Qec_ast.Call
             ( name,
               List.mapi
                 (fun i a ->
                   if i >= 3 && i <= 6 then fold (subst_idx [ ("i", Lit 0); ("j", Lit 0) ] a) else a)
                 args ))
    | _ -> None)

let wrong_call_arity =
  change_first (function Qec_ast.Call (name, _ :: args) -> Some (Qec_ast.Call (name, args)) | _ -> None)

let missing_callee (target : Qec_ast.qec_file) = { target with gadgets = [] }

let alias_call_bases (target : Qec_ast.qec_file) =
  let first = ref None and calls = ref 0 in
  let rec walk = function
    | Qec_ast.Seq (a, b) ->
        let a = walk a in
        let b = walk b in
        Qec_ast.Seq (a, b)
    | Qec_ast.Call (name, args) as call -> (
        incr calls;
        match !first with
        | None ->
            first := Some args;
            call
        | Some earlier ->
            Qec_ast.Call (name, List.mapi (fun i a -> if i >= 3 && i <= 6 then List.nth earlier i else a) args)
        )
    | p -> p
  in
  let body = walk target.body in
  if !calls <> 2 then fail "call-base mutation expected exactly two calls";
  { target with body }

let wrong_second_selector (target : Qec_ast.qec_file) =
  let first = ref None and count = ref 0 in
  let rec walk = function
    | Qec_ast.Seq (a, b) ->
        let a = walk a in
        let b = walk b in
        Qec_ast.Seq (a, b)
    | Qec_ast.Stmt (Qec_ast.CondFrame (sels, t)) as p -> (
        incr count;
        match !first with
        | None ->
            first := Some sels;
            p
        | Some earlier -> Qec_ast.Stmt (Qec_ast.CondFrame (earlier, t)))
    | p -> p
  in
  let body = walk target.body in
  if !count <> 2 then fail "second selector mutation expected exactly two frames";
  { target with body }

let wrong_magic =
  change_stmt (function
    | Qec_ast.Magic (kind, count, Some b) ->
        Some (Qec_ast.Magic (kind, count, Some { lo = Add (b.lo, Lit 1); hi = Add (b.hi, Lit 1) }))
    | _ -> None)

let lose_y = change_first (function Qec_ast.Stmt (Qec_ast.PrepState _) -> Some Qec_ast.Skip | _ -> None)

(* Rebase the entire second measurement consistently onto the first one's
   physical, syndrome, and outcome bands. Every local equality remains intact;
   only a checker of freshness across measurements can reject this mutation. *)
let alias_second_surgery (target : Qec_ast.qec_file) =
  let anc_width = 1 + (2 * Code.rounds surface) + (2 * Code.syndrome_width surface) in
  let syn_width = 2 * Code.syndrome_width surface in
  let rec_width = 2 * Code.rounds surface in
  let band n (b : Qec_ast.band) = { Qec_ast.lo = fold (Sub (b.lo, Lit n)); hi = fold (Sub (b.hi, Lit n)) } in
  let splits = ref 0 and active = ref false in
  let selector = function
    | Qec_ast.SelBits (Qec_ast.CRec, b, d) -> Qec_ast.SelBits (Qec_ast.CRec, band rec_width b, d)
    | s -> s
  in
  let rec walk = function
    | Qec_ast.Seq (a, b) ->
        let a = walk a in
        let b = walk b in
        Qec_ast.Seq (a, b)
    | Qec_ast.Stmt (Qec_ast.Split _ as s) ->
        incr splits;
        Qec_ast.Stmt s
    | Qec_ast.Stmt s
      when !active || (!splits >= 1 && match s with Qec_ast.Alloc (Qec_ast.APhys, _) -> true | _ -> false) ->
        active := true;
        Qec_ast.Stmt
          (match s with
          | Qec_ast.Alloc (Qec_ast.APhys, b) -> Qec_ast.Alloc (Qec_ast.APhys, band anc_width b)
          | Qec_ast.PrepPlus b -> Qec_ast.PrepPlus (band anc_width b)
          | Qec_ast.MergeOp (t, Some m) ->
              Qec_ast.MergeOp
                ( t,
                  Some
                    {
                      m with
                      manc = band anc_width m.manc;
                      mcheck_anc = band anc_width m.mcheck_anc;
                      mout = band rec_width m.mout;
                    } )
          | Qec_ast.Extract (r, Some e) ->
              Qec_ast.Extract
                (r, Some { e with edst = band syn_width e.edst; eanc = Option.map (band anc_width) e.eanc })
          | Qec_ast.Decode (r, Some (reg, b)) ->
              Qec_ast.Decode (r, Some (reg, band (if reg = Qec_ast.CRec then rec_width else syn_width) b))
          | Qec_ast.CondFrame (sels, t) -> Qec_ast.CondFrame (List.map selector sels, t)
          | _ -> s)
    | p -> p
  in
  let body = walk target.body in
  if !splits <> 2 then fail "second-surgery mutation expected exactly two surgeries";
  { target with body }

let alias_loop_bands (target : Qec_ast.qec_file) =
  let idx x = fold (subst_idx [ ("i", Lit 0) ] x) in
  let band (b : Qec_ast.band) = { Qec_ast.lo = idx b.lo; hi = idx b.hi } in
  let selector = function Qec_ast.SelBits (r, b, d) -> Qec_ast.SelBits (r, band b, d) | s -> s in
  let rec walk = function
    | Qec_ast.ForRange (v, lo, hi, b) -> Qec_ast.ForRange (v, lo, hi, walk b)
    | Qec_ast.Seq (a, b) -> Qec_ast.Seq (walk a, walk b)
    | Qec_ast.Stmt s ->
        Qec_ast.Stmt
          (match s with
          | Qec_ast.Alloc (r, b) -> Qec_ast.Alloc (r, band b)
          | Qec_ast.PrepPlus b -> Qec_ast.PrepPlus (band b)
          | Qec_ast.MergeOp (t, Some m) ->
              Qec_ast.MergeOp
                (t, Some { m with manc = band m.manc; mcheck_anc = band m.mcheck_anc; mout = band m.mout })
          | Qec_ast.Extract (r, Some e) ->
              Qec_ast.Extract (r, Some { e with edst = band e.edst; eanc = Option.map band e.eanc })
          | Qec_ast.Decode (r, Some (reg, b)) -> Qec_ast.Decode (r, Some (reg, band b))
          | Qec_ast.CondFrame (sels, t) -> Qec_ast.CondFrame (List.map selector sels, t)
          | _ -> s)
    | p -> p
  in
  { target with body = walk target.body }

let positive_sources =
  [
    ("JointZZ", joint_source);
    ("OrdinaryMeas", ordinary_source);
    ("MixedXYZ", mixed_source);
    ("DuplicateIdentity", duplicate_source);
    ("TwoSurgeries", two_source);
    ("ParametricLoopCall", loop_source);
    ("DirectLoop", direct_loop_source);
    ("DescendingLoop", descending_loop_source);
    ("ParameterBranch", parameter_source);
    ("ConstantTrueBranch", parameter_branch_source (PNonzero (Lit 3)));
    ("ConstantFalseBranch", parameter_branch_source (PNonzero (Lit 0)));
    ("TwoAdaptiveUnits", two_adaptive_source);
    ("TwoCalls", two_calls_source);
    ("MaterializedReverseCall", reverse_call_source);
    ("NestedLoopCall", nested_loop_source);
    ("SourceRegisters", registers_source);
    ("TInjection", injection_source false);
    ("TdgInjection", injection_source true);
    ("EncodedY", y_source);
    ("MagicPort", magic_port_source);
    ("LP2SameBlock", lp2_source);
    ("CCZPort", ccz_port_source);
    ("SteaneTwoBlockY", steane_two_block_source);
    ("LP2ThreeLogicalProduct", lp2_three_logical_source);
    ("SymbolicRotation", rotation_source);
  ]

let negative_sources =
  [
    ("MissingPlus", joint_source, drop_plus);
    ("WrongPlusBand", joint_source, wrong_plus);
    ("WrongLastPair", joint_source, first_pair);
    ("WrongMergeAxis", joint_source, wrong_axis);
    ("WrongConditionalFrame", joint_source, wrong_frame);
    ("InternallyConsistentWrongTarget", joint_source, consistent_wrong_target);
    ("WrongSplitName", joint_source, wrong_split);
    ("WrongSplitYield", joint_source, wrong_yields);
    ("OverlappingCheckAncilla", joint_source, overlap_check);
    ("OverlappingParentAncilla", joint_source, overlap_parent);
    ("ReusedSecondSurgeryBands", two_source, alias_second_surgery);
    ("LostLoop", direct_loop_source, lose_loop);
    ("ReusedLoopBands", direct_loop_source, alias_loop_bands);
    ( "AscendingDescendingLoop",
      descending_loop_source,
      change_first (function
        | Qec_ast.ForRange (ordinal, lo, hi, Qec_ast.ForRange (v, _, _, body)) ->
            Some
              (Qec_ast.ForRange
                 (ordinal, lo, hi, Qec_ast.ForRange (v, Var ordinal, Add (Var ordinal, Lit 1), body)))
        | _ -> None) );
    ( "DoubledDescendingLoop",
      descending_loop_source,
      change_first (function
        | Qec_ast.ForRange (ordinal, lo, hi, Qec_ast.ForRange (v, lower, upper, body)) ->
            Some (Qec_ast.ForRange (ordinal, lo, hi, Qec_ast.ForRange (v, lower, Add (upper, Lit 1), body)))
        | _ -> None) );
    ( "DoubledParameterGuard",
      parameter_source,
      change_first (function
        | Qec_ast.ForRange (v, lo, _, body) -> Some (Qec_ast.ForRange (v, lo, Lit 2, body))
        | _ -> None) );
    ( "BothParameterArms",
      parameter_source,
      fun target ->
        let rec walk = function
          | Qec_ast.Seq (a, b) -> Qec_ast.Seq (walk a, walk b)
          | Qec_ast.ForRange (v, lo, _, body) -> Qec_ast.ForRange (v, lo, Lit 1, body)
          | p -> p
        in
        { target with Qec_ast.body = walk target.Qec_ast.body } );
    ( "WrongParameterArm",
      parameter_source,
      change_first (function
        | Qec_ast.Seq (Qec_ast.ForRange (v, lo, hi, a), Qec_ast.ForRange (w, l, h, b)) ->
            Some (Qec_ast.Seq (Qec_ast.ForRange (v, lo, hi, b), Qec_ast.ForRange (w, l, h, a)))
        | _ -> None) );
    ("LostCall", loop_source, lose_call);
    ("WrongCallActual", loop_source, wrong_call_actual);
    ("WrongCallDataBase", loop_source, wrong_call_database);
    ("WrongCallFamily", loop_source, wrong_call_family);
    ("WrongCallArity", loop_source, wrong_call_arity);
    ("MissingCallee", loop_source, missing_callee);
    ("ReusedCallBases", two_calls_source, alias_call_bases);
    ("WrongSecondSelector", two_adaptive_source, wrong_second_selector);
    ("ReusedAdaptiveBands", two_adaptive_source, alias_second_surgery);
    ("LostNestedLoop", nested_loop_source, lose_loop);
    ("ReusedNestedCallBases", nested_loop_source, alias_nested_call_bases);
    ("WrongAddressedBlock", steane_two_block_source, wrong_addressed_block);
    ("WrongAddressFamily", steane_two_block_source, wrong_address_family);
    ("WrongAddressLogical", lp2_three_logical_source, wrong_address_logical);
    ("WrongMagicDestination", magic_port_source, wrong_magic);
    ("MissingEncodedY", y_source, lose_y);
  ]

let qec_text target =
  Qec_print.render target ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n"

let write path content =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () -> output_string ch content)

let read_file path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ch) (fun () -> really_input_string ch (in_channel_length ch))

let parsed_example name =
  let path =
    match List.find_opt Sys.file_exists [ "examples/" ^ name; "../../examples/" ^ name ] with
    | Some path -> path
    | None -> fail "the parsed fixture examples/%s is unavailable" name
  in
  let text = read_file path in
  (text, Qppm_parse.parse_file text)

let check_source_only () =
  let source = joint_source in
  let target = compile source in
  let export ?include_target () =
    Lean_export.artifact_with_text ?include_target ~source_text:"actual parser input"
      ~namespace:"FormalRV.SourceOnlyTest" ~source ~target ~qec_text:(qec_text target) ()
  in
  let full = export () and explicit = export ~include_target:true () in
  let reduced = export ~include_target:false () in
  if full <> explicit then fail "explicit target flag changed the default artifact";
  let lines = String.split_on_char '\n' in
  let has_target artifact = List.exists (String.starts_with ~prefix:"def target :") (lines artifact) in
  if (not (has_target full)) || has_target reduced then
    fail "source-only target declaration selection is incorrect";
  let declarations artifact =
    let rec collect = function
      | header :: value :: rest
        when List.exists
               (fun prefix -> String.starts_with ~prefix header)
               [ "def source :"; "def sourceText :"; "def qecText :" ] ->
          (header, value) :: collect rest
      | _ :: rest -> collect rest
      | [] -> []
    in
    collect (lines artifact)
  in
  let selected = declarations reduced in
  if List.length selected <> 3 || selected <> declarations full then
    fail "source-only export changed source AST, parser input or QEC text";
  if String.length reduced >= String.length full then fail "source-only export did not remove the target AST";
  Printf.printf "source-only export: default and all retained declarations unchanged\n"

let check_refusals () =
  let target = compile joint_source in
  let refuse name thunk =
    match thunk () with
    | _ -> fail "exporter accepted %s without an exact Lean image" name
    | exception Lean_export.Refused _ -> ()
  in
  List.iter
    (fun (name, source) ->
      refuse name (fun () -> Lean_export.artifact ~namespace:"Fixture" ~source ~target ~qec_text:""))
    [
      ("negative natural", file (Qppm_ast.Meas (Lit (-1), Lit 0)));
      ("erased frame angle", file (Qppm_ast.FrameC [ z (Lit 0) ]));
      ("unsupported sum", file ~width:(Sum ("i", Lit 2, Var "i")) Qppm_ast.Nop);
      ("malformed UTF-8", file ~params:[ String.make 1 (Char.chr 255) ] Qppm_ast.Nop);
      ("unsupported control byte", file ~params:[ String.make 1 (Char.chr 1) ] Qppm_ast.Nop);
    ];
  refuse "namespace injection" (fun () ->
      Lean_export.artifact ~namespace:"Bad\naxiom forged : False" ~source:joint_source ~target ~qec_text:"");
  (match Qppm_parse.parse_file "program[q: 1, c: 0]:\n  frame(pi/2^1) Z q[0]\n" with
  | _ -> fail "source parser erased an unsupported frame angle"
  | exception Qppm_parse.Parse_error _ -> ());
  List.iter
    (fun body ->
      match Rules1.compile surface (file body) with
      | _ -> fail "R1 accepted a programmatic FrameC with an erased angle"
      | exception Lowering_context.Refuse1 _ -> ())
    [
      Qppm_ast.FrameC [ z (Lit 0) ];
      Qppm_ast.seq_all
        [ Qppm_ast.Meas (Lit 0, Lit 0); Qppm_ast.Cond (slot (Lit 0), Qppm_ast.FrameC [ z (Lit 0) ]) ];
    ];
  let missing_reverse =
    {
      reverse_call_source with
      gadgets = List.filter (fun (g : Qppm_ast.gadget) -> g.gname = "leaf") reverse_call_source.gadgets;
    }
  in
  match Rules1.compile surface missing_reverse with
  | _ -> fail "R1 resolved an absent materialized reverse through the forward declaration"
  | exception Lowering_context.Refuse1 _ -> ()

let local_helpers =
  {|
open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false
|}

let validation name =
  let local expected =
    Printf.sprintf "theorem local_check : checkBodyLocal = %s := by decide\n#verify_clean local_check\n"
      expected
  in
  match name with
  | "JointZZ" ->
      local "true"
      ^ "theorem selector_check : checkOutcomeSelector = true := by decide\n#verify_clean selector_check\n"
  | "OrdinaryMeas" | "MixedXYZ" | "DuplicateIdentity" | "SourceRegisters" | "ParsedMemory"
  | "ParsedMeasurement" | "LP2SameBlock" | "TwoAdaptiveUnits" | "WrongSecondSelector" | "ReusedAdaptiveBands"
  | "SteaneTwoBlockY" | "LP2ThreeLogicalProduct" ->
      local "true"
  | "TwoSurgeries" ->
      local "true"
      ^ "theorem freshness_check : checkSecondWithHistory = true := by decide\n\
         #verify_clean freshness_check\n"
  | "MissingPlus" | "WrongPlusBand" | "WrongMergeAxis" | "WrongSplitName" | "WrongSplitYield"
  | "OverlappingCheckAncilla" | "OverlappingParentAncilla" ->
      local "false"
  | "WrongAddressedBlock" | "WrongAddressLogical" ->
      local "false"
      ^ "theorem local_address_shape_still_valid :\n\
        \  (match target.codes, readPrefix target.body.spine with\n\
        \   | code :: _, some (p, _) => p.check code target.mergedDecls {}\n\
        \   | _, _ => false) = true := by decide\n\
         #verify_clean local_address_shape_still_valid\n"
  | "WrongAddressFamily" -> local "false"
  | "InternallyConsistentWrongTarget" ->
      local "false"
      ^ "theorem local_shape_still_valid :\n\
        \  (match target.codes, readPrefix target.body.spine with\n\
        \   | code :: _, some (p, _) => p.check code target.mergedDecls {}\n\
        \   | _, _ => false) = true := by decide\n\
         #verify_clean local_shape_still_valid\n"
  | "WrongLastPair" ->
      local "true"
      ^ "theorem selector_rejected : checkOutcomeSelector = false := by decide\n\
         #verify_clean selector_rejected\n"
  | "WrongConditionalFrame" ->
      local "true"
      ^ "theorem selector_still_valid : checkOutcomeSelector = true := by decide\n\
         #verify_clean selector_still_valid\n"
  | "ReusedSecondSurgeryBands" ->
      "theorem reused_bands_rejected : checkSecondWithHistory = false := by decide\n\
       #verify_clean reused_bands_rejected\n"
  | "TInjection" | "TdgInjection" ->
      "theorem first_injection_measurement : checkBodyLocal 2\n\
      \  { ancilla := fun i ↦ if i = 0 then some (\"LogicalAncilla\", 0, 0) else none } = true := by decide\n\
       #verify_clean first_injection_measurement\n"
  | "EncodedY" | "MagicPort" | "WrongMagicDestination" ->
      "theorem first_prepared_port_measurement : checkBodyLocal 2\n\
      \  { ancilla := fun i ↦ if i = 7 then some (\"LogicalAncilla\", 0, 0) else none } = true := by decide\n\
       #verify_clean first_prepared_port_measurement\n"
  | "ParametricLoopCall" | "LostCall" ->
      "theorem local_gadget_measurement :\n\
      \  (match source.gadgets, target.gadgets with\n\
      \   | sg :: _, tg :: _ => checkLocal sg.body tg.gbody {}\n\
      \   | _, _ => false) = true := by decide\n\
       #verify_clean local_gadget_measurement\n"
  | _ ->
      "-- Serialization coverage only: the current local measurement checker does not certify this change.\n"

let whole_validation name =
  let module_ = "FormalRV.Compile.ValidationTraversal" in
  let check ?(env = "{}") expected =
    Printf.sprintf
      "theorem complete_traversal_check :\n\
      \  %s.checkFile source target %s = %s := by decide\n\
       #verify_clean complete_traversal_check\n"
      module_ env expected
  in
  match name with
  | "JointZZ" | "OrdinaryMeas" | "MixedXYZ" | "DuplicateIdentity" | "TwoSurgeries" | "EncodedY" | "MagicPort"
  | "ParsedMeasurement" | "LP2SameBlock" | "CCZPort" | "TwoAdaptiveUnits" | "TwoCalls" | "SourceRegisters"
  | "MaterializedReverseCall" ->
      check "true"
  | "SteaneTwoBlockY" | "LP2ThreeLogicalProduct" -> check "true"
  | "ParsedMemory" -> check ~env:"{ vars := [(\"n\", 0)] }" "true"
  | "MissingPlus" | "WrongPlusBand" | "WrongLastPair" | "WrongMergeAxis" | "WrongConditionalFrame"
  | "InternallyConsistentWrongTarget" | "WrongSplitName" | "WrongSplitYield" | "OverlappingCheckAncilla"
  | "OverlappingParentAncilla" | "ReusedSecondSurgeryBands" | "WrongMagicDestination" | "MissingEncodedY"
  | "WrongSecondSelector" | "ReusedAdaptiveBands" | "ReusedCallBases" ->
      check "false"
  | "WrongAddressedBlock" | "WrongAddressFamily" | "WrongAddressLogical" -> check "false"
  | "DirectLoop" | "ParsedLoop" | "DescendingLoop" ->
      let n = if name = "ParsedLoop" then 3 else 2 in
      let env = Printf.sprintf "{ vars := [(\"n\", %d)] }" n in
      check ~env "true"
      ^ Printf.sprintf
          "theorem missing_loop_parameter_rejected :\n\
          \  %s.checkFile source target {} = false := by decide\n\
           #verify_clean missing_loop_parameter_rejected\n\
           theorem insufficient_loop_budget_rejected :\n\
          \  %s.checkFile source target %s 0 = false := by decide\n\
           #verify_clean insufficient_loop_budget_rejected\n"
          module_ module_ env
  | "ParameterBranch" | "ConstantTrueBranch" | "ConstantFalseBranch" ->
      check ~env:"{ vars := [(\"n\", 2)] }" "true"
      ^ Printf.sprintf
          "theorem zero_parameter_traversal_check :\n\
          \  %s.checkFile source target { vars := [(\"n\", 0)] } = true := by decide\n\
           #verify_clean zero_parameter_traversal_check\n"
          module_
  | "DoubledParameterGuard" | "BothParameterArms" | "WrongParameterArm" ->
      check ~env:"{ vars := [(\"n\", 2)] }" "false"
      ^ Printf.sprintf
          "theorem zero_parameter_mutation_refused :\n\
          \  %s.checkFile source target { vars := [(\"n\", 0)] } = false := by decide\n\
           #verify_clean zero_parameter_mutation_refused\n"
          module_
  | "LostLoop" | "ReusedLoopBands" -> check ~env:"{ vars := [(\"n\", 2)] }" "false"
  | "AscendingDescendingLoop" | "DoubledDescendingLoop" -> check ~env:"{ vars := [(\"n\", 2)] }" "false"
  | "ParametricLoopCall" ->
      let env = "{ vars := [(\"n\", 2)] }" in
      check ~env "true"
      ^ Printf.sprintf
          "theorem insufficient_call_fuel_rejected :\n\
          \  %s.checkFile source target %s 1000 0 = false := by decide\n\
           #verify_clean insufficient_call_fuel_rejected\n"
          module_ env
  | "NestedLoopCall" ->
      let env = "{ vars := [(\"n\", 2), (\"m\", 2)] }" in
      check ~env "true"
      ^ Printf.sprintf
          "theorem missing_inner_loop_parameter_rejected :\n\
          \  %s.checkFile source target { vars := [(\"n\", 2)] } = false := by decide\n\
           #verify_clean missing_inner_loop_parameter_rejected\n"
          module_
  | "LostNestedLoop" | "ReusedNestedCallBases" -> check ~env:"{ vars := [(\"n\", 2), (\"m\", 2)] }" "false"
  | "LostCall" | "WrongCallActual" | "WrongCallDataBase" | "WrongCallFamily" | "WrongCallArity"
  | "MissingCallee" ->
      check ~env:"{ vars := [(\"n\", 2)] }" "false"
  | _ -> "-- Compound adaptive injections and symbolic synthesis are not accepted by this traversal.\n"

let adaptive_validation name =
  let accepted = List.mem name [ "JointZZ"; "OrdinaryMeas"; "ParsedMeasurement" ] in
  let rejected =
    List.mem name [ "WrongLastPair"; "InternallyConsistentWrongTarget"; "WrongConditionalFrame" ]
  in
  if not (accepted || rejected) then ""
  else
    let declarations =
      {|
private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
|}
    in
    let check =
      Printf.sprintf
        "theorem adaptive_check :\n\
        \  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = %s := by decide\n\
         #verify_clean adaptive_check\n"
        (if accepted then "true" else "false")
    in
    declarations ^ check
    ^
    if not accepted then ""
    else
      {|
theorem adaptive_quantum_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (hvalid : ∀ tgt, readTarget target.body = some tgt →
      (tgt.protocol.plan model adaptiveCode {}).ValidFor s.quantum) :
    denoteTarget model adaptiveCode {} adaptiveSource target.body s b =
      denoteSource model adaptiveCode {} adaptiveSource s b := by
  exact checked_adaptive_correct model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s b adaptive_check hvalid

theorem adaptive_record_preserved {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s out : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (src : SourceUnit) (hs : readSource adaptiveSource = some src)
    (hout : denoteTarget model adaptiveCode {} adaptiveSource target.body s b = some out) :
    out.records src.destination.reg (recordIndex {} src.destination) = b := by
  exact checked_adaptive_record model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s out b src hs adaptive_check hout

#verify_clean adaptive_quantum_correct
#verify_clean adaptive_record_preserved
|}

let sequence_validation name =
  let accepted = name = "TwoAdaptiveUnits" in
  if not (accepted || List.mem name [ "WrongSecondSelector"; "ReusedAdaptiveBands" ]) then ""
  else
    let declarations =
      {|
open FormalRV.Compile.ValidatedSequence

private def sequenceCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def sequenceSource : QParamPPMAST := source.progBody.getD .nop
private def sequenceSegments : List Segment := [0, 1].map fun i ↦ {
  source := (FormalRV.Compile.ValidatedAdaptive.sourceSpine sequenceSource).drop (i * 2)
    |>.take 2 |>.foldr QParamPPMAST.app .nop
  target := target.body.spine.drop (i * 9) |>.take 9 |>.foldr Prog.seq .skip }
|}
    in
    let check =
      Printf.sprintf
        "theorem sequence_check :\n\
        \  check sequenceCode target.mergedDecls {} sequenceSource target.body sequenceSegments = %s := by \
         decide\n\
         #verify_clean sequence_check\n"
        (if accepted then "true" else "false")
    in
    declarations ^ check
    ^
    if not accepted then ""
    else
      {|
theorem missing_segment_rejected :
    check sequenceCode target.mergedDecls {} sequenceSource target.body
      (sequenceSegments.take 1) = false := by decide

theorem duplicated_segment_rejected :
    check sequenceCode target.mergedDecls {} sequenceSource target.body
      (sequenceSegments ++ sequenceSegments) = false := by decide

theorem sequence_quantum_and_records_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (outcomes : List Bool)
    (hready : Ready model sequenceCode {} sequenceSegments s) :
    denoteTarget model sequenceCode {} target.body sequenceSegments s outcomes =
      denoteSource model sequenceCode {} sequenceSource
        (sequenceSegments.map Segment.source) s outcomes := by
  exact checked_sequence_correct model sequenceCode target.mergedDecls {} sequenceSource
    target.body sequenceSegments s outcomes sequence_check hready

theorem sequence_correct_from_initial_codespace {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d) (checks : List (Matrix d d ℂ))
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (outcomes : List Bool)
    (hlaws : ∀ part ∈ sequenceSegments, OperatorLaws model sequenceCode {} checks part)
    (hs : FormalRV.QParamPPM.Instrument.CodeSpace checks s) :
    denoteTarget model sequenceCode {} target.body sequenceSegments s outcomes =
      denoteSource model sequenceCode {} sequenceSource
        (sequenceSegments.map Segment.source) s outcomes := by
  exact checked_sequence_correct_of_codespace model sequenceCode target.mergedDecls {}
    sequenceSource target.body sequenceSegments checks s outcomes sequence_check hlaws hs

#verify_clean missing_segment_rejected
#verify_clean duplicated_segment_rejected
#verify_clean sequence_quantum_and_records_correct
#verify_clean sequence_correct_from_initial_codespace
|}

let injection_audit_sources =
  [
    ("TRepeated", injection_axis_source false [ z (Lit 0); z (Lit 0); z (Lit 0) ]);
    ("TdgRepeated", injection_axis_source true [ z (Lit 0); z (Lit 0); z (Lit 0) ]);
    ("TCancelled", injection_axis_source false [ z (Lit 0); z (Lit 0) ]);
    ("TdgCancelled", injection_axis_source true [ z (Lit 0); z (Lit 0) ]);
  ]

let injection_audit_mutations =
  [
    ("InjectionMissingPlus", injection_source false, drop_plus);
    ("InjectionWrongFrame", injection_source false, wrong_frame);
    ("InjectionWrongAxis", injection_source false, wrong_axis);
    ( "InjectionWrongXReadout",
      injection_source false,
      change_stmt (function
        | Qec_ast.MergeOp ([ f ], m) when f.Qec_ast.lfam = "LogicalAncilla" ->
            Some (Qec_ast.MergeOp ([ { f with lkind = Qppm_ast.Z } ], m))
        | _ -> None) );
    ( "InjectionLostGuard",
      injection_source false,
      change_first (function Qec_ast.Guard (_, body) -> Some body | _ -> None) );
    ("InjectionLostPreparation", injection_source true, lose_y);
    ( "InjectionLostT",
      injection_source false,
      change_first (function Qec_ast.Stmt (Qec_ast.Magic _) -> Some Qec_ast.Skip | _ -> None) );
    ( "InjectionLostRepair",
      injection_source true,
      change_first (function
        | Qec_ast.Stmt (Qec_ast.PrepState (_, Qec_ast.PFresh b)) when fold b.Qec_ast.lo = Lit 2 ->
            Some Qec_ast.Skip
        | _ -> None) );
    ( "InjectionWrongSign",
      injection_source true,
      change_first (function Qec_ast.Stmt (Qec_ast.Frame _) -> Some Qec_ast.Skip | _ -> None) );
    ( "InjectionWrongSelector",
      injection_source true,
      change_first (function
        | Qec_ast.Guard (_, body) ->
            Some (Qec_ast.Guard ([ Qec_ast.SelBits (Qec_ast.CRec, { lo = Lit 0; hi = Lit 1 }, 0) ], body))
        | _ -> None) );
  ]

let symbolic_rotation_source negative cancel =
  let axis =
    if cancel then [ factor (Lit 0) Qppm_ast.Y; factor (Lit 0) Qppm_ast.Y ]
    else [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.Y; z (Lit 2) ]
  in
  file ~params:[ "e" ]
    (Qppm_ast.PpmRot
       {
         pneg = negative;
         paxis = axis;
         pexp = Var "e";
         pmagic = Lit 5;
         anc_lo = Lit 0;
         anc_hi = Lit 2;
         c_lo = Lit 0;
         c_hi = Lit 4;
       })

let rotation_alias_source =
  file ~params:[ "e"; "a"; "b" ]
    (Qppm_ast.PpmRot
       {
         pneg = false;
         paxis = [ factor (Var "a") Qppm_ast.X; factor (Var "b") Qppm_ast.Z ];
         pexp = Var "e";
         pmagic = Lit 5;
         anc_lo = Lit 0;
         anc_hi = Lit 2;
         c_lo = Lit 0;
         c_hi = Lit 4;
       })

let rotation_lp2_source = { (symbolic_rotation_source false false) with code_decl = Some ("lp2", 3) }

let rotation_audit_sources =
  [
    ("RotationPositive", symbolic_rotation_source false false);
    ("RotationNegative", symbolic_rotation_source true false);
    ("RotationIdentity", symbolic_rotation_source false true);
    ("RotationNegativeIdentity", symbolic_rotation_source true true);
    ("RotationSymbolicAlias", rotation_alias_source);
    ("RotationLogicalPorts", rotation_lp2_source);
  ]

let rotation_audit_mutations =
  let source = symbolic_rotation_source true false in
  [
    ( "RotationWrongSign",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rneg = not r.rneg })
        | _ -> None) );
    ( "RotationWrongExponent",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rexp = Add (r.rexp, Lit 1) })
        | _ -> None) );
    ( "RotationWrongMagic",
      source,
      change_stmt (function Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rmagic = Lit 6 }) | _ -> None)
    );
    ( "RotationWrongAncilla",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with ranc = { lo = Lit 1; hi = Lit 3 } })
        | _ -> None) );
    ( "RotationWrongRecords",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rbits = { lo = Lit 1; hi = Lit 6 } })
        | _ -> None) );
    ( "RotationWrongRounds",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rrounds = Lit 1 })
        | _ -> None) );
    ( "RotationWrongAxis",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r ->
            Some
              (Qec_ast.PpmRot
                 { r with raxis = List.map (fun f -> { f with Qec_ast.lkind = Qppm_ast.Z }) r.raxis })
        | _ -> None) );
    ( "RotationWrongLogical",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r ->
            Some
              (Qec_ast.PpmRot
                 { r with raxis = List.map (fun f -> { f with Qec_ast.logical = Lit 1 }) r.raxis })
        | _ -> None) );
    ( "RotationLostOperation",
      source,
      change_first (function Qec_ast.Stmt (Qec_ast.PpmRot _) -> Some Qec_ast.Skip | _ -> None) );
  ]

let parametric_rotation_body =
  Qppm_ast.PpmRot
    {
      pneg = false;
      paxis = [ z (Lit 0) ];
      pexp = Var "e";
      pmagic = Lit 5;
      anc_lo = Lit 0;
      anc_hi = Lit 2;
      c_lo = Lit 0;
      c_hi = Lit 4;
    }

let parametric_rotation_loop =
  file ~params:[ "n"; "e" ] ~width:(Lit 1) ~bits:(Lit 0)
    (Qppm_ast.ForRange ("i", Lit 0, Var "n", parametric_rotation_body))

let parametric_audit_sources =
  [
    ("ParametricRotationLoop", parametric_rotation_loop);
    ( "ParametricRotationNested",
      {
        parametric_rotation_loop with
        params = [ "n"; "m"; "e" ];
        prog_body =
          Some
            (Qppm_ast.ForRange
               ("i", Lit 0, Var "n", Qppm_ast.ForRange ("j", Lit 0, Var "m", parametric_rotation_body)));
      } );
    ( "ParametricRotationCall",
      {
        parametric_rotation_loop with
        gadgets = [ { Qppm_ast.gname = "rotate"; gparams = [ "e" ]; gbody = parametric_rotation_body } ];
        prog_body =
          Some
            (Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Call ("rotate", [ Var "e" ], Qppm_ast.MapId)));
      } );
    ( "ParametricRotationContinuation",
      {
        parametric_rotation_loop with
        gadgets = [ { Qppm_ast.gname = "rotate"; gparams = [ "e" ]; gbody = parametric_rotation_body } ];
        prog_body =
          Some
            (Qppm_ast.App
               ( Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Call ("rotate", [ Var "e" ], Qppm_ast.MapId)),
                 Qppm_ast.FrameP [ z (Lit 0) ] ));
      } );
  ]

let parametric_audit_mutations =
  [
    ( "ParametricRotationOverlap",
      parametric_rotation_loop,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with ranc = { lo = Lit 0; hi = Lit 2 } })
        | _ -> None) );
    ( "ParametricRotationRecordOverlap",
      parametric_rotation_loop,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rbits = { lo = Lit 0; hi = Lit 4 } })
        | _ -> None) );
  ]

let () =
  let audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--injection-audit" in
  let rotation_audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--rotation-audit" in
  let parametric_audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--parametric-audit" in
  let corpus_audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--corpus-parametric-audit" in
  let separate = audit || rotation_audit || parametric_audit || corpus_audit in
  let output, include_checks, individual =
    match Array.to_list Sys.argv with
    | [ _; "--check-exporter" ] -> (None, true, false)
    | [ _; "--syntax-only"; dir ] when Sys.file_exists dir && Sys.is_directory dir -> (Some dir, false, true)
    | [ _; "--corpus-parametric-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--parametric-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--rotation-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--injection-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--aggregate-only"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, true, false)
    | [ _; dir ] when Sys.file_exists dir && Sys.is_directory dir -> (Some dir, true, true)
    | _ ->
        fail
          "usage: lean_export_tests [--syntax-only | --aggregate-only] <existing-output-directory> | \
           --check-exporter"
  in
  check_refusals ();
  check_source_only ();
  if audit then
    List.iter
      (fun negative ->
        let source = injection_axis_source negative [ factor (Lit 0) Qppm_ast.X; z (Lit 0) ] in
        match Rules1.compile surface source with
        | _ -> fail "R1 accepted aliased X/Z injection factors"
        | exception Lowering_context.Refuse1 _ -> ())
      [ false; true ];
  let manifest = Buffer.create 1024 in
  let aggregate = Buffer.create 65536 in
  Buffer.add_string aggregate "import FormalRV.QParamQEC.Syntax\n";
  if include_checks then
    Buffer.add_string aggregate
      "import FormalRV.Compile.Validation.TranslationValidation\n\
       import FormalRV.Compile.Validation.ValidationTraversal\n\
       import FormalRV.Compile.Validation.ValidatedAdaptive\n\
       import FormalRV.Compile.Validation.ValidatedSequence\n";
  let emit ?source_text valid name source target =
    let namespace = "FormalRV.CompilerExportTests." ^ name in
    let artifact =
      Lean_export.artifact_with_text
        ~imports:
          (if include_checks then
             [
               "FormalRV.Compile.Validation.TranslationValidation";
               "FormalRV.Compile.Validation.ValidationTraversal";
               "FormalRV.Compile.Validation.ValidatedAdaptive";
               "FormalRV.Compile.Validation.ValidatedSequence";
             ]
           else [])
        ~namespace ?source_text ~source ~target ~qec_text:(qec_text target) ()
    in
    let artifact =
      if parametric_audit || corpus_audit then
        let chars =
          qec_text target |> String.to_seq |> List.of_seq
          |> List.map (Printf.sprintf "%C")
          |> String.concat ", "
        in
        artifact ^ "\nnamespace " ^ namespace ^ "\ndef qecChars : String :=\n  String.ofList [" ^ chars
        ^ "]\nend " ^ namespace ^ "\n"
      else artifact
    in
    let artifact =
      if include_checks then
        artifact ^ "\nnamespace " ^ namespace ^ "\n" ^ local_helpers ^ "\n" ^ validation name ^ "\n"
        ^ whole_validation name ^ "\n" ^ adaptive_validation name ^ "\n" ^ sequence_validation name ^ "\nend "
        ^ namespace ^ "\n"
      else artifact
    in
    if individual then Option.iter (fun dir -> write (Filename.concat dir (name ^ ".lean")) artifact) output;
    String.split_on_char '\n' artifact
    |> List.iter (fun line ->
           if not (String.length line >= 7 && String.sub line 0 7 = "import ") then (
             Buffer.add_string aggregate line;
             Buffer.add_char aggregate '\n'));
    Buffer.add_string manifest (Printf.sprintf "%s\t%s\n" name (if valid then "original" else "mutated"))
  in
  let originals =
    if corpus_audit then []
    else if audit then injection_audit_sources
    else if rotation_audit then rotation_audit_sources
    else if parametric_audit then parametric_audit_sources
    else positive_sources
  in
  let mutations =
    if corpus_audit then []
    else if audit then injection_audit_mutations
    else if rotation_audit then rotation_audit_mutations
    else if parametric_audit then parametric_audit_mutations
    else negative_sources
  in
  List.iter (fun (name, source) -> emit true name source (compile source)) originals;
  if corpus_audit then
    List.iter
      (fun (name, relative) ->
        let path =
          match
            List.find_opt Sys.file_exists
              [ "../../FormalRV/Examples/" ^ relative; "FormalRV/Examples/" ^ relative ]
          with
          | Some path -> path
          | None -> fail "corpus fixture %s is unavailable" relative
        in
        let source_text = Artifact_io.read_file path in
        let source = Qppm_parse.parse_file source_text in
        emit ~source_text true name source (compile source))
      [ ("CorpusLoopMerge", "QParamPPM/LoopMerge.qppm"); ("CorpusGadgetLoop", "QParamPPM/GadgetLoop.qppm") ];

  List.iter
    (fun (name, path) ->
      let source_text, source = parsed_example path in
      emit ~source_text true name source (compile source))
    (if separate then []
     else
       [
         ("ParsedMemory", "memory.qppm");
         ("ParsedMeasurement", "checked_measurement.qppm");
         ("ParsedLoop", "checked_loop.qppm");
       ]);
  List.iter
    (fun (name, source, mutate) ->
      let original = compile source in
      let target = mutate original in
      if target = original then fail "mutation %s did not change actual compiled output" name;
      emit false name source target)
    mutations;
  Option.iter
    (fun dir ->
      write
        (Filename.concat dir
           (if corpus_audit then "CorpusParametricManifest.tsv"
            else if parametric_audit then "ParametricManifest.tsv"
            else "manifest.tsv"))
        (Buffer.contents manifest))
    output;
  Option.iter
    (fun dir ->
      write
        (Filename.concat dir
           (if corpus_audit then "CorpusParametricFixtures.lean"
            else if audit then "InjectionAxisFixtures.lean"
            else if rotation_audit then "RotationFixtures.lean"
            else if parametric_audit then "ParametricFixtures.lean"
            else "AllFixtures.lean"))
        (Buffer.contents aggregate))
    output;
  Printf.printf
    "serialized %d original compiler ASTs and %d target mutations; 10 parser/R1/export refusal controls \
     passed; Lean acceptance is checked separately\n"
    (List.length originals + if corpus_audit then 2 else if separate then 0 else 3)
    (List.length mutations);
  if audit then Printf.printf "2 aliased mixed-axis injection refusals passed\n"
