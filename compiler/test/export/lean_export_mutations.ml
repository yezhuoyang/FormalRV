(* Faults planted in compiled programs, and the programs with one fault each. *)

open Formalrv_compile
open Gexpr
open Lean_export_sources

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
