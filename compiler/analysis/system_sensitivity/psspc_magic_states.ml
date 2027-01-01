(* PSSPC: T and CCZ gates by states that a factory delivers. *)

open Formalrv_compile
open Qppm_ast
open Gexpr

(* Appendix D step 1: phase kickback from an external synthesis qubit. The
   algorithm only sees M(P Z_s) and a Pauli correction. All S corrections are on
   s. Each helper owns five local ancilla slots and ten private M records; the
   normal call allocator supplies fresh instances, just as for existing P6
   gadgets. No global record/ancilla offsets are guessed. *)
let external_t (r : rot_sym) =
  let a i = Lit i and m i = Ppmc.m_at (Lit 0) i in
  let anc kind i = { qubit = a i; kind; reg = Anc; sel = None } in
  let synth = [ anc Z 0 ] in
  let quarter negative site record =
    Ppmc.quarter_rot (a site) (a record) { raxis = synth; rneg = negative; rexp = Lit 2 }
  in
  let choice = if r.rneg then CondNot (m 2, quarter true 4 7) else Cond (m 2, quarter true 4 7) in
  seq_all
    [
      PrepMagic (YPlus, a 0);
      quarter true 1 0;
      MeasP (r.raxis @ [ anc Z 0 ], m 2);
      Ppmc.inject_t_rot (a 2) (a 3) (a 3) (a 3) { raxis = synth; rneg = false; rexp = Lit 3 };
      choice;
      MeasP ([ anc X 0 ], m 9);
      Cond (m 9, FrameP r.raxis);
    ]

(* Appendix D's three-qubit diagonal phase kickback. The three data/synthesis
   parities copy Z-basis labels into private plus states. Correcting the copy
   bits before synthesis leaves only Pauli corrections on the algorithm.
   The existing Jones helper performs all four T injections on synthesis
   qubits; no opaque CCZ factory or new service contract is introduced. *)
(* Signed commuting axes describe the three joint eigenvalue bits. A negative
   axis flips its copied synthesis bit; the final Pauli correction differs only
   by a branch-global sign. Validate support and commutation before emitting. *)
let external_ccz_axes ~distinct ~bounds signed_axes =
  let axes = List.map snd signed_axes in
  if
    List.length axes <> 3
    || List.exists (fun axis -> axis = [] || List.exists (fun f -> f.reg <> Q || f.sel <> None) axis) axes
  then raise (Frame_quarters.Refused "external CCZ requires three nonempty unselected data axes");
  let keys = Frame_quarters.sites ~distinct ~bounds axes in
  List.iter
    (fun axis ->
      if List.length (List.sort_uniq compare (List.map Frame_quarters.site axis)) <> List.length axis then
        raise (Frame_quarters.Refused "external CCZ axis repeats a data wire"))
    axes;
  let paulis = List.map (Frame_quarters.pauli keys) axes in
  List.iter
    (fun p ->
      List.iter
        (fun q ->
          if not (Surgery_algebra.commute p q) then
            raise (Frame_quarters.Refused "external CCZ axes do not commute"))
        paulis)
    paulis;
  let anc kind i = { qubit = Lit i; kind; reg = Anc; sel = None } and m i = Ppmc.m_at (Lit 0) i in
  let plus =
    List.init 3 (fun i ->
        seq_all
          [
            PrepMagic (YPlus, Lit i);
            Ppmc.quarter_rot (Lit (3 + i)) (Lit (2 * i)) { rneg = true; rexp = Lit 2; raxis = [ anc Z i ] };
          ])
  in
  let couple =
    List.mapi
      (fun i (negative, axis) ->
        let correction = FrameP [ anc X i ] in
        seq_all
          [
            MeasP (axis @ [ anc Z i ], m (6 + i));
            (if negative then CondNot (m (6 + i), correction) else Cond (m (6 + i), correction));
          ])
      signed_axes
  in
  let hadamard base records =
    let rotations =
      List.map
        (fun r -> { r with raxis = List.map (fun f -> { f with reg = Anc }) r.raxis })
        (Ppmc.h_rots_sym (Lit 2))
    in
    let p, _, _ = Ppmc.rots_to_ppm_from (Lit base) (Lit records) rotations in
    p
  in
  let helper, _ = Jones_toffoli.helper () in
  let formals = List.map (fun name -> Var name) Jones_toffoli.params in
  (* The shared mapper handles precisely this fixed generated shape. Refuse a
     future Jones implementation with other constructors before shifting any
     expression that could instead denote an exponent, bound, or call argument. *)
  let rec supported = function
    | App (a, b) ->
        supported a;
        supported b
    | Cond (_, b) -> supported b
    | MeasP _ | FrameP _ | PrepMagic _ | Nop -> ()
    | _ -> invalid_arg "unsupported constructor in the shared Jones helper"
  in
  supported helper.gbody;
  (* All of this fixed helper's expressions are wire/record addresses. Its
     data formals stay put; every private address receives the same offset,
     disjoint from the wrapper's Anc[0..11] and M[0..23]. *)
  let shifted =
    Qppm_ast.map_exprs (fun e -> if List.mem e formals then e else Prog.fold_e (Add (Lit 24, e))) helper.gbody
  in
  let factor f =
    if f.reg = Anc then f
    else
      match List.find_index (( = ) f.qubit) formals with
      | Some i -> { f with reg = Anc; qubit = Lit i }
      | None -> invalid_arg "unexpected data operand in the shared Jones helper"
  in
  let synthesis =
    Stream_windows.map_stmt factor
      (fun _ -> invalid_arg "unexpected unlowered measurement in the shared Jones helper")
      shifted
  in
  let release =
    List.mapi (fun i axis -> seq_all [ MeasP ([ anc X i ], m (9 + i)); Cond (m (9 + i), FrameP axis) ]) axes
  in
  seq_all (plus @ couple @ [ hadamard 6 12; synthesis; hadamard 9 18 ] @ release)

(* The original recognizer has three distinct Z operands. Its generated
   formal parameters inherit that source-call contract. *)
let external_ccz axes =
  let wires =
    List.filter_map
      (function [ { reg = Q; kind = Z; sel = None; qubit } ] -> Some (Prog.fold_e qubit) | _ -> None)
      axes
  in
  if List.length axes <> 3 || List.length wires <> 3 || List.length (List.sort_uniq compare wires) <> 3 then
    invalid_arg "external CCZ requires three distinct unselected data Z singletons";
  let distinct =
    List.concat_map (fun a -> List.filter_map (fun b -> if a = b then None else Some (a, b)) wires) wires
  in
  external_ccz_axes ~distinct ~bounds:[] (List.map (fun axis -> (false, axis)) axes)

(* Reuse the ordinary compiler's exact seven-injection recognizer. This pass
   consumes generated P6 capsules, whose auxiliary outcomes are private, just
   like the existing external-T and Clifford-frame passes. *)
let delegate_ccz source =
  let name = "psspcExternalCCZ" in
  let used_calls =
    List.fold_left
      (fun names g -> Qppm_call_scope.Names.union names (Qppm_call_scope.callees g.gbody))
      (Option.fold ~none:Qppm_call_scope.Names.empty ~some:Qppm_call_scope.callees source.prog_body)
      source.gadgets
  in
  if List.exists (fun g -> g.gname = name) source.gadgets || Qppm_call_scope.Names.mem name used_calls then
    invalid_arg "external CCZ helper name collides with a source gadget or call";
  let sites = ref 0 in
  let unselected_core p =
    let writes = Hashtbl.create 48 in
    let plain fs = List.for_all (fun f -> f.sel = None) fs in
    let rec private_capsule = function
      | App (a, b) -> private_capsule a && private_capsule b
      | Cond (s, b) -> s.creg = M && Hashtbl.mem writes (Prog.fold_e s.cidx) && private_capsule b
      | MeasP (fs, s) ->
          let index = Prog.fold_e s.cidx in
          if s.creg <> M || (not (plain fs)) || Hashtbl.mem writes index then false
          else (
            Hashtbl.add writes index ();
            true)
      | FrameP fs -> plain fs
      | PrepMagic _ | Nop -> true
      | _ -> false
    in
    let rec go n p =
      if n = 0 then true
      else
        match Fused_ccz.take_injection p with
        | Some (axis, negative, rest)
          when List.for_all (fun f -> f.reg = Q && f.kind = Z && f.sel = None) axis -> (
            (* The existing recognizer consumes five injection items, plus the
             six-item negative correction. Check their private provenance too:
             its factor equality deliberately ignores runtime selectors. *)
            match Fused_two_qubit.spine_take (if negative then 11 else 5) p with
            | Some (items, _) -> List.for_all private_capsule items && go (n - 1) rest
            | None -> false)
        | _ -> false
    in
    go 7 p
  in
  (* Normalize each body, then keep the already right-associated suffix.
     Reflattening every suffix copies a quadratic number of App nodes. Nested
     body entries still normalize, including CondNot (not visited by flat). *)
  let rec walk p = spine (Passes.flat p)
  and spine p =
    match Fused_ccz.match_ccz p with
    | Some (a, b, c, rest) when unselected_core p ->
        incr sites;
        Ppmc.app_s (Call (name, [ a.qubit; b.qubit; c.qubit ], MapId)) (spine rest)
    | _ -> (
        match p with
        | App (a, b) -> App (walk a, spine b)
        | Cond (s, b) -> Cond (s, walk b)
        | CondNot (s, b) -> CondNot (s, walk b)
        | Ite (g, a, b) -> Ite (g, walk a, walk b)
        | ForRange (v, l, h, b) -> ForRange (v, l, h, walk b)
        | ForRangeH (v, l, h, b) -> ForRangeH (v, l, h, walk b)
        | ForRangeDown (v, h, b) -> ForRangeDown (v, h, walk b)
        | Embed (e, b) -> Embed (e, walk b)
        | p -> p)
  in
  let gadgets = List.map (fun g -> { g with gbody = walk g.gbody }) source.gadgets in
  let prog_body = Option.map walk source.prog_body in
  let params = [ "psspcCczA"; "psspcCczB"; "psspcCczC" ] in
  let helpers =
    if !sites = 0 then []
    else
      [
        {
          gname = name;
          gparams = params;
          gbody =
            external_ccz
              (List.map (fun qubit -> [ { qubit = Var qubit; kind = Z; reg = Q; sel = None } ]) params);
        };
      ]
  in
  ({ source with gadgets = gadgets @ helpers; prog_body }, !sites)

(* Only exact generated helpers are assigned a three-axis interface.
   Variants are memoized by signed Pauli support and use ordinary explicit wire
   parameters; no caller scalar is captured and no private address is moved. *)
let transport_ccz ?(jones_synthesis = false) source =
  let base = "psspcExternalCCZ" and params = [ "psspcCczA"; "psspcCczB"; "psspcCczC" ] in
  let original = List.map (fun qubit -> [ Ppmc.zq (Var qubit) ]) params in
  let enabled =
    List.exists
      (fun g ->
        g.gname = base && g.gparams = params && Passes.same_modulo_association g.gbody (external_ccz original))
      source.gadgets
  in
  let jones, _ = Jones_toffoli.helper () in
  let jones_enabled =
    jones_synthesis
    &&
    match List.filter (fun g -> g.gname = jones.gname) source.gadgets with
    | [ g ] -> g.gparams = jones.gparams && Passes.same_modulo_association g.gbody jones.gbody
    | _ -> false
  in
  let used =
    ref
      (List.fold_left
         (fun names g ->
           Qppm_call_scope.Names.add g.gname
             (Qppm_call_scope.Names.union names (Qppm_call_scope.callees g.gbody)))
         (Option.fold ~none:Qppm_call_scope.Names.empty ~some:Qppm_call_scope.callees source.prog_body)
         source.gadgets)
  in
  let variants = ref (if enabled then [ (List.init 3 (fun i -> (false, [ (Z, i) ])), base, 3) ] else []) in
  let generated = ref [] and serial = ref 0 in
  let fresh () =
    let rec next () =
      let name = "psspcExternalCCZFrame" ^ string_of_int !serial in
      incr serial;
      if Qppm_call_scope.Names.mem name !used then next ()
      else (
        used := Qppm_call_scope.Names.add name !used;
        name)
    in
    next ()
  in
  let emit ~distinct ~bounds signed_axes =
    (* This validates concrete/justified symbolic separation and pairwise
       commutation before abstracting the support into distinct formals. *)
    ignore (external_ccz_axes ~distinct ~bounds signed_axes);
    let keys = Frame_quarters.sites ~distinct ~bounds (List.map snd signed_axes) in
    let indexed = List.mapi (fun i key -> (key, i)) keys in
    let shape =
      List.map
        (fun (negative, axis) ->
          (negative, List.map (fun f -> (f.kind, List.assoc (Frame_quarters.site f) indexed)) axis))
        signed_axes
    in
    let name =
      match List.find_opt (fun (key, _, _) -> key = shape) !variants with
      | Some (_, name, _) -> name
      | None ->
          let name = fresh () in
          let formals = List.mapi (fun i _ -> "psspcCczWire" ^ string_of_int i) keys in
          let wires = List.map (fun name -> Var name) formals in
          let distinct =
            List.concat_map
              (fun a -> List.filter_map (fun b -> if a = b then None else Some (a, b)) wires)
              wires
          in
          let axes =
            List.map
              (fun (negative, axis) ->
                ( negative,
                  List.map (fun (kind, i) -> { kind; reg = Q; sel = None; qubit = List.nth wires i }) axis ))
              shape
          in
          generated :=
            { gname = name; gparams = formals; gbody = external_ccz_axes ~distinct ~bounds:[] axes }
            :: !generated;
          variants := (shape, name, List.length keys) :: !variants;
          name
    in
    Call (name, List.map snd keys, MapId)
  in
  let transport ~distinct ~bounds ~conjugate = function
    | Call (name, args, MapId) -> (
        let description =
          if jones_enabled && name = jones.gname && List.length args = 3 then begin
            (* Jones is a Toffoli: a CCZ in the target's X eigenbasis. Its three
             input wires must be separated before replacing the actual circuit.
             The emitted memo intentionally does not contain this source name. *)
            let axes = List.map (fun qubit -> [ Ppmc.zq qubit ]) args in
            if List.length (Frame_quarters.sites ~distinct ~bounds axes) <> 3 then
              raise (Frame_quarters.Refused "Jones source operands alias");
            Some ([ (false, [ (Z, 0) ]); (false, [ (Z, 1) ]); (false, [ (X, 2) ]) ], name, 3)
          end
          else
            List.find_opt
              (fun (_, candidate, arity) -> candidate = name && arity = List.length args)
              !variants
        in
        match description with
        | None -> None
        | Some (shape, _, _) ->
            let axes =
              List.map
                (fun (negative, axis) ->
                  let axis =
                    List.map (fun (kind, i) -> { kind; reg = Q; sel = None; qubit = List.nth args i }) axis
                  in
                  let sign, axis = conjugate axis in
                  (negative <> sign, axis))
                shape
            in
            Some (emit ~distinct ~bounds axes))
    | _ -> None
  in
  (* Identity-frame calls also need external synthesis. Reuse the same registry
     and scoped facts as frame transport; unsupported calls remain executable.
     This traversal never specializes a source loop or assumes wire separation. *)
  let normalize ~distinct ~bounds p =
    let count = ref 0 in
    let rec walk distinct bounds = function
      | Call (name, _, _) as p when jones_enabled && name = jones.gname -> (
          try
            match transport ~distinct ~bounds ~conjugate:(fun axis -> (false, axis)) p with
            | Some p ->
                incr count;
                p
            | None -> p
          with Frame_quarters.Refused _ -> p)
      | App (a, b) -> App (walk distinct bounds a, walk distinct bounds b)
      | Ite (g, a, b) ->
          Ite
            ( g,
              walk distinct (Frame_choices.branch_bounds bounds g true) a,
              walk distinct (Frame_choices.branch_bounds bounds g false) b )
      | ForRange (v, l, h, b) -> ForRange (v, l, h, loop distinct bounds v l h b)
      | ForRangeH (v, l, h, b) -> ForRangeH (v, l, h, loop distinct bounds v l h b)
      | ForRangeDown (v, h, b) -> ForRangeDown (v, h, loop distinct bounds v (Lit 0) h b)
      | Cond (s, b) -> Cond (s, walk distinct bounds b)
      | CondNot (s, b) -> CondNot (s, walk distinct bounds b)
      | Embed (e, b) -> Embed (e, walk distinct bounds b)
      | p -> p
    and loop distinct bounds v l h b =
      walk (Frame_choices.unshadowed distinct v) (Frame_choices.loop_bounds bounds v l h) b
    in
    let p = if jones_enabled then walk distinct bounds p else p in
    (p, !count)
  in
  (transport, (fun () -> List.rev !generated), normalize)
