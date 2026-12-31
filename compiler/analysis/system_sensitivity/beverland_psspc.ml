(* The public PSSPC circuit transformation is separate from its aggregate
   footprint equations. Run the exact existing-syntax frame pass on the actual
   P6 program and retain a concrete inventory of the uneliminated operations. *)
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

(* The certified policy can also run inside the helper that owns its target.
   A single symbolic position loop preserves item order. QPPM has no constant
   table declarations, so its finite policy data are expressed using existing
   conditionals and six base-32 digits per natural literal. No source loop is
   specialized or peeled by depth, and no program/machine input is invented.
   Anc[0] remains the live target; Anc[1] and M[0..3] belong to its kickback
   wrapper. Each selected primitive uses only its own Anc[2..4]/M[4..9]; the
   existing allocator gives every executed loop trip a fresh resource frame. *)
let scoped_word ~negative exponent =
  let position = "psspcWordPos" in
  let pos = Var position in
  let rec select index values lo hi =
    if hi <= lo then Lit 0
    else if hi = lo + 1 then values.(lo)
    else
      let mid = lo + ((hi - lo) / 2) in
      IfLt (index, Lit mid, select index values lo mid, select index values mid hi)
  in
  let lookup index values =
    IfLt (index, Lit (Array.length values), select index values 0 (Array.length values), Lit 0)
  in
  let words =
    Array.init (Rotation_synthesis.max_depth + 1) (fun depth -> Rotation_synthesis.word depth negative)
  in
  let lengths = Array.map (fun word -> Lit (Array.length word)) words in
  let code_at word =
    let chunks =
      Array.init
        ((Array.length word + 5) / 6)
        (fun chunk ->
          let value = ref 0 in
          for digit = 5 downto 0 do
            let index = (6 * chunk) + digit in
            value :=
              Gexpr.checked_add (Gexpr.checked_mul 32 !value)
                (if index < Array.length word then word.(index) else 0)
          done;
          Lit !value)
    in
    Mod (Div (lookup (Div (pos, Lit 6)) chunks, Pow (Lit 32, Mod (pos, Lit 6))), Lit 32)
  in
  let code = lookup exponent (Array.map code_at words) in
  let synth = { qubit = Lit 0; kind = Z; reg = Anc; sel = None } in
  let body =
    seq_all
      (List.map
         (fun item ->
           let rotation = Rotation_synthesis.item_rot synth [] item in
           let primitive, _, _ = Ppmc.rots_to_ppm_from (Lit 2) (Lit 4) [ rotation ] in
           let difference = Add (Sub (code, Lit item), Sub (Lit item, code)) in
           Ite (PIsZero difference, primitive, Nop))
         (Rotation_synthesis.codes negative))
  in
  ForRange (position, Lit 0, lookup exponent lengths, body)

(* The same parity kickback for a symbolic-angle synthesis request. The default
   retains the request's exponent, magic demand and service bands. Opt-in scoped
   synthesis instead executes the existing certified policy's ordered words;
   its primitive resource counts replace those opaque estimates. The ordinary
   counter conservatively adds mutually exclusive branches/items in either
   case. Neither route supplies missing machine inputs or a sampled paper trace. *)
let external_synthesis ?(scoped_synthesis = false) = function
  | PpmRot r ->
      let m i = Ppmc.m_at (Lit 0) i in
      let anc kind = { qubit = Lit 0; kind; reg = Anc; sel = None } in
      let synth = [ anc Z ] in
      let rotate negative =
        if scoped_synthesis then scoped_word ~negative r.pexp
        else PpmRot { r with paxis = synth; pneg = negative }
      in
      seq_all
        [
          PrepMagic (YPlus, Lit 0);
          Ppmc.quarter_rot (Lit 1) (Lit 0) { raxis = synth; rneg = true; rexp = Lit 2 };
          MeasP (r.paxis @ synth, m 2);
          CondNot (m 2, rotate r.pneg);
          Cond (m 2, rotate (not r.pneg));
          MeasP ([ anc X ], m 3);
          Cond (m 3, FrameP r.paxis);
        ]
  | _ -> invalid_arg "external synthesis requires an existing PpmRot request"

let delegate_synthesis ?(scoped_synthesis = false) source =
  let generated = ref [] and variants = ref [] and serial = ref 0 and sites = ref 0 in
  let used = Hashtbl.create 32 in
  List.iter (fun g -> Hashtbl.replace used g.gname ()) source.gadgets;
  let fresh () =
    let rec go () =
      let name = "psspcExternalRotation" ^ string_of_int !serial in
      incr serial;
      if Hashtbl.mem used name then go ()
      else (
        Hashtbl.add used name ();
        name)
    in
    go ()
  in
  let emit = function
    | PpmRot r when r.paxis <> [] && List.for_all (fun f -> f.reg = Q && f.sel = None) r.paxis ->
        incr sites;
        let kinds = List.map (fun f -> f.kind) r.paxis in
        let key = (r.pneg, kinds) in
        let name =
          match List.assoc_opt key !variants with
          | Some name -> name
          | None ->
              let name = fresh () in
              let wires = List.mapi (fun i _ -> "psspcWire" ^ string_of_int i) kinds in
              let scalar_names =
                [ "psspcExponent"; "psspcMagic"; "psspcAncLo"; "psspcAncHi"; "psspcBitsLo"; "psspcBitsHi" ]
              in
              let paxis =
                List.map2 (fun kind name -> { kind; qubit = Var name; reg = Q; sel = None }) kinds wires
              in
              let request =
                PpmRot
                  {
                    pneg = r.pneg;
                    paxis;
                    pexp = Var "psspcExponent";
                    pmagic = Var "psspcMagic";
                    anc_lo = Var "psspcAncLo";
                    anc_hi = Var "psspcAncHi";
                    c_lo = Var "psspcBitsLo";
                    c_hi = Var "psspcBitsHi";
                  }
              in
              generated :=
                {
                  gname = name;
                  gparams = wires @ scalar_names;
                  gbody = external_synthesis ~scoped_synthesis request;
                }
                :: !generated;
              variants := (key, name) :: !variants;
              name
        in
        Call
          ( name,
            List.map (fun f -> f.qubit) r.paxis @ [ r.pexp; r.pmagic; r.anc_lo; r.anc_hi; r.c_lo; r.c_hi ],
            MapId )
    | p -> p
  in
  let rec walk = function
    | App (a, b) -> App (walk a, walk b)
    | Cond (s, b) -> Cond (s, walk b)
    | CondNot (s, b) -> CondNot (s, walk b)
    | Ite (g, a, b) -> Ite (g, walk a, walk b)
    | ForRange (v, l, h, b) -> ForRange (v, l, h, walk b)
    | ForRangeH (v, l, h, b) -> ForRangeH (v, l, h, walk b)
    | ForRangeDown (v, h, b) -> ForRangeDown (v, h, walk b)
    | Embed (e, b) -> Embed (e, walk b)
    | p -> emit p
  in
  let gadgets = List.map (fun g -> { g with gbody = walk g.gbody }) source.gadgets in
  let prog_body = Option.map walk source.prog_body in
  ({ source with gadgets = gadgets @ List.rev !generated; prog_body }, !sites)

type delegation = {
  delegated : qppm_file;
  calls : Frame_choices.rotation_calls;
  helpers : unit -> gadget list;
  delegated_sites : int;
}

let delegate_t source =
  let generated = ref [] and described = ref [] and serial = ref 0 and sites = ref 0 in
  let used = Hashtbl.create 32 in
  List.iter (fun g -> Hashtbl.replace used g.gname ()) source.gadgets;
  List.iter
    (fun body ->
      Qppm_call_scope.Names.iter (fun name -> Hashtbl.replace used name ()) (Qppm_call_scope.callees body))
    (Option.to_list source.prog_body @ List.map (fun g -> g.gbody) source.gadgets);
  let fresh () =
    let rec go () =
      let name = "psspcExternalT" ^ string_of_int !serial in
      incr serial;
      if Hashtbl.mem used name then go ()
      else (
        Hashtbl.add used name ();
        name)
    in
    go ()
  in
  let emit (r : rot_sym) =
    if r.rexp <> Lit 3 || (not (List.for_all (fun f -> f.reg = Q && f.sel = None) r.raxis)) || r.raxis = []
    then raise (Frame_quarters.Refused "external T helper requires an unselected, nonempty data axis");
    let kinds = List.map (fun f -> f.kind) r.raxis in
    let key = (r.rneg, kinds) in
    let name, params =
      match List.find_opt (fun (key', _, _) -> key = key') !described with
      | Some (_, name, params) -> (name, params)
      | None ->
          let name = fresh () in
          let params = List.mapi (fun i _ -> "psspcWire" ^ string_of_int i) kinds in
          let raxis =
            List.map2 (fun kind name -> { kind; qubit = Var name; reg = Q; sel = None }) kinds params
          in
          generated := { gname = name; gparams = params; gbody = external_t { r with raxis } } :: !generated;
          described := (key, name, params) :: !described;
          (name, params)
    in
    ignore params;
    Call (name, List.map (fun f -> f.qubit) r.raxis, MapId)
  in
  let describe = function
    | Call (name, args, MapId) -> (
        match List.find_opt (fun (_, name', _) -> name = name') !described with
        | Some ((rneg, kinds), _, params) when List.length args = List.length params ->
            Some
              {
                rneg;
                rexp = Lit 3;
                raxis = List.map2 (fun kind qubit -> { kind; qubit; reg = Q; sel = None }) kinds args;
              }
        | _ -> None)
    | _ -> None
  in
  let rec walk p = spine (Passes.flat p)
  and spine p =
    match Fused_ccz.take_injection p with
    | Some (raxis, rneg, rest) when List.for_all (fun f -> f.reg = Q && f.sel = None) raxis ->
        incr sites;
        Ppmc.app_s (emit { raxis; rneg; rexp = Lit 3 }) (spine rest)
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
  {
    delegated = { source with gadgets; prog_body };
    calls = { describe; emit };
    helpers = (fun () -> List.rev !generated);
    delegated_sites = !sites;
  }

type result = {
  source : qppm_file;
  transformed : qppm_file;
  frame_report : Frame_quarters.report;
  cumulative_frame_report : Frame_quarters.report;
  frame_passes : (string * int) list;
  remaining : (string * int) list;
  delegated_sites : int;
  precondition_separations : (string * int) list;
  synthesis_sites : int;
  scoped_synthesis : bool;
  data_axis_synthesis : bool;
  ccz_synthesis : bool;
  ccz_sites : int;
  jones_sites : int;
  boundaries_by_body : (string * (string * int) list) list;
  source_expansion : (Map_inline.entry_plan * Map_inline.report) option;
  frame_exports : (string * int) list;
      (* `frame-contracts`: gadgets exporting their exit frame, its quarters *)
  frame_copies : (string * string) list; (* `frame-entries`: each copy and the gadget it conjugates *)
}

let transform ?(preconditions = []) ?(scoped_synthesis = false) ?(data_axis_synthesis = false)
    ?(ccz_synthesis = false) ?(jones_synthesis = false) ?(frame_unroll = 0) ?(frame_contracts = false)
    ?(frame_entries = false) ?(frame_loops = false) ?(frame_families = false) source =
  let diagonal, ccz_sites =
    Compile_profile.stage "PSSPC.delegate_ccz" (fun () ->
        if ccz_synthesis then delegate_ccz source else (source, 0))
  in
  let delegation = Compile_profile.stage "PSSPC.delegate_t" (fun () -> delegate_t diagonal) in
  let call_transport, ccz_helpers, normalize_jones = transport_ccz ~jones_synthesis delegation.delegated in
  let jones_sites = ref 0 in
  let report = ref Frame_quarters.empty_report and remaining = ref [] and boundaries = ref [] in
  let cumulative = ref Frame_quarters.empty_report and passes = ref [] in
  (* One body's frame pass; `frame-contracts` and `frame-entries` are Pbc_frame.across.  A copy ([copy]) is one
     pass from its entry frame, counted in no report. *)
  let body ~name ~copy ~crossing ~export ~initial p =
    Compile_profile.stage ("PSSPC.frame." ^ name) (fun () ->
        let clauses = Option.value ~default:[] (List.assoc_opt name preconditions) in
        let distinct = Frame_quarters.distinct_from_requires clauses in
        let bounds = Code_layout.facts_of_requires clauses in
        let p, n = normalize_jones ~distinct ~bounds p in
        if not copy then jones_sites := !jones_sites + n;
        let apply p =
          let piece = ref [] in
          let p, r =
            match (crossing, export) with
            | None, _ ->
                Pbc_frame.apply_generated ~distinct ~bounds ~rotation_calls:delegation.calls ~call_transport
                  ~unroll:frame_unroll ~frame_loops ~families:frame_families p
            | Some (c : Pbc_frame.crossing), Some _ ->
                Pbc_frame.apply_generated ~distinct ~bounds ~rotation_calls:delegation.calls ~call_transport
                  ~unroll:frame_unroll ~import:c.import ~export:piece ~entry:c.entry ~initial ~frame_loops
                  ~families:frame_families p
            | Some c, None ->
                (* with contracts the program keeps no final frame (it changes no record), as in the QPPM pass *)
                Pbc_frame.apply_generated ~distinct ~bounds ~rotation_calls:delegation.calls ~call_transport
                  ~unroll:frame_unroll ~discard_final_quantum:(name = "program") ~import:c.import
                  ~entry:c.entry ~initial ~frame_loops ~families:frame_families p
          in
          ((p, !piece), r)
        in
        let (p, piece), r = apply p in
        if copy then (
          Option.iter (fun e -> e := piece) export;
          p)
        else begin
          let exported = ref piece in
          (* Materialization can expose a new quarter/Pauli combination that the
       same traversal can simplify. Reuse its transport registry, including
       generated CCZ variants. Accept each further pass only on strict descent
       in the existing finite quarter inventory; an equal-count AST change is
       discarded, so this is not a claim of reaching an AST fixed point. *)
          let rec reduce p r count accepted events =
            if count = 0 then (p, r, accepted, events)
            else
              let (next, piece), next_report = apply p in
              let next_count = Pbc_frame.data_quarters next in
              if next_count < count then (
                (* a later pass's exit frame is earlier in time than the frame already exported *)
                exported := !exported @ piece;
                reduce next next_report next_count (accepted + 1) (Frame_quarters.combine events next_report))
              else (p, r, accepted, events)
          in
          let p, r, accepted, events = reduce p r (Pbc_frame.data_quarters p) 1 r in
          cumulative := Frame_quarters.combine !cumulative events;
          passes := (name, accepted) :: !passes;
          report := Frame_quarters.combine !report r;
          if r.boundaries <> [] then boundaries := (name, r.boundaries) :: !boundaries;
          let count = Pbc_frame.data_quarters p in
          if count > 0 then remaining := (name, count) :: !remaining;
          Option.iter (fun e -> e := !exported) export;
          p
        end)
  in
  let pass ~name ~copy ~crossing ~export ~initial p =
    (* each pass of the settle loop starts every count again *)
    if (not copy) && name = match delegation.delegated.gadgets with g :: _ -> g.gname | [] -> "program" then begin
      report := Frame_quarters.empty_report;
      remaining := [];
      boundaries := [];
      cumulative := Frame_quarters.empty_report;
      passes := [];
      jones_sites := 0
    end;
    body ~name ~copy ~crossing ~export ~initial p
  in
  let crossed =
    Pbc_frame.across ~contracts:frame_contracts ~entries:frame_entries ~gadgets:delegation.delegated.gadgets
      ~pass
      (List.map (fun g -> (g.gname, g.gbody)) delegation.delegated.gadgets
      @ Option.fold ~none:[] ~some:(fun b -> [ ("program", b) ]) delegation.delegated.prog_body)
  in
  let ngadgets = List.length delegation.delegated.gadgets in
  let gadgets =
    List.mapi (fun i g -> { g with gbody = List.nth crossed.bodies i }) delegation.delegated.gadgets
    @ crossed.copies
  in
  let prog_body = Option.map (fun _ -> List.nth crossed.bodies ngadgets) delegation.delegated.prog_body in
  let frame_exports = crossed.exports in
  let frame_copies = crossed.copy_of in
  let calls =
    List.fold_left
      (fun acc g -> Qppm_call_scope.Names.union acc (Qppm_call_scope.callees g.gbody))
      (Option.fold ~none:Qppm_call_scope.Names.empty ~some:Qppm_call_scope.callees prog_body)
      gadgets
  in
  let helpers =
    List.filter (fun g -> Qppm_call_scope.Names.mem g.gname calls) (delegation.helpers () @ ccz_helpers ())
  in
  (* `data_axis_synthesis`: a symbolic rotation request stays on its source data axis, for the
     compiler's own word walk (`--opt synth-rotations`), with no private kickback ancilla *)
  let transformed, synthesis_sites =
    Compile_profile.stage "PSSPC.delegate_synthesis" (fun () ->
        let kept = { source with gadgets = gadgets @ helpers; prog_body } in
        if data_axis_synthesis then (kept, 0) else delegate_synthesis ~scoped_synthesis kept)
  in
  {
    source;
    transformed;
    frame_report = !report;
    cumulative_frame_report = !cumulative;
    frame_passes = List.rev !passes;
    synthesis_sites;
    scoped_synthesis;
    data_axis_synthesis;
    ccz_synthesis;
    ccz_sites;
    jones_sites = !jones_sites;
    frame_exports;
    frame_copies;
    boundaries_by_body = List.rev !boundaries;
    remaining = List.rev !remaining;
    delegated_sites = delegation.delegated_sites;
    source_expansion = None;
    precondition_separations =
      List.filter_map
        (fun (name, clauses) ->
          let n = List.length (Frame_quarters.distinct_from_requires clauses) in
          if n = 0 then None else Some (name, n))
        preconditions;
  }

let remaining_quarters result = List.fold_left (fun n (_, k) -> n + k) 0 result.remaining

let require_eliminated result =
  let n = remaining_quarters result in
  if n > 0 then
    Error
      (Printf.sprintf
         "PSSPC Clifford elimination is incomplete: %d static data-quarter sites remain across %d bodies" n
         (List.length result.remaining))
  else Ok ()

(* Source outlining changes the implementation, not the inherited interface.
   A missing/ambiguous contract must not become an unspecified generated row. *)
let outlined_spec_lines source_lines outlines =
  let specs = Prog.spec_blocks source_lines in
  let extra =
    List.concat_map
      (fun (original, helper, formal, rank) ->
        if List.mem_assoc helper specs then failwith ("outlined specification name collision: " ^ helper);
        let inherited =
          match List.filter (fun (name, _) -> name = original) specs with
          | [ (_, lines) ] -> lines
          | _ -> failwith ("outlining requires one original specification: " ^ original)
        in
        let requirement = Progc.clause_text "requires" inherited in
        if requirement = "" then failwith ("outlining requires an explicit source precondition: " ^ original);
        let lines =
          Progc.replace_logical_clause "requires"
            ("(" ^ requirement ^ ") ∧ " ^ formal ^ " = " ^ string_of_int rank)
            inherited
        in
        "" :: ("spec " ^ helper ^ ":") :: lines)
      outlines
  in
  source_lines @ extra

let outlined_preconditions canonical_text source_lines outlines =
  let canonical = Requires.of_qppm_text canonical_text in
  (* Parse the full original define environment, then select only added helper
     rows. In particular the raw named entry must not shadow canonical program. *)
  let source = Requires.of_qppm_text (String.concat "\n" source_lines) in
  canonical
  @ List.map
      (fun (_, helper, _, _) ->
        if List.mem_assoc helper canonical then failwith ("outlined requirement collision: " ^ helper);
        match List.filter (fun (name, _) -> name = helper) source with
        | [ row ] -> row
        | _ -> failwith ("missing or ambiguous outlined requirements: " ^ helper))
      outlines

(* Reuse the ordinary source compiler, specification/resource assembler and
   parser. Only the generated bodies are transformed; authored source is never
   rewritten. Outlined source helpers retain their original full contracts;
   external synthesis helpers retain the separate unspecified-contract boundary. *)
let compile ?(scoped_synthesis = false) ?(data_axis_synthesis = false) ?(ccz_synthesis = false)
    ?(expand_qrom = false) ?(frame_unroll = 0) ?(frame_contracts = false) ?(frame_entries = false)
    ?(frame_loops = false) ?(frame_families = false) source_path =
  let expanded = Progc.load_prog source_path in
  let generated = Progc.compile_unit source_path in
  let file = Progc.elaborate (Prog.parse_file expanded) in
  let file =
    {
      file with
      Prog.fpreamble = Prog.header_preamble (String.split_on_char '\n' (Artifact_io.read_file source_path));
    }
  in
  let program =
    match file.Prog.fprograms with
    | [ program ] -> program
    | _ -> failwith "PSSPC preparation requires exactly one program"
  in
  let source_lines = String.split_on_char '\n' expanded in
  let canonical = Qppm_parse.parse_file generated in
  let file, source_lines, source, preconditions, source_expansion =
    if not expand_qrom then (file, source_lines, canonical, Requires.of_qppm_text generated, None)
    else begin
      let plan =
        Map_inline.
          {
            entry = program.pname;
            bindings = [ ("wExp", 5); ("wMul", 5) ];
            inline =
              [
                "bvRecycled";
                "gMultiplicationRwLoaded";
                "gMultiplyAddRwLoaded";
                "gLaRwAtLoaded";
                "gLaRunwayAt";
              ];
            ranked = [ ("unaryQROMSegCoh", "d", 10) ];
          }
      in
      let normalized, report =
        Map_inline.apply ~node_limit:200000 ~entry_plan:plan ~outline_ranked:true
          ~preconditions:(Requires.of_qppm_text expanded) file
      in
      let helpers =
        List.filter
          (fun g -> not (List.exists (fun old -> old.Prog.dname = g.Prog.dname) file.fgadgets))
          normalized.fgadgets
      in
      if normalized.fgadgets <> file.fgadgets @ helpers then
        failwith "entry expansion changed a generic declaration";
      let source_lines = outlined_spec_lines source_lines report.outlined in
      (match
         Prog_check.errors (Prog_check.check_elaborated ~source:(String.concat "\n" source_lines) normalized)
       with
      | [] -> ()
      | ds -> failwith (String.concat "; " (List.map Prog_check.diag_string ds)));
      let p = List.hd normalized.fprograms in
      (* Reuse canonical generic bodies. New helpers and the changed entry each
       use ordinary P3..P6, with separate private allocation scopes. *)
      Printf.eprintf "Outlined entry: %d expanded calls, %d nodes, %d closed guards; %d helpers.\n%!"
        report.inlined_calls report.visited_nodes report.pruned_guards (List.length helpers);
      let helpers =
        List.map
          (fun (g : Prog.gadget_decl) ->
            Printf.eprintf "Compiling outlined helper %s.\n%!" g.dname;
            let body = Passes.to_ppm g.dbody in
            Printf.eprintf "Outlined helper %s P6 complete.\n%!" g.dname;
            { gname = g.dname; gparams = g.dparams; gbody = body })
          helpers
      in
      let body = Passes.to_ppm p.pbody in
      Printf.eprintf "Expanded entry P6 complete; applying PSSPC directly to compiled bodies.\n%!";
      let source =
        {
          canonical with
          gadgets = canonical.gadgets @ helpers;
          prog_body = Some body;
          prog_qubits = Some p.pqubits;
          prog_bits = Some p.precords;
        }
      in
      let preconditions = outlined_preconditions generated source_lines report.outlined in
      (normalized, source_lines, source, preconditions, Some (plan, report))
    end
  in
  (* assemble carries the named source entry's full specification under
     "program". Reuse that emitted carrier; never borrow an inlined callee's
     preconditions as new entry assumptions. *)
  let result =
    transform ~scoped_synthesis ~data_axis_synthesis ~ccz_synthesis ~frame_unroll ~frame_contracts
      ~frame_entries ~frame_loops ~frame_families ~preconditions source
  in
  let result = { result with source_expansion } in
  (* a `frame-entries` copy carries its gadget's specification: the same contract over the same formals *)
  let source_lines =
    if result.frame_copies = [] then source_lines
    else
      let specs = Prog.spec_blocks source_lines in
      source_lines
      @ List.concat_map
          (fun (copy, n) ->
            match List.assoc_opt n specs with
            | Some lines -> "" :: ("spec " ^ copy ^ ":") :: lines
            | None -> failwith ("frame-entries: no specification to carry for " ^ n))
          result.frame_copies
  in
  let gadgets =
    List.map
      (fun g -> Progc.{ qname = g.gname; qparams = g.gparams; qbody = g.gbody })
      result.transformed.gadgets
  in
  let body = Option.value ~default:Nop result.transformed.prog_body in
  if expand_qrom then
    Printf.eprintf "Outlined PSSPC transform complete; assembling final supported artifact.\n%!";
  let contents =
    Progc.assemble file source_lines gadgets body program.pqubits program.precords program.pname
  in
  if expand_qrom then
    Printf.eprintf "Outlined final artifact assembled (%d bytes); parsing readback.\n%!"
      (String.length contents);
  ignore (Qppm_parse.parse_file contents);
  if Progc.load_prog source_path <> expanded then failwith "source include closure changed";
  (result, contents)

let source_synthesis_error source =
  let source_gadgets =
    List.map (fun g -> Progc.{ qname = g.gname; qparams = g.gparams; qbody = g.gbody }) source.gadgets
  in
  let source_counts =
    Ppmc.counts_with (Progc.build_memo source_gadgets) (Option.value ~default:Nop source.prog_body)
    |> Ppmc.fold_counts
  in
  source_counts.synth_eps

(* A distinct reachable-body inventory, not a dynamic operation count. Retained
   generic declarations outside this closure never improve or worsen this row. *)
let reachable_quarters source =
  let module Names = Qppm_call_scope.Names in
  let pending = Option.fold ~none:Names.empty ~some:Qppm_call_scope.callees source.prog_body in
  let rec visit seen pending rows =
    match Names.choose_opt pending with
    | None -> List.rev rows
    | Some name -> (
        let pending = Names.remove name pending in
        if Names.mem name seen then visit seen pending rows
        else
          match List.find_opt (fun g -> g.gname = name) source.gadgets with
          | None -> failwith ("reachable PSSPC inventory has unknown callee: " ^ name)
          | Some g ->
              visit (Names.add name seen)
                (Names.union pending (Qppm_call_scope.callees g.gbody))
                ((name, Pbc_frame.data_quarters g.gbody) :: rows))
  in
  ("program", Option.fold ~none:0 ~some:Pbc_frame.data_quarters source.prog_body)
  :: visit Names.empty pending []

let report_json r =
  let frame = r.frame_report in
  let named xs = `Assoc (List.map (fun (name, n) -> (name, `Int n)) xs) in
  let expansion =
    match r.source_expansion with
    | None -> []
    | Some (plan, report) ->
        [
          ( "bounded_source_expansion",
            `Assoc
              [
                ("entry", `String plan.entry);
                ("entry_equalities", named plan.bindings);
                ( "entry_contract",
                  `String
                    "all original entry clauses and generic gadget specifications retained; bindings \
                     admitted only from unconditional literal equality clauses; callee preconditions are not \
                     new entry assumptions" );
                ("expanded_by_callee", named report.expanded_by_callee);
                ( "outlined_helpers",
                  `List
                    (List.map
                       (fun (original, helper, formal, rank) ->
                         `Assoc
                           [
                             ("original", `String original);
                             ("helper", `String helper);
                             ("rank_formal", `String formal);
                             ("rank", `Int rank);
                             ( "contract",
                               `String
                                 "original formals, widths and specification retained; rank equality added; \
                                  other formals and ambient globals remain symbolic" );
                           ])
                       report.outlined) );
                ("visited_source_nodes", `Int report.visited_nodes);
                ("pruned_closed_guards", `Int report.pruned_guards);
                ("recursive_rank_limits", named (List.map (fun (name, _, limit) -> (name, limit)) plan.ranked));
                ("reachable_static_quarters_before_psspc", named (reachable_quarters r.source));
                ("reachable_static_quarters_after_psspc", named (reachable_quarters r.transformed));
                ( "inventory_scope",
                  `String
                    "distinct main-reachable bodies from the same expanded source before and after PSSPC; \
                     not dynamic execution counts or comparable to the unexpanded 73-site declaration \
                     inventory" );
                ( "proof_boundary",
                  `String
                    "bounded existing-source expansion and finite event/allocation regressions; no Lean \
                     refinement theorem for this optional OCaml traversal, original Rust/QIR equivalence, or \
                     full PSSPC/VM certificate" );
              ] );
        ]
  in
  `Assoc
    (expansion
    @ [
        ("source", `String "https://arxiv.org/html/2211.07629v1#A4");
        ( "scope",
          `String
            "executed compile-time Clifford conjugation on generated program bodies; not full PSSPC, \
             fast-block layout, or VM admission" );
        ("existing_syntax_only", `Bool true);
        ("delegated_static_T_sites", `Int r.delegated_sites);
        ("delegated_static_symbolic_rotation_sites", `Int r.synthesis_sites);
        ("scoped_certified_synthesis", `Bool r.scoped_synthesis);
        ("data_axis_synthesis", `Bool r.data_axis_synthesis);
        ("external_ccz_four_t_synthesis", `Bool r.ccz_synthesis);
        ("delegated_static_CCZ_sites", `Int r.ccz_sites);
        ( "external_ccz_boundary",
          `String
            "three data/synthesis parity measurements and four T states per recognized CCZ, with all \
             non-Pauli synthesis on private ancillas; this is an executed protocol, not the paper's assumed \
             zero additional synthesis time or a fast-block schedule" );
        ("certified_word_source_sha256", `String Clifford_t_words.source_sha256);
        ("source_synthesis_error_expression", `String (Prog.pretty (source_synthesis_error r.source)));
        ( "synthesis_error_boundary",
          `String
            "the original source error expression remains an undischarged obligation; zero synthEps on \
             expanded primitive bodies is not an exact-rotation certificate or a proof that the retained \
             approximation/truncation budget holds" );
        ( "symbolic_synthesis_resource_contract",
          `String
            (if r.scoped_synthesis then
               "each parity branch executes the certified policy in one ordered symbolic word loop on the \
                same private ancilla; primitive resources replace opaque service estimates, and existing \
                counters conservatively add alternative items/branches; depths 0 and >32 truncate exactly as \
                the existing policy, whose source synthesis/truncation error budget remains an obligation"
             else if r.data_axis_synthesis then
               "each symbolic rotation request stays on its source data axis with its exponent, magic demand \
                and local ancilla/record endpoints; the compiler's synth-rotations pass walks the certified \
                word there"
             else
               "each exclusive parity branch retains the original exponent, magic demand and local \
                ancilla/record endpoints; the existing counter conservatively adds both branches; no \
                concrete synthesis word or service is supplied") );
        ("declared_precondition_separations", named r.precondition_separations);
        ( "frame_pass_policy",
          `String
            "one initial pass per body, then accept another existing pass only when its static quarter count \
             strictly decreases; equal-count AST changes are discarded, so this is not an AST fixed-point \
             claim" );
        ("accepted_frame_passes_by_body", named r.frame_passes);
        ( "frame_report_scope",
          `String
            "top-level frame event counts and boundary inventories describe the final accepted pass of each \
             body; cumulative_frame_events separately counts all accepted passes, potentially revisiting the \
             same source quarter" );
        ( "cumulative_frame_events",
          named
            [
              ("absorbed_static_quarters", r.cumulative_frame_report.absorbed);
              ("materialized_static_quarters", r.cumulative_frame_report.materialized);
              ("cancelled_static_quarters", r.cumulative_frame_report.cancelled);
              ("conjugated_measurements", r.cumulative_frame_report.conjugated_measurements);
              ("signed_measurements", r.cumulative_frame_report.signed_measurements);
            ] );
        ("absorbed_static_quarters", `Int frame.absorbed);
        ("materialized_static_quarters", `Int frame.materialized);
        ("cancelled_static_quarters", `Int frame.cancelled);
        ( "quarter_reduction_semantics",
          `String
            "cancelled_static_quarters counts eliminated quarter capsules, including same-axis pairs \
             replaced by a retained Pauli frame; it is not a claim that every eliminated capsule pair is the \
             identity" );
        ("conjugated_measurements", `Int frame.conjugated_measurements);
        ("signed_measurements", `Int frame.signed_measurements);
        ("materialization_boundaries", named frame.boundaries);
        ( "materialization_boundaries_by_body",
          `Assoc (List.map (fun (body, rows) -> (body, named rows)) r.boundaries_by_body) );
        ("remaining_static_data_quarters", `Int (remaining_quarters r));
        ("remaining_by_body", named r.remaining);
        ("frame_contract_exports", named r.frame_exports);
      ]
    (* `--frame-families`: only when a family or a selection formed, so a default report is unchanged *)
    @ (let c = r.cumulative_frame_report in
       if c.families + c.selections + c.splits = 0 then []
       else
         [
           ("frame_families", `Int c.families);
           ("frame_selections", `Int c.selections);
           ("frame_split_reads", `Int c.splits);
         ])
    @ [
        ( "frame_entry_copies",
          `List (List.map (fun (c, n) -> `Assoc [ ("copy", `String c); ("of", `String n) ]) r.frame_copies) );
        ( "strict_elimination",
          match require_eliminated r with Ok () -> `String "complete" | Error message -> `String message );
        ( "proof_boundary",
          `String
            "shared signed Pauli algebra and regression tests; FrameConjugation.lean proves matrix rules, \
             not this OCaml traversal" );
        ( "open_work",
          `List
            (List.map
               (fun s -> `String s)
               [
                 "conditional/noncommuting runtime frames and recursive/parametric boundary transport";
                 (if r.scoped_synthesis && r.ccz_synthesis then
                    "physical synthesis services and explicit two-tile PSSPC layout/surgery realization"
                  else if r.scoped_synthesis then
                    "external CCZ synthesis, physical services and explicit two-tile PSSPC layout/surgery \
                     realization"
                  else
                    "concrete external synthesis words/services, external CCZ synthesis and explicit \
                     two-tile PSSPC layout/surgery realization");
                 "unpublished original Rust/QIR trace and algorithm parameters, not invented by this \
                  transformation";
                 "decoder, reaction, routing and data-transfer service inputs absent from the selected \
                  published hardware point";
               ]) );
      ])
