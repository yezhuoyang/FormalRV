open Gexpr
open Qppm_ast
module Names = Set.Make (String)

(* Include bound sum variables as well as free scalars. Prog.subst_e already
   shadows sum binders; the globally fresh replacement cannot be captured by one. *)
let rec expr_names = function
  | Var v -> [ v ]
  | Lit _ -> []
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> expr_names a @ expr_names b
  | Arr (name, i) | TableMax (name, i) -> name :: expr_names i
  | IfLt (a, b, c, d) -> List.concat_map expr_names [ a; b; c; d ]
  | RecBand (a, b, c) -> List.concat_map expr_names [ a; b; c ]
  | Sum (v, hi, b) -> v :: (expr_names hi @ expr_names b)

let rec names p =
  List.concat_map expr_names (Qppm_scope.expressions p)
  @
  match p with
  | App (a, b) | Ite (_, a, b) -> names a @ names b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> v :: (expr_names lo @ expr_names hi @ names b)
  | ForRangeDown (v, hi, b) -> v :: (expr_names hi @ names b)
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> names b
  | Call (name, _, _) -> [ name ]
  | _ -> []

let normalize (f : qppm_file) : qppm_file =
  (* Register dimensions and whole-program resource ceilings live in the global
     scope. A positional gadget argument must not overwrite that scope when the
     staged compiler emits maintenance. Protect every ambient scalar, including implicit reads,
     before effects, recursion summaries, or allocation expressions are built. *)
  let ambient =
    List.sort_uniq String.compare
      (f.params
      @ List.concat_map (Qppm_scope.expr []) (Option.to_list f.prog_qubits @ Option.to_list f.prog_bits)
      @ List.concat_map (fun g -> Qppm_scope.free g.gparams g.gbody) f.gadgets
      @ Option.fold ~none:[] ~some:(Qppm_scope.free []) f.prog_body)
  in
  (* Identity actuals already preserve a global value. Keep their public spelling
     to avoid changing otherwise safe artifacts; a nonidentity binding anywhere
     requires that name to be separated in every gadget that binds it. *)
  let rec changed p =
    match p with
    | Call (name, args, _) -> (
        match find_gadget f name with
        | Some g when List.length g.gparams = List.length args ->
            List.combine g.gparams args
            |> List.filter_map (fun (formal, arg) -> if arg = Var formal then None else Some formal)
        | _ -> [])
    | App (a, b) | Ite (_, a, b) -> changed a @ changed b
    | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> v :: changed b
    | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> changed b
    | _ -> []
  in
  let changes =
    List.concat_map (fun g -> changed g.gbody) f.gadgets @ Option.fold ~none:[] ~some:changed f.prog_body
  in
  let conflicts = List.filter (fun name -> List.mem name changes) ambient in
  let shadowed =
    List.exists (fun g -> List.exists (fun name -> List.mem name conflicts) g.gparams) f.gadgets
  in
  if (not shadowed) && Qppm_scope.check f = None then f
  else
    let used =
      ref
        (Names.of_list
           (f.params
           @ List.concat_map expr_names (Option.to_list f.prog_qubits @ Option.to_list f.prog_bits)
           @ List.concat_map (fun g -> (g.gname :: g.gparams) @ names g.gbody) f.gadgets
           @ Option.fold ~none:[] ~some:names f.prog_body
           @ Option.fold ~none:[] ~some:(List.map fst) f.witness_decl))
    in
    let cursor = ref 0 in
    let rec fresh prefix =
      let name = prefix ^ string_of_int !cursor in
      incr cursor;
      if Names.mem name !used then fresh prefix
      else (
        used := Names.add name !used;
        name)
    in
    let rec walk scope aliases p =
      let e = Prog.subst_e aliases in
      let factors = List.map (fun factor -> { factor with qubit = e factor.qubit }) in
      let site s = { s with cidx = e s.cidx } in
      let under v b =
        let v' = if Names.mem v scope then fresh "qecLoop" else v in
        let aliases' = (v, Var v') :: List.remove_assoc v aliases in
        (v', walk (Names.add v' scope) aliases' b)
      in
      match p with
      | Nop -> Nop
      | App (a, b) -> App (walk scope aliases a, walk scope aliases b)
      | ForRange (v, lo, hi, b) ->
          let v', b' = under v b in
          ForRange (v', e lo, e hi, b')
      | ForRangeH (v, lo, hi, b) ->
          let v', b' = under v b in
          ForRangeH (v', e lo, e hi, b')
      | ForRangeDown (v, hi, b) ->
          let v', b' = under v b in
          ForRangeDown (v', e hi, b')
      | Ite (pred, a, b) ->
          let pred' =
            match pred with
            | PIsZero x -> PIsZero (e x)
            | PNonzero x -> PNonzero (e x)
            | PTestBit (x, y) -> PTestBit (e x, e y)
          in
          Ite (pred', walk scope aliases a, walk scope aliases b)
      | Cond (s, b) -> Cond (site s, walk scope aliases b)
      | CondNot (s, b) -> CondNot (site s, walk scope aliases b)
      | Embed (off, b) -> Embed (e off, walk scope aliases b)
      | Call (name, args, placement) ->
          Call
            (name, List.map e args, match placement with MapId -> MapId | MapShift off -> MapShift (e off))
      | MeasP (fs, s) -> MeasP (factors fs, site s)
      | ParityC (v, n, src, pred, dst) ->
          let v' = if Names.mem v scope then fresh "qecLoop" else v in
          let e' = Prog.subst_e ((v, Var v') :: List.remove_assoc v aliases) in
          let pred' =
            match pred with
            | PIsZero x -> PIsZero (e' x)
            | PNonzero x -> PNonzero (e' x)
            | PTestBit (x, y) -> PTestBit (e' x, e' y)
          in
          ParityC (v', e n, { src with cidx = e' src.cidx }, pred', site dst)
      | Meas (q, c) -> Meas (e q, e c)
      | PrepMagic (species, dst) -> PrepMagic (species, e dst)
      | PpmRot r ->
          PpmRot
            {
              r with
              paxis = factors r.paxis;
              pexp = e r.pexp;
              pmagic = e r.pmagic;
              anc_lo = e r.anc_lo;
              anc_hi = e r.anc_hi;
              c_lo = e r.c_lo;
              c_hi = e r.c_hi;
            }
      | FrameP fs -> FrameP (factors fs)
      | FrameC fs -> FrameC (factors fs)
      | Gate g ->
          Gate
            (match g with
            | GateX q -> GateX (e q)
            | GateCX (a, b) -> GateCX (e a, e b)
            | GateCCX (a, b, c) -> GateCCX (e a, e b, e c))
      | Rot r -> Rot { r with rexp = e r.rexp; raxis = factors r.raxis }
    in
    let unit params p = walk (Names.of_list (params @ Qppm_scope.free [] p)) [] p in
    let gadget g =
      let aliases =
        List.map
          (fun name -> (name, Var (if List.mem name conflicts then fresh "qecParam" else name)))
          g.gparams
      in
      let params = List.map (function _, Var name -> name | _ -> assert false) aliases in
      let scope = Names.of_list (params @ ambient @ Qppm_scope.free g.gparams g.gbody) in
      { g with gparams = params; gbody = walk scope aliases g.gbody }
    in
    { f with gadgets = List.map gadget f.gadgets; prog_body = Option.map (unit ambient) f.prog_body }

(* Keep diagnostics in the user's vocabulary. Only complete quoted identifiers
   are translated; neither arbitrary substrings nor emitted syntax are rewritten. *)
let source_diagnostic source normalized message =
  let aliases =
    List.combine source.gadgets normalized.gadgets
    |> List.concat_map (fun (original, renamed) -> List.combine renamed.gparams original.gparams)
    |> List.filter (fun (fresh, old) -> fresh <> old)
  in
  String.split_on_char '`' message
  |> List.mapi (fun i part ->
         if i mod 2 = 1 then Option.value ~default:part (List.assoc_opt part aliases) else part)
  |> String.concat "`"
