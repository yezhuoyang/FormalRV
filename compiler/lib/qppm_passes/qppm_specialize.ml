(* Optional source specialization of declared scalar parameters to naturals.  No call is
   ever expanded: every gadget keeps its body, and a call stays one node.  Simultaneous
   scalar substitution and globally fresh binders preserve lexical scope; this is an
   executable transformation, not a refinement certificate. *)
open Gexpr
open Qppm_ast

exception Refused of string

let refuse fmt = Printf.ksprintf (fun message -> raise (Refused message)) fmt

module Names = Set.Make (String)

type report = { specialized : (string * int) list; specialized_calls : (string * (string * int) list) list }

(* [calls_only]: no binding, only the propagation of constants through calls below (run again after
   the copies of `--opt split-conditions`, whose formals every call may pass as one number) *)
let apply ?(bindings = []) ?(calls_only = false) source =
  if bindings = [] && not calls_only then (source, { specialized = []; specialized_calls = [] })
  else
    let seen = Hashtbl.create 8 in
    List.iter
      (fun (name, value) ->
        if value < 0 || not (List.mem name source.params) then
          refuse "specialize: `%s` must be a declared scalar parameter bound to a natural" name;
        if Hashtbl.mem seen name then refuse "specialize: duplicate binding `%s`" name;
        Hashtbl.add seen name ();
        match Option.bind source.witness_decl (List.assoc_opt name) with
        | Some witness when witness <> value ->
            refuse "specialize: `%s` conflicts with the declared witness" name
        | _ -> ())
      bindings;
    let globals = List.map (fun (name, n) -> (name, Lit n)) bindings in
    let source =
      try Qppm_admission.source (Qppm_admission.prepare source)
      with Qppm_admission.Refused message -> refuse "%s" message
    in
    let used =
      ref
        (Names.of_list
           (source.params
           @ List.concat_map Qppm_hygiene.expr_names
               (Option.to_list source.prog_qubits @ Option.to_list source.prog_bits)
           @ List.concat_map (fun g -> (g.gname :: g.gparams) @ Qppm_hygiene.names g.gbody) source.gadgets
           @ Option.fold ~none:[] ~some:Qppm_hygiene.names source.prog_body))
    in
    let serial = ref 0 in
    let rec fresh () =
      let name = "qecSpecial" ^ string_of_int !serial in
      incr serial;
      if Names.mem name !used then fresh ()
      else (
        used := Names.add name !used;
        name)
    in
    let rec expr aliases = function
      | Var name as original -> Option.value ~default:original (List.assoc_opt name aliases)
      | Lit _ as e -> e
      | Add (a, b) -> Add (expr aliases a, expr aliases b)
      | Sub (a, b) -> Sub (expr aliases a, expr aliases b)
      | Mul (a, b) -> Mul (expr aliases a, expr aliases b)
      | Div (a, b) -> Div (expr aliases a, expr aliases b)
      | Mod (a, b) -> Mod (expr aliases a, expr aliases b)
      | Pow (a, b) -> Pow (expr aliases a, expr aliases b)
      | Arr (name, index) ->
          if List.mem_assoc name globals then refuse "specialize: `%s` is used as a table" name;
          Arr (name, expr aliases index)
      | IfLt (a, b, c, d) -> IfLt (expr aliases a, expr aliases b, expr aliases c, expr aliases d)
      | RecBand (a, b, c) -> RecBand (expr aliases a, expr aliases b, expr aliases c)
      | Sum (name, hi, body) ->
          let renamed = fresh () in
          Sum (renamed, expr aliases hi, expr ((name, Var renamed) :: List.remove_assoc name aliases) body)
      | TableMax (name, e) -> TableMax (name, expr aliases e)
    in
    let rec walk aliases p =
      let e = expr aliases in
      let site s = { s with cidx = e s.cidx } in
      let factors fs = List.map (fun f -> { f with qubit = e f.qubit }) fs in
      let under name body =
        let renamed = fresh () in
        (renamed, walk ((name, Var renamed) :: List.remove_assoc name aliases) body)
      in
      match p with
      | Nop -> Nop
      | App (a, b) -> App (walk aliases a, walk aliases b)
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
          let pred =
            match pred with
            | PIsZero x -> PIsZero (e x)
            | PNonzero x -> PNonzero (e x)
            | PTestBit (x, y) -> PTestBit (e x, e y)
          in
          Ite (pred, walk aliases a, walk aliases b)
      | Cond (s, b) -> Cond (site s, walk aliases b)
      | CondNot (s, b) -> CondNot (site s, walk aliases b)
      | Embed (off, b) -> Embed (e off, walk aliases b)
      | Call (name, args, placement) ->
          Call
            (name, List.map e args, match placement with MapId -> MapId | MapShift off -> MapShift (e off))
      | MeasP (fs, s) -> MeasP (factors fs, site s)
      | ParityC (v, n, src, pred, dst) ->
          let v', _ = under v Nop in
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
    let gadgets =
      List.map
        (fun g ->
          {
            g with
            gbody = walk (List.filter (fun (name, _) -> not (List.mem name g.gparams)) globals) g.gbody;
          })
        source.gadgets
    in
    let result =
      {
        source with
        gadgets;
        params = List.filter (fun name -> not (List.mem_assoc name globals)) source.params;
        prog_qubits = Option.map (expr globals) source.prog_qubits;
        prog_bits = Option.map (expr globals) source.prog_bits;
        witness_decl =
          Option.map (List.filter (fun (name, _) -> not (List.mem_assoc name globals))) source.witness_decl;
        prog_body = Option.map (walk globals) source.prog_body;
      }
    in
    (* Propagate a constant only when every call in the closed source file supplies
     that same natural. Remove the formal and its actual at all sites together.
     This reaches window widths through retained wrappers without expanding their
     quantum bodies or treating a VM witness as a universal source assumption. *)
    let specialized_calls = ref [] in
    let rec calls = function
      | Call (name, args, _) -> [ (name, args) ]
      | App (a, b) | Ite (_, a, b) -> calls a @ calls b
      | ForRange (_, _, _, b)
      | ForRangeH (_, _, _, b)
      | ForRangeDown (_, _, b)
      | Cond (_, b)
      | CondNot (_, b)
      | Embed (_, b) ->
          calls b
      | _ -> []
    in
    let constant e =
      try match fold (of_gexpr e) with Lit n when n >= 0 -> Some n | _ -> None
      with Gexpr.Refused _ -> None
    in
    let rec propagate file =
      let sites =
        List.concat_map (fun g -> calls g.gbody) file.gadgets
        @ Option.fold ~none:[] ~some:calls file.prog_body
      in
      let changes =
        List.filter_map
          (fun g ->
            let actuals =
              List.filter_map (fun (name, args) -> if name = g.gname then Some args else None) sites
            in
            if actuals = [] then None
            else begin
              if List.exists (fun args -> List.length args <> List.length g.gparams) actuals then
                refuse "specialize: wrong argument count for `%s`" g.gname;
              let fixed =
                List.mapi
                  (fun i formal ->
                    match constant (List.nth (List.hd actuals) i) with
                    | Some value
                      when List.for_all (fun args -> constant (List.nth args i) = Some value) actuals ->
                        Some (i, formal, value)
                    | _ -> None)
                  g.gparams
                |> List.filter_map Fun.id
              in
              if fixed = [] then None else Some (g.gname, fixed)
            end)
          file.gadgets
      in
      if changes = [] then file
      else begin
        let keep name xs =
          match List.assoc_opt name changes with
          | None -> xs
          | Some fixed -> List.filteri (fun i _ -> not (List.exists (fun (j, _, _) -> i = j) fixed)) xs
        in
        let rec rewrite = function
          | Call (name, args, placement) -> Call (name, keep name args, placement)
          | App (a, b) -> App (rewrite a, rewrite b)
          | Ite (p, a, b) -> Ite (p, rewrite a, rewrite b)
          | ForRange (v, l, h, b) -> ForRange (v, l, h, rewrite b)
          | ForRangeH (v, l, h, b) -> ForRangeH (v, l, h, rewrite b)
          | ForRangeDown (v, h, b) -> ForRangeDown (v, h, rewrite b)
          | Cond (s, b) -> Cond (s, rewrite b)
          | CondNot (s, b) -> CondNot (s, rewrite b)
          | Embed (e, b) -> Embed (e, rewrite b)
          | p -> p
        in
        let gadgets =
          List.map
            (fun g ->
              let body =
                match List.assoc_opt g.gname changes with
                | None -> g.gbody
                | Some fixed ->
                    specialized_calls :=
                      (g.gname, List.map (fun (_, name, n) -> (name, n)) fixed) :: !specialized_calls;
                    walk (List.map (fun (_, name, n) -> (name, Lit n)) fixed) g.gbody
              in
              { g with gparams = keep g.gname g.gparams; gbody = rewrite body })
            file.gadgets
        in
        propagate { file with gadgets; prog_body = Option.map rewrite file.prog_body }
      end
    in
    let result = propagate result in
    let result =
      try Qppm_admission.source (Qppm_admission.prepare result)
      with Qppm_admission.Refused message -> refuse "%s" message
    in
    (result, { specialized = bindings; specialized_calls = List.rev !specialized_calls })
