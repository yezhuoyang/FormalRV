(* Normalize existing non-affine MGen placements by source inlining. No syntax
   extension and no change to production progc. Affine-only files are returned
   unchanged. Table placements and recursive mapped closures are refused
   explicitly. Production callers must first use Progc.elaborate ~keep_placements:true to
   resolve reversed declarations and gadget-local record bases. An opt-in entry plan
   admits only named, bounded, decreasing literal recursion under retained source
   equalities; generic declarations remain unchanged.

   The normalization keeps every binder's name and substitutes, exactly as the
   Lean elaborator's own `Circ.substE` and `Circ.place` do on a call-free body
   (formals to the actual expressions, wires through the composed placement, a
   loop or parity binder shadowing the formals it rebinds).  A binder of an
   inlined body that an actual expression or the placement mentions would capture
   it; that binder alone is renamed to a fresh `mapLocal` name (Pinnacle2026), and
   every other keeps its name.  The Lean mirror `FormalRV/Descent/Passes/MapInline*`
   refuses a capture instead, so a unit pinned there (Jacinto2026, which has none)
   is exactly the mirror's output and certified by its soundness theorem. *)
open Gexpr
open Prog

exception Refused of string

let refuse s = raise (Refused ("map inlining: " ^ s))

let affine = function
  | MGen (Var v) when v = idx_var -> true
  | MGen (Add (a, b)) ->
      (a = Var idx_var && not (mentions_e idx_var b)) || (b = Var idx_var && not (mentions_e idx_var a))
  | _ -> false

let rec needed = function
  | CCall (_, _, m) -> not (affine m)
  | CSeq (a, b) | CIte (_, a, b) -> needed a || needed b
  | CCif (_, b)
  | CCifPar (_, _, _, _, b)
  | CCtrl (_, b)
  | CEmbed (_, b)
  | CForRange (_, _, _, b)
  | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      needed b
  | _ -> false

(* An optional, contract-restricted entry slice. Generic declarations and their
   formals are never specialized. The caller must supply the actual parsed
   source requirements; only unconditional literal equalities admit bindings. *)
type entry_plan = {
  entry : string;
  bindings : (string * int) list;
  inline : string list;
  ranked : (string * string * int) list;
}

type report = {
  inlined_calls : int;
  visited_nodes : int;
  pruned_guards : int;
  expanded_by_callee : (string * int) list;
  outlined : (string * string * string * int) list;
}

(* Circ.instantiate evaluates a callee's unpassed scalar reads in the caller's
   loop environment. Alpha-renaming a caller binder, or substituting an inlined
   body beneath caller formals, must not silently change those reads. Check the
   entire file: even a retained affine call can be affected by alpha-renaming.
   This is conservative admission, not a new source-scope semantics. *)
let check_ambient_capture (file : prog_file) =
  let module Names = Qppm_call_scope.Names in
  let direct (d : gadget_decl) =
    let vars = ref [] and arrays = ref [] in
    let expr bound e = Prog_check.fv bound e vars arrays in
    let pred bound p = List.iter (expr bound) (Prog_check.pred_exprs p) in
    let rec walk bound = function
      | CSkip -> ()
      | CX_ q | CH q -> expr bound q
      | CCXg (a, b) | CRz (a, b) | CMeasure (a, b) ->
          expr bound a;
          expr bound b
      | CCCX (a, b, c) -> List.iter (expr bound) [ a; b; c ]
      | CSeq (a, b) ->
          walk bound a;
          walk bound b
      | CIte (p, a, b) ->
          pred bound p;
          walk bound a;
          walk bound b
      | CCtrl (q, b) | CEmbed (q, b) | CCif (q, b) ->
          expr bound q;
          walk bound b
      | CCifPar (v, n, s, p, b) ->
          expr bound n;
          expr (v :: bound) s;
          pred (v :: bound) p;
          walk bound b
      | CForRange (v, l, h, b) | CForRangeH (v, l, h, b) ->
          expr bound l;
          expr bound h;
          walk (v :: bound) b
      | CForRangeDown (v, h, b) ->
          expr bound h;
          walk (v :: bound) b
      | CCall (_, args, m) ->
          List.iter (expr bound) args;
          List.iter (expr (idx_var :: bound)) (Prog_check.map_exprs m)
    in
    walk d.dparams d.dbody;
    Names.of_list !vars
  in
  let rows =
    List.map (fun d -> (d.dname, (direct d, List.map fst (Prog_check.call_arg_sites d.dbody)))) file.fgadgets
  in
  let rec reachable seen = function
    | [] -> Names.empty
    | name :: rest when Names.mem name seen -> reachable seen rest
    | name :: rest ->
        let own, calls =
          match List.assoc_opt name rows with
          | Some row -> row
          | None -> refuse ("unknown callee in scalar-scope check: " ^ name)
        in
        Names.union own (reachable (Names.add name seen) (calls @ rest))
  in
  let implicit = List.map (fun (name, _) -> (name, reachable Names.empty [ name ])) rows in
  let rec check caller locals = function
    | CCall (name, _, _) -> (
        let reads =
          match List.assoc_opt name implicit with
          | Some x -> x
          | None -> refuse ("unknown callee in scalar-scope check: " ^ name)
        in
        match Names.choose_opt (Names.inter locals reads) with
        | None -> ()
        | Some scalar ->
            refuse
              (Printf.sprintf
                 "caller %s binds %s, read implicitly by callee %s; pass it explicitly or remove the shadow \
                  before normalization"
                 caller scalar name))
    | CSeq (a, b) | CIte (_, a, b) ->
        check caller locals a;
        check caller locals b
    | CForRange (v, _, _, b) | CForRangeH (v, _, _, b) | CForRangeDown (v, _, b) ->
        check caller (Names.add v locals) b
    | CCif (_, b) | CCifPar (_, _, _, _, b) | CCtrl (_, b) | CEmbed (_, b) -> check caller locals b
    | _ -> ()
  in
  List.iter (fun d -> check d.dname (Names.of_list d.dparams) d.dbody) file.fgadgets;
  List.iter (fun p -> check p.pname Names.empty p.pbody) file.fprograms

let apply ?(node_limit = 200000) ?entry_plan ?(outline_ranked = false) ?(preconditions = [])
    (file : prog_file) =
  if outline_ranked && entry_plan = None then refuse "outlining requires an admitted entry plan";
  let globals =
    match entry_plan with
    | None -> []
    | Some plan ->
        if List.length (List.filter (fun p -> p.pname = plan.entry) file.fprograms) <> 1 then
          refuse "entry expansion requires one matching program";
        let clauses = Option.value ~default:[] (List.assoc_opt plan.entry preconditions) in
        let seen = Hashtbl.create 8 in
        List.iter
          (fun (name, value) ->
            if value < 0 || (not (List.mem name file.fparams)) || Hashtbl.mem seen name then
              refuse ("invalid or repeated entry binding: " ^ name);
            Hashtbl.add seen name ();
            if
              not
                (List.exists
                   (fun (c : Requires.clause) ->
                     c.qvars = [] && c.premise = []
                     &&
                     match c.disj with
                     | [ { rel = Requires.Eq; lhs = Var v; rhs = Lit n } ]
                     | [ { rel = Requires.Eq; lhs = Lit n; rhs = Var v } ] ->
                         v = name && n = value
                     | _ -> false)
                   clauses)
            then refuse ("entry binding lacks an unconditional source equality: " ^ name))
          plan.bindings;
        List.iter
          (fun (name, rank, limit) ->
            if limit < 0 then refuse ("negative recursive rank limit: " ^ name);
            match List.find_opt (fun g -> g.dname = name) file.fgadgets with
            | Some g when List.mem rank g.dparams -> ()
            | _ -> refuse ("unknown recursive rank formal: " ^ name ^ "." ^ rank))
          plan.ranked;
        List.map (fun (name, n) -> (name, Lit n)) plan.bindings
  in
  if
    entry_plan = None
    && not
         (List.exists (fun g -> needed g.dbody) file.fgadgets
         || List.exists (fun p -> needed p.pbody) file.fprograms)
  then
    (file, { inlined_calls = 0; visited_nodes = 0; pruned_guards = 0; expanded_by_callee = []; outlined = [] })
  else begin
    check_ambient_capture file;
    (* All names, including sum binders, are reserved before generating any.
       A fresh binder can never capture a caller expression or a frozen map. *)
    let used = Hashtbl.create 128 in
    let add v = Hashtbl.replace used v () in
    let rec names_e = function
      | Var v -> add v
      | Lit _ -> ()
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
          names_e a;
          names_e b
      | Arr (n, e) | TableMax (n, e) ->
          add n;
          names_e e
      | IfLt (a, b, c, d) -> List.iter names_e [ a; b; c; d ]
      | RecBand (a, b, c) -> List.iter names_e [ a; b; c ]
      | Sum (v, n, b) ->
          add v;
          names_e n;
          names_e b
    in
    let names_p = function
      | PIsZero e | PNonzero e -> names_e e
      | PTestBit (a, b) ->
          names_e a;
          names_e b
    in
    let rec names = function
      | CSkip -> ()
      | CX_ q | CH q -> names_e q
      | CCXg (a, b) | CRz (a, b) | CMeasure (a, b) ->
          names_e a;
          names_e b
      | CCCX (a, b, c) -> List.iter names_e [ a; b; c ]
      | CSeq (a, b) ->
          names a;
          names b
      | CCtrl (q, b) | CEmbed (q, b) | CCif (q, b) ->
          names_e q;
          names b
      | CCifPar (v, n, s, p, b) ->
          add v;
          names_e n;
          names_e s;
          names_p p;
          names b
      | CForRange (v, l, h, b) | CForRangeH (v, l, h, b) ->
          add v;
          names_e l;
          names_e h;
          names b
      | CForRangeDown (v, h, b) ->
          add v;
          names_e h;
          names b
      | CIte (p, a, b) ->
          names_p p;
          names a;
          names b
      | CCall (n, args, m) -> (
          add n;
          List.iter names_e args;
          match m with MGen e -> names_e e | MTable es -> List.iter names_e es)
    in
    List.iter add file.fparams;
    List.iter
      (fun g ->
        add g.dname;
        List.iter add g.dparams;
        names_e g.dwidth;
        names_e g.dcwidth;
        names g.dbody)
      file.fgadgets;
    List.iter
      (fun p ->
        names_e p.pqubits;
        names_e p.precords;
        names p.pbody)
      file.fprograms;
    (* Fresh names are drawn only for `sum` binders inside substituted expressions, left
       to right (explicit [let]s below); a program body's binders keep their names. *)
    let cursor = ref 0 in
    let rec fresh () =
      let v = "mapLocal" ^ string_of_int !cursor in
      incr cursor;
      if Hashtbl.mem used v then fresh ()
      else (
        add v;
        v)
    in
    (* Reuse source substitution after freshening expression binders. *)
    let rec alpha_sum = function
      | Sum (v, n, b) ->
          let w = fresh () in
          let n = alpha_sum n in
          Sum (w, n, alpha_sum (subst_e [ (v, Var w) ] b))
      | Add (a, b) ->
          let a = alpha_sum a in
          Add (a, alpha_sum b)
      | Sub (a, b) ->
          let a = alpha_sum a in
          Sub (a, alpha_sum b)
      | Mul (a, b) ->
          let a = alpha_sum a in
          Mul (a, alpha_sum b)
      | Div (a, b) ->
          let a = alpha_sum a in
          Div (a, alpha_sum b)
      | Mod (a, b) ->
          let a = alpha_sum a in
          Mod (a, alpha_sum b)
      | Pow (a, b) ->
          let a = alpha_sum a in
          Pow (a, alpha_sum b)
      | Arr (n, e) -> Arr (n, alpha_sum e)
      | TableMax _ -> refuse "tableMax has no source substitution image"
      | IfLt (a, b, c, d) ->
          let a = alpha_sum a in
          let b = alpha_sum b in
          let c = alpha_sum c in
          IfLt (a, b, c, alpha_sum d)
      | RecBand (a, b, c) ->
          let a = alpha_sum a in
          let b = alpha_sum b in
          RecBand (a, b, alpha_sum c)
      | e -> e
    in
    let expr aliases e = subst_e aliases (alpha_sum e) in
    let pred aliases = function
      | PIsZero e -> PIsZero (expr aliases e)
      | PNonzero e -> PNonzero (expr aliases e)
      | PTestBit (a, b) ->
          let a = expr aliases a in
          PTestBit (a, expr aliases b)
    in
    (* Fold only a decision, never an arbitrary emitted source index. This is
       the same checked natural constant recognizer used by Qppm_specialize. *)
    let constant e =
      try match Gexpr.fold (Gexpr.of_gexpr e) with Lit n when n >= 0 -> Some n | _ -> None
      with Gexpr.Refused _ -> None
    in
    let decision = function
      | PIsZero e -> Option.map (( = ) 0) (constant e)
      | PNonzero e -> Option.map (( <> ) 0) (constant e)
      | PTestBit _ -> None
    in
    let calls = ref 0 and nodes = ref 0 and pruned = ref 0 in
    let expanded = Hashtbl.create 16 in
    let outlines = ref [] and generated = ref [] in
    let rec walk stack ranks active_globals aliases placement body =
      incr nodes;
      if !nodes > node_limit then refuse "explicit node limit exceeded";
      let e = expr aliases in
      let mapped q = match placement with None -> q | Some m -> subst_e [ (idx_var, q) ] m in
      let q x = mapped (e x) in
      let go = walk stack ranks active_globals aliases placement in
      (* A binder shadows the formal it rebinds; an actual expression or the placement that
         mentions it would be captured, so it alone is renamed, its body reading the fresh name. *)
      let bind v =
        let a = List.remove_assoc v aliases in
        if
          List.exists (fun (_, x) -> mentions_e v x) a
          || match placement with Some m -> mentions_e v m | None -> false
        then
          let w = fresh () in
          (w, (v, Var w) :: a)
        else (v, a)
      in
      match body with
      | CSkip -> CSkip
      | CX_ x -> CX_ (q x)
      | CH x -> CH (q x)
      | CCXg (a, b) ->
          let a = q a in
          CCXg (a, q b)
      | CCCX (a, b, c) ->
          let a = q a in
          let b = q b in
          CCCX (a, b, q c)
      | CRz (x, k) ->
          let x = q x in
          CRz (x, e k)
      | CMeasure (x, r) ->
          let x = q x in
          CMeasure (x, e r)
      | CCtrl (x, b) ->
          let x = q x in
          CCtrl (x, go b)
      | CSeq (a, b) ->
          let a = go a in
          CSeq (a, go b)
      | CCif (r, b) ->
          let r = e r in
          CCif (r, go b)
      | CCifPar (v, n, s, p, b) ->
          let w, a = bind v in
          (* The parity binder scopes the selector, the mask and the body, as in `Circ.substE`. *)
          let n = e n in
          let s = expr a s in
          let p = pred a p in
          CCifPar (w, n, s, p, walk stack ranks active_globals a placement b)
      | CForRange (v, l, h, b) ->
          let w, a = bind v in
          let l = e l in
          let h = e h in
          CForRange (w, l, h, walk stack ranks active_globals a placement b)
      | CForRangeH (v, l, h, b) ->
          let w, a = bind v in
          let l = e l in
          let h = e h in
          CForRangeH (w, l, h, walk stack ranks active_globals a placement b)
      | CForRangeDown (v, h, b) ->
          let w, a = bind v in
          let h = e h in
          CForRangeDown (w, h, walk stack ranks active_globals a placement b)
      | CIte (p, a, b) -> (
          let p = pred aliases p in
          match if entry_plan = None then None else decision p with
          | Some take_left ->
              incr pruned;
              go (if take_left then a else b)
          | None ->
              let a = go a in
              CIte (p, a, go b))
      | CEmbed (off, b) -> (
          match placement with
          | None ->
              let off = e off in
              CEmbed (off, go b)
          | Some _ -> walk stack ranks active_globals aliases (Some (mapped (Add (e off, Var idx_var)))) b)
      | CCall (name, args, m) ->
          let actuals = List.map e args in
          let m =
            match m with
            | MGen x -> MGen (expr (List.remove_assoc idx_var aliases) x)
            | MTable _ -> refuse "finite table placement is not implemented"
          in
          let local = match m with MGen x -> x | _ -> assert false in
          let offset = function
            | MGen (Var v) when v = idx_var -> Lit 0
            | x -> (
                match Ctrl_elim.shift_offset_of x with
                | Some e -> e
                | None -> refuse "unsupported affine composition")
          in
          let composed =
            match (entry_plan, placement) with
            | Some _, Some outer when affine (MGen outer) && affine m -> (
                (* Preserve a retained shift call in the production map grammar;
                   nested affine shifts need not expand an unrelated callee. *)
                let a = offset (MGen outer)
                and b = offset m in
                let off = match (a, b) with Lit 0, x | x, Lit 0 -> x | _ -> Add (a, b) in
                match off with Lit 0 -> Var idx_var | _ -> Add (Var idx_var, off))
            | _ -> mapped local
          in
          (* The production map converter recognizes offset+#i even when the
             offset is a variable. Its #i+variable pattern is ambiguous with
             a general Add(_,Var _) shift, so use the admitted spelling. *)
          let composed =
            if entry_plan <> None && affine (MGen composed) then
              match offset (MGen composed) with Lit 0 -> Var idx_var | off -> Add (off, Var idx_var)
            else composed
          in
          let selected =
            match entry_plan with
            | None -> false
            | Some plan -> List.mem name plan.inline || List.exists (fun (n, _, _) -> n = name) plan.ranked
          in
          if
            (entry_plan = None && placement = None && affine m)
            || (entry_plan <> None && (not selected) && affine (MGen composed))
          then CCall (name, actuals, if entry_plan = None then m else MGen composed)
          else begin
            if entry_plan <> None && not selected then refuse ("unselected non-affine entry call: " ^ name);
            let g =
              match List.find_opt (fun g -> g.dname = name) file.fgadgets with
              | Some g -> g
              | None -> refuse ("unknown mapped callee " ^ name)
            in
            if List.length g.dparams <> List.length actuals then refuse ("arity at " ^ name);
            let ranked =
              match entry_plan with
              | None -> None
              | Some plan -> List.find_opt (fun (n, _, _) -> n = name) plan.ranked
            in
            let outline_root = outline_ranked && ranked <> None && ranks = [] in
            let call_actuals = actuals in
            let ranks, actuals =
              match ranked with
              | None ->
                  if List.mem name stack then refuse ("recursive mapped closure at " ^ name);
                  (ranks, actuals)
              | Some (_, formal, limit) ->
                  let actual = List.assoc formal (List.combine g.dparams actuals) in
                  let rank =
                    match constant actual with
                    | Some n when n <= limit -> n
                    | _ -> refuse ("recursive rank is not a bounded closed natural: " ^ name)
                  in
                  (match List.assoc_opt name ranks with
                  | Some previous when rank >= previous -> refuse ("recursive rank did not decrease: " ^ name)
                  | _ -> ());
                  if List.mem name stack && match stack with head :: _ -> head <> name | [] -> false then
                    refuse ("mutual recursive expansion is unsupported: " ^ name);
                  (* Only this already recognized closed rank becomes a
                     literal. Quantum indices, record indices and other source
                     arguments retain their original expression syntax. *)
                  ( (name, rank) :: List.remove_assoc name ranks,
                    List.map2
                      (fun parameter actual -> if parameter = formal then Lit rank else actual)
                      g.dparams actuals )
            in
            if outline_root then begin
              if not (affine (MGen composed)) then
                refuse ("outlined call requires an affine placement: " ^ name);
              let formal = match ranked with Some (_, formal, _) -> formal | None -> assert false in
              let rank = List.assoc name ranks in
              let helper =
                match
                  List.find_opt
                    (fun (original, _, r, n) -> original = name && r = formal && n = rank)
                    !outlines
                with
                | Some (_, helper, _, _) -> helper
                | None ->
                    let rec choose i =
                      let candidate = name ^ "Outlined" ^ string_of_int rank ^ "_" ^ string_of_int i in
                      if Hashtbl.mem used candidate then choose (i + 1)
                      else (
                        add candidate;
                        candidate)
                    in
                    let helper = choose 0 in
                    (* The helper retains its original interface and ambient
                       reads. Only the already admitted rank is specialized;
                       entry-only global equalities do not enter this body. *)
                    let aliases = List.map (fun p -> (p, if p = formal then Lit rank else Var p)) g.dparams in
                    incr calls;
                    Hashtbl.replace expanded name
                      (1 + Option.value ~default:0 (Hashtbl.find_opt expanded name));
                    let body = walk [ name ] [ (name, rank) ] [] aliases None g.dbody in
                    generated := { g with dname = helper; dbody = body } :: !generated;
                    outlines := (name, helper, formal, rank) :: !outlines;
                    helper
              in
              CCall (helper, call_actuals, MGen composed)
            end
            else begin
              (* Admission above rules out implicit callee reads of caller
               binders/formals. Only explicit actuals cross this boundary. *)
              let aliases =
                List.combine g.dparams actuals
                @ List.filter (fun (n, _) -> not (List.mem n g.dparams)) active_globals
              in
              incr calls;
              Hashtbl.replace expanded name (1 + Option.value ~default:0 (Hashtbl.find_opt expanded name));
              walk (name :: stack) ranks active_globals aliases (Some composed) g.dbody
            end
          end
    in
    let gadgets =
      match entry_plan with
      | Some _ -> file.fgadgets
      | None ->
          List.map (fun g -> { g with dbody = walk [ g.dname ] [] globals [] None g.dbody }) file.fgadgets
    in
    let programs =
      List.map
        (fun p ->
          match entry_plan with
          | Some plan when p.pname <> plan.entry -> p
          | _ -> { p with pbody = walk [] [] globals globals None p.pbody })
        file.fprograms
    in
    ( { file with fgadgets = gadgets @ List.rev !generated; fprograms = programs },
      {
        inlined_calls = !calls;
        visited_nodes = !nodes;
        pruned_guards = !pruned;
        expanded_by_callee = Hashtbl.fold (fun n k acc -> (n, k) :: acc) expanded [] |> List.sort compare;
        outlined = List.rev !outlines;
      } )
  end
