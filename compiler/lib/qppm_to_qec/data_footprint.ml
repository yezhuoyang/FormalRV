(* Data footprints and family-monomorphic gadget placement under a multi-code layout.
   docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3 P2.

   Footprint.  The footprint of a gadget is a finite set of [Code_layout.term]s over its
   local data wires (its data base taken as 0): one per data operand, its loop binders
   eliminated, and, for every call it makes at local offset o with actuals ā, each term of
   the callee's footprint with the callee's formals replaced by ā, shifted by o, and the
   caller's binders eliminated.  A direct self-call at offset 0 with its own formals adds
   nothing; any other recursion through a footprint is not bounded here.

   Placement.  Without a shifted call a gadget keeps the global layout: its wires are
   absolute and each operand chooses its family on its own (`Code_layout.resolve`), exactly
   as before.  A gadget called at a nonzero offset δ is placed in one family F: its body
   reads its data wires as `rv_database + w`, and every operand maps by F's own map
   (`Code_layout.place`).  A call site in a context that keeps the global layout is
   admitted iff δ + footprint provably lies inside F; a call site inside a gadget placed
   in F places its callee in F, which the caller's own footprint (that contains the
   callee's, shifted) already established at each of the caller's sites.  Two sites that
   need different families refuse, naming both. *)
open Gexpr
open Qppm_ast

type placement =
  | Global (* the fixed global layout, operands resolved one by one *)
  | Placed of Code_layout.family (* placed in one family; wires are rv_database + w *)
  | Free (* touches no data wire: any placement is the same *)
  | Refused of string (* a shifted call to it cannot be admitted *)

type event =
  | Access of idx * (string * idx * idx) list
  | Site of string * idx list * idx * (string * idx * idx) list
  | Opaque of string

(** The data accesses and call sites of a body, as `Lower_select` lowers it: literal `if` arms that select
    never lowers are skipped. *)
let events (body : ast) : event list =
  let out = ref [] in
  let emit e = out := e :: !out in
  let factors off binders pl =
    List.iter
      (fun (f : pfactor) ->
        match f.reg with
        | Anc -> ()
        | Q -> (
            match of_gexpr f.qubit with
            | e -> emit (Access (fold (Add (off, e)), binders))
            | exception Refused m -> emit (Opaque m)))
      pl
  in
  let rec walk off binders p =
    match p with
    | Nop | PrepMagic _ | ParityC _ | FrameC _ | Gate _ | Rot _ -> ()
    | App (a, b) ->
        walk off binders a;
        walk off binders b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> (
        match (of_gexpr lo, of_gexpr hi) with
        | lo, hi -> walk off ((v, lo, hi) :: binders) b
        | exception Refused m -> emit (Opaque m))
    | ForRangeDown (v, hi, b) -> (
        match of_gexpr hi with
        | hi -> walk off ((v, Lit 0, hi) :: binders) b
        | exception Refused m -> emit (Opaque m))
    | Ite (pred, x, y) -> (
        match fold (of_gpred pred) with
        | Lit 0 -> walk off binders y
        | Lit 1 -> walk off binders x
        | _ ->
            walk off binders x;
            walk off binders y
        | exception Refused _ -> ())
    | Cond (_, b) -> walk off binders b
    | CondNot (_, b) -> walk off binders b
    | Embed (e, b) -> (
        match of_gexpr e with
        | e -> walk (fold (Add (off, e))) binders b
        | exception Refused m -> emit (Opaque m))
    | Call (g, args, MapShift e) -> walk off binders (Embed (e, Call (g, args, MapId)))
    | Call (g, args, MapId) -> (
        match List.map of_gexpr args with
        | actuals -> emit (Site (g, actuals, off, binders))
        | exception Refused _ -> ())
    | MeasP (pl, _) | FrameP pl -> factors off binders pl
    | Meas (q, _) -> factors off binders [ { reg = Q; kind = Z; qubit = q; sel = None } ]
    | PpmRot r -> factors off binders r.paxis
  in
  walk (Lit 0) [] body;
  List.rev !out

type footprint = Known of Code_layout.term list | Unknown of string

let limit = 4096

(** A callee term seen from a call site: formals ↦ actuals, shifted by the site's offset, the site's binders
    eliminated. *)
let instantiate ~formals ~actuals ~off ~binders (t : Code_layout.term) =
  let env = List.combine formals actuals in
  let sub e = fold (subst_idx env e) in
  Code_layout.eliminate_all binders
    {
      Code_layout.tlo = fold (Add (off, sub t.tlo));
      thi = fold (Add (off, sub t.thi));
      eqs = List.map (fun (v, h) -> (v, sub h)) t.eqs;
    }

type table = {
  gadgets : (string, gadget) Hashtbl.t;
  memo : (string, footprint) Hashtbl.t;
  bounded : (string, Code_layout.term list) Hashtbl.t;
}

let table (gs : gadget list) =
  let gadgets = Hashtbl.create 16 in
  List.iter (fun g -> Hashtbl.replace gadgets g.gname g) gs;
  { gadgets; memo = Hashtbl.create 16; bounded = Hashtbl.create 16 }

let rec footprint ?(stack = []) (tb : table) (name : string) : footprint =
  match Hashtbl.find_opt tb.memo name with
  | Some f -> f
  | None -> (
      match Hashtbl.find_opt tb.gadgets name with
      | None -> Unknown (Printf.sprintf "gadget `%s` is not declared" name)
      | Some g ->
          let terms = Hashtbl.create 64 and order = ref [] in
          let add t =
            if not (Hashtbl.mem terms t) then begin
              Hashtbl.add terms t ();
              order := t :: !order;
              if Hashtbl.length terms > limit then
                raise
                  (Code_layout.Invalid (Printf.sprintf "more than %d distinct data-footprint terms" limit))
            end
          in
          let result =
            try
              List.iter
                (function
                  | Opaque m -> raise (Code_layout.Invalid m)
                  | Access (w, binders) -> (
                      match Code_layout.term_of ~binders w with
                      | Some t -> add t
                      | None ->
                          raise
                            (Code_layout.Invalid
                               (Printf.sprintf "the data wire %s has no bound over its loop binders" (pp w))))
                  | Site (h, actuals, off, binders) -> (
                      let self_identity =
                        h = name
                        && fold off = Lit 0
                        && List.length actuals = List.length g.gparams
                        && List.for_all2 (fun a p -> fold a = Var p) actuals g.gparams
                      in
                      if self_identity then ()
                      else if List.mem h (name :: stack) then
                        raise
                          (Code_layout.Invalid
                             (Printf.sprintf "the recursive call `%s` changes its placement or arguments" h))
                      else
                        match Hashtbl.find_opt tb.gadgets h with
                        | None -> ()
                        | Some callee -> (
                            if List.length callee.gparams <> List.length actuals then ()
                            else
                              match footprint ~stack:(name :: stack) tb h with
                              | Unknown m -> raise (Code_layout.Invalid m)
                              | Known ts ->
                                  List.iter
                                    (fun t ->
                                      match instantiate ~formals:callee.gparams ~actuals ~off ~binders t with
                                      | Some t -> add t
                                      | None ->
                                          raise
                                            (Code_layout.Invalid
                                               (Printf.sprintf
                                                  "the footprint of `%s` has no bound over the binders of \
                                                   its call in `%s`"
                                                  h name)))
                                    ts)))
                (events (Lower_desugar.desugar g.gbody));
              Known (List.rev !order)
            with Code_layout.Invalid m | Refused m -> Unknown m
          in
          (* A footprint that stopped at an enclosing gadget of the stack is not memoized. *)
          (match result with Unknown _ when stack <> [] -> () | _ -> Hashtbl.replace tb.memo name result);
          result)

(* The callee's term at the site with the site's binders not eliminated. *)
let instantiate_raw ~formals ~actuals ~off (t : Code_layout.term) =
  let env = List.combine formals actuals in
  let sub e = fold (subst_idx env e) in
  {
    Code_layout.tlo = fold (Add (off, sub t.tlo));
    thi = fold (Add (off, sub t.thi));
    eqs = List.map (fun (v, h) -> (v, sub h)) t.eqs;
  }

(** The bounded part of a gadget's footprint, for proposing call-site facts only (`Site_facts`): the footprint
    itself when it is known; otherwise the terms of the gadget's bounded wires and of its callees' bounded
    parts, each instantiated at its call, skipping an unbounded wire, a recursive call and an unknown part
    (one recursive lookup below a wrapper makes its whole footprint unknown). It is a subset of the data the
    gadget touches, never a placement or a bound on it. *)
let rec bounded_part ?(stack = []) (tb : table) (name : string) : Code_layout.term list =
  match footprint tb name with
  | Known ts -> ts
  | Unknown _ -> (
      match (Hashtbl.find_opt tb.bounded name, Hashtbl.find_opt tb.gadgets name) with
      | Some ts, _ -> ts
      | None, None -> []
      | None, Some g ->
          let terms = Hashtbl.create 64 and order = ref [] in
          let add t =
            if (not (Hashtbl.mem terms t)) && Hashtbl.length terms < limit then begin
              Hashtbl.add terms t ();
              order := t :: !order
            end
          in
          List.iter
            (function
              | Opaque _ -> ()
              | Access (w, binders) -> (
                  match
                    try Code_layout.term_of ~binders w with Refused _ | Code_layout.Invalid _ -> None
                  with
                  | Some t -> add t
                  | None -> ())
              | Site (h, actuals, off, binders) when h <> name && not (List.mem h stack) -> (
                  match Hashtbl.find_opt tb.gadgets h with
                  | Some callee when List.length callee.gparams = List.length actuals ->
                      List.iter
                        (fun t ->
                          match
                            try instantiate ~formals:callee.gparams ~actuals ~off ~binders t
                            with Refused _ | Code_layout.Invalid _ -> None
                          with
                          | Some t -> add t
                          | None -> ())
                        (bounded_part ~stack:(name :: stack) tb h)
                  | _ -> ())
              | Site _ -> ())
            (events (Lower_desugar.desugar g.gbody));
          let ts = List.rev !order in
          Hashtbl.replace tb.bounded name ts;
          ts)

(** The family that contains every term of a callee's footprint at a call site. *)
let site_family (fs : Code_layout.t) ~callee ~formals (ts : Code_layout.term list) ~actuals ~off ~binders :
    (Code_layout.family, string) result =
  let where = Printf.sprintf "call `%s` at offset %s" callee (pp off) in
  let rec go chosen = function
    | [] -> ( match chosen with Some (f, _) -> Ok f | None -> Error (where ^ ": empty footprint"))
    | t :: rest -> (
        (* the binders eliminated one by one lose the correlation between them and every
           conditional bound; when that bound is too loose, the same question is put with the
           binders kept as variables under their trip facts (path-sensitive) *)
        let eliminated = instantiate ~formals ~actuals ~off ~binders t in
        let by_elimination =
          Option.bind eliminated (fun t -> Option.map (fun f -> (f, t)) (Code_layout.family_of fs t))
        in
        let raw = instantiate_raw ~formals ~actuals ~off t in
        let located =
          match by_elimination with
          | Some r -> Some r
          | None -> Option.map (fun f -> (f, raw)) (Code_layout.inside_term_by_facts fs ~binders raw)
        in
        match (located, eliminated) with
        | None, None ->
            Error
              (Printf.sprintf "%s: the data footprint of `%s` has no bound over the call's loop binders" where
                 callee)
        | _, _ -> (
            let t = match eliminated with Some t -> t | None -> raw in
            let found = Option.map fst located in
            let t = match located with Some (_, u) -> u | None -> t in
            match (found, chosen) with
            | None, _ ->
                Error
                  (Printf.sprintf
                     "layout: %s: the data wires %s of `%s` are not provably inside one code family; a \
                      shifted call must stay inside one family"
                     where (Code_layout.pp_term t) callee)
            | Some f, None -> go (Some (f, t)) rest
            | Some f, Some (g, u) when f.Code_layout.name <> g.Code_layout.name ->
                Error
                  (Printf.sprintf
                     "layout: %s straddles two code families: data wires %s lie in %s and %s lie in %s" where
                     (Code_layout.pp_term u) g.name (Code_layout.pp_term t) f.name)
            | Some _, Some _ -> go chosen rest))
  in
  go None ts

type requirement =
  | Need of Code_layout.family * string (* a family, and where it was required *)
  | Zero of string * idx list * (string * idx * idx) list * string option
  | Empty
  | Fail of string

let same_placement a b =
  match (a, b) with
  | Global, Global | Free, Free -> true
  | Placed f, Placed g -> f.Code_layout.name = g.Code_layout.name
  | Refused m, Refused n -> m = n
  | _ -> false

(* The facts a call's family decision may use (`Code_layout`, "Facts the family decision may
   use"): the caller's `requires` and the callee's at its actuals. *)
let site_facts ctx ~callee ~formals ~actuals =
  Code_layout.facts_of_unit ctx @ Code_layout.callee_facts ~callee ~formals ~actuals

let describe_context = function None -> "the program body" | Some g -> "`" ^ g ^ "`"

(* A gadget no call chain from the program body reaches never runs: the calls in its body do not
   constrain the placement of the gadgets it names.  (It is still lowered, and refused there if
   its own wires cannot be placed.)  Without a program body every gadget is a root. *)
let reachable_contexts (tb : table) (body : ast option) contexts =
  match body with
  | None -> contexts
  | Some _ ->
      let module Names = Qppm_call_scope.Names in
      let calls ctx =
        Option.value ~default:[] (List.assoc_opt ctx contexts)
        |> List.fold_left
             (fun names -> function
               | Site (h, _, _, _) when Hashtbl.mem tb.gadgets h -> Names.add h names | _ -> names)
             Names.empty
      in
      let reached = Qppm_call_scope.reachable ~callees:(fun g -> calls (Some g)) (calls None) in
      List.filter (fun (c, _) -> match c with None -> true | Some g -> Names.mem g reached) contexts

(** Explicit closed-program projection, before specialization or entry wrapping. It does not preserve the
    removed gadgets as exported library entrypoints. Keep the original name/scope checks, all syntactic call
    edges and surviving source blocks; in particular, no arithmetic failure may erase an edge. *)
let closed_program source =
  let refuse why = raise (Qppm_admission.Refused ("closed program: " ^ why)) in
  let file = Qppm_parse.parse_file source in
  let body =
    match file.prog_body with
    | Some b -> b
    | None -> refuse "a program body is required; libraries retain all declarations"
  in
  ignore (Qppm_admission.normalize (Qppm_admission.check_names file));
  let module Names = Qppm_call_scope.Names in
  let blocks = Program_source.blocks source in
  let program_names =
    List.fold_left
      (fun names block ->
        match Program_source.head_kind block with
        | Program_source.Program (Some name) -> Names.add name names
        | _ -> names)
      (Names.singleton "program") blocks
  in
  if List.exists (fun g -> Names.mem g.gname program_names) file.gadgets then
    refuse "a gadget shares the program specification name";
  let tb = table file.gadgets in
  let reached =
    Qppm_call_scope.reachable (Qppm_call_scope.callees body) ~callees:(fun name ->
        match Hashtbl.find_opt tb.gadgets name with
        | Some g -> Qppm_call_scope.callees g.gbody
        | None -> refuse ("reachable callee `" ^ name ^ "` is not declared"))
  in
  let dropped =
    List.filter_map (fun g -> if Names.mem g.gname reached then None else Some g.gname) file.gadgets
  in
  let removed = Names.of_list dropped in
  let text =
    if dropped = [] then source
    else
      String.concat ""
        (List.filter
           (fun block ->
             match Program_source.head_kind block with
             | Program_source.Gadget name | Program_source.Spec name -> not (Names.mem name removed)
             | _ -> true)
           blocks)
  in
  let expected = { file with gadgets = List.filter (fun g -> Names.mem g.gname reached) file.gadgets } in
  if Qppm_parse.parse_file text <> expected then
    refuse "source block filtering changed more than the unreachable declarations";
  (text, dropped)

(* Whether each operand of gadget [name] places itself in a family under the gadget's own facts
   (so the gadget can keep the global layout).  An unbounded footprint is not judged here. *)
let resolves_by_itself fs tb name =
  match footprint tb name with
  | Known ts ->
      (* the gadget's own `requires` only: the `.qec` carries them; a wire that needs the facts of its
         call sites is addressed through the placed data base instead (`Placed`) *)
      Code_layout.with_facts (Code_layout.facts_of_unit_requires (Some name)) (fun () ->
          List.for_all
            (fun t ->
              Code_layout.family_of fs t <> None || Code_layout.inside_term_by_facts fs ~binders:[] t <> None)
            ts)
  | Unknown _ -> true

(** Placement of every gadget of an admitted source under layout [fs]. *)
let assign (fs : Code_layout.t) (gs : gadget list) (body : ast option) : string -> placement =
  let tb = table gs in
  (* Layout, source contracts and ambient facts are fixed during this assignment;
     only placement modes change between steps. Keep this decision local to the
     invocation, and cache only returned answers so exceptions still propagate. *)
  let self_resolving = Hashtbl.create 16 in
  let resolves_cached name =
    match Hashtbl.find_opt self_resolving name with
    | Some answer -> answer
    | None ->
        let answer = resolves_by_itself fs tb name in
        Hashtbl.add self_resolving name answer;
        answer
  in
  (* Every caller supplies [ts] from this table's canonical [footprint]. The
     callee's formals and footprint, layout, contracts and ambient facts remain
     fixed; a site's caller, actuals, offset and binders complete its identity.
     Mode changes decide whether to ask, not the result of the same question. *)
  let site_results = Hashtbl.create 32 in
  let site_cached ctx ~callee ts ~actuals ~off ~binders =
    let key = (ctx, callee, actuals, off, binders) in
    match Hashtbl.find_opt site_results key with
    | Some result -> result
    | None ->
        let formals = (Hashtbl.find tb.gadgets callee).gparams in
        let result =
          Code_layout.with_facts (site_facts ctx ~callee ~formals ~actuals) (fun () ->
              site_family fs ~callee ~formals ts ~actuals ~off ~binders)
        in
        Hashtbl.add site_results key result;
        result
  in
  let modes = Hashtbl.create 16 in
  List.iter (fun g -> Hashtbl.replace modes g.gname Global) gs;
  let mode name = Option.value ~default:Global (Hashtbl.find_opt modes name) in
  let contexts =
    (match body with Some b -> [ (None, Lower_desugar.desugar b) ] | None -> [])
    @ List.map (fun g -> (Some g.gname, Lower_desugar.desugar g.gbody)) gs
  in
  let contexts = List.map (fun (c, b) -> (c, events b)) contexts in
  let contexts = reachable_contexts tb body contexts in
  let step () =
    Compile_profile.stage "footprint-step" (fun () ->
        let reqs = Hashtbl.create 16 in
        let require h r = Hashtbl.replace reqs h (r :: Option.value ~default:[] (Hashtbl.find_opt reqs h)) in
        Compile_profile.stage "footprint-requirements" (fun () ->
            List.iter
              (fun (ctx, evs) ->
                let ctx_mode = match ctx with None -> Global | Some g -> mode g in
                List.iter
                  (function
                    | Site (h, actuals, off, binders) when Hashtbl.mem tb.gadgets h -> (
                        let callee = Hashtbl.find tb.gadgets h in
                        if List.length callee.gparams <> List.length actuals then ()
                        else
                          match ctx_mode with
                          | Placed fc ->
                              require h
                                (Need
                                   ( fc,
                                     Printf.sprintf "its call in %s, which is placed in %s"
                                       (describe_context ctx) fc.Code_layout.name ))
                          | Global | Free | Refused _ -> (
                              if fold off = Lit 0 then
                                require h (Zero (describe_context ctx, actuals, binders, ctx))
                              else
                                match footprint tb h with
                                | Unknown m ->
                                    require h
                                      (Fail
                                         (Printf.sprintf
                                            "layout: call `%s` at offset %s in %s: the data footprint of \
                                             `%s` cannot be bounded: %s"
                                            h (pp off) (describe_context ctx) h m))
                                | Known [] -> require h Empty
                                | Known ts -> (
                                    match site_cached ctx ~callee:h ts ~actuals ~off ~binders with
                                    | Ok f ->
                                        require h
                                          (Need
                                             ( f,
                                               Printf.sprintf "its call at offset %s in %s" (pp off)
                                                 (describe_context ctx) ))
                                    | Error m -> require h (Fail (m ^ " (in " ^ describe_context ctx ^ ")"))))
                        )
                    | _ -> ())
                  evs)
              contexts);
        let changed = ref false in
        List.iter
          (fun g ->
            Compile_profile.stage ("footprint-classify " ^ g.gname) (fun () ->
                let rs = List.rev (Option.value ~default:[] (Hashtbl.find_opt reqs g.gname)) in
                let fails = List.filter_map (function Fail m -> Some m | _ -> None) rs in
                let needs = List.filter_map (function Need (f, w) -> Some (f, w) | _ -> None) rs in
                let next =
                  match (fails, needs) with
                  | m :: _, _ -> Refused m
                  | [], [] -> (
                      if List.mem Empty rs then Free
                      else
                        (* Placement by the unshifted call sites.  A gadget with no shifted call keeps the
               global layout when each of its operands can choose its family on its own.  When
               some operand cannot (a wire `ppBase + 1` over the gadget's own formal, bounded only
               by what its callers pass), the gadget is placed in the one family F that every one
               of its unshifted call sites provably lies in: each site's instantiated footprint
               is inside F under the caller's and the callee's `requires` (the admission of a
               call of a placed gadget, `Zero`), so every operand of every call maps by F. *)
                        let zeros =
                          List.filter_map (function Zero (c, a, b, u) -> Some (c, a, b, u) | _ -> None) rs
                        in
                        if zeros = [] || resolves_cached g.gname then Global
                        else
                          match footprint tb g.gname with
                          | Unknown _ -> Global
                          | Known ts -> (
                              let site (_, actuals, binders, unit) =
                                site_cached unit ~callee:g.gname ts ~actuals ~off:(Lit 0) ~binders
                              in
                              let results = List.map site zeros in
                              match results with
                              | Ok f :: rest
                                when List.for_all
                                       (function
                                         | Ok f' -> f'.Code_layout.name = f.Code_layout.name
                                         | Error _ -> false)
                                       rest ->
                                  Placed f
                              | _ -> Global))
                  | [], (f, w) :: rest -> (
                      match List.find_opt (fun (f', _) -> f'.Code_layout.name <> f.Code_layout.name) rest with
                      | Some (f', w') ->
                          Refused
                            (Printf.sprintf
                               "layout: gadget `%s` would be compiled for two code families: %s by %s and %s \
                                by %s; a placed gadget is family-monomorphic"
                               g.gname f.name w f'.name w')
                      | None -> (
                          let zero_ok (ctx, actuals, binders, unit) =
                            match footprint tb g.gname with
                            | Known ts -> (
                                match site_cached unit ~callee:g.gname ts ~actuals ~off:(Lit 0) ~binders with
                                | Ok f' when f'.Code_layout.name = f.name -> None
                                | Ok f' ->
                                    Some
                                      (Printf.sprintf
                                         "layout: gadget `%s` is placed in %s by %s, but its unshifted call \
                                          in %s lies in %s"
                                         g.gname f.name w ctx f'.name)
                                | Error _ when ts = [] -> None
                                | Error m ->
                                    Some
                                      (Printf.sprintf
                                         "layout: gadget `%s` is placed in %s by %s, but its unshifted call \
                                          in %s is not provably inside it: %s"
                                         g.gname f.name w ctx m))
                            | Unknown m ->
                                Some
                                  (Printf.sprintf
                                     "layout: gadget `%s` is placed in %s by %s; its data footprint cannot \
                                      be bounded: %s"
                                     g.gname f.name w m)
                          in
                          match
                            List.find_map
                              (function Zero (c, a, b, u) -> zero_ok (c, a, b, u) | _ -> None)
                              rs
                          with
                          | Some m -> Refused m
                          | None -> Placed f))
                in
                if not (same_placement next (mode g.gname)) then (
                  changed := true;
                  Hashtbl.replace modes g.gname next)))
          gs;
        !changed)
  in
  let rec fix n =
    if step () then
      if n = 0 then
        List.iter
          (fun g ->
            match mode g.gname with
            | Global -> ()
            | _ ->
                Hashtbl.replace modes g.gname
                  (Refused (Printf.sprintf "layout: the placement of gadget `%s` did not converge" g.gname)))
          gs
      else fix (n - 1)
  in
  fix ((2 * List.length gs) + 4);
  (* A free unit calls only free units (the L4 rules, SelectLayout.lean `callAdm`: `.free` is
     admitted from anywhere, but a free caller admits nothing else).  A gadget is Free because
     its footprint is empty, and its footprint contains every callee's, instantiated and shifted;
     so every gadget it reaches has an empty footprint too and is Free whatever its other call
     sites asked (an empty footprint touches no family).  The footprint of each reachable gadget
     is computed again on its own: a non-empty or unbounded one means the composition dropped it
     (a call skipped for its arity, say), and the Free gadget is refused, naming both. *)
  let callees name =
    match Hashtbl.find_opt tb.gadgets name with
    | None -> []
    | Some g ->
        List.sort_uniq compare
          (List.filter_map
             (function Site (h, _, _, _) when h <> name && Hashtbl.mem tb.gadgets h -> Some h | _ -> None)
             (events (Lower_desugar.desugar g.gbody)))
  in
  let reached = Hashtbl.create 16 in
  let rec close root name =
    List.iter
      (fun h ->
        if not (Hashtbl.mem reached h) then begin
          Hashtbl.replace reached h ();
          let disagree what =
            let m =
              Printf.sprintf
                "layout: gadget `%s` has an empty data footprint, so it is Free and may call only Free \
                 gadgets, but it reaches `%s`%s, whose data footprint is %s; the footprint composition \
                 disagrees with the callee's own footprint"
                root h
                (if name = root then "" else " through `" ^ name ^ "`")
                what
            in
            Hashtbl.replace modes root (Refused m);
            if name <> root then Hashtbl.replace modes name (Refused m)
          in
          match footprint tb h with
          | Known [] ->
              Hashtbl.replace modes h Free;
              close root h
          | Known ts -> disagree (String.concat ", " (List.map Code_layout.pp_term ts))
          | Unknown m -> disagree ("unbounded (" ^ m ^ ")")
        end)
      (callees name)
  in
  List.iter
    (fun name ->
      Hashtbl.replace reached name ();
      close name name)
    (List.filter_map (fun g -> if mode g.gname = Free then Some g.gname else None) gs);
  mode
