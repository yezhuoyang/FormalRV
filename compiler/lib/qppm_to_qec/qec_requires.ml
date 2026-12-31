(* Carry each `.qppm` gadget spec's `requires` into the lowered `.qec` gadget of the same name.
   The lowering keeps a gadget's source formals first and in
   order (renaming one that shadows a program parameter, `addBase` -> `qecParam30`, and
   appending its frame formals), so the precondition is renamed by position.  A derived
   gadget (the spacelike trips) inherits its source's precondition in `Spacelike_pass`. *)

(* `gadget NAME(p1, p2, …):` lines of a `.qppm` text: each gadget's source formals. *)
let source_formals (text : string) : (string * string list) list =
  List.filter_map
    (fun l ->
      let t = String.trim l in
      let n = String.length t in
      if
        String.length l > 0
        && l.[0] <> ' '
        && l.[0] <> '\t'
        && n > 7
        && String.sub t 0 7 = "gadget "
        && t.[n - 1] = ':'
      then
        match (String.index_opt t '(', String.rindex_opt t ')') with
        | Some i, Some j when i < j ->
            let name = String.trim (String.sub t 7 (i - 7)) in
            let ps =
              String.sub t (i + 1) (j - i - 1)
              |> String.split_on_char ',' |> List.map String.trim
              |> List.filter (( <> ) "")
            in
            Some (name, ps)
        | _ -> None
      else None)
    (String.split_on_char '\n' text)

(* The renamed formals (`qecParamN`) of a lowered gadget, paired with the source formals [ps] they
   stand for.  [names]: the lowered scalar formals (frame formals removed); [consts]: the formals the
   specializer fixed, by the name it saw; [cloned]: the formals a copy was made for (`Shape_copies`).
   The lowered formals keep the source's order, renamed or not, so walking the two lists together
   pairs each source formal the gadget no longer names with the next lowered formal that is no
   source name; a fixed or cloned formal consumes nothing, and a source formal with no counterpart
   before the next source name is gone.  The numbers of the renamed names are not their order once
   two hygiene runs renamed them (a run after `compact-layout` numbers its names after every name of
   the first).  A renamed formal the specializer fixed is no formal any more, so where there is one
   the order is unknown and the names are paired in the order of their numbers, as one hygiene run
   gives them. *)
let pair_renamed ~(ps : string list) ~(names : string list) ~(consts : (string * int) list)
    ~(cloned : string list) : (string * string) list =
  let known n = List.mem n names || List.mem_assoc n consts in
  let fixed_renamed = List.filter (fun (n, _) -> not (List.mem n ps)) consts in
  if fixed_renamed = [] then begin
    let rec merge src low =
      match (src, low) with
      | [], _ | _, [] -> []
      | p :: src', q :: low' when q = p -> merge src' low'
      | p :: src', _ when known p || List.mem p cloned -> merge src' low
      | p :: src', q :: low' when not (List.mem q ps) -> (p, q) :: merge src' low'
      | _ :: src', _ -> merge src' low
    in
    merge ps names
  end
  else begin
    let rec pair a b = match (a, b) with x :: xs, y :: ys -> (x, y) :: pair xs ys | _ -> [] in
    let open_src = List.filter (fun p -> not (known p)) ps in
    let all = List.filter (fun n -> not (List.mem n ps)) (names @ List.map fst consts) in
    let num n = try int_of_string (String.sub n 8 (String.length n - 8)) with _ -> max_int in
    pair open_src (List.stable_sort (fun a b -> compare (num a) (num b)) all)
  end

(* `placed-requires` ([placed]): a spec's placement variable (`Requires.placement_binders`: `∀ base
   < dim` in its header) that is no formal of the source gadget is the base its calls embed it at,
   which the lowered gadget has as its data base; the conjuncts that read it are carried with the
   data base's name.  Without it they keep the spec's name, which names nothing in the `.qec`. *)
(* `specialize-requires` ([globals]): the program parameters `--specialize` fixed, read as their
   values in every carried conjunct but where a gadget formal of the same name shadows them. *)
let attach ?(fixed = fun (_ : string) -> ([] : (string * int) list)) ?(placed = false)
    ?(globals : (string * int) list = []) ~(source : string) (f : Qec_ast.qec_file) : Qec_ast.qec_file * int =
  let on_drop name c =
    Printf.eprintf "requires: gadget %s: conjunct not carried (outside the .qec precondition language): %s\n"
      name
      (if String.length c > 100 then String.sub c 0 100 ^ "..." else c)
  in
  let specs = Requires.of_qppm_text ~on_drop source and formals = source_formals source in
  let placements = if placed then Requires.placement_binders source else [] in
  (* the placement variables of a spec, as the gadget's data base (when it has one) *)
  let placed_env (source_name : string) (ps : string list) (names : string list) : (string * Gexpr.idx) list =
    if not (List.mem Qec_shift.data_base_formal names) then []
    else
      List.filter_map
        (fun v -> if List.mem v ps then None else Some (v, Gexpr.Var Qec_shift.data_base_formal))
        (Option.value ~default:[] (List.assoc_opt source_name placements))
  in
  let global_env (ps : string list) : (string * Gexpr.idx) list =
    List.filter_map (fun (n, v) -> if List.mem n ps then None else Some (n, Gexpr.Lit v)) globals
  in
  let carried = ref 0 in
  let gadgets =
    List.map
      (fun (g : Qec_ast.gadget) ->
        let source_name = Code_layout.origin_of g.Qec_ast.gname in
        match (List.assoc_opt source_name specs, List.assoc_opt source_name formals) with
        | Some r, Some ps ->
            (* a copy made for values of some formals (`Shape_copies`): `f = v`, and the clauses with v for f *)
            let r =
              match List.assoc_opt g.Qec_ast.gname !Code_layout.clone_values with
              | Some vs ->
                  let vs = List.filter (fun (f, _) -> List.mem f ps) vs in
                  (* a clause the values make overflow (2^n at n = 2048) is dropped, as `subst_each` below drops one *)
                  List.concat_map
                    (fun c ->
                      try Requires.subst (List.map (fun (f, v) -> (f, Gexpr.Lit v)) vs) [ c ]
                      with Gexpr.Refused _ -> [])
                    r
                  @ List.map
                      (fun (f, v) ->
                        {
                          Requires.qvars = [];
                          premise = [];
                          disj = [ { Requires.rel = Requires.Eq; lhs = Gexpr.Var f; rhs = Gexpr.Lit v } ];
                        })
                      vs
              | None -> r
            in
            let names = Qec_call_arguments.scalar_names g.Qec_ast.gformals in
            let is_frame n = String.length n > 3 && String.sub n 0 3 = "rv_" in
            let positional =
              List.length names >= List.length ps
              && not (List.exists is_frame (List.filteri (fun i _ -> i < List.length ps) names))
            in
            if positional then begin
              let env =
                List.filter_map
                  (fun (s, t) -> if s = t then None else Some (s, Gexpr.Var t))
                  (List.combine ps (List.filteri (fun i _ -> i < List.length ps) names))
                @ placed_env source_name ps names @ global_env ps
              in
              incr carried;
              (* the source precondition first, then any conjunct the lowering already carried
             (Qec_families.carry_obligations: unproved layout obligations) *)
              {
                g with
                Qec_ast.grequires =
                  Requires.subst env r
                  @ List.filter (fun c -> not (List.mem c (Requires.subst env r))) g.Qec_ast.grequires;
              }
            end
            else begin
              (* The lowered formals are not the source's in order: a formal the specializer fixed to a
             constant, or one the lowering turned into a record base (`cb`), is gone, and the frame
             formals (`rv_database`, ...) may stand among them.  Pair by NAME: a source formal that is
             still a formal of the gadget keeps its name; the source formals that are not
             (a shadowing formal, renamed `qecParamN`) take the lowered names that are no source
             name, in the formals' order (`pair_renamed`); a fixed formal is its constant; any other is gone, and a conjunct that
             mentions a gone formal is dropped (a weaker precondition is sound). *)
              let consts = fixed source_name in
              let placed_here = placed_env source_name ps names in
              let names = List.filter (fun n -> not (is_frame n)) names in
              let known n = List.mem n names || List.mem_assoc n consts in
              let cloned =
                List.map fst
                  (Option.value ~default:[] (List.assoc_opt g.Qec_ast.gname !Code_layout.clone_values))
              in
              let renamed = pair_renamed ~ps ~names ~consts ~cloned in
              let gone = List.filter (fun p -> (not (List.mem_assoc p renamed)) && not (known p)) ps in
              let env =
                List.filter_map
                  (fun p ->
                    match List.assoc_opt p consts with Some v -> Some (p, Gexpr.Lit v) | None -> None)
                  ps
                @ List.map
                    (fun (p, q) ->
                      match List.assoc_opt q consts with
                      | Some v -> (p, Gexpr.Lit v)
                      | None -> (p, Gexpr.Var q))
                    renamed
                @ placed_here @ global_env ps
              in
              let subst_each env (r : Requires.t) =
                List.concat_map (fun c -> try Requires.subst env [ c ] with Gexpr.Refused _ -> []) r
              in
              let mentions_gone (c : Requires.clause) =
                let vars =
                  List.concat_map (fun (_, b) -> Code_layout.free_vars [] b) c.Requires.qvars
                  @ List.concat_map
                      (fun (a : Requires.atom) ->
                        Code_layout.free_vars (Code_layout.free_vars [] a.Requires.lhs) a.Requires.rhs)
                      (c.Requires.premise @ c.Requires.disj)
                in
                List.exists (fun v -> List.mem v gone) vars
              in
              let r' = List.filter (fun c -> not (mentions_gone c)) (subst_each env r) in
              incr carried;
              {
                g with
                Qec_ast.grequires = r' @ List.filter (fun c -> not (List.mem c r')) g.Qec_ast.grequires;
              }
            end
        | _ -> g)
      f.Qec_ast.gadgets
  in
  (* The facts of A gadget's formals at its call sites (`Site_facts`) are carried too, as conjuncts of its
     `requires`: a gadget whose wires over its formals are placed in a family by them states them, and
     the checker that reads the `.qec` (the family check, `check_qec_requires`) has them. *)
  let gadgets =
    List.map
      (fun (g : Qec_ast.gadget) ->
        let facts = !Code_layout.site_facts g.Qec_ast.gname in
        let clauses =
          List.filter_map
            (fun (a, b) ->
              let c =
                {
                  Requires.qvars = [];
                  premise = [];
                  disj = [ { Requires.rel = Requires.Le; lhs = a; rhs = b } ];
                }
              in
              (* kept in its printed-and-reparsed form, as `Code_layout.carry` does *)
              match Requires.parse (Requires.clause_text c) with
              | [ c' ] -> Some c'
              | _ -> None)
            facts
        in
        let fresh = List.filter (fun c -> not (List.mem c g.Qec_ast.grequires)) clauses in
        if fresh = [] then g else { g with Qec_ast.grequires = g.Qec_ast.grequires @ fresh })
      gadgets
  in
  ({ f with Qec_ast.gadgets }, !carried)

(* `compact-layout`: a carried conjunct false at a call.  The source `requires` state the registers'
   declared layout (`resBase + 15 <= helpBase`); `compact-layout` places each register on the wires it
   touches at the point, so such a conjunct can be false at the call values, and a false precondition
   would let the staged compiler's provers conclude anything.  Each conjunct with no quantifier is
   evaluated at every call of its gadget whose arguments the point closes (the point's scalars and
   tables, written `T[i]=v`); one that is false at one of them is dropped, which only weakens the
   precondition.  A conjunct with a quantifier, or one a call leaves open, is kept: the checker
   `check_qec_requires` decides it at the point. *)
let drop_false_at_calls ~(point : (string * int) list) (f : Qec_ast.qec_file) :
    Qec_ast.qec_file * (string * string) list =
  let calls = ref [] in
  let rec walk (p : Qec_ast.prog) =
    match p with
    | Qec_ast.Skip | Qec_ast.Stmt _ -> ()
    | Qec_ast.Seq (a, b) ->
        walk a;
        walk b
    | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> walk b
    | Qec_ast.Call (nm, args) -> calls := (nm, args) :: !calls
  in
  walk f.Qec_ast.body;
  List.iter (fun (g : Qec_ast.gadget) -> walk g.Qec_ast.gbody) f.Qec_ast.gadgets;
  let at_point v = match List.assoc_opt v point with Some n -> Z.of_int n | None -> raise Not_found in
  let value env e =
    Gexpr.idx_eval_z (fun v -> match List.assoc_opt v env with Some z -> z | None -> at_point v) e
  in
  let holds (a : Requires.atom) env =
    let x = value env a.Requires.lhs and y = value env a.Requires.rhs in
    match a.Requires.rel with
    | Requires.Lt -> Z.lt x y
    | Requires.Le -> Z.leq x y
    | Requires.Ne -> not (Z.equal x y)
    | Requires.Eq -> Z.equal x y
  in
  (* false at this call: every premise atom holds and no disjunct does; [None] when undecided *)
  let false_at env (c : Requires.clause) =
    if c.Requires.qvars <> [] then None
    else
      try
        Some
          (List.for_all (fun a -> holds a env) c.Requires.premise
          && not (List.exists (fun a -> holds a env) c.Requires.disj))
      with Not_found | Gexpr.Refused _ | Failure _ | Invalid_argument _ | Division_by_zero -> None
  in
  let dropped = ref [] in
  let gadgets =
    List.map
      (fun (g : Qec_ast.gadget) ->
        if g.Qec_ast.grequires = [] then g
        else begin
          let envs =
            List.filter_map
              (fun (nm, args) ->
                if nm <> g.Qec_ast.gname then None
                else
                  match Qec_call_arguments.project g.Qec_ast.gformals args with
                  | Error _ -> None
                  | Ok pairs ->
                      Some
                        (List.filter_map
                           (fun (n, e) ->
                             try Some (n, value [] e)
                             with
                             | Not_found | Gexpr.Refused _ | Failure _ | Invalid_argument _ | Division_by_zero
                             ->
                               None)
                           pairs))
              !calls
          in
          let keep c = not (List.exists (fun env -> false_at env c = Some true) envs) in
          let kept = List.filter keep g.Qec_ast.grequires in
          List.iter
            (fun c -> if not (keep c) then dropped := (g.Qec_ast.gname, Requires.clause_text c) :: !dropped)
            g.Qec_ast.grequires;
          { g with Qec_ast.grequires = kept }
        end)
      f.Qec_ast.gadgets
  in
  ({ f with Qec_ast.gadgets }, List.rev !dropped)
