(* Carry each `.qppm` gadget spec's `requires` into the lowered `.qec` gadget of the same name
   (owner decision 2026-09-30).  The lowering keeps a gadget's source formals first and in
   order (renaming one that shadows a program parameter, `addBase` -> `qecParam30`, and
   appending its frame formals), so the precondition is renamed by position.  A derived
   gadget (the spacelike trips) inherits its source's precondition in `Spacelike_pass`. *)

(* `gadget NAME(p1, p2, …):` lines of a `.qppm` text: each gadget's source formals. *)
let source_formals (text : string) : (string * string list) list =
  List.filter_map (fun l ->
    let t = String.trim l in
    let n = String.length t in
    if String.length l > 0 && l.[0] <> ' ' && l.[0] <> '\t' && n > 7 && String.sub t 0 7 = "gadget "
       && t.[n - 1] = ':' then
      match String.index_opt t '(', String.rindex_opt t ')' with
      | Some i, Some j when i < j ->
          let name = String.trim (String.sub t 7 (i - 7)) in
          let ps = String.sub t (i + 1) (j - i - 1) |> String.split_on_char ','
                   |> List.map String.trim |> List.filter (( <> ) "") in
          Some (name, ps)
      | _ -> None
    else None) (String.split_on_char '\n' text)

(* `placed-requires` ([placed]): a spec's placement variable (`Requires.placement_binders`: `∀ base
   < dim` in its header) that is no formal of the source gadget is the base its calls embed it at,
   which the lowered gadget has as its data base; the conjuncts that read it are carried with the
   data base's name.  Without it they keep the spec's name, which names nothing in the `.qec`. *)
(* `specialize-requires` ([globals]): the program parameters `--specialize` fixed, read as their
   values in every carried conjunct but where a gadget formal of the same name shadows them. *)
let attach ?(fixed = fun (_ : string) -> ([] : (string * int) list)) ?(placed = false)
    ?(globals : (string * int) list = []) ~(source : string)
    (f : Qec_ast.qec_file) : Qec_ast.qec_file * int =
  let on_drop name c =
    Printf.eprintf "requires: gadget %s: conjunct not carried (outside the .qec precondition language): %s\n"
      name (if String.length c > 100 then String.sub c 0 100 ^ "..." else c) in
  let specs = Requires.of_qppm_text ~on_drop source and formals = source_formals source in
  let placements = if placed then Requires.placement_binders source else [] in
  (* the placement variables of a spec, as the gadget's data base (when it has one) *)
  let placed_env (source_name : string) (ps : string list) (names : string list) : (string * Gexpr.idx) list =
    if not (List.mem Qec_ast.data_base_formal names) then [] else
    List.filter_map (fun v -> if List.mem v ps then None else Some (v, Gexpr.Var Qec_ast.data_base_formal))
      (Option.value ~default:[] (List.assoc_opt source_name placements)) in
  let global_env (ps : string list) : (string * Gexpr.idx) list =
    List.filter_map (fun (n, v) -> if List.mem n ps then None else Some (n, Gexpr.Lit v)) globals in
  let carried = ref 0 in
  let gadgets = List.map (fun (g : Qec_ast.gadget) ->
    let source_name = Code_layout.origin_of g.Qec_ast.gname in
    match List.assoc_opt source_name specs, List.assoc_opt source_name formals with
    | Some r, Some ps ->
        (* a copy made for values of some formals (`Shape_copies`): `f = v`, and the clauses with v for f *)
        let r = match List.assoc_opt g.Qec_ast.gname !Code_layout.clone_values with
          | Some vs ->
              let vs = List.filter (fun (f, _) -> List.mem f ps) vs in
              (* a clause the values make overflow (2^n at n = 2048) is dropped, as `subst_each` below drops one *)
              List.concat_map (fun c -> try Requires.subst (List.map (fun (f, v) -> (f, Gexpr.Lit v)) vs) [ c ]
                                         with Gexpr.Refused _ -> []) r
              @ List.map (fun (f, v) -> { Requires.qvars = []; premise = [];
                                         disj = [ { Requires.rel = Requires.Eq; lhs = Gexpr.Var f; rhs = Gexpr.Lit v } ] }) vs
          | None -> r in
        let names = Qec_call_arguments.scalar_names g.Qec_ast.gformals in
        let is_frame n = String.length n > 3 && String.sub n 0 3 = "rv_" in
        let positional = List.length names >= List.length ps
          && not (List.exists is_frame (List.filteri (fun i _ -> i < List.length ps) names)) in
        if positional then begin
          let env = List.filter_map (fun (s, t) -> if s = t then None else Some (s, Gexpr.Var t))
              (List.combine ps (List.filteri (fun i _ -> i < List.length ps) names))
                    @ placed_env source_name ps names @ global_env ps in
          incr carried;
          (* the source precondition first, then any conjunct the lowering already carried
             (Qec_families.carry_obligations: unproved layout obligations) *)
          { g with Qec_ast.grequires = Requires.subst env r
                     @ List.filter (fun c -> not (List.mem c (Requires.subst env r))) g.Qec_ast.grequires }
        end else begin
          (* THE LOWERED FORMALS ARE NOT THE SOURCE'S IN ORDER: a formal the specializer fixed to a
             constant, or one the lowering turned into a record base (`cb`), is gone, and the frame
             formals (`rv_database`, ...) may stand among them.  Pair by NAME: a source formal that is
             still a formal of the gadget keeps its name; the source formals that are not
             (a shadowing formal, renamed `qecParamN`) take the lowered names that are no source
             name, in order; a fixed formal is its constant; any other is gone, and a conjunct that
             mentions a gone formal is dropped (a weaker precondition is sound). *)
          let consts = fixed source_name in
          let placed_here = placed_env source_name ps names in
          let names = List.filter (fun n -> not (is_frame n)) names in
          let known n = List.mem n names || List.mem_assoc n consts in
          let open_src = List.filter (fun p -> not (known p)) ps in
          (* the renamed formals (`qecParamN`): those the gadget still has and those the specializer
             fixed under their new name, in the order of their numbers *)
          let renamed_names =
            let all = List.filter (fun n -> not (List.mem n ps)) (names @ List.map fst consts) in
            let num n = try int_of_string (String.sub n 8 (String.length n - 8)) with _ -> max_int in
            List.stable_sort (fun a b -> compare (num a) (num b)) all in
          let rec pair a b = match a, b with
            | x :: xs, y :: ys -> (x, y) :: pair xs ys
            | _ -> [] in
          let renamed = pair open_src renamed_names in
          let gone = List.filter (fun p -> not (List.mem_assoc p renamed) && not (known p)) ps in
          let env = List.filter_map (fun p -> match List.assoc_opt p consts with
                      | Some v -> Some (p, Gexpr.Lit v) | None -> None) ps
                    @ List.map (fun (p, q) -> match List.assoc_opt q consts with
                        | Some v -> (p, Gexpr.Lit v) | None -> (p, Gexpr.Var q)) renamed
                    @ placed_here @ global_env ps in
          let subst_each env (r : Requires.t) = List.concat_map (fun c ->
            try Requires.subst env [ c ] with Gexpr.Refused _ -> []) r in
          let mentions_gone (c : Requires.clause) =
            let vars = List.concat_map (fun (_, b) -> Code_layout.free_vars [] b) c.Requires.qvars
              @ List.concat_map (fun (a : Requires.atom) ->
                  Code_layout.free_vars (Code_layout.free_vars [] a.Requires.lhs) a.Requires.rhs)
                  (c.Requires.premise @ c.Requires.disj) in
            List.exists (fun v -> List.mem v gone) vars in
          let r' = List.filter (fun c -> not (mentions_gone c)) (subst_each env r) in
          incr carried;
          { g with Qec_ast.grequires = r'
                     @ List.filter (fun c -> not (List.mem c r')) g.Qec_ast.grequires }
        end
    | _ -> g) f.Qec_ast.gadgets in
  (* THE FACTS OF A GADGET'S FORMALS AT ITS CALL SITES (`Site_facts`) are carried too, as conjuncts of its
     `requires`: a gadget whose wires over its formals are placed in a family by them states them, and
     the checker that reads the `.qec` (the family check, `check_qec_requires`) has them. *)
  let gadgets = List.map (fun (g : Qec_ast.gadget) ->
    let facts = !Code_layout.site_facts g.Qec_ast.gname in
    let clauses = List.filter_map (fun (a, b) ->
      let c = { Requires.qvars = []; premise = []
              ; disj = [ { Requires.rel = Requires.Le; lhs = a; rhs = b } ] } in
      (* kept in its printed-and-reparsed form, as `Code_layout.carry` does *)
      match Requires.parse (Requires.clause_text c) with
      | [ c' ] -> Some c' | _ -> None) facts in
    let fresh = List.filter (fun c -> not (List.mem c g.Qec_ast.grequires)) clauses in
    if fresh = [] then g else { g with Qec_ast.grequires = g.Qec_ast.grequires @ fresh }) gadgets in
  ({ f with Qec_ast.gadgets = gadgets }, !carried)
