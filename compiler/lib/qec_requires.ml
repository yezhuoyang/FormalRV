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

let attach ~(source : string) (f : Qec_ast.qec_file) : Qec_ast.qec_file * int =
  let specs = Requires.of_qppm_text source and formals = source_formals source in
  let carried = ref 0 in
  let gadgets = List.map (fun (g : Qec_ast.gadget) ->
    match List.assoc_opt g.Qec_ast.gname specs, List.assoc_opt g.Qec_ast.gname formals with
    | Some r, Some ps ->
        let names = Qec_call_arguments.scalar_names g.Qec_ast.gformals in
        if List.length names < List.length ps then g
        else begin
          let env = List.filter_map (fun (s, t) -> if s = t then None else Some (s, Gexpr.Var t))
              (List.combine ps (List.filteri (fun i _ -> i < List.length ps) names)) in
          incr carried;
          (* the source precondition first, then any conjunct the lowering already carried
             (Qec_families.carry_obligations: unproved layout obligations) *)
          { g with Qec_ast.grequires = Requires.subst env r
                     @ List.filter (fun c -> not (List.mem c (Requires.subst env r))) g.Qec_ast.grequires }
        end
    | _ -> g) f.Qec_ast.gadgets in
  ({ f with Qec_ast.gadgets = gadgets }, !carried)
