(* Full authored call-graph interpretation at an explicitly selected macro
   boundary. Structural traversal and arithmetic are shared with Layer_walk;
   this module does not assign a cost to an operation on its own. *)
open Formalrv_compile
open Walk_costs
open Contract_nodes
open Layer_walk

let run ?trip_limit ?unknown_tables ?capture_plan ?(parallel_loops = [])
    ?(macro_node = fun ~controls:_ _ _ -> None) ?(leaf = fun ~controls:_ _ -> []) ~point ~arrays ~profile
    ~macro ~node (file : Prog.prog_file) =
  let source = Hashtbl.create (List.length file.fgadgets) in
  List.iter
    (fun (g : Prog.gadget_decl) ->
      if Hashtbl.mem source g.dname then refuse ("duplicate Program gadget: " ^ g.dname);
      Hashtbl.add source g.dname g)
    file.fgadgets;
  let decls = Hashtbl.create (List.length file.fgadgets) in
  let rec walk controls p =
    match node p with
    | Some cs -> charges cs
    | None -> (
        match p with
        | Prog.CSkip -> Zero
        | CSeq (a, b) -> Sequence (walk controls a, walk controls b)
        | CForRange (v, a, b, p) | CForRangeH (v, a, b, p) ->
            Loop (v, norm a, norm b, par_name v, walk controls p)
        | CForRangeDown (v, b, p) ->
            let body = walk controls p in
            if capture_plan = Some true then Loop_down (v, norm b, par_name v, body)
            else Loop (v, Gexpr.Lit 0, norm b, par_name v, body)
        | CIte (c, a, b) -> Choice (c, walk controls a, walk controls b)
        | CCtrl (_, p) -> walk (controls + 1) p
        | CCif (_, p) | CCifPar (_, _, _, _, p) ->
            let body = walk controls p in
            if capture_plan = Some true then Envelope (Zero, body) else body
        | CEmbed (_, p) -> walk controls p
        | CCall (raw, args, _) -> (
            let name = Prog.callee_of raw in
            if not (Hashtbl.mem source name) then refuse ("unresolved Program gadget: " ^ name);
            match macro_node ~controls name args with
            | Some p -> p
            | None -> (
                match macro ~controls name args with
                | Some cs -> charges cs
                | None ->
                    let key = Printf.sprintf "%s@controls%d" name controls in
                    if not (Hashtbl.mem decls key) then begin
                      let g =
                        match Hashtbl.find_opt source name with
                        | Some g -> g
                        | None -> refuse ("unresolved Program gadget: " ^ name)
                      in
                      (* Install a placeholder before descending through recursive calls. *)
                      add_decl decls key g.dparams Zero;
                      let body = walk controls g.dbody in
                      Hashtbl.replace decls key { formals = g.dparams; body; needed = Names.empty }
                    end;
                    Invoke (key, args)))
        | CX_ _ | CCXg _ | CCCX _ | CH _ | CRz _ | CMeasure _ -> charges (leaf ~controls p))
  in
  let root =
    match file.fprograms with
    | [ p ] -> walk 0 p.pbody
    | _ -> refuse "Program contract replay requires exactly one top-level program"
  in
  let overrides =
    List.concat_map
      (fun (name, binder) ->
        let found =
          Hashtbl.fold
            (fun key _ acc ->
              if String.starts_with ~prefix:(name ^ "@controls") key then (key, binder) :: acc else acc)
            decls []
        in
        if found = [] then refuse ("parallel Program gadget not reached: " ^ name);
        found)
      parallel_loops
  in
  mark_parallel_loops decls overrides;
  let result = Layer_walk.run ?trip_limit ?unknown_tables ?capture_plan ~point ~arrays ~profile decls root in
  {
    result with
    diagnostics =
      "Program rows charge only the declared macro contracts; all remaining source primitives are free. \
       Inverse macro prices are assumed equal. The profile receives the quantum-control count and must \
       declare its treatment." :: result.diagnostics;
  }
