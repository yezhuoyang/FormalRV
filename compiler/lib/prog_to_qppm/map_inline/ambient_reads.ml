(* What a gadget reads besides its formals, and the callers whose binders would capture it. *)

open Prog

(* Circ.instantiate evaluates a callee's unpassed scalar reads in the caller's
   loop environment. Alpha-renaming a caller binder, or substituting an inlined
   body beneath caller formals, must not silently change those reads. Check the
   entire file: even a retained affine call can be affected by alpha-renaming.
   This is conservative admission, not a new source-scope semantics. *)
let check (file : prog_file) =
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
          | None -> Entry_plan.refuse ("unknown callee in scalar-scope check: " ^ name)
        in
        Names.union own (reachable (Names.add name seen) (calls @ rest))
  in
  let implicit = List.map (fun (name, _) -> (name, reachable Names.empty [ name ])) rows in
  let rec check caller locals = function
    | CCall (name, _, _) -> (
        let reads =
          match List.assoc_opt name implicit with
          | Some x -> x
          | None -> Entry_plan.refuse ("unknown callee in scalar-scope check: " ^ name)
        in
        match Names.choose_opt (Names.inter locals reads) with
        | None -> ()
        | Some scalar ->
            Entry_plan.refuse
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
