(* P7: the extents each unit's header prints, and the units as gadgets of the listing. *)

open Gexpr
open Sysc_ir
open Compile_job

let with_contacts name (anc : idx) =
  match contacts_of name with 0 -> anc | k -> Add (anc, Add (Var "kbase", Lit k))

let totals ({ data_width; adm; code; families; f; _ } as job : t) (records : Frame_facts.records)
    ~(widths : (string * Sysc_alloc.widths) list)
    ({ Schedule_stage.helper_port; helper_reads; _ } : Schedule_stage.t) : unit_ -> Sys_ast.totals =
  let extents = records.Frame_facts.extents and qec_syn, qec_rec = Frame_facts.program_extents records in
  let n = code.Code.n and widths name = List.assoc name widths in
  let qec_gadget name = List.find (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) f.Qec_ast.gadgets in
  let data_width_of (g : Qec_ast.gadget) =
    match families with
    | None ->
        List.fold_left
          (fun acc -> function
            | Qec_ast.FFam (_, count, fam) when fam = adm.Sysc_admit.data_family -> fold (Mul (count, Lit n))
            | _ -> acc)
          (Var "rv_datawidth") g.Qec_ast.gformals
    | Some fs -> (
        (* every data family the gadget keeps (all of them: Qec_families), each at its code's size *)
        match
          List.filter_map
            (function
              | Qec_ast.FFam (_, count, fam) when fam <> "LogicalAncilla" ->
                  Some (count, (Qec_families.code fs fam).Code.n)
              | _ -> None)
            g.Qec_ast.gformals
        with
        | [] -> Var "rv_datawidth"
        | parts -> List.fold_left (fun sum (count, k) -> fold (Add (sum, Mul (count, Lit k)))) (Lit 0) parts)
  in
  fun (u : unit_) : Sys_ast.totals ->
    match Expand_env.round_helper_kind u.uname with
    | Some (false, _) ->
        let per = helper_per job u.uname and n = helper_n job u.uname in
        {
          Sys_ast.t_data = Add (Var "dbase", Lit n);
          t_anc = with_contacts u.uname (Add (Var "abase", Lit per));
          t_c = Lit 0;
          t_syn = Add (Var "cbase", Lit per);
        }
    | Some (true, _) ->
        let per = helper_per job u.uname and n = helper_n job u.uname in
        {
          Sys_ast.t_data = Lit 0;
          t_anc = with_contacts u.uname (Add (Add (Var "dbase", Lit n), Add (Var "abase", Lit per)));
          t_c = Lit 0;
          t_syn = Add (Var "cbase", Lit per);
        }
    | None ->
        if Expand_env.is_walk u.uname then begin
          let w = widths u.uname in
          (* its items address the program's data register through the wires *)
          {
            Sys_ast.t_data = data_width;
            t_anc = fold (Add (Var Sysc_alloc.frame_anc, w.Sysc_alloc.w_anc));
            t_c = fold (Add (Var Sysc_alloc.frame_ic, w.Sysc_alloc.w_ic));
            t_syn = fold (Add (Var Sysc_alloc.frame_is, w.Sysc_alloc.w_is));
          }
        end
        else if Expand_windows.is_window_unit u.uname then begin
          (* a surgery window's round unit (Expand_windows.window_unit): its check qubits in its frame, its
         window-band qubits below `wtop`, a data block of the program's register or an encoded
         ancilla block at `dbase`, outcomes at `cbase`; the absolute ancilla ends are summed (a bound) *)
          let w = widths u.uname in
          let wu = Hashtbl.find Expand_windows.window_units u.uname in
          let port =
            if wu.Expand_windows.wu_port then Add (Var "dbase", Lit wu.Expand_windows.wu_n) else Lit 0
          in
          (* an extractor's round unit also names records through its formals (Expand_windows.extractor_unit_records) *)
          let named =
            List.fold_left
              (fun acc (f, k) -> Add (acc, Add (Var f, Lit k)))
              (Lit 0)
              (Option.value ~default:[] (Hashtbl.find_opt Expand_windows.extractor_unit_records u.uname))
          in
          {
            Sys_ast.t_data = data_width;
            t_anc = fold (Add (Add (Var Sysc_alloc.frame_anc, w.Sysc_alloc.w_anc), Add (Var "wtop", port)));
            t_c = fold (Add (Add (Var Sysc_alloc.frame_ic, w.Sysc_alloc.w_ic), named));
            t_syn =
              fold
                (Add
                   ( (match wu.Expand_windows.wu_bands with
                     | [] -> Add (Var "cbase", Lit wu.Expand_windows.wu_rows)
                     (* a lattice unit's bands, summed (a bound) *)
                     | bands -> List.fold_left (fun acc (f, k) -> Add (acc, Add (Var f, Lit k))) (Lit 0) bands),
                     Add (Var Sysc_alloc.frame_is, w.Sysc_alloc.w_is) ));
          }
        end
        else if Expand_env.is_derived_helper u.uname then begin
          (* absolute operands: the block at dbase, the check qubit cq, the read bands *)
          let port = Option.value ~default:false (Hashtbl.find_opt helper_port u.uname) in
          let block = Add (Var "dbase", Lit (helper_n job u.uname)) in
          let cq = if List.mem "cq" u.uformals then Add (Var "cq", Lit 1) else Lit 0 in
          (* a fan helper's workspace [cw, cw + M) *)
          let cw =
            match Hashtbl.find_opt Expand_ladders.fan_widths u.uname with
            | Some w -> Add (Var "cw", Lit w)
            | None -> Lit 0
          in
          let reads = Option.value ~default:[] (Hashtbl.find_opt helper_reads u.uname) in
          let ends k =
            List.fold_left
              (fun acc -> function BA (k', b, len) when k' = k -> fold (Add (acc, Add (b, len))) | _ -> acc)
              (Lit 0) reads
          in
          {
            Sys_ast.t_data = (if port then Lit 0 else block);
            t_anc = fold (Add (Add ((if port then block else Lit 0), cq), cw));
            t_c = ends Rec;
            t_syn = ends Syn;
          }
        end
        else
          let w = widths u.uname in
          if u.uprogram then
            {
              Sys_ast.t_data = data_width;
              t_anc = w.Sysc_alloc.w_anc;
              t_c = fold (Add (qec_rec, w.Sysc_alloc.w_ic));
              t_syn = fold (Add (qec_syn, w.Sysc_alloc.w_is));
            }
          else
            let g = qec_gadget u.uname in
            let esyn, erec = List.assoc u.uname extents in
            let frame f = if List.mem f u.uformals then Var f else Lit 0 in
            {
              Sys_ast.t_data = data_width_of g;
              t_anc = fold (Add (Var Sysc_alloc.frame_anc, w.Sysc_alloc.w_anc));
              t_c =
                fold
                  (Add
                     ( Add (frame Expand_env.qec_rec_frame, erec),
                       Add (Var Sysc_alloc.frame_ic, w.Sysc_alloc.w_ic) ));
              t_syn =
                fold
                  (Add
                     ( Add (frame Expand_env.qec_syn_frame, esyn),
                       Add (Var Sysc_alloc.frame_is, w.Sysc_alloc.w_is) ));
            }

let gadgets totals (scheduled : (unit_ * (Sys_ast.prog * idx)) list) : Sys_ast.gadget list =
  List.filter_map
    (fun (u, (body, span)) ->
      if u.uprogram then None
      else if Hashtbl.mem Sysc_alloc.recursions u.uname then
        (* the span is the caller's argument (Loop_windows.call_args) *)
        Some
          {
            Sys_ast.gname = u.uname;
            gformals = u.uformals @ [ Loop_windows.span_formal ];
            gspan = Var Loop_windows.span_formal;
            gbody = body;
            gtotals = totals u;
          }
      else
        Some
          { Sys_ast.gname = u.uname; gformals = u.uformals; gspan = span; gbody = body; gtotals = totals u })
    scheduled
