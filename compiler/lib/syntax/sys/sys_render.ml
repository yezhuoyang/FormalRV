(* The .sysprog tree, a whole listing as text. *)

open Gexpr
open Sys_ast
open Sys_lines
open Sys_census

(* Rendering owns the normalization cache. Scope exit, including a refused
   arithmetic expression, restores the caller's previous cache setting. *)
let with_render_cache run =
  let previous = !render_normalizer in
  let previous_printer = !render_printer in
  (* An installed normaliser (the canonical pass, `Canon_emit.enable`) is kept: it memoises
     on its own, and replacing it here would silently print the default spelling for every
     .sysprog while the flag claims otherwise.  Only the absent case gets the cached `norm`. *)
  render_normalizer := Some (match previous with Some f -> f | None -> shared_normalizer ());
  render_printer := Some (shared_printer ());
  Fun.protect
    ~finally:(fun () ->
      render_normalizer := previous;
      render_printer := previous_printer)
    (fun () -> with_fold_cache (fun () -> with_physical_fold_cache (fun () -> run ())))

(* The listing declares every name it uses: a reader gives an unbound name the value 0, and prices what it bounds
   wrongly.  Refused here, since neither can be a parameter that the source left out:
   - a name that a loop binds somewhere and that is read outside it has escaped its loop;
   - any other name that the `params` line does not have.
   A name that starts with `rv_` is the compiler's own: `rv_datawidth` stands for the data width of a library, which
   its source does not state.  It is reported, and not declared: a witness for it would turn "unstated" into a claim. *)
let check_names (f : sys_file) (names : Sys_names.t) : unit =
  let undeclared = List.filter (fun v -> not (List.mem v f.params)) (List.rev names.free) in
  let escaped, extra = List.partition (Hashtbl.mem names.binders) undeclared in
  let own, extra = List.partition (String.starts_with ~prefix:Qec_shift.reserved_prefix) extra in
  if extra <> [] then invalid_arg ("undeclared system parameters: " ^ String.concat ", " extra);
  if escaped <> [] then invalid_arg ("escaped system loop binders: " ^ String.concat ", " escaped);
  if own <> [] then
    Printf.eprintf "System artifact contains unresolved compiler quantities: %s\n" (String.concat ", " own)

(* the tables that the indices read, with their entries, and the certificates about them *)
let table_lines (names : Sys_names.t) : string list =
  let read = Hashtbl.fold (fun k () acc -> k :: acc) names.tables [] |> List.sort compare in
  let listed, missing = List.partition (Hashtbl.mem listing_tables) read in
  if missing <> [] then
    Printf.eprintf "System artifact contains unbindable table reads: %s\n" (String.concat ", " missing);
  let table name =
    let entries = Array.to_list (Hashtbl.find listing_tables name) in
    Printf.sprintf "table %s = [%s]" name (String.concat ", " (List.map string_of_int entries))
  in
  let about_listed line =
    match String.split_on_char ' ' line with
    | _ :: _ :: field :: _ when String.length field > 4 ->
        List.mem (String.sub field 4 (String.length field - 4)) listed
    | _ -> false
  in
  List.map table listed @ List.filter about_listed !certificates

let gadget_lines ?relative (f : sys_file) (g : gadget) : string list =
  let header =
    Printf.sprintf "gadget %s%s(%s) spans %s ns:" g.gname
      (totals_pretty (gadget_totals_for_export g))
      (String.concat ", " g.gformals)
      (pp (fold_pr g.gspan))
  in
  header :: prog_lines ?relative 1 (gadget_body_for_export ~gadgets:f.gadgets g)

let entrypoint_lines = function
  | Some false ->
      [
        "# [rv] LIBRARY: source has no program entry point; skip is intentional.";
        "# [rv] The program budget covers this empty body, not execution of the gadgets.";
      ]
  | Some true -> [ "# [rv] PROGRAM: lowered from the source program entry point." ]
  | None -> []

(* With a layout, each spec stands before what it describes, as its own block; without one, the machine and the specs
   stand together after the counts. *)
let render_with_current_cache ?entrypoint ?(relative_gadgets = []) ?layout (f : sys_file) : string =
  let b = Buffer.create 65536 in
  let add s =
    Buffer.add_string b s;
    Buffer.add_char b '\n'
  in
  let block lines =
    add "";
    List.iter add lines
  in
  let of_layout part = match layout with Some l -> part l | None -> [] in
  List.iter add (of_layout (fun l -> l.machine_input));
  List.iter add f.mhdr;
  add (counts_pretty (count_file f));
  if layout = None then List.iter add (f.mblock @ f.sblock);
  let names = Compile_profile.stage "SysProg free names" (fun () -> Sys_names.of_file f) in
  check_names f names;
  if f.params <> [] then add ("params  " ^ String.concat ", " f.params);
  List.iter add (table_lines names);
  if f.witness <> [] then
    add ("witness " ^ String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) f.witness));
  List.iter (fun spec -> block [ spec ]) (of_layout (fun l -> l.before));
  List.iter
    (fun (g : gadget) ->
      (* each definition has its own caches: similar clocks of earlier gadgets would only make their chains long *)
      with_render_cache (fun () ->
          Compile_profile.stage ("SysProg render " ^ g.gname) (fun () ->
              let spec = of_layout (fun l -> Option.to_list (List.assoc_opt g.gname l.gadget_spec)) in
              List.iter (fun spec -> block [ spec ]) spec;
              block (gadget_lines ?relative:(List.assoc_opt g.gname relative_gadgets) f g);
              if Sys.getenv_opt "FORMALRV_PROFILE" = Some "1" then
                Printf.eprintf "SysProg bytes through %s: %d\n%!" g.gname (Buffer.length b))))
    f.gadgets;
  List.iter (fun spec -> block [ spec ]) (of_layout (fun l -> l.program_spec));
  block (entrypoint_lines entrypoint);
  with_render_cache (fun () ->
      Compile_profile.stage "SysProg render program" (fun () ->
          add (Printf.sprintf "program%s:" (totals_pretty f.ftotals));
          List.iter add (prog_lines 1 f.body)));
  Artifact_io.without_comments (Buffer.contents b)

let render ?entrypoint ?(relative_gadgets = []) ?layout f =
  with_render_cache (fun () -> render_with_current_cache ?entrypoint ~relative_gadgets ?layout f)
