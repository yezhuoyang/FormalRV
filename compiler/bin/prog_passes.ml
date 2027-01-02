(* prog_passes — the pass-structured `.prog` -> `.qppm` front end, as a tool.

     prog_passes check [UNIT…]           every rotation IR is run-maximal, and the
                                         artifact the pass chain assembles is the
                                         `.qppm` on disk (line identity)
     prog_passes write [--force] [UNIT…] writes the `.qppm` artifacts; one that
                                         differs from the disk needs --force
     prog_passes out DIR [UNIT…]         writes the compiled artifacts into DIR
     prog_passes wf [UNIT…]              P1 well-formedness diagnostics of the source
     prog_passes recsort [UNIT…]         P1's sort `rec`: each gadget's record-base formal
     prog_passes ssa [UNIT…]             the allocation contract of every body, sampled
     prog_passes dump UNIT DIR           every intermediate IR of every body, as text

   A UNIT is a name of `Corpus.programs` or a `.prog` source given by its path; no
   UNIT means the whole corpus.  `--ccz`, `--ccx` and `--accx` select the rules
   S-CCZ, S-CCX and S-ACCX for every named unit.
   Run from the repository root, from which `Corpus` names its files.
   Only `write` writes under the corpus. *)

open Formalrv_compile

let lines_of s = List.map (Prog.replace "\r" "") (Prog.split_on "\n" s)

let elaborated (nm : string) : Prog.prog_file =
  let program = Corpus.find nm in
  Progc.elaborate ~reserved_slots:program.reserved_slots (Prog.parse_file (Progc.load_prog program.source))

let stored nm = (Corpus.find nm).stages ^ ".qppm"

(* The rules that the options select, in place of those that a unit is stored with. *)
let ccz = ref false
let toffoli = ref None
let compile nm = Progc.compile_unit ~ccz:!ccz ?toffoli:!toffoli nm

let first_difference a b =
  let rec go i x y =
    match (x, y) with
    | p :: ps, q :: qs -> if p = q then go (i + 1) ps qs else Some (i, p, q)
    | p :: _, [] -> Some (i, p, "<EOF>")
    | [], q :: _ -> Some (i, "<EOF>", q)
    | [], [] -> None
  in
  go 0 a b

let check (names : string list) : bool =
  let all_ok = ref true in
  let tot_bodies = ref 0 and tot_refused = ref 0 in
  List.iter
    (fun nm ->
      match elaborated nm with
      | exception (Prog.Perr e | Ppmc.Refuse e | Ctrl_elim.Refuse e | Failure e) ->
          all_ok := false;
          Printf.printf "  %-14s SOURCE REFUSED  %s\n" nm e
      | f -> (
          let refused = ref 0 and bad = ref [] in
          List.iter
            (fun (bn, c) ->
              incr tot_bodies;
              if not (Pass_ir.run_maximal (Pass_dict.run c)) then
                bad := (bn ^ ": rotation IR is not run-maximal") :: !bad;
              match Passes.to_ppm c with _ -> () | exception Ppmc.Refuse _ -> incr refused)
            (Progc.bodies f);
          tot_refused := !tot_refused + !refused;
          let artifact =
            match compile nm with
            | exception (Prog.Perr e | Ppmc.Refuse e | Ctrl_elim.Refuse e | Failure e) ->
                Error ("pass chain refused: " ^ e)
            | txt -> (
                let dst = stored nm in
                if not (Sys.file_exists dst) then Error ("no artifact at " ^ dst)
                else
                  match first_difference (lines_of txt) (lines_of (Progc.read_file dst)) with
                  | None -> Ok (List.length (lines_of txt) - 1)
                  | Some (i, x, y) ->
                      Error (Printf.sprintf "line %d\n      passes: %s\n      stored: %s" (i + 1) x y))
          in
          let n = List.length (Progc.bodies f) in
          match (!bad, artifact) with
          | [], Ok l ->
              Printf.printf "  %-14s OK  %3d bodies (%d refused)  artifact %d lines identical\n" nm n !refused
                l
          | _ -> (
              all_ok := false;
              Printf.printf "  %-14s FAIL  %d bodies\n" nm n;
              List.iter (fun s -> Printf.printf "      %s\n" s) (List.rev !bad);
              match artifact with Ok _ -> () | Error e -> Printf.printf "      artifact: %s\n" e)))
    names;
  Printf.printf "\n  %d bodies, %d refused\n" !tot_bodies !tot_refused;
  !all_ok

let compiled (nm : string) : (string, string) result =
  match compile nm with
  | text -> Ok text
  | exception (Prog.Perr e | Ppmc.Refuse e | Ctrl_elim.Refuse e | Failure e) -> Error e

let line_count text = List.length (lines_of text) - 1

(* An artifact is written only when the compiler's own reader takes it back with
   every gadget, and only over an equal or missing file unless [force]. *)
let write ~(force : bool) (names : string list) : bool =
  let written nm text =
    let dst = stored nm in
    let gadgets = List.length (Prog.split_on "\ngadget " text) - 1 in
    match Qppm_parse.parse_file text with
    | exception Qppm_parse.Parse_error e -> Error ("its own reader refuses it: " ^ e)
    | back when List.length back.Qppm_ast.gadgets <> gadgets ->
        Error (Printf.sprintf "%d gadgets read back as %d" gadgets (List.length back.Qppm_ast.gadgets))
    | _ ->
        let before = if Sys.file_exists dst then Some (Progc.read_file dst) else None in
        if before = Some text then Ok "unchanged"
        else if before <> None && not force then Error ("differs from " ^ dst ^ "; pass --force to overwrite")
        else (
          Progc.write_file dst text;
          Ok ("-> " ^ dst))
  in
  List.fold_left
    (fun all_ok nm ->
      match Result.bind (compiled nm) (written nm) with
      | Ok what ->
          Printf.printf "  %-14s OK  %s\n" nm what;
          all_ok
      | Error e ->
          Printf.printf "  %-14s NOT WRITTEN  %s\n" nm e;
          false)
    true names

let out (dir : string) (names : string list) : bool =
  List.fold_left
    (fun all_ok nm ->
      match compiled nm with
      | Ok text ->
          let dst = Filename.concat dir (Filename.basename (stored nm)) in
          Out_channel.with_open_bin dst (fun oc -> output_string oc text);
          Printf.printf "  %-14s -> %s (%d lines)\n" nm dst (line_count text);
          all_ok
      | Error e ->
          Printf.printf "  %-14s REFUSED  %s\n" nm e;
          false)
    true names

let wf (names : string list) : bool =
  let tot_err = ref 0 and tot_warn = ref 0 and tot_obl = ref 0 in
  List.iter
    (fun nm ->
      let { Corpus.source; reserved_slots; _ } = Corpus.find nm in
      match Progc.load_prog source with
      | exception (Prog.Perr e | Failure e | Sys_error e) -> Printf.printf "  %-14s UNREADABLE  %s\n" nm e
      | src -> (
          match Prog.parse_file src with
          | exception Prog.Perr e -> Printf.printf "  %-14s PARSE ERROR  %s\n" nm e
          | f ->
              let ds =
                Prog_check.check_file ~source:src ~reserved_slots f
                @
                match Progc.elaborate ~reserved_slots f with
                | exception (Prog.Perr _ | Ppmc.Refuse _ | Ctrl_elim.Refuse _ | Failure _) -> []
                | g when g == f || g.Prog.fgadgets = f.Prog.fgadgets -> []
                | g ->
                    (* only what elaboration added: the twins' diagnostics *)
                    List.filter
                      (fun (d : Prog_check.diag) -> Ctrl_elim.is_ctl d.unit_)
                      (Prog_check.check_elaborated ~source:src g)
              in
              let e = Prog_check.errors ds in
              let w = List.filter (fun d -> d.Prog_check.sev = Prog_check.Warning) ds in
              let o = Prog_check.obligations ds in
              tot_err := !tot_err + List.length e;
              tot_warn := !tot_warn + List.length w;
              tot_obl := !tot_obl + List.length o;
              Printf.printf "  %-14s %3d errors  %3d warnings  %4d obligations\n" nm (List.length e)
                (List.length w) (List.length o);
              List.iter (fun d -> Printf.printf "      %s\n" (Prog_check.diag_string d)) (e @ w)))
    names;
  Printf.printf "\n  total: %d errors, %d warnings, %d obligations\n" !tot_err !tot_warn !tot_obl;
  !tot_err = 0

(** The allocation contract on every compiled body of the corpus, grounding every free scalar at the same
    small value [v] (arrays read as 0). A sample of the universally quantified theorem, not a proof of it. *)
let ssa (names : string list) : bool =
  let ok = ref true and checked = ref 0 and skipped = ref 0 in
  List.iter
    (fun nm ->
      let f = elaborated nm in
      let bad = ref [] in
      List.iter
        (fun (bn, c) ->
          match Passes.to_ppm c with
          | exception Ppmc.Refuse _ -> ()
          | t ->
              let vars = ref [] and arrs = ref [] in
              let rec scalars (p : Qppm_ast.ast) =
                let e x = Prog_check.fv [] x vars arrs in
                let pf (x : Qppm_ast.pfactor) = e x.qubit in
                match p with
                | Qppm_ast.App (a, b) ->
                    scalars a;
                    scalars b
                | Qppm_ast.ForRange (_, lo, hi, b) | Qppm_ast.ForRangeH (_, lo, hi, b) ->
                    e lo;
                    e hi;
                    scalars b
                | Qppm_ast.ForRangeDown (_, hi, b) ->
                    e hi;
                    scalars b
                | Qppm_ast.Ite (p, x, y) ->
                    List.iter e (Prog_check.pred_exprs p);
                    scalars x;
                    scalars y
                | Qppm_ast.Cond (c, b) | Qppm_ast.CondNot (c, b) ->
                    e c.cidx;
                    scalars b
                | Qppm_ast.Embed (o, b) ->
                    e o;
                    scalars b
                | Qppm_ast.PrepMagic (_, d) -> e d
                | Qppm_ast.MeasP (ax, d) ->
                    List.iter pf ax;
                    e d.cidx
                | Qppm_ast.ParityC (_, n, _, _, d) ->
                    e n;
                    e d.cidx
                | _ -> ()
              in
              scalars t;
              List.iter
                (fun v ->
                  let env = List.map (fun x -> (x, v)) !vars in
                  match Ppm_ssa.check env t with
                  | exception Ppm_ssa.Out_of_fuel -> incr skipped
                  | r ->
                      incr checked;
                      if not (Ppm_ssa.ok r) then
                        bad := Printf.sprintf "%s at all=%d: %s" bn v (Ppm_ssa.describe r) :: !bad)
                [ 1; 2; 3 ])
        (Progc.bodies f);
      if !bad = [] then Printf.printf "  %-14s OK\n" nm
      else begin
        ok := false;
        Printf.printf "  %-14s VIOLATED\n" nm;
        List.iter (fun s -> Printf.printf "      %s\n" s) (List.rev !bad)
      end)
    names;
  Printf.printf "\n  %d ground checks, %d skipped (fuel)\n" !checked !skipped;
  !ok

let dump (nm : string) (dir : string) : unit =
  let f = elaborated nm in
  (try Unix.mkdir dir 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  let section title ls = (("== " ^ title) :: ls) @ [ "" ] in
  let text =
    List.concat_map
      (fun (bn, c) ->
        match Progc.rendered_passes c with
        | exception Ppmc.Refuse e -> section bn [ "  REFUSED: " ^ e ]
        | passes ->
            List.concat_map (fun (pass, lines) -> section (Printf.sprintf "%s  [%s]" bn pass) lines) passes)
      (Progc.bodies f)
  in
  let dst = Filename.concat dir (nm ^ ".passes.txt") in
  Progc.write_file dst (String.concat "\n" text ^ "\n");
  Printf.printf "  wrote %s (%d lines)\n" dst (List.length text)

let () = Refusal.report_uncaught "prog_passes"

let () =
  let rule = function
    | "--ccz" ->
        ccz := true;
        false
    | "--ccx" ->
        if !toffoli = None then toffoli := Some Pass_select.TofPlain;
        false
    | "--accx" ->
        toffoli := Some Pass_select.TofAuto;
        false
    | _ -> true
  in
  let args = List.filter rule (List.tl (Array.to_list Sys.argv)) in
  let units l = if l = [] then Corpus.names else l in
  match args with
  | "recsort" :: rest ->
      List.iter
        (fun nm ->
          let f = Progc.resolve_bases (Prog.parse_file (Progc.load_prog (Corpus.find nm).source)) in
          let sorts, ds = Prog_check.rec_sorts f.fgadgets in
          Printf.printf "  %-14s %d rec gadgets, %d sort errors\n" nm (List.length sorts) (List.length ds);
          List.iter
            (fun (g, p) ->
              let d = List.find (fun (d : Prog.gadget_decl) -> d.dname = g) f.fgadgets in
              Printf.printf "      %s : `%s` (formal %d)\n" g (List.nth d.dparams p) p)
            sorts;
          List.iter (fun d -> Printf.printf "      %s\n" (Prog_check.diag_string d)) ds)
        (units rest)
  | "check" :: rest ->
      Canon_emit.enable ();
      if not (check (units rest)) then exit 1
  | "write" :: rest ->
      Canon_emit.enable ();
      let force, names = List.partition (( = ) "--force") rest in
      if not (write ~force:(force <> []) (units names)) then exit 1
  | "out" :: dir :: rest ->
      Canon_emit.enable ();
      if not (out dir (units rest)) then exit 1
  | "wf" :: rest -> if not (wf (units rest)) then exit 1
  | "ssa" :: rest -> if not (ssa (units rest)) then exit 1
  | [ "dump"; nm; dir ] ->
      Canon_emit.enable ();
      dump nm dir
  | _ ->
      prerr_endline
        "usage: prog_passes [--ccz] [--ccx | --accx] check [UNIT…] | write [--force] [UNIT…] | out DIR [UNIT…]\n\
        \         | wf [UNIT…] | recsort [UNIT…] | ssa [UNIT…] | dump UNIT DIR";
      exit 2
