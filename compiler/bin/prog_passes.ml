(* ────────────────────────────────────────────────────────────────────────────
   prog_passes — the pass-structured `.prog` -> `.qppm` front end, as a tool.

     prog_passes check [UNIT…]      every rotation IR is run-maximal, and the
                                    artifact the pass chain assembles is the `.qppm`
                                    on disk (line identity)
     prog_passes wf [UNIT…]         P1 well-formedness diagnostics of the source
     prog_passes recsort [UNIT…]    P1's sort `rec`: each gadget's record-base formal
                                    (`wf` and `recsort` also take a `.prog` source by path)
     prog_passes dump UNIT DIR      every intermediate IR of every body, as text

   Run from the repository root (the unit table in `Progc` is root-relative).
   Nothing here writes under the corpus.
   ──────────────────────────────────────────────────────────────────────────── *)

open Formalrv_compile

let lines_of s = List.map (Prog.replace "\r" "") (Prog.split_on "\n" s)

(** A unit of the table by name, or any `.prog` source by its path. *)
let source_of (nm : string) : string =
  if Filename.check_suffix nm ".prog" then nm else Progc.src_of nm

let elaborated (nm : string) : Prog.prog_file =
  Progc.elaborate (Prog.parse_file (Progc.load_prog (Progc.src_of nm)))

let bodies (f : Prog.prog_file) : (string * Prog.circ) list =
  List.map (fun (g : Prog.gadget_decl) -> (g.dname, g.dbody)) f.fgadgets
  @ List.map (fun (p : Prog.prog_decl) -> ("program " ^ p.pname, p.pbody)) f.fprograms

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
      | f ->
          let refused = ref 0 and bad = ref [] in
          List.iter
            (fun (bn, c) ->
              incr tot_bodies;
              if not (Pass_ir.run_maximal (Pass_dict.run c)) then
                bad := (bn ^ ": rotation IR is not run-maximal") :: !bad;
              match Passes.to_ppm c with
              | _ -> ()
              | exception Ppmc.Refuse _ -> incr refused)
            (bodies f);
          tot_refused := !tot_refused + !refused;
          let artifact =
            match Progc.compile_unit nm with
            | exception (Prog.Perr e | Ppmc.Refuse e | Ctrl_elim.Refuse e | Failure e) ->
                Error ("pass chain refused: " ^ e)
            | txt -> (
                let dst = Progc.dst_of nm in
                if not (Sys.file_exists dst) then Error ("no artifact at " ^ dst)
                else
                  match first_difference (lines_of txt) (lines_of (Progc.read_file dst)) with
                  | None -> Ok (List.length (lines_of txt) - 1)
                  | Some (i, x, y) ->
                      Error (Printf.sprintf "line %d\n      passes: %s\n      stored: %s" (i + 1) x y))
          in
          let n = List.length (bodies f) in
          (match (!bad, artifact) with
           | [], Ok l ->
               Printf.printf "  %-14s OK  %3d bodies (%d refused)  artifact %d lines identical\n"
                 nm n !refused l
           | _ ->
               all_ok := false;
               Printf.printf "  %-14s FAIL  %d bodies\n" nm n;
               List.iter (fun s -> Printf.printf "      %s\n" s) (List.rev !bad);
               (match artifact with Ok _ -> () | Error e -> Printf.printf "      artifact: %s\n" e)))
    names;
  Printf.printf "\n  %d bodies, %d refused\n" !tot_bodies !tot_refused;
  !all_ok

let wf (names : string list) : bool =
  let tot_err = ref 0 and tot_warn = ref 0 and tot_obl = ref 0 in
  List.iter
    (fun nm ->
      match Progc.load_prog (source_of nm) with
      | exception (Prog.Perr e | Failure e | Sys_error e) -> Printf.printf "  %-14s UNREADABLE  %s\n" nm e
      | src -> (
          match Prog.parse_file src with
          | exception Prog.Perr e -> Printf.printf "  %-14s PARSE ERROR  %s\n" nm e
          | f ->
              let ds =
                Prog_check.check_file ~source:src f
                @ (match Progc.elaborate f with
                   | exception (Prog.Perr _ | Ppmc.Refuse _ | Ctrl_elim.Refuse _ | Failure _) -> []
                   | g when g == f || g.Prog.fgadgets = f.Prog.fgadgets -> []
                   | g ->
                       (* only what elaboration added: the twins' diagnostics *)
                       List.filter
                         (fun (d : Prog_check.diag) -> Ctrl_elim.is_ctl d.unit_)
                         (Prog_check.check_elaborated ~source:src g))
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

(** The allocation contract on every compiled body of the corpus, grounding every
    free scalar at the same small value [v] (arrays read as 0).  A sample of the
    universally quantified theorem, not a proof of it. *)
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
                | Qppm_ast.App (a, b) -> scalars a; scalars b
                | Qppm_ast.ForRange (_, lo, hi, b) | Qppm_ast.ForRangeH (_, lo, hi, b) ->
                    e lo; e hi; scalars b
                | Qppm_ast.ForRangeDown (_, hi, b) -> e hi; scalars b
                | Qppm_ast.Ite (p, x, y) ->
                    List.iter e (Prog_check.pred_exprs p); scalars x; scalars y
                | Qppm_ast.Cond (c, b) -> e c.cidx; scalars b
                | Qppm_ast.Embed (o, b) -> e o; scalars b
                | Qppm_ast.PrepMagic (_, d) -> e d
                | Qppm_ast.MeasP (ax, d) -> List.iter pf ax; e d.cidx
                | Qppm_ast.ParityC (_, n, _, _, d) -> e n; e d.cidx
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
        (bodies f);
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
  let section title ls = ("== " ^ title) :: ls @ [ "" ] in
  let text =
    List.concat_map
      (fun (bn, c) ->
        match Passes.trace c with
        | exception Ppmc.Refuse e -> section bn [ "  REFUSED: " ^ e ]
        | t ->
            section (bn ^ "  [P3 dictionary]") (Pass_dict.render t.rot)
            @ section (bn ^ "  [P4 merge]") (Pass_dict.render t.merged)
            @ section (bn ^ "  [P5 selection]") (Pass_select.render t.tmpl)
            @ section (bn ^ "  [P6 allocation]") (Ppmc.render_body 2 (Progc.simplified t.ppm)))
      (bodies f)
  in
  let dst = Filename.concat dir (nm ^ ".passes.txt") in
  Progc.write_file dst (String.concat "\n" text ^ "\n");
  Printf.printf "  wrote %s (%d lines)\n" dst (List.length text)

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let units l = if l = [] then Progc.corpus_units else l in
  match args with
  | "recsort" :: rest ->
      List.iter
        (fun nm ->
          let f = Progc.resolve_bases (Prog.parse_file (Progc.load_prog (source_of nm))) in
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
  | "wf" :: rest -> if not (wf (units rest)) then exit 1
  | "ssa" :: rest -> if not (ssa (units rest)) then exit 1
  | [ "dump"; nm; dir ] ->
      Canon_emit.enable ();
      dump nm dir
  | _ ->
      prerr_endline "usage: prog_passes check [UNIT…] | wf [UNIT…] | dump UNIT DIR";
      exit 2
