(* ────────────────────────────────────────────────────────────────────────────
   qppmc — THE DRIVER.

     qppmc qec  <in.qppm> [-d N] [-o out.qec]     apply rule table R1
     qppmc census <in.qppm>                        the source arm census
     qppmc corpus <dir>                            R1 over every .qppm, report

   ★ A REFUSAL IS AN OUTCOME, NOT A CRASH (A1b).  Every job lands in exactly one
     of PROGRAM / LIBRARY / REFUSED, and a refusal prints its reason IN FULL.
     A job list that contains only the jobs that work is a report about itself.
   ──────────────────────────────────────────────────────────────────────────── *)

open Formalrv_compile

let read_file = Artifact_io.read_file
let write_file = Artifact_io.write_file

let ( // ) a b = Filename.concat a b

(* ── one job ─────────────────────────────────────────────────────────────── *)

type outcome =
  | Program of Qec_print.counts * Qec_ast.drops * (string * string) list
               * Sys_ast.counts * Rules2.guard_report * Ssa_check.report
               * Ssa_check.anc_report * string option * Ssa_check.sched_report
               * Ssa_check.bit_report * Ssa_check.req_report * Ssa_check.decl_report
               * string list   (* R1 loops laid out at a bound, not their own width *)
               * string list   (* guards whose producer lives in another unit *)
  | Library of Qec_print.counts * Qec_ast.drops * (string * string) list
               * Sys_ast.counts * Rules2.guard_report * Ssa_check.report
               * Ssa_check.anc_report * string option * Ssa_check.sched_report
               * Ssa_check.bit_report * Ssa_check.req_report * Ssa_check.decl_report
               * string list * string list
  | Refused of string

(** ★ THE WITNESS POINT — the parameters the SSA check grounds at.
    ⚠ SMALL ON PURPOSE.  The check EXPANDS every loop, so the cost is the ground
      program's size; n=3 already exercises multi-trip loops and repeated calls,
      which is where the defect lived. *)
let witness : (string * int) list =
  [ ("n", 3); ("a", 5); ("k", 2); ("s", 1); ("anc", 1); ("rec", 1); ("w", 2)
  ; ("m", 2); ("b", 2); ("W", 4); ("segLen", 2); ("bits", 3); ("N", 5) ]

(** ★ THE CODE IS SELECTABLE.  It was hard-wired to the rotated surface, so the
    corpus had only ever been compiled against ONE code and nothing said whether the
    rules were surface-specific.  `Steane` and `LP2` were already in `code.ml` and
    reachable only from `selftest`. *)
let code_of_name ?(declared = []) (nm : string) (d : int) : Code.block =
  Code.resolve ~declared nm d

(** {b THE USER'S REGION OF A DERIVED FILE, CARRIED ACROSS REGENERATION.}

    [!!!] `spec {…}` AND `machine {…}` ARE THE USER'S, NOT THE COMPILER'S.  A `spec` the
      emitter generates makes its own check `specOf x = specOf x` - this repository already
      paid for that once, with `scripts/FillSysResource.lean` rendering the line that
      `specSpecOK` then compared against the same walk.  So the compiler must never write
      them.  But `lower` renders the whole file, and MEASURED: add a `machine {…}` line to
      `primer.sysprog`, re-run `lower --force`, and it is GONE.

    [!!] AND WITHOUT `--force` IT IS NO BETTER: a filled listing reports `DIFFERS` on every
      run for ever, so the write gate can no longer tell "the program changed" from "a human
      filled in the machine block".  The edit the artifact needs destroys the check that
      protects it.  Carrying the region fixes both halves at once.

    [!] LIFTED BY KEYWORD, WITH THE `#` RATIONALE WRITTEN ABOVE IT - `ParallelExtraction_d3`
      carries 26 lines of it - but NEVER the compiler's own `# schedule` / `# holds`
      provenance, which is regenerated.  Same shape as `Prog.header_preamble` one layer up.

    [!] CARRIED VERBATIM, NEVER RECOMPUTED.  If the program changed under a hand-written
      spec, the stale value must survive to be REFUSED by `#sys_resource`'s `specSpecOK` /
      `machineFits` ("MISSTATES its spec", "DOES NOT FIT its machine").  A `lower` that
      quietly corrected it would be a second producer of `specOf` and would delete the
      refusal. *)
let user_region (txt : string) : string list =
  let is_gen l =
    let t = String.trim l in
    let pre p = String.length t >= String.length p && String.sub t 0 (String.length p) = p in
    (* ⚠⚠ `# [rv] …` IS THE COMPILER'S OWN DIAGNOSTIC NAMESPACE AND MUST BE TREATED AS
       GENERATED.  The unbindable-table / escaped-binder / sentinel lines are DERIVED from
       the emitted text, so carrying them re-inserts a copy beside the freshly emitted one
       and the file grows by three lines on every regeneration.  `rv_` is already the
       reserved prefix `Qppm_parse` refuses in source, so no authored comment can collide. *)
    pre "# cycle" || pre "# schedule " || pre "# holds" || pre "# [rv]"
    || pre "# THE MACHINE THIS LISTING IS COMPILED FOR."
    || pre "# declaration), with explicit units normalized to ns;"
  in
  let opens l =
    let t = String.trim l in
    let pre p = String.length t >= String.length p && String.sub t 0 (String.length p) = p in
    (* [!!!] `witness` IS THE USER'S TOO, AND OMITTING IT MADE THE PARAMETER POINT
       UNWRITABLE.  `spec {}` and `machine {}` are carried because the compiler must
       not invent them; a `witness` is the same KIND of thing — it says WHICH
       configuration this listing is priced at, which is a claim about the paper, not
       about the lowering.  The compiler still emits one when the SOURCE declares one
       (Shor does); this carries a hand-written one when the source does not, which
       is every artifact in Audit/.  Without it a witness survived exactly until the
       next `lower --force`, and `#sys_resource` refuses a parametric listing that
       states no point — so the point could be written and could not be kept. *)
    pre "spec " || pre "machine {" || pre "witness "
  in
  let out = ref [] and pending = ref [] in
  let machine_pending = ref None in
  List.iter
    (fun l ->
      let t = String.trim l in
      let body = match String.index_opt t '#' with
        | Some i -> String.sub t 0 i | None -> t in
      if Option.is_some !machine_pending then begin
        let joined = Option.get !machine_pending ^ "\n" ^ l in
        if String.contains body '}' then begin
          out := !out @ !pending @ [joined]; pending := []; machine_pending := None
        end else machine_pending := Some joined
      end
      else if (String.starts_with ~prefix:"machine {" t ||
          (String.starts_with ~prefix:"spec " t && String.ends_with ~suffix:":" body))
          && not (String.contains body '}') then
        machine_pending := Some l
      else if opens l then (out := !out @ !pending @ [ l ]; pending := [])
      else if String.length t > 0 && t.[0] = '#' && not (is_gen l) then pending := !pending @ [ l ]
      else pending := [])
    (List.map
       (fun l ->
         let n = String.length l in
         if n > 0 && l.[n - 1] = '\r' then String.sub l 0 (n - 1) else l)
       (String.split_on_char '
' txt));
  if Option.is_some !machine_pending then raise (Sys_error "unclosed authored machine/spec block");
  !out

(** Splice a carried region into freshly rendered text, directly after the `resource` line -
    the position `ParallelExtraction_d3` already writes it in. *)
(** ⚠⚠⚠ **A CARRIED `witness` GOES AFTER `params`, NOT AFTER `resource`, AND THE ORDER
    IS NOT COSMETIC.**  `QParamSys/Parser.lean` validates each `witness` binding against
    `st.params` as it reads — "a `witness` binding a name no `params` line declares is
    refused" — so a witness spliced ABOVE the `params` line is checked against an EMPTY
    parameter list and every one of its bindings is rejected.  The carried region is
    therefore split by kind: `spec {}` / `machine {}` after `resource`, `witness ` after
    `params`. *)
let splice_region (region : string list) (fresh : string) : string =
  (* The machine used for lowering owns the emitted declaration. A carried copy
     may agree with it, but cannot override it or create a second machine block. *)
  let machine_prefix = "machine {" in
  let is_machine line =
    let t = String.trim line in
    String.length t >= String.length machine_prefix &&
      String.sub t 0 (String.length machine_prefix) = machine_prefix in
  let machine_fields line =
    Machine_decl.parse_block line in
  let emitted = List.filter is_machine (String.split_on_char '\n' fresh) in
  let region = match emitted with
    | [] -> region
    | [line] ->
        let actual = machine_fields line in
        List.filter (fun carried ->
          if not (is_machine carried) then true else begin
            List.iter (fun (key, value) ->
              if List.assoc_opt key actual <> Some value then
                raise (Sys_error (Printf.sprintf
                  "authored output machine field %s disagrees with the lowering input; update the machine contract explicitly"
                  key))) (machine_fields carried);
            false
          end) region
    | _ -> raise (Sys_error "lowering emitted multiple machine declarations") in
  let region = match Factory_decl.of_text fresh with
    | None -> region
    | Some emitted -> List.filter (fun block ->
        match Factory_decl.of_text block with
        | None -> true
        | Some carried ->
            if List.sort compare (Factory_decl.fields emitted) <>
                List.sort compare (Factory_decl.fields carried) then
              raise (Sys_error "authored factory contract disagrees with the lowering input");
            false) region in
  let selected = user_region fresh |> List.filter (fun block ->
    let text = String.trim block in
    String.starts_with ~prefix:"spec " text &&
    not (String.starts_with ~prefix:"spec factory:" text ||
      String.starts_with ~prefix:"spec {" text)) in
  let names = List.map (fun d -> "spec " ^ d.System_contracts.name ^ ":")
    (System_contracts.parse (String.concat "\n" selected)) in
  let region = List.filter (fun block ->
    let text = String.trim block in
    if List.exists (fun prefix -> String.starts_with ~prefix text) names then
      System_contracts.carry selected block else true) region in
  if region = [] then fresh
  else
    (* ⚠⚠ THE REGION IS SPLIT BY **GROUP**, NOT LINE BY LINE.  Each carried block is a
       run of `#` rationale lines followed by the block itself, and `user_region`
       returns them flattened.  Filtering line-wise sent a witness's TEN comment lines
       to the `resource` position and its `witness` line to the `params` position —
       so the file changed on every regeneration and `lower` reported DIFFERS for
       ever, which is the exact failure `user_region` exists to prevent. *)
    let is_witness l =
      let t = String.trim l in
      String.length t >= 8 && String.sub t 0 8 = "witness "
    in
    let is_comment l =
      let t = String.trim l in
      String.length t > 0 && t.[0] = '#'
    in
    let wit = ref [] and blocks = ref [] and program_spec = ref [] and pending = ref [] in
    List.iter
      (fun l ->
        if is_comment l then pending := !pending @ [ l ]
        else begin
          let group = !pending @ [ l ] in
          pending := [];
          if is_witness l then wit := !wit @ group
          else if String.starts_with ~prefix:"spec program:" (String.trim l) then
            program_spec := !program_spec @ group
          else blocks := !blocks @ group
        end)
      region;
    let wit = !wit and blocks = !blocks in
    let ls = String.split_on_char '
' fresh in
    let starts p l =
      let t = String.trim l in
      String.length t >= String.length p && String.sub t 0 (String.length p) = p
    in
    (* after `resource `: the spec/machine blocks and their rationale comments *)
    let rec go1 acc = function
      | [] -> List.rev acc
      | l :: tl ->
          if starts "resource " l then
            List.rev_append acc (l :: (blocks @ ("" :: tl)))
          else go1 (l :: acc) tl
    in
    let ls = if blocks = [] then ls else go1 [] ls in
    (* Keep the whole-program obligation beside the body it constrains. *)
    let rec before_program = function
      | [] -> []
      | l :: tl when String.starts_with ~prefix:"program[" l -> !program_spec @ (l :: tl)
      | l :: tl -> l :: before_program tl
    in
    let ls = if !program_spec = [] then ls else before_program ls in
    (* after `params `: the witness *)
    let rec go2 acc = function
      | [] ->
          (* ⚠ NO `params` LINE MEANS THE LISTING HAS NO PARAMETERS, so a witness could
             bind nothing and is dropped rather than emitted where it would be refused. *)
          List.rev acc
      | l :: tl -> if starts "params " l then List.rev_append acc (l :: (wit @ tl)) else go2 (l :: acc) tl
    in
    (* [!!!] **NEVER CARRY A `witness` THE EMITTER ALREADY SUPPLIED.**  The compiler emits one
       exactly when the SOURCE declares one — `Shor.qppm` does — and `user_region` cannot tell
       an emitted line from an authored one, because the text does not carry that distinction.
       Carrying it unconditionally put TWO `witness` lines in `Shor.sysprog`, which `sys_def`
       refuses outright ("a listing declares `witness` twice — a schedule has ONE parameter
       point"), and made `lower` non-idempotent on that file.
       ★ THE TEST IS ON THE FRESH TEXT, NOT ON PROVENANCE: if the emitter produced a witness, its
       is the one that survives; the carried copy is dropped. That is idempotent whichever
       producer supplied it, and it needs no guess about who authored what. *)
    let fresh_has_witness =
      List.exists (fun l -> starts "witness " l) ls
    in
    let ls = if wit = [] || fresh_has_witness then ls else go2 [] ls in
    String.concat "
" ls

let run_one ?(codename = "surface") ?machine_path ?system_spec_path ?layout_path (d : int) (path : string)
    (out : string option) :
    outcome =
  match Qppm_parse.parse_path path with
  | exception Qppm_parse.Parse_error e -> Refused ("PARSE: " ^ e)
  | exception Gexpr.Refused e -> Refused ("PARSE/INDEX: " ^ e)
  | f when f.Qppm_ast.code_decl = None &&
      Progc.is_paper (Filename.remove_extension (Filename.basename path)) ->
      Refused "CODE: paper compilation requires an explicit source code declaration; the default surface-code regression setting cannot be used for a paper. Use a paper-faithful QEC input."
  | f -> (
      (* ★ THE SOURCE'S OWN DECLARATION WINS.  `code surface d=3` in the `.qppm` is
         a property of the program; the flag is only the default for a file that does
         not say.  Which one applied is REPORTED, because compiling against the wrong
         code is wrong in every derived number and looks well-formed. *)
      let cname, cd =
        match f.Qppm_ast.code_decl with
        | Some (n, dd) -> (n, dd)
        | None -> (codename, d)
      in
      (* ★★ THE SOURCE'S OWN WITNESS WINS, for the same reason the code does.
         The global list below is a DEFAULT for files that do not say; it is not a
         property of any particular program, and for `Shor` it was both
         incomplete (no `ainv`) and ILLEGAL — at `N=5, bits=3` the block's own
         `requires` reads `2N <= 2^bits`, i.e. `10 <= 8`.  Grounding a check at a
         point the spec excludes proves nothing about the spec. *)
      (* ⚠⚠ A DECLARED WITNESS IS USED ALONE, NOT ON TOP OF THE DEFAULT.  `binds @
         witness` let the default list ground every name the declaration did NOT
         mention — and the names an artifact's headers mention but its declaration
         does not are exactly the ones that are nobody's parameter: a callee's
         formal `n` left in the caller's cursor, a loop binder in a header.  Shor
         declares `m=4, bits=3, N=3, a=2, ainv=2, rec=19` and no `n`; the walk read
         `n=3` from this list and reported an overlap between `/j=0 [432,504)` and
         `/nparH/i=3` — a band at a point the program never names.  With the
         declaration alone, a leaked name is a WALK ABORTED note that says which
         name leaked, which is the report a producer defect deserves. *)
      let file_params = f.Qppm_ast.params in
      let witness =
        match f.Qppm_ast.witness_decl with
        | Some binds -> binds
        | None -> witness
      in
      (* THE MACHINE IS THE SOURCE'S, AND SO IS ITS ABSENCE.
         The owner's rule: "You fill in the Machine and spec!  Compiler doesn't
         know."  A `machine cycle=... react=... factories=... gate1q=...` line in
         the root `.prog` is carried into the `.qppm` by `Prog.header_preamble`
         and read back out of the TEXT here - it is a parameter of the LOWERING,
         not a term of the PPM language, so it travels beside the AST rather than
         inside it. A complete machine is mandatory: use --machine FILE, a sibling
         .machine file, or an explicit inline declaration. Missing fields never
         select Rules2.default_machine in this production path.
         [!] A MALFORMED DECLARATION IS A REFUSAL, like a bad code name below: a
           machine that cannot be read must not fall back to a default, because a
           silent fallback is precisely the compiler inventing the number. *)
      match
        (try
           Ok
             (let inline = Machine_decl.of_text (read_file path) in
              let selected = match machine_path with
                | Some file -> Some file
                | None ->
                    let file = Filename.remove_extension path ^ ".machine" in
                    if Sys.file_exists file then Some file else None in
              let configuration = match selected with Some file -> read_file file | None -> read_file path in
              let factory = Factory_decl.of_text configuration in
              let kvs = match selected, inline with
                | Some _, Some _ ->
                    Machine_decl.bad "both a machine file and inline machine were supplied; choose one"
                | Some file, None -> Machine_decl.required_of_text (read_file file)
                | None, Some kvs -> Machine_decl.require_complete kvs
                | None, None -> Machine_decl.required_of_text "" in
              (Some kvs, Rules2.machine_of_kvs kvs, factory))
         with
         | Machine_decl.Bad e -> Error e
         | Rules2.Refuse2 e -> Error e
         | Sys_error e -> Error e)
      with
      | Error e -> Refused ("MACHINE: " ^ e)
      | Ok (mkvs, m, factory) ->
      match (try
        let selected = match system_spec_path with
          | Some file -> Some file
          | None -> let file = Filename.remove_extension path ^ ".sysspec" in
              if Sys.file_exists file then Some file else None in
        Ok (match selected with None -> [] | Some file -> System_contracts.of_text (read_file file))
        with Machine_decl.Bad e | Sys_error e -> Error e) with
      | Error e -> Refused ("SYSTEM SPEC: " ^ e)
      | Ok contracts ->
      (* THE OBLIGATIONS ARE THE SOURCE'S TOO, AND SO IS THEIR ABSENCE.  Same
         path as the machine, one line up: a `spec { … }` line in the root
         `.prog` is carried into the `.qppm` by `Prog.header_preamble` and read
         back off the TEXT here.  A proof obligation is not a term of the PPM
         language, so it travels beside the AST rather than inside it.
         [!!] IT IS NEVER SYNTHESISED.  `#sys_resource` checks the listing
           against these numbers; a compiler that computed them would be
           checking the schedule against itself.  No declaration, no block.
         [!] A MALFORMED DECLARATION IS A REFUSAL, not a silent drop -- an
           obligation that vanishes is a claim nobody notices going missing. *)
      match (try Ok (Spec_decl.of_text (read_file path)) with Spec_decl.Bad e -> Error e) with
      | Error e -> Refused ("SPEC: " ^ e)
      | Ok sdecl ->
      let sline = match sdecl with Some (l, _) -> Some l | None -> None in
      (* A BAD CODE NAME IS A REFUSAL, NOT A CRASH.  Every other malformed input in
         this compiler comes back as a named refusal the driver can print beside the
         file; an uncaught `Failure` loses the filename and the rest of the run. *)
      match (try Ok (code_of_name ~declared:f.Qppm_ast.codes_decl cname cd) with Failure m -> Error m) with
      | Error m -> Refused ("CODE: " ^ m)
      | Ok code ->
      (* ★★ A6c AS A GATE, NOT A REPORT.  A code whose checks do not pairwise
         commute is not a stabiliser code, and every extraction circuit built
         from it measures a set that cannot be measured simultaneously.  My own
         generated surface patch failed this — with the right COUNT of checks,
         which is why counting them was never enough.  Refuse rather than emit. *)
      let wf = Code.check_wf code in
      if not wf.Code.wf_ok then
        Refused
          ("DECLARED CODE IS NOT WELL-FORMED (A6c):
      "
           ^ String.concat "
      "
               (List.filteri (fun i _ -> i < 4) wf.Code.wf_notes))
      else
      let configured = try Ok(Option.map(fun path ->
        let text=read_file path in
        path,text,Code_layout.parse ~declared:f.Qppm_ast.codes_decl text) layout_path)
        with Code_layout.Invalid why | Sys_error why -> Error why in
      match configured with Error why -> Refused ("CODE LAYOUT: " ^ why) | Ok configured ->
      let layout=Option.map(fun(_,_,layout)->layout) configured in
      (* The verified pass chain where it covers the input, else R1 (`Qec_lowering`). *)
      if layout <> None && Qec_lowering.lowering_of ~layout = Qec_lowering.Chain then
        Printf.eprintf "%s\n%!" Qec_lowering.layout_status;
      if Qec_lowering.lowering_of ~layout = Qec_lowering.Chain && Qec_lowering.source_uses_s_accx f then
        Printf.eprintf "%s\n%!" Qec_lowering.s_accx_status;
      match Qec_lowering.compile ?layout code f with
      | exception Rules1.Refuse1 e -> Refused e
      | exception Gexpr.Refused e -> Refused e
      | r ->
          Option.iter(fun(path,text,_)->if read_file path<>text then
            failwith "code layout changed during compilation") configured;
          let txt = Qec_print.render r.Rules1.file in
          let cnt = Qec_print.count_file r.Rules1.file in
          let txt = txt ^ "\n" ^ Qec_print.counts_pretty cnt ^ "\n" in
          (match out with Some o -> write_file o txt | None -> ());
          (* ★ R2 RUNS ON R1's OUTPUT, IN THE SAME PROCESS.  The .qec term is the
             one R1 produced — no re-parse, so a printer/parser disagreement
             cannot hide here.  That disagreement is a REAL risk (checklist A0b)
             and is checked separately rather than papered over. *)
          (* ★ AND R2 CAN REFUSE, BY NAME, exactly as R1 does — a loop whose
             per-trip width varies with its binder has no sound layout in this
             index language, and the answer is `REFUSED` with the reason, never
             a listing laid out wrong.
             ⚠ `Rules2.Refuse2` existed and was raised at three sites already;
               nothing caught it, so an R2 refusal was an uncaught exception
               with no artifact name attached. *)
          match Rules2.compile ~m ?factory ~mkvs:(match mkvs with Some kvs -> kvs | None -> [])
              ~sline ~contracts code r.Rules1.file with
          | exception Rules2.Refuse2 e -> Refused ("R2: " ^ e)
          | exception Machine_decl.Bad e -> Refused ("R2 SYSTEM SPEC: " ^ e)
          | sys ->
          let profile name run = Compile_profile.stage ("driver " ^ name) run in
          Compile_profile.snapshot "FORMALRV_PROFILE_SYS_SNAPSHOT" sys;
          let scnt = profile "counts" (fun () -> Sys_ast.count_file sys) in
          let guards =
            profile "guards" (fun () ->
              Rules2.check_guards ~y_unfreed:r.Rules1.drops.Qec_ast.y_prep_unfreed
                r.Rules1.file sys)
          in
          (* SAY WHICH MACHINE THIS LISTING WAS SCHEDULED ON.  A parameter nobody
             prints is a parameter nobody checks - and the whole point of carrying
             the declaration is that a reviewer can see the source's numbers
             land in the artifact.  Nothing is printed when no machine is
             declared, because then the header is the documented default. *)
          let guards =
            match mkvs with
            | None -> guards
            | Some kvs ->
                { guards with
                  Rules2.g_notes =
                    guards.Rules2.g_notes
                    @ [ "MACHINE declared by the source: " ^ Machine_decl.pretty kvs ] }
          in
          (* SAY WHICH OBLIGATIONS THIS LISTING CARRIES.  Same reason as the
             machine note above: a claim nobody prints is a claim nobody
             checks, and the point of carrying the declaration is that a
             reviewer can watch the source's numbers land in the artifact. *)
          let guards =
            match sdecl with
            | None -> guards
            | Some (_, kvs) ->
                { guards with
                  Rules2.g_notes =
                    guards.Rules2.g_notes
                    @ [ "SPEC declared by the source: " ^ Spec_decl.pretty kvs ] }
          in
          (* ★ THE FILE'S OWN `params` LINE TRAVELS WITH THE WITNESS.  A gadget
             formal may be grounded at a witness value only when the FILE declares
             that name as a parameter; otherwise the formal is a wire position the
             caller chooses and the checker would be inventing a call.  See
             `Ssa_check.gadget_env`. *)
          let ssa = profile "qec SSA" (fun () ->
            Ssa_check.check ~file_params r.Rules1.file witness) in
          let anc = profile "ancillas" (fun () ->
            Ssa_check.check_ancillas ~file_params sys witness) in
          let sch = profile "schedule" (fun () -> Ssa_check.check_schedule sys) in
          (* ★ THE LISTING'S OWN CLASSICAL BITS — owner's (3).  `ssa` above checks
             the `.qec`'s declared bands; this checks the bits the LISTING
             actually writes and reads, including every bit R2 invents. *)
          let bits = profile "bits" (fun () ->
            Ssa_check.check_bits ~file_params sys witness) in
          let reqs = profile "requests" (fun () ->
            Ssa_check.check_requests ~file_params sys witness) in
          let decls = profile "declarations" (fun () ->
            Ssa_check.check_declared ~file_params sys witness) in
          (* P1..P5 ON THE SEAM, at every merge width the program actually uses.
             Checking only k=2 would pass a compiler that gets k=3 wrong. *)
          let widths =
            let acc = ref [] in
            let rec scan = function
              | Qec_ast.Skip | Qec_ast.Call _ -> ()
              | Qec_ast.Stmt (Qec_ast.MergeOp (t, _)) ->
                  let k = List.length t in
                  if k >= 2 && not (List.mem k !acc) then acc := k :: !acc
              | Qec_ast.Stmt _ -> ()
              | Qec_ast.Seq (a, b) -> scan a; scan b
              | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> scan b
            in
            scan r.Rules1.file.Qec_ast.body;
            List.iter (fun (g : Qec_ast.gadget) -> scan g.Qec_ast.gbody)
              r.Rules1.file.Qec_ast.gadgets;
            List.sort compare !acc
          in
          (* Report the boundary between the generic Lean construction/instrument
             theorems and the still-unproved full OCaml artifact linkage. *)
          let seam = if layout<>None then Some
            "Multi-code executable lowering: existing single-code Lean certificates do not certify this mapping or heterogeneous surgery."
            else Surgery.coverage_note code d widths in
          (match out with
           | Some o ->
               profile "render" (fun () ->
                 write_file (Filename.remove_extension o ^ ".sysprog")
                   (Sys_ast.render ~entrypoint:(Option.is_some f.Qppm_ast.prog_body) sys))
           | None -> ());
          if f.Qppm_ast.prog_body = None then
            Library (cnt, r.Rules1.drops, r.Rules1.refusals, scnt, guards, ssa, anc, seam, sch, bits, reqs, decls, r.Rules1.pitched, r.Rules1.unresolved)
          else Program (cnt, r.Rules1.drops, r.Rules1.refusals, scnt, guards, ssa, anc, seam, sch, bits, reqs, decls, r.Rules1.pitched, r.Rules1.unresolved))

(* ── reporting ───────────────────────────────────────────────────────────── *)

let report_one name = function
  | Refused e -> Printf.printf "  %-22s REFUSED\n      %s\n" name e
  | Program (c, dr, refs, sc, g, ssa, anc, sm, sch, bits, reqs, decls, pitched, unres)
  | Library (c, dr, refs, sc, g, ssa, anc, sm, sch, bits, reqs, decls, pitched, unres) ->
      Printf.printf "  %-22s R1 %s\n" name (Qec_print.counts_pretty c);
      Printf.printf "  %-22s    %s\n" "" (Qec_ast.drops_report dr);
      Printf.printf "  %-22s R2 %s\n" "" (Sys_ast.counts_pretty sc);
      Printf.printf "  %-22s    %s\n" "" (Ssa_check.report_pretty ssa);
      Printf.printf "  %-22s    %s\n" "" (Ssa_check.anc_report_pretty anc);
      Printf.printf "  %-22s    %s\n" "" (Ssa_check.sched_report_pretty sch);
      Printf.printf "  %-22s    %s\n" "" (Ssa_check.bit_report_pretty bits);
      Printf.printf "  %-22s    %s\n" "" (Ssa_check.req_report_pretty reqs);
      Printf.printf "  %-22s    %s\n" "" (Ssa_check.decl_report_pretty decls);
      (match sm with
       | Some n -> Printf.printf "  %-22s    NOTE  %s\n" "" n
       | None -> ());
      (* NOTES PRINT WHETHER OR NOT THE RUN FAILED.  Gating them on `g_ok` made
         the "idle coverage is a LOWER BOUND" note invisible on exactly the files
         it was about -- a limit nobody sees is the same as no limit. *)
      List.iter
        (fun n ->
          Printf.printf "  %-22s    %s %s
" ""
            (if g.Rules2.g_ok then "NOTE " else "GUARD") n)
        g.Rules2.g_notes;
      (* ★ A HEADER LAID OUT AT A BOUND IS SAID, NOT ASSUMED TIGHT.  R1's loop rule
         lays trips at `base + (v - lo)*W`; when the per-trip width MENTIONS the
         binder it takes the WIDEST trip's width as the pitch (`Rules1.slot_width`
         via `Gexpr.bound_over`), which keeps the trips disjoint but OVER-declares
         the register — CainXu2026's `qclaPRounds` reserves
         `(lg - 1) * ((n/2 - 1) * 288)` for a body whose true total is
         `Σ_{s=1}^{lg-1} (n/2^s - 1) * 288`.  ⚠ `Rules1.pitched` recorded exactly
         this and NOTHING PRINTED IT, so the one place a `.qec` resource line is
         KNOWN to be loose was known only to the compiler, and its own comment
         claimed it was "REPORTED".  A bound that over-declares is the accepted
         direction; a bound that over-declares silently is not. *)
      List.iter (fun n -> Printf.printf "  %-22s    PITCH %s\n" "" n) pitched;
      (* ★ A COUNT SAYS HOW MANY AND NEVER WHICH.  `outcomeSlot=N` above is the
         tally; these are the slots behind it — every one a guard reading an
         outcome produced OUTSIDE the unit that reads it, which R1 cannot resolve
         because a gadget body is lowered ONCE, for every call site at once. *)
      List.iter
        (fun n ->
          Printf.printf "  %-22s    SLOT  %s has no producer in this unit\n" "" n)
        unres;
      List.iter
        (fun (g, e) ->
          let e = if String.length e > 160 then String.sub e 0 160 ^ " ..." else e in
          Printf.printf "  %-22s   gadget %s REFUSED: %s\n" "" g e)
        refs

let () =
  match Array.to_list Sys.argv with
  | _ :: "selftest" :: _ -> print_endline (Ssa_check.negative_control ());
      print_endline (Ssa_check.negative_control_anc ());
      print_endline (Ssa_check.negative_control_bits ());
      print_endline (Ssa_check.negative_control_requests ());
      print_endline (Ssa_check.negative_control_declared ());
      (* Generic surgery proofs live in Compile/CanonicalProduct.lean,
         Compile/MergedRank.lean and QEC/Semantics/CanonicalSurgery.lean.
         The executable regressions below test separate compiler properties. *)
      (* THE CODE DECLARATIONS ARE STILL CHECKED HERE (A6c), on every registered
         family — that is the compiler's own well-formedness gate, not a surgery
         proof.  ★ THE TWO CAIN–XU LP CODES ARE INSIDE THE GATE, not beside it: a
         `[[4350,1224,≤20]]` block whose 1224 logicals were never tested against its
         3150 checks is a declaration nobody has read.  The check count and the
         syndrome width per extraction print too, because those are the two numbers
         a reader wants before pointing an artifact at one of them. *)
      List.iter
        (fun (nm, (b : Code.block)) ->
          let w = Code.check_wf b in
          Printf.printf "  %-8s [[%d,%d,%d]] checks=%-4d syndrome/extraction=%-6d wf=%s\n" nm
            b.Code.n b.Code.k b.Code.d (Code.check_count b) (Code.syndrome_width b)
            (if w.Code.wf_ok then "ok" else "BAD");
          List.iter (fun n -> Printf.printf "      %s\n" n) w.Code.wf_notes)
        [ ("Surface", Code.rotated_surface 3)
        ; ("Steane", Code.steane)
        ; ("LP2", Code.two_logical)
        ; ("LPProc", Lazy.force Code.lpproc)
        ; ("LP20", Lazy.force Code.lp20)
        (* ★★ THE NEGATIVE CONTROL FOR A6c CLAUSE (5).            [2026-09-04]
           `LP2` SHIPPED WITH EXACTLY THIS BASIS and `check_wf` said `ok`: every
           X/Z pair meets in two positions, so the symplectic matrix is all-zero
           and the two representatives name ONE encoded qubit.  A gate with no
           witness is a gate nobody can see working, and this is the declaration
           that got past the old one.  ⚠ It must print `wf=BAD`. *)
        ; ( "LP2-bad"
          , { Code.two_logical with
              Code.log_x = [ Code.uniform Code.PX ([ 0; 1 ])
                           ; Code.uniform Code.PX ([ 4; 5 ]) ]
            ; Code.log_z = [ Code.uniform Code.PZ ([ 0; 1 ])
                           ; Code.uniform Code.PZ ([ 4; 5 ]) ] } ) ]
  | _ :: "census" :: path :: _ -> (
      match Qppm_parse.parse_path path with
      | exception Qppm_parse.Parse_error e -> Printf.printf "PARSE ERROR: %s\n" e
      | f ->
          Printf.printf "gadgets=%d  program=%s\n  %s\n" (List.length f.Qppm_ast.gadgets)
            (if f.Qppm_ast.prog_body = None then "no" else "yes")
            (Qppm_ast.census_pretty (Qppm_ast.census_file f)))
  (* ★ ONE JOB, BOTH TABLES.  `qec` and `sys` run the same pipeline — R1 then R2 —
     and differ only in which artifacts the caller asked to be written.  Keeping
     them one branch is deliberate: a `sys` path that could skip R1 would let the
     two layers drift apart without anything saying so. *)
  | _ :: ("qec" | "sys") :: path :: rest ->
      let d = ref 3 and out = ref None and codename = ref "surface" in
      let machine_path = ref None in
      let system_spec_path = ref None in
      let layout_path = ref None in
      let rec args = function
        | "-d" :: v :: tl -> d := int_of_string v; args tl
        | "-code" :: v :: tl -> codename := v; args tl
        | "-o" :: v :: tl -> out := Some v; args tl
        | "--layout" :: v :: tl -> layout_path := Some v; args tl
        | ["--layout"] -> failwith "--layout requires a file path"
        | "--machine" :: v :: tl -> machine_path := Some v; args tl
        | ["--machine"] -> failwith "--machine requires a file path"
        | "--system-spec" :: v :: tl -> system_spec_path := Some v; args tl
        | ["--system-spec"] -> failwith "--system-spec requires a file path"
        | _ :: tl -> args tl
        | [] -> ()
      in
      args rest;
      (* Every emitted index is spelled through the one verified normal form; there is no
         switch (docs/design/SYMBOLIC_ARITHMETIC_PLAN.md §3.7): an unsimplified artifact cannot
         come out of this compiler. *)
      Canon_emit.enable ();
      let result = run_one ~codename:!codename ?machine_path:!machine_path
        ?system_spec_path:!system_spec_path ?layout_path:!layout_path !d path !out in
      report_one (Filename.basename path) result;
      (match result with Refused _ -> exit 1 | _ -> ())
  | _ :: "corpus" :: dir :: rest ->
      (* `corpus <dir> [-code surface|steane|lp2]` — the same sweep against a
         different declared code, which is the only way to see which rules are
         surface-specific. *)
      let corpus_code =
        ref (match rest with "-code" :: v :: _ -> v | _ -> "surface")
      in
      (* ★ RECURSIVE.  The corpus is one folder PER EXAMPLE now
         (`FormalRV/Examples/DJ/DJ.qppm`, …), so a flat `readdir` finds nothing. *)
      let rec gather (d : string) : string list =
        Sys.readdir d |> Array.to_list |> List.sort compare
        |> List.concat_map (fun f ->
               let p = Filename.concat d f in
               if Sys.is_directory p && not (Filename.check_suffix f ".qppm") then gather p
               else if Filename.check_suffix f ".qppm" then [ p ]
               else [])
      in
      let files = gather dir in
      Printf.printf "R1 over %d .qppm artifacts in %s\n\n" (List.length files) dir;
      let ok = ref 0 and refused = ref 0 in
      List.iter
        (fun f ->
          let o = run_one ~codename:!corpus_code 3 f None in
          (match o with Refused _ -> incr refused | _ -> incr ok);
          report_one (Filename.basename f) o)
        files;
      Printf.printf "\n  %d compiled, %d refused\n" !ok !refused
  (* ★★★ `lower` — THE TWO LOWER LAYERS, WRITTEN WHERE THE EXAMPLE LIVES.

     [!!!] THIS SUBCOMMAND DID NOT EXIST, AND THAT IS WHY TEN `Examples/` FOLDERS
       HELD A `.qppm` AND NO `.qec`.  `qec`/`sys` write only where an explicit
       `-o` says, and `corpus` writes NOTHING — it reports.  So the only way an
       artifact reached disk was somebody typing its path, and the folders nobody
       typed simply stayed two layers short.  Measured 2026-09-02: R1 compiled
       28 of the 29 `.qppm` under `FormalRV/Examples/`, while 19 of them had no
       `.qec` on disk.  The gap was the DRIVER, not the rule table.

     ★ THE SIBLING PATH IS THE CONVENTION, not a table: `Examples/README.md` says
       an example owns `<name>.{prog,qppm,qec,sysprog}` in ONE folder, so the
       target is the input's own directory and basename.  Nothing to drift.

     [!!] A `*Bad*.qppm` IS A NEGATIVE CONTROL AND IS NEVER WRITTEN.  Those files
       exist to be REFUSED; emitting a `.qec` for one would turn a control into a
       fixture.  They are still compiled and their verdict is reported — a
       negative control that COMPILES is the finding, and it is loud. *)
  | _ :: "lower" :: dir :: rest ->
      let write = List.mem "--write" rest and force = List.mem "--force" rest in
      let check = List.mem "--check" rest in
      if check && write then failwith "lower: --check and --write are alternatives";
      Canon_emit.enable ();
      let d = ref 3 and codename = ref "surface" in
      let machine_path = ref None in
      let system_spec_path = ref None in
      let corpus_manifest_path = ref None in
      let rec args = function
        | "-d" :: v :: tl -> d := int_of_string v; args tl
        | "-code" :: v :: tl -> codename := v; args tl
        | "--machine" :: v :: tl -> machine_path := Some v; args tl
        | ["--machine"] -> failwith "--machine requires a file path"
        | "--system-spec" :: v :: tl -> system_spec_path := Some v; args tl
        | ["--system-spec"] -> failwith "--system-spec requires a file path"
        | "--manifest" :: v :: tl -> corpus_manifest_path := Some v; args tl
        | ["--manifest"] -> failwith "--manifest requires a file path"
        | _ :: tl -> args tl
        | [] -> ()
      in
      args rest;
      let rec gather (dd : string) : string list =
        Sys.readdir dd |> Array.to_list |> List.sort compare
        |> List.concat_map (fun f ->
               let p = Filename.concat dd f in
               if Sys.is_directory p && not (Filename.check_suffix f ".qppm") then gather p
               else if Filename.check_suffix f ".qppm" then [ p ]
               else [])
      in
      let all_files = gather dir in
      let files = match !corpus_manifest_path with
        | None -> all_files
        | Some manifest_path ->
            let manifest = Corpus_manifest.load ~root:dir ~sources:all_files manifest_path in
            let selected = Corpus_manifest.system_sources manifest all_files in
            Printf.printf "manifest: %d sources registered; %d require ordinary system lowering\n%!"
              (List.length all_files) (List.length selected);
            selected in
      let is_control f =
        if Option.is_some !corpus_manifest_path then false else
        let b = Filename.basename f in
        let rec has i =
          if i + 3 > String.length b then false
          else if String.sub b i 3 = "Bad" then true
          else has (i + 1)
        in
        has 0
      in
      (* A staging directory so a compile that later turns out to differ never
         touches the tree.  `run_one` writes through `-o`; comparing after the
         fact would mean the artifact had already been overwritten. *)
      let stage = Filename.get_temp_dir_name () in
      Printf.printf "lower: %d .qppm under %s%s\n\n%!" (List.length files) dir
        (if write then "  (--write)" else "  (dry run — pass --write)");
      let wrote = ref 0 and same = ref 0 and differs = ref 0 and refused = ref 0
      and controls = ref 0 and pending = ref 0 in
      List.iter
        (fun f ->
          let name = Filename.basename f in
          Printf.printf "CHECK %s\n%!" f;
          let base = Filename.remove_extension f in
          (* [!!] THE STAGE PATH IS KEYED ON THE FULL INPUT PATH, NOT THE BASENAME.
             `Examples/DJ/DJ.qppm` and `Examples/QParamPPM/DJ.qppm` are two
             different programs with one basename; staging both at `<tmp>/DJ.qec`
             meant that if the second one REFUSED, the first one's staged bytes were
             still sitting there and would have been installed into the second one's
             folder.  A refusal that installs the PREVIOUS artifact is the worst
             failure mode a derived file has. *)
          let key =
            String.map (fun c -> if c = '/' || c = '\\' || c = ':' then '_' else c) base
          in
          let stage_qec = Filename.concat stage ("qppmc_stage_" ^ key ^ ".qec") in
          let stage_sys = Filename.remove_extension stage_qec ^ ".sysprog" in
          let source_before = read_file f in
          (try Sys.remove stage_qec with _ -> ());
          (try Sys.remove (Filename.remove_extension stage_qec ^ ".sysprog") with _ -> ());
          match run_one ~codename:!codename ?machine_path:!machine_path
              ?system_spec_path:!system_spec_path !d f (Some stage_qec) with
          | Refused e ->
              if is_control f then begin
                incr controls;
                Printf.printf "  %-26s CONTROL REFUSED at R1\n      %s\n" name e
              end else begin
                incr refused;
                Printf.printf "  %-26s REFUSED\n      %s\n" name e
              end
          | (Program _ | Library _) as o ->
              if is_control f then begin
                incr controls;
                (* [!] A `*Bad*.qppm` IS A CONTROL FOR THE **SPEC** GATE, not for R1.
                   `PauliBadAxis` names a wrong Pauli axis - a claim about the
                   program's MEANING - and R1 lowers meaning-agnostic syntax, so "it
                   compiled" is not by itself a defect.  What WOULD be a defect is a
                   control its own gate accepts.  Reported, never written: emitting a
                   `.qec` for a control turns the control into a fixture. *)
                Printf.printf
                  "  %-26s CONTROL - compiles at R1; its gate is the spec, not R1\n" name
              end else begin
                let install (src : string) (dst : string) (what : string) =
                  try
                  if not (Sys.file_exists src) then begin
                    incr refused;
                    Printf.printf "  %-26s %s NOT PRODUCED\n" name what
                  end
                  else
                    let before = Artifact_io.read_optional dst in
                    (* the user's `spec`/`machine`/`schedule` blocks are lifted out of the
                       DESTINATION and carried into the new text, so only the DERIVED half
                       is ever compared or overwritten *)
                    let carried =
                      match before with Some b -> user_region b | None -> []
                    in
                    let fresh = splice_region carried (read_file src) in
                    (* line-wise, so a CRLF checkout is not read as a divergence *)
                    let norm t =
                      String.concat "\n"
                        (List.map
                           (fun l ->
                             let n = String.length l in
                             if n > 0 && l.[n - 1] = '\r' then String.sub l 0 (n - 1) else l)
                           (String.split_on_char '\n' t))
                    in
                    match before with
                    | Some b when norm b = norm fresh ->
                        incr same;
                        Printf.printf "  %-26s %s UNCHANGED\n" name what
                    | Some _ when not force ->
                        incr differs;
                        Printf.printf
                          "  %-26s %s DIFFERS from disk — pass --force to overwrite\n" name what
                    | _ ->
                        if write then begin
                          (match Artifact_io.replace_if_unchanged
                            ~source_path:f ~source_before ~target_path:dst
                            ~target_before:before ~contents:fresh () with
                           | () ->
                               incr wrote;
                               Printf.printf "  %-26s %s -> %s\n" name what dst
                           | exception Artifact_io.Changed _ ->
                               incr refused;
                               Printf.printf
                                 "  %-26s %s REFUSED: source or target changed during lowering\n"
                                 name what
                           | exception ((Sys_error _ | Unix.Unix_error _) as error) ->
                               incr refused;
                               Printf.printf "  %-26s %s NOT INSTALLED: %s\n"
                                 name what (Printexc.to_string error))
                        end else begin
                          incr pending;
                          Printf.printf "  %-26s %s WOULD WRITE %s\n" name what dst
                        end
                  with (Sys_error _ | Unix.Unix_error _) as error ->
                    incr refused;
                    Printf.printf "  %-26s %s NOT INSTALLED: %s\n"
                      name what (Printexc.to_string error)
                in
                install stage_qec (base ^ ".qec") ".qec    ";
                install stage_sys (base ^ ".sysprog") ".sysprog"
              end)
        files;
      Printf.printf
        "\n  %d written, %d would be written, %d unchanged, %d differ from disk, %d refused, %d controls\n"
        !wrote !pending !same !differs !refused !controls;
      if !refused <> 0 || (check && (!differs <> 0 || !pending <> 0)) then exit 1
  (* * THE NEW FRONT END: `.prog` -> `.qppm`, and its ACCEPTANCE TEST.
     [!] `--check` IS THE ONLY MEANINGFUL VERDICT.  A `.qppm` is an INPUT TO
       PROOFS, so "compiled without crashing" says nothing; what matters is
       whether the bytes equal what the Lean emitter produced.  A divergence is
       reported with its LINE NUMBER and both sides -- a diff with no location
       is not a diagnosis. *)
  | _ :: "progc" :: rest ->
      let check = List.mem "--check" rest and write = List.mem "--write" rest in
      let force = List.mem "--force" rest in
      (* `--ccz`: the optional selection rule S-CCZ, for every named unit. *)
      Progc.force_ccz := List.mem "--ccz" rest;
      Progc.force_ccx := List.mem "--ccx" rest;
      Progc.force_accx := List.mem "--accx" rest;
      Canon_emit.enable ();
      (* `--out DIR`: write each compiled unit to DIR under its artifact's basename and touch
         NOTHING under the corpus — the way to look at `--canon` output (plan §2.8, G2). *)
      let rec out_dir = function
        | "--out" :: d :: _ -> Some d
        | ["--out"] -> failwith "--out requires a directory"
        | _ :: tl -> out_dir tl
        | [] -> None in
      let out_dir = out_dir rest in
      if out_dir <> None && (check || write) then failwith "progc: --out excludes --check and --write";
      let rest = match out_dir with
        | Some d -> List.filter (fun a -> a <> d) rest
        | None -> rest in
      let names = List.filter (fun a -> not (String.length a > 1 && a.[0] = '-')) rest in
      let names = if names = [] then Progc.corpus_units else names in
      let ok = ref 0 and bad = ref 0 and refused = ref 0 in
      let norm s = List.map (Prog.replace "\r" "") (Prog.split_on "\n" s) in
      List.iter
        (fun nm ->
          match Progc.compile_unit nm with
          | exception Prog.Perr e -> incr refused; Printf.printf "  %-14s REFUSED  %s\n" nm e
          | exception Ppmc.Refuse e -> incr refused; Printf.printf "  %-14s REFUSED  %s\n" nm e
          | txt when out_dir <> None ->
              let dir = Option.get out_dir in
              let dst = Filename.concat dir (Filename.basename (Progc.dst_of nm)) in
              let oc = open_out_bin dst in
              output_string oc txt; close_out oc;
              incr ok;
              Printf.printf "  %-14s WROTE %s (%d lines)
" nm dst (List.length (norm txt) - 1)
          | txt ->
              let dst = Progc.dst_of nm in
              (* [!!!] THE ARTIFACT IS READ BEFORE ANY WRITE TOUCHES IT.  `--check --write`
                 used to write first and then compare against the file it had just written,
                 so the check was VACUOUSLY TRUE for that invocation -- and it hid a real
                 regression (`DJ.qppm` emitted with the wrong register names, unreadable
                 by its own parser, reported OK). *)
              let before = if Sys.file_exists dst then Some (Progc.read_file dst) else None in
              if write then begin
                (* [!!] NOTHING IS WRITTEN UNLESS THE COMPILER'S OWN `.qppm` READER
                   TAKES IT BACK, and takes it back with the same gadget count.
                   The Lean emitter has this rule and it is not ceremony: a
                   printer that emits text its own reader rejects produces an
                   artifact nobody can round-trip, and a gadget count alone is
                   blind to a statement dropped INSIDE a gadget -- which is
                   exactly the defect that once cost all fourteen artifacts
                   lines while every count stayed right. *)
                match Qppm_parse.parse_file txt with
                | exception Qppm_parse.Parse_error e ->
                    Printf.printf "  %-14s NOT WRITTEN - its own reader refused: %s
" nm e
                | back ->
                    let ng = List.length back.Qppm_ast.gadgets in
                    let want = List.length (Prog.split_on "
gadget " txt) - 1 in
                    if ng <> want then
                      Printf.printf "  %-14s NOT WRITTEN - gadgets %d -> %d on read-back
"
                        nm want ng
                    else
                      (* [!!!] A `--write` THAT SILENTLY OVERWRITES A DIFFERING ARTIFACT IS HOW A
                         REGRESSION SHIPS.  A `.qppm` is a PROOF INPUT; a difference is either a
                         deliberate regeneration (say `--force`) or a defect.  Measured: an
                         `anc` -> `ancilla` rename in a SHARED printer silently changed this
                         compiler's output and `--write` put it on disk. *)
                      let same = before = Some txt in
                      if same then
                        Printf.printf "  %-14s UNCHANGED %d lines
" nm (List.length (norm txt) - 1)
                      else if before <> None && not force then
                        Printf.printf
                          "  %-14s NOT WRITTEN - DIFFERS from the artifact on disk; pass --force to overwrite
" nm
                      else begin
                        Progc.write_file dst txt;
                        Printf.printf "  %-14s WROTE    %d lines -> %s
" nm
                          (List.length (norm txt) - 1) dst
                      end
              end;
              if check then
                if before = None then begin
                  incr bad;
                  Printf.printf "  %-14s NO ARTIFACT to compare (%s)\n" nm dst
                end
                else begin
                  (* [!] the shipped artifact may be CRLF (git checkout); compare
                     the LINES, so a line-ending difference is not read as a
                     compiler divergence. *)
                  let a = norm txt and b = norm (match before with Some x -> x | None -> "") in
                  if a = b then begin
                    incr ok;
                    Printf.printf "  %-14s OK       %d lines\n" nm (List.length a - 1)
                  end
                  else begin
                    incr bad;
                    let rec first i x y =
                      match (x, y) with
                      | p :: ps, q :: qs -> if p = q then first (i + 1) ps qs else Some (i, p, q)
                      | p :: _, [] -> Some (i, p, "<EOF>")
                      | [], q :: _ -> Some (i, "<EOF>", q)
                      | [], [] -> None
                    in
                    Printf.printf "  %-14s DIFFERS  %d lines vs %d\n" nm (List.length a)
                      (List.length b);
                    match first 0 a b with
                    | Some (i, x, y) ->
                        Printf.printf "        line %d\n          generated: %s\n          stored: %s\n"
                          (i + 1) x y
                    | None -> ()
                  end
              end)
        names;
      if check then begin
        Printf.printf "\n  %d line-identical, %d differ, %d refused\n" !ok !bad !refused;
        if !bad > 0 || !refused > 0 then exit 1
      end
  | _ ->
      print_string
        "qppmc progc  [--check] [--write] [--out DIR] [names...]  .prog  -> .qppm
\n         qppmc lower  <dir> [--manifest FILE] [--machine FILE] [--system-spec FILE] [--check | --write [--force]]
\n         qppmc qec    <in.qppm> [--layout FILE] [--machine FILE] [--system-spec FILE] [-d N] [-o out.qec]\n\
         machine input: --machine FILE or a complete sibling <name>.machine\n\
         system contracts: --system-spec FILE or sibling <name>.sysspec\n\
         qppmc census <in.qppm>                       source arm census\n\
         qppmc corpus <dir>                           R1 over every .qppm\n"
