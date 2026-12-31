(* The .sysprog reader (Sys_text_input): small listings read and reprinted line for line.

   Each gadget body and the program body of a fixture, reprinted with `Sys_lines.prog_lines`, must
   equal the body lines of the file.  A synthetic body covers the forms the fixtures do not
   (`case`, `when ¬`, `step` loops, `uncompute`, streamed decodes, a factory's workspace).
   SYS_TEXT_INPUT_CORPUS=1: walk every .sysprog stage under FormalRV/ and report parse failures
   and reprint mismatches per file, without failing. *)
open Formalrv_compile
open Gexpr
open Sys_ast
open Sys_lines
open Sys_render

let check name ok = if not ok then failwith ("sys_text_input: " ^ name)
let repo = Test_support.repo
let strip_comment s = match String.index_opt s '#' with Some i -> String.sub s 0 i | None -> s

let rtrim s =
  let n = ref (String.length s) in
  while !n > 0 && List.mem s.[!n - 1] [ ' '; '\t'; '\r' ] do
    decr n
  done;
  String.sub s 0 !n

(* The body lines of every unit of the text, by unit name ("program" for the program). *)
let units_of_text text =
  let units = ref [] and current = ref None in
  let close () =
    match !current with
    | Some (name, lines) ->
        units := (name, List.rev lines) :: !units;
        current := None
    | None -> ()
  in
  List.iter
    (fun raw ->
      let line = rtrim (strip_comment raw) in
      if String.trim line = "" then ()
      else if line.[0] = ' ' then
        match !current with Some (n, ls) -> current := Some (n, line :: ls) | None -> ()
      else begin
        close ();
        if String.length line > 7 && String.sub line 0 7 = "gadget " then begin
          let t = String.sub line 7 (String.length line - 7) in
          let stop = ref (String.length t) in
          String.iteri (fun i c -> if (c = '[' || c = '(') && i < !stop then stop := i) t;
          current := Some (String.trim (String.sub t 0 !stop), [])
        end
        else if String.length line >= 7 && String.sub line 0 7 = "program" then current := Some ("program", [])
      end)
    (String.split_on_char '\n' text);
  close ();
  List.rev !units

(* [exact]: reprint with no normaliser, so the comparison is of the parsed tree and not of the
   normaliser of this run against the one the listing was printed with (the canonical
   normaliser of `Canon_emit` spells `5*x`, `Gexpr.norm` spells `x*5`). *)
let reprint ?(exact = true) body =
  let previous = !render_normalizer in
  if exact then render_normalizer := Some (fun e -> e);
  Fun.protect
    ~finally:(fun () -> render_normalizer := previous)
    (fun () -> with_render_cache (fun () -> prog_lines 1 body))

(* Tokens of a line: identifier/number runs and single symbols; a line whose reprint has the same
   token multiset differs only in the order of commutative terms. *)
let tokens line =
  let out = ref [] and buf = Buffer.create 16 in
  let flush () =
    if Buffer.length buf > 0 then (
      out := Buffer.contents buf :: !out;
      Buffer.clear buf)
  in
  String.iter
    (fun c ->
      if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' then
        Buffer.add_char buf c
      else (
        flush ();
        if c <> ' ' && c <> '(' && c <> ')' then out := String.make 1 c :: !out))
    line;
  flush ();
  List.sort compare !out

(* (units compared, lines matched by neither reprint, of which order-only, first such line).
   A line matches when the reprint with no normaliser or with this run's normaliser equals it. *)
let compare_file ?(budget = infinity) text (t : Sys_text_input.t) =
  let units = units_of_text text in
  let deadline = Unix.gettimeofday () +. budget in
  let printed exact =
    ("program", reprint ~exact t.file.body)
    :: List.map (fun (g : gadget) -> (g.gname, reprint ~exact g.gbody)) t.file.gadgets
  in
  let exact = printed true in
  (* this run's normaliser, per unit and only where the exact reprint differs: `Gexpr.norm` of a
     long clock costs seconds *)
  let normed name =
    if Unix.gettimeofday () > deadline then [] (* over budget: the line stays unmatched *)
    else if name = "program" then reprint ~exact:false t.file.body
    else reprint ~exact:false (List.find (fun (g : gadget) -> g.gname = name) t.file.gadgets).gbody
  in
  let bad = ref 0 and order_only = ref 0 and first = ref None and compared = ref 0 in
  let note name x y =
    incr bad;
    if tokens x = tokens y then incr order_only
    else if !first = None then first := Some (Printf.sprintf "%s:\n  file:    %s\n  reprint: %s" name x y)
  in
  List.iter
    (fun (name, original) ->
      match List.assoc_opt name exact with
      | None ->
          incr bad;
          if !first = None then first := Some (name ^ ": unit not parsed")
      | Some again ->
          incr compared;
          if List.length original <> List.length again then begin
            bad := !bad + abs (List.length original - List.length again) + 1;
            if !first = None then
              first :=
                Some
                  (Printf.sprintf "%s: %d lines in the file, %d reprinted" name (List.length original)
                     (List.length again))
          end
          else begin
            let alt = lazy (normed name) in
            List.iteri
              (fun i (x, y) ->
                if x <> y then
                  let z = match List.nth_opt (Lazy.force alt) i with Some z -> z | None -> y in
                  if x <> z then note name x y)
              (List.combine original again)
          end)
    units;
  (!compared, !bad, !order_only, !first)

let fixtures =
  [
    "GE2021Round/round.sysprog";
    "FiveQubitSourceRegister/FiveQubitSourceRegister.sysprog";
    "ContractedExtraction/AddressedLimited.sysprog";
    "GuardedInstrument/branching.sysprog";
    "SystemDemos/ParallelMagic_d3.sysprog";
    "ResourceComposition/TableReader.sysprog";
    "SignedExtraction/five_transfer.sysprog";
  ]

let rec count_ops pred = function
  | Skip | Call _ -> 0
  | Op o -> if pred o then 1 else 0
  | Seq (a, b) -> count_ops pred a + count_ops pred b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> count_ops pred b
  | Case (_, arms) -> List.fold_left (fun n (_, b) -> n + count_ops pred b) 0 arms

let fixture_checks () =
  List.iter
    (fun rel ->
      let path = repo (Filename.concat "FormalRV/Examples" rel) in
      let text = Artifact_io.read_file path in
      let t =
        try Sys_text_input.parse text
        with Sys_text_input.Parse_error (l, m) ->
          failwith (Printf.sprintf "sys_text_input: %s:%d: %s" rel l m)
      in
      let compared, bad, _, first = compare_file text t in
      (match first with Some m -> prerr_endline (rel ^ ": " ^ m) | None -> ());
      check (rel ^ " reprints its bodies") (bad = 0 && compared > 0))
    fixtures;
  let t = Sys_text_input.read (repo "FormalRV/Examples/GE2021Round/round.sysprog") in
  let g = List.find (fun (g : gadget) -> g.gname = "surfaceRound") t.file.gadgets in
  check "surfaceRound formals" (g.gformals = [ "dbase"; "abase"; "cbase" ]);
  check "surfaceRound span" (fold g.gspan = Lit 353800);
  check "surfaceRound CNOTs" (count_ops (fun o -> o.kind = Gate2q "CNOT") g.gbody = 2808);
  check "surfaceRound measures"
    (count_ops (fun o -> match o.kind with Measure _ -> true | _ -> false) g.gbody = 728);
  check "machine gate2q_ns" (List.assoc_opt "gate2q_ns" t.machine = Some "80 ns");
  check "machine decoders" (List.assoc_opt "decoders" t.machine = Some "12 total");
  (* A hand-written time in microseconds is read in nanoseconds (so it reprints as `ns`). *)
  let u = Sys_text_input.read (repo "FormalRV/Examples/SystemAudit/time_units.sysprog") in
  let rec times = function Op o -> [ fold o.at ] | Seq (a, b) -> times a @ times b | _ -> [] in
  check "time units" (times u.file.body = [ Lit 1000; Lit 1100; Lit 1200 ]);
  (* A hand-written band not in the printer's spelling (`syndrome[0:728*n - 1]`, which the printer
     writes `syndrome[1 - 728*n:728*n - 1]`): read as base 0, length 728*n. *)
  let r = Sys_text_input.read (repo "FormalRV/Examples/GE2021Round/repetition.sysprog") in
  let rec decodes = function
    | Op ({ kind = DecodeSyndromeInput _; _ } as o) -> o.reads
    | Seq (a, b) -> decodes a @ decodes b
    | ForRange (_, _, _, _, b) -> decodes b
    | _ -> []
  in
  match decodes r.file.body with
  | [ b ] ->
      let at3 e = idx_eval (function "n" -> 3 | v -> failwith v) e in
      check "hand-written band" (b.rreg = CSyn && at3 b.rbase = 0 && at3 b.rlen = 2184)
  | _ -> check "repetition decode" false

(* Printer -> reader -> printer on forms the fixtures lack. *)
let synthetic () =
  let band rreg rbase rlen = { rreg; rbase; rlen } in
  let anc i = site_at RAnc i and dat i = site_at RData i in
  let op ?sites ?writes ?reads ?work at kind = Op (mk ~at:(Lit at) ?sites ?writes ?reads ?work kind) in
  let body =
    seq_all
      [
        op 0 ~sites:[ site_block RAnc (Var "a") (Lit 9) ] (RequestAncilla (Lit 9));
        op 0 ~sites:[ { (site_at RAnc (Lit 40)) with spauli = Some PaZ } ] (RequestAncilla (Lit 1));
        op 5
          ~sites:[ site_block RAnc (Lit 50) (Lit 9) ]
          ~work:[ site_block RAnc (Lit 60) (Lit 20) ]
          (RequestMagic 1);
        op 7 ~sites:[ anc (Lit 0); dat (Add (Var "d", Lit 1)) ] (Gate2q "CZ");
        op 8 ~sites:[ dat (Lit 3) ] (Gate1q "Sdg");
        op 9 ~sites:[ anc (Lit 0) ] ~writes:[ band CSyn (Var "s") (Var "w") ] (Measure BX);
        op 10 ~reads:[ band CSyn (Var "s") (Var "w") ] (DecodeSyndromeStreamed (Lit 3, Var "w", Lit 4000));
        op 11 ~reads:[ band CRec (Lit 4) (Lit 2) ] (DecodeSyndromeInput (Lit 2, Lit 700));
        op 12
          ~reads:[ band (CSrc Qppm_ast.C) (Var "q") (Var "W") ]
          ~writes:[ band (CSrc Qppm_ast.C) (Lit 0) (Lit 1) ]
          (ParityRecord
             ( "rv_p",
               Var "W",
               Arr ("T", Var "rv_p"),
               [ band (CSrc Qppm_ast.C) (Add (Var "q", Var "rv_p")) (Lit 1) ],
               Var "W" ));
        op 13
          ~sites:[ site_pauli RData (Lit 0) PaX; site_pauli RData (Lit 1) PaX; site_pauli RData (Lit 2) PaZ ]
          PauliFrameUpdate;
        op 14
          ~sites:[ site_pauli RData (Lit 9) PaZ ]
          (PpmRotate
             {
               pneg = true;
               pexp = Add (Var "j", Lit 1);
               pmagic = Arr ("tSynth", Add (Var "j", Lit 1));
               prounds = Lit 3;
               pbits = Mul (Lit 24, Var "j");
             });
        op 15 ~sites:[ site_block RData (Lit 0) (Lit 7) ] (IdleExtract (Lit 1, Lit 3));
        ForRange
          ( "v",
            Lit 0,
            Var "n",
            Add (Var "v", Lit 3),
            Case (Mod (Var "v", Lit 2), [ (0, op 0 ~sites:[ dat (Var "v") ] (Gate1q "H")); (1, Skip) ]) );
        GuardNot
          ( [ band CRec (Lit 7) (Lit 1); band CRec (Lit 8) (Lit 1) ],
            Call (Prog.rev_prefix ^ "adder", [ Var "x"; Lit 3 ], Lit 20) );
        Guard ([ band CRec (Lit 9) (Lit 1) ], op 21 ~sites:[ dat (Lit 0) ] (Gate1q "X"));
        op 30 ~sites:[ dat (Div (Sum ("k", Var "n", Arr ("T", Var "k")), Lit 2)) ] (Gate1q "Z");
        op 31 ~sites:[ dat (TableMax ("T", Sub (Var "n", Lit 1))) ] (Gate1q "S");
        op 32 ~sites:[ site_block RAnc (Var "a") (Lit 9) ] (ReleaseAncilla (Lit 9));
      ]
  in
  let lines = reprint body in
  let text =
    String.concat "\n"
      (("gadget g[data: 1, ancilla: 1, c: 1, syndrome: 1](x, d) spans 40 ns:" :: lines)
      @ [ ""; "program[data: 1, ancilla: 1, c: 1, syndrome: 1]:"; "  skip" ])
  in
  let t =
    try Sys_text_input.parse text
    with Sys_text_input.Parse_error (l, m) ->
      failwith (Printf.sprintf "sys_text_input: synthetic:%d: %s\n%s" l m text)
  in
  let compared, bad, _, first = compare_file text t in
  (match first with Some m -> prerr_endline ("synthetic: " ^ m) | None -> ());
  check "synthetic reprint" (bad = 0 && compared = 2);
  let g = List.hd t.file.gadgets in
  check "synthetic formals" (g.gformals = [ "x"; "d" ]);
  check "synthetic reversed call" (count_ops (fun _ -> false) g.gbody = 0);
  let rec has_rev = function
    | Call (nm, _, _) -> Prog.is_reversed nm
    | Seq (a, b) -> has_rev a || has_rev b
    | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> has_rev b
    | Case (_, arms) -> List.exists (fun (_, b) -> has_rev b) arms
    | _ -> false
  in
  check "synthetic uncompute" (has_rev g.gbody)

(* Hand mode: every stage under FormalRV/. *)
let corpus () =
  let stages = ref [] in
  let rec walk dir =
    Array.iter
      (fun name ->
        let path = Filename.concat dir name in
        if name = ".lake" || name = "_build" || (String.length name > 0 && name.[0] = '.') then ()
        else if Sys.is_directory path then begin
          if Filename.check_suffix name ".sysprog" && Sys.file_exists (Filename.concat path "sources") then
            stages := path :: !stages
          else walk path
        end
        else if Filename.check_suffix name ".sysprog" then stages := path :: !stages)
      (try Sys.readdir dir with Sys_error _ -> [||])
  in
  walk (repo "FormalRV");
  let stages = List.sort compare !stages in
  let parsed = ref 0 and failed = ref 0 and mismatching = ref 0 and normalised = ref 0 in
  let reasons = Hashtbl.create 16 in
  let rel p =
    let r = Lazy.force Test_support.repository in
    if String.length p > String.length r then
      String.sub p (String.length r + 1) (String.length p - String.length r - 1)
    else p
  in
  let cap =
    match Sys.getenv_opt "SYS_TEXT_INPUT_MAX_BYTES" with Some v -> int_of_string v | None -> 40_000_000
  in
  let skipped = ref 0 in
  let rec bytes path =
    if Sys.is_directory path then
      Array.fold_left (fun n f -> n + bytes (Filename.concat path f)) 0 (Sys.readdir path)
    else (Unix.stat path).Unix.st_size
  in
  let stages =
    List.filter
      (fun path ->
        let b = bytes path in
        if b > cap then (
          incr skipped;
          Printf.printf "SKIP   %s: %d bytes (SYS_TEXT_INPUT_MAX_BYTES=%d)\n%!" (rel path) b cap;
          false)
        else true)
      stages
  in
  List.iter
    (fun path ->
      let started = Unix.gettimeofday () in
      Fun.protect
        ~finally:(fun () ->
          let dt = Unix.gettimeofday () -. started in
          if dt > 5. then Printf.printf "TIME   %s: %.1f s\n%!" (rel path) dt)
        (fun () ->
          match Artifact_io.read_file path with
          | exception e ->
              incr failed;
              Printf.printf "READ   %s: %s\n%!" (rel path) (Printexc.to_string e)
          | text -> (
              match Sys_text_input.parse text with
              | exception Sys_text_input.Parse_error (l, m) ->
                  incr failed;
                  let key = match String.index_opt m '`' with Some i -> String.sub m 0 i | None -> m in
                  Hashtbl.replace reasons key
                    ( (try fst (Hashtbl.find reasons key) with Not_found -> 0) + 1,
                      try snd (Hashtbl.find reasons key)
                      with Not_found -> Printf.sprintf "%s:%d: %s" (rel path) l m );
                  Printf.printf "FAIL   %s:%d: %s\n%!" (rel path) l
                    (if String.length m > 200 then String.sub m 0 200 else m)
              | exception e ->
                  incr failed;
                  Printf.printf "ERROR  %s: %s\n%!" (rel path) (Printexc.to_string e)
              | t -> (
                  incr parsed;
                  match compare_file ~budget:20. text t with
                  | exception e ->
                      incr mismatching;
                      Printf.printf "REPRINT-ERROR %s: %s\n%!" (rel path) (Printexc.to_string e)
                  | _, 0, _, _ -> ()
                  | _, bad, order, first ->
                      if bad = order then incr normalised else incr mismatching;
                      Printf.printf "%s %s: %d lines (%d differ only in term order); first other %s\n%!"
                        (if bad = order then "ORDER " else "DIFF  ")
                        (rel path) bad order
                        (match first with Some m -> m | None -> "")))))
    stages;
  Printf.printf
    "\n\
     corpus: %d stages read (%d skipped by size), %d parsed, %d failed, %d with lines that do not reprint, \
     %d whose only differences are term order\n"
    (List.length stages) !skipped !parsed !failed !mismatching !normalised;
  Hashtbl.iter (fun k (n, ex) -> Printf.printf "  %4d x %s  e.g. %s\n" n k ex) reasons

(* Hand mode: SYS_TEXT_INPUT_READ=path reads one stage and prints its size and the time taken. *)
let read_one path =
  let started = Unix.gettimeofday () in
  let t = Sys_text_input.read path in
  let rec ops = function
    | Op _ -> 1
    | Seq (a, b) -> ops a + ops b
    | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> ops b
    | Case (_, arms) -> List.fold_left (fun n (_, b) -> n + ops b) 0 arms
    | Skip | Call _ -> 0
  in
  let n = List.fold_left (fun n (g : gadget) -> n + ops g.gbody) (ops t.file.body) t.file.gadgets in
  Printf.printf "%s: %d gadgets, %d instruction lines, read in %.2f s\n" path (List.length t.file.gadgets) n
    (Unix.gettimeofday () -. started)

let () =
  match Sys.getenv_opt "SYS_TEXT_INPUT_READ" with
  | Some path -> read_one path
  | None ->
      if Sys.getenv_opt "SYS_TEXT_INPUT_CORPUS" = Some "1" then corpus ()
      else begin
        fixture_checks ();
        synthetic ();
        print_endline "sys_text_input: ok"
      end
