(* Two builds of the resource VM give the same verdicts.

   usage: vm_equiv BASE CAND [options] [LISTING ...]

   A change to the VM that is not meant to change what it admits or reports (a speed or memory
   change, a refactoring) is checked by running the VM built before the change (BASE) and the one
   built after it (CAND) on the same listings with `--json --validate-resources` and requiring the
   same exit code and the same verdict, field by field.  Not compared: `cpu_seconds` and `source`,
   and the work counters `summary_nodes_visited`, `cached_gadget_instances`, `summary_cache_hits`,
   whose changes are counted and reported apart.

     LISTING            a listing: a file, or a stage folder (the VM reads it itself)
     --corpus ROOT      every listing under ROOT: each `*.sysprog` file and each stage folder
                        `*.sysprog/` (a folder with a `sources` file; its files are not listings),
                        outside folders whose name starts with `.` or `_build`, or is `_scratch`
     --max-mb M         leave out listings above M MiB (default 3; a stage folder: its files' sum)
     --configs A,B      which of the six configurations to run (default all):
                          default     no option
                          actual      FORMALRV_VM_ACTUAL_SERVICES=1
                          actual_abs  that, and FORMALRV_VM_ABSTRACT_TABLE_ARGS=1
                          cm          --output-records=
                          cm_actual   --output-records= and FORMALRV_VM_ACTUAL_SERVICES=1
                          progress    FORMALRV_VM_PROGRESS_EVERY=0 (the progress line at every
                                      tick: the reporter must not move a verdict)
     --args "OPTS"      further VM options for every run (for a paper listing: `--inputs FILE`)
     --ignore FIELD     a field of the verdict that is meant to differ (may be repeated): a
                        top-level field, or `A.B`, `A.B.C` for a field inside objects (a new rule
                        of `protocol_findings`, say); every use is printed in the summary
     --jobs N           pairs of runs at once (default 2)
     --timeout S        seconds for one run (default 900); a run that exceeds it fails the check

   Exit code 0 when every pair agrees, 1 when one differs or times out, 2 on a usage error.

   usage: vm_equiv --files A.json CODE_A B.json CODE_B [--ignore FIELD]

   The same comparison of two verdicts that were saved with their exit codes (a listing so large
   that its two runs cannot be held in memory together, or two runs of one build that differ in an
   environment variable): same exit code, same fields but the ones listed above. *)

open Verdict_json

(* [v] without the field that the path [rest] names inside it. *)
let rec without rest v =
  match (rest, v) with
  | [ k ], Obj fs -> Obj (List.filter (fun (name, _) -> name <> k) fs)
  | k :: rest, Obj fs ->
      Obj (List.map (fun (name, x) -> if name = k then (name, without rest x) else (name, x)) fs)
  | _ -> v

(* The fields compared: the top-level ones not in [dropped], each without the inner fields that a
   dotted entry of [dropped] names. *)
let compared_fields dropped fs =
  let paths =
    List.filter_map
      (fun d -> match String.split_on_char '.' d with _ :: _ :: _ as p -> Some p | _ -> None)
      dropped
  in
  List.filter_map
    (fun (k, v) ->
      if List.mem k dropped then None
      else Some (k, List.fold_left (fun v p -> if List.hd p = k then without (List.tl p) v else v) v paths))
    fs

let volatile = [ "cpu_seconds"; "source" ]
let work = [ "summary_nodes_visited"; "cached_gadget_instances"; "summary_cache_hits" ]

let configs =
  [
    ("default", ([], []));
    ("actual", ([ "FORMALRV_VM_ACTUAL_SERVICES=1" ], []));
    ("actual_abs", ([ "FORMALRV_VM_ACTUAL_SERVICES=1"; "FORMALRV_VM_ABSTRACT_TABLE_ARGS=1" ], []));
    ("cm", ([], [ "--output-records=" ]));
    ("cm_actual", ([ "FORMALRV_VM_ACTUAL_SERVICES=1" ], [ "--output-records=" ]));
    ("progress", ([ "FORMALRV_VM_PROGRESS_EVERY=0" ], []));
  ]

let usage () =
  prerr_endline
    "usage: vm_equiv BASE CAND [--corpus ROOT] [--max-mb M] [--configs A,B] [--args OPTS] [--ignore FIELD] \
     [--jobs N] [--timeout S] [LISTING ...]\n\
    \       vm_equiv --files A.json CODE_A B.json CODE_B [--ignore FIELD]";
  exit 2

let ends suffix s =
  String.length s >= String.length suffix
  && String.sub s (String.length s - String.length suffix) (String.length suffix) = suffix

let starts prefix s =
  String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

let size path = (Unix.stat path).Unix.st_size

(* The listings under [root], with their sizes. *)
let rec listings root acc =
  Array.fold_left
    (fun acc name ->
      let path = Filename.concat root name in
      if starts "." name || starts "_build" name || name = "_scratch" then acc
      else if Sys.is_directory path then
        if ends ".sysprog" name && Sys.file_exists (Filename.concat path "sources") then
          (path, Array.fold_left (fun n f -> n + size (Filename.concat path f)) 0 (Sys.readdir path)) :: acc
        else listings path acc
      else if ends ".sysprog" name then (path, size path) :: acc
      else acc)
    acc
    (let names = Sys.readdir root in
     Array.sort compare names;
     names)

(* The environment of a run: this process's, without the VM's diagnostic switches and with the
   configuration's variables. *)
let environment extra =
  let dropped =
    [
      "FORMALRV_VM_MEMPROF";
      "FORMALRV_VM_DIAG";
      "FORMALRV_VM_ACTUAL_SERVICES";
      "FORMALRV_VM_ABSTRACT_TABLE_ARGS";
      "FORMALRV_VM_PROGRESS_EVERY";
    ]
  in
  let keep v = not (List.exists (fun d -> starts (d ^ "=") v) dropped) in
  Array.of_list (List.filter keep (Array.to_list (Unix.environment ())) @ extra)

type run = { pid : int; out : string; err : string; started : float }

let start exe listing (env, args) extra_args serial =
  let out = Filename.temp_file (Printf.sprintf "vm_equiv_%d_" serial) ".json"
  and err = Filename.temp_file (Printf.sprintf "vm_equiv_%d_" serial) ".err" in
  let fo = Unix.openfile out [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
  and fe = Unix.openfile err [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
  let argv = Array.of_list ((exe :: listing :: "--json" :: "--validate-resources" :: args) @ extra_args) in
  let pid = Unix.create_process_env exe argv (environment env) Unix.stdin fo fe in
  Unix.close fo;
  Unix.close fe;
  { pid; out; err; started = Unix.gettimeofday () }

(* Some (exit code) when the run has ended; kills it after [timeout] seconds (code -1). *)
let poll timeout r =
  match Unix.waitpid [ Unix.WNOHANG ] r.pid with
  | 0, _ ->
      if Unix.gettimeofday () -. r.started > timeout then (
        (try Unix.kill r.pid Sys.sigkill with Unix.Unix_error _ -> ());
        (try ignore (Unix.waitpid [] r.pid) with Unix.Unix_error _ -> ());
        Some (-1))
      else None
  | _, Unix.WEXITED c -> Some c
  | _, (Unix.WSIGNALED _ | Unix.WSTOPPED _) -> Some (-2)

(* The verdict's fields without the ones that are not results; a text that is no JSON object is
   one field holding the text. *)
let fields text =
  match parse_json (String.trim text) with
  | Obj fs -> fs
  | exception Bad _ -> [ ("<output>", Str (String.trim text)) ]
  | _ -> [ ("<output>", Str (String.trim text)) ]

let rec canonical = function
  | Obj fs -> Obj (List.sort compare (List.map (fun (k, v) -> (k, canonical v)) fs))
  | Arr xs -> Arr (List.map canonical xs)
  | j -> j

(* Two saved verdicts with their exit codes, by the rule of [finish] below. *)
let saved a ca b cb rest =
  let rec more acc = function
    | "--ignore" :: v :: rest -> more (v :: acc) rest
    | [] -> acc
    | v :: _ ->
        Printf.eprintf "unknown option %s\n" v;
        usage ()
  in
  let ignored = more [] rest in
  let code v =
    match int_of_string_opt v with
    | Some n -> n
    | None ->
        Printf.eprintf "an exit code is a number, not %s\n" v;
        exit 2
  in
  let ca = code ca and cb = code cb in
  List.iter
    (fun p ->
      if not (Sys.file_exists p) then (
        Printf.eprintf "%s does not exist\n" p;
        exit 2))
    [ a; b ];
  let fa = fields (read a) and fb = fields (read b) in
  let dropped = volatile @ work @ ignored in
  let results fs =
    List.sort compare (List.map (fun (k, v) -> (k, canonical v)) (compared_fields dropped fs))
  in
  let ra, rb = (results fa, results fb) in
  let status = match List.assoc_opt "status" fa with Some (Str s) -> s | _ -> "?" in
  if ignored <> [] then Printf.printf "not compared by request: %s\n" (String.concat ", " (List.rev ignored));
  if ca <> cb || ra <> rb then (
    let keys = List.sort_uniq compare (List.map fst ra @ List.map fst rb) in
    let moved = List.filter (fun k -> List.assoc_opt k ra <> List.assoc_opt k rb) keys in
    Printf.printf "DIFF %s / %s: exit %d / %d; fields that differ: %s\n" a b ca cb
      (if moved = [] then "none" else String.concat ", " moved);
    exit 1)
  else
    Printf.printf "same: exit %d, status %s, %d fields compared; work counters %s\n" ca status
      (List.length ra)
      (if List.exists (fun k -> List.assoc_opt k fa <> List.assoc_opt k fb) work then "differ" else "equal")

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  (match args with
  | "--files" :: a :: ca :: b :: cb :: rest ->
      saved a ca b cb rest;
      exit 0
  | "--files" :: _ -> usage ()
  | _ -> ());
  let corpus = ref []
  and max_mb = ref 3
  and chosen = ref (List.map fst configs)
  and extra = ref []
  and ignored = ref []
  and jobs = ref 2
  and timeout = ref 900.0
  and plain = ref [] in
  let number flag v =
    match int_of_string_opt v with
    | Some n when n > 0 -> n
    | _ ->
        Printf.eprintf "%s needs a positive number\n" flag;
        exit 2
  in
  let rec parse = function
    | "--corpus" :: v :: rest ->
        corpus := v :: !corpus;
        parse rest
    | "--max-mb" :: v :: rest ->
        max_mb := number "--max-mb" v;
        parse rest
    | "--configs" :: v :: rest ->
        chosen := String.split_on_char ',' v;
        List.iter
          (fun c ->
            if not (List.mem_assoc c configs) then (
              Printf.eprintf "unknown configuration %s\n" c;
              exit 2))
          !chosen;
        parse rest
    | "--args" :: v :: rest ->
        extra := !extra @ List.filter (( <> ) "") (String.split_on_char ' ' v);
        parse rest
    | "--ignore" :: v :: rest ->
        ignored := v :: !ignored;
        parse rest
    | "--jobs" :: v :: rest ->
        jobs := number "--jobs" v;
        parse rest
    | "--timeout" :: v :: rest ->
        timeout := float_of_int (number "--timeout" v);
        parse rest
    | v :: _ when starts "--" v ->
        Printf.eprintf "unknown option %s\n" v;
        usage ()
    | v :: rest ->
        plain := v :: !plain;
        parse rest
    | [] -> ()
  in
  parse args;
  let base, cand, named = match List.rev !plain with b :: c :: l -> (b, c, l) | _ -> usage () in
  List.iter
    (fun p ->
      if not (Sys.file_exists p) then (
        Printf.eprintf "%s does not exist\n" p;
        exit 2))
    ((base :: cand :: named) @ !corpus);
  let all =
    List.map (fun p -> (p, 0)) named
    @ List.concat_map (fun root -> List.rev (listings root [])) (List.rev !corpus)
  in
  let kept = List.filter (fun (_, bytes) -> bytes <= !max_mb * 1024 * 1024) all in
  let cases = List.concat_map (fun (p, _) -> List.map (fun c -> (p, c)) !chosen) kept in
  Printf.printf "%d listings (%d above %d MiB left out) x %d configurations = %d pairs of runs\n%!"
    (List.length kept)
    (List.length all - List.length kept)
    !max_mb (List.length !chosen) (List.length cases);
  let dropped = volatile @ work @ !ignored in
  let same = ref 0 and differ = ref 0 and timeouts = ref 0 and work_changes = ref 0 and shown_diffs = ref 0 in
  let statuses = Hashtbl.create 8 in
  let finish (listing, config) (cb, rb) (cc, rc) =
    let fb = fields (read rb.out) and fc = fields (read rc.out) in
    List.iter
      (fun r -> List.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) [ r.out; r.err ])
      [ rb; rc ];
    let status = match List.assoc_opt "status" fb with Some (Str s) -> s | _ -> "?" in
    Hashtbl.replace statuses status (1 + Option.value ~default:0 (Hashtbl.find_opt statuses status));
    if cb = -1 || cc = -1 then (
      incr timeouts;
      Printf.printf "TIMEOUT %s [%s]%s%s\n%!" listing config
        (if cb = -1 then " base" else "")
        (if cc = -1 then " cand" else ""))
    else
      let results fs =
        List.sort compare (List.map (fun (k, v) -> (k, canonical v)) (compared_fields dropped fs))
      in
      let rb, rc = (results fb, results fc) in
      if cb <> cc || rb <> rc then (
        incr differ;
        if !shown_diffs < 20 then (
          incr shown_diffs;
          let keys = List.sort_uniq compare (List.map fst rb @ List.map fst rc) in
          let moved = List.filter (fun k -> List.assoc_opt k rb <> List.assoc_opt k rc) keys in
          Printf.printf "DIFF %s [%s]: exit %d / %d; fields that differ: %s\n%!" listing config cb cc
            (if moved = [] then "none" else String.concat ", " moved)))
      else (
        incr same;
        if List.exists (fun k -> List.assoc_opt k fb <> List.assoc_opt k fc) work then incr work_changes)
  in
  (* [jobs] pairs at once; the two runs of a pair are started together *)
  let serial = ref 0 in
  let running = ref [] and pending = ref cases in
  while !running <> [] || !pending <> [] do
    while List.length !running < !jobs && !pending <> [] do
      let ((listing, config) as case) = List.hd !pending in
      pending := List.tl !pending;
      let conf = List.assoc config configs in
      incr serial;
      let rb = start base listing conf !extra (2 * !serial)
      and rc = start cand listing conf !extra ((2 * !serial) + 1) in
      running := (case, rb, rc, ref None, ref None) :: !running
    done;
    let still =
      List.filter
        (fun (case, rb, rc, eb, ec) ->
          if !eb = None then eb := poll !timeout rb;
          if !ec = None then ec := poll !timeout rc;
          match (!eb, !ec) with
          | Some cb, Some cc ->
              finish case (cb, rb) (cc, rc);
              false
          | _ -> true)
        !running
    in
    running := still;
    if !running <> [] then Unix.sleepf 0.01
  done;
  Printf.printf "same %d  DIFF %d  timeouts %d  work-counter changes %d  base statuses: %s\n" !same !differ
    !timeouts !work_changes
    (String.concat ", "
       (List.sort compare (Hashtbl.fold (fun k n acc -> Printf.sprintf "%s %d" k n :: acc) statuses [])));
  if !ignored <> [] then
    Printf.printf "not compared by request: %s\n" (String.concat ", " (List.rev !ignored));
  if !differ > 0 || !timeouts > 0 then exit 1
