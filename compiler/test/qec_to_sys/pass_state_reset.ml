(* A staged compile pass starts from fresh module state.

   Sysc.compile_once calls every module's `reset` first thing (Sysc.reset_pass_state), so a
   pass is a function of its arguments: the pass `local-rounds` runs after a helper keeps its routes
   is the compile `keep-routes` names, byte for byte (pass_state.ml).  That holds only while every
   counter, table and memo a module keeps at module level is restored by its `reset`.

   This test reads the sources of lib/qec_to_sys and lib/algebra, folders inside them included, and
   lib/syntax/sysc_ir.ml, and fails when a module-level `ref`, table or array is neither named in its module's `reset` nor listed
   below with the reason it is kept.

     pass_state_reset PATH...   (a folder of sources, or one source)

   A source-text rule on the module-level definitions, each a line that starts with `let` or `and` with the
   indented lines below it: a state item binds a name to `ref`, `Hashtbl.create`, `M.create`, `Array.make`,
   `Queue.create`, `Stack.create` or `Buffer.create`; `reset` is `let reset () =`.  State made another way
   (a record of refs, a lazy table) is not seen. *)

(* module-level state a pass keeps, and why *)
let kept : (string * (string * string) list) list =
  [
    ( "parameter_point.ml",
      [
        ("point", "the caller sets it before a compile");
        ("point_tables", "the caller sets it before a compile");
        ("point_texts", "the caller sets it before a compile");
      ] );
    ("checkpoints.ml", [ ("inputs", "the caller sets it before a compile") ]);
    ("expand_checks.ml", [ ("round_room", "a hook the driver assigns every pass") ]);
    ("expand_maintenance.ml", [ ("explicit_maintenance", "the caller sets it before a compile") ]);
    ( "expand_merge.ml",
      [
        ("extractor_merge", "a hook wired at start-up");
        ("extractor_extract", "a hook wired at start-up");
        ("extractor_split", "a hook wired at start-up");
      ] );
    ("expand_stmt.ml", [ ("expand_clifford_frame", "a hook wired at start-up") ]);
    ( "farkas_certificates.ml",
      [ ("cert_seen", "the certificate export writes each certificate once per process") ] );
    ( "linear_bounds.ml",
      [
        ("monus_forms", "a hook wired at start-up");
        ("gen_count", "the last generation given out: one given out after a reset is new");
      ] );
    ( "linear_facts.ml",
      [
        ( "facts_gen",
          "stamps memo entries: it never repeats (main's rule moves it on, `fact-contexts` names a context \
           by it)" );
        ("lemmas_ref", "a hook wired at start-up");
      ] );
    ("linear_terms.ml", [ ("split_ref", "a hook wired at start-up") ]);
    ("prover_facts.ml", [ ("aux_ge", "a hook wired at start-up") ]);
    ("prover_polynomials.ml", [ ("sum_bodies_equal", "a hook wired at start-up") ]);
    ( "sysc_machine.ml",
      [
        ("factory_holds", "an option flag the driver assigns every pass");
        ("factory_supply", "an option flag the driver assigns every pass");
      ] );
    ("packed_items.ml", [ ("peak_box", "a hook wired at start-up") ]);
    ("point_instances.ml", [ ("environments", "the driver assigns it before the schedule") ]);
    ("split_parities.ml", [ ("count", "the driver clears it before the rewrite") ]);
    ( "table_numbers.ml",
      [
        ("enabled", "an option flag the driver assigns every pass");
        ("largest", "an entry is used only for the very array it was made from");
      ] );
  ]

let starts_with p s = String.starts_with ~prefix:p s

(* the module-level definitions of a source text, each on one line *)
let definitions (src : string) : string list =
  let close open_ = String.concat " " (List.rev open_) in
  let rec go acc open_ = function
    | [] -> List.rev (close open_ :: acc)
    | line :: rest when starts_with " " line -> go acc (String.trim line :: open_) rest
    | line :: rest -> go (close open_ :: acc) [ line ] rest
  in
  List.filter
    (fun d -> starts_with "let " d || starts_with "and " d)
    (go [] [] (String.split_on_char '\n' src))

let state =
  Str.regexp
    ("\\(let\\|and\\)[ ]+\\([a-zA-Z_0-9']+\\)\\([ ]*:[^=]*\\)?[ ]*=[ ]*"
   ^ "\\(ref\\b\\|[A-Z][A-Za-z_.]*\\.create\\b\\|Array\\.make\\b\\)")

(* the state items of a source text, in order *)
let items (src : string) : string list =
  List.filter_map
    (fun d -> if Str.string_match state d 0 then Some (Str.matched_group 2 d) else None)
    (definitions src)

let reset_body (src : string) : string =
  let opening = "let reset () =" in
  match List.find_opt (starts_with opening) (definitions src) with
  | Some d -> String.sub d (String.length opening) (String.length d - String.length opening)
  | None -> ""

let word c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''

(* [name] as a whole identifier, not a field or a module member's suffix *)
let mentions (body : string) (name : string) : bool =
  let n = String.length name and m = String.length body in
  let rec go i =
    i + n <= m
    && (String.sub body i n = name
        && (i = 0 || not (word body.[i - 1] || body.[i - 1] = '.'))
        && (i + n = m || not (word body.[i + n]))
       || go (i + 1))
  in
  go 0

(* (items, the items `reset` does not restore, the kept names that are not items) *)
let judge ~(kept : (string * string) list) (file : string) (src : string) : int * string list * string list =
  let names = items src and body = reset_body src in
  ( List.length names,
    List.filter_map
      (fun n ->
        if mentions body n || List.mem_assoc n kept then None
        else Some (Printf.sprintf "%s: `%s` is module-level state that `reset` does not restore" file n))
      names,
    List.filter_map
      (fun (n, _) ->
        if List.mem n names then None
        else
          Some (Printf.sprintf "%s: `%s` is listed as kept but is not module-level state of the file" file n))
      kept )

let read (path : string) : string =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  Str.global_replace (Str.regexp "\r\n") "\n" s

let () =
  (* controls: the rule on a small text *)
  let text =
    String.concat "\n"
      [
        "let a = ref 0";
        "let b : (string, int) Hashtbl.t = Hashtbl.create 8";
        "let c = ref []";
        "and d =";
        "  Queue.create ()";
        "let e = Array.make 4 0";
        "let f x = ref x";
        "  let g = ref 0 in";
        "let h = M.ref_of 0";
        "let seen = IS.create 16";
        "let reset () =";
        "  a := 0;";
        "  Hashtbl.reset b;";
        "  c := [];";
        "  Array.fill e 0 4 0;";
        "  M.seen := ()";
        "";
        "let after = ref 1";
      ]
  in
  let fail m =
    Printf.printf "FAIL pass state reset: %s\n" m;
    exit 1
  in
  if items text <> [ "a"; "b"; "c"; "d"; "e"; "seen"; "after" ] then
    fail ("the items of the control text are " ^ String.concat "," (items text));
  let n, missing, stale =
    judge ~kept:[ ("after", "kept for the control"); ("zz", "not an item") ] "control.ml" text
  in
  if n <> 7 then fail "the control text has seven items";
  if
    missing
    <> [
         "control.ml: `d` is module-level state that `reset` does not restore";
         "control.ml: `seen` is module-level state that `reset` does not restore";
       ]
  then
    fail
      ("an item left out of `reset` is reported, and `M.seen` is not `seen`: " ^ String.concat " | " missing);
  if stale <> [ "control.ml: `zz` is listed as kept but is not module-level state of the file" ] then
    fail "a kept name that is no item is reported";
  if judge ~kept:[] "short.ml" "let a = ref 0\nlet reset () = a := 0\n" <> (1, [], []) then
    fail "a `reset` on one line restores its item";
  (* the compiler's modules *)
  let paths =
    match Array.to_list Sys.argv with
    | _ :: (_ :: _ as paths) -> paths
    | _ ->
        prerr_endline "usage: pass_state_reset PATH...";
        exit 2
  in
  let where = String.concat ", " paths in
  (* (file name, path), by file name *)
  let rec sources path =
    if Sys.is_directory path then
      List.concat_map (fun f -> sources (Filename.concat path f)) (Array.to_list (Sys.readdir path))
    else if Filename.check_suffix path ".ml" then [ (Filename.basename path, path) ]
    else []
  in
  let files = List.sort compare (List.concat_map sources paths) in
  if files = [] then fail ("no .ml file in " ^ where);
  let total = ref 0 and missing = ref [] and stale = ref [] in
  List.iter
    (fun (f, path) ->
      let n, m, s = judge ~kept:(Option.value ~default:[] (List.assoc_opt f kept)) f (read path) in
      total := !total + n;
      missing := !missing @ m;
      stale := !stale @ s)
    files;
  List.iter
    (fun (f, _) ->
      if not (List.mem_assoc f files) then
        stale := !stale @ [ Printf.sprintf "%s: a file with kept items that is not in %s" f where ])
    kept;
  List.iter print_endline (!missing @ !stale);
  Printf.printf "pass state: %d module-level state items in %d files, %d not reset, %d stale entries\n" !total
    (List.length files) (List.length !missing) (List.length !stale);
  if !missing <> [] || !stale <> [] then exit 1
