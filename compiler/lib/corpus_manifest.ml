type expected = Compile | Control | Refuse of string
type stage = Qec | System | Fixture
type format = Raw | Census
type entry = { path : string; expected : expected; stage : stage; format : format }
type t = { root : string; entries : (string, entry) Hashtbl.t }

let fail message = failwith ("corpus manifest: " ^ message)
let slash s = String.map (function '\\' -> '/' | c -> c) s
let relative root path =
  let root = slash (Unix.realpath root) ^ "/" in
  let path = slash (Unix.realpath path) in
  let n = String.length root in
  if String.length path <= n || String.sub path 0 n <> root then
    fail ("source is outside the corpus: " ^ path);
  String.sub path n (String.length path - n)

let load ~root ~sources file =
  let lines = String.split_on_char '\n' (Artifact_io.read_file file)
    |> List.map (fun line ->
      let n = String.length line in
      if n > 0 && line.[n-1] = '\r' then String.sub line 0 (n-1) else line)
    |> List.filter (fun line -> line <> "" && line.[0] <> '#') in
  let rows = match lines with
    | "source\texpected\tstage\tformat\tdiagnostic" :: rows -> rows
    | _ -> fail "expected TSV header: source, expected, stage, format, diagnostic" in
  let entries = Hashtbl.create (List.length rows) in
  List.iter (fun row ->
    match String.split_on_char '\t' row with
    | [path; expected; stage; format; diagnostic] ->
      if not (Filename.check_suffix path ".qppm") || String.contains path '\\' ||
         List.exists (fun part -> part = "" || part = "." || part = "..")
           (String.split_on_char '/' path) then fail ("invalid relative source: " ^ path);
      let expected = match expected, diagnostic with
        | "compile", "" -> Compile | "control", "" -> Control
        | "refuse", prefix when String.trim prefix <> "" -> Refuse prefix
        | _ -> fail ("invalid expectation/diagnostic: " ^ path) in
      let stage = match stage with
        | "qec" -> Qec | "system" -> System | "fixture" -> Fixture
        | _ -> fail ("invalid stage: " ^ path) in
      let format = match format with
        | "raw" -> Raw | "census" -> Census
        | _ -> fail ("invalid QEC format: " ^ path) in
      if stage = System && format <> Census then
        fail ("ordinary system lowering emits the census QEC format: " ^ path);
      if expected <> Compile && stage <> Qec then
        fail ("preserved controls must use the qec stage: " ^ path);
      if Hashtbl.mem entries path then fail ("duplicate source: " ^ path);
      Hashtbl.add entries path {path; expected; stage; format}
    | _ -> fail ("expected five TSV columns: " ^ row)) rows;
  let actual = List.map (relative root) sources in
  List.iter (fun path -> if not (Hashtbl.mem entries path) then
    fail ("unregistered source: " ^ path)) actual;
  Hashtbl.iter (fun path _ -> if not (List.mem path actual) then
    fail ("registered source is missing: " ^ path)) entries;
  {root; entries}

let find manifest source = Hashtbl.find manifest.entries (relative manifest.root source)
let positive_sources manifest sources =
  List.filter (fun source -> (find manifest source).expected = Compile) sources
let system_sources manifest sources =
  List.filter (fun source -> (find manifest source).stage = System) sources
let canonical_text entry ~raw ~census = match entry.format with
  | Raw -> raw
  | Census -> raw ^ "\n" ^ census ^ "\n"
