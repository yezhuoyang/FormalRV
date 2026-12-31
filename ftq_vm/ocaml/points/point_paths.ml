(* Paths: their parts, what a link leads to, and the folders a point may use. *)

open Point_names
open Point_text

let is_sep c = c = '/' || (Sys.win32 && c = '\\')

(* `a/b`; on Windows with `\` when `a` is written with `\` alone (a `\\?\` path knows no other). *)
let ( // ) (a : string) (b : string) : string =
  if a = "" then b
  else if is_sep a.[String.length a - 1] then a ^ b
  else if Sys.win32 && String.contains a '\\' && not (String.contains a '/') then a ^ "\\" ^ b
  else a ^ "/" ^ b

let name (path : string) : string = Filename.basename path
let parent (path : string) : string = Filename.dirname path
let read = Verdict_json.read
let write = Verdict_json.write
let is_dir (path : string) : bool = try Sys.is_directory path with Sys_error _ -> false

let is_file (path : string) : bool =
  try (Unix.stat path).Unix.st_kind = Unix.S_REG with Unix.Unix_error _ -> false

let ends_with (suffix : string) (text : string) : bool = String.ends_with ~suffix text

(* How much of a path is its anchor: `/`, `D:/`, `D:` (a path from the working folder of drive D),
   `//server/share/`; nothing for a path from the working folder. *)
let anchor_length (path : string) : int =
  let n = String.length path in
  if Sys.win32 && n >= 2 && path.[1] = ':' then if n >= 3 && is_sep path.[2] then 3 else 2
  else if Sys.win32 && n >= 2 && is_sep path.[0] && is_sep path.[1] then begin
    let i = ref 2 and seen = ref 0 in
    while !i < n && !seen < 2 do
      if is_sep path.[!i] then incr seen;
      if !seen < 2 then incr i
    done;
    min n (!i + 1)
  end
  else if n >= 1 && is_sep path.[0] then 1
  else 0

let pieces_of (rest : string) : string list =
  List.filter
    (fun piece -> piece <> "" && piece <> ".")
    (String.split_on_char '/'
       (if Sys.win32 then String.map (fun c -> if c = '\\' then '/' else c) rest else rest))

(* A path as written, without its `.` steps, its doubled separators and its closing separator. *)
let plain (path : string) : string =
  let n = String.length path and anchor = anchor_length path in
  let kept = Buffer.create n in
  let i = ref anchor and first = ref true in
  Buffer.add_string kept (String.sub path 0 anchor);
  while !i < n do
    let separator = ref '/' in
    while !i < n && is_sep path.[!i] do
      separator := path.[!i];
      incr i
    done;
    let start = !i in
    while !i < n && not (is_sep path.[!i]) do
      incr i
    done;
    let step = String.sub path start (!i - start) in
    if step <> "" && step <> "." then begin
      if not !first then Buffer.add_char kept !separator;
      Buffer.add_string kept step;
      first := false
    end
  done;
  if Buffer.length kept = 0 then "." else Buffer.contents kept

(* An absolute path as its anchor (`/`, `D:/`, `//server/share/`) and its steps, `.` dropped and
   `..` taken back. *)
let rec steps (path : string) : string * string list =
  let n = String.length path in
  if Sys.win32 && n >= 2 && path.[1] = ':' && not (n >= 3 && is_sep path.[2]) then begin
    (* `D:x`: from the working folder of the drive, which the system knows *)
    let drive = String.sub path 0 2 in
    let here = try Unix.realpath (drive ^ ".") with Unix.Unix_error _ -> drive ^ "/" in
    steps (here // String.sub path 2 (n - 2))
  end
  else begin
    let path = if Filename.is_relative path then Sys.getcwd () // path else path in
    let anchor = anchor_length path in
    let kept =
      List.fold_left
        (fun kept piece ->
          if piece = ".." then match kept with _ :: above -> above | [] -> [] else piece :: kept)
        []
        (pieces_of (String.sub path anchor (String.length path - anchor)))
    in
    (String.sub path 0 anchor, List.rev kept)
  end

let unsteps ((anchor, pieces) : string * string list) : string =
  if pieces = [] then if anchor = "" then "." else anchor else anchor // String.concat "/" pieces

let same_step (a : string) (b : string) : bool =
  if Sys.win32 then String.lowercase_ascii a = String.lowercase_ascii b else a = b

let same_anchor (a : string) (b : string) : bool =
  let flat s = String.map (fun c -> if c = '\\' then '/' else c) s in
  same_step (flat a) (flat b)

let same_path (a : string) (b : string) : bool =
  let anchor_a, steps_a = steps a and anchor_b, steps_b = steps b in
  same_anchor anchor_a anchor_b
  && List.length steps_a = List.length steps_b
  && List.for_all2 same_step steps_a steps_b

(* The steps of `path` below `above`, when it is strictly below. *)
let below (path : string) ~(above : string) : string list option =
  let anchor_p, steps_p = steps path and anchor_a, steps_a = steps above in
  let rec go p a =
    match (p, a) with
    | rest, [] -> if rest = [] then None else Some rest
    | x :: p, y :: a when same_step x y -> go p a
    | _ -> None
  in
  if same_anchor anchor_p anchor_a then go steps_p steps_a else None

(* The path with its links followed: the system's own answer for a path that exists; else as far as
   it exists, the rest as written. *)
let resolve (path : string) : string =
  match Unix.realpath path with
  | real -> real
  | exception Unix.Unix_error _ ->
      let anchor, pieces = steps path in
      let rec go kept rest =
        match try Some (Unix.realpath (unsteps (anchor, List.rev kept))) with Unix.Unix_error _ -> None with
        | Some real -> List.fold_left ( // ) real rest
        | None -> ( match kept with last :: above -> go above (last :: rest) | [] -> unsteps (anchor, rest))
      in
      go (List.rev pieces) []

(* On Windows a junction is a directory to lstat, and is known by where the system says the path
   leads: its last step leads into another folder, or to an entry of another name while the folder
   lists an entry that leads there too (the step written in another letter case, with a closing
   dot or by its short name is the entry itself).  A doubt is a link. *)
let leads_elsewhere (path : string) : bool =
  let step = name path in
  if step = ".." || step = "." || step = "" || anchor_length path = String.length path then false
  else
    match (Unix.realpath path, Unix.realpath (parent path)) with
    | exception Unix.Unix_error _ -> true
    | real, folder -> (
        (not (same_path (parent real) folder))
        || name real <> step
           &&
           match Sys.readdir folder with
           | exception Sys_error _ -> true
           | entries ->
               Array.exists
                 (fun entry ->
                   entry <> name real
                   && try same_path (Unix.realpath (folder // entry)) real with Unix.Unix_error _ -> false)
                 entries)

(* A symbolic link, or (Windows) a junction. *)
let is_link (path : string) : bool =
  match Unix.lstat path with
  | { Unix.st_kind = Unix.S_LNK; _ } -> true
  | _ -> Sys.win32 && leads_elsewhere (plain path)
  | exception Unix.Unix_error _ -> false

(* A folder that removing goes into: no link and no junction; on Windows one whose path leads
   exactly where it says. *)
let own_folder (path : string) : bool =
  match Unix.lstat path with
  | { Unix.st_kind = Unix.S_DIR; _ } -> (
      (not Sys.win32)
      ||
      try same_path (Unix.realpath path) (Unix.realpath (parent path) // name path)
      with Unix.Unix_error _ -> false)
  | _ | (exception Unix.Unix_error _) -> false

(* `.sysprog` of `X.sysprog`; nothing for a name that is only an extension. *)
let stage_extension (path : string) : string option =
  let base = name path in
  List.find_opt (fun ext -> String.length base > String.length ext && ends_with ext base) stage_extensions

let is_stage_folder (path : string) : bool = stage_extension path <> None && is_dir path

(* The paper's folder of a path below `<paper>/Resource/...` (by the names in the path). *)
let paper_folder (path : string) : string option =
  let anchor, pieces = steps path in
  let rec last_resource at found = function
    | [] -> found
    | piece :: rest -> last_resource (at + 1) (if same_step piece "Resource" then Some at else found) rest
  in
  Option.map (fun at -> unsteps (anchor, take at pieces)) (last_resource 0 None pieces)

(* No link or junction among `paths`, and each resolves below `home` (the paper's folder). *)
let containment_errors (paths : string list) (home : string option) : string list =
  let real_home = Option.map resolve home in
  List.filter_map
    (fun p ->
      if is_link p then Some (name p ^ ": is a link or junction; a point holds its own files")
      else
        match (home, real_home) with
        | Some home, Some real_home when below (resolve p) ~above:real_home = None ->
            Some
              (Printf.sprintf "%s: resolves outside the paper folder %s (%s)" (name p) (name home) (resolve p))
        | _ -> None)
    paths
