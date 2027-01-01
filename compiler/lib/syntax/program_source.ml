(** Program stages as source folders.

    A stage `NAME.<ext>` (`.prog`, `.qppm`, `.qec`, `.sysprog`) may be a folder holding the stage's top-level
    blocks in several files and a build list `sources`; the stage's text is the listed files joined in order.
    - `NAME.<ext>`: the header, the shared declarations (with the `spec` blocks that stand among them);
    - `<gadget>.<ext>` one gadget's implementation (with its `exit` block), `<gadget>.spec.<ext>` its
      specification;
    - `main.<ext>` the main program (with the declarations after it), `main.spec.<ext>` its specification.
      Layout [Machine] (opt-in per folder): the text starts with its `machine` block, and that block with the
      `spec` blocks directly after it is the first member, `NAME.machine`; the rest follows the rule above. A
      folder whose `sources` starts with `NAME.machine` has this layout and keeps it when rewritten. The split
      never reorders: the join is byte-identical to the single-file text. `plan` is the same rule as
      `scripts/program_sources.py`, which the corpus check compares against it. *)

exception Bad_stage of string

let suffixes = [ ".prog"; ".qppm"; ".qec"; ".sysprog" ]
let is_stage path = List.exists (Filename.check_suffix path) suffixes
let suffix_of path = List.find (Filename.check_suffix path) suffixes
let is_folder path = try Sys.is_directory path with Sys_error _ -> false

(** The member files of a stage folder, in build order. *)
let members dir =
  let listed = Filename.concat dir "sources" in
  if not (Sys.file_exists listed) then
    raise (Bad_stage (dir ^ ": a stage folder needs a `sources` build list"));
  let channel = open_in_bin listed in
  let text =
    Fun.protect
      ~finally:(fun () -> close_in_noerr channel)
      (fun () -> really_input_string channel (in_channel_length channel))
  in
  let names = String.split_on_char '\n' text |> List.map String.trim |> List.filter (( <> ) "") in
  let present = Sys.readdir dir |> Array.to_list |> List.filter (( <> ) "sources") in
  let missing = List.filter (fun n -> not (List.mem n present)) names in
  let unlisted = List.filter (fun n -> not (List.mem n names)) present in
  if missing <> [] || unlisted <> [] then
    raise
      (Bad_stage
         (Printf.sprintf "%s: missing [%s], not in sources [%s]" dir (String.concat ", " missing)
            (String.concat ", " unlisted)));
  names

let read_member path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in_noerr channel)
    (fun () -> really_input_string channel (in_channel_length channel))

(** The stage's text: a folder's listed members joined in order. *)
let join dir = String.concat "" (List.map (fun n -> read_member (Filename.concat dir n)) (members dir))

(* The split plan *)

(** Top-level blocks: a line in column 0 and every following line that is indented or empty. *)
let blocks text =
  let n = String.length text in
  let starts_block i = i < n && not (List.mem text.[i] [ ' '; '\t'; '\n'; '\r' ]) in
  let cuts = ref [ 0 ] in
  let i = ref 0 in
  while !i < n do
    match String.index_from_opt text !i '\n' with
    | Some j ->
        i := j + 1;
        if starts_block !i then cuts := !i :: !cuts
    | None -> i := n
  done;
  let cuts = List.rev !cuts in
  let rec pieces = function
    | a :: (b :: _ as rest) -> String.sub text a (b - a) :: pieces rest
    | [ a ] -> if a < n then [ String.sub text a (n - a) ] else []
    | [] -> []
  in
  match pieces cuts with [] when n > 0 -> [ text ] | l -> l

let is_space c = List.mem c [ ' '; '\t'; '\n'; '\r'; '\011'; '\012' ]

let is_word c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || Char.code c >= 128

(** `keyword ws+ NAME` where NAME runs until whitespace or a stop character; with [colon], then `ws* :`. *)
let keyword_name head keyword ~stops ~colon =
  let n = String.length head and k = String.length keyword in
  if n <= k || String.sub head 0 k <> keyword || not (is_space head.[k]) then None
  else
    let i = ref k in
    while !i < n && is_space head.[!i] do
      incr i
    done;
    let s = !i in
    while !i < n && (not (is_space head.[!i])) && not (List.mem head.[!i] stops) do
      incr i
    done;
    if !i = s then None
    else
      let name = String.sub head s (!i - s) in
      if not colon then Some name
      else begin
        while !i < n && is_space head.[!i] do
          incr i
        done;
        if !i < n && head.[!i] = ':' then Some name else None
      end

type kind = Gadget of string | Exit of string | Spec of string | Program of string option | Decl

let head_kind block =
  let head = match String.index_opt block '\n' with Some j -> String.sub block 0 j | None -> block in
  match keyword_name head "gadget" ~stops:[ '['; '('; ':' ] ~colon:false with
  | Some g -> Gadget g
  | None -> (
      match keyword_name head "exit" ~stops:[ ':' ] ~colon:true with
      | Some g -> Exit g
      | None -> (
          match keyword_name head "spec" ~stops:[ ':' ] ~colon:true with
          | Some g -> Spec g
          | None ->
              let n = String.length head in
              if n >= 7 && String.sub head 0 7 = "program" && (n = 7 || not (is_word head.[7])) then begin
                let i = ref 7 in
                while !i < n && is_space head.[!i] do
                  incr i
                done;
                let s = !i in
                if
                  !i < n
                  &&
                  let c = head.[!i] in
                  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
                then begin
                  while !i < n && (is_word head.[!i] || head.[!i] = '\'') do
                    incr i
                  done;
                  Program (Some (String.sub head s (!i - s)))
                end
                else Program None
              end
              else Decl))

let safe name = String.map (fun c -> if String.contains "\\/:*?\"<>|" c then '_' else c) name

(* A member's base name: a name over 64 characters (a gadget cloned by value names its arguments) is cut
   to its first 40 and the first 12 hex digits of its MD5, so that paths stay within the platform's limit;
   the member's text still names the gadget in full.  scripts/program_sources.py applies the same rule. *)
let member_base name =
  let s = safe name in
  if String.length s <= 64 then s
  else String.sub s 0 40 ^ "__" ^ String.sub (Digest.to_hex (Digest.string s)) 0 12

type layout = Machine

let machine_suffix = ".machine"

(** Layout [Machine]: how many leading blocks form the member `NAME.machine`, namely the machine block and the
    `spec` blocks directly after it. [Bad_stage] for a text that does not start with a complete machine block,
    and for a spec there that names a gadget or the program (that spec belongs beside its gadget). *)
let machine_blocks bs kinds programs gadgets =
  let len = Array.length bs in
  let count c s =
    let n = ref 0 in
    String.iter (fun d -> if d = c then incr n) s;
    !n
  in
  let starts =
    len > 0
    && String.length bs.(0) > 7
    && String.sub bs.(0) 0 7 = "machine"
    && (is_space bs.(0).[7] || bs.(0).[7] = '{')
  in
  if not starts then raise (Bad_stage "layout machine: the text does not start with a machine block");
  if count '{' bs.(0) <> count '}' bs.(0) then
    raise (Bad_stage "layout machine: the machine block does not close in its own block");
  let n = ref 1 in
  let more = ref true in
  while !more && !n < len do
    match kinds.(!n) with
    | Spec s ->
        if List.mem s programs || List.mem s gadgets then
          raise
            (Bad_stage
               ("layout machine: spec " ^ s
              ^ " directly after the machine block names a gadget or the program"));
        incr n
    | _ -> more := false
  done;
  !n

(** A writer may drop comments (Artifact_io does); the machine member must stay byte-equal to the machine
    input, so a text with a `#` is refused in this layout by every writer, with this message. *)
let comment_in_machine_layout = "layout machine: the text holds a `#`; a stage in this layout has no comments"

let refuse_comment text = if String.contains text '#' then raise (Bad_stage comment_in_machine_layout)

(** (member file name, contents) in build order; [Bad_stage] rather than reorder. A file name is the member's
    base name followed by [ext] (the stage's extension; without it, the base names). Without [layout] the
    plain rule; [Machine] also makes the leading machine block and the specs directly after it the member
    `<stem>.machine` ([machine_blocks]), and needs [ext]. *)
let plan ?(ext = "") ?layout text stem =
  if layout = Some Machine && ext = "" then
    raise (Bad_stage "layout machine: the stage extension is needed to name the members");
  if layout = Some Machine then refuse_comment text;
  let bs = Array.of_list (blocks text) in
  let kinds = Array.map head_kind bs in
  let len = Array.length bs in
  let programs =
    "program" :: (Array.to_list kinds |> List.filter_map (function Program (Some p) -> Some p | _ -> None))
  in
  let gadgets = Array.to_list kinds |> List.filter_map (function Gadget g -> Some g | _ -> None) in
  let n_machine = match layout with Some Machine -> machine_blocks bs kinds programs gadgets | None -> 0 in
  let last_gadget = ref (-1) and first_program = ref len in
  Array.iteri
    (fun i k ->
      match k with
      | Gadget _ | Exit _ -> last_gadget := i
      | Program _ -> if i < !first_program then first_program := i
      | _ -> ())
    kinds;
  let owner =
    Array.mapi
      (fun i k ->
        match k with
        | Gadget g | Exit g -> "G:" ^ g
        | Program _ -> "MAIN"
        | Spec s -> "S:" ^ if List.mem s programs && not (List.mem s gadgets) then "main" else s
        | Decl -> if i > !last_gadget && (!last_gadget >= 0 || i > !first_program) then "MAIN" else "HEADER")
      kinds
  in
  for i = 0 to n_machine - 1 do
    owner.(i) <- "MACHINE"
  done;
  let heads = List.filter (fun i -> owner.(i) = "HEADER") (List.init len Fun.id) in
  (match heads with
  | first :: _ ->
      let last = List.fold_left max first heads in
      for i = first to last - 1 do
        if String.length owner.(i) > 2 && String.sub owner.(i) 0 2 = "S:" then owner.(i) <- "HEADER"
      done
  | [] -> ());
  let tail s = String.sub s 2 (String.length s - 2) in
  let names =
    Array.map
      (fun o ->
        if o = "HEADER" then stem ^ ext
        else if o = "MACHINE" then stem ^ machine_suffix
        else if o = "MAIN" then "main" ^ ext
        else if String.sub o 0 2 = "G:" then
          let g = member_base (tail o) in
          (if List.mem g [ stem; "main"; "sources" ] then g ^ ".gadget" else g) ^ ext
        else member_base (tail o) ^ ".spec" ^ ext)
      owner
  in
  let runs = ref [] in
  Array.iteri
    (fun i b ->
      match !runs with
      | (name, parts) :: rest when name = names.(i) -> runs := (name, b :: parts) :: rest
      | _ -> runs := (names.(i), [ b ]) :: !runs)
    bs;
  let runs = List.rev_map (fun (name, parts) -> (name, String.concat "" (List.rev parts))) !runs in
  let order = List.map fst runs in
  let rec dups = function [] -> [] | x :: r -> if List.mem x r then x :: dups r else dups r in
  (match dups order with
  | [] -> ()
  | d -> raise (Bad_stage ("groups not contiguous: " ^ String.concat ", " d)));
  let lower = List.map String.lowercase_ascii order in
  if List.length (List.sort_uniq compare lower) <> List.length lower then
    raise (Bad_stage "two members differ only in letter case");
  if String.concat "" (List.map snd runs) <> text then
    raise (Bad_stage "the split does not reproduce the text");
  runs

let stem_of path =
  let base = Filename.basename path in
  String.sub base 0 (String.length base - String.length (suffix_of path))

(** The layout of the stage folder [dir]: [Some Machine] when its build list starts with `NAME.machine`. *)
let folder_layout dir =
  let listed = Filename.concat dir "sources" in
  if not (is_stage dir && is_folder dir && Sys.file_exists listed) then None
  else
    let first =
      read_member listed |> String.split_on_char '\n' |> List.map String.trim |> List.find_opt (( <> ) "")
    in
    if first = Some (stem_of dir ^ machine_suffix) then Some Machine else None

(** Write [text] as the stage folder [dir] (which must not exist). [stage] (default [dir]) is the stage's
    path, which names the header and the extension: a folder staged beside its target is written for the
    target's name. [layout]: see [plan]. *)
let write_folder ?stage ?layout dir text =
  let stage = Option.value stage ~default:dir in
  let ext = suffix_of stage in
  let runs = plan ~ext ?layout text (stem_of stage) in
  Unix.mkdir dir 0o755;
  let put name contents =
    let channel = open_out_bin (Filename.concat dir name) in
    Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () -> output_string channel contents)
  in
  List.iter (fun (name, body) -> put name body) runs;
  put "sources" (String.concat "" (List.map (fun (name, _) -> name ^ "\n") runs));
  if join dir <> text then raise (Bad_stage (dir ^ ": the written folder does not join back"))

let rec remove_tree path =
  if is_folder path then begin
    Array.iter (fun n -> remove_tree (Filename.concat path n)) (Sys.readdir path);
    Unix.rmdir path
  end
  else try Sys.remove path with Sys_error _ -> ()
