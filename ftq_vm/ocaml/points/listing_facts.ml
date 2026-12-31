(* What the text of a listing says: its gadgets, its specs, and the gadgets that calls reach. *)

open Point_names
open Point_text
open Point_paths
open Machine_block

(* Where the first line `<blanks>WORD` of `block` starts, with what follows the word. *)
let indented_word (block : string) (word : string) (from : int) : (int * int) option =
  let n = String.length block in
  let rec line start =
    if start >= n then None
    else begin
      let i = ref start in
      while !i < n && (block.[!i] = ' ' || block.[!i] = '\t') do
        incr i
      done;
      if !i > start && has_at block !i word then Some (start, !i + String.length word)
      else match find_from block start '\n' with Some j -> line (j + 1) | None -> None
    end
  in
  line from

(* (name, value text) of each field of the `resource { ... }` line of a spec block, in order;
   nothing without a closed one. *)
let spec_fields (block : string) : (string * string) list option =
  let rec resource from =
    match indented_word block "resource" from with
    | None -> None
    | Some (start, after) -> (
        let open_at = skip_space block after in
        if open_at < String.length block && block.[open_at] = '{' then Some start
        else match find_from block start '\n' with Some j -> resource (j + 1) | None -> None)
  in
  match resource 0 with
  | None -> None
  | Some start ->
      Option.map
        (List.map (fun f ->
             match String.index_opt f ':' with
             | Some at -> (strip (String.sub f 0 at), strip (String.sub f (at + 1) (String.length f - at - 1)))
             | None -> (strip f, "")))
        (Option.map top_level_fields (braces (String.sub block start (String.length block - start))))

(* `<digits> <blanks> <word>` *)
let is_literal (value : string) : bool =
  let n = String.length value in
  let d = ref 0 in
  while !d < n && is_digit value.[!d] do
    incr d
  done;
  let w = skip_space value !d in
  !d > 0 && w > !d && w < n && not (String.exists is_space (String.sub value w (n - w)))

(* `<digits> .. <digits> ns` *)
let is_window (value : string) : bool =
  let n = String.length value in
  let digits i =
    let j = ref i in
    while !j < n && is_digit value.[!j] do
      incr j
    done;
    !j
  in
  let a = digits 0 in
  let dots = skip_space value a in
  let b_from = skip_space value (dots + 2) in
  let b = digits b_from in
  let unit_at = skip_space value b in
  a > 0 && has_at value dots ".." && b > b_from && unit_at > b && has_at value unit_at "ns" && unit_at + 2 = n

(* A spec is the full generated block: exactly the fields `wanted`, each a literal (`wanted`
   absent: any closed resource block, for a maintenance contract). *)
let spec_shape_errors (spec : string) (block : string) (wanted : string list option) : string list =
  match (spec_fields block, wanted) with
  | None, _ -> [ Printf.sprintf "spec %s has no closed `resource { ... }` block" spec ]
  | Some _, None -> []
  | Some fields, Some wanted ->
      let names = List.map fst fields in
      let count f = List.length (List.filter (( = ) f) names) in
      let shape =
        if List.sort compare names <> List.sort compare wanted then
          [
            Printf.sprintf "spec %s is not the generated block: lacks %s, has besides %s" spec
              (quoted_list (List.filter (fun f -> not (List.mem f names)) wanted))
              (quoted_list
                 (sorted_unique (List.filter (fun f -> (not (List.mem f wanted)) || count f > 1) names)));
          ]
        else []
      in
      shape
      @ List.filter_map
          (fun (field, value) ->
            if
              List.mem field wanted
              && not (if field = "service_window" then is_window value else is_literal value)
            then Some (Printf.sprintf "spec %s: %s is %s, not a literal" spec field (quoted value))
            else None)
          fields

(* A name as a `call` or a `round_body` gives it: up to a blank or one of ( [ : , *)
let name_at (text : string) (from : int) : (string * int) option =
  let n = String.length text in
  let j = ref from in
  while
    !j < n
    && not (is_space text.[!j] || text.[!j] = '(' || text.[!j] = '[' || text.[!j] = ':' || text.[!j] = ',')
  do
    incr j
  done;
  if !j > from then Some (String.sub text from (!j - from), !j) else None

(* The gadgets the block names in `call g(...)` and in the VM's inverse form `call uncompute
   g(...)`; a `call` that a word character, a quote or a dot precedes is none. *)
let call_names (block : string) : string list =
  let n = String.length block in
  let rec scan i found =
    if i + 4 > n then List.rev found
    else if
      has_at block i "call"
      && not (i > 0 && (is_word block.[i - 1] || block.[i - 1] = '\'' || block.[i - 1] = '.'))
    then begin
      let j = skip_space block (i + 4) in
      let callee =
        if j = i + 4 then None
        else
          let inverse =
            if has_at block j "uncompute" then
              let k = skip_space block (j + 9) in
              if k > j + 9 then name_at block k else None
            else None
          in
          match inverse with Some _ -> inverse | None -> name_at block j
      in
      match callee with Some (g, after) -> scan after (g :: found) | None -> scan (i + 1) found
    end
    else scan (i + 1) found
  in
  scan 0 []

(* The round call a maintenance contract is measured on: its lines `<blanks>round_body NAME`. *)
let round_bodies (block : string) : string list =
  let rec scan from found =
    match indented_word block "round_body" from with
    | None -> List.rev found
    | Some (start, after) -> (
        let at = skip_space block after in
        let next = match find_from block start '\n' with Some j -> j + 1 | None -> String.length block in
        match if at > after then name_at block at else None with
        | Some (g, _) -> scan next (g :: found)
        | None -> scan next found)
  in
  scan 0 []

type listing = {
  gadgets : string list; (* in the listing's order *)
  with_spec : string list; (* sorted *)
  without_spec : string list; (* sorted *)
  called : string list; (* sorted: the gadgets a chain of `call` statements reaches *)
}

(* Errors of a listing as a point's listing, and its facts.  `n_machine`: how many leading blocks
   are the machine member.  Everything is computed from the text. *)
let listing_facts (text : string) (n_machine : int) : string list * listing =
  let blocks = Program_source.blocks text in
  let kinds = List.map Program_source.head_kind blocks in
  let gadgets = List.filter_map (function Program_source.Gadget g -> Some g | _ -> None) kinds in
  let programs =
    "program" :: List.filter_map (function Program_source.Program (Some p) -> Some p | _ -> None) kinds
  in
  let specs = ref [] in
  (* name -> block, in the order of first appearance; the last block of a name *)
  let calls = Hashtbl.create 64 in
  (* a gadget -> the names its blocks call *)
  let program_calls = ref [] in
  let more table key names =
    Hashtbl.replace table key (names @ try Hashtbl.find table key with Not_found -> [])
  in
  List.iteri
    (fun at (block, kind) ->
      match kind with
      | Program_source.Spec spec when at >= n_machine ->
          specs :=
            if List.mem_assoc spec !specs then
              List.map (fun (k, b) -> if k = spec then (k, block) else (k, b)) !specs
            else !specs @ [ (spec, block) ];
          if String.starts_with ~prefix:"maintenance" spec then
            program_calls := round_bodies block @ !program_calls
      | Program_source.Gadget g | Program_source.Exit g -> more calls g (call_names block)
      | Program_source.Program _ -> program_calls := call_names block @ !program_calls
      | _ -> ())
    (List.combine blocks kinds);
  let specs = !specs in
  (* reached from the program: `via` gives the caller a name was first reached from (nothing: the program) *)
  let called = Hashtbl.create 64 and via = Hashtbl.create 64 in
  let todo = ref [ None ] in
  while !todo <> [] do
    let caller = List.hd !todo in
    todo := List.tl !todo;
    let callees =
      match caller with
      | None -> !program_calls
      | Some g -> ( try Hashtbl.find calls g with Not_found -> [])
    in
    List.iter
      (fun callee ->
        if not (Hashtbl.mem called callee) then begin
          Hashtbl.replace called callee ();
          Hashtbl.replace via callee caller;
          todo := Some callee :: !todo
        end)
      (sorted_unique callees)
  done;
  let rec chain g =
    match Hashtbl.find_opt via g with
    | Some (Some caller) -> g ^ " <- " ^ chain caller
    | Some None -> g ^ " <- <program>"
    | None -> g
  in
  let is_called g = Hashtbl.mem called g and has_spec g = List.mem_assoc g specs in
  let errors =
    List.map
      (fun callee ->
        Printf.sprintf "call of %s, which is no gadget of the listing (%s)" callee (chain callee))
      (List.filter
         (fun g -> not (List.mem g gadgets))
         (sorted_unique (Hashtbl.fold (fun g () l -> g :: l) called [])))
    @ List.filter_map
        (fun g ->
          if has_spec g && not (is_called g) then
            Some
              (Printf.sprintf
                 "spec %s: no `call` statement reaches the gadget, so no VM run can check the contract" g)
          else None)
        gadgets
    @ (if List.exists has_spec programs then [] else [ "the program has no spec" ])
    @ List.concat_map
        (fun (spec, block) ->
          if List.mem spec gadgets then spec_shape_errors spec block (Some gadget_spec)
          else if List.mem spec programs then spec_shape_errors spec block (Some program_spec)
          else if String.starts_with ~prefix:"maintenance" spec then spec_shape_errors spec block None
          else [ Printf.sprintf "spec %s names no gadget, no program and no maintenance contract" spec ])
        specs
  in
  ( errors,
    {
      gadgets;
      with_spec = List.sort compare (List.filter has_spec gadgets);
      without_spec = List.sort compare (List.filter (fun g -> not (has_spec g)) gadgets);
      called = List.sort compare (List.filter is_called gadgets);
    } )

type stage = {
  listing_md5 : string option; (* of the joined text; nothing for an unreadable folder *)
  machine : string option; (* the bytes of the machine member, in the machine layout *)
  listing : listing option; (* when the shared split rule accepts the text *)
}

let unreadable = function
  | Program_source.Bad_stage m | Sys_error m -> Some m
  | Unix.Unix_error (e, f, a) -> Some (Printf.sprintf "%s %s: %s" f a (Unix.error_message e))
  | _ -> None

(* Errors of a stage folder as a point's listing, and its facts.  The folder is read through the
   shared reader (Artifact_io, Program_source). *)
let stage_facts (stage : string) : string list * stage =
  let read_stage () =
    try Ok (Artifact_io.read_file stage, Program_source.members stage)
    with e when unreadable e <> None -> Error (Option.get (unreadable e))
  in
  match read_stage () with
  | Error m -> ([ "unreadable stage folder: " ^ m ], { listing_md5 = None; machine = None; listing = None })
  | Ok (text, _) when not (String.is_valid_utf_8 text) ->
      ( [ "unreadable stage folder: the listing is not UTF-8" ],
        { listing_md5 = None; machine = None; listing = None } )
  | Ok (text, names) ->
      let stem = Program_source.stem_of stage and ext = Program_source.suffix_of stage in
      let facts = { listing_md5 = Some (md5 text); machine = None; listing = None } in
      let errors =
        (match List.filter (fun n -> is_link (stage // n)) (names @ [ "sources" ]) with
        | [] -> []
        | linked -> [ "members that are links: " ^ quoted_list (take 5 linked) ])
        @ if String.contains text '#' then [ "the listing holds a `#`" ] else []
      in
      if Program_source.folder_layout stage <> Some Program_source.Machine then
        ( errors
          @ [
              Printf.sprintf "not in the machine layout: `sources` does not start with %s%s" stem
                machine_suffix;
            ],
          facts )
      else begin
        let facts = { facts with machine = Some (Program_source.read_member (stage // List.hd names)) } in
        match Program_source.plan ~ext ~layout:Program_source.Machine text stem with
        | exception Program_source.Bad_stage m ->
            (errors @ [ "the shared split rule refuses the text: " ^ m ], facts)
        | runs ->
            let planned = List.map fst runs in
            let members =
              if planned <> names then begin
                let rec differs = function
                  | a :: l, b :: r -> if a <> b then a else differs (l, r)
                  | _ -> "the end"
                in
                [
                  Printf.sprintf "`sources` is not the member list of the shared split rule (differs at %s)"
                    (differs (names, planned));
                ]
              end
              else
                match List.filter (fun (n, body) -> Program_source.read_member (stage // n) <> body) runs with
                | [] -> []
                | moved ->
                    [
                      "members do not hold the blocks the shared split rule gives them: "
                      ^ quoted_list (take 5 (List.map fst moved));
                    ]
            in
            let header = Option.value (List.assoc_opt (stem ^ ext) runs) ~default:"" in
            let absorbed =
              List.filter_map
                (fun b -> match Program_source.head_kind b with Program_source.Spec s -> Some s | _ -> None)
                (Program_source.blocks header)
            in
            let absorbed =
              if absorbed = [] then []
              else
                [
                  "specs stand in the header member, not beside their gadgets: "
                  ^ quoted_list (take 5 absorbed);
                ]
            in
            let n_machine =
              match runs with (_, first) :: _ -> List.length (Program_source.blocks first) | [] -> 0
            in
            let more, listing = listing_facts text n_machine in
            (errors @ members @ absorbed @ more, { facts with listing = Some listing })
      end
