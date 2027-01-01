(* A stored verdict: what it says, where it comes from, and how two runs are compared. *)

open Verdict_json
open Point_names
open Point_text
open Point_json
open Point_paths
open Machine_block
open Point_files

let vm_verdict (vm : (string * json) list) : string =
  match get vm "status" with
  | Some (Str (("ERROR" | "INCONCLUSIVE") as status)) -> (
      status ^ " "
      ^ shown_bare (get vm "code")
      (* a refusal met after a local work limit was raised (`work_limits_raised`) says so *)
      ^
      match (status, get vm "work_limits_raised") with
      | "ERROR", Some (Arr (Obj first :: _)) -> " after " ^ shown_bare (get first "code")
      | _ -> "")
  | status -> shown_bare status

(* `C:\x`, `C:/x`, `/x`, `\x` *)
let local_path (value : string) : bool =
  let n = String.length value in
  (n >= 1 && (value.[0] = '/' || value.[0] = '\\'))
  || n >= 3
     && value.[1] = ':'
     && (value.[2] = '/' || value.[2] = '\\')
     && ((value.[0] >= 'a' && value.[0] <= 'z') || (value.[0] >= 'A' && value.[0] <= 'Z'))

(* Where the JSON value holds a string that is an absolute local path. *)
let rec absolute_strings (value : json) (where : string) : string list =
  match value with
  | Str s -> if local_path s then [ where ] else []
  | Obj fields ->
      List.concat_map
        (fun (k, v) -> absolute_strings v (if where = "" then k else where ^ "." ^ k))
        (fields_of fields)
  | Arr items ->
      List.concat (List.mapi (fun i v -> absolute_strings v (Printf.sprintf "%s[%d]" where i)) items)
  | _ -> []

(* The VM's JSON text with every string that is an absolute local path replaced by the file's name
   (the top-level `"source"` by `source`, the stage folder's name).  Every other byte is kept. *)
let without_local_paths (raw : string) (source : string) : string =
  match parse_json raw with
  | exception Bad _ -> raw
  | Obj fields ->
      let top_source = get fields "source" in
      let done_source = ref false in
      let n = String.length raw in
      let out = Buffer.create n in
      (* a string of the text: from a quote to the next quote that no backslash precedes *)
      let rec close i =
        if i >= n then None
        else if raw.[i] = '"' then Some i
        else if raw.[i] = '\\' then if i + 1 < n && raw.[i + 1] <> '\n' then close (i + 2) else None
        else close (i + 1)
      in
      let i = ref 0 in
      while !i < n do
        match if raw.[!i] = '"' then close (!i + 1) else None with
        | Some last ->
            let token = String.sub raw !i (last - !i + 1) in
            (match parse_json token with
            | Str value when local_path value ->
                if top_source = Some (Str value) && not !done_source then (
                  done_source := true;
                  Buffer.add_string out (json_string source))
                else begin
                  let cut = ref (String.length value) in
                  while !cut > 0 && (value.[!cut - 1] = '/' || value.[!cut - 1] = '\\') do
                    decr cut
                  done;
                  let from = ref !cut in
                  while !from > 0 && not (value.[!from - 1] = '/' || value.[!from - 1] = '\\') do
                    decr from
                  done;
                  Buffer.add_string out (json_string (String.sub value !from (!cut - !from)))
                end
            | _ | (exception Bad _) -> Buffer.add_string out token);
            i := last + 1
        | None ->
            Buffer.add_char out raw.[!i];
            incr i
      done;
      Buffer.contents out
  | _ -> raw

(* The variables a verdict records under `provenance.environment.other` (the variables the VM
   reads that are no memory setting), as the VM writes them: `NAME=VALUE`, or `NAME=set` for a value
   that held a path. *)
let recorded_variables (vm : (string * json) list) : string list =
  match get vm "provenance" with
  | Some (Obj block) -> (
      match get (fields_of block) "environment" with
      | Some (Obj environment) -> (
          match get (fields_of environment) "other" with
          | Some (Arr items) -> List.filter_map (function Str s -> Some s | _ -> None) items
          | _ -> [])
      | _ -> [])
  | _ -> []

(* A recorded variable as name and value: the text up to the first `=`, and the rest. *)
let binding_of (recorded : string) : string * string =
  match String.index_opt recorded '=' with
  | Some at -> (String.sub recorded 0 at, String.sub recorded (at + 1) (String.length recorded - at - 1))
  | None -> (recorded, "")

(* Recorded as set to a path: the VM writes `set` for such a value, and no rerun can be given it. *)
let held_a_path (recorded : string) : bool = snd (binding_of recorded) = "set"

(* A verdict as two runs are compared: without the CPU time, without path strings (the top-level
   `source`, and every text keyed `path`), and with `provenance.environment` reduced to the
   variables a rerun is given: those of `other` that carry a value.  The memory settings change no
   verdict, and a variable recorded as `set` held a path. *)
let comparable (vm : (string * json) list) : (string * json) list =
  let given = strings (List.filter (fun v -> not (held_a_path v)) (recorded_variables vm)) in
  let vm =
    List.map
      (fun (k, v) ->
        match (k, v) with
        | "provenance", Obj block ->
            ( k,
              Obj
                (List.filter (fun (k', _) -> k' <> "environment") (fields_of block)
                @ [ ("environment", Obj [ ("other", given) ]) ]) )
        | _ -> (k, v))
      vm
  in
  let rec without_paths = function
    | Obj fields ->
        Obj
          (List.filter_map
             (fun (k, v) -> match (k, v) with "path", Str _ -> None | _ -> Some (k, without_paths v))
             (fields_of fields))
    | Arr items -> Arr (List.map without_paths items)
    | value -> value
  in
  match without_paths (Obj (List.filter (fun (k, _) -> k <> "cpu_seconds" && k <> "source") vm)) with
  | Obj fields -> fields
  | _ -> []

(* sha1 of each VM source file of the tree `root`, keyed by the provenance field that must equal it. *)
let tree_vm_sources (root : string) : (string * string) list * string list =
  List.fold_left
    (fun (hashes, errors) (key, rel) ->
      match read (root // rel) with
      | bytes -> (hashes @ [ (key, sha1 bytes) ], errors)
      | exception Sys_error _ ->
          ( hashes,
            errors
            @ [
                Printf.sprintf "%s is missing below %s: the VM that ran cannot be compared with the tree" rel
                  root;
              ] ))
    ([], []) vm_sources

let provenance_errors ?(what = verdict_name) (vm : (string * json) list) (root : string)
    ~(machine_md5 : string option) ~(inputs_md5 : string option) ~(listing_md5 : string option) : string list
    =
  match get vm "provenance" with
  | Some (Obj block) ->
      let lacks key = Printf.sprintf "%s: provenance lacks \"%s\"" what key in
      let in_tree, missing = tree_vm_sources root in
      List.filter_map
        (fun (key, want) ->
          match (get block key, want) with
          | None, _ -> Some (lacks key)
          | Some got, Some want when got <> Str want ->
              Some
                (Printf.sprintf "%s: provenance.%s is %s; computed from the folder: %s" what key
                   (shown_bare (Some got)) want)
          | _ -> None)
        [ ("listing_md5", listing_md5); ("machine_md5", machine_md5); ("inputs_md5", inputs_md5) ]
      @ List.filter_map
          (fun (key, want) ->
            match get block key with
            | None -> Some (lacks key)
            | Some got when got <> want ->
                Some
                  (Printf.sprintf "%s: provenance.%s is %s, a point needs %s" what key (json_line got)
                     (json_line want))
            | _ -> None)
          provenance_values
      @ List.map (fun m -> what ^ ": " ^ m) missing
      @ List.filter_map
          (fun (key, rel) ->
            match (get block key, List.assoc_opt key in_tree) with
            | None, _ -> Some (lacks key)
            | Some got, Some tree when got <> Str tree ->
                Some
                  (Printf.sprintf
                     "%s: provenance.%s is %s; %s of the tree is %s: the verdict is not from the VM of this \
                      tree"
                     what key (shown_bare (Some got)) rel tree)
            | _ -> None)
          vm_sources
  | _ -> [ what ^ ": no \"provenance\" block: not the output of a VM run with --require-specs" ]

(* What a RESOURCE_VALIDATED verdict must say besides its provenance. *)
let validated_errors (vm : (string * json) list) (member : string option) (stage_name : string) : string list
    =
  let errors = ref [] in
  if get vm "full_resource_validation" <> Some (Bool true) then
    add errors (verdict_name ^ ": \"full_resource_validation\" is not true");
  if get vm "inferred_gadget_specs" <> Some (Arr []) then
    add errors
      (Printf.sprintf "%s: \"inferred_gadget_specs\" is %s, not []: the VM made up a contract" verdict_name
         (json_line_opt (get vm "inferred_gadget_specs")));
  let want =
    match member with
    | None -> None
    | Some bytes when not (String.is_valid_utf_8 bytes) ->
        add errors (stage_name ^ ": machine member: not UTF-8");
        None
    | Some bytes -> (
        try Some (machine_fields bytes)
        with Not_a_machine m ->
          add errors (Printf.sprintf "%s: machine member: %s" stage_name m);
          None)
  in
  let pair (value, unit) = Printf.sprintf "(%s, %s)" value (quoted unit) in
  (match (get vm "machine", want) with
  | Some (Obj echo), Some want ->
      let echo = fields_of echo in
      List.iter
        (fun key ->
          let got = List.assoc_opt key echo and member_has = List.assoc_opt key want in
          let equal =
            match (got, member_has) with
            | Some (Obj field), Some (value, unit) ->
                (match get field "value" with Some (Num echoed) -> number_equal echoed value | _ -> false)
                && get field "unit" = Some (Str unit)
            | (None | Some Null), None -> true
            | _ -> false
          in
          if not equal then
            add errors
              (Printf.sprintf "%s: machine echo %s is %s, the machine member has %s" verdict_name key
                 (match got with
                 | Some (Obj field) ->
                     Printf.sprintf "(%s, %s)"
                       (shown_value (get field "value"))
                       (shown_value (get field "unit"))
                 | other -> shown_bare other)
                 (match member_has with Some field -> pair field | None -> "None")))
        (sorted_unique (List.map fst echo @ List.map fst want))
  | Some (Obj _), None -> ()
  | _ -> add errors (verdict_name ^ ": no \"machine\" echo"));
  (match want with
  | None -> ()
  | Some want ->
      (* a validated figure cannot exceed the machine it was validated on *)
      let reserved = match get vm "service_reservations" with Some (Obj fields) -> fields | _ -> [] in
      List.iter
        (fun (figure, got, key) ->
          match (Option.bind got whole, List.assoc_opt key want) with
          | None, _ ->
              add errors
                (Printf.sprintf "%s: \"%s\" is %s, not a number" verdict_name figure (json_line_opt got))
          | Some (false, digits), Some (limit, _) when natural_compare digits limit > 0 ->
              add errors
                (Printf.sprintf
                   "%s: \"%s\" is %s, above the machine member's %s %s: not a validated run on this machine"
                   verdict_name figure digits key limit)
          | _ -> ())
        (("peak_qubits_upper_bound", get vm "peak_qubits_upper_bound", "qubits")
        :: List.filter_map
             (fun k ->
               if List.mem_assoc k want then Some ("service_reservations." ^ k, get reserved k, k) else None)
             reservations));
  found errors

(* The gadgets whose contract check ran in the VM run: the keys of `contracts` (the VM prints one
   entry per checked gadget, with its instance count). *)
let checked_gadgets (vm : (string * json) list) (errors : errors) : string list option =
  match get vm "contracts" with
  | Some (Obj contracts) ->
      Some
        (List.filter_map
           (fun (g, entry) ->
             match entry with
             | Obj fields when Option.bind (get fields "instances") whole = Some (false, "0") -> None
             | Obj fields
               when match Option.bind (get fields "instances") whole with
                    | Some (negative, _) -> negative
                    | None -> false ->
                 None
             | _ -> Some g)
           (fields_of contracts))
  | _ ->
      add errors (verdict_name ^ ": no \"contracts\" object (the gadgets whose contract the VM checked)");
      None
