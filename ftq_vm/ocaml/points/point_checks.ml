(* The checks of a point folder: levels 1 and 2 (machine_point.ml). *)

open Verdict_json
open Point_names
open Point_text
open Point_json
open Point_paths
open Listing_facts
open Point_files
open Verdict_facts

(* The checks that tie one point's parts together.  `stage` absent: a refused compile, or with
   `compact` a compact point (a verdict without its listing).  `facts`: the stage's, when the caller
   has read them. *)
let check_parts ?(compact = false) ?(folder = "point") ~(machine : string) ~(inputs : string)
    ~(stage : string option) ?(facts : (string list * stage) option) ~(report : (string * json) list)
    ~(vm : (string * json) list) ~(recorded : string option) ~(root : string) () : string list =
  let errors = ref [] in
  let same key want =
    if get report key <> Some (Str want) then
      add errors
        (Printf.sprintf "%s \"%s\" is %s; computed from the folder: %s" report_name key
           (shown_bare (get report key))
           want)
  in
  let machine_md5 = md5 machine and inputs_md5 = md5 inputs in
  (* What every stored verdict must satisfy, with or without its listing. *)
  let verdict_errors ~listing_md5 ~member =
    (match absolute_strings (Obj vm) "" with
    | [] -> ()
    | hidden ->
        add errors
          (Printf.sprintf "%s: absolute local path stored at %s" verdict_name (quoted_list (take 4 hidden))));
    add_all errors
      (provenance_errors vm root ~machine_md5:(Some (md5 member)) ~inputs_md5:(Some inputs_md5) ~listing_md5);
    let actual = vm_verdict vm in
    if
      actual <> validated
      && get vm "status" <> Some (Str "ERROR")
      && get vm "status" <> Some (Str "INCONCLUSIVE")
    then add errors (Printf.sprintf "%s: status %s is neither %s nor a refusal" verdict_name actual validated);
    actual
  in
  let actual =
    match stage with
    | None when not compact ->
        if
          get report "status" <> Some (Str refused)
          || match get report "message" with Some (Str _) -> false | _ -> true
        then
          add errors
            (report_name ^ ": a point without a listing needs \"status\": \"REFUSED\" and a \"message\"");
        same "machine_md5" machine_md5;
        same "point_md5" inputs_md5;
        refused
    | None ->
        (* a compact point: the verdict is kept, the listing is not; the report's md5 names the listing *)
        if get report "status" = Some (Str refused) then
          add errors (report_name ^ ": status REFUSED beside a verdict");
        same "machine_md5" machine_md5;
        same "point_md5" inputs_md5;
        let listing_md5 =
          match get report "listing_md5" with
          | Some (Str digest) -> Some digest
          | _ ->
              add errors (report_name ^ ": a point without its listing needs the listing's \"listing_md5\"");
              None
        in
        let actual = verdict_errors ~listing_md5 ~member:machine in
        if actual = validated then add_all errors (validated_errors vm (Some machine) (name folder));
        actual
    | Some stage ->
        let stage_errors, facts = match facts with Some read -> read | None -> stage_facts stage in
        add_all errors (List.map (fun e -> name stage ^ ": " ^ e) stage_errors);
        if get report "status" = Some (Str refused) then
          add errors (report_name ^ ": status REFUSED beside a listing");
        (match facts.machine with
        | Some member when member <> machine ->
            add errors
              (Printf.sprintf "%s: the machine member differs from the machine input (md5 %s against %s)"
                 (name stage) (md5 member) machine_md5)
        | _ -> ());
        same "machine_md5" machine_md5;
        same "point_md5" inputs_md5;
        Option.iter (same "listing_md5") facts.listing_md5;
        let actual =
          verdict_errors ~listing_md5:facts.listing_md5 ~member:(Option.value facts.machine ~default:machine)
        in
        (match facts.listing with
        | None -> ()
        | Some listing -> (
            let names_of = function
              | Some (Arr items) -> Some (List.sort compare (List.map (fun j -> shown_bare (Some j)) items))
              | _ -> None
            in
            let without = listing.without_spec in
            if names_of (get report "unreached") <> Some without then
              add errors
                (Printf.sprintf "%s \"unreached\" is %s; the gadgets without a spec member are %s" report_name
                   (shown_bare (get report "unreached"))
                   (quoted_list without));
            match checked_gadgets vm errors with
            | None -> ()
            | Some checked ->
                let checked = sorted_unique checked in
                List.iter
                  (fun g ->
                    if not (List.mem g listing.with_spec) then
                      add errors
                        (if List.mem g listing.gadgets then
                           Printf.sprintf
                             "gadget %s: the VM checked its contract and the folder has no spec member for it"
                             g
                         else Printf.sprintf "%s: \"contracts\" names %s, which is no gadget" verdict_name g))
                  checked;
                List.iter
                  (fun g ->
                    if not (List.mem g listing.called) then
                      add errors
                        (Printf.sprintf
                           "%s: \"contracts\" names %s, which no `call` statement of the listing reaches"
                           verdict_name g))
                  checked;
                if actual = validated then begin
                  (* a refusal stops early: its `contracts` is what ran before it *)
                  List.iter
                    (fun g ->
                      if not (List.mem g checked) then
                        add errors
                          (Printf.sprintf
                             "spec %s: the VM did not check this contract (not in \"contracts\"): a gadget \
                              has a spec member exactly when the VM checked it"
                             g))
                    (sorted_unique listing.with_spec);
                  if names_of (get vm "unreached_gadgets") <> Some without then
                    add errors
                      (Printf.sprintf
                         "%s \"unreached_gadgets\" is %s; the gadgets without a spec member are %s"
                         verdict_name
                         (shown_bare (get vm "unreached_gadgets"))
                         (quoted_list without))
                end));
        if actual = validated then add_all errors (validated_errors vm facts.machine (name stage));
        actual
  in
  (match recorded with
  | None ->
      if actual <> validated then
        add errors (Printf.sprintf "verdict %s: not %s, and no recorded verdict accepts it" actual validated)
  | Some recorded ->
      if actual <> recorded then add errors (Printf.sprintf "verdict %s, recorded %s" actual recorded));
  found errors

type parts = {
  machine_path : string;
  inputs_path : string;
  stage_path : string option; (* nothing: a refused compile *)
  stage_read : (string list * stage) option; (* the stage's facts, when finding the parts read them *)
}

(* The parts of a point folder; nothing when the entries are wrong (the error is added).
   `stage_at`: read the paper point's listing from this folder instead of the referenced one (an
   install checks the new listing before it is swapped in). *)
let point_parts ?(stage_at : string option) (folder : string) (root : string) (paper : bool) (errors : errors)
    : parts option =
  let home = paper_folder folder in
  let refuse message =
    add errors message;
    None
  in
  match containment_errors [ folder ] home with
  | _ :: _ as linked ->
      add_all errors linked;
      None
  | [] -> (
      let present = List.sort compare (Array.to_list (Sys.readdir folder)) in
      let found_parts =
        if paper then begin
          let expected =
            List.sort compare [ machine_ref; inputs_ref; listing_ref; report_name; verdict_name ]
          in
          let linked =
            if present = expected then containment_errors (List.map (fun n -> folder // n) present) home
            else []
          in
          if present <> expected then
            refuse
              (Printf.sprintf "entries %s; a paper point holds exactly %s" (quoted_list present)
                 (quoted_list expected))
          else if linked <> [] then (
            add_all errors linked;
            None)
          else begin
            let machine_path = referenced folder machine_ref root errors in
            let reference = read_object (folder // listing_ref) (ref []) in
            let stage =
              match stage_at with Some _ -> stage_at | None -> referenced folder listing_ref root errors
            in
            let stage =
              match stage with
              | Some s when not (is_stage_folder s) -> refuse (listing_ref ^ ": not a stage folder")
              | s -> s
            in
            match match stage with Some s -> containment_errors [ s ] home | None -> [] with
            | _ :: _ as linked ->
                add_all errors linked;
                None
            | [] -> (
                let stage_read = Option.map stage_facts stage in
                (match stage_read with
                | Some (_, facts) ->
                    let recorded = get reference "md5" in
                    let agree =
                      match (facts.listing_md5, recorded) with
                      | Some got, Some (Str r) -> got = r
                      | None, (None | Some Null) -> true
                      | _ -> false
                    in
                    if not agree then
                      add errors
                        (Printf.sprintf "%s: md5 of the joined listing is %s, recorded %s" listing_ref
                           (Option.value facts.listing_md5 ~default:"None")
                           (shown_bare recorded))
                | None -> ());
                match (machine_path, stage) with
                | Some machine_path, Some _ ->
                    if not (is_file machine_path) then refuse (machine_ref ^ ": not a file")
                    else Some (machine_path, stage, stage_read)
                | _ -> None)
          end
        end
        else begin
          match List.filter (fun n -> ends_with machine_suffix n && is_file (folder // n)) present with
          | [ machine ] ->
              let stem = String.sub machine 0 (String.length machine - String.length machine_suffix) in
              let stages =
                List.filter
                  (fun n -> is_stage_folder (folder // n) && Program_source.stem_of n = stem)
                  present
              in
              let compiled =
                match stages with
                | [ s ] -> Some (List.sort compare [ machine; inputs_ref; report_name; verdict_name; s ])
                | _ -> None
              in
              let compact = List.sort compare [ machine; inputs_ref; report_name; verdict_name ] in
              if
                Some present <> compiled && present <> compact
                && present <> List.sort compare [ machine; inputs_ref; report_name ]
              then
                refuse
                  (Printf.sprintf
                     "entries %s; a point holds exactly %s%s, %s, %s, and (unless the compile was refused) \
                      %s and at most one stage folder %s.<ext>"
                     (quoted_list present) stem machine_suffix inputs_ref report_name verdict_name stem)
              else begin
                match containment_errors (List.map (fun n -> folder // n) present) home with
                | _ :: _ as linked ->
                    add_all errors linked;
                    None
                | [] ->
                    Some
                      ( folder // machine,
                        (if Some present = compiled then Some (folder // List.hd stages) else None),
                        None )
              end
          | _ ->
              refuse
                (Printf.sprintf "entries %s; a point holds exactly one NAME%s" (quoted_list present)
                   machine_suffix)
        end
      in
      match found_parts with
      | None -> None
      | Some (machine_path, stage_path, stage_read) -> (
          match referenced folder inputs_ref root errors with
          | Some inputs_path when is_file inputs_path ->
              Some { machine_path; inputs_path; stage_path; stage_read }
          | _ -> refuse "the execution inputs must be a file"))

(* Every defect of the point folder `folder` (none: complete and consistent; levels 1 and 2). *)
let check_point ?(recorded : string option) ?(paper = false) ?(stage_at : string option) ~(root : string)
    (folder : string) : string list =
  if not (is_dir folder) then [ folder ^ ": no such folder" ]
  else begin
    let errors = ref [] in
    match point_parts ?stage_at folder root paper errors with
    | None -> found errors
    | Some parts ->
        let report = read_object (folder // report_name) errors in
        let compact = parts.stage_path = None && is_file (folder // verdict_name) in
        let vm =
          if parts.stage_path = None && not compact then [] else read_object (folder // verdict_name) errors
        in
        found errors
        @ check_parts ~compact ~folder:(name folder) ~machine:(read parts.machine_path)
            ~inputs:(read parts.inputs_path) ~stage:parts.stage_path ?facts:parts.stage_read ~report ~vm
            ~recorded ~root ()
  end
