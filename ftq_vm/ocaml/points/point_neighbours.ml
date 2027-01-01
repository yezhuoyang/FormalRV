(* The points of one paper: each has a machine of its own, and the index states its verdict. *)

open Verdict_json
open Point_names
open Point_text
open Point_json
open Point_paths
open Machine_block
open Point_files

(* The machine input of a point folder, or nothing when it cannot be found. *)
let point_machine ?(paper = false) (folder : string) (root : string) : string option =
  try
    if paper then
      match get (read_object (folder // machine_ref) (ref [])) "path" with
      | Some (Str rel) -> Some (read (root // rel))
      | _ -> None
    else
      match
        List.filter
          (fun n -> ends_with machine_suffix n && is_file (folder // n))
          (Array.to_list (Sys.readdir folder))
      with
      | [ machine ] -> Some (read (folder // machine))
      | _ -> None
  with Sys_error _ -> None

(* A sensitivity point stands under `<paper>/Resource/Sensitivity/`, beside an installed paper
   point (`<paper>/Resource/Reports/PaperPoint`), and its machine differs from the paper point's
   and from every other point's: a point that changes nothing is no sensitivity point. *)
let neighbour_errors ?(machine : string option) (folder : string) (root : string) : string list =
  let sensitivity = parent folder in
  if name sensitivity <> "Sensitivity" || name (parent sensitivity) <> "Resource" then
    [ folder ^ ": a sensitivity point is a folder <paper>/Resource/Sensitivity/<point>" ]
  else begin
    let reports = parent sensitivity // "Reports" in
    let paper_point = reports // "PaperPoint" in
    if not (is_dir paper_point) then
      [
        Printf.sprintf
          "no paper point (PaperPoint under %s): sensitivity points are variations of an installed paper \
           point"
          reports;
      ]
    else
      match match machine with Some _ -> machine | None -> point_machine folder root with
      | None -> []
      | Some machine ->
          let mine = machine_identity machine in
          let equals other = match other with Some bytes -> machine_identity bytes = mine | None -> false in
          (if equals (point_machine ~paper:true paper_point root) then
             [ "the machine equals the paper point's: the point changes nothing" ]
           else [])
          @ List.filter_map
              (fun sibling ->
                if
                  is_dir (sensitivity // sibling)
                  && sibling <> name folder
                  && (not (String.starts_with ~prefix:"." sibling))
                  && equals (point_machine (sensitivity // sibling) root)
                then Some ("the machine equals the machine of the point " ^ sibling)
                else None)
              (if is_dir sensitivity then List.sort compare (Array.to_list (Sys.readdir sensitivity)) else [])
  end

(* The recorded verdict of each point: the rows of the first Markdown table of `readme` whose
   header has the columns `point` and `verdict` (backquotes around a cell are dropped). *)
let index_verdicts (readme : string) : (string * string) list =
  if not (is_file readme) then []
  else begin
    let cells line =
      List.map
        (fun c -> strip (strip_chars '`' (strip c)))
        (String.split_on_char '|' (strip_chars '|' (strip line)))
    in
    let is_row line =
      let line = strip line in
      line <> "" && line.[0] = '|'
    in
    let place column head =
      let rec go i = function [] -> None | c :: rest -> if c = column then Some i else go (i + 1) rest in
      go 0 head
    in
    let rec table = function
      | [] -> []
      | line :: rest -> (
          let head = if is_row line then List.map String.lowercase_ascii (cells line) else [] in
          match (place "point" head, place "verdict" head) with
          | Some point, Some verdict ->
              let rec rows found = function
                | row :: more when is_row row ->
                    let row = cells row in
                    if
                      List.length row = List.length head
                      && not (String.for_all (fun c -> c = '-' || c = ':' || c = ' ') (List.hd row))
                    then begin
                      (* a point named twice keeps its place and has its last verdict *)
                      let name = List.nth row point and stated = List.nth row verdict in
                      rows
                        (if List.mem_assoc name found then
                           List.map (fun (p, v) -> if p = name then (p, stated) else (p, v)) found
                         else found @ [ (name, stated) ])
                        more
                    end
                    else rows found more
                | _ -> found
              in
              rows [] rest
          | _ -> table rest)
    in
    table (String.split_on_char '\n' (read readme))
  end
