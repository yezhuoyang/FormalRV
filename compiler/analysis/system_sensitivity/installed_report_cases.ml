(* The installed runtime reports, against the programs in the repository.

   Every report names its program by a digest, and a report made for another program is refused.  So every recorded
   digest must be the one that the tool computes now.  Then the expected attempts of AliceBob are computed again from
   its installed reports, and must be the installed table. *)
open Test_support
module Json = Yojson.Safe.Util

let fail fmt = Printf.ksprintf failwith fmt
let audits = "FormalRV/Audit"

(* The installed reports of one paper that name a program, each with the digest. *)
let reports paper =
  let directory = String.concat "/" [ audits; paper; "Resource/Reports/HierarchicalRuntime" ] in
  let files = if Sys.file_exists directory then Array.to_list (Sys.readdir directory) else [] in
  List.filter_map
    (fun file ->
      let digest report =
        match Json.member "program_md5" report with `String d -> Some (file, d) | _ -> None
      in
      if Filename.check_suffix file ".json" then
        digest (Yojson.Safe.from_file (Filename.concat directory file))
      else None)
    (List.sort compare files)

(* The number of reports whose digest is right; any other is a failure. *)
let check_digests () =
  let of_paper paper =
    List.iter
      (fun (file, recorded) ->
        let runtime =
          String.concat "/" [ audits; paper; "Resource/Runtime"; Filename.chop_suffix file ".json" ]
        in
        let spec = Runtime_spec.parse_spec (Formalrv_compile.Artifact_io.read_file (runtime ^ ".runtime")) in
        let now = Hierarchy_reports.Program_digest.of_stage spec.layer spec.program in
        if now <> recorded then fail "%s: the report names the program %s, and it is %s now" file recorded now)
      (reports paper);
    List.length (reports paper)
  in
  Array.fold_left (fun checked paper -> checked + of_paper paper) 0 (Sys.readdir audits)

(* Equal, with floating-point numbers equal to twelve digits: each system has its own exponential. *)
let rec agree path (a : Yojson.Safe.t) (b : Yojson.Safe.t) =
  match (a, b) with
  | `Float x, `Float y when Float.abs (x -. y) <= 1e-12 *. Float.abs x -> ()
  | `Assoc xs, `Assoc ys when List.map fst xs = List.map fst ys ->
      List.iter2 (fun (name, x) (_, y) -> agree (path ^ "." ^ name) x y) xs ys
  | `List xs, `List ys when List.length xs = List.length ys ->
      List.iteri (fun i (x, y) -> agree (Printf.sprintf "%s[%d]" path i) x y) (List.combine xs ys)
  | _ ->
      if a <> b then fail "%s: installed %s, now %s" path (Yojson.Safe.to_string a) (Yojson.Safe.to_string b)

let expected_attempts tool scratch =
  let resource = audits ^ "/AliceBob/Resource/" in
  let output = Filename.concat scratch "attempts.json" in
  let code, printed =
    run_program ~log:(Filename.concat scratch "log") tool
      [ "--expected-attempts"; "."; output; resource ^ "Runtime/AliceBob" ]
  in
  if code <> 0 then fail "expected attempts: exit code %d\n%s" code printed;
  let papers path = Yojson.Safe.from_file path |> Json.member "papers" in
  agree "papers"
    (papers (resource ^ "Reports/HierarchicalRuntime/AliceBob.expected_attempts.json"))
    (papers output)

let () =
  let tool = Sys.argv.(1) in
  let tool = if Filename.is_relative tool then Filename.concat (Sys.getcwd ()) tool else tool in
  with_directory (fun scratch ->
      in_repository (fun () ->
          let checked = check_digests () in
          if checked < 30 then fail "only %d installed reports name a program" checked;
          expected_attempts tool scratch;
          Printf.printf "installed reports: %d name the program they were made for\n" checked))
