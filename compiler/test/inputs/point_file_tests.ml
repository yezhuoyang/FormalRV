(* The reader of `--point`: what it reads, and the line it names when it refuses. *)

open Formalrv_compile

let read text = Point_file.parse ~path:"p.inputs" text

let () =
  let entries = read "n = 4   # four bits\r\n\n# a table\nT=[1, 2]\n  tag=0a1b\n" in
  assert (
    List.map (fun (e : Point_file.entry) -> (e.name, e.value, e.at)) entries
    = [ ("n", "4", "p.inputs:1"); ("T", "[1, 2]", "p.inputs:4"); ("tag", "0a1b", "p.inputs:5") ]);
  assert (Point_file.numbers entries = [ ("n", 4) ])

let () =
  List.iter
    (fun (text, message) ->
      match read text with
      | _ -> failwith ("accepted: " ^ text)
      | exception Point_file.Invalid m -> if m <> message then failwith (m ^ ", not " ^ message))
    [
      ("n: 4", "p.inputs:1: expected NAME=VALUE, not `n: 4`");
      ("n=4\nm=", "p.inputs:2: expected NAME=VALUE, not `m=`");
      ("2n=4", "p.inputs:1: expected NAME=VALUE, not `2n=4`");
      ("n=m=4", "p.inputs:1: expected NAME=VALUE, not `n=m=4`");
      ("n=4\n\nn=5", "p.inputs:3: `n` is given twice");
    ];
  print_endline "point files: comments, tables and texts read; five malformed files refused with their line"
