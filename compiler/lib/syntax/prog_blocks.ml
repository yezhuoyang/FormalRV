(* prog_blocks.ml — the parts of a `.prog` file that the compiler carries as text: the `amps` and `define` tables, the
   `spec` blocks, and the declarations that open the file.  `.qppm` repeats them, so they are not parsed here. *)

open Prog_ast

let without_comment (l : string) : string = List.hd (split_on "#" l)

(** The names of the `amps` lines, and the lines of every `define`, whose body may go on in indented lines. *)
let header_tables (lines : string list) : string list * string list =
  let amps = ref [] and defines = ref [] and in_define = ref false in
  List.iter
    (fun l ->
      let l = without_comment l in
      let t = trim l in
      if starts_with "amps" l then begin
        in_define := false;
        List.iter
          (fun x -> if x <> "" && not (List.mem x !amps) then amps := !amps @ [ x ])
          (List.map trim (split_on "," (drp 4 l)))
      end
      else if starts_with "define" l then (
        in_define := true;
        defines := t :: !defines)
      else if !in_define && starts_with " " l && t <> "" then defines := ("  " ^ t) :: !defines
      else if t <> "" then in_define := false)
    lines;
  (!amps, List.rev !defines)

(** The lines of every `spec` block under the name of its unit, without its `resource` line: the compiler
    counts the resources itself. *)
let spec_blocks (lines : string list) : (string * string list) list =
  let blocks = ref [] and current = ref None and in_resource = ref false in
  let close () =
    Option.iter (fun (name, clauses) -> blocks := (name, List.rev clauses) :: !blocks) !current;
    current := None;
    in_resource := false
  in
  List.iter
    (fun l ->
      let t = trim l in
      if t = "" || starts_with "#" t then ()
      else if starts_with "spec " l && ends_with ":" t then begin
        close ();
        current := Some (trim (drp_r 1 (drp 5 t)), [])
      end
      else if starts_with " " l then
        Option.iter
          (fun (name, clauses) ->
            if starts_with "resource" t then in_resource := not (ends_with "}" t)
            else if !in_resource then in_resource := not (ends_with "}" t)
            else current := Some (name, ("  " ^ t) :: clauses))
          !current
      else close ())
    lines;
  close ();
  List.rev !blocks

let count c s = String.fold_left (fun n d -> if d = c then n + 1 else n) 0 s

(** Do the braces of [text] close? *)
let closed text = count '{' text <= count '}' text

(** The `code`, `witness` and `machine` declarations of a file, each with the comment above it and a blank
    line below.

    They belong to the program that is compiled and not to the files it uses, so [lines] is the program's own
    file. *)
let header_preamble (lines : string list) : string list =
  let starts_unit t = List.exists (fun w -> starts_with w t) [ "program["; "program "; "gadget "; "spec " ] in
  let rec declaration t rest =
    match rest with
    | l :: rest when not (closed t) -> declaration (t ^ " " ^ trim (without_comment l)) rest
    | _ -> (t, rest)
  in
  let rec go comment = function
    | [] -> []
    | l :: rest ->
        let t = trim l in
        if starts_unit t then []
        else if starts_with "#" t then go (t :: comment) rest
        else if List.exists (fun w -> starts_with w t) [ "code "; "witness "; "machine " ] then
          let t, rest = declaration t rest in
          List.rev_append comment (t :: "" :: go [] rest)
        else go [] rest
  in
  go [] lines
