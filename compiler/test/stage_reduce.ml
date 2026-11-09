(* A one-gadget program cut from a stored `.qec` stage, for tests that compile one gadget of a paper
   (test/patch_loads.ml, test/compose_interactions.ml). *)

(* the repository root above [dir]: the folder that holds [marker] *)
let rec find_root ?(marker = "FormalRV/Audit/Pinnacle/Pinnacle.qec") dir =
  if Sys.file_exists (Filename.concat dir marker) then Some dir
  else let up = Filename.dirname dir in if up = dir then None else find_root ~marker up

let contains (sub : string) (s : string) : bool =
  let n = String.length sub and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
  go 0

let starts p l = String.length l >= String.length p && String.sub l 0 (String.length p) = p

(* the stage's header, one gadget, and the program line with one call of it *)
let reduced (stage : string) (gadget : string) (call : string) : string =
  let lines = String.split_on_char '\n' stage in
  let is_unit l = starts "gadget " l || starts "program[" l in
  let rec header acc = function
    | l :: _ when is_unit l -> List.rev acc
    | l :: rest -> header (l :: acc) rest
    | [] -> List.rev acc in
  let rec body acc inside = function
    | [] -> List.rev acc
    | l :: rest when is_unit l ->
        if inside then List.rev acc
        else if starts ("gadget " ^ gadget ^ "[") l then body (l :: acc) true rest
        else body acc false rest
    | l :: rest -> body (if inside then l :: acc else acc) inside rest in
  let program = List.find (starts "program[") lines in
  String.concat "\n" (header [] lines @ body [] false lines @ [ program; "  " ^ call; "" ])
