(* What every command of `lp_surgery` is asked about: a canonical lifted-product code built from its seed, and
   the options after it.  A wrong request is a [Failure] with its message. *)

type t = {
  arguments : string list;  (** the whole command line *)
  seed : Lp_canonical.seed;
  canonical : Lp_canonical.canonical;
  code : Code.block;
  symmetry : Qec_ast.code_symmetry;  (** the code's cyclic shift *)
  distance : int;
}

let value arguments option =
  let rec find = function
    | name :: value :: _ when name = option -> Some value
    | _ :: rest -> find rest
    | [] -> None
  in
  find arguments

let integers text = List.map int_of_string (List.filter (( <> ) "") (String.split_on_char ',' text))

let read ~seed arguments =
  let required option meaning =
    match value arguments option with
    | Some text -> text
    | None -> failwith (Printf.sprintf "%s %s is required" option meaning)
  in
  let seed = Lp_canonical.find_named seed in
  let pivots = Option.map integers (value arguments "--pivots") in
  let canonical =
    match Lp_canonical.canonical ?pivots seed with Ok c -> c | Error message -> failwith message
  in
  let name = required "--name" "CODE" in
  let distance = int_of_string (required "--d" "D") in
  {
    arguments;
    seed;
    canonical;
    code = Lp_canonical.block ~name ~d:distance canonical;
    symmetry = Lp_canonical.symmetry ~name:"sigma" ~code:name canonical;
    distance;
  }

let option request name = value request.arguments name
let flag request name = List.mem name request.arguments

let integer request name ~default =
  match option request name with Some text -> int_of_string text | None -> default

(** The logical labels of the canonical basis. *)
let labels request = Lp_canonical.canonical_count request.canonical

(* ---- the admission certificate ---- *)

let admitted = "admitted"

let verdict check =
  match check () with () -> admitted | exception Surgery_parts.Invalid m -> "refused: " ^ m

let check_part request part = Surgery_parts.check_part ~syms:[ request.symmetry ] [ request.code ] part

(** The certificate's verdict on a part. *)
let admit_part request part = verdict (fun () -> ignore (check_part request part))

(** The certificate's verdict on a system over [parts], which are checked once for all systems. *)
let admit_system request (parts : Qec_ast.surgery_part list) =
  let views =
    lazy (List.map (fun (p : Qec_ast.surgery_part) -> (p.Qec_ast.pname, check_part request p)) parts)
  in
  fun system -> verdict (fun () -> ignore (Surgery_system.check_system (Lazy.force views) system))
