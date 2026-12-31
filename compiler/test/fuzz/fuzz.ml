(* Random programs through the compiler (`Comparison`).

     fuzz [--seed N] [--count N] [--show]

   A program that fails is made smaller while it fails in the same way, and printed with its seed. *)
open Comparison

(* Two failures are the same if they are of the same kind and their messages differ in names and numbers only. *)
let kind failure =
  let letters m =
    String.concat " "
      (List.filter (fun w -> String.length w > 3 && not (String.contains w '`')) (String.split_on_char ' ' m))
  in
  match failure with
  | Refused m -> "refused: " ^ letters m
  | Different m -> "different: " ^ m
  | Crashed m -> "crashed: " ^ letters m

let attempt seed (p : Prog_model.t) : failure option =
  try
    failure ~seed ~params:p.params ~width:(p.wires.value p.params) ~steps:(Prog_model.unroll p)
      (Prog_model.to_string p)
  with
  | Prog_model.Invalid _ as invalid -> raise invalid
  | error -> Some (Crashed (Printexc.to_string error))

(** [None] if the program is compiled correctly, and otherwise the failure with the program that shows it. The
    compiler may refuse a statement that is wrong at every size although the program never reaches it, but not
    what is left without such statements. *)
let check seed (p : Prog_model.t) : (failure * Prog_model.t) option =
  let shown p = Option.map (fun failure -> (failure, p)) (attempt seed p) in
  match shown p with
  | Some (Refused _, _) -> ( match Prog_model.reached p with { main = []; _ } -> None | p -> shown p)
  | other -> other

(* Smaller programs: one statement gone, or replaced by its body. *)
let rec smaller (body : Prog_model.stmt list) : Prog_model.stmt list list =
  match body with
  | [] -> []
  | s :: rest ->
      let inner : Prog_model.stmt list list =
        match s with
        | For (v, lo, hi, h, b) -> List.map (fun b -> [ Prog_model.For (v, lo, hi, h, b) ]) (smaller b)
        | Down (v, hi, b) -> List.map (fun b -> [ Prog_model.Down (v, hi, b) ]) (smaller b)
        | If (c, yes, no) ->
            (yes :: no :: List.map (fun b -> [ Prog_model.If (c, b, no) ]) (smaller yes))
            @ List.map (fun b -> [ Prog_model.If (c, yes, b) ]) (smaller no)
        | Ctrl (q, b) -> b :: List.map (fun b -> [ Prog_model.Ctrl (q, b) ]) (smaller b)
        | When (slot, b) -> b :: List.map (fun b -> [ Prog_model.When (slot, b) ]) (smaller b)
        | Gate _ | Measure _ | When_parity _ | Call _ -> []
      in
      (rest :: List.map (fun b -> b @ rest) inner) @ List.map (fun rest -> s :: rest) (smaller rest)

let reductions (p : Prog_model.t) : Prog_model.t list =
  let without i = { p with gadgets = List.filteri (fun j _ -> j <> i) p.gadgets } in
  let within i =
    let g = List.nth p.gadgets i in
    List.map
      (fun body ->
        { p with gadgets = List.mapi (fun j old -> if j = i then { g with body } else old) p.gadgets })
      (smaller g.body)
  in
  let each f = List.init (List.length p.gadgets) f in
  each without @ List.map (fun main -> { p with main }) (smaller p.main) @ List.concat (each within)

let rec non_empty (body : Prog_model.stmt list) =
  body <> []
  && List.for_all
       (function
         | Prog_model.For (_, _, _, _, b) | Down (_, _, b) | Ctrl (_, b) | When (_, b) -> non_empty b
         | If (_, b, no) -> non_empty b && (no = [] || non_empty no)
         | _ -> true)
       body

let reduce seed p failure =
  let same q =
    non_empty q.Prog_model.main
    && List.for_all (fun g -> non_empty g.Prog_model.body) q.gadgets
    &&
    match check seed q with
    | Some (f, _) -> kind f = kind failure
    | None -> false
    | exception Prog_model.Invalid _ -> false
  in
  let rec go p = match List.find_opt same (reductions p) with Some q -> go q | None -> p in
  go p

let () =
  let seed = ref 1 and count = ref 300 and show = ref false in
  Arg.parse
    [
      ("--seed", Arg.Set_int seed, "N the seed of the first program");
      ("--count", Arg.Set_int count, "N how many programs");
      ("--show", Arg.Set show, " print the programs and stop");
    ]
    (fun _ -> raise (Arg.Bad "no arguments"))
    "fuzz [--seed N] [--count N] [--show]";
  let failures = Hashtbl.create 16 in
  for seed = !seed to !seed + !count - 1 do
    let p = Random_program.program seed in
    if !show then print_endline (Prog_model.to_string p)
    else
      match check seed p with
      | None -> ()
      | Some (failure, _) ->
          let k = kind failure in
          let seen = Option.value (Hashtbl.find_opt failures k) ~default:0 in
          Hashtbl.replace failures k (seen + 1);
          if seen = 0 then begin
            let small = reduce seed p failure in
            let failure, small = Option.get (check seed small) in
            Printf.printf "seed %d, %s\n%s\n%!" seed (describe failure) (Prog_model.to_string small)
          end
      | exception Prog_model.Invalid m ->
          Printf.printf "seed %d: the generator wrote an invalid program (%s)\n%s\n%!" seed m
            (Prog_model.to_string p);
          Hashtbl.replace failures "invalid" 1
  done;
  if not !show then begin
    let total = Hashtbl.fold (fun _ n sum -> n + sum) failures 0 in
    Hashtbl.iter (fun k n -> Printf.printf "%5d  %s\n" n k) failures;
    Printf.printf "fuzz: %d programs, %d failed\n" !count total;
    if total > 0 then exit 1
  end
