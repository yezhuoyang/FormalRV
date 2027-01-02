(* The products a window measures, from `--products` or `--preset`. *)

(** A factor: a letter and the logical label behind it, as in `Z3`. *)
let factor ~letters word =
  let letter =
    match List.assoc_opt word.[0] letters with Some l -> l | None -> failwith ("factor " ^ word)
  in
  (letter, int_of_string (String.sub word 1 (String.length word - 1)))

(** `Z0 Z1 & X2`: products on one block. *)
let on_one_block text =
  let letters = Qppm_ast.[ ('X', X); ('Z', Z); ('Y', Y) ] in
  List.map
    (fun product -> List.map (factor ~letters) (List.filter (( <> ) "") (String.split_on_char ' ' product)))
    (String.split_on_char '&' text)

(** `Z3*Z0 & X7*Z0`: each product a factor on the data block times a factor on its own further block. *)
let on_further_blocks text =
  let factor word = factor ~letters:Qppm_ast.[ ('X', X); ('Z', Z) ] (String.trim word) in
  List.map
    (fun product ->
      match String.split_on_char '*' (String.trim product) with
      | [ data; port ] -> (factor data, factor port)
      | _ -> failwith ("product " ^ product))
    (String.split_on_char '&' text)

(* `--preset`, on the first [--count] canonical labels *)
let preset request name =
  let labels = Surgery_request.labels request in
  let count = Surgery_request.integer request "--count" ~default:labels in
  let pairs first = List.init (count / 2) (fun i -> [ (first, 2 * i); (Qppm_ast.Z, (2 * i) + 1) ]) in
  match name with
  | Some "all-z" -> List.init count (fun i -> [ (Qppm_ast.Z, i) ])
  | Some "all-x" -> List.init count (fun i -> [ (Qppm_ast.X, i) ])
  | Some "pairs-z" -> pairs Qppm_ast.Z
  | Some "pairs-xz" -> pairs Qppm_ast.X
  | Some "column-z" ->
      (* every label of the grid column --column, over all rows and all shifts *)
      let grid = Lp_canonical.grid request.canonical in
      let column = Surgery_request.integer request "--column" ~default:0 in
      let in_column label = label mod (grid * grid) mod grid = column in
      List.init labels Fun.id |> List.filter in_column
      |> List.filteri (fun i _ -> i < count)
      |> List.map (fun label -> [ (Qppm_ast.Z, label) ])
  | _ -> failwith "--products or --preset all-z|all-x|pairs-z|pairs-xz is required"

let of_window request =
  match Surgery_request.option request "--products" with
  | Some text -> on_one_block text
  | None -> preset request (Surgery_request.option request "--preset")

let of_star request =
  match Surgery_request.option request "--products" with
  | Some text -> on_further_blocks text
  | None -> failwith "--products \"Z3*Z0 & X7*Z0\" is required"
