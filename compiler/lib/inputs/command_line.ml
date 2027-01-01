(* The words of a command: files, switches such as `--requires`, and options with a value such as `-o FILE`.  A word that
   the command does not know is refused.  Passed over, a misspelt option would give its author another result than the one
   asked for. *)

type t = { files : string list; switches : string list; values : (string * string) list }

let refuse fmt = Printf.ksprintf (fun text -> failwith (text ^ "; `--help` lists the options")) fmt

(* How many letters to add, to drop or to change before [a] is [b]. *)
let letters_apart (a : string) (b : string) : int =
  let row = Array.init (String.length b + 1) Fun.id in
  String.iteri
    (fun i x ->
      let corner = ref row.(0) in
      row.(0) <- i + 1;
      String.iteri
        (fun j y ->
          let above = row.(j + 1) in
          row.(j + 1) <- min (1 + min above row.(j)) (!corner + if x = y then 0 else 1);
          corner := above)
        b)
    a;
  row.(String.length b)

let refuse_unknown (known : string list) (word : string) =
  let apart = List.map (fun k -> (letters_apart word k, k)) known |> List.sort compare in
  match (String.split_on_char '=' word, apart) with
  | name :: (_ :: _ as value), _ when List.mem name known ->
      failwith (Printf.sprintf "write `%s %s`, not `%s`" name (String.concat "=" value) word)
  | _, (n, near) :: _ when 3 * n <= String.length near ->
      failwith (Printf.sprintf "there is no option `%s`; did you mean `%s`?" word near)
  | _ -> refuse "there is no option `%s`" word

let parse ~(switches : string list) ~(options : string list) (words : string list) : t =
  let known = switches @ options in
  let rec go t = function
    | [] -> { files = List.rev t.files; switches = t.switches; values = List.rev t.values }
    | word :: rest when List.mem word switches -> go { t with switches = word :: t.switches } rest
    | word :: value :: rest when List.mem word options && not (List.mem value known) ->
        go { t with values = (word, value) :: t.values } rest
    | word :: _ when List.mem word options -> refuse "`%s` needs a value" word
    | word :: _ when String.starts_with ~prefix:"-" word -> refuse_unknown known word
    | file :: rest -> go { t with files = file :: t.files } rest
  in
  go { files = []; switches = []; values = [] } words

let asks_for_help (words : string list) = List.exists (fun w -> w = "--help" || w = "-h") words
let switch (t : t) (name : string) = List.mem name t.switches

(* Every value given to [name], in order. *)
let values (t : t) (name : string) =
  List.filter_map (fun (n, v) -> if n = name then Some v else None) t.values

let value (t : t) (name : string) : string option =
  match values t name with [] -> None | [ v ] -> Some v | _ -> refuse "`%s` is given twice" name

let demand (name : string) (what : string) = function
  | Some v -> v
  | None -> refuse "`%s %s` is missing" name what

let required (t : t) (name : string) (what : string) : string = demand name what (value t name)

let read_as what read (t : t) (name : string) =
  let meaning v = match read v with Some x -> x | None -> refuse "`%s` needs %s, not `%s`" name what v in
  Option.map meaning (value t name)

let number = read_as "a whole number" int_of_string_opt

let positive =
  read_as "a positive number" (fun v ->
      Option.bind (int_of_string_opt v) (fun n -> if n > 0 then Some n else None))

let decimal = read_as "a number" float_of_string_opt

(* The words NAME=K given to [option]: a parameter and its value, a natural number. *)
let bindings (t : t) (option : string) : (string * int) list =
  let binding text =
    match List.map String.trim (String.split_on_char '=' text) with
    | [ name; k ] when name <> "" && k <> "" && String.for_all (fun c -> c >= '0' && c <= '9') k -> (
        match int_of_string_opt k with
        | Some value -> (name, value)
        | None -> failwith (Printf.sprintf "the value of `%s` is above the largest number, %d" name max_int))
    | _ -> refuse "`%s` takes NAME=K, not `%s`" option text
  in
  List.map binding (values t option)

(* The one input file, whose name ends in [suffix]. *)
let source (t : t) ~(suffix : string) : string =
  match t.files with
  | [ file ] when Filename.check_suffix file suffix -> file
  | [ file ] -> refuse "the input is a `%s` file, not `%s`" suffix file
  | [] -> refuse "the input, a `%s` file, is missing" suffix
  | _ :: second :: _ -> refuse "there is one input file; `%s` is a second one" second

(* `-o FILE`, whose name ends in [suffix]. *)
let target (t : t) ~(suffix : string) : string =
  let file = required t "-o" ("OUTPUT" ^ suffix) in
  if Filename.check_suffix file suffix then file else refuse "the output is a `%s` file, not `%s`" suffix file
