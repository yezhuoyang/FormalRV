(* A `.qec` at one concrete point: the inputs that bind its parameters and tables, and the exact value of an index
   expression there.

   The inputs file is the VM's `--inputs` format (ftq_vm/SYMBOLIC_OCAML.md): one binding per line, `n=3`, `T=[2,7,3]`,
   `T=bound[extent,lower,upper]`; `#` starts a comment.  A `bound[...]` table stands for every table within its bounds,
   so no value of it is known. *)

open Gexpr

(* the inputs file is refused *)
exception Invalid of string

(* an expression has no value that this evaluation can give *)
exception Undecidable of string

let invalid fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt
let undecidable fmt = Printf.ksprintf (fun s -> raise (Undecidable s)) fmt

type input = Scalar of Z.t | Table of Z.t array | Bounded of Z.t * string * string

type t = {
  inputs : (string, input) Hashtbl.t;
  limit : int; (* of each enumeration: trips, calls, points of a clause *)
}

(* values of the names bound around an expression, innermost first *)
type locals = (string * Z.t) list

let show (locals : locals) : string =
  String.concat ", " (List.rev_map (fun (v, x) -> Printf.sprintf "%s=%s" v (Z.to_string x)) locals)

(* ---- The inputs *)

let natural (what : string) (s : string) : Z.t =
  let s = String.trim s in
  if s = "" || not (String.for_all (fun c -> c >= '0' && c <= '9') s) then
    invalid "%s: `%s` is not a decimal natural number" what s;
  if String.length s > 1_000_000 then invalid "%s: input exceeds the evaluator's size limit" what;
  let value = Z.of_string s in
  if Z.numbits value > 1_000_000 then invalid "%s: input exceeds the evaluator's million-bit limit" what;
  value

let input_of ({ value; at; _ } : Point_file.entry) : input =
  let inner prefix =
    let n = String.length value and p = String.length prefix in
    if n < p + 1 || value.[n - 1] <> ']' then invalid "%s: missing `]`" at;
    List.map String.trim (String.split_on_char ',' (String.sub value p (n - p - 1)))
  in
  if String.starts_with ~prefix:"bound[" value then
    match inner "bound[" with
    | [ extent; lower; upper ] ->
        if Z.gt (natural at lower) (natural at upper) then
          invalid "%s: bounded table lower endpoint exceeds its upper endpoint" at;
        Bounded (natural at extent, lower, upper)
    | _ -> invalid "%s: a bounded table is bound[extent,lower,upper]" at
  else if String.starts_with ~prefix:"[" value then
    Table (Array.of_list (List.map (natural at) (match inner "[" with [ "" ] -> [] | l -> l)))
  else Scalar (natural at value)

(* The point of an inputs file and the `witness` scalars of the `.qec`, which an input may not bind again. *)
let read ~(limit : int) ~(witness : (string * int) list) (path : string) : t =
  let inputs = Hashtbl.create 64 in
  let entries = try Point_file.read path with Point_file.Invalid message -> raise (Invalid message) in
  List.iter (fun (e : Point_file.entry) -> Hashtbl.replace inputs e.name (input_of e)) entries;
  List.iter
    (fun (name, v) ->
      if Hashtbl.mem inputs name then invalid "the input `%s` rebinds a witness scalar of the .qec" name;
      Hashtbl.replace inputs name (Scalar (Z.of_int v)))
    witness;
  { inputs; limit }

(* ---- Values *)

let cell (t : t) ~(name : string) ~(table : string) (k : Z.t) : Z.t =
  match Hashtbl.find_opt t.inputs table with
  | Some (Table cells) ->
      if Z.sign k < 0 || Z.geq k (Z.of_int (Array.length cells)) then
        undecidable "%s is outside the supplied table (%d entries)" name (Array.length cells);
      cells.(Z.to_int k)
  | Some (Bounded (_, lower, upper)) ->
      undecidable
        "`%s` is a bound[...] table (every table with entries in [%s, %s]): no value of %s is an input" table
        lower upper name
  | Some (Scalar _) -> undecidable "`%s` is a scalar input, read as a table" table
  | None -> undecidable "no input binds the table `%s`" table

(* A name is a local, then an input; the evaluator asks for the cell of a table as `T[i]`. *)
let lookup (t : t) (locals : locals) (name : string) : Z.t =
  match List.assoc_opt name locals with
  | Some v -> v
  | None -> (
      match String.index_opt name '[' with
      | Some i when name.[String.length name - 1] = ']' ->
          let index = String.sub name (i + 1) (String.length name - i - 2) in
          cell t ~name ~table:(String.sub name 0 i) (Z.of_string index)
      | _ -> (
          match Hashtbl.find_opt t.inputs name with
          | Some (Scalar c) -> c
          | Some _ -> undecidable "`%s` is a table input, read as a scalar" name
          | None -> undecidable "no input binds `%s`" name))

let eval (t : t) (locals : locals) (e : idx) : Z.t =
  try idx_eval_z ~limit:t.limit (lookup t locals) e with
  | Refused m -> undecidable "the evaluator refused: %s" m
  | Failure m -> undecidable "the evaluator failed: %s" m

(* [f] at every value from [lo] below [hi], in order; None when there are more than the limit *)
let each_trip (t : t) ~(lo : Z.t) ~(hi : Z.t) (f : Z.t -> unit) : unit option =
  let trips = Z.max Z.zero (Z.sub hi lo) in
  if Z.gt trips (Z.of_int t.limit) then None
  else
    Some
      (for offset = 0 to Z.to_int trips - 1 do
         f (Z.add lo (Z.of_int offset))
       done)
